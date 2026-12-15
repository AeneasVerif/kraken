/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- c0-scc: lcnf_ffi_get_end lcnf_ffi_carve_scratch lcnf_ffi_restore_scratch
-- c0-scc: lcnf_ffi_ba_ptr lcnf_ffi_ba_len lcnf_ffi_mk_ok
-- c0-scc: lcnf_ffi_ba_of_bytes lcnf_ffi_ba_wrap_ok lcnf_ffi_sentinel_byte_idx
-- c0-scc: lcnf_ffi_nat_bytes_len lcnf_ffi_nat_bytes_ptr lcnf_ffi_nat_of_bytes
-- c0-scc: lcnf_ffi_nat_wrap_ok lcnf_ffi_ba_to_nat_s lcnf_ffi_nat_s_to_ba

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Ffi
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.BvBits
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.Rules
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.SimpRecipeTactics

/-!
# Coalesced WP Soundness Proofs for `Runtime.Proofs.Ffi` (`Runtime.Proofs.Ffi.Basic`)

Coalesces the shared bump-arena / `ByteArray` / sentineled-`Nat` helpers and all `15` per-function
`Γ`-parametric WP proofs for `ffiMod`:
1. Top-down bump-arena scratch (`lcnf_ffi_get_end`, `lcnf_ffi_carve_scratch`,
   `lcnf_ffi_restore_scratch`).
2. `ByteArray` & `FfiRes.ok` adapters (`lcnf_ffi_ba_ptr`, `lcnf_ffi_ba_len`, `lcnf_ffi_mk_ok`,
   `lcnf_ffi_ba_of_bytes`, `lcnf_ffi_ba_wrap_ok`).
3. Sentineled-`Nat` marshaling & round-trip (`lcnf_ffi_sentinel_byte_idx`,
   `lcnf_ffi_nat_bytes_len`, `lcnf_ffi_nat_bytes_ptr`, `lcnf_ffi_nat_of_bytes`,
   `lcnf_ffi_nat_wrap_ok`, `lcnf_ffi_ba_to_nat_s`, `lcnf_ffi_nat_s_to_ba`).

Zero `public section`, zero `public meta import`, zero legacy/hub imports, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
  LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.FcRec
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-! ## 1. Declarative V2.9 Simp Sets, Tactic Recipes & Shared Helpers -/

local fc_simp_set! ffiBoundDefs := [
  baAllocBytes, align8, ffiBaMaxCap, baMaxCap,
  natSAllocBytes, natSLimbCount, ffiNatMaxBytes, ffiMpzMaxLimbs,
  rtMinObjBytes, rtMaxObjBytes
]

local fc_recipe! ffiCloseRem16 (st hPost) := "
  first
    | exact $hPost
    | (exfalso
       have _hcur := ($st).curLeEnd
       have _hsub := ffi_sub_rem $st
       have _h16 : (16 : BitVec 64).toNat = 16 := rfl
       omega)
"

private theorem ffi_sub_rem (st : RtC0State) :
    (2 ^ 64 - st.hdr.s_cur.toNat + st.hdr.s_end.toNat) % 2 ^ 64 = st.rem := by
  have := st.curLeEnd
  have := st.hdr.s_end.isLt
  unfold RtC0State.rem; omega

private theorem ffi_ba_sz_mask_toNat (len : BitVec 64) (h : len.toNat ≤ ffiBaMaxCap) :
    ((24 + len + 7 &&& 18446744073709551608 : BitVec 64)).toNat = baAllocBytes len.toNat := by
  have hcap : len.toNat ≤ 268435416 := by unfold ffiBaMaxCap at h; exact h
  have hsum : (24 + len + 7 : BitVec 64).toNat = 24 + len.toNat + 7 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, show (24 : BitVec 64).toNat = 24 from rfl,
      show (7 : BitVec 64).toNat = 7 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [show (18446744073709551608 : BitVec 64) = 0xfffffffffffffff8#64 from rfl,
    bv64_and_not7_toNat, hsum]
  fsimp [ffiBoundDefs]

private theorem ffi_ba_sz_mask_lt (len : BitVec 64) (h : len.toNat ≤ ffiBaMaxCap) :
    ((24 + len + 7 &&& 18446744073709551608 : BitVec 64)).toNat ≤ 268435448 := by
  rw [ffi_ba_sz_mask_toNat len h]
  fsimp [ffiBoundDefs] at h ⊢; omega

private theorem ffi_ba_wrap_sz_toNat (len : BitVec 64) (h : len.toNat ≤ ffiBaMaxCap) :
    ((24 + len + 7 &&& 18446744073709551608 : BitVec 64).toNat +
      (16 : BitVec 64).toNat) % 2 ^ 64 = baAllocBytes len.toNat + 16 := by
  have hlt : baAllocBytes len.toNat + 16 < 2 ^ 64 := by
    fsimp [ffiBoundDefs] at h ⊢; omega
  rw [ffi_ba_sz_mask_toNat len h, show (16 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt hlt]

private theorem ffi_ba_alloc_bytes_bounds (len : Nat) (h : len ≤ ffiBaMaxCap) :
    rtMinObjBytes ≤ baAllocBytes len ∧ baAllocBytes len < rtMaxObjBytes ∧
    24 ≤ baAllocBytes len ∧ baAllocBytes len ≤ 2 ^ 64 ∧
    baAllocBytes len ≤ 268435448 := by
  fsimp [ffiBoundDefs] at h ⊢; omega

private theorem ffi_hdr_withEnd_eq (rt : BitVec 64) (st : RtC0State) (newEnd : BitVec 64)
    (hle : st.hdr.s_cur.toNat ≤ newEnd.toNat) :
    LcnfC0Rt.At rt (st.withEnd newEnd hle).hdr =
      Eq (((toRtHdrRec st.hdr).set_s_end newEnd).At (rt + 33536#64)) := by
  rw [LcnfC0Rt_At_eq_RtHdrRec_At]; rfl

private theorem ffi_rtC0Inv_withEnd_eq {rt : BitVec 64} {st : RtC0State} {wptr wend : BitVec 64}
    {wcap tailPad : Nat} {hle : st.hdr.s_cur.toNat ≤ wptr.toNat} {R : Mem 64 → Prop} {m : Mem 64}
    (hsplit : region st.hdr.s_cur st.rem =
      (region (st.withEnd wptr hle).hdr.s_cur (st.withEnd wptr hle).rem ⋆
        region wptr wcap ⋆ region wend tailPad))
    (hm : (array64 rt st.extraArgs ⋆
      array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
      array64 (rt + 33024#64) st.freeList ⋆
      Eq (((toRtHdrRec st.hdr).set_s_end wptr).At (rt + 33536#64)) ⋆
      array64 st.hdr.s_work st.workBuf ⋆
      smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
      largeFreeList st.hdr.s_large_free st.largeNodes ⋆
      region st.hdr.s_cur st.rem ⋆ R) m) :
    (rtC0Inv rt (st.withEnd wptr hle) ⋆ region wptr wcap ⋆ region wend tailPad ⋆ R) m := by
  rw [hsplit, ← ffi_hdr_withEnd_eq rt st wptr hle] at hm
  unfold rtC0Inv
  change (array64 rt st.extraArgs ⋆
    array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
    array64 (rt + 33024#64) st.freeList ⋆
    LcnfC0Rt.At rt (st.withEnd wptr hle).hdr ⋆
    array64 st.hdr.s_work st.workBuf ⋆
    smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
    largeFreeList st.hdr.s_large_free st.largeNodes ⋆
    region (st.withEnd wptr hle).hdr.s_cur (st.withEnd wptr hle).rem ⋆
    region wptr wcap ⋆ region wend tailPad ⋆ R) m
  fperm hm

private theorem ffi_nat_nlimbs_bv (len : BitVec 64) :
    ((len >>> 3) + 1 : BitVec 64) = BitVec.ofNat 64 (natSLimbCount len.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (2 ^ 3 : Nat) = 8 from rfl, BitVec.toNat_ofNat]
  change (len.toNat / 8 + 1) % 2 ^ 64 = natSLimbCount len.toNat % 2 ^ 64
  have hl : len.toNat / 8 + 1 < 2 ^ 64 := by have := len.isLt; omega
  unfold natSLimbCount
  rw [Nat.mod_eq_of_lt hl]

private theorem ffi_nat_sz_bv (len : BitVec 64) (hmax : len.toNat ≤ ffiNatMaxBytes)
    (hgt : 7 < len.toNat) :
    (16 + 8 * ((len >>> 3) + 1) : BitVec 64) = BitVec.ofNat 64 (natSAllocBytes len.toNat) := by
  have hszEq : natSAllocBytes len.toNat = 16 + 8 * natSLimbCount len.toNat := by
    unfold natSAllocBytes; rw [ite_eq_right (by omega)]
  rw [ffi_nat_nlimbs_bv, hszEq]
  have hsz64 : 16 + 8 * natSLimbCount len.toNat < 2 ^ 64 := by
    fsimp [ffiBoundDefs] at hmax ⊢; omega
  change (16#64 : BitVec 64) + 8#64 * BitVec.ofNat 64 (natSLimbCount len.toNat) =
    BitVec.ofNat 64 (16 + 8 * natSLimbCount len.toNat)
  wnf_omega

private theorem ffi_nat_wrap_sz_rhs_eq (len : BitVec 64)
    (hmax : len.toNat ≤ ffiNatMaxBytes) (hgt : 7 < len.toNat) :
    ((16 : BitVec 64).toNat + (8 : BitVec 64).toNat *
      ((len.toNat / 2 ^ (OfNat.ofNat 3 : Nat) + (1 : BitVec 64).toNat) % 2 ^ 64) +
      (16 : BitVec 64).toNat) % 2 ^ 64 =
      natSAllocBytes len.toNat + 16 := by
  have hnl : len.toNat / 8 + 1 < 2 ^ 64 := by unfold ffiNatMaxBytes at hmax; omega
  have hsz : 16 + 8 * (len.toNat / 8 + 1) + 16 < 2 ^ 64 := by unfold ffiNatMaxBytes at hmax; omega
  change (16 + 8 * ((len.toNat / 8 + 1) % 2 ^ 64) + 16) % 2 ^ 64 = natSAllocBytes len.toNat + 16
  unfold natSAllocBytes natSLimbCount
  rw [ite_eq_right (by omega : ¬ len.toNat ≤ 7), Nat.mod_eq_of_lt hnl, Nat.mod_eq_of_lt hsz]

private theorem boxNat_and1_shr1 {val : Nat} (hsmall : val < 2 ^ 63) :
    (BitVec.ofNat 64 (2 * val + 1) &&& 1#64) = 1#64 ∧
    (BitVec.ofNat 64 (2 * val + 1) >>> 1) = BitVec.ofNat 64 val := by
  refine ⟨by apply BitVec.eq_of_toNat_eq; simp [Nat.and_one_is_mod], ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.pow_one,
    Nat.mod_eq_of_lt (by omega : 2 * val + 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : val < 2 ^ 64)]
  omega

/-! ## 2. Bump-Arena Scratch WPs (`get_end`, `carve_scratch`, `restore_scratch`) -/

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_get_end`. -/
public theorem lcnf_ffi_get_end_wp (Γ : Env) :
    ∀ xs m Q X, ffiGetEndSpec xs m Q X →
      Func.wp Γ lcnf_ffi_get_end_body xs m Q X := by
  intro ⟨rt, ⟨⟩⟩ m Q X ⟨st, R, hm, hQ⟩
  dsimp only [Func.wp, lcnf_ffi_get_end_body]
  change LeanQbe.T.wp _ _ _ _ _
  sym => fsteps

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_carve_scratch`. -/
public theorem lcnf_ffi_carve_scratch_wp (Γ : Env) :
    ∀ xs m Q X, ffiCarveScratchSpec xs m Q X →
      Func.wp Γ lcnf_ffi_carve_scratch_body xs m Q X := by
  intro ⟨rt, reqBytes, ⟨⟩⟩ m Q X ⟨st, R, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_carve_scratch_body]
  change LeanQbe.T.wp _ _ _ _ _
  by_cases hvalid : reqBytes = 0#64 ∨ 18446744073709551608#64 < reqBytes
  · have hnotOk : ¬ ffiCarveOk st reqBytes := by
      intro ⟨hnz, hhi, _⟩
      rcases hvalid with h0 | hgt
      · exact hnz h0
      · rw [BitVec.lt_def] at hgt
        have : (18446744073709551608#64 : BitVec 64).toNat = 2 ^ 64 - 8 := by decide
        omega
    rw [dite_eq_right (fun h => hnotOk h)] at hPost
    sym =>
      fsteps
      all_goals ftactic =>
        first
          | exact hPost
          | (exfalso
             rcases hvalid with rfl | hgt
             · exact ‹(0#64 : BitVec 64) ≠ 0› rfl
             · rw [BitVec.lt_def] at hgt
               exact ‹¬ (18446744073709551608#64 : BitVec 64).toNat < reqBytes.toNat› hgt)
  · have hnz : reqBytes ≠ 0#64 := fun h => hvalid (Or.inl h)
    have hhi : reqBytes.toNat ≤ 2 ^ 64 - 8 :=
      Classical.byContradiction fun h => hvalid <| Or.inr <| by
        rw [BitVec.lt_def,
          show (18446744073709551608#64 : BitVec 64).toNat = 2 ^ 64 - 8 by decide]
        exact Nat.lt_of_not_le h
    have hwcapBv := ffiCarveWcap_bv_eq hhi
    have hwcapLt : ffiCarveWcap reqBytes < 2 ^ 64 := by unfold ffiCarveWcap align8; omega
    have hwcapToNat : ((reqBytes + 7 &&& 18446744073709551608 : BitVec 64)).toNat =
        ffiCarveWcap reqBytes := by
      rw [show (7 : BitVec 64) = 7#64 from rfl,
        show (18446744073709551608 : BitVec 64) = 0xfffffffffffffff8#64 from rfl, hwcapBv,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwcapLt]
    by_cases hfit : st.hdr.s_cur.toNat ≤ (ffiCarveWend st.hdr.s_end).toNat ∧
        ffiCarveWcap reqBytes ≤ (ffiCarveWend st.hdr.s_end).toNat - st.hdr.s_cur.toNat
    · have hok : ffiCarveOk st reqBytes := ⟨hnz, hhi, hfit.1, hfit.2⟩
      rw [dite_eq_left hok] at hPost
      have hwprops := ffiCarveWptr_props hok
      have hcurLeWptr := hwprops.2.2.2.2.1
      have hwptrNz := hwprops.2.2.2.2.2.1
      have hwptrMod := hwprops.2.2.2.2.2.2.1
      have hsplit := rtC0Inv_carve_top_split hok
      have hwcapGe : reqBytes.toNat ≤ ffiCarveWcap reqBytes := by unfold ffiCarveWcap align8; omega
      have hwptrEq : (st.hdr.s_end &&& 18446744073709551608) -
          (reqBytes + 7 &&& 18446744073709551608) = ffiCarveWptr st reqBytes := by
        rw [show (7 : BitVec 64) = 7#64 from rfl,
          show (18446744073709551608 : BitVec 64) = 0xfffffffffffffff8#64 from rfl, hwcapBv]
        rfl
      have hwptrEq' : (st.hdr.s_end &&& 18446744073709551608#64) -
          (reqBytes + 7#64 &&& 18446744073709551608#64) = ffiCarveWptr st reqBytes := by
        rw [hwcapBv]; rfl
      sym =>
        fsteps
        all_goals ftactic =>
          first
            | (exfalso
               have : (ffiCarveWend st.hdr.s_end).toNat < st.hdr.s_cur.toNat := by assumption
               omega)
            | (exfalso
               have hc : (2 ^ 64 - st.hdr.s_cur.toNat +
                   (ffiCarveWend st.hdr.s_end).toNat) % 2 ^ 64 < ffiCarveWcap reqBytes := by
                 rw [← hwcapToNat]; assumption
               have := (ffiCarveWend st.hdr.s_end).isLt; omega)
            | (try rw [hwptrEq]
               refine hPost _ hwptrNz hwptrMod hwcapGe hsplit.2.2 rfl ?_
               apply ffi_rtC0Inv_withEnd_eq (hle := hcurLeWptr) hsplit.1
               rw [← hwptrEq']
               fperm ‹_›)
    · have hnotOk : ¬ ffiCarveOk st reqBytes := fun h => hfit ⟨h.2.2.1, h.2.2.2⟩
      rw [dite_eq_right (fun h => hnotOk h)] at hPost
      sym =>
        fsteps
        all_goals ftactic =>
          first
            | exact hPost
            | (exfalso
               have hc : ¬ (ffiCarveWend st.hdr.s_end).toNat < st.hdr.s_cur.toNat := by assumption
               have hhc : ¬ (2 ^ 64 - st.hdr.s_cur.toNat +
                   (ffiCarveWend st.hdr.s_end).toNat) % 2 ^ 64 <
                   ((reqBytes + 7 &&& 18446744073709551608 : BitVec 64)).toNat := by assumption
               rw [hwcapToNat] at hhc
               have := (ffiCarveWend st.hdr.s_end).isLt
               exact hfit ⟨by omega, by omega⟩)

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_restore_scratch`. -/
public theorem lcnf_ffi_restore_scratch_wp (Γ : Env) :
    ∀ xs m Q X, ffiRestoreScratchSpec xs m Q X →
      Func.wp Γ lcnf_ffi_restore_scratch_body xs m Q X := by
  intro ⟨rt, savedEnd, ⟨⟩⟩ m Q X
    ⟨stMid, wptr, wend, wcap, tailPad, R, hMidEnd, hadd1, hnat1, hnat2, hm, hk⟩
  dsimp only [Func.wp, lcnf_ffi_restore_scratch_body]
  have hmerge := rtC0Inv_restore_top_merge (st := stMid) hMidEnd hadd1 hnat1 hnat2
  have hle : stMid.hdr.s_cur.toNat ≤ savedEnd.toNat := by
    have := stMid.curLeEnd; rw [hMidEnd] at this; omega
  change LeanQbe.T.wp _ _ _ _ _
  sym =>
    fsteps
    ftactic =>
      refine hk (stMid.withEnd savedEnd hle) _
        (stMid.withEnd_preservesMetaExceptEnd savedEnd hle) rfl hmerge.2.1 ?_
      unfold rtC0Inv
      rw [← hmerge.1, ffi_hdr_withEnd_eq rt stMid savedEnd hle]
      dsimp only [RtC0State.withEnd]
      fperm ‹_›

/-! ## 3. `ByteArray` & `FfiRes.ok` WPs (`ba_ptr`, `ba_len`, `mk_ok`, `ba_of_bytes`, `wrap_ok`) -/

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_ba_ptr`. -/
public theorem lcnf_ffi_ba_ptr_wp (Γ : Env) :
    ∀ xs m Q X, ffiBaPtrSpec xs m Q X →
      Func.wp Γ lcnf_ffi_ba_ptr_body xs m Q X := by
  intro ⟨ba, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, lcnf_ffi_ba_ptr_body, ffiBaPtrSpec] at hQ ⊢
  change LeanQbe.T.wp _ _ _ _ _
  sym => fsteps

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_ba_len`. -/
public theorem lcnf_ffi_ba_len_wp (Γ : Env) :
    ∀ xs m Q X, ffiBaLenSpec xs m Q X →
      Func.wp Γ lcnf_ffi_ba_len_body xs m Q X := by
  intro ⟨ba, ⟨⟩⟩ m Q X ⟨baObj, R, haddr, hcanon, hm, hQ⟩
  subst haddr
  have htag := hcanon.2.2.2.2.2.1
  have hsz := hcanon.2.2.2.2.2.2.1
  dsimp only [Func.wp, lcnf_ffi_ba_len_body]
  change LeanQbe.T.wp _ _ _ _ _
  sym =>
    fsteps
    ftactic => rw [hsz]; exact hQ

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_mk_ok`. -/
public theorem lcnf_ffi_mk_ok_wp (Γ : Env) (hAlloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec) :
    ∀ xs m Q X, ffiMkOkSpec xs m Q X →
      Func.wp Γ lcnf_ffi_mk_ok_body xs m Q X := by
  intro ⟨rt, val, ⟨⟩⟩ m Q X ⟨st, R, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_mk_ok_body]
  change LeanQbe.T.wp _ _ _ _ _
  by_cases hrem : 16 ≤ st.rem
  · rw [ite_eq_left hrem] at hPost
    sym =>
      fsteps
      · ftactic => exfalso; have := st.curLeEnd; omega
      · ftactic => exfalso; have := ffi_sub_rem st; have : (16 : BitVec 64).toNat = 16 := rfl; omega
      · ftactic =>
          refine wp_call_of_spec _ _ (hAlloc _ _ _ _ ?_)
          dsimp only [lcnfAllocRemSpec, vals, Tup.map, Arg.val]
          refine ⟨st, R, by decide, by decide, by decide, Or.inr hrem, hm,
            fun p st' m1 hp0 hp8 hpr hremLe hremLo hm1 => ?_⟩
          rw [show align8 (BitVec.toNat 16) = 16 by decide] at hm1
          obtain ⟨w0, w1, hp2⟩ := region_to_2cells_rem_ffi (by decide) (by decide)
            (by fperm! hm1 : (region p 16 ⋆ (rtC0Inv rt st' ⋆ R)) m1)
          clear hm1
          change LeanQbe.T.wp _ _ _ _ _
          sym =>
            fsteps
            ftactic =>
              refine hPost p st' _ hp0 hp8 hpr hremLe hremLo (mkFfiResOkObj_canon hp0 hp8) ?_
              rw [lcnfObjMem_mkFfiResOkObj]
              unfold ffiResOkHeader
              framecalc [-FC.cell64_eq_bytes]
  · rw [ite_eq_right hrem] at hPost
    sym =>
      fsteps
      all_goals ftactic => frecipe ffiCloseRem16 st hPost

private theorem fc_mkBaObj (r : BitVec 64) (cap : Nat) (data : List UInt8) (m : Mem 64)
    (hm : (cell64 r baHeaderWord ⋆
      cell64 (r + 8#64) (BitVec.ofNat 64 data.length) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 cap) ⋆
      bytes (r + 24#64) data ⋆
      region (r + 24#64 + BitVec.ofNat 64 data.length)
        (baAllocBytes cap - 24 - data.length)) m) :
    lcnfObjMem (mkBaObj r 1#32 cap data) m := by
  simpa only [sep_emp] using
    mkBaObj_mem_of_parts (R := emp) (by simpa only [sep_emp] using hm)

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_ba_of_bytes`. -/
public theorem lcnf_ffi_ba_of_bytes_wp (Γ : Env)
    (hAlloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec)
    (hCopy : Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec) :
    ∀ xs m Q X, ffiBaOfBytesSpec xs m Q X →
      Func.wp Γ lcnf_ffi_ba_of_bytes_body xs m Q X := by
  intro ⟨rt, srcPtr, len, ⟨⟩⟩ m Q X ⟨st, srcData, R, hlen, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_ba_of_bytes_body]
  change LeanQbe.T.wp _ _ _ _ _
  by_cases hvalid : len.toNat ≤ ffiBaMaxCap ∧ baAllocBytes len.toNat ≤ st.rem
  · rw [ite_eq_left hvalid] at hPost
    have hbaEq := ffi_ba_sz_mask_toNat len hvalid.1
    have hbaLe := ffi_ba_sz_mask_lt len hvalid.1
    have hbounds := ffi_ba_alloc_bytes_bounds len.toNat hvalid.1
    have hid : align8 (baAllocBytes len.toNat) = baAllocBytes len.toNat :=
      align8_idemp (24 + len.toNat)
    sym =>
      fsteps
      · ftactic =>
          exfalso; unfold ffiBaMaxCap at hvalid
          have : (268435416 : BitVec 64).toNat = 268435416 := rfl; omega
      · ftactic => exfalso; have := st.curLeEnd; omega
      · ftactic => exfalso; have := ffi_sub_rem st; rw [← hbaEq] at hvalid; omega
      · ftactic =>
          refine wp_call_of_spec _ _ (hAlloc _ _ _ _ ?_)
          dsimp only [lcnfAllocRemSpec, vals, Tup.map, Arg.val]
          rw [hbaEq, hid]
          refine ⟨st, bytes srcPtr srcData ⋆ R, by rw [← hbaEq]; exact hbaLe,
            hbounds.1, hbounds.2.1, Or.inr hvalid.2,
            (by fperm! : (rtC0Inv rt st ⋆ (bytes srcPtr srcData ⋆ R)) m),
            fun p st' m1 hp0 hp8 hpr hremLe hremLo hm1 => ?_⟩
          obtain ⟨w0, w1, w2, hp3⟩ := region_to_3cells_rem hbounds.2.2.1 hbounds.2.2.2.1
            (by fperm! hm1 :
              (region p (baAllocBytes len.toNat) ⋆
                (rtC0Inv rt st' ⋆ bytes srcPtr srcData ⋆ R)) m1)
          clear hm1
          have hhdr : baHeaderWord = 17870564796382838785#64 := rfl
          have hlenbv : BitVec.ofNat 64 len.toNat = len := by simp
          have hbaCan : BaCanon (mkBaObj p 1#32 len.toNat srcData) :=
            mkBaObj_canon hp0 hp8 (by decide) (by omega)
              (by have h1 := hvalid.1; fsimp [ffiBoundDefs] at h1 ⊢; exact h1)
          change LeanQbe.T.wp _ _ _ _ _
          sym =>
            fsteps
            · ftactic =>
                refine wp_call_of_spec _ _ (hCopy _ _ _ _ ?_)
                dsimp only [r2MemCopyBytesSpec, vals, Tup.map, Arg.val]
                refine ⟨srcData, baAllocBytes len.toNat - 24, _, hlen,
                  by fsimp [ffiBoundDefs]; omega,
                  by have h1 := hvalid.1; fsimp [ffiBoundDefs] at h1 ⊢; omega,
                  by framecalc [-FC.cell64_eq_bytes, -FC.region_open], fun m5 hm5 => ?_⟩
                clear hp3
                sym =>
                  fsteps
                  ftactic =>
                    refine hPost p st' m5 hp0 hp8 hpr hremLe hremLo hbaCan ?_
                    framecalc [← fc_mkBaObj, -FC.cell64_eq_bytes, -FC.region_open]
            · ftactic =>
                have hlen0 : len.toNat = 0 := by wnf_omega
                have hlenz : len = 0#64 := by wnf_omega
                have hnil : srcData = [] := List.eq_nil_of_length_eq_zero (by omega)
                subst hnil
                refine hPost p st' _ hp0 hp8 hpr hremLe hremLo hbaCan ?_
                framecalc [← fc_mkBaObj, -FC.cell64_eq_bytes]
  · rw [ite_eq_right hvalid] at hPost
    sym =>
      fsteps
      all_goals ftactic =>
        first
          | exact hPost
          | (exfalso
             have hnc : ¬ (268435416 : BitVec 64).toNat < len.toNat := by assumption
             have hcap : len.toNat ≤ ffiBaMaxCap := by
               unfold ffiBaMaxCap; have : (268435416 : BitVec 64).toNat = 268435416 := rfl; omega
             have hbaEq := ffi_ba_sz_mask_toNat len hcap
             have := ffi_sub_rem st; rw [← hbaEq] at hvalid
             exact hvalid ⟨hcap, by omega⟩)

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_ba_wrap_ok`. -/
public theorem lcnf_ffi_ba_wrap_ok_wp (Γ : Env)
    (hBaOfBytes : Γ.Has "lcnf_ffi_ba_of_bytes" ffiBaOfBytesSpec)
    (hMkOk : Γ.Has "lcnf_ffi_mk_ok" ffiMkOkSpec) :
    ∀ xs m Q X, ffiBaWrapOkSpec xs m Q X →
      Func.wp Γ lcnf_ffi_ba_wrap_ok_body xs m Q X := by
  intro ⟨rt, srcPtr, len, ⟨⟩⟩ m Q X ⟨st, srcData, R, hlen, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_ba_wrap_ok_body]
  change LeanQbe.T.wp _ _ _ _ _
  by_cases hvalid : len.toNat ≤ ffiBaMaxCap ∧ baAllocBytes len.toNat + 16 ≤ st.rem
  · rw [ite_eq_left hvalid] at hPost
    have hsum := ffi_ba_wrap_sz_toNat len hvalid.1
    sym =>
      fsteps
      · ftactic =>
          exfalso; unfold ffiBaMaxCap at hvalid
          have : (268435416 : BitVec 64).toNat = 268435416 := rfl; omega
      · ftactic => exfalso; have := st.curLeEnd; omega
      · ftactic => exfalso; have := ffi_sub_rem st; rw [← hsum] at hvalid; omega
      · ftactic =>
          refine wp_call_of_spec _ _ (hBaOfBytes _ _ _ _ ?_)
          dsimp only [ffiBaOfBytesSpec, vals, Tup.map, Arg.val]
          refine ⟨st, srcData, R, hlen, hm, ?_⟩
          rw [ite_eq_left ⟨hvalid.1, by omega⟩]
          intro ba st1 m1 hba0 hba8 hpr1 hrem1Le hrem1Lo hbaCanon hm1
          refine wp_call_of_spec _ _ (hMkOk _ _ _ _ ?_)
          dsimp only [ffiMkOkSpec, vals, Tup.map, Arg.val]
          refine ⟨st1, lcnfObjMem (mkBaObj ba 1#32 len.toNat srcData) ⋆ bytes srcPtr srcData ⋆ R,
            by fperm!, ?_⟩
          rw [ite_eq_left (by omega : 16 ≤ st1.rem)]
          intro p st2 m2 hp0 hp8 hpr2 hrem2Le hrem2Lo hokCanon hm2
          dsimp only [wp, vals, Arg.val]
          exact hPost p ba st2 m2 hp0 hp8 hba0 hba8 (hpr1.trans hpr2) (by omega) (by omega)
            hbaCanon hokCanon (by fperm!)
  · rw [ite_eq_right hvalid] at hPost
    sym =>
      fsteps
      all_goals ftactic =>
        first
          | exact hPost
          | (exfalso
             have hnc : ¬ (268435416 : BitVec 64).toNat < len.toNat := by assumption
             have hcap : len.toNat ≤ ffiBaMaxCap := by
               unfold ffiBaMaxCap; have : (268435416 : BitVec 64).toNat = 268435416 := rfl; omega
             have hsum := ffi_ba_wrap_sz_toNat len hcap
             have := ffi_sub_rem st; rw [← hsum] at hvalid
             exact hvalid ⟨hcap, by omega⟩)

/-! ## 4. Sentineled-`Nat` Inspection WPs (`sentinel_byte_idx`, `nat_bytes_len`, `nat_bytes_ptr`) -/

private theorem bv64_c0_shr_byte_nat (w : BitVec 64) {k : Nat} (hk : k < 8) :
    (w >>> ((8 : BitVec 64).toNat * k % 2 ^ 64 % 64) &&& 255 : BitVec 64) =
      BitVec.ofNat 64 ((w.toNat / 2 ^ (8 * k)) % 256) := by
  have hsh : (8 : BitVec 64).toNat * k % 2 ^ 64 % 64 = 8 * k := by
    rw [show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * k < 64)]
  apply BitVec.eq_of_toNat_eq
  rw [hsh, BitVec.toNat_and, show (255 : BitVec 64).toNat = 2 ^ 8 - 1 from by decide,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.pow_succ, show 2 ^ 7 * 2 = 256 by decide, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem bv64_byte_log2_gt_zero {w : BitVec 64} (hne : w ≠ 0#64) {k : Nat}
    (hgt : w.toNat.log2 / 8 < k) (_hk : k < 8) :
    (w.toNat / 2 ^ (8 * k)) % 256 = 0 := by
  have hnz : w.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hlt : w.toNat < 2 ^ (w.toNat.log2 + 1) := (Nat.log2_lt hnz).mp (Nat.lt_succ_self _)
  have hpow : 2 ^ (w.toNat.log2 + 1) ≤ 2 ^ (8 * k) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  simp [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)]

private theorem bv64_byte_log2_top_props {w : BitVec 64} (hne : w ≠ 0#64) :
    let t := w.toNat.log2 / 8
    t < 8 ∧
    (w.toNat / 2 ^ (8 * t)) % 256 ≠ 0 ∧
    ((w.toNat / 2 ^ (8 * t)) % 256 = 1 ↔ w.toNat.log2 % 8 = 0) := by
  have hnz : w.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hlogLt64 : w.toNat.log2 < 64 := (Nat.log2_lt hnz).mpr w.isLt
  have htLt : w.toNat.log2 / 8 < 8 := by omega
  have hlo : 2 ^ w.toNat.log2 ≤ w.toNat := (Nat.le_log2 hnz).mp (Nat.le_refl _)
  have hhi : w.toNat < 2 ^ (w.toNat.log2 + 1) := (Nat.log2_lt hnz).mp (Nat.lt_succ_self _)
  have hpowLo : 2 ^ (8 * (w.toNat.log2 / 8)) ≤ 2 ^ w.toNat.log2 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpowHi : 2 ^ (w.toNat.log2 + 1) ≤ 2 ^ (8 * (w.toNat.log2 / 8) + 8) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hmulPow : 2 ^ (8 * (w.toNat.log2 / 8) + 8) = 2 ^ (8 * (w.toNat.log2 / 8)) * 256 := by
    rw [Nat.pow_add, show (2 ^ 8 : Nat) = 256 by decide]
  have hdivGe1 : 1 ≤ w.toNat / 2 ^ (8 * (w.toNat.log2 / 8)) :=
    Nat.div_pos (Nat.le_trans hpowLo hlo) (Nat.pow_pos (by decide))
  have hdivLt256 : w.toNat / 2 ^ (8 * (w.toNat.log2 / 8)) < 256 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), Nat.mul_comm, ← hmulPow]
    exact Nat.lt_of_lt_of_le hhi hpowHi
  dsimp only
  rw [Nat.mod_eq_of_lt hdivLt256]
  refine ⟨htLt, by omega, ⟨fun h1 => ?_, fun hmod => ?_⟩⟩
  · have hlt2 : w.toNat < 2 ^ (8 * (w.toNat.log2 / 8) + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
      have := Nat.div_add_mod w.toNat (2 ^ (8 * (w.toNat.log2 / 8)))
      have hm := Nat.mod_lt w.toNat (Nat.pow_pos (by decide) : 0 < 2 ^ (8 * (w.toNat.log2 / 8)))
      rw [h1, Nat.mul_one] at this; omega
    have := (Nat.log2_lt hnz).mpr hlt2; omega
  · have hlogEq : 8 * (w.toNat.log2 / 8) = w.toNat.log2 := by omega
    rw [hlogEq]
    have hlt2 : w.toNat < 2 * 2 ^ w.toNat.log2 := by rwa [Nat.mul_comm, ← Nat.pow_succ]
    have hdivLt2 : w.toNat / 2 ^ w.toNat.log2 < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]; simpa [Nat.mul_comm] using hlt2
    have := Nat.div_pos hlo (Nat.pow_pos (by decide)); omega

private theorem sentinel_at_target_not1 {w : BitVec 64} (hw0 : w ≠ 0#64) {k : BitVec 64}
    (hkEq : k.toNat = w.toNat.log2 / 8)
    (hneq1 : w >>> ((8 : BitVec 64).toNat * k.toNat % 2 ^ 64 % 64) &&& 255 ≠ 1) :
    BitVec.ofNat 64 (sentinelByteIdx w) = 8#64 := by
  have htProps := bv64_byte_log2_top_props hw0
  rw [hkEq, bv64_c0_shr_byte_nat w htProps.1] at hneq1
  have hnotMod : w.toNat.log2 % 8 ≠ 0 := fun hmod => hneq1 <| BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      htProps.2.2.mpr hmod]
  simp [sentinelByteIdx, hw0, ite_eq_right hnotMod]

private theorem sentinel_at_target_eq1 {w : BitVec 64} (hw0 : w ≠ 0#64) {k : BitVec 64}
    (hkEq : k.toNat = w.toNat.log2 / 8)
    (heq1 : w >>> ((8 : BitVec 64).toNat * k.toNat % 2 ^ 64 % 64) &&& 255 = 1) :
    BitVec.ofNat 64 (sentinelByteIdx w) = k := by
  have htProps := bv64_byte_log2_top_props hw0
  have htLt := htProps.1
  rw [hkEq, bv64_c0_shr_byte_nat w htLt] at heq1
  have h1 : (w.toNat / 2 ^ (8 * (w.toNat.log2 / 8))) % 256 = 1 := by
    have := congrArg BitVec.toNat heq1
    rwa [BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))] at this
  have hmod : w.toNat.log2 % 8 = 0 := htProps.2.2.mp h1
  have hkbv : k = BitVec.ofNat 64 (w.toNat.log2 / 8) := BitVec.eq_of_toNat_eq <| by
    rw [hkEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp [sentinelByteIdx, ite_eq_right hw0, ite_eq_left hmod, hkbv]

private theorem sentinel_k_eq_target {w : BitVec 64} (hw0 : w ≠ 0#64) {k : BitVec 64}
    (htle : w.toNat.log2 / 8 ≤ k.toNat) (hk7 : k.toNat ≤ 7)
    (hneq0 : w >>> ((8 : BitVec 64).toNat * k.toNat % 2 ^ 64 % 64) &&& 255 ≠ 0) :
    k.toNat = w.toNat.log2 / 8 := by
  by_cases hgt : w.toNat.log2 / 8 < k.toNat
  · exfalso
    have hb := bv64_c0_shr_byte_nat w (by omega : k.toNat < 8)
    rw [bv64_byte_log2_gt_zero hw0 hgt (by omega)] at hb
    exact hneq0 hb
  · omega

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_sentinel_byte_idx`. -/
public theorem lcnf_ffi_sentinel_byte_idx_wp (Γ : Env) :
    ∀ xs m Q X, ffiSentinelByteIdxSpec xs m Q X →
      Func.wp Γ lcnf_ffi_sentinel_byte_idx_body xs m Q X := by
  intro ⟨w, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, lcnf_ffi_sentinel_byte_idx_body, ffiSentinelByteIdxSpec] at hQ ⊢
  change LeanQbe.T.wp _ _ _ _ _
  by_cases hw0 : w = 0#64
  · subst hw0
    sym =>
      fsteps
      all_goals ftactic =>
        first | exact (by simpa [sentinelByteIdx] using hQ) | (exfalso; contradiction)
  · let target : Nat := w.toNat.log2 / 8
    have htProps := bv64_byte_log2_top_props hw0
    have htLt : target < 8 := htProps.1
    sym =>
      fsteps_nogrp
      fstep
      fsteps_nogrp
      ftactic =>
        refine rt_wp_while_state1 (t := i64)
          (proj := fun k : BitVec 64 => k)
          (μ := fun k : BitVec 64 => k.toNat)
          (Inv := fun k m' => m' = m ∧ target ≤ k.toNat ∧ k.toNat ≤ 7)
          ?_ ?_
        · intro L hL
          sym =>
            fsteps
            ftactic =>
              exact ⟨rfl, by rw [show (7 : BitVec 64).toNat = 7 from rfl]; omega, by decide⟩
        · intro L k m' ⟨hmEq, htle, hk7⟩ ih
          rcases hmEq with rfl
          dsimp only [Blocks.get_here]
          sym =>
            fsteps
            · ftactic =>
                have hkEq := sentinel_k_eq_target hw0 htle hk7 (by assumption)
                simpa [sentinel_at_target_not1 hw0 hkEq (by assumption)] using hQ
            · ftactic =>
                have hkEq := sentinel_k_eq_target hw0 htle hk7 (by assumption)
                simpa [sentinel_at_target_eq1 hw0 hkEq (by assumption)] using hQ
            · ftactic =>
                have hkpos : 0 < k.toNat := by assumption
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hkpos)]
                simp [BitVec.toNat_ofNat]; omega
            · ftactic =>
                have hkpos : 0 < k.toNat := by assumption
                have heq0 : w >>> ((8 : BitVec 64).toNat * k.toNat % 2 ^ 64 % 64) &&& 255 = 0 :=
                  by assumption
                have hgt : target < k.toNat := by
                  by_cases heqt : k.toNat = target
                  · exfalso
                    rw [heqt, bv64_c0_shr_byte_nat w htLt] at heq0
                    have h0 := congrArg BitVec.toNat heq0
                    rw [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl,
                      Nat.mod_eq_of_lt
                        (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))] at h0
                    exact htProps.2.1 h0
                  · omega
                refine ⟨rfl, ?_, ?_⟩ <;>
                  (rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hkpos)]
                   simp [BitVec.toNat_ofNat]; omega)
            · ftactic =>
                have hnotPos : ¬ 0 < k.toNat := by assumption
                have hkEq : k.toNat = w.toNat.log2 / 8 := by dsimp only [target] at htle; omega
                simpa [sentinel_at_target_not1 hw0 hkEq (by assumption)] using hQ
            · ftactic =>
                have hnotPos : ¬ 0 < k.toNat := by assumption
                have hkEq : k.toNat = w.toNat.log2 / 8 := by dsimp only [target] at htle; omega
                rwa [← sentinel_at_target_eq1 hw0 hkEq (by assumption)]

private theorem mpzMeta_shr32_of_obj (o : LcnfObj) (hcap : o.cap < 2 ^ 32)
    (harr : o.arrSize < 2 ^ 32) :
    (o.mpzMeta >>> 32) = BitVec.ofNat 64 o.arrSize := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  have hm : o.mpzMeta = BitVec.ofNat 64 o.cap ||| (BitVec.ofNat 64 o.arrSize <<< 32) := rfl
  rw [hm]
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat]
  by_cases hi32 : i < 32
  · have hcf : o.cap.testBit (32 + i) = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hcap (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [show i < 64 by omega, show 32 + i < 64 by omega, hcf]
  · have haf : o.arrSize.testBit i = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le harr (Nat.pow_le_pow_right (by decide) (by omega)))
    have hnot : ¬ (32 + i < 64) := by omega
    by_cases hi64 : i < 64 <;> simp [hi64, haf, hnot]

private theorem sentinelByteIdx_le_8 (w : BitVec 64) : sentinelByteIdx w ≤ 8 := by
  unfold sentinelByteIdx
  split
  · decide
  · next hne =>
    have hnz : w.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
    have hlog : w.toNat.log2 < 64 := (Nat.log2_lt hnz).mpr w.isLt
    split <;> omega

private theorem sentinelByteIdx_tagged_iff {val : Nat} (hlt : val < 2 ^ 63) :
    let k := sentinelByteIdx (BitVec.ofNat 64 val)
    match bytesOfNatS val with
    | some bs => k < 8 ∧ k = bs.length
    | none => 8 ≤ k := by
  by_cases h0 : val = 0
  · subst h0; simp [sentinelByteIdx, bytesOfNatS]
  · have hpos : 0 < val := Nat.pos_of_ne_zero h0
    have hbv : BitVec.ofNat 64 val ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact h0 this
    have hlogLt : val.log2 < 63 := (Nat.log2_lt h0).mpr hlt
    have htoNat : (BitVec.ofNat 64 val).toNat = val := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold sentinelByteIdx bytesOfNatS
    rw [ite_eq_right hbv, htoNat]
    by_cases hmod : val.log2 % 8 = 0
    · rw [ite_eq_left hmod, ite_eq_left ⟨hpos, hmod⟩]
      simp [natToBytesLE_length]; omega
    · have hnot : ¬ (0 < val ∧ val.log2 % 8 = 0) := fun ⟨_, hm⟩ => hmod hm
      rw [ite_eq_right hmod, ite_eq_right hnot]; omega

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_nat_bytes_len`. -/
public theorem lcnf_ffi_nat_bytes_len_wp (Γ : Env)
    (hSent : Γ.Has "lcnf_ffi_sentinel_byte_idx" ffiSentinelByteIdxSpec) :
    ∀ xs m Q X, ffiNatBytesLenSpec xs m Q X →
      Func.wp Γ lcnf_ffi_nat_bytes_len_body xs m Q X := by
  intro ⟨a, ⟨⟩⟩ m Q X ⟨val, objs, R, hrep, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_nat_bytes_len_body]
  change LeanQbe.T.wp _ _ _ _ _
  by_cases hsmall : val < 2 ^ 63
  · rw [RtNatRep, ite_eq_left hsmall] at hrep
    subst hrep
    obtain ⟨hand1, hshr1⟩ := boxNat_and1_shr1 hsmall
    sym =>
      fsteps
      ftactic =>
        refine wp_call_of_spec _ _ (hSent _ _ _ _ ?_)
        dsimp only [ffiSentinelByteIdxSpec, vals, Tup.map, Arg.val]
        rw [hshr1]
        have hspec := sentinelByteIdx_tagged_iff hsmall
        have hle8 := sentinelByteIdx_le_8 (BitVec.ofNat 64 val)
        have hkMod : (BitVec.ofNat 64 (sentinelByteIdx (BitVec.ofNat 64 val))).toNat =
            sentinelByteIdx (BitVec.ofNat 64 val) := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        cases hbs : bytesOfNatS val with
        | none =>
          rw [hbs] at hspec hPost; dsimp only at hspec hPost
          sym =>
            fsteps
            all_goals ftactic =>
              first
                | exact hPost
                | (exfalso
                   have hc : sentinelByteIdx (BitVec.ofNat 64 val) % 2 ^ 64 <
                       (8 : BitVec 64).toNat := by assumption
                   rw [Nat.mod_eq_of_lt (by omega), show (8 : BitVec 64).toNat = 8 from rfl] at hc
                   omega)
        | some bs =>
          rw [hbs] at hspec hPost; dsimp only at hspec hPost
          sym =>
            fsteps
            all_goals ftactic =>
              first
                | (rw [hspec.2]; exact hPost)
                | (exfalso
                   have hc : ¬ sentinelByteIdx (BitVec.ofNat 64 val) % 2 ^ 64 <
                       (8 : BitVec 64).toNat := by assumption
                   rw [Nat.mod_eq_of_lt (by omega), show (8 : BitVec 64).toNat = 8 from rfl] at hc
                   omega)
  · rw [RtNatRep, ite_eq_right hsmall] at hrep
    rcases hrep with ⟨heven, obj, hmem, haddr, hcanon⟩
    subst haddr
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
    rw [lcnfHeap_focus objs hidx] at hm
    have hwf := hcanon.1
    have htag : objs[idx].tag = mpzTag := hcanon.2.1
    have harrLen : objs[idx].arrSize = objs[idx].limbs.length := hcanon.2.2.2.1
    have hge1 : 1 ≤ objs[idx].limbs.length := hcanon.2.2.2.2.1
    have hleMax : objs[idx].limbs.length ≤ ffiMpzMaxLimbs := hcanon.2.2.2.2.2.1
    have hcap32 : objs[idx].cap < 2 ^ 32 := by
      have htagWf := hwf.2.2.2.2.2.2.2.2.2
      simp only [htag, mpzTag, closureTag, arrayTag, sarrayTag, stringTag,
        show (250 : Nat) ≠ 245 by decide, show (250 : Nat) ≠ 246 by decide,
        show (250 : Nat) ≠ 248 by decide, show (250 : Nat) ≠ 249 by decide, ↓reduceIte] at htagWf
      have : objs[idx].cap ≤ 33554429 := htagWf.2.1
      omega
    have harr32 : objs[idx].arrSize < 2 ^ 32 := by
      rw [harrLen]; unfold ffiMpzMaxLimbs at hleMax; omega
    have hmeta : (objs[idx].mpzMeta >>> 32) = BitVec.ofNat 64 objs[idx].limbs.length := by
      rw [← harrLen]; exact mpzMeta_shr32_of_obj objs[idx] hcap32 harr32
    have hlimLt : objs[idx].limbs.length < 2 ^ 64 := by unfold ffiMpzMaxLimbs at hleMax; omega
    have hne : objs[idx].limbs ≠ [] := fun h => by simp [h] at hge1
    have htopEq : objs[idx].limbs[objs[idx].limbs.length - 1]'(by omega) =
        objs[idx].limbs.getLast! := by rw [list_getLast!_eq_getLast _ hne, List.getLast_eq_getElem]
    have hspec := sentinelByteIdx_mpz_spec hcanon
    rw [lcnfObjMem_mpz_eq htag] at hm
    have hmeta' : objs[idx].mpzMeta >>> (OfNat.ofNat 32 : Nat) =
        BitVec.ofNat 64 objs[idx].limbs.length := hmeta
    have hdiv : objs[idx].mpzMeta.toNat / 2 ^ (OfNat.ofNat 32 : Nat) = objs[idx].limbs.length := by
      rw [show (OfNat.ofNat 32 : Nat) = 32 from rfl, ← Nat.shiftRight_eq_div_pow,
        ← BitVec.toNat_ushiftRight, hmeta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlimLt]
    have hdivLe :
        objs[idx].mpzMeta.toNat / 2 ^ (OfNat.ofNat 32 : Nat) ≤ (33554429 : BitVec 64).toNat := by
      rw [hdiv, show (33554429 : BitVec 64).toNat = 33554429 from rfl]
      unfold ffiMpzMaxLimbs at hleMax; exact hleMax
    have hidxEq : ((objs[idx].mpzMeta >>> 32 - 1#64) * 8#64).toNat / 8 =
        objs[idx].limbs.length - 1 := by
      rw [hmeta]
      have hleBv : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 objs[idx].limbs.length := by
        rw [BitVec.le_def, show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlimLt]
        exact hge1
      have hsub : (BitVec.ofNat 64 objs[idx].limbs.length - 1#64 : BitVec 64).toNat =
          objs[idx].limbs.length - 1 := by
        rw [BitVec.toNat_sub_of_le hleBv, show (1#64 : BitVec 64).toNat = 1 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlimLt]
      rw [BitVec.toNat_mul, hsub, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by unfold ffiMpzMaxLimbs at hleMax; omega)]
      omega
    sym =>
      fsteps
      ftactic =>
        refine wp_call_of_spec _ _ (hSent _ _ _ _ ?_)
        dsimp only [ffiSentinelByteIdxSpec, vals, Tup.map, Arg.val]
        simp only [hidxEq, htopEq]
        have hle8 := sentinelByteIdx_le_8 objs[idx].limbs.getLast!
        cases hbs : bytesOfNatS val with
        | none =>
          rw [hbs] at hPost; dsimp only at hPost
          have hge8 : 8 ≤ sentinelByteIdx objs[idx].limbs.getLast! := by
            by_cases hlt : sentinelByteIdx objs[idx].limbs.getLast! < 8
            · obtain ⟨bs, hbs'⟩ := hspec.1.mp hlt; rw [hbs] at hbs'; nomatch hbs'
            · omega
          have huge : (8 : BitVec 64).toNat ≤
              (BitVec.ofNat 64 (sentinelByteIdx objs[idx].limbs.getLast!)).toNat := by
            rw [show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : sentinelByteIdx objs[idx].limbs.getLast! < 2 ^ 64)]
            exact hge8
          sym => fsteps
        | some bs =>
          rw [hbs] at hPost; dsimp only at hPost
          obtain ⟨hlt8, hlenEq⟩ := hspec.2 bs hbs
          have hlt64 : (BitVec.ofNat 64 (sentinelByteIdx objs[idx].limbs.getLast!)).toNat <
              (8 : BitVec 64).toNat := by
            rw [show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : sentinelByteIdx objs[idx].limbs.getLast! < 2 ^ 64)]
            exact hlt8
          have hsum : 8 * (BitVec.ofNat 64 objs[idx].limbs.length - 1) +
                BitVec.ofNat 64 (sentinelByteIdx objs[idx].limbs.getLast!) =
                BitVec.ofNat 64 bs.length := by rw [← hlenEq]; wnf_omega
          sym =>
            fsteps
            ftactic => rw [hmeta', hsum]; exact hPost

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_nat_bytes_ptr`. -/
public theorem lcnf_ffi_nat_bytes_ptr_wp (Γ : Env) :
    ∀ xs m Q X, ffiNatBytesPtrSpec xs m Q X →
      Func.wp Γ lcnf_ffi_nat_bytes_ptr_body xs m Q X := by
  intro ⟨rt, a, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_ffi_nat_bytes_ptr_body, ffiNatBytesPtrSpec] at hPre ⊢
  change LeanQbe.T.wp _ _ _ _ _
  by_cases hodd : (a &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hodd] at hPre
    rcases hPre with ⟨scr, scrLimbs, R, hcapLt, hm, hPost⟩
    by_cases hfail : scr = 0#64 ∨ scrLimbs.length = 0
    · rw [ite_eq_left hfail] at hPost
      sym =>
        fsteps
        all_goals ftactic =>
          first
            | exact hPost
            | (exfalso; exact hodd ‹(a &&& 1#64) = 0#64›)
            | (exfalso
               rcases hfail with rfl | h0
               · exact ‹(0#64 : BitVec 64) ≠ 0› rfl
               · apply ‹BitVec.ofNat 64 scrLimbs.length ≠ 0›; rw [h0]; rfl)
    · rw [ite_eq_right hfail] at hPost
      have hscrNz : scr ≠ 0#64 := fun h => hfail (Or.inl h)
      have hlenPos : 0 < scrLimbs.length := Nat.pos_of_ne_zero fun h0 => hfail (Or.inr h0)
      rcases scrLimbs with _ | ⟨w0, tl⟩
      · simp at hlenPos
      · rw [array64_cons] at hm
        sym =>
          fsteps
          all_goals ftactic =>
            first
              | (try apply hPost
                 rw [List.set_cons_zero, array64_cons]
                 framecalc [-FC.cell64_eq_bytes])
              | (exfalso; c0_grind)
  · rw [ite_eq_right hodd] at hPre
    have heven : (a &&& 1#64) = 0#64 := Classical.not_not.mp hodd
    sym =>
      fsteps
      all_goals ftactic =>
        first | exact hPre | (exfalso; exact ‹(a &&& 1#64) ≠ 0› heven)

/-! ## 5. Sentineled-`Nat` Construction & Round-Trip WPs -/

private theorem cell_i8_0_eq (a : BitVec 64) : cell (t := i8) a 0#8 = bytes a [(0 : UInt8)] := rfl
private theorem cell_i8_1_eq (a : BitVec 64) : cell (t := i8) a 1#8 = bytes a [(1 : UInt8)] := rfl

private theorem bv64_or_byte_shift {a k b : Nat} (hk : k < 8) (ha : a < 2 ^ (8 * k))
    (hb : b < 256) :
    (BitVec.ofNat 64 a ||| (BitVec.ofNat 64 b <<< (8#64 * BitVec.ofNat 64 k))) =
      BitVec.ofNat 64 (a + 2 ^ (8 * k) * b) := by
  have ha64 : a < 2 ^ 64 := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
  have hb64 : b < 2 ^ 64 := Nat.lt_trans hb (by decide)
  have hsum64 : a + 2 ^ (8 * k) * b < 2 ^ 64 := by
    have hmul : 2 ^ (8 * k) * b ≤ 2 ^ (8 * k) * 255 := Nat.mul_le_mul_left _ (by omega)
    have hpow : 2 ^ (8 * (k + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    have h256 : 2 ^ (8 * k) * 256 = 2 ^ (8 * (k + 1)) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, show (2 ^ 8 : Nat) = 256 by decide]
    omega
  have hsh : (8#64 * BitVec.ofNat 64 k).toNat = 8 * k := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (8 : Nat) % 2 ^ 64 = 8 by decide, show k % 2 ^ 64 = k by omega,
      Nat.mod_eq_of_lt (by omega)]
  have hand : (BitVec.ofNat 64 a &&&
      (BitVec.ofNat 64 b <<< (8#64 * BitVec.ofNat 64 k))) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    rw [show (BitVec.ofNat 64 b <<< (8#64 * BitVec.ofNat 64 k)) =
        BitVec.ofNat 64 b <<< (8#64 * BitVec.ofNat 64 k).toNat from rfl,
      BitVec.getLsbD_shiftLeft, hsh]
    by_cases hi8 : i < 8 * k
    · simp [show ¬ (8 * k ≤ i) by omega]
    · have haBit : (BitVec.ofNat 64 a).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        have hlt : a < 2 ^ i := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
        simp [hi, Nat.testBit_lt_two_pow hlt]
      simp [haBit]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand]
  apply BitVec.eq_of_toNat_eq
  have hmul64 : 2 ^ (8 * k) * b < 2 ^ 64 := by omega
  rw [BitVec.toNat_add,
    show (BitVec.ofNat 64 b <<< (8#64 * BitVec.ofNat 64 k)) =
      BitVec.ofNat 64 b <<< (8#64 * BitVec.ofNat 64 k).toNat from rfl,
    BitVec.toNat_shiftLeft, hsh, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hb64, Nat.shiftLeft_eq,
    Nat.mul_comm b (2 ^ (8 * k)), Nat.mod_eq_of_lt hmul64, Nat.mod_eq_of_lt hsum64]

private theorem bv64_or_sentinel_shift {a k : Nat} (hk : k ≤ 7) (ha : a < 2 ^ (8 * k)) :
    (BitVec.ofNat 64 a ||| (1#64 <<< (8#64 * BitVec.ofNat 64 k))) =
      BitVec.ofNat 64 (2 ^ (8 * k) + a) := by
  simpa [Nat.mul_one, Nat.add_comm] using
    bv64_or_byte_shift (a := a) (k := k) (b := 1) (by omega) ha (by decide)

private theorem bv64_shl1_or1_boxNat {n : Nat} (hn : n < 2 ^ 63) :
    ((BitVec.ofNat 64 n <<< 1#64) ||| 1#64) = boxNat n := by
  have hand : ((BitVec.ofNat 64 n <<< 1#64) &&& 1#64) = 0#64 :=
    (BvBits.bv_and_bit_eq_zero_iff _ (k := 0) (by decide)).mpr (by simp [BitVec.shiftLeft_eq'])
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
    BvBits.bv_toNat_ofNat_lt (by omega : n < 2 ^ 64),
    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.pow_one,
    Nat.mod_eq_of_lt (by omega : n * 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n * 2 + 1 < 2 ^ 64)]
  unfold boxNat
  rw [BvBits.bv_toNat_ofNat_lt (by omega : 2 * n + 1 < 2 ^ 64)]; omega

private theorem limbsVal_lt_pow_of_last_zero :
    ∀ (xs : List (BitVec 64)), xs ≠ [] → xs.getLast! = 0#64 →
      limbsVal xs < 2 ^ (64 * (xs.length - 1))
  | [], hne, _ => absurd rfl hne
  | [x], _, hlast => by
    have hx : x = 0#64 := by simpa [List.getLast!] using hlast
    simp [hx, limbsVal]
  | x :: y :: ys, _, hlast => by
    have hne1 : x :: y :: ys ≠ [] := by simp
    have hne' : y :: ys ≠ [] := by simp
    have hlast' : (y :: ys).getLast! = 0#64 := by
      rw [list_getLast!_eq_getLast _ hne1, List.getLast_cons hne'] at hlast
      rwa [list_getLast!_eq_getLast _ hne']
    have ih := limbsVal_lt_pow_of_last_zero (y :: ys) hne' hlast'
    have hx := x.isLt
    have hpow : 2 ^ (64 * ((x :: y :: ys).length - 1)) =
        2 ^ 64 * 2 ^ (64 * ((y :: ys).length - 1)) := by
      rw [show 64 * ((x :: y :: ys).length - 1) = 64 + 64 * ((y :: ys).length - 1) by simp; omega,
        Nat.pow_add]
    rw [limbsVal_cons, hpow]; omega

private theorem mkMpzNatObj_canon_of_natOfBytesS {p : BitVec 64} {srcData : List UInt8}
    {limbs : List (BitVec 64)}
    (hp0 : p ≠ 0#64) (hp8 : p.toNat % 8 = 0)
    (hge8 : 8 ≤ srcData.length) (hlenMax : srcData.length ≤ ffiNatMaxBytes)
    (hlimbsLen : limbs.length = natSLimbCount srcData.length)
    (hval : limbsVal limbs = natOfBytesS srcData) :
    RtMpzNatCanon (mkMpzNatObj p limbs) (natOfBytesS srcData) ∧
      MpzCanon (mkMpzNatObj p limbs) := by
  have hn1 : 1 ≤ limbs.length := by rw [hlimbsLen]; unfold natSLimbCount; omega
  have hne : limbs ≠ [] := fun h => by simp [h] at hn1
  have hnMax : limbs.length ≤ ffiMpzMaxLimbs := by
    rw [hlimbsLen]; fsimp [ffiBoundDefs] at hlenMax ⊢; omega
  have hlast : limbs.getLast! ≠ 0#64 := by
    intro hz
    have hlt := limbsVal_lt_pow_of_last_zero limbs hne hz
    have hpow : 64 * (limbs.length - 1) ≤ 8 * srcData.length := by
      rw [hlimbsLen]; unfold natSLimbCount; omega
    have hlb := Nat.le_trans (Nat.pow_le_pow_right (by decide) hpow) (natOfBytesS_bounds srcData).1
    rw [hval] at hlt; omega
  have htb : (mkMpzNatObj p limbs).totalBytes = 16 + 8 * limbs.length := by
    simp [LcnfObj.totalBytes, mkMpzNatObj, mpzTag, arrayTag, sarrayTag, stringTag]
  have hwf : (mkMpzNatObj p limbs).Wf := by
    refine ⟨hp0, hp8, by dsimp [mkMpzNatObj]; decide, by dsimp [mkMpzNatObj]; decide,
      by dsimp [mkMpzNatObj]; decide, by simp [mkMpzNatObj, mpzTag], ?_, ?_, ?_, ?_⟩
    · rw [htb]; unfold rtMinObjBytes; omega
    · rw [htb]; fsimp [ffiBoundDefs] at hnMax ⊢; omega
    · rw [htb]; omega
    · simp only [mkMpzNatObj, mpzTag, closureTag, arrayTag, sarrayTag, stringTag,
        show (250 : Nat) ≠ 245 by decide, show (250 : Nat) ≠ 246 by decide,
        show (250 : Nat) ≠ 248 by decide, show (250 : Nat) ≠ 249 by decide, ↓reduceIte]
      have hM : limbs.length ≤ 33554429 := by unfold ffiMpzMaxLimbs at hnMax; exact hnMax
      exact ⟨trivial, hM, by omega⟩
  refine ⟨⟨hwf, rfl, rfl, rfl, hn1, hnMax, hlast, hval, natOfBytesS_ge_2p63 hge8⟩,
    ⟨hp0, hp8, by dsimp [mkMpzNatObj]; decide, by dsimp [mkMpzNatObj]; decide,
      rfl, rfl, rfl, by dsimp [mkMpzNatObj]; omega, ?_⟩⟩
  dsimp [mkMpzNatObj]; unfold ffiMpzMaxLimbs at hnMax; omega

private theorem ffi_alloc_split_2cells {p : BitVec 64} {n : Nat} {RT Rest : Mem 64 → Prop}
    {m1 : Mem 64} (hn : 16 + n ≤ 2 ^ 64) (hm1 : (RT ⋆ region p (16 + n) ⋆ Rest) m1) :
    ∃ w0 w1 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ region (p + 16#64) n ⋆ RT ⋆ Rest) m1 := by
  obtain ⟨w0, w1, h⟩ := region_to_2cells_rem_ffi (by omega) hn
    (fperm!% hm1 : (region p (16 + n) ⋆ (RT ⋆ Rest)) m1)
  exact ⟨w0, w1, by simpa only [Nat.add_sub_cancel_left] using (fperm!% h :
    (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ region (p + 16#64) (16 + n - 16) ⋆ RT ⋆ Rest) m1)⟩

private theorem ffi_copy_pre {p : BitVec 64} {n : Nat} {w0 w1 : BitVec 64}
    {srcPtr : BitVec 64} {srcData : List UInt8} {RT R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ (region (p + 16#64) n ⋆
      (RT ⋆ (bytes srcPtr srcData ⋆ R))))) m) :
    (bytes srcPtr srcData ⋆ region (p + 16#64) n ⋆
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ RT ⋆ R)) m := by
  framecalc [-FC.cell64_eq_bytes, -FC.region_open]

private theorem ffi_pad_init_mem {p len : BitVec 64} {totalB : Nat}
    {srcData : List UInt8} {hdr metaW srcPtr : BitVec 64}
    {RT R : Mem 64 → Prop} {m : Mem 64}
    (hlen : srcData.length = len.toNat) (h1 : (len + 1#64).toNat = len.toNat + 1)
    (hm : (cell (t := i8) (p + 16#64 + len) 1#8 ⋆
      (region (p + 16#64 + (len + 1#64)) (totalB - len.toNat - 1) ⋆
        (bytes (p + 16#64) srcData ⋆ (cell64 p hdr ⋆ (cell64 (p + 8#64) metaW ⋆
          (RT ⋆ (bytes srcPtr srcData ⋆ R))))))) m) :
    (bytes (p + 16#64) (srcData ++ [1] ++ List.replicate ((len + 1#64).toNat - len.toNat - 1) 0) ⋆
      region (p + 16#64 + (len + 1#64)) (totalB - (len + 1#64).toNat) ⋆
      cell64 p hdr ⋆ cell64 (p + 8#64) metaW ⋆ RT ⋆ bytes srcPtr srcData ⋆ R) m := by
  have hlenBv : BitVec.ofNat 64 srcData.length = len := by rw [hlen]; wnf_omega
  rw [h1, show len.toNat + 1 - len.toNat - 1 = 0 by omega, List.replicate_zero, List.append_nil]
  rw [← hlenBv] at hm
  framecalc [-FC.cell_i8_eq_bytes, cell_i8_1_eq, ← FC.bytes_append_imp,
    -FC.cell64_eq_bytes, -FC.region_open]

private theorem ffi_pad_pop_byte_init {p len : BitVec 64} {totalB : Nat} {bs : List UInt8}
    {hdr metaW srcPtr : BitVec 64} {srcData : List UInt8} {RT R : Mem 64 → Prop} {m : Mem 64}
    (hlt : len.toNat < totalB) (htot : totalB ≤ 2 ^ 64)
    (hm : (bytes srcPtr srcData ⋆ bytes (p + 16#64) bs ⋆
      region (p + 16#64 + len) (totalB - len.toNat) ⋆
      (cell64 p hdr ⋆ cell64 (p + 8#64) metaW ⋆ RT ⋆ R)) m) :
    ∃ b0 : BitVec 8,
      (cell (t := i8) (p + 16#64 + len) b0 ⋆
        region (p + 16#64 + (len + 1#64)) (totalB - len.toNat - 1) ⋆
        bytes (p + 16#64) bs ⋆ cell64 p hdr ⋆ cell64 (p + 8#64) metaW ⋆
        RT ⋆ bytes srcPtr srcData ⋆ R) m := by
  framecalc [-FC.cell64_eq_bytes]

private theorem ffi_pad_pop_byte {p pad : BitVec 64} {totalB : Nat} {bs : List UInt8}
    {hdr metaW srcPtr : BitVec 64} {srcData : List UInt8} {RT R : Mem 64 → Prop} {m : Mem 64}
    (hlt : pad.toNat < totalB) (htot : totalB ≤ 2 ^ 64)
    (hm : (bytes (p + 16#64) bs ⋆ region (p + 16#64 + pad) (totalB - pad.toNat) ⋆
      cell64 p hdr ⋆ cell64 (p + 8#64) metaW ⋆ RT ⋆ bytes srcPtr srcData ⋆ R) m) :
    ∃ b0 : BitVec 8,
      (cell (t := i8) (p + 16#64 + pad) b0 ⋆
        region (p + 16#64 + (pad + 1)) (totalB - pad.toNat - 1) ⋆
        bytes (p + 16#64) bs ⋆ cell64 p hdr ⋆ cell64 (p + 8#64) metaW ⋆
        RT ⋆ bytes srcPtr srcData ⋆ R) m := by
  framecalc [-FC.cell64_eq_bytes]

private theorem ffi_pad_step_mem {p pad : BitVec 64} {totalB : Nat} {bs : List UInt8}
    {hdr metaW srcPtr : BitVec 64} {srcData : List UInt8} {RT R : Mem 64 → Prop} {m : Mem 64}
    (hbsLen : bs.length = pad.toNat) (hpad1 : (pad + 1 : BitVec 64).toNat = pad.toNat + 1)
    (hm : (cell (t := i8) (p + 16#64 + pad) 0#8 ⋆
      (region (p + 16#64 + (pad + 1)) (totalB - pad.toNat - 1) ⋆
        (bytes (p + 16#64) bs ⋆ (cell64 p hdr ⋆ (cell64 (p + 8#64) metaW ⋆
          (RT ⋆ (bytes srcPtr srcData ⋆ R))))))) m) :
    (bytes (p + 16#64) (bs ++ [0]) ⋆
      region (p + 16#64 + (pad + 1#64)) (totalB - (pad + 1#64).toNat) ⋆
      cell64 p hdr ⋆ cell64 (p + 8#64) metaW ⋆ RT ⋆ bytes srcPtr srcData ⋆ R) m := by
  have hpadBv : BitVec.ofNat 64 bs.length = pad := by rw [hbsLen]; wnf_omega
  rw [← hpadBv] at hm
  change (bytes (p + 16#64) (bs ++ [0]) ⋆
      region (p + 16#64 + (pad + 1)) (totalB - (pad + 1 : BitVec 64).toNat) ⋆
      cell64 p hdr ⋆ cell64 (p + 8#64) metaW ⋆ RT ⋆ bytes srcPtr srcData ⋆ R) m
  rw [hpad1]
  framecalc [-FC.cell_i8_eq_bytes, cell_i8_0_eq, ← FC.bytes_append_imp,
    -FC.cell64_eq_bytes, -FC.region_open]

private theorem ffi_mpz_mem_fold {p srcPtr : BitVec 64} {limbs : List (BitVec 64)}
    {fullBs srcData : List UInt8} {k : Nat} {metaW : BitVec 64}
    {RT R : Mem 64 → Prop} {m : Mem 64}
    (harr : bytes (p + 16#64) fullBs = array64 (p + 16#64) limbs)
    (hmeta : metaW = (BitVec.ofNat 64 k ||| (BitVec.ofNat 64 k <<< 32)))
    (hk : limbs.length = k)
    (hm : (bytes (p + 16#64) fullBs ⋆ Std.ExtHashMap.emp ⋆
      cell64 p mpzHeaderWord ⋆ cell64 (p + 8#64) metaW ⋆
      RT ⋆ bytes srcPtr srcData ⋆ R) m) :
    (RT ⋆
      (cell64 p mpzHeaderWord ⋆
        cell64 (p + 8#64)
          (BitVec.ofNat 64 limbs.length ||| (BitVec.ofNat 64 limbs.length <<< 32)) ⋆
        array64 (p + 16#64) limbs) ⋆
      bytes srcPtr srcData ⋆ R) m := by
  subst hmeta; rw [← hk, harr] at hm
  framecalc [-FC.cell64_eq_bytes, -FC.region_open]

private theorem ffi_nat_of_bytes_small_wp (Γ : Env)
    {rt srcPtr len : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {srcData : List UInt8} {RT R : Mem 64 → Prop}
    (hlen : srcData.length = len.toNat) (hle7 : len.toNat ≤ 7)
    (hm : (RT ⋆ bytes srcPtr srcData ⋆ R) m)
    (hPost : Q (boxNat (natOfBytesS srcData), ()) m) :
    Func.wp Γ lcnf_ffi_nat_of_bytes_body (rt, srcPtr, len, ()) m Q X := by
  dsimp only [Func.wp, lcnf_ffi_nat_of_bytes_body]
  change LeanQbe.T.wp _ _ _ _ _
  sym =>
    fsteps_nogrp
    all_goals ftactic =>
      first
        | (exfalso; c0_grind)
        | (refine rt_wp_while_state
             (proj := fun k : Nat => (BitVec.ofNat 64 (bytesToNatLE (srcData.take k)),
               BitVec.ofNat 64 k, ()))
             (μ := fun k : Nat => len.toNat - k)
             (Inv := fun k m' => m' = m ∧ k ≤ len.toNat)
             ?_ ?_
           · intro L hL; exact hL 0 m ⟨rfl, Nat.zero_le _⟩
           · intro L k m' ⟨hmEq, hkLe⟩ ih
             rcases hmEq with rfl
             dsimp only [Blocks.get_here]
             by_cases hltNat : k < len.toNat
             · have hltSrc : k < srcData.length := by omega
               have hkbv : (BitVec.ofNat 64 k).toNat = k := by
                 rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
               sym =>
                 fsteps
                 all_goals ftactic =>
                   first
                     | (exfalso; c0_grind)
                     | (simp +zetaDelta only [fc_ofInt_ofBytes_take1_eq srcData k hltSrc]
                        have htake : srcData.take (k + 1) = srcData.take k ++ [srcData[k]] := by
                          rw [List.take_add_one, List.getElem?_eq_getElem hltSrc,
                            Option.toList_some]
                        have hbytesSum : bytesToNatLE (srcData.take (k + 1)) =
                            bytesToNatLE (srcData.take k) + 2 ^ (8 * k) * srcData[k].toNat := by
                          rw [htake, bytesToNatLE_append, List.length_take_of_le (by omega),
                            bytesToNatLE_cons, bytesToNatLE_nil, Nat.mul_zero, Nat.add_zero]
                        have hvLt : bytesToNatLE (srcData.take k) < 2 ^ (8 * k) := by
                          have := bytesToNatLE_lt (srcData.take k)
                          rwa [List.length_take_of_le (by omega)] at this
                        rw [bv8_zext_setWidth64]
                        have h8k' : (8 * BitVec.ofNat 64 k : BitVec 64).toNat = 8 * k := by
                          rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl, hkbv,
                            Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]
                        have hshEqk : (BitVec.ofNat 64 srcData[k].toNat <<<
                            ((8 * BitVec.ofNat 64 k : BitVec 64).toNat % 64)) =
                            (BitVec.ofNat 64 srcData[k].toNat <<<
                              (8#64 * BitVec.ofNat 64 k)) := by
                          rw [BitVec.shiftLeft_eq',
                            show (8#64 * BitVec.ofNat 64 k).toNat = 8 * k from h8k',
                            h8k', Nat.mod_eq_of_lt (by omega : 8 * k < 64)]
                        rw [hshEqk, bv64_or_byte_shift (by omega) hvLt srcData[k].toNat_lt,
                          ← hbytesSum,
                          show (BitVec.ofNat 64 k + 1 : BitVec 64) =
                            BitVec.ofNat 64 (k + 1) from (BitVec.ofNat_add k 1).symm]
                        exact ih (k + 1) _ (by omega) ⟨rfl, by omega⟩)
             · have hkEq : k = len.toNat := by omega
               subst hkEq
               have hkbv : (BitVec.ofNat 64 len.toNat).toNat = len.toNat := by
                 rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
               sym =>
                 fsteps
                 all_goals ftactic =>
                   first
                     | (exfalso; c0_grind)
                     | (rw [← hlen, List.take_length]
                        have h8len : (8 * len : BitVec 64).toNat % 64 = 8 * srcData.length := by
                          rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl, ← hlen,
                            Nat.mod_eq_of_lt (by omega : 8 * srcData.length < 2 ^ 64),
                            Nat.mod_eq_of_lt (by omega : 8 * srcData.length < 64)]
                        have hor := bv64_or_sentinel_shift (a := bytesToNatLE srcData)
                          (k := srcData.length) (by omega) (bytesToNatLE_lt srcData)
                        have hshEq : (1 : BitVec 64) <<< (8 * srcData.length) =
                            1#64 <<< (8#64 * BitVec.ofNat 64 srcData.length) := by
                          rw [BitVec.shiftLeft_eq']; congr 1
                          rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                            BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by omega : srcData.length < 2 ^ 64),
                            Nat.mod_eq_of_lt (by omega : 8 * srcData.length < 2 ^ 64)]
                        rw [h8len, hshEq, hor]
                        change Q (((BitVec.ofNat 64 (natOfBytesS srcData) <<< 1#64) |||
                          1#64), ()) m'
                        rw [bv64_shl1_or1_boxNat (natOfBytesS_lt_2p63 (by omega))]
                        exact hPost))

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_nat_of_bytes`. -/
public theorem lcnf_ffi_nat_of_bytes_wp (Γ : Env)
    (hAlloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec)
    (hCopy : Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec) :
    ∀ xs m Q X, ffiNatOfBytesSpec xs m Q X →
      Func.wp Γ lcnf_ffi_nat_of_bytes_body xs m Q X := by
  intro ⟨rt, srcPtr, len, ⟨⟩⟩ m Q X ⟨st, srcData, R, hlen, hm, hPost⟩
  by_cases hle7 : len.toNat ≤ 7
  · rw [ite_eq_left hle7] at hPost
    exact ffi_nat_of_bytes_small_wp Γ hlen hle7 hm hPost
  · dsimp only [Func.wp, lcnf_ffi_nat_of_bytes_body]
    change LeanQbe.T.wp _ _ _ _ _
    rw [ite_eq_right hle7] at hPost
    have hgt7 : 7 < len.toNat := Nat.lt_of_not_le hle7
    have hnlimbsEq := ffi_nat_nlimbs_bv len
    have hszDiv : natSAllocBytes len.toNat = 16 + 8 * (len.toNat / 8 + 1) := by
      unfold natSAllocBytes natSLimbCount; rw [ite_eq_right hle7]
    by_cases hvalid : len.toNat ≤ ffiNatMaxBytes ∧ natSAllocBytes len.toNat ≤ st.rem
    · rw [ite_eq_left hvalid] at hPost
      have hmax := hvalid.1
      have hszEq : natSAllocBytes len.toNat = 16 + 8 * natSLimbCount len.toNat := hszDiv
      have hszLt : natSAllocBytes len.toNat < rtMaxObjBytes := by
        rw [hszEq]; fsimp [ffiBoundDefs] at hmax ⊢; omega
      have hszLo : rtMinObjBytes ≤ natSAllocBytes len.toNat := by
        rw [hszEq]; fsimp [ffiBoundDefs]; omega
      have hszAlign : align8 (natSAllocBytes len.toNat) = natSAllocBytes len.toNat := by
        rw [hszEq]; unfold align8; omega
      have hszBv := ffi_nat_sz_bv len hmax hgt7
      sym =>
        fsteps
        all_goals ftactic =>
          first
            | (exfalso
               have := st.curLeEnd; have := ffi_sub_rem st
               unfold ffiNatMaxBytes at hmax hvalid
               c0_grind)
            | (refine wp_call_of_spec _ _ (hAlloc _ _ _ _ ?_)
               dsimp only [lcnfAllocRemSpec, vals, Tup.map, Arg.val]
               rw [show (16 + 8 * (len >>> (OfNat.ofNat 3 : Nat) + 1) : BitVec 64) =
                   BitVec.ofNat 64 (natSAllocBytes len.toNat) from hszBv,
                 BitVec.toNat_ofNat,
                 Nat.mod_eq_of_lt (by unfold rtMaxObjBytes at hszLt; omega), hszAlign]
               refine ⟨st, bytes srcPtr srcData ⋆ R,
                 by unfold rtMaxObjBytes at hszLt; omega, hszLo, hszLt, Or.inr hvalid.2,
                 by fperm hm, fun p st' m1 hp0 hp8 hpr hremLe hremLo hm1 => ?_⟩
               have hm1' : ∃ w0 w1 : BitVec 64,
                   (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
                     region (p + 16#64) (8 * natSLimbCount len.toNat) ⋆
                     rtC0Inv rt st' ⋆ (bytes srcPtr srcData ⋆ R)) m1 :=
                 ffi_alloc_split_2cells (by fsimp [ffiBoundDefs] at hmax ⊢; omega)
                   (by rw [← hszEq]; exact hm1)
               obtain ⟨w0, w1, hm1'⟩ := hm1'; clear hm1
               let metaW : BitVec 64 := BitVec.ofNat 64 (natSLimbCount len.toNat) |||
                 (BitVec.ofNat 64 (natSLimbCount len.toNat) <<< 32)
               have hsh : ((len >>> (OfNat.ofNat 3 : Nat) + 1 : BitVec 64) <<<
                   (BitVec.signExtend 64 32#32)) =
                   (BitVec.ofNat 64 (natSLimbCount len.toNat) <<< 32) := by
                 rw [hnlimbsEq, BitVec.shiftLeft_eq']; rfl
               have hhdr : mpzHeaderWord = 18014398509481984001#64 := rfl
               sym =>
                 fsteps
                 ftactic =>
                   refine wp_call_of_spec _ _ (hCopy _ _ _ _ ?_)
                   dsimp only [r2MemCopyBytesSpec, vals, Tup.map, Arg.val]
                   refine ⟨srcData, 8 * natSLimbCount len.toNat, _, hlen,
                     by unfold natSLimbCount; omega,
                     by fsimp [ffiBoundDefs] at hmax ⊢; omega,
                     ffi_copy_pre ‹_›, fun m4 hm4 => ?_⟩
                   clear hm1'
                   let totalB : Nat := 8 * natSLimbCount len.toNat
                   have htotalB64 : totalB < 2 ^ 64 := by
                     dsimp only [totalB]; fsimp [ffiBoundDefs] at hmax ⊢; omega
                   have htbNat : (BitVec.ofNat 64 totalB).toNat = totalB := by
                     rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotalB64]
                   have htotalBv : 8 * ((len >>> (OfNat.ofNat 3 : Nat)) + 1) =
                       BitVec.ofNat 64 totalB := by dsimp only [totalB]; rw [hnlimbsEq]; wnf_omega
                   have hlenBv : BitVec.ofNat 64 srcData.length = len := by wnf_omega
                   have hremSent : 0 < totalB - len.toNat := by
                     dsimp only [totalB]; unfold natSLimbCount; omega
                   have hmetaEq : (len >>> 3 + 1#64 ||| (len >>> 3 + 1#64) <<< 32) = metaW := by
                     dsimp only [metaW]
                     rw [show (1#64 : BitVec 64) = 1 from rfl, hnlimbsEq]
                   rw [← hhdr, hmetaEq] at hm4
                   have hm4' : ∃ b0 : BitVec 8,
                       (cell (t := i8) (p + 16#64 + len) b0 ⋆
                         region (p + 16#64 + (len + 1#64)) (totalB - len.toNat - 1) ⋆
                         bytes (p + 16#64) srcData ⋆ cell64 p mpzHeaderWord ⋆
                         cell64 (p + 8#64) metaW ⋆ rtC0Inv rt st' ⋆ bytes srcPtr srcData ⋆ R) m4 :=
                     ffi_pad_pop_byte_init (by omega)
                       (by dsimp only [totalB] at htotalB64; omega) hm4
                   obtain ⟨b0, hm4'⟩ := hm4'; clear hm4
                   sym =>
                     fsteps_nogrp
                     ftactic =>
                       rw [htotalBv]
                       refine rt_wp_while_state1
                         (proj := fun pad : BitVec 64 => pad)
                         (μ := fun pad : BitVec 64 => totalB - pad.toNat)
                         (Inv := fun pad mL =>
                           len.toNat + 1 ≤ pad.toNat ∧ pad.toNat ≤ totalB ∧
                           (bytes (p + 16#64) (srcData ++ [1] ++
                               List.replicate (pad.toNat - len.toNat - 1) 0) ⋆
                             region (p + 16#64 + pad) (totalB - pad.toNat) ⋆
                             cell64 p mpzHeaderWord ⋆ cell64 (p + 8#64) metaW ⋆
                             rtC0Inv rt st' ⋆ bytes srcPtr srcData ⋆ R) mL)
                         ?_ ?_
                     · ftactic =>
                         intro L hL
                         have hlen1 : (len + 1#64).toNat = len.toNat + 1 := by
                           rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                             Nat.mod_eq_of_lt (by unfold ffiNatMaxBytes at hmax; omega)]
                         refine hL (len + 1#64) _
                           ⟨by omega, by dsimp only [totalB]; unfold natSLimbCount; omega, ?_⟩
                         exact ffi_pad_init_mem hlen hlen1 ‹_›
                     · ftactic =>
                         intro L pad mL ⟨hpadLo, hpadHi, hmL⟩ ih
                         by_cases hcLt : pad.toNat < totalB
                         · have hpad1 : (pad + 1 : BitVec 64).toNat = pad.toNat + 1 := by
                             rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                               Nat.mod_eq_of_lt (by omega)]
                           obtain ⟨b0, hmL0⟩ := ffi_pad_pop_byte hcLt
                             (by dsimp only [totalB] at htotalB64; omega) hmL
                           clear hmL
                           sym =>
                             fsteps
                             · ftactic => rw [hpad1]; omega
                             · ftactic =>
                                 have hrepSucc :
                                     srcData ++ [1] ++
                                       List.replicate (pad.toNat - len.toNat - 1) (0 : UInt8) ++
                                       [0] =
                                     srcData ++ [1] ++
                                       List.replicate ((pad + 1).toNat - len.toNat - 1) 0 := by
                                   rw [hpad1, show pad.toNat + 1 - len.toNat - 1 =
                                       (pad.toNat - len.toNat - 1) + 1 by omega,
                                     List.replicate_succ', ← List.append_assoc]
                                 refine ⟨by omega, by omega, ?_⟩
                                 rw [← hrepSucc]
                                 exact ffi_pad_step_mem (by simp [hlen]; omega) hpad1 ‹_›
                         · have hpadEq : pad.toNat = totalB := by omega
                           sym =>
                             fsteps
                             · ftactic =>
                                 rw [show totalB - pad.toNat = 0 by omega, region_zero] at hmL
                                 let fullBs := srcData ++ [1] ++
                                   List.replicate (totalB - len.toNat - 1) (0 : UInt8)
                                 have hfullLen : fullBs.length = 8 * natSLimbCount len.toNat := by
                                   simp [fullBs, totalB, hlen]; unfold natSLimbCount; omega
                                 obtain ⟨hll, _, hvalL, harrL⟩ :=
                                   bytes_eq_array64_of_len_mul8 (a := p + 16#64)
                                     (k := natSLimbCount len.toNat) hfullLen
                                     (by dsimp only [totalB] at htotalB64; omega)
                                 let limbs := bytesToLimbs64 (natSLimbCount len.toNat) fullBs
                                 have hvalS : limbsVal limbs = natOfBytesS srcData := by
                                   dsimp only [limbs, fullBs]
                                   rw [hvalL, bytesToNatLE_append, bytesToNatLE_replicate_zero,
                                     Nat.mul_zero, Nat.add_zero]
                                   exact (natOfBytesS_eq_bytesToNatLE_snoc srcData).symm
                                 have hcanons := mkMpzNatObj_canon_of_natOfBytesS hp0 hp8
                                   (by omega) (by rw [hlen]; exact hmax)
                                   (by rw [hlen]; exact hll) hvalS
                                 refine hPost p st' (mkMpzNatObj p limbs) mL hp0 hp8
                                   (bv64_and1_zero_of_mod8 hp8) hpr hremLe hremLo rfl
                                   hcanons.1 hcanons.2 ?_
                                 rw [lcnfObjMem_mkMpzNatObj]
                                 rw [hpadEq] at hmL
                                 exact ffi_mpz_mem_fold harrL rfl hll hmL)
    · rw [ite_eq_right hvalid] at hPost
      sym =>
        fsteps
        all_goals ftactic =>
          first
            | exact hPost
            | (exfalso
               have := st.curLeEnd; have := ffi_sub_rem st
               unfold ffiNatMaxBytes at hvalid
               c0_grind)

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_nat_wrap_ok`. -/
public theorem lcnf_ffi_nat_wrap_ok_wp (Γ : Env)
    (hNatOfBytes : Γ.Has "lcnf_ffi_nat_of_bytes" ffiNatOfBytesSpec)
    (hMkOk : Γ.Has "lcnf_ffi_mk_ok" ffiMkOkSpec) :
    ∀ xs m Q X, ffiNatWrapOkSpec xs m Q X →
      Func.wp Γ lcnf_ffi_nat_wrap_ok_body xs m Q X := by
  intro ⟨rt, srcPtr, len, ⟨⟩⟩ m Q X ⟨st, srcData, R, hlen, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_nat_wrap_ok_body]
  change LeanQbe.T.wp _ _ _ _ _
  by_cases hle7 : len.toNat ≤ 7
  · rw [ite_eq_left hle7] at hPost
    by_cases hrem16 : 16 ≤ st.rem
    · rw [ite_eq_left hrem16] at hPost
      sym =>
        fsteps
        all_goals ftactic =>
          first
            | (refine wp_call_of_spec _ _ (hNatOfBytes _ _ _ _ ?_)
               dsimp only [ffiNatOfBytesSpec, vals, Tup.map, Arg.val]
               refine ⟨st, srcData, R, hlen, hm, ?_⟩
               rw [ite_eq_left hle7]
               refine wp_call_of_spec _ _ (hMkOk _ _ _ _ ?_)
               dsimp only [ffiMkOkSpec, vals, Tup.map, Arg.val]
               refine ⟨st, bytes srcPtr srcData ⋆ R, by fperm!, ?_⟩
               rw [ite_eq_left hrem16]
               intro p st' m' hp0 hp8 hpr hremLe hremLo hokCanon hm'
               dsimp only [wp, vals, Arg.val]
               exact hPost p st' m' hp0 hp8 hpr hremLe hremLo hokCanon (by fperm!))
            | frecipe ffiCloseRem16 st hPost
    · rw [ite_eq_right hrem16] at hPost
      sym =>
        fsteps
        all_goals ftactic => frecipe ffiCloseRem16 st hPost
  · rw [ite_eq_right hle7] at hPost
    have hgt7 : 7 < len.toNat := Nat.lt_of_not_le hle7
    have hszEq : natSAllocBytes len.toNat = 16 + 8 * (len.toNat / 8 + 1) := by
      unfold natSAllocBytes natSLimbCount; rw [ite_eq_right hle7]
    by_cases hvalid : len.toNat ≤ ffiNatMaxBytes ∧ natSAllocBytes len.toNat + 16 ≤ st.rem
    · rw [ite_eq_left hvalid] at hPost
      have hwrapEq := ffi_nat_wrap_sz_rhs_eq len hvalid.1 hgt7
      sym =>
        fsteps
        all_goals ftactic =>
          first
            | (refine wp_call_of_spec _ _ (hNatOfBytes _ _ _ _ ?_)
               dsimp only [ffiNatOfBytesSpec, vals, Tup.map, Arg.val]
               refine ⟨st, srcData, R, hlen, hm, ?_⟩
               rw [ite_eq_right hle7, ite_eq_left ⟨hvalid.1, by omega⟩]
               intro natP st1 newObj m1 hnat0 hnat8 hnatEven hpr1 hrem1Le hrem1Lo haddr hrtCan
                 hmpzCan hm1
               refine wp_call_of_spec _ _ (hMkOk _ _ _ _ ?_)
               dsimp only [ffiMkOkSpec, vals, Tup.map, Arg.val]
               refine ⟨st1, lcnfObjMem newObj ⋆ bytes srcPtr srcData ⋆ R, by fperm!, ?_⟩
               rw [ite_eq_left (by omega : 16 ≤ st1.rem)]
               intro p st2 m2 hp0 hp8 hpr2 hrem2Le hrem2Lo hokCanon hm2
               dsimp only [wp, vals, Arg.val]
               exact hPost p natP st2 newObj m2 hp0 hp8 hnat0 hnat8 hnatEven
                 (RtC0State.PreservesMeta.trans hpr1 hpr2) (by omega) (by omega)
                 haddr hrtCan hmpzCan hokCanon (by fperm!))
            | (exfalso
               have hsub := ffi_sub_rem st; have := st.curLeEnd
               unfold ffiNatMaxBytes at hvalid
               c0_grind)
    · rw [ite_eq_right hvalid] at hPost
      by_cases hcap : len.toNat ≤ ffiNatMaxBytes
      · have hwrapEq := ffi_nat_wrap_sz_rhs_eq len hcap hgt7
        sym =>
          fsteps
          all_goals ftactic =>
            first
              | exact hPost
              | (exfalso
                 have hsub := ffi_sub_rem st; have := st.curLeEnd
                 unfold ffiNatMaxBytes at hcap hvalid
                 c0_grind)
      · sym =>
          fsteps
          all_goals ftactic =>
            first | exact hPost | (exfalso; unfold ffiNatMaxBytes at hcap; c0_grind)

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_ba_to_nat_s`. -/
public theorem lcnf_ffi_ba_to_nat_s_wp (Γ : Env)
    (hBaLen : Γ.Has "lcnf_ffi_ba_len" ffiBaLenSpec)
    (hNatWrapOk : Γ.Has "lcnf_ffi_nat_wrap_ok" ffiNatWrapOkSpec) :
    ∀ xs m Q X, ffiBaToNatSSpec xs m Q X →
      Func.wp Γ lcnf_ffi_ba_to_nat_s_body xs m Q X := by
  intro ⟨rt, ba, ⟨⟩⟩ m Q X ⟨st, baObj, R, haddr, hcanon, hm, hPost⟩
  subst haddr
  dsimp only [Func.wp, lcnf_ffi_ba_to_nat_s_body]
  change LeanQbe.T.wp _ _ _ _ _
  refine wp_call_of_spec _ _ (hBaLen _ _ _ _ ?_)
  dsimp only [ffiBaLenSpec, vals, Tup.map, Arg.val]
  refine ⟨baObj, rtC0Inv rt st ⋆ R, rfl, hcanon, by fperm!, ?_⟩
  sym =>
    fsteps
    ftactic =>
      refine wp_call_of_spec _ _ (hNatWrapOk _ _ _ _ ?_)
      dsimp only [ffiNatWrapOkSpec, vals, Tup.map, Arg.val]
      have hbaEq := lcnfObjMem_sarray_eq hcanon.2.2.2.2.2.1
      let objFrame : Mem 64 → Prop :=
        cell64 baObj.addr baObj.header ⋆
        cell64 (baObj.addr + 8#64) (BitVec.ofNat 64 baObj.arrSize) ⋆
        cell64 (baObj.addr + 16#64) (BitVec.ofNat 64 baObj.cap) ⋆
        region (baObj.addr + BitVec.ofNat 64 (24 + baObj.scalarData.length))
          (baObj.totalBytes - (24 + baObj.scalarData.length)) ⋆ R
      have hcapLt : baObj.scalarData.length ≤ ffiBaMaxCap := by
        have h1 := hcanon.2.2.2.2.2.2.1
        have h2 := hcanon.2.2.2.2.2.2.2.1
        have h3 := hcanon.2.2.2.2.2.2.2.2
        fsimp [ffiBoundDefs] at h3 ⊢; omega
      have hlenToNat : (BitVec.ofNat 64 baObj.scalarData.length).toNat =
          baObj.scalarData.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold ffiBaMaxCap at hcapLt; omega)]
      have hlenNatMax : baObj.scalarData.length ≤ ffiNatMaxBytes := by
        fsimp [ffiBoundDefs] at hcapLt ⊢; omega
      refine ⟨st, baObj.scalarData, objFrame, hlenToNat.symm,
        (by rw [hbaEq] at hm
            dsimp only [objFrame]; framecalc [-FC.cell64_eq_bytes, -FC.region_open]), ?_⟩
      rw [hlenToNat]
      dsimp only at hPost
      by_cases hle7 : baObj.scalarData.length ≤ 7
      · rw [ite_eq_left hle7] at hPost ⊢
        by_cases hrem : 16 ≤ st.rem
        · rw [ite_eq_left hrem] at hPost ⊢
          intro p st' m' hp0 hp8 hpr hremLe hremLo hokCanon hm'
          exact hPost p st' m' hp0 hp8 hpr hremLe hremLo hokCanon
            (by rw [hbaEq]; dsimp only [objFrame] at hm'
                framecalc [-FC.cell64_eq_bytes, -FC.region_open])
        · rw [ite_eq_right hrem] at hPost ⊢; exact hPost
      · rw [ite_eq_right hle7] at hPost ⊢
        by_cases hrem : natSAllocBytes baObj.scalarData.length + 16 ≤ st.rem
        · rw [ite_eq_left hrem] at hPost
          rw [ite_eq_left ⟨hlenNatMax, hrem⟩]
          intro p natP st' newObj m' hp0 hp8 hnat0 hnat8 hnatEven hpr hremLe hremLo haddr hrtCan
            hmpzCan hokCanon hm'
          exact hPost p natP st' newObj m' hp0 hp8 hnat0 hnat8 hnatEven hpr hremLe hremLo
            haddr hrtCan hmpzCan hokCanon
            (by rw [hbaEq]; dsimp only [objFrame] at hm'
                framecalc [-FC.cell64_eq_bytes, -FC.region_open])
        · rw [ite_eq_right hrem] at hPost
          rw [ite_eq_right (fun h => hrem h.2)]; exact hPost

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_nat_s_to_ba`. -/
public theorem lcnf_ffi_nat_s_to_ba_wp (Γ : Env)
    (hNatBytesLen : Γ.Has "lcnf_ffi_nat_bytes_len" ffiNatBytesLenSpec)
    (hNatBytesPtr : Γ.Has "lcnf_ffi_nat_bytes_ptr" ffiNatBytesPtrSpec)
    (hBaWrapOk : Γ.Has "lcnf_ffi_ba_wrap_ok" ffiBaWrapOkSpec) :
    ∀ xs m Q X, ffiNatSToBaSpec xs m Q X →
      Func.wp Γ lcnf_ffi_nat_s_to_ba_body xs m Q X := by
  intro ⟨rt, a, ⟨⟩⟩ m Q X ⟨st, scr, scrLimbs, val, objs, R, hcapLt, hrep, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_nat_s_to_ba_body]
  change LeanQbe.T.wp _ _ _ _ _
  refine wp_call_of_spec _ _ (hNatBytesLen _ _ _ _ ?_)
  dsimp only [ffiNatBytesLenSpec, vals, Tup.map, Arg.val]
  refine ⟨val, objs,
    rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ array64 scr scrLimbs ⋆ R,
    hrep, by framecalc [-FC.cell64_eq_bytes], ?_⟩
  cases hbs : bytesOfNatS val with
  | none =>
    rw [hbs] at hPost; dsimp only at hPost ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first | exact hPost | (exfalso; exact ‹ffiInvalidLen ≠ 18446744073709551615› rfl)
  | some bs =>
    rw [hbs] at hPost; dsimp only at hPost ⊢
    have hnatEq : natOfBytesS bs = val := natOfBytesS_of_bytesOfNatS hbs
    have hbsMax : bs.length ≤ ffiNatMaxBytes := by
      by_cases hsmall : val < 2 ^ 63
      · have := (natOfBytesS_lt_2p63_iff bs).mp (by rwa [hnatEq])
        unfold ffiNatMaxBytes; omega
      · rw [RtNatRep, ite_eq_right hsmall] at hrep
        rcases hrep with ⟨_, obj, _, _, hcanon⟩
        rw [← hnatEq] at hcanon
        have hlimbs := (mpzNatCanon_natOfBytesS_bytesN8 hcanon).2.1
        have hmax := hcanon.2.2.2.2.2.1
        fsimp [ffiBoundDefs] at hlimbs hmax ⊢; omega
    have hbsNeInv : BitVec.ofNat 64 bs.length ≠ (18446744073709551615 : BitVec 64) := fun h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold ffiNatMaxBytes at hbsMax; omega),
        show (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 from by decide] at this
      unfold ffiNatMaxBytes at hbsMax; omega
    sym =>
      fsteps
      all_goals ftactic =>
        first
          | (exfalso; exact hbsNeInv (by assumption))
          | (refine wp_call_of_spec _ _ (hNatBytesPtr _ _ _ _ ?_)
             dsimp only [ffiNatBytesPtrSpec, vals, Tup.map, Arg.val]
             by_cases hsmall : val < 2 ^ 63
             · have hle7 : bs.length ≤ 7 := (natOfBytesS_lt_2p63_iff bs).mp (by rwa [hnatEq])
               rw [RtNatRep, ite_eq_left hsmall] at hrep
               obtain ⟨hand1, hshr1'⟩ := boxNat_and1_shr1 hsmall
               have hodd : (a &&& 1#64) ≠ 0#64 := by rw [hrep, hand1]; decide
               have hshr1 : (a >>> 1) = BitVec.ofNat 64 (natOfBytesS bs) := by
                 rw [hrep, hnatEq]; exact hshr1'
               rw [ite_eq_left hodd]
               refine ⟨scr, scrLimbs, rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R, hcapLt,
                 by framecalc [-FC.cell64_eq_bytes], ?_⟩
               by_cases hmiss : scr = 0#64 ∨ scrLimbs.length = 0
               · rw [ite_eq_left hmiss]
                 rw [ite_eq_left (⟨hle7, hmiss⟩ : bs.length ≤ 7 ∧ _)] at hPost
                 sym =>
                   fsteps
                   all_goals ftactic => first | exact hPost | (exfalso; c0_grind)
               · have hscrNz : scr ≠ 0#64 := fun h => hmiss (Or.inl h)
                 have hlenPos : 0 < scrLimbs.length := Nat.pos_of_ne_zero fun h => hmiss (Or.inr h)
                 rw [ite_eq_right hmiss]
                 rw [ite_eq_right (fun h : bs.length ≤ 7 ∧ _ => hmiss h.2)] at hPost
                 intro m1 hm1
                 rw [hshr1] at hm1; rw [ite_eq_left hle7] at hPost
                 sym =>
                   fsteps
                   all_goals ftactic =>
                     first
                       | (exfalso; c0_grind)
                       | (rcases scrLimbs with _ | ⟨_, tl⟩
                          · simp at hlenPos
                          · simp only [List.set_cons_zero] at hm1 hPost
                            have hcellSplit := taggedNat_natOfBytesS_cell64_split scr hle7
                            refine wp_call_of_spec _ _ (hBaWrapOk _ _ _ _ ?_)
                            dsimp only [ffiBaWrapOkSpec, vals, Tup.map, Arg.val]
                            let frame' : Mem 64 → Prop :=
                              bytes (scr + BitVec.ofNat 64 bs.length)
                                ([1] ++ List.replicate (7 - bs.length) 0) ⋆
                              array64 (scr + 8#64) tl ⋆ cell64 (rt + 33672#64) scr ⋆
                              cell64 (rt + 33680#64) (BitVec.ofNat 64 (tl.length + 1)) ⋆
                              lcnfHeap objs ⋆ R
                            have hbsToNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            refine ⟨st, bs, frame', hbsToNat.symm,
                              (by rw [array64_cons, hcellSplit] at hm1
                                  dsimp only [frame']; framecalc [-FC.cell64_eq_bytes]), ?_⟩
                            rw [hbsToNat]
                            by_cases hfit :
                                bs.length ≤ ffiBaMaxCap ∧ baAllocBytes bs.length + 16 ≤ st.rem
                            · rw [ite_eq_left hfit] at hPost ⊢
                              intro p ba st' m2 hp0 hp8 hba0 hba8 hpr hremLe hremLo hbaCan
                                hokCan hm2
                              exact hPost p ba st' m2 hp0 hp8 hba0 hba8 hpr hremLe hremLo
                                hbaCan hokCan
                                (by rw [array64_cons, hcellSplit]; dsimp only [frame'] at hm2
                                    framecalc [-FC.cell64_eq_bytes])
                            · rw [ite_eq_right hfit] at hPost ⊢
                              exact hPost m1 (by framecalc [-FC.cell64_eq_bytes]))
             · have hge8 : 8 ≤ bs.length := Nat.le_of_not_lt fun hlt =>
                 hsmall (by rw [← hnatEq]; exact natOfBytesS_lt_2p63 (by omega))
               have hnotLe7 : ¬ bs.length ≤ 7 := by omega
               have hnotCond : ¬ (bs.length ≤ 7 ∧ (scr = 0#64 ∨ scrLimbs.length = 0)) :=
                 fun h => hnotLe7 h.1
               rw [RtNatRep, ite_eq_right hsmall] at hrep
               rcases hrep with ⟨heven, obj, hmem, haddr, hcanon⟩
               subst haddr
               rw [ite_eq_right (fun h : (obj.addr &&& 1#64) ≠ 0#64 => h heven)]
               rw [ite_eq_right hnotCond, ite_eq_right hnotLe7] at hPost
               sym =>
                 fsteps
                 all_goals ftactic =>
                   first
                     | (exfalso; c0_grind)
                     | (obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
                        have hcanonS : RtMpzNatCanon objs[idx] (natOfBytesS bs) := hnatEq ▸ hcanon
                        let tailBytes : Mem 64 → Prop :=
                          bytes (objs[idx].addr + 16#64 + BitVec.ofNat 64 bs.length)
                            ([1] ++ List.replicate (8 * objs[idx].limbs.length - bs.length - 1) 0)
                        refine wp_call_of_spec _ _ (hBaWrapOk _ _ _ _ ?_)
                        dsimp only [ffiBaWrapOkSpec, vals, Tup.map, Arg.val]
                        let frame' : Mem 64 → Prop :=
                          tailBytes ⋆ cell64 objs[idx].addr objs[idx].header ⋆
                          cell64 (objs[idx].addr + 8#64) objs[idx].mpzMeta ⋆
                          lcnfHeap (objs.take idx) ⋆ lcnfHeap (objs.drop (idx + 1)) ⋆
                          cell64 (rt + 33672#64) scr ⋆
                          cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                          array64 scr scrLimbs ⋆ R
                        have hbsToNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
                          rw [BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by unfold ffiNatMaxBytes at hbsMax; omega)]
                        refine ⟨st, bs, frame', hbsToNat.symm,
                          (by rw [lcnfHeap_focus objs hidx, lcnfObjMem_mpz_eq hcanonS.2.1,
                                mpzNatCanon_natOfBytesS_split hcanonS] at hm
                              dsimp only [frame', tailBytes]; framecalc [-FC.cell64_eq_bytes]), ?_⟩
                        rw [hbsToNat]
                        by_cases hfit :
                            bs.length ≤ ffiBaMaxCap ∧ baAllocBytes bs.length + 16 ≤ st.rem
                        · rw [ite_eq_left hfit] at hPost ⊢
                          intro p ba st' m2 hp0 hp8 hba0 hba8 hpr hremLe hremLo hbaCan hokCan hm2
                          exact hPost p ba st' m2 hp0 hp8 hba0 hba8 hpr hremLe hremLo hbaCan hokCan
                            (by rw [lcnfHeap_focus objs hidx, lcnfObjMem_mpz_eq hcanonS.2.1,
                                  mpzNatCanon_natOfBytesS_split hcanonS]
                                dsimp only [frame', tailBytes] at hm2
                                framecalc [-FC.cell64_eq_bytes])
                        · rw [ite_eq_right hfit] at hPost ⊢
                          exact hPost m hm))

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
