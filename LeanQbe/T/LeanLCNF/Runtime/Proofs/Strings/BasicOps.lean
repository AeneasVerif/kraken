/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- c0-scc: r2b_alloc_mpz r2b_str_alloc_cap r2b_utf8_len r2b_utf8_write r2b_utf8_decode_step
-- c0-scc: lcnf_str_alloc lcnf_char_op lcnf_string_cmp_op

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Strings
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Coalesced WP Soundness Proofs for Small `Strings` Operations (`BasicOps`)

Coalesces the `8` small `Runtime.Proofs.Strings` leaf WP proofs:
1. Allocation & UTF-8 primitives (`r2b_alloc_mpz`, `r2b_str_alloc_cap`, `r2b_utf8_len`,
   `r2b_utf8_write`, `r2b_utf8_decode_step`).
2. `String` & `Char` operations (`lcnf_str_alloc`, `lcnf_char_op`, `lcnf_string_cmp_op`).

Zero `public section`, zero `public meta import`, zero legacy/hub imports, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-! ## 1. Allocation Primitives (`r2b_alloc_mpz`, `r2b_str_alloc_cap`, `lcnf_str_alloc`) -/

private theorem region_pop_cell64_f {a : BitVec 64} {n : Nat} (h8 : 8 ≤ n) (hfit : n ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region a n ⋆ R) m) :
    ∃ w : BitVec 64, (cell64 a w ⋆ region (a + 8#64) (n - 8) ⋆ R) m := by
  rw [← region_merge_eq (a := a) (n1 := 8) (n2 := n - 8) (by omega) hfit] at hm
  obtain ⟨m1, mR, rfl, hdR, h1, hR⟩ := sep_iff.mp hm
  obtain ⟨m1a, m1b, rfl, hd1, h1a, h1b⟩ := sep_iff.mp h1
  obtain ⟨w, hw⟩ := region_to_cell64 h1a
  exact ⟨w, sep_iff.mpr ⟨_, mR, rfl, hdR, sep_iff.mpr ⟨_, _, rfl, hd1, hw, h1b⟩, hR⟩⟩

private theorem region_pop_byte_f {a : BitVec 64} {n : Nat} (h1 : 0 < n) (hfit : n ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region a n ⋆ R) m) :
    ∃ b : BitVec 8, (cell (t := i8) a b ⋆ region (a + 1#64) (n - 1) ⋆ R) m := by
  obtain ⟨m1, mR, rfl, hdR, h1m, hR⟩ := sep_iff.mp hm
  obtain ⟨b, hb⟩ := region_pop_byte h1 hfit h1m
  exact ⟨b, sep_iff.mpr ⟨m1, mR, rfl, hdR, hb, hR⟩⟩

/-- `Γ`-parametric WP soundness proof for `r2b_alloc_mpz` against `r2bAllocMpzSpec`. -/
public theorem r2b_alloc_mpz_wp (Γ : Env)
    (hlcnf_alloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec) :
    ∀ xs m Q X, r2bAllocMpzSpec xs m Q X → Func.wp Γ r2b_alloc_mpz_body xs m Q X := by
  intro ⟨rt, cap, sz, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, r2b_alloc_mpz_body, r2bAllocMpzSpec] at hPre ⊢
  by_cases hvalid : sz.toNat ≤ cap.toNat ∧ cap.toNat ≤ 33554429
  · rw [ite_eq_left hvalid] at hPre
    rcases hPre with ⟨st, R, hav, hm, hk⟩
    have hcapLe := hvalid.2
    have hszEq := mpz_sz_mask_toNat cap hcapLe
    have hszLe : ((16 : BitVec 64) + 8 * cap).toNat ≤ 268435448 := by
      rw [hszEq]; unfold mpzAllocBytes; omega
    have hid : align8 (mpzAllocBytes cap.toNat) = mpzAllocBytes cap.toNat := by
      unfold mpzAllocBytes align8; omega
    change LeanQbe.T.wp _ _ _ _ _
    sym =>
      fsteps
      tactic =>
        refine LeanQbe.T.wp_call_of_spec _ _ (hlcnf_alloc _ _ _ _ ?_)
        dsimp only [lcnfAllocRemSpec, vals, Tup.map, Arg.val]
        rw [hszEq, hid]
        refine ⟨st, R, by rw [← hszEq]; exact hszLe, ?_, ?_, hav, hm,
          fun p st' m1 hp0 hp8 hpr hrem1 hrem2 hm1 => ?_⟩
        · unfold mpzAllocBytes rtMinObjBytes; omega
        · unfold mpzAllocBytes rtMaxObjBytes; omega
        · have hge16 : 16 ≤ mpzAllocBytes cap.toNat := by unfold mpzAllocBytes; omega
          have hfit16 : mpzAllocBytes cap.toNat ≤ 2 ^ 64 := by unfold mpzAllocBytes; omega
          obtain ⟨w0, ha⟩ := region_pop_cell64_f (by omega) hfit16
            (fperm!% hm1 : (region p (mpzAllocBytes cap.toNat) ⋆ _) m1)
          obtain ⟨w1, hm1'⟩ := region_pop_cell64_f (by omega) (by omega)
            (fperm!% ha : (region (p + 8#64) (mpzAllocBytes cap.toNat - 8) ⋆ _) m1)
          rw [show mpzAllocBytes cap.toNat - 8 - 8 = 8 * cap.toNat by unfold mpzAllocBytes; omega]
            at hm1'
          clear hm1 ha
          have hsh : sz <<< (BitVec.signExtend 64 32#32) = sz <<< (32 : Nat) := by
            rw [BitVec.shiftLeft_eq']; rfl
          have hhdr : mpzHeaderWord = 18014398509481984001#64 := rfl
          sym =>
            fsteps
            ftactic => refine hk p st' _ hp0 hp8 hpr hrem1 hrem2 ?_
            rw [← hsh, hhdr]; fperm!
  · rw [ite_eq_right hvalid] at hPre
    change LeanQbe.T.wp _ _ _ _ _
    sym =>
      fsteps
      all_goals tactic => first | exact hPre | omega

/-- `Γ`-parametric WP soundness proof for `r2b_str_alloc_cap` against `r2bStrAllocCapSpec`. -/
public theorem r2b_str_alloc_cap_wp (Γ : Env)
    (hlcnf_alloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec) :
    ∀ xs m Q X, r2bStrAllocCapSpec xs m Q X → Func.wp Γ r2b_str_alloc_cap_body xs m Q X := by
  intro ⟨rt, cap, sz, len, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, r2b_str_alloc_cap_body, r2bStrAllocCapSpec] at hPre ⊢
  by_cases hvalid : sz.toNat < strMaxCap ∧ sz.toNat < cap.toNat ∧ cap.toNat ≤ strMaxCap
  · rw [ite_eq_left hvalid] at hPre
    rcases hPre with ⟨st, R, hav, hm, hk⟩
    have hszMax : sz.toNat < 268435415 := by unfold strMaxCap at hvalid; exact hvalid.1
    have hszCap : sz.toNat < cap.toNat := hvalid.2.1
    have hcapMax : cap.toNat ≤ 268435415 := by unfold strMaxCap at hvalid; exact hvalid.2.2
    have hszEq : ((32 + cap + 7 &&& 18446744073709551608 : BitVec 64)).toNat =
        strAllocBytes cap.toNat := str_sz_mask_toNat cap hvalid.2.2
    have hszLe : ((32 + cap + 7 &&& 18446744073709551608 : BitVec 64)).toNat ≤ 268435448 := by
      rw [hszEq]; unfold strAllocBytes align8; omega
    have hid : align8 (strAllocBytes cap.toNat) = strAllocBytes cap.toNat :=
      align8_idemp (32 + cap.toNat)
    change LeanQbe.T.wp _ _ _ _ _
    sym =>
      fsteps
      tactic =>
        refine LeanQbe.T.wp_call_of_spec _ _ (hlcnf_alloc _ _ _ _ ?_)
        dsimp only [lcnfAllocRemSpec, vals, Tup.map, Arg.val]
        rw [show (~~~7 : BitVec 64) = 18446744073709551608 from by decide, hszEq, hid]
        refine ⟨st, R, by rw [← hszEq]; exact hszLe, ?_, ?_, hav, hm,
          fun p st' m1 hp0 hp8 hpr hrem1 hrem2 hm1 => ?_⟩
        · have := strAllocBytes_ge cap.toNat; unfold rtMinObjBytes; omega
        · unfold strAllocBytes align8 rtMaxObjBytes; omega
        · have hfit : strAllocBytes cap.toNat ≤ 2 ^ 64 := by unfold strAllocBytes align8; omega
          have hge32 : 32 + sz.toNat + 1 ≤ strAllocBytes cap.toNat := by
            have := strAllocBytes_ge cap.toNat; omega
          obtain ⟨w0, ha⟩ := region_pop_cell64_f (by omega) hfit
            (fperm!% hm1 : (region p (strAllocBytes cap.toNat) ⋆ _) m1)
          obtain ⟨w1, hb⟩ := region_pop_cell64_f (by omega) (by omega)
            (fperm!% ha : (region (p + 8#64) (strAllocBytes cap.toNat - 8) ⋆ _) m1)
          obtain ⟨w2, hc⟩ := region_pop_cell64_f (by omega) (by omega)
            (fperm!% hb : (region (p + 16#64) (strAllocBytes cap.toNat - 16) ⋆ _) m1)
          obtain ⟨w3, hd⟩ := region_pop_cell64_f (by omega) (by omega)
            (fperm!% hc : (region (p + 24#64) (strAllocBytes cap.toNat - 24) ⋆ _) m1)
          have hd' : (region (p + 32#64) (strAllocBytes cap.toNat - 32) ⋆ _) m1 := fperm!% hd
          rw [← region_merge_eq (a := p + 32#64) (n1 := sz.toNat)
              (n2 := strAllocBytes cap.toNat - (32 + sz.toNat)) (by omega) (by omega),
            show BitVec.ofNat 64 sz.toNat = sz by simp] at hd'
          obtain ⟨b0, hm1'⟩ := region_pop_byte_f (by omega) (by omega)
            (fperm!% hd' :
              (region (p + 32#64 + sz) (strAllocBytes cap.toNat - (32 + sz.toNat)) ⋆ _) m1)
          clear hm1 ha hb hc hd hd'
          have hhdr : strHeaderWord = 17942622390420766721#64 := rfl
          have hzero : Int.toBytes 1 (BitVec.truncate 8 0#64).toInt = [(0 : UInt8)] := rfl
          sym =>
            fsteps
            ftactic => refine hk p st' _ hp0 hp8 hpr hrem1 hrem2 ?_
            rw [hhdr, ← hzero, ← FC.cell_i8_eq_bytes]; fperm!
  · rw [ite_eq_right hvalid] at hPre
    unfold strMaxCap at hvalid
    change LeanQbe.T.wp _ _ _ _ _
    sym =>
      fsteps
      all_goals tactic => first | exact hPre | omega

/-- `Γ`-parametric WP soundness proof for `lcnf_str_alloc` against `lcnfStrAllocSpec`. -/
public theorem lcnf_str_alloc_wp (Γ : Env)
    (hr2b_str_alloc_cap : Γ.Has "r2b_str_alloc_cap" r2bStrAllocCapSpec) :
    ∀ xs m Q X, lcnfStrAllocSpec xs m Q X → Func.wp Γ lcnf_str_alloc_body xs m Q X := by
  intro ⟨rt, sz, len, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_str_alloc_body, lcnfStrAllocSpec] at hPre ⊢
  by_cases hov : strMaxCap ≤ sz.toNat
  · rw [ite_eq_left hov] at hPre
    unfold strMaxCap at hov
    change LeanQbe.T.wp _ _ _ _ _
    sym =>
      fsteps
      all_goals tactic => first | exact hPre | omega
  · rw [ite_eq_right hov] at hPre
    rcases hPre with ⟨st, R, hav, hm, hk⟩
    have hlt : sz.toNat < 268435415 := by unfold strMaxCap at hov; omega
    have hcapNat : (sz + 1).toNat = sz.toNat + 1 := by simp [BitVec.toNat_add]; omega
    change LeanQbe.T.wp _ _ _ _ _
    sym =>
      fsteps
      all_goals tactic =>
        first
        | omega
        | (refine LeanQbe.T.wp_call_of_spec _ _ (hr2b_str_alloc_cap _ _ _ _ ?_)
           dsimp only [r2bStrAllocCapSpec, vals, Tup.map, Arg.val]
           rw [ite_eq_left (by rw [hcapNat]; unfold strMaxCap; omega), hcapNat]
           exact ⟨st, R, hav, hm, hk⟩)

/-! ## 2. UTF-8 Primitives (`r2b_utf8_len`, `r2b_utf8_write`, `r2b_utf8_decode_step`) -/

/-- `Γ`-parametric WP soundness proof for `r2b_utf8_len` against `r2bUtf8LenSpec`. -/
public theorem r2b_utf8_len_wp (Γ : Env) :
    ∀ xs m Q X, r2bUtf8LenSpec xs m Q X → Func.wp Γ r2b_utf8_len_body xs m Q X := by
  intro ⟨cp, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, r2b_utf8_len_body, r2bUtf8LenSpec, utf8LenNat] at hPre ⊢
  change LeanQbe.T.wp _ _ _ _ _
  sym =>
    fsteps
    · tactic => rwa [ite_eq_left ‹_›] at hPre
    · tactic => rwa [ite_eq_right ‹_›, ite_eq_left ‹_›] at hPre
    · tactic => rwa [ite_eq_right ‹_›, ite_eq_right ‹_›, ite_eq_left ‹_›] at hPre
    · tactic => rwa [ite_eq_right ‹_›, ite_eq_right ‹_›, ite_eq_right ‹_›] at hPre

private theorem uint8_ofNat_setWidth_eq (x : BitVec 64) :
    UInt8.ofNat (BitVec.setWidth 8 x).toNat = UInt8.ofNat (x.toNat % 256) := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

private theorem u8_bv_ofNat_eq {x : BitVec 64} {n : Nat} (h : x.toNat % 256 = n % 256) :
    UInt8.ofNat (BitVec.setWidth 8 x).toNat = UInt8.ofNat n := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 8 (BitVec.setWidth 8 x).toNat).toNat = (BitVec.ofNat 8 n).toNat
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_mod]
  simpa using h

private theorem cell_i8_eq_singleton (a : BitVec 64) (v : BitVec 8) :
    cell (t := i8) a v = bytes a [UInt8.ofNat v.toNat] := by
  rw [FC.cell_i8_eq_bytes, ← Int.toBytes_emod, Int.take, BitVec.toInt_emod_two_pow]
  have htn : (v.toNat : Int) = ((UInt8.ofNat v.toNat).toNat : Int) := by simp
  rw [htn]
  exact congrArg (bytes a) (toBytes_u8 _)

private theorem bytes_cons2_fc (a : BitVec 64) (x y : UInt8)
    (xs : List UInt8) (hfit : FC.Later (1 + (y :: xs).length ≤ 2 ^ 64)) (m : Mem 64)
    (h : (bytes a [x] ⋆ bytes (a + BitVec.ofNat 64 1) (y :: xs)) m) :
    bytes a (x :: y :: xs) m :=
  FC.bytes_append_imp a [x] (y :: xs) hfit m h

private theorem utf8_b0_1_eq (cp : BitVec 64) (h1 : cp.toNat ≤ 0x7f) :
    UInt8.ofNat (BitVec.setWidth 8 cp).toNat = UInt8.ofNat cp.toNat := by
  rw [uint8_ofNat_setWidth_eq, Nat.mod_eq_of_lt (by omega)]

/-- `Γ`-parametric WP soundness proof for `r2b_utf8_write` against `r2bUtf8WriteSpec`. -/
public theorem r2b_utf8_write_wp (Γ : Env) :
    ∀ xs m Q X, r2bUtf8WriteSpec xs m Q X → Func.wp Γ r2b_utf8_write_body xs m Q X := by
  intro ⟨dst, cp, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, r2b_utf8_write_body, r2bUtf8WriteSpec] at hPre ⊢
  rcases hPre with ⟨remCap, R, hLe, hFit, hm, hk⟩
  have h127 : (127#64).toNat = 127 := rfl
  have h2047 : (2047#64).toNat = 2047 := rfl
  have h65535 : (65535#64).toNat = 65535 := rfl
  by_cases h1 : cp.toNat ≤ 0x7f
  · have hbs : utf8EncodeBytes cp.toNat = [UInt8.ofNat (BitVec.setWidth 8 cp).toNat] := by
      unfold utf8EncodeBytes; rw [ite_eq_left h1, utf8_b0_1_eq cp h1]
    rw [hbs] at hLe hk
    simp only [List.length_singleton] at hLe hk
    obtain ⟨b0, hm0⟩ := region_pop_byte_f (by omega) hFit hm; clear hm
    sym =>
      fsteps
      framecalc [-FC.cell_i8_eq_bytes, cell_i8_eq_singleton]
  · by_cases h2 : cp.toNat ≤ 0x7ff
    · have hbs : utf8EncodeBytes cp.toNat =
          [ UInt8.ofNat (BitVec.setWidth 8 (192#64 ||| cp >>> 6)).toNat
          , UInt8.ofNat (BitVec.setWidth 8 (128#64 ||| cp &&& 63#64)).toNat ] := by
        unfold utf8EncodeBytes; rw [ite_eq_right h1, ite_eq_left h2]
        simp only [List.cons.injEq, and_true]
        refine ⟨?_, ?_⟩ <;>
          (apply Eq.symm; apply u8_bv_ofNat_eq
           simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ushiftRight]; rfl)
      rw [hbs] at hLe hk
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hLe hk
      obtain ⟨b0, ha⟩ := region_pop_byte_f (by omega) hFit hm
      obtain ⟨b1, hm0⟩ := region_pop_byte_f (by omega) (by omega)
        (fperm!% ha : (region (dst + 1#64) (remCap - 1) ⋆ _) m)
      clear hm ha
      sym =>
        fsteps
        framecalc [-FC.cell_i8_eq_bytes, cell_i8_eq_singleton, ← bytes_cons2_fc]
    · by_cases h3 : cp.toNat ≤ 0xffff
      · have hbs : utf8EncodeBytes cp.toNat =
            [ UInt8.ofNat (BitVec.setWidth 8 (224#64 ||| cp >>> 12)).toNat
            , UInt8.ofNat (BitVec.setWidth 8 (128#64 ||| (cp >>> 6 &&& 63#64))).toNat
            , UInt8.ofNat (BitVec.setWidth 8 (128#64 ||| cp &&& 63#64)).toNat ] := by
          unfold utf8EncodeBytes; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          simp only [List.cons.injEq, and_true]
          refine ⟨?_, ?_, ?_⟩ <;>
            (apply Eq.symm; apply u8_bv_ofNat_eq
             simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ushiftRight]; rfl)
        rw [hbs] at hLe hk
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hLe hk
        obtain ⟨b0, ha⟩ := region_pop_byte_f (by omega) hFit hm
        obtain ⟨b1, hb⟩ := region_pop_byte_f (by omega) (by omega)
          (fperm!% ha : (region (dst + 1#64) (remCap - 1) ⋆ _) m)
        obtain ⟨b2, hm0⟩ := region_pop_byte_f (by omega) (by omega)
          (fperm!% hb : (region (dst + 2#64) (remCap - 2) ⋆ _) m)
        clear hm ha hb
        sym =>
          fsteps
          framecalc [-FC.cell_i8_eq_bytes, cell_i8_eq_singleton, ← bytes_cons2_fc]
      · have hbs : utf8EncodeBytes cp.toNat =
            [ UInt8.ofNat (BitVec.setWidth 8 (240#64 ||| (cp >>> 18 &&& 7#64))).toNat
            , UInt8.ofNat (BitVec.setWidth 8 (128#64 ||| (cp >>> 12 &&& 63#64))).toNat
            , UInt8.ofNat (BitVec.setWidth 8 (128#64 ||| (cp >>> 6 &&& 63#64))).toNat
            , UInt8.ofNat (BitVec.setWidth 8 (128#64 ||| cp &&& 63#64)).toNat ] := by
          unfold utf8EncodeBytes; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          simp only [List.cons.injEq, and_true]
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
            (apply Eq.symm; apply u8_bv_ofNat_eq
             simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ushiftRight]; rfl)
        rw [hbs] at hLe hk
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hLe hk
        obtain ⟨b0, ha⟩ := region_pop_byte_f (by omega) hFit hm
        obtain ⟨b1, hb⟩ := region_pop_byte_f (by omega) (by omega)
          (fperm!% ha : (region (dst + 1#64) (remCap - 1) ⋆ _) m)
        obtain ⟨b2, hc⟩ := region_pop_byte_f (by omega) (by omega)
          (fperm!% hb : (region (dst + 2#64) (remCap - 2) ⋆ _) m)
        obtain ⟨b3, hm0⟩ := region_pop_byte_f (by omega) (by omega)
          (fperm!% hc : (region (dst + 3#64) (remCap - 3) ⋆ _) m)
        clear hm ha hb hc
        sym =>
          fsteps
          framecalc [-FC.cell_i8_eq_bytes, cell_i8_eq_singleton, ← bytes_cons2_fc]

private theorem fc_ofBytes_take1_ofNat (bs : List UInt8) (i : Nat) (h : i < bs.length) :
    BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop i bs))) =
      BitVec.ofNat 8 (bs[i]'h).toNat := by
  rw [show List.take 1 (List.drop i bs) = (bs.drop i).take 1 from rfl,
    FC.ofInt_ofBytes_take1 bs i h]
  apply BitVec.eq_of_toNat_eq; simp

/-- `Γ`-parametric WP soundness proof for `r2b_utf8_decode_step`. -/
public theorem r2b_utf8_decode_step_wp (Γ : Env) :
    ∀ xs m Q X, r2bUtf8DecodeStepSpec xs m Q X →
      Func.wp Γ r2b_utf8_decode_step_body xs m Q X := by
  intro ⟨data, sz, idx, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, r2b_utf8_decode_step_body, r2bUtf8DecodeStepSpec] at hPre ⊢
  rcases hPre with ⟨bs, R, hLen, hm, hQ⟩
  unfold utf8DecodeStepAt at hQ
  by_cases hge : sz.toNat ≤ idx.toNat
  · rw [ite_eq_left (by omega)] at hQ
    change LeanQbe.T.wp _ _ _ _ _
    sym =>
      fsteps
      all_goals tactic => first | exact hQ | omega
  · rw [ite_eq_right (by omega)] at hQ
    have hlt : idx.toNat < bs.length := by omega
    rw [getElem!_pos bs idx.toNat hlt] at hQ
    have hsubRaw : (2 ^ 64 - idx.toNat + sz.toNat) % 2 ^ 64 = sz.toNat - idx.toNat := by
      have := sz.isLt; omega
    have hm1 : BitVec.toNat (1 : BitVec 64) < sz.toNat - idx.toNat ↔ idx.toNat + 1 < bs.length := by
      change 1 < _ ↔ _; omega
    have hm2 : BitVec.toNat (2 : BitVec 64) < sz.toNat - idx.toNat ↔ idx.toNat + 2 < bs.length := by
      change 2 < _ ↔ _; omega
    have hm3 : BitVec.toNat (3 : BitVec 64) < sz.toNat - idx.toNat ↔ idx.toNat + 3 < bs.length := by
      change 3 < _ ↔ _; omega
    change LeanQbe.T.wp _ _ _ _ _
    sym =>
      fsteps
      all_goals tactic =>
        try simp +zetaDelta only [fc_ofBytes_take1_ofNat bs idx.toNat hlt] at *
        try simp only [bv8_zext_mask_iff, hsubRaw, hm1, hm2, hm3,
          show (128 : BitVec 64).toNat = 128 from rfl, show (0 : BitVec 64).toNat = 0 from rfl,
          show (224 : BitVec 64).toNat = 224 from rfl, show (192 : BitVec 64).toNat = 192 from rfl,
          show (240 : BitVec 64).toNat = 240 from rfl,
          show (248 : BitVec 64).toNat = 248 from rfl] at *
        grind

/-! ## 3. `Char` & `String` Comparison (`lcnf_char_op`, `lcnf_string_cmp_op`) -/

/-- `Γ`-parametric WP soundness proof for `lcnf_char_op` against `lcnfCharOpSpec`. -/
public theorem lcnf_char_op_wp (Γ : Env)
    (hr2b_utf8_len : Γ.Has "r2b_utf8_len" r2bUtf8LenSpec) :
    ∀ xs m Q X, lcnfCharOpSpec xs m Q X → Func.wp Γ lcnf_char_op_body xs m Q X := by
  intro ⟨rt, op, arg, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_char_op_body, lcnfCharOpSpec, charOpVal, charOfNatVal] at hPre ⊢
  change LeanQbe.T.wp _ _ _ _ _
  by_cases h0 : op = 0#64
  · subst h0
    rw [ite_eq_left (Or.inl rfl)] at hPre
    simp only [↓reduceIte] at hPre
    have hsh : (arg >>> BitVec.signExtend 64 1#32) = arg >>> 1 := by
      have h1 : (BitVec.signExtend 64 1#32).toNat = 1 := by decide
      rw [BitVec.ushiftRight_eq', h1]
    have heq : BitVec.ofNat 64 (arg >>> 1).toNat = arg >>> 1 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (arg >>> 1).isLt]
    by_cases ha0 : (arg &&& 1#64) = 0#64
    · rw [ite_eq_left ha0] at hPre
      sym =>
        fsteps
        all_goals tactic => first | exact hPre | omega
    · rw [ite_eq_right ha0] at hPre
      by_cases hv1 : (arg >>> 1).toNat < 0xd800
      · have hv : isValidCharNat (arg >>> 1).toNat = true := by
          dsimp only [isValidCharNat]; rw [decide_eq_true hv1, Bool.true_or]
        rw [hv, ite_eq_left rfl, heq] at hPre
        sym =>
          fsteps
          all_goals tactic => first | exact hPre | omega
      · by_cases hv2 : 0xe000 ≤ (arg >>> 1).toNat ∧ (arg >>> 1).toNat < 0x110000
        · have hv : isValidCharNat (arg >>> 1).toNat = true := by
            dsimp only [isValidCharNat]
            rw [decide_eq_true hv2.1, decide_eq_true hv2.2, Bool.and_self, Bool.or_true]
          rw [hv, ite_eq_left rfl, heq] at hPre
          sym =>
            fsteps
            all_goals tactic => first | exact hPre | wnf_omega
        · have hv : isValidCharNat (arg >>> 1).toNat = false := by
            simp only [isValidCharNat, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
              decide_eq_false_iff_not]
            exact ⟨hv1, not_and.mp hv2 |> fun h =>
              if hlo : 57344 ≤ (arg >>> 1).toNat then Or.inr (h hlo) else Or.inl hlo⟩
          rw [hv, ite_eq_right (by decide)] at hPre
          sym =>
            fsteps
            all_goals tactic => first | exact hPre | wnf_omega
  · by_cases h1 : op = 1#64
    · subst h1
      rw [ite_eq_left (Or.inr rfl), ite_eq_right (by decide)] at hPre
      sym =>
        fsteps
        all_goals tactic =>
          first
          | omega
          | (refine LeanQbe.T.wp_call_of_spec _ _ (hr2b_utf8_len _ _ _ _ ?_)
             dsimp only [r2bUtf8LenSpec, vals, Tup.map, Arg.val]
             sym =>
               fsteps
               tactic =>
                 unfold boxNat at hPre
                 have hbox : ((BitVec.ofNat 64 (utf8LenNat (arg &&& 4294967295).toNat) <<< 1) |||
                     1) = BitVec.ofNat 64 (2 * utf8LenNat (arg &&& 4294967295#64).toNat + 1) := by
                   have hlenLt : utf8LenNat (arg &&& 4294967295#64).toNat ≤ 4 := by
                     unfold utf8LenNat; (split <;> try split <;> try split) <;> omega
                   rcases hCases : utf8LenNat (arg &&& 4294967295#64).toNat with
                     _ | _ | _ | _ | _ | _
                   · simp
                   · decide
                   · decide
                   · decide
                   · decide
                   · omega
                 rw [hbox]; exact hPre)
    · rw [ite_eq_right (fun h => h.elim h0 h1)] at hPre
      sym =>
        fsteps
        all_goals tactic => first | exact hPre | omega

private theorem cmp_call_bytes (Γ : Env)
    (hr2_cmp_byte_slices : Γ.Has "r2_cmp_byte_slices" r2CmpByteSlicesSpec)
    {s1Obj s2Obj : LcnfObj} {Rest : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hc1 : StrCanon s1Obj) (hc2 : StrCanon s2Obj)
    (hm : (bytes (s1Obj.addr + 32#64) (strPayload s1Obj) ⋆
      bytes (s2Obj.addr + 32#64) (strPayload s2Obj) ⋆ Rest) m)
    (hcont : wp Γ Q X (k (cmpByteSlices (strPayload s1Obj) (strPayload s2Obj), ())) m) :
    wp Γ Q X
      (Expr.call "r2_cmp_byte_slices" (as := [i64, i64, i64, i64]) (bs := [i64])
        (Arg.var (s1Obj.addr + 32#64), Arg.var (BitVec.ofNat 64 (strPayload s1Obj).length),
          Arg.var (s2Obj.addr + 32#64), Arg.var (BitVec.ofNat 64 (strPayload s2Obj).length), ())
        k) m := by
  have hp1Lt := str_payload_lt_max s1Obj hc1
  have hp2Lt := str_payload_lt_max s2Obj hc2
  have hp1To : (BitVec.ofNat 64 (strPayload s1Obj).length).toNat = (strPayload s1Obj).length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold strMaxCap at hp1Lt; omega)]
  have hp2To : (BitVec.ofNat 64 (strPayload s2Obj).length).toNat = (strPayload s2Obj).length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold strMaxCap at hp2Lt; omega)]
  refine LeanQbe.T.wp_call_of_spec _ _ (hr2_cmp_byte_slices _ _ _ _ ?_)
  dsimp only [r2CmpByteSlicesSpec, vals, Tup.map, Arg.val]
  exact ⟨strPayload s1Obj, strPayload s2Obj,
    bytes (s2Obj.addr + 32#64) (strPayload s2Obj) ⋆ Rest,
    bytes (s1Obj.addr + 32#64) (strPayload s1Obj) ⋆ Rest,
    hp1To.symm, hp2To.symm, fperm!% hm, fperm!% hm, hcont⟩

/-- `Γ`-parametric WP soundness proof for `lcnf_string_cmp_op` against `lcnfStringCmpOpSpec`. -/
public theorem lcnf_string_cmp_op_wp (Γ : Env)
    (hr2_cmp_byte_slices : Γ.Has "r2_cmp_byte_slices" r2CmpByteSlicesSpec) :
    ∀ xs m Q X,
      lcnfStringCmpOpSpec xs m Q X → Func.wp Γ lcnf_string_cmp_op_body xs m Q X := by
  intro ⟨rt, op, s1, s2, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_string_cmp_op_body, lcnfStringCmpOpSpec] at hPre ⊢
  by_cases hop : op = 0#64 ∨ op = 1#64 ∨ op = 2#64
  · rw [ite_eq_left hop] at hPre
    have hnotGt2 : ¬ (2#64 : BitVec 64).toNat < op.toNat := by
      rcases hop with rfl | rfl | rfl <;> decide
    by_cases hs : s1 = s2
    · subst hs
      rw [ite_eq_left rfl] at hPre
      rcases hop with rfl | rfl | rfl <;> (sym => fsteps) <;>
        first
        | exact absurd ‹_› hnotGt2
        | exact absurd rfl ‹s1 ≠ s1›
        | simpa [strCmpOpVal, cmpByteSlices] using hPre
    · rw [ite_eq_right hs] at hPre
      rcases hPre with ⟨s1Obj, s2Obj, R, hs1Addr, hc1, hs2Addr, hc2, hm, hPost⟩
      subst hs1Addr; subst hs2Addr
      have hm1 : (lcnfObjMem s1Obj ⋆ lcnfObjMem s2Obj ⋆ R) m := hm
      have hm2 : (lcnfObjMem s2Obj ⋆ (lcnfObjMem s1Obj ⋆ R)) m := fperm!% hm1
      have hmE2 := lcnfObjMem_string_elim hc2 hm2
      have hmE1 : (lcnfObjMem s1Obj ⋆
          (cell64 s2Obj.addr s2Obj.header ⋆
            cell64 (s2Obj.addr + 8#64) (BitVec.ofNat 64 ((strPayload s2Obj).length + 1)) ⋆
            cell64 (s2Obj.addr + 16#64) (BitVec.ofNat 64 s2Obj.cap) ⋆
            cell64 (s2Obj.addr + 24#64) (BitVec.ofNat 64 s2Obj.strLen) ⋆
            bytes (s2Obj.addr + 32#64) (strPayload s2Obj) ⋆
            bytes (s2Obj.addr + 32#64 + BitVec.ofNat 64 (strPayload s2Obj).length) [(0 : UInt8)] ⋆
            region (s2Obj.addr + 32#64 + BitVec.ofNat 64 (strPayload s2Obj).length + 1#64)
              (strAllocBytes s2Obj.cap - (32 + (strPayload s2Obj).length + 1)) ⋆ R)) m :=
                fperm!% hmE2
      have hmE := lcnfObjMem_string_elim hc1 hmE1
      clear hm hm1 hm2 hmE2 hmE1
      have hmC : (bytes (s1Obj.addr + 32#64) (strPayload s1Obj) ⋆
          bytes (s2Obj.addr + 32#64) (strPayload s2Obj) ⋆
          (cell64 s1Obj.addr s1Obj.header ⋆
            cell64 (s1Obj.addr + 8#64) (BitVec.ofNat 64 ((strPayload s1Obj).length + 1)) ⋆
            cell64 (s1Obj.addr + 16#64) (BitVec.ofNat 64 s1Obj.cap) ⋆
            cell64 (s1Obj.addr + 24#64) (BitVec.ofNat 64 s1Obj.strLen) ⋆
            bytes (s1Obj.addr + 32#64 + BitVec.ofNat 64 (strPayload s1Obj).length) [(0 : UInt8)] ⋆
            region (s1Obj.addr + 32#64 + BitVec.ofNat 64 (strPayload s1Obj).length + 1#64)
              (strAllocBytes s1Obj.cap - (32 + (strPayload s1Obj).length + 1)) ⋆
            cell64 s2Obj.addr s2Obj.header ⋆
            cell64 (s2Obj.addr + 8#64) (BitVec.ofNat 64 ((strPayload s2Obj).length + 1)) ⋆
            cell64 (s2Obj.addr + 16#64) (BitVec.ofNat 64 s2Obj.cap) ⋆
            cell64 (s2Obj.addr + 24#64) (BitVec.ofNat 64 s2Obj.strLen) ⋆
            bytes (s2Obj.addr + 32#64 + BitVec.ofNat 64 (strPayload s2Obj).length) [(0 : UInt8)] ⋆
            region (s2Obj.addr + 32#64 + BitVec.ofNat 64 (strPayload s2Obj).length + 1#64)
              (strAllocBytes s2Obj.cap - (32 + (strPayload s2Obj).length + 1)) ⋆ R)) m := by
        fperm hmE
      clear hmE
      rcases hop with rfl | rfl | rfl
      · sym =>
          fsteps
          · tactic =>
              have hne : BitVec.ofNat 64 ((strPayload s1Obj).length + 1) - 1#64 ≠
                  BitVec.ofNat 64 ((strPayload s2Obj).length + 1) - 1#64 := ‹_›
              rw [show (1#64 : BitVec 64) = (1 : BitVec 64) from rfl,
                str_sz_sub1_eq s1Obj hc1, str_sz_sub1_eq s2Obj hc2] at hne
              have hneN : (strPayload s1Obj).length ≠ (strPayload s2Obj).length :=
                fun h => hne (by rw [h])
              have hcmpNe : cmpByteSlices (strPayload s1Obj) (strPayload s2Obj) ≠ 1#64 :=
                fun heq => hneN (cmpByteSlices_eq_one_len _ _ heq)
              simpa [strCmpOpVal, hcmpNe] using hPost
          · ftactic =>
              rw [str_sz_sub1_eq s1Obj hc1, str_sz_sub1_eq s2Obj hc2]
              refine cmp_call_bytes Γ hr2_cmp_byte_slices hc1 hc2 hmC ?_
              sym =>
                fsteps
                · tactic =>
                    have h1 : cmpByteSlices (strPayload s1Obj) (strPayload s2Obj) = 1#64 := ‹_›
                    simpa [strCmpOpVal, h1] using hPost
                · tactic =>
                    have hn1 : cmpByteSlices (strPayload s1Obj) (strPayload s2Obj) ≠ 1#64 := ‹_›
                    simpa [strCmpOpVal, hn1] using hPost
      · sym =>
          fsteps
          ftactic =>
            rw [str_sz_sub1_eq s1Obj hc1, str_sz_sub1_eq s2Obj hc2]
            refine cmp_call_bytes Γ hr2_cmp_byte_slices hc1 hc2 hmC ?_
            sym =>
              fsteps
              · tactic =>
                  have h0 : cmpByteSlices (strPayload s1Obj) (strPayload s2Obj) = 0#64 := ‹_›
                  simpa [strCmpOpVal, h0] using hPost
              · tactic =>
                  have hn0 : cmpByteSlices (strPayload s1Obj) (strPayload s2Obj) ≠ 0#64 := ‹_›
                  simpa [strCmpOpVal, hn0] using hPost
      · sym =>
          fsteps
          ftactic =>
            rw [str_sz_sub1_eq s1Obj hc1, str_sz_sub1_eq s2Obj hc2]
            refine cmp_call_bytes Γ hr2_cmp_byte_slices hc1 hc2 hmC ?_
            sym => fsteps
  · rw [ite_eq_right hop] at hPre
    have hgt2 : 2 < op.toNat := by
      have hn0 : op.toNat ≠ 0 := fun hn => hop (Or.inl (BitVec.eq_of_toNat_eq hn))
      have hn1 : op.toNat ≠ 1 := fun hn => hop (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hn)))
      have hn2 : op.toNat ≠ 2 := fun hn => hop (Or.inr (Or.inr (BitVec.eq_of_toNat_eq hn)))
      omega
    (sym => fsteps) <;> first | exact hPre | exact absurd hgt2 ‹_›

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
