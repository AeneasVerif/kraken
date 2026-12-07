/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Src.Driver
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_check_main
public import LeanQbe.T.Examples.Arisca.Spec.Driver.arisca_check_bytes
import LeanQbe.T.Examples.Arisca.Proofs.Driver.D2Arena
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Poly1Helpers
import LeanQbe.T.Examples.Arisca.Spec.Ctx
import LeanQbe.T.Examples.Arisca.Spec.Sem
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import Kraken.Separation

/-!
# WP Soundness Proof for `arisca_check_bytes` (`Arisca.Proofs.Driver.arisca_check_bytes`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src.Driver
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Proofs.Poly

private theorem bv64_ult_sub_max_toNat (p cap : BitVec 64)
    (h : ((0xFFFFFFFFFFFFFFFF#64 - p).ult cap) = false) :
    p.toNat + cap.toNat < 2 ^ 64 := by
  have := p.isLt; have := cap.isLt
  have hmax : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  have hp : p.toNat ≤ (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat := by omega
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt,
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hp), hmax] at h
  omega

private theorem bv64_pad_eq (p : BitVec 64) :
    (((8 : BitVec 64) - (p &&& (7 : BitVec 64)) &&& (7 : BitVec 64))).toNat =
      (8 - p.toNat % 8) % 8 := by
  have h1 : (p &&& (7 : BitVec 64)).toNat = p.toNat % 8 := by
    rw [BitVec.toNat_and, show ((7 : BitVec 64)).toNat = 7 from rfl]
    simpa using Nat.and_two_pow_sub_one_eq_mod p.toNat 3
  have hlt1 : (p &&& (7 : BitVec 64)).toNat < 8 := by rw [h1]; exact Nat.mod_lt _ (by decide)
  have hsub : ((8 : BitVec 64) - (p &&& (7 : BitVec 64))).toNat = 8 - p.toNat % 8 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [show ((8 : BitVec 64)).toNat = 8 from rfl]; omega)),
      show ((8 : BitVec 64)).toNat = 8 from rfl, h1]
  rw [BitVec.toNat_and, show ((7 : BitVec 64)).toNat = 7 from rfl, hsub]
  simpa using Nat.and_two_pow_sub_one_eq_mod (8 - p.toNat % 8) 3

/-- Stronger WP soundness for `arisca_check_bytes`, additionally proving
`ret = 0#64 ∨ ret = 20#64`. -/
public theorem arisca_check_bytes_rc_wp (Γ : LeanQbe.T.Env)
    (hMain : ∀ xs m Q X, arCheckMainSpec xs m Q X →
      Γ "ar_check_main" [i64, i64, i64, i64, i64] [.bool] xs m Q X)
    {aigPtr aigLen artPtr artLen workPtr workLen : BitVec 64}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {aigBytes artBytes : List UInt8} {R : Mem 64 → Prop}
    (haigLen : aigLen.toNat = aigBytes.length)
    (hartLen : artLen.toNat = artBytes.length)
    (hm : (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
      region workPtr workLen.toNat ⋆ R) m)
    (hQ : ∀ (ret : BitVec 64) (m' : Mem 64),
      (ret = 0#64 ∨ ret = 20#64) →
      (ret = 20#64 → ∃ g : Aig,
        parseAig (toNatBytes aigBytes) = some g ∧
        ariscaCircuitProp (BitVec.ofNat 32 (Header.wordAt artBytes 2)) g) →
      (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
        region workPtr workLen.toNat ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    Func.wp Γ arisca_check_bytes_body
      (aigPtr, aigLen, artPtr, artLen, workPtr, workLen, ⟨⟩) m Q X := by
  ar_hstraight
  ar_hsplit
  · ar_hstraight; exact hQ 0#64 m (Or.inl rfl) (fun h => absurd h (by decide)) hm
  · clear hc; ar_hstraight
    ar_hsplit
    · ar_hstraight; exact hQ 0#64 m (Or.inl rfl) (fun h => absurd h (by decide)) hm
    · clear hc; ar_hstraight
      ar_hsplit
      · ar_hstraight; exact hQ 0#64 m (Or.inl rfl) (fun h => absurd h (by decide)) hm
      · have hw_ne0 : workPtr ≠ 0#64 := hc; clear hc
        have hw_pos : 0 < workPtr.toNat :=
          Nat.pos_of_ne_zero fun h0 => hw_ne0 (BitVec.eq_of_toNat_eq (by simp [h0]))
        ar_hstraight
        refine FC.Head.head_wp_jnz rfl (fun hc => ?_) (fun _ => ?_)
        · ar_hstraight; exact hQ 0#64 m (Or.inl rfl) (fun h => absurd h (by decide)) hm
        · ar_hstraight
          refine FC.Head.head_wp_jnz rfl (fun hc => ?_) (fun hc => ?_)
          · ar_hstraight; exact hQ 0#64 m (Or.inl rfl) (fun h => absurd h (by decide)) hm
          · have hartFit : artPtr.toNat + artBytes.length < 2 ^ 64 := by
              rw [← hartLen]; exact bv64_ult_sub_max_toNat artPtr artLen hc
            ar_hstraight
            refine FC.Head.head_wp_jnz rfl (fun hc => ?_) (fun hc => ?_)
            · ar_hstraight; exact hQ 0#64 m (Or.inl rfl) (fun h => absurd h (by decide)) hm
            · have hw_fit : workPtr.toNat + workLen.toNat < 2 ^ 64 :=
                bv64_ult_sub_max_toNat workPtr workLen hc
              ar_hstraight
              let padNat := (8 - workPtr.toNat % 8) % 8
              have hpad_lt8 : padNat < 8 := Nat.mod_lt _ (by decide)
              have hpad_eq :
                  (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64)) &&&
                    (7 : BitVec 64))).toNat = padNat :=
                bv64_pad_eq workPtr
              have hpad_bv :
                  (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64)) &&&
                    (7 : BitVec 64))) = BitVec.ofNat 64 padNat :=
                BitVec.eq_of_toNat_eq (by
                  rw [hpad_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
              have hpad776 :
                  (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64)) &&&
                    (7 : BitVec 64)).toNat + 776) % 2 ^ 64 = padNat + 776 := by
                rw [hpad_eq, Nat.mod_eq_of_lt (by omega)]
              ar_hsplit
              · ar_hstraight; exact hQ 0#64 m (Or.inl rfl) (fun h => absurd h (by decide)) hm
              · have hlen_ge : padNat + 776 ≤ workLen.toNat := by
                  have h776 :
                      (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64)) &&&
                        (7 : BitVec 64)) + 776#64).toNat = padNat + 776 := by
                    rw [BitVec.toNat_add, show (776#64 : BitVec 64).toNat = 776 from rfl,
                      hpad_eq, Nat.mod_eq_of_lt (by omega)]
                  have hnc : ¬ workLen.toNat < padNat + 776 := by
                    rw [← h776]; exact hc
                  omega
                clear hc
                let workBase := workPtr + BitVec.ofNat 64 padNat
                let avail := workLen.toNat - padNat
                let padR := region workPtr padNat ⋆ R
                have hm_sp2 : (region workBase 776 ⋆ (region (workBase + 776#64) (avail - 776) ⋆
                    bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆ padR)) m := by
                  have : workLen.toNat ≤ 2 ^ 64 := by omega
                  have : padNat + (776 + (avail - 776)) = workLen.toNat := by omega
                  dsimp only [workBase, padR]; framecalc using hm
                obtain ⟨zs0, hzs0, hm_arr⟩ := region776_to_array_u8 (a := workBase)
                  (R := region (workBase + 776#64) (avail - 776) ⋆
                    bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆ padR)
                  (m := m) hm_sp2
                ar_hstraight
                rw [hpad_bv]
                have hav_bv : workLen - BitVec.ofNat 64 padNat = BitVec.ofNat 64 avail := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64)]
                    omega)), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64)]
                rw [hav_bv]
                change wp Γ Q X (.group _ _) m
                refine wp_loop_group (fun (rem : Nat) (args : Tup Val [i64]) (mL : Mem 64) =>
                    let ⟨zi, ⟨⟩⟩ := args
                    zi.toNat ≤ 776 ∧ rem = 776 - zi.toNat ∧
                    ∃ zs : List (BitVec 8), zs.length = 776 ∧
                      (∀ k < zi.toNat, zs.getD k 0#8 = 0#8) ∧
                      (array (t := i8) workBase zs ⋆
                        region (workBase + 776#64) (avail - 776) ⋆
                        bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆ padR) mL) ?_ ?_
                · intro J rem ⟨zi, ⟨⟩⟩ mL hrec ⟨hzi_le, _, zs, hzs_len, hzs0_k, hmL⟩
                  ar_hstraight
                  refine FC.Head.head_wp_jnz rfl (fun hc => ?_) (fun hc => ?_)
                  · ar_hstraight
                    simp only [Arg.val, BitVec.ult, decide_eq_true_eq] at hc
                    rw [show ((776 : BitVec 64)).toNat = 776 from rfl] at hc
                    have hzi1 : (zi + 1#64).toNat = zi.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    refine wp_store_sep (c0_store_array8 (a := workBase) (i := zi) (xs := zs)
                        (R := region (workBase + 776#64) (avail - 776) ⋆
                          bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆ padR)
                        (BitVec.truncate 8 0#32) (by framecalc using hmL)
                        (by rw [hzs_len]; exact hc))
                      fun m_st hm_st => ?_
                    ar_hstraight
                    rw [show BitVec.truncate 8 0#32 = 0#8 from rfl] at hm_st
                    exact hrec (776 - (zi + 1#64).toNat) (zi + 1#64, ⟨⟩) m_st (by omega)
                      ⟨by omega, by rw [hzi1], zs.set zi.toNat 0#8, by simp [hzs_len],
                       fun k hk => by
                         rw [hzi1] at hk
                         rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
                         · rw [getD_eq_getElem (zs.set zi.toNat 0#8) 0#8
                             (by rw [List.length_set, hzs_len]; omega),
                             List.getElem_set_ne (by omega)]
                           have hk0 := hzs0_k k hlt
                           rwa [getD_eq_getElem zs 0#8 (by omega)] at hk0
                         · rw [getD_eq_getElem (zs.set zi.toNat 0#8) 0#8
                             (by rw [List.length_set, hzs_len]; omega),
                             List.getElem_set_self (by rw [List.length_set, hzs_len]; exact hc)],
                       by framecalc⟩
                  · simp only [Arg.val, BitVec.ult, decide_eq_false_iff_not] at hc
                    rw [show ((776 : BitVec 64)).toNat = 776 from rfl] at hc
                    have hzi_eq : zi.toNat = 776 := by omega
                    have hzs_rep : zs = List.replicate 776 0#8 := by
                      refine List.ext_getElem (by rw [hzs_len, List.length_replicate])
                        (fun k hk1 hk2 => ?_)
                      simp only [List.getElem_replicate]
                      have hk' := hzs0_k k (by omega)
                      rwa [getD_eq_getElem zs 0#8 (by omega)] at hk'
                    rw [hzs_rep] at hmL
                    have hmL_ctx := array_zero776_to_arCtxMem (cx := workBase)
                      (R := region (workBase + 776#64) (avail - 776) ⋆
                        bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆ padR)
                      (m := mL) (by framecalc using hmL)
                    ar_hsteps_nogrp
                    let s0 : ArCtxState :=
                      { zeroArCtxState with
                        w := workBase, wlen := BitVec.ofNat 64 avail, top := 776#64 }
                    have hwb_pos : 0 < workBase.toNat := by
                      dsimp only [workBase]
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega : workPtr.toNat + padNat < 2 ^ 64)]
                      omega
                    have hwb_toNat : workBase.toNat = workPtr.toNat + padNat := by
                      dsimp only [workBase]
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega : workPtr.toNat + padNat < 2 ^ 64)]
                    have hav64 : (BitVec.ofNat 64 avail).toNat = avail := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64)]
                    dsimp only [Arg.val]
                    apply wp_call_of_spec
                    refine hMain _ _ _ _ ⟨s0, aigBytes, artBytes, padR,
                      hwb_pos, rfl, by rw [hav64]; omega,
                      by dsimp only [s0]; rw [hav64, hwb_toNat]; omega,
                      haigLen, hartLen, hartFit,
                      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                      by dsimp only [Arg.val, s0]; rw [hav64]; framecalc,
                      fun ok m' hok ⟨s', hm'⟩ => ?_⟩
                    have hm'_reg : (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
                        region workPtr workLen.toNat ⋆ R) m' := by
                      dsimp only [Arg.val, s0, padR, workBase] at hm' ⊢; rw [hav64] at hm'
                      have : workLen.toNat ≤ 2 ^ 64 := by omega
                      have : padNat + (776 + (avail - 776)) = workLen.toNat := by omega
                      framecalc [→ arCtxMem_to_region]
                    cases ok
                    · refine FC.Head.head_wp_jnz rfl (fun h => by cases h) (fun _ => ?_)
                      ar_hstraight
                      exact hQ 0#64 m' (Or.inl rfl) (fun h => absurd h (by decide)) hm'_reg
                    · refine FC.Head.head_wp_jnz rfl (fun _ => ?_) (fun h => by cases h)
                      ar_hstraight
                      exact hQ 20#64 m' (Or.inr rfl) (fun _ => hok rfl) hm'_reg
                · intro J hJ; ar_hsteps_nogrp
                  exact hJ 776 (0#64, ⟨⟩) m ⟨Nat.zero_le _, Nat.sub_zero _, zs0, hzs0,
                    fun k hk => absurd hk (Nat.not_lt_zero k), by framecalc using hm_arr⟩

/-- WP soundness for `arisca_check_bytes(aig_ptr, aig_len, art_ptr, art_len, work_ptr,
work_len)`. -/
public theorem arisca_check_bytes_wp (Γ : LeanQbe.T.Env)
    (hMain : ∀ xs m Q X, arCheckMainSpec xs m Q X →
      Γ "ar_check_main" [i64, i64, i64, i64, i64] [.bool] xs m Q X) :
    ∀ xs m Q X, ariscaCheckBytesSpec xs m Q X →
      Func.wp Γ arisca_check_bytes_body xs m Q X := by
  rintro ⟨aigPtr, aigLen, artPtr, artLen, workPtr, workLen, ⟨⟩⟩ m Q X
    ⟨aigBytes, artBytes, R, haigLen, hartLen, hm, hQ⟩
  exact arisca_check_bytes_rc_wp Γ hMain haigLen hartLen hm
    (fun ret m' _ h20 hm' => hQ ret m' h20 hm')

end LeanQbe.T.Examples.Arisca.Proofs.Driver
