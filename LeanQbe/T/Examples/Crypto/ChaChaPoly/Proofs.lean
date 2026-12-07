/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.ChaChaPoly.CoreProofs
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas

/-!
# Top-Level RFC 8439 ChaCha20-Poly1305 `wp`, `ModuleOk`, & `Func.IsCT` Proofs (`Proofs.lean`)

Re-exports `CoreProofs` and completes:
1. `chacha20XorCore_wp` (64-byte `8 × i64` word-accelerated ChaCha20 stream XOR + byte tail).
2. Exported C ABI entry-point `wp` theorems (`poly1305Mac_wp`, `chacha20Xor_wp`, `aeadSeal_wp`,
   `aeadOpen_wp`) and closed `chaChaPolyMod_ok : ModuleOk chaChaPolyEnv chaChaPolyMod`.
3. Static DOIT safety (`chaChaPoly_all_doitSafe`) and dynamic SmoothCT constant-time
   noninterference (`ctEq16_isCT`, `poly1305StepBlock_isCT`, `poly1305Finish_isCT`,
   `chachaQrMem_isCT`, `ctMaskBytes_isCT`, `aeadSeal_isCT`, `aeadOpen_isCT`,
   `ct_noninterference`, and conjoined `Func.wp_and_ct_conj`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.ChaChaPoly

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt

local macro "step_call" : tactic => `(tactic| (
  apply wp_call_direct
  simp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]))

public theorem chacha20XorCore_wp :
    ∀ args m Q X, chacha20XorCoreSpec args m Q X →
      Func.wp chaChaPolyEnv chacha20XorCoreBody args m Q X := by
  rintro ⟨out, ks64, inp, len, kn44, ctr0, ⟨⟩⟩ m Q X
    ⟨oldOut, oldKs, inBs, keyBs, nonceBs, R, houtL, hksL, hkeyL, hnonceL, hinLt, rfl, hm, hQ⟩
  let ConstR := Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ R
  let State (preOut remOut ksCur : List UInt8) (rop rip rlen : BitVec 64) (rctr : BitVec 32)
      (m1 : Mem 64) : Prop :=
    let off := preOut.length; let remIn := inBs.drop off
    off ≤ inBs.length ∧ remOut.length = remIn.length ∧ ksCur.length = 64 ∧
    rlen = BitVec.ofNat 64 remIn.length ∧
    rop = out + BitVec.ofNat 64 off ∧ rip = inp + BitVec.ofNat 64 off ∧
    preOut ++ chacha20_xor keyBs rctr nonceBs remIn = chacha20_xor keyBs ctr0 nonceBs inBs ∧
    (Eq (preOut.At out) ⋆ Eq (remOut.At rop) ⋆ Eq (ksCur.At ks64) ⋆ Eq (inBs.At inp) ⋆ ConstR) m1
  dsimp only [Func.wp, chacha20XorCoreBody]; wp_unfold
  refine wp_join_group
    (fun (rop, rip, rlen, rctr, ()) m1 =>
      ∃ preOut remOut ksCur, remOut.length < 64 ∧ State preOut remOut ksCur rop rip rlen rctr m1)
    (fun _ ⟨rop, rip, rlen, rctr, ⟨⟩⟩ m1 ⟨preOut, remOut, ksCur, hremLt64,
      hoffLe, hremOutL, hksCurL, hrlen, hrop, hrip, hstreamEq, hm1⟩ => ?_)
    (fun JTail hTail => ?_)
  · subst hrlen hrop hrip; wp_unfold
    let off := preOut.length; let remIn := inBs.drop off
    have hremInDef : inBs.drop preOut.length = remIn := rfl
    have hoffDef : preOut.length = off := rfl
    rw [hremInDef] at hremOutL hstreamEq ⊢
    have hremInL : remIn.length = inBs.length - off := List.length_drop
    have hremInLt64 : remIn.length < 64 := hremOutL ▸ hremLt64
    refine ⟨fun hhasRem => ?_, fun hnoRem => ?_⟩
    · have hremPos : 1 ≤ remIn.length := by
        rcases Nat.eq_zero_or_pos remIn.length with h0' | hp
        · exact False.elim (hhasRem (by rw [h0']; rfl))
        · exact hp
      step_call; refine ⟨ksCur, keyBs, nonceBs,
        Eq (preOut.At out) ⋆ Eq (remOut.At (out + BitVec.ofNat 64 off)) ⋆ Eq (inBs.At inp) ⋆ R,
        hksCurL, hkeyL, hnonceL, by dsimp [ConstR] at hm1; exact sep_ac hm1, fun m2 hm2 => ?_⟩
      let ksBlk := chacha20BlockBytes keyBs rctr nonceBs
      have hksBlkL : ksBlk.length = 64 := chacha20BlockBytes_length keyBs rctr nonceBs
      let xTail := xorBytes remIn ksBlk
      have hxTailL : xTail.length = remIn.length := xorBytes_length_left remIn ksBlk (by omega)
      refine wp_loop_break_group
        (fun () m3 => (Eq (xTail.At (out + BitVec.ofNat 64 off)) ⋆
          (Eq (ksBlk.At ks64) ⋆ Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆
            Eq (preOut.At out) ⋆ Eq (inBs.At inp) ⋆ R)) m3)
        (fun n (i, ()) mT => ∃ k : Nat, k < remIn.length ∧ n = remIn.length - 1 - k ∧
          i = BitVec.ofNat 64 k ∧
          (Eq ((xTail.take k ++ remOut.drop k).At (out + BitVec.ofNat 64 off)) ⋆
            (Eq (ksBlk.At ks64) ⋆ Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆
              Eq (preOut.At out) ⋆ Eq (inBs.At inp) ⋆ R)) mT)
        (fun _ () m3 hm3 => ?_)
        (fun B L n ⟨i, ⟨⟩⟩ mT hB hL ⟨k, hk, hn, hi, hmT⟩ => ?_)
        (fun B L _ hL => by
          wp_unfold; exact hL (remIn.length - 1) (0#64, ()) m2
            ⟨0, hremPos, by omega, rfl, by simpa using (sep_ac hm2)⟩)
      · wp_unfold
        have hxorEq : chacha20_xor keyBs rctr nonceBs remIn = xTail := by
          have hne : remIn ≠ [] := fun hn => by rw [hn] at hremPos; simp at hremPos
          rw [chacha20_xor_chunk keyBs rctr nonceBs remIn hne,
            List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega),
            chacha20_xor_nil, List.append_nil]
        rw [hxorEq] at hstreamEq
        have hmerge : (Eq (preOut.At out) ⋆ Eq (xTail.At (out + BitVec.ofNat 64 off))) =
            Eq ((chacha20_xor keyBs ctr0 nonceBs inBs).At out) := by
          rw [← hstreamEq, eq_append_At out preOut xTail
            (by rw [hxTailL, hoffDef, hremInL]
                have hsum : off + (inBs.length - off) = inBs.length := by omega
                rw [hsum]; exact Nat.le_of_lt hinLt)]
        have hm3' : ((Eq (preOut.At out) ⋆ Eq (xTail.At (out + BitVec.ofNat 64 off))) ⋆
            (Eq (ksBlk.At ks64) ⋆ Eq (inBs.At inp) ⋆
              Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ R)) m3 := sep_ac hm3
        rw [hmerge] at hm3'
        exact hQ ksBlk m3 hksBlkL (sep_ac hm3')
      · subst hi; wp_unfold
        have hoffkLt : off + k < inBs.length := by omega
        have hipAddr : inp + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
            inp + BitVec.ofNat 64 (off + k) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          have h1 := Nat.lt_of_le_of_lt hoffLe hinLt
          have h2 := Nat.lt_of_lt_of_le (by omega : k < 64) (le_pow64_of_le64 (by decide))
          have h3 := Nat.lt_trans hoffkLt hinLt
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
        have hmIn : (Eq (inBs.At inp) ⋆
            (Eq ((xTail.take k ++ remOut.drop k).At (out + BitVec.ofNat 64 off)) ⋆
              Eq (ksBlk.At ks64) ⋆ Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆
              Eq (preOut.At out) ⋆ R)) mT := sep_ac hmT
        have hmKs : (Eq (ksBlk.At ks64) ⋆
            (Eq ((xTail.take k ++ remOut.drop k).At (out + BitVec.ofNat 64 off)) ⋆
              Eq (inBs.At inp) ⋆ Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆
              Eq (preOut.At out) ⋆ R)) mT := sep_ac hmT
        have hlIn := loadu8_At (i := off + k) hoffkLt (Nat.le_of_lt hinLt) hmIn
        have hlKs := loadu8_At (i := k) (by omega : k < ksBlk.length)
          (le_pow64_of_le64 (Nat.le_of_eq hksBlkL)) hmKs
        have hcurL : (xTail.take k ++ remOut.drop k).length = remIn.length := by
          rw [List.length_append, List.length_take_of_le (by omega), List.length_drop]; omega
        obtain ⟨okSt, hmT1⟩ := storeu8_At (i := k)
          (BitVec.ofNat 8 inBs[off + k].toNat ^^^ BitVec.ofNat 8 ksBlk[k].toNat)
          (by omega : k < (xTail.take k ++ remOut.drop k).length)
          (le_pow64_of_le64 (by rw [hcurL]; omega)) hmT
        refine ⟨BitVec.ofNat 8 inBs[off + k].toNat, by rw [hipAddr]; exact hlIn,
          BitVec.ofNat 8 ksBlk[k].toNat, hlKs, okSt, ?_⟩
        have hinElem : inBs[off + k] = remIn[k] := by
          dsimp only [remIn]; exact List.getElem_drop.symm
        have hxElem : UInt8.ofNat
            ((BitVec.ofNat 8 inBs[off + k].toNat ^^^ BitVec.ofNat 8 ksBlk[k].toNat).toNat) =
            xTail[k]'(by omega) := by
          rw [uint8_bv8_xor, hinElem]
          exact (xorBytes_getElem remIn ksBlk k hk (by omega)).symm
        rw [hxElem, take_append_drop_set xTail remOut k (by omega) (by omega)] at hmT1
        have hi1 : BitVec.ofNat 64 k + (1 : BitVec 64) = BitVec.ofNat 64 (k + 1) := by
          apply BitVec.eq_of_toNat_eq
          have hk64 := Nat.lt_of_lt_of_le (by omega : k < 64) (le_pow64_of_le64 (by decide))
          have hk1_64 := Nat.lt_of_le_of_lt (by omega : k + 1 ≤ 64)
            (Nat.lt_of_lt_of_le (by decide : 64 < 2 ^ 7)
              (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64)))
          simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hk1_64]
        rw [hi1]
        have hr64 := Nat.lt_of_lt_of_le hremInLt64 (le_pow64_of_le64 (by decide))
        have hk1_64 := Nat.lt_of_le_of_lt (by omega : k + 1 ≤ 64)
          (Nat.lt_of_lt_of_le (by decide : 64 < 2 ^ 7)
            (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64)))
        refine ⟨fun hmore => ?_, fun hdone => ?_⟩
        · have hk1 : k + 1 < remIn.length := by
            rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hk1_64, Nat.mod_eq_of_lt hr64] at hmore
            exact hmore
          exact hL (remIn.length - 1 - (k + 1)) (BitVec.ofNat 64 (k + 1), ()) _ (by omega)
            ⟨k + 1, hk1, by omega, rfl, hmT1⟩
        · have hk1 : k + 1 = remIn.length := by
            have hnot : ¬ ((BitVec.ofNat 64 (k + 1)).ult (BitVec.ofNat 64 remIn.length) = true) :=
              Bool.eq_false_iff.mp hdone
            rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hk1_64, Nat.mod_eq_of_lt hr64] at hnot
            omega
          rw [hk1, List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil] at hmT1
          exact hB () _ hmT1
    · have hrem0 : remIn.length = 0 := by
        have h0' : (BitVec.ofNat 64 remIn.length).toNat = 0 := by rw [hnoRem]; rfl
        have hr64 := Nat.lt_of_lt_of_le hremInLt64 (le_pow64_of_le64 (by decide))
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr64] at h0'
        exact h0'
      have hremInNil : remIn = [] := List.eq_nil_of_length_eq_zero hrem0
      have hremOutNil : remOut = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hremInNil, chacha20_xor_nil, List.append_nil] at hstreamEq
      rw [hremOutNil, ← eq_nil_At _, hstreamEq] at hm1
      dsimp [ConstR] at hm1
      have hm1' : (emp ⋆ (Eq ((chacha20_xor keyBs ctr0 nonceBs inBs).At out) ⋆
          Eq (ksCur.At ks64) ⋆ Eq (inBs.At inp) ⋆
          Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ R)) m1 := sep_ac hm1
      rw [emp_sep] at hm1'
      exact hQ ksCur m1 hksCurL hm1'
  · wp_unfold
    have hinitState : State [] oldOut oldKs out inp (BitVec.ofNat 64 inBs.length) ctr0 m := by
      refine ⟨Nat.zero_le _, by simpa using houtL, hksL, rfl, by simp, by simp, by simp, ?_⟩
      dsimp [ConstR]
      rw [← eq_nil_At out]
      have hm' : (Eq (oldOut.At out) ⋆ Eq (oldKs.At ks64) ⋆ Eq (inBs.At inp) ⋆
          (Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ R)) m := sep_ac hm
      have hm'' : (emp ⋆ (Eq (oldOut.At (out + 0)) ⋆ Eq (oldKs.At ks64) ⋆ Eq (inBs.At inp) ⋆
          (Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ R))) m := by
        rw [emp_sep]; simpa using hm'
      exact sep_ac hm''
    refine ⟨fun hge64 => ?_, fun hlt64 => ?_⟩
    · have hinGe64 : 64 ≤ inBs.length := by
        simpa [BitVec.ule_iff_toNat_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hinLt] using hge64
      refine wp_loop_break_group
        (fun (nop, nip, nlen, nctr, ()) mB =>
          ∃ preOut remOut ksCur, remOut.length < 64 ∧
            State preOut remOut ksCur nop nip nlen nctr mB)
        (fun n (cop, cip, clen, cctr, ()) mB =>
          ∃ preOut remOut ksCur, 64 ≤ remOut.length ∧
            n = remOut.length / 64 - 1 ∧
            State preOut remOut ksCur cop cip clen cctr mB)
        (fun _ ⟨nop, nip, nlen, nctr, ⟨⟩⟩ mB hpost => by
          wp_unfold; exact hTail (nop, nip, nlen, nctr, ()) mB hpost)
        (fun B L n ⟨cop, cip, clen, cctr, ⟨⟩⟩ mB hB hL
          ⟨preOut, remOut, ksCur, hremGe64, hn,
            hoffLe, hremOutL, hksCurL, hclen, hcop, hcip, hstreamEq, hmB⟩ => ?_)
        (fun B L _ hL => by
          wp_unfold
          exact hL (oldOut.length / 64 - 1) (out, inp, BitVec.ofNat 64 inBs.length, ctr0, ()) m
            ⟨[], oldOut, oldKs, houtL ▸ hinGe64, rfl, hinitState⟩)
      subst hclen hcop hcip
      let off := preOut.length
      let remIn := inBs.drop off
      have hremInDef : inBs.drop preOut.length = remIn := rfl
      rw [hremInDef] at hremOutL hstreamEq ⊢
      have hremInL : remIn.length = inBs.length - off := List.length_drop
      have hremInGe64 : 64 ≤ remIn.length := hremOutL ▸ hremGe64
      step_call
      refine ⟨ksCur, keyBs, nonceBs,
        Eq (preOut.At out) ⋆ Eq (remOut.At (out + BitVec.ofNat 64 off)) ⋆
          Eq (inBs.At inp) ⋆ R,
        hksCurL, hkeyL, hnonceL, by dsimp [ConstR] at hmB; exact sep_ac hmB,
        fun mC hmC => ?_⟩
      let ksBlk := chacha20BlockBytes keyBs cctr nonceBs
      have hksBlkL : ksBlk.length = 64 := chacha20BlockBytes_length keyBs cctr nonceBs
      obtain ⟨hKsW, hfKsW⟩ := bytesToWords64_spec 8 ksBlk (by omega)
      obtain ⟨hInW, hfInW⟩ := bytesToWords64_spec 8 (remIn.take 64)
        (by rw [List.length_take_of_le hremInGe64])
      obtain ⟨hOutW, hfOutW⟩ := bytesToWords64_spec 8 (remOut.take 64)
        (by rw [List.length_take_of_le hremGe64])
      let ksWs := bytesToWords64 8 ksBlk
      let inWs := bytesToWords64 8 (remIn.take 64)
      let outWs := bytesToWords64 8 (remOut.take 64)
      have hKsWL : ksWs.length = 8 := hKsW
      have hInWL : inWs.length = 8 := hInW
      have hOutWL : outWs.length = 8 := hOutW
      have hAtKs : Eq (ksBlk.At ks64) = array64 ks64 ksWs := by
        rw [array64_eq_At ks64 ksWs (le_pow64_of_le64 (by simp [hKsWL])), hfKsW]
      have hAtRemOut : Eq (remOut.At (out + BitVec.ofNat 64 off)) =
          (array64 (out + BitVec.ofNat 64 off) outWs ⋆
            Eq ((remOut.drop 64).At (out + BitVec.ofNat 64 off + 64))) := by
        conv => lhs; rw [← List.take_append_drop 64 remOut]
        have htk64 : (remOut.take 64).length = 64 := List.length_take_of_le hremGe64
        rw [eq_append_At (out + BitVec.ofNat 64 off) (remOut.take 64) (remOut.drop 64)
              (by rw [← List.length_append, List.take_append_drop, hremOutL]
                  exact Nat.le_trans (by omega) (Nat.le_of_lt hinLt)),
            htk64, array64_eq_At (out + BitVec.ofNat 64 off) outWs
              (le_pow64_of_le64 (by simp [hOutWL])), hfOutW]
        rfl
      have hAtIn : Eq (inBs.At inp) =
          (Eq ((inBs.take off).At inp) ⋆
            array64 (inp + BitVec.ofNat 64 off) inWs ⋆
            Eq ((remIn.drop 64).At (inp + BitVec.ofNat 64 off + 64))) := by
        have hsp1 : inBs = inBs.take off ++ (remIn.take 64 ++ remIn.drop 64) := by
          dsimp [remIn]; rw [List.take_append_drop, List.take_append_drop]
        conv => lhs; rw [hsp1]
        have htkOff : (inBs.take off).length = off := List.length_take_of_le hoffLe
        have htk64 : (remIn.take 64).length = 64 := List.length_take_of_le hremInGe64
        rw [eq_append_At inp (inBs.take off) (remIn.take 64 ++ remIn.drop 64)
              (by rw [htkOff, List.take_append_drop, hremInL]
                  have : off + (inBs.length - off) = inBs.length := by omega
                  rw [this]; exact Nat.le_of_lt hinLt),
            htkOff,
            eq_append_At (inp + BitVec.ofNat 64 off) (remIn.take 64) (remIn.drop 64)
              (by rw [← List.length_append, List.take_append_drop]
                  exact Nat.le_trans (by omega) (Nat.le_of_lt hinLt)),
            htk64, array64_eq_At (inp + BitVec.ofNat 64 off) inWs
              (le_pow64_of_le64 (by simp [hInWL])), hfInW]
        ac_rfl
      let zWs := List.zipWith (· ^^^ ·) inWs ksWs
      have hzWL : zWs.length = 8 := by simp [zWs, hInWL, hKsWL]
      let FrameW := array64 ks64 ksWs ⋆ array64 (inp + BitVec.ofNat 64 off) inWs ⋆
        Eq ((inBs.take off).At inp) ⋆ Eq ((remIn.drop 64).At (inp + BitVec.ofNat 64 off + 64)) ⋆
        Eq ((remOut.drop 64).At (out + BitVec.ofNat 64 off + 64)) ⋆
        Eq (preOut.At out) ⋆ ConstR
      have hmC0 : (array64 (out + BitVec.ofNat 64 off) outWs ⋆ FrameW) mC := by
        dsimp [FrameW, ConstR]
        rw [hAtKs, hAtRemOut, hAtIn] at hmC
        exact sep_ac hmC
      refine wp_loop_break_group
        (fun () mW => (array64 (out + BitVec.ofNat 64 off) zWs ⋆ FrameW) mW)
        (fun nw (j, ()) mW => ∃ k : Nat, k < 8 ∧ nw = 7 - k ∧ j = BitVec.ofNat 64 (8 * k) ∧
          (array64 (out + BitVec.ofNat 64 off) (zWs.take k ++ outWs.drop k) ⋆ FrameW) mW)
        (fun _ () mW hmW => ?_)
        (fun BW LW nw ⟨j, ⟨⟩⟩ mW hBW hLW ⟨k, hk, hnw, hj, hmW⟩ => ?_)
        (fun BW LW _ hLW => by
          wp_unfold
          exact hLW 7 (0#64, ()) mC ⟨0, by decide, rfl, rfl, by simpa using hmC0⟩)
      · wp_unfold
        have hAtZ : array64 (out + BitVec.ofNat 64 off) zWs =
            Eq ((xorBytes (remIn.take 64) ksBlk).At (out + BitVec.ofNat 64 off)) := by
          rw [array64_eq_At (out + BitVec.ofNat 64 off) zWs (le_pow64_of_le64 (by simp [hzWL]))]
          dsimp [zWs]
          rw [flatMap_u64ToLE_zipWith_xor inWs ksWs (by omega), hfInW, hfKsW]
        let x64 := xorBytes (remIn.take 64) ksBlk
        have hx64L : x64.length = 64 := by
          dsimp [x64]
          rw [xorBytes_length_left _ _ (by rw [hksBlkL]; exact List.length_take_le 64 remIn),
            List.length_take_of_le hremInGe64]
        let preOut1 := preOut ++ x64
        have hpreOut1L : preOut1.length = off + 64 := by simp [preOut1, off, hx64L]
        have hmergeOut : (Eq (preOut.At out) ⋆ Eq (x64.At (out + BitVec.ofNat 64 off))) =
            Eq (preOut1.At out) := by
          dsimp [preOut1]
          rw [eq_append_At out preOut x64
            (by rw [hx64L]
                exact Nat.le_trans
                  (by dsimp [remIn] at hremInGe64; rw [List.length_drop] at hremInGe64; omega)
                  (Nat.le_of_lt hinLt))]
        have hoff64Lt : off + 64 ≤ inBs.length := by omega
        have haddrOut : out + BitVec.ofNat 64 off + (64 : BitVec 64) =
            out + BitVec.ofNat 64 (off + 64) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          have h1 := Nat.lt_of_le_of_lt hoffLe hinLt
          have h2 := Nat.lt_of_le_of_lt hoff64Lt hinLt
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt h1, show (64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt h2]
        have haddrIn : inp + BitVec.ofNat 64 off + (64 : BitVec 64) =
            inp + BitVec.ofNat 64 (off + 64) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          have h1 := Nat.lt_of_le_of_lt hoffLe hinLt
          have h2 := Nat.lt_of_le_of_lt hoff64Lt hinLt
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt h1, show (64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt h2]
        have hclenSub : BitVec.ofNat 64 remIn.length - (64 : BitVec 64) =
            BitVec.ofNat 64 (inBs.drop (off + 64)).length := by
          apply BitVec.eq_of_toNat_eq
          have hrLt : remIn.length < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) hinLt
          have hdLt : (inBs.drop (off + 64)).length < 2 ^ 64 :=
            Nat.lt_of_le_of_lt (by rw [List.length_drop]; omega) hinLt
          have hle64 : (64 : BitVec 64) ≤ BitVec.ofNat 64 remIn.length := by
            rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrLt]
            exact hremInGe64
          rw [BitVec.toNat_sub_of_le hle64, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hrLt, Nat.mod_eq_of_lt hdLt,
            show (64 : BitVec 64).toNat = 64 from rfl, hremInL, List.length_drop]; omega
        have hstreamNext :
            preOut1 ++ chacha20_xor keyBs (cctr + 1#32) nonceBs (inBs.drop (off + 64)) =
              chacha20_xor keyBs ctr0 nonceBs inBs := by
          have hne : remIn ≠ [] := fun hn => by rw [hn] at hremInGe64; simp at hremInGe64
          have hdrop64 : remIn.drop 64 = inBs.drop (off + 64) := by
            dsimp [remIn]; rw [List.drop_drop, Nat.add_comm]
          dsimp [preOut1, x64]
          rw [List.append_assoc, ← hdrop64, ← chacha20_xor_chunk keyBs cctr nonceBs remIn hne,
            hstreamEq]
        have hmNext :
            (Eq (preOut1.At out) ⋆ Eq ((remOut.drop 64).At (out + BitVec.ofNat 64 (off + 64))) ⋆
              Eq (ksBlk.At ks64) ⋆ Eq (inBs.At inp) ⋆ ConstR) mW := by
          dsimp [FrameW] at hmW
          rw [hAtZ] at hmW
          have hmW1 : ((Eq (preOut.At out) ⋆ Eq (x64.At (out + BitVec.ofNat 64 off))) ⋆
              ((Eq ((inBs.take off).At inp) ⋆ array64 (inp + BitVec.ofNat 64 off) inWs ⋆
                Eq ((remIn.drop 64).At (inp + BitVec.ofNat 64 off + 64))) ⋆
                Eq ((remOut.drop 64).At (out + BitVec.ofNat 64 off + 64)) ⋆
                array64 ks64 ksWs ⋆ ConstR)) mW := sep_ac hmW
          rw [hmergeOut, ← hAtIn, ← hAtKs, haddrOut] at hmW1
          exact sep_ac hmW1
        have hst1 : State preOut1 (remOut.drop 64) ksBlk
            (out + BitVec.ofNat 64 off + 64) (inp + BitVec.ofNat 64 off + 64)
            (BitVec.ofNat 64 remIn.length - 64) (cctr + 1#32) mW := by
          dsimp only [State]
          refine ⟨by rw [hpreOut1L]; exact hoff64Lt,
            by rw [hpreOut1L, List.length_drop, List.length_drop, hremOutL]; omega,
            hksBlkL,
            by rw [hpreOut1L]; exact hclenSub,
            by rw [hpreOut1L]; exact haddrOut,
            by rw [hpreOut1L]; exact haddrIn,
            by rw [hpreOut1L]; exact hstreamNext,
            by rw [haddrOut]; exact hmNext⟩
        have hdLt : (inBs.drop (off + 64)).length < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (by rw [List.length_drop]; omega) hinLt
        refine ⟨fun hmoreB => ?_, fun hdoneB => ?_⟩
        · have hge64' : 64 ≤ (remOut.drop 64).length := by
            rw [hclenSub, BitVec.ule_iff_toNat_le,
              show (64 : BitVec 64).toNat = 64 from rfl,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdLt, List.length_drop] at hmoreB
            rw [List.length_drop, hremOutL]; omega
          have hdivLt : (remOut.drop 64).length / 64 - 1 < remOut.length / 64 - 1 := by
            rw [List.length_drop] at hge64' ⊢; omega
          exact hL ((remOut.drop 64).length / 64 - 1)
            (out + BitVec.ofNat 64 off + 64, inp + BitVec.ofNat 64 off + 64,
              BitVec.ofNat 64 remIn.length - 64, cctr + 1#32, ()) mW
            (by rw [hn]; exact hdivLt)
            ⟨preOut1, remOut.drop 64, ksBlk, hge64', rfl, hst1⟩
        · have hlt64' : (remOut.drop 64).length < 64 := by
            rw [hclenSub] at hdoneB
            have hnot : ¬ ((64 : BitVec 64).ule (BitVec.ofNat 64 (inBs.drop (off + 64)).length) =
                true) := Bool.eq_false_iff.mp hdoneB
            rw [BitVec.ule_iff_toNat_le, show (64 : BitVec 64).toNat = 64 from rfl,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdLt, List.length_drop] at hnot
            rw [List.length_drop, hremOutL]; omega
          exact hB (out + BitVec.ofNat 64 off + 64, inp + BitVec.ofNat 64 off + 64,
            BitVec.ofNat 64 remIn.length - 64, cctr + 1#32, ()) mW
            ⟨preOut1, remOut.drop 64, ksBlk, hlt64', hst1⟩
      · subst hj; wp_unfold
        have hcurWL : (zWs.take k ++ outWs.drop k).length = 8 := by
          rw [List.length_append, List.length_take_of_le (by omega), List.length_drop, hOutWL]
          omega
        have hmInW : (array64 (inp + BitVec.ofNat 64 off) inWs ⋆
            (array64 (out + BitVec.ofNat 64 off) (zWs.take k ++ outWs.drop k) ⋆
              array64 ks64 ksWs ⋆ Eq ((inBs.take off).At inp) ⋆
              Eq ((remIn.drop 64).At (inp + BitVec.ofNat 64 off + 64)) ⋆
              Eq ((remOut.drop 64).At (out + BitVec.ofNat 64 off + 64)) ⋆
              Eq (preOut.At out) ⋆ ConstR)) mW := by
          dsimp [FrameW] at hmW; exact sep_ac hmW
        have hmKsW : (array64 ks64 ksWs ⋆
            (array64 (out + BitVec.ofNat 64 off) (zWs.take k ++ outWs.drop k) ⋆
              array64 (inp + BitVec.ofNat 64 off) inWs ⋆ Eq ((inBs.take off).At inp) ⋆
              Eq ((remIn.drop 64).At (inp + BitVec.ofNat 64 off + 64)) ⋆
              Eq ((remOut.drop 64).At (out + BitVec.ofNat 64 off + 64)) ⋆
              Eq (preOut.At out) ⋆ ConstR)) mW := by
          dsimp [FrameW] at hmW; exact sep_ac hmW
        have hlInW := loadVal_array64 (i := k) (by omega : k < inWs.length) hmInW
        have hlKsW := loadVal_array64 (i := k) (by omega : k < ksWs.length) hmKsW
        obtain ⟨okStW, hmW1⟩ := store_array64 (i := k)
          (inWs[k]'(by omega) ^^^ ksWs[k]'(by omega))
          (by omega : k < (zWs.take k ++ outWs.drop k).length) hmW
        refine ⟨inWs[k]'(by omega), hlInW, ksWs[k]'(by omega), hlKsW, okStW, ?_⟩
        have hsetW : (zWs.take k ++ outWs.drop k).set k
            (inWs[k]'(by omega) ^^^ ksWs[k]'(by omega)) =
            zWs.take (k + 1) ++ outWs.drop (k + 1) := by
          have hzElem : inWs[k]'(by omega) ^^^ ksWs[k]'(by omega) = zWs[k]'(by omega) := by
            simp [zWs]
          rw [hzElem]
          exact take_append_drop_set zWs outWs k (by omega) (by omega)
        rw [hsetW] at hmW1
        have hj1 : BitVec.ofNat 64 (8 * k) + (8 : BitVec 64) = BitVec.ofNat 64 (8 * (k + 1)) := by
          apply BitVec.eq_of_toNat_eq
          have h1 := Nat.lt_of_le_of_lt (by omega : 8 * (k + 1) ≤ 64)
            (Nat.lt_of_lt_of_le (by decide : 64 < 2 ^ 7)
              (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64)))
          have h2 := Nat.lt_of_lt_of_le (by omega : 8 * k < 64) (le_pow64_of_le64 (by decide))
          simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h1,
            show 8 * k + 8 = 8 * (k + 1) by omega]
        rw [hj1]
        refine ⟨fun hmoreW => ?_, fun hdoneW => ?_⟩
        · have hk1 : k + 1 < 8 := by
            have h1 := Nat.lt_of_le_of_lt (by omega : 8 * (k + 1) ≤ 64)
              (Nat.lt_of_lt_of_le (by decide : 64 < 2 ^ 7)
                (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64)))
            have h64 : 8 * (k + 1) < 64 := by
              simpa [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] using hmoreW
            omega
          exact hLW (7 - (k + 1)) (BitVec.ofNat 64 (8 * (k + 1)), ()) _ (by omega)
            ⟨k + 1, hk1, rfl, rfl, hmW1⟩
        · have hk1 : k + 1 = 8 := by
            have hnot0 : ¬ ((BitVec.ofNat 64 (8 * (k + 1))).ult (64 : BitVec 64) = true) :=
              Bool.eq_false_iff.mp hdoneW
            have h1 := Nat.lt_of_le_of_lt (by omega : 8 * (k + 1) ≤ 64)
              (Nat.lt_of_lt_of_le (by decide : 64 < 2 ^ 7)
                (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64)))
            have hnot : ¬ (8 * (k + 1) < 64) := by
              simpa [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] using hnot0
            omega
          rw [hk1, List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil] at hmW1
          exact hBW () _ hmW1
    · have hinLt64 : inBs.length < 64 := by
        have hnot0 : ¬ ((64 : BitVec 64).ule (BitVec.ofNat 64 inBs.length) = true) :=
          Bool.eq_false_iff.mp hlt64
        have hnot : ¬ (64 ≤ inBs.length) := by
          simpa [BitVec.ule_iff_toNat_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hinLt] using hnot0
        omega
      exact hTail (out, inp, BitVec.ofNat 64 inBs.length, ctr0, ()) m
        ⟨[], oldOut, oldKs, houtL ▸ hinLt64, hinitState⟩

/-! ### Exported C ABI Entry-Point `wp` Proofs & Closed `chaChaPolyMod_ok` -/

private theorem bv64_ofNat_eq_const_iff {n c : Nat} (hn : n < 2 ^ 64) (hc : c ≤ 64) :
    BitVec.ofNat 64 n = BitVec.ofNat 64 c ↔ n = c := by
  have hcLt : c < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hc (Nat.lt_of_lt_of_le (by decide : 64 < 2 ^ 7)
      (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64)))
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hcLt] using h1
  · rintro rfl; rfl

private theorem poly1305Mac_tail_eq {rClamp acc0 acc1 acc2 : Nat} {msgBs : List UInt8}
    {m0 m1' : BitVec 64}
    (hhorner : m0.toNat + 2 ^ 64 * m1'.toNat =
      leBytesToNat (msgBs.drop (16 * (msgBs.length / 16))) +
        (1 : BitVec 64).toNat * 2 ^ (8 * (msgBs.drop (16 * (msgBs.length / 16))).length))
    (hremPos : 1 ≤ (msgBs.drop (16 * (msgBs.length / 16))).length)
    (hacc1 : acc1 = poly1305Blocks rClamp acc0 (msgBs.take (16 * (msgBs.length / 16))))
    (hacc2 : acc2 =
      ((acc1 + (m0.toNat + 2 ^ 64 * m1'.toNat + 2 ^ 128 * (0 : BitVec 64).toNat)) * rClamp) %
        p1305) :
    acc2 = poly1305Blocks rClamp acc0 msgBs := by
  let fullLen := 16 * (msgBs.length / 16)
  let fullBs := msgBs.take fullLen
  let tailBs := msgBs.drop fullLen
  have hfullL : fullBs.length = fullLen := List.length_take_of_le (Nat.mul_div_le msgBs.length 16)
  have htailLt16 : tailBs.length < 16 := by
    clear hhorner hacc1 hacc2
    dsimp only [tailBs, fullLen]; rw [List.length_drop]
    have hm := Nat.mod_lt msgBs.length (by decide : 0 < 16)
    omega
  have hfullMod16 : fullBs.length % 16 = 0 := by
    clear hhorner hacc1 hacc2; rw [hfullL]; omega
  have hremPos' : 1 ≤ tailBs.length := hremPos
  have hneT : tailBs ≠ [] := fun hn => by rw [hn] at hremPos'; simp at hremPos'
  have hbv : m0.toNat + 2 ^ 64 * m1'.toNat + 2 ^ 128 * (0 : BitVec 64).toNat =
      poly1305BlockVal tailBs := by
    rw [bv64_zero_toNat, Nat.mul_zero, Nat.add_zero]
    have h1 : (1 : BitVec 64).toNat * 2 ^ (8 * tailBs.length) = 2 ^ (8 * tailBs.length) := by
      rw [bv64_one_toNat, Nat.one_mul]
    exact hhorner.trans (congrArg (leBytesToNat tailBs + ·) h1)
  have hsp : msgBs = fullBs ++ tailBs := (List.take_append_drop fullLen msgBs).symm
  have hle16 : tailBs.length ≤ 16 := Nat.le_of_lt htailLt16
  conv => rhs; rw [hsp]
  rw [poly1305Blocks_append rClamp fullBs tailBs acc0 hfullMod16, ← hacc1,
    poly1305Blocks_chunk rClamp acc1 tailBs hneT,
    List.take_of_length_le hle16, List.drop_eq_nil_of_le hle16, poly1305Blocks_nil,
    ← hbv, ← hacc2]

private theorem bv_add_16_24 (x : BitVec 64) : x + 16#64 + 24#64 = x + 40#64 := by
  rw [BitVec.add_assoc]; rfl
private theorem bv_add_32_12 (x : BitVec 64) : x + 32#64 + 12#64 = x + 44#64 := by
  rw [BitVec.add_assoc]; rfl
private theorem bv_add_32_32 (x : BitVec 64) : x + 32#64 + 32#64 = x + 64#64 := by
  rw [BitVec.add_assoc]; rfl
private theorem bv_add_64_8 (x : BitVec 64) : x + 64#64 + 8#64 = x + 72#64 := by
  rw [BitVec.add_assoc]; rfl

public theorem poly1305Mac_wp :
    ∀ args m Q X, poly1305MacEnvSpec args m Q X →
      Func.wp chaChaPolyEnv poly1305MacBody args m Q X := by
  rintro ⟨tag_ws, key32, key_len, msg, msg_len, ⟨⟩⟩ m Q X
    ⟨ws0, keyBs, msgBs, R, hwsL, hkLt, hmLt, rfl, rfl, hm, hQ⟩
  dsimp only [Func.wp, poly1305MacBody]; wp_unfold
  have hkIff := bv64_ofNat_eq_const_iff hkLt (by decide : 32 ≤ 64)
  refine ⟨fun hok => ?_, fun hbad => ?_⟩
  · have hk32 : keyBs.length = 32 := hkIff.mp hok
    let tag0 := ws0.take 16
    let st0 := (ws0.drop 16).take 24
    let tail0 := ws0.drop 40
    have htag0L : tag0.length = 16 := List.length_take_of_le (by omega)
    have hst0L : st0.length = 24 := by simp [st0, hwsL]
    have htail0L : tail0.length = 16 := by simp [tail0, hwsL]
    obtain ⟨hlT, hfT⟩ := bytesToWords64_spec 2 tail0 (by omega)
    obtain ⟨t0, t1, hwT⟩ := list2_eq hlT; rw [hwT] at hfT
    have hAtWs0 : Eq (ws0.At tag_ws) =
        (Eq (tag0.At tag_ws) ⋆ Eq (st0.At (tag_ws + 16)) ⋆ array64 (tag_ws + 40) [t0, t1]) := by
      have hsp : ws0 = tag0 ++ (st0 ++ tail0) := by
        dsimp [tag0, st0, tail0]
        have hd : ws0.drop 40 = (ws0.drop 16).drop 24 := by rw [List.drop_drop]
        rw [hd, List.take_append_drop, List.take_append_drop]
      conv => lhs; rw [hsp]
      rw [eq_append_At tag_ws tag0 (st0 ++ tail0)
            (le_pow64_of_le64 (by rw [htag0L, List.length_append, hst0L, htail0L]; decide)),
          htag0L,
          eq_append_At (tag_ws + 16#64) st0 tail0
            (le_pow64_of_le64 (by rw [hst0L, htail0L]; decide)),
          hst0L, ← hfT,
          ← array64_eq_At (tag_ws + 16#64 + 24#64) [t0, t1] (le_pow64_of_le64 (by simp))]
      simp only [BitVec.ofNat_eq_ofNat]; rw [bv_add_16_24]; ac_rfl
    step_call
    refine ⟨st0,
      Eq (tag0.At tag_ws) ⋆ array64 (tag_ws + 40) [t0, t1] ⋆
        Eq (keyBs.At key32) ⋆ Eq (msgBs.At msg) ⋆ R,
      Nat.lt_of_le_of_lt (by omega : st0.length ≤ 24)
        (Nat.lt_of_lt_of_le (by decide : 24 < 64) (le_pow64_of_le64 (by decide))),
      by rw [hst0L]; rfl,
      by rw [hAtWs0] at hm; exact sep_ac hm,
      fun m1 hm1 => ?_⟩
    have hz24 : Eq ((List.replicate st0.length 0).At (tag_ws + 16)) =
        array64 (tag_ws + 16) [0#64, 0#64, 0#64] := by
      rw [hst0L, array64_eq_At (tag_ws + 16) [0#64, 0#64, 0#64] (le_pow64_of_le64 (by simp))]
      rfl
    rw [hz24] at hm1
    wp_unfold
    obtain ⟨hnblk, hrem, hoffEq, hremEq0⟩ := feedPadded_shifts hmLt
    let fullLen := 16 * (msgBs.length / 16)
    let fullBs := msgBs.take fullLen
    let tailBs := msgBs.drop fullLen
    have hfullL : fullBs.length = 16 * (BitVec.ofNat 64 msgBs.length >>> (4 : Nat)).toNat := by
      rw [hnblk]; exact List.length_take_of_le (Nat.mul_div_le msgBs.length 16)
    have htailL : tailBs.length = msgBs.length % 16 := by
      dsimp [tailBs, fullLen]; rw [List.length_drop]; omega
    have hAtMsg : Eq (msgBs.At msg) =
        (Eq (fullBs.At msg) ⋆ Eq (tailBs.At (msg + BitVec.ofNat 64 fullLen))) := by
      conv => lhs; rw [← List.take_append_drop fullLen msgBs]
      rw [eq_append_At msg fullBs tailBs
            (by rw [← List.length_append]; dsimp [fullBs, tailBs]
                rw [List.take_append_drop]; exact Nat.le_of_lt hmLt),
          show fullBs.length = fullLen by
            dsimp [fullBs]; exact List.length_take_of_le (Nat.mul_div_le msgBs.length 16)]
    step_call
    refine ⟨0#64, 0#64, 0#64, fullBs, keyBs,
      Eq (tag0.At tag_ws) ⋆ array64 (tag_ws + 40) [t0, t1] ⋆
        Eq (tailBs.At (msg + BitVec.ofNat 64 fullLen)) ⋆ R,
      by decide, by omega, le_pow64_of_le64 (by omega), hfullL,
      Nat.le_trans (List.length_take_le _ _)
        (Nat.le_trans (Nat.mul_div_le msgBs.length 16) (Nat.le_of_lt hmLt)),
      by rw [hAtMsg] at hm1; exact sep_ac hm1,
      fun h0' h1' h2' m2 hh2' hacc1 hm2 => ?_⟩
    wp_unfold
    have h0Acc : poly1305AccVal 0#64 0#64 0#64 = 0 := rfl
    rw [h0Acc] at hacc1
    have finishAndWipe :
        ∀ (fh0 fh1 fh2 ft0 ft1 : BitVec 64) (mF : Mem 64),
          fh2.toNat ≤ 4 →
          poly1305AccVal fh0 fh1 fh2 =
            poly1305Blocks (poly1305Clamp (leBytesToNat (keyBs.take 16))) 0 msgBs →
          (array64 (tag_ws + 16) [fh0, fh1, fh2] ⋆ array64 (tag_ws + 40) [ft0, ft1] ⋆
            Eq (tag0.At tag_ws) ⋆ Eq (keyBs.At key32) ⋆ Eq (msgBs.At msg) ⋆ R) mF →
          wp chaChaPolyEnv Q X
            (.call "poly1305_finish" (as := [i64, i64, i64]) (bs := [])
              (.var tag_ws, .var (tag_ws + 16), .var key32, ()) fun () =>
             .call "memzero_bytes" (as := [i64, i64]) (bs := [])
              (.var (tag_ws + 16), .imm 40, ()) fun () =>
             .ret (.imm 1, ())) mF := by
      intro fh0 fh1 fh2 ft0 ft1 mF hfh2 hfacc hmF
      step_call
      refine ⟨fh0, fh1, fh2, tag0, keyBs,
        array64 (tag_ws + 40) [ft0, ft1] ⋆ Eq (msgBs.At msg) ⋆ R,
        hfh2, htag0L, hk32,
        by change (Eq (tag0.At tag_ws) ⋆ array64 (tag_ws + 16) [fh0, fh1, fh2] ⋆
             Eq (keyBs.At key32) ⋆
             (array64 (tag_ws + 40) [ft0, ft1] ⋆ Eq (msgBs.At msg) ⋆ R)) mF
           exact sep_ac hmF,
        fun mF1 hmF1 => ?_⟩
      rw [hfacc] at hmF1
      let scr40 := [fh0, fh1, fh2, ft0, ft1].flatMap u64ToLE
      have hscr40L : scr40.length = 40 := by simp [scr40, u64ToLE, natToLEBytes_length]
      have hAtScr : Eq (scr40.At (tag_ws + 16)) =
          (array64 (tag_ws + 16) [fh0, fh1, fh2] ⋆ array64 (tag_ws + 40) [ft0, ft1]) := by
        have hsp : scr40 = [fh0, fh1, fh2].flatMap u64ToLE ++ [ft0, ft1].flatMap u64ToLE := rfl
        rw [hsp, eq_append_At (tag_ws + 16) ([fh0, fh1, fh2].flatMap u64ToLE)
              ([ft0, ft1].flatMap u64ToLE)
              (le_pow64_of_le64 (by simp [u64ToLE, natToLEBytes_length])),
            show ([fh0, fh1, fh2].flatMap u64ToLE).length = 24 by
              simp [u64ToLE, natToLEBytes_length],
            ← array64_eq_At (tag_ws + 16) [fh0, fh1, fh2] (le_pow64_of_le64 (by simp)),
            ← array64_eq_At (tag_ws + 16 + 24#64) [ft0, ft1] (le_pow64_of_le64 (by simp))]
        simp [BitVec.add_assoc]
      step_call
      refine ⟨scr40,
        Eq ((poly1305_mac keyBs msgBs).At tag_ws) ⋆ Eq (keyBs.At key32) ⋆ Eq (msgBs.At msg) ⋆ R,
        Nat.lt_of_le_of_lt (by omega : scr40.length ≤ 40)
          (Nat.lt_of_lt_of_le (by decide : 40 < 64) (le_pow64_of_le64 (by decide))),
        by rw [hscr40L]; rfl,
        by change (Eq ((poly1305_mac keyBs msgBs).At tag_ws) ⋆
             array64 (tag_ws + 16) [fh0, fh1, fh2] ⋆ Eq (keyBs.At key32) ⋆
             (array64 (tag_ws + 40) [ft0, ft1] ⋆ Eq (msgBs.At msg) ⋆ R)) mF1 at hmF1
           rw [hAtScr]; exact sep_ac hmF1,
        fun mF2 hmF2 => ?_⟩
      wp_unfold
      rw [hscr40L] at hmF2
      have hmerge56 :
          (Eq ((poly1305_mac keyBs msgBs).At tag_ws) ⋆
            Eq ((List.replicate 40 0).At (tag_ws + 16))) =
            Eq ((poly1305_mac keyBs msgBs ++ List.replicate 40 0).At tag_ws) := by
        rw [eq_append_At tag_ws (poly1305_mac keyBs msgBs) (List.replicate 40 0)
              (le_pow64_of_le64 (by rw [poly1305_mac_length, List.length_replicate]; decide)),
            poly1305_mac_length]
        rfl
      have hmF2' : ((Eq ((poly1305_mac keyBs msgBs).At tag_ws) ⋆
          Eq ((List.replicate 40 0).At (tag_ws + 16))) ⋆
          (Eq (keyBs.At key32) ⋆ Eq (msgBs.At msg) ⋆ R)) mF2 := sep_ac hmF2
      rw [hmerge56] at hmF2'
      exact hQ 1#64 (poly1305_mac keyBs msgBs) (List.replicate 40 0) mF2
        (poly1305_mac_length _ _) List.length_replicate (Or.inr rfl)
        ⟨fun _ => hk32, fun _ => rfl⟩ (fun _ => ⟨rfl, rfl⟩) (sep_ac hmF2')
    refine ⟨fun hhasRem => ?_, fun hnoRem => ?_⟩
    · have hremPos : 1 ≤ tailBs.length := by
        rcases Nat.eq_zero_or_pos tailBs.length with h0'' | hp
        · exfalso; apply hhasRem
          apply BitVec.eq_of_toNat_eq
          rw [hrem]; change msgBs.length % 16 = 0; omega
        · exact hp
      have htailLt16 : tailBs.length < 16 := by rw [htailL]; exact Nat.mod_lt _ (by decide)
      have hremEq : (BitVec.ofNat 64 msgBs.length &&& (15 : BitVec 64)) =
          BitVec.ofNat 64 tailBs.length := by rw [htailL]; exact hremEq0
      step_call
      refine ⟨tailBs, t0, t1,
        Eq (tag0.At tag_ws) ⋆ array64 (tag_ws + 16) [h0', h1', h2'] ⋆
          Eq (keyBs.At key32) ⋆ Eq (fullBs.At msg) ⋆ R,
        hremPos, htailLt16, hremEq, Nat.le_refl 1,
        by rw [hoffEq]
           change (Eq (tailBs.At (msg + BitVec.ofNat 64 fullLen)) ⋆ array64 (tag_ws + 40) [t0, t1] ⋆
             (Eq (tag0.At tag_ws) ⋆ array64 (tag_ws + 16) [h0', h1', h2'] ⋆
               Eq (keyBs.At key32) ⋆ Eq (fullBs.At msg) ⋆ R)) m2
           exact sep_ac hm2,
        fun m0 m1' m3 hhorner hm3 => ?_⟩
      wp_unfold
      have hmT :
          (array64 (tag_ws + 40) [m0, m1'] ⋆
            (Eq (tag0.At tag_ws) ⋆ array64 (tag_ws + 16) [h0', h1', h2'] ⋆
              Eq (keyBs.At key32) ⋆ Eq (fullBs.At msg) ⋆
              Eq (tailBs.At (msg + BitVec.ofNat 64 fullLen)) ⋆ R)) m3 := by
        rw [hoffEq] at hm3
        change (Eq (tailBs.At (msg + BitVec.ofNat 64 fullLen)) ⋆ array64 (tag_ws + 40) [m0, m1'] ⋆
          (Eq (tag0.At tag_ws) ⋆ array64 (tag_ws + 16) [h0', h1', h2'] ⋆
            Eq (keyBs.At key32) ⋆ Eq (fullBs.At msg) ⋆ R)) m3 at hm3
        exact sep_ac hm3
      refine ⟨m0, by simpa using loadVal_array64 (i := 0) (by simp) hmT,
        m1', by simpa [BitVec.add_assoc] using loadVal_array64 (i := 1) (by simp) hmT, ?_⟩
      step_call
      refine ⟨h0', h1', h2', keyBs,
        Eq (tag0.At tag_ws) ⋆ array64 (tag_ws + 40) [m0, m1'] ⋆ Eq (msgBs.At msg) ⋆ R,
        hh2', Nat.zero_le 1, by omega, le_pow64_of_le64 (by omega),
        by rw [hAtMsg]; exact sep_ac hmT,
        fun nh0 nh1 nh2 m4 hnh2 hacc2 hm4 => ?_⟩
      exact finishAndWipe nh0 nh1 nh2 m0 m1' m4 hnh2
        (poly1305Mac_tail_eq hhorner hremPos hacc1 hacc2) (sep_ac hm4)
    · have hrem0 : msgBs.length % 16 = 0 := by rw [← hrem, hnoRem]; rfl
      have htailNil : tailBs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hfullEq : fullBs = msgBs := by
        have h1 := List.take_append_drop fullLen msgBs
        change fullBs ++ tailBs = msgBs at h1
        simpa [htailNil] using h1
      rw [hfullEq] at hacc1
      have hm2' : (array64 (tag_ws + 16) [h0', h1', h2'] ⋆ array64 (tag_ws + 40) [t0, t1] ⋆
          Eq (tag0.At tag_ws) ⋆ Eq (keyBs.At key32) ⋆ Eq (msgBs.At msg) ⋆ R) m2 := by
        rw [hAtMsg]; exact sep_ac hm2
      exact finishAndWipe h0' h1' h2' t0 t1 m2 hh2' hacc1 hm2'
  · have hne32 : keyBs.length ≠ 32 := fun h32 => hbad (hkIff.mpr h32)
    have hsp : ws0.take 16 ++ ws0.drop 16 = ws0 := List.take_append_drop 16 ws0
    refine hQ 0#64 (ws0.take 16) (ws0.drop 16) m
      (List.length_take_of_le (by omega)) (by simp [hwsL]) (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun h => absurd h hne32⟩
      (fun h => absurd h (by decide)) (by rw [hsp]; exact hm)

public theorem chacha20Xor_wp :
    ∀ args m Q X, chacha20XorEnvSpec args m Q X →
      Func.wp chaChaPolyEnv chacha20XorBody args m Q X := by
  rintro ⟨out, ks64, knc48, knc_len, inp, len, ⟨⟩⟩ m Q X
    ⟨out0, ks0, kncBs, inBs, R, houtL, hksL, hkncLt, hinLt, rfl, rfl, hm, hQ⟩
  dsimp only [Func.wp, chacha20XorBody]; wp_unfold
  have hkIff := bv64_ofNat_eq_const_iff hkncLt (by decide : 48 ≤ 64)
  refine ⟨fun hok => ?_, fun hbad => ?_⟩
  · have hk48 : kncBs.length = 48 := hkIff.mp hok
    let keyBs := kncBs.take 32
    let nonceBs := (kncBs.drop 32).take 12
    let ctrBs := kncBs.drop 44
    have hkeyL : keyBs.length = 32 := List.length_take_of_le (by omega)
    have hnonceL : nonceBs.length = 12 := by simp [nonceBs, hk48]
    have hctrL : ctrBs.length = 4 := by simp [ctrBs, hk48]
    have hAtCtr : Eq (ctrBs.At (knc48 + 44)) =
        array (t := i32) (knc48 + 44) [u32FromLE ctrBs] := by
      rw [array32_eq_At (knc48 + 44) [u32FromLE ctrBs] (le_pow64_of_le64 (by simp))]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [u32ToLE_u32FromLE (by omega : 4 ≤ ctrBs.length),
        List.take_of_length_le (by omega : ctrBs.length ≤ 4)]
    have hAtKnc : Eq (kncBs.At knc48) =
        (Eq (keyBs.At knc48) ⋆ Eq (nonceBs.At (knc48 + 32)) ⋆ Eq (ctrBs.At (knc48 + 44))) := by
      have hsp : kncBs = keyBs ++ (nonceBs ++ ctrBs) := by
        dsimp [keyBs, nonceBs, ctrBs]
        have hd : kncBs.drop 44 = (kncBs.drop 32).drop 12 := by rw [List.drop_drop]
        rw [hd, List.take_append_drop, List.take_append_drop]
      conv => lhs; rw [hsp]
      rw [eq_append_At knc48 keyBs (nonceBs ++ ctrBs)
            (le_pow64_of_le64 (by rw [hkeyL, List.length_append, hnonceL, hctrL]; decide)),
          hkeyL,
          eq_append_At (knc48 + 32#64) nonceBs ctrBs
            (le_pow64_of_le64 (by rw [hnonceL, hctrL]; decide)),
          hnonceL]
      simp only [BitVec.ofNat_eq_ofNat]; rw [bv_add_32_12]; ac_rfl
    have hmCtr : (array (t := i32) (knc48 + 44) [u32FromLE ctrBs] ⋆
        (Eq (keyBs.At knc48) ⋆ Eq (nonceBs.At (knc48 + 32)) ⋆
          Eq (out0.At out) ⋆ Eq (ks0.At ks64) ⋆ Eq (inBs.At inp) ⋆ R)) m := by
      rw [hAtKnc, hAtCtr] at hm; exact sep_ac hm
    have hlCtr := loadVal_array (t := i32) (i := 0) (le_pow64_of_le64 (by decide)) (by simp) hmCtr
    simp only [Nat.mul_zero, BitVec.add_zero] at hlCtr
    refine ⟨u32FromLE ctrBs, hlCtr, ?_⟩
    step_call
    refine ⟨out0, ks0, inBs, keyBs, nonceBs,
      Eq (ctrBs.At (knc48 + 44)) ⋆ R,
      houtL, hksL, hkeyL, hnonceL, hinLt, rfl,
      by rw [hAtKnc] at hm; exact sep_ac hm,
      fun ks' m1 hks'L hm1 => ?_⟩
    step_call
    refine ⟨ks',
      Eq ((chacha20_xor keyBs (u32FromLE ctrBs) nonceBs inBs).At out) ⋆
        Eq (kncBs.At knc48) ⋆ Eq (inBs.At inp) ⋆ R,
      Nat.lt_of_le_of_lt (by omega : ks'.length ≤ 64)
        (Nat.lt_of_lt_of_le (by decide : 64 < 2 ^ 7)
          (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64))),
      by rw [hks'L]; rfl,
      by rw [hAtKnc]; exact sep_ac hm1,
      fun m2 hm2 => ?_⟩
    wp_unfold
    rw [hks'L] at hm2
    exact hQ 1#64 (chacha20_xor keyBs (u32FromLE ctrBs) nonceBs inBs) (List.replicate 64 0) m2
      (chacha20_xor_length _ _ _ _) List.length_replicate (Or.inr rfl)
      ⟨fun _ => hk48, fun _ => rfl⟩ (fun _ => ⟨rfl, rfl⟩) (sep_ac hm2)
  · have hne48 : kncBs.length ≠ 48 := fun h48 => hbad (hkIff.mpr h48)
    exact hQ 0#64 out0 ks0 m houtL hksL (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun h => absurd h hne48⟩
      (fun h => absurd h (by decide)) hm

public theorem aeadSeal_wp :
    ∀ args m Q X, aeadSealEnvSpec args m Q X →
      Func.wp chaChaPolyEnv aeadSealBody args m Q X := by
  rintro ⟨out_ws, kn44, aad, aad_len, pt, pt_len, ⟨⟩⟩ m Q X
    ⟨ws0, knBs, aadBs, ptBs, R, hwsL, hknL, haadLt, hpt88Le, rfl, rfl, hm, hQ⟩
  have hptLt : ptBs.length < 2 ^ 64 := by omega
  let keyBs := knBs.take 32
  let nonceBs := knBs.drop 32
  have hkeyL : keyBs.length = 32 := List.length_take_of_le (by omega)
  have hnonceL : nonceBs.length = 12 := by simp [nonceBs, hknL]
  have hAtKn : Eq (knBs.At kn44) = (Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32))) := by
    conv => lhs; rw [← List.take_append_drop 32 knBs]
    rw [eq_append_At kn44 keyBs nonceBs
          (le_pow64_of_le64 (by rw [hkeyL, hnonceL]; decide)), hkeyL]
    simp only [BitVec.ofNat_eq_ofNat]
  let out0 := ws0.take ptBs.length
  let tag0 := (ws0.drop ptBs.length).take 16
  let ks0 := (ws0.drop (ptBs.length + 16)).take 64
  let tail8 := ws0.drop (ptBs.length + 80)
  have hout0L : out0.length = ptBs.length := List.length_take_of_le (by omega)
  have htag0L : tag0.length = 16 := by simp [tag0, hwsL]
  have hks0L : ks0.length = 64 := by simp [ks0, hwsL]
  have htail8L : tail8.length = 8 := by simp [tail8, hwsL]
  let tag_p := out_ws + BitVec.ofNat 64 ptBs.length
  let ws72 := tag_p + 16
  have hAtWs0 : Eq (ws0.At out_ws) =
      (Eq (out0.At out_ws) ⋆ Eq (tag0.At tag_p) ⋆
        Eq (ks0.At ws72) ⋆ Eq (tail8.At (ws72 + 64))) := by
    have hsp : ws0 = out0 ++ (tag0 ++ (ks0 ++ tail8)) := by
      dsimp [out0, tag0, ks0, tail8]
      have hd1 : ws0.drop (ptBs.length + 80) = (ws0.drop (ptBs.length + 16)).drop 64 := by
        rw [List.drop_drop, show ptBs.length + 16 + 64 = ptBs.length + 80 by omega]
      have hd2 : ws0.drop (ptBs.length + 16) = (ws0.drop ptBs.length).drop 16 := by
        rw [List.drop_drop, Nat.add_comm]
      rw [hd1, List.take_append_drop, hd2, List.take_append_drop, List.take_append_drop]
    conv => lhs; rw [hsp]
    rw [eq_append_At out_ws out0 (tag0 ++ (ks0 ++ tail8))
          (by rw [hout0L, List.length_append, htag0L, List.length_append, hks0L, htail8L]
              exact hpt88Le),
        hout0L,
        eq_append_At tag_p tag0 (ks0 ++ tail8)
          (Nat.le_trans (by rw [htag0L, List.length_append, hks0L, htail8L]; decide : _ ≤ 2 ^ 7)
            (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64))),
        htag0L,
        eq_append_At (tag_p + 16#64) ks0 tail8
          (Nat.le_trans (by rw [hks0L, htail8L]; decide : ks0.length + tail8.length ≤ 2 ^ 7)
            (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64))),
        hks0L]
    dsimp only [ws72]
    simp only [BitVec.ofNat_eq_ofNat]; ac_rfl
  dsimp only [Func.wp, aeadSealBody]; wp_unfold
  step_call
  refine ⟨out0, ks0, ptBs, keyBs, nonceBs,
    Eq (tag0.At tag_p) ⋆ Eq (tail8.At (ws72 + 64)) ⋆ Eq (aadBs.At aad) ⋆ R,
    hout0L, hks0L, hkeyL, hnonceL, hptLt, rfl,
    by rw [hAtWs0, hAtKn] at hm
       dsimp only [tag_p, ws72] at hm ⊢
       exact sep_ac hm,
    fun ks1 m1 hks1L hm1 => ?_⟩
  let ctBs := chacha20_xor keyBs 1#32 nonceBs ptBs
  have hctL : ctBs.length = ptBs.length := chacha20_xor_length _ _ _ _
  step_call
  refine ⟨ks1, keyBs, nonceBs,
    Eq (ctBs.At out_ws) ⋆ Eq (tag0.At tag_p) ⋆ Eq (tail8.At (ws72 + 64)) ⋆
      Eq (aadBs.At aad) ⋆ Eq (ptBs.At pt) ⋆ R,
    hks1L, hkeyL, hnonceL,
    by dsimp only [tag_p, ws72, ctBs] at hm1 ⊢; exact sep_ac hm1,
    fun m2 hm2 => ?_⟩
  let blk0 := chacha20BlockBytes keyBs 0#32 nonceBs
  have hblk0L : blk0.length = 64 := chacha20BlockBytes_length _ _ _
  let otk := aeadPoly1305Key keyBs nonceBs
  have hotkL : otk.length = 32 := by
    dsimp [otk, aeadPoly1305Key]; exact List.length_take_of_le (by rw [hblk0L]; decide)
  let scr40 := blk0.drop 32 ++ tail8
  have hscr40L : scr40.length = 40 := by simp [scr40, hblk0L, htail8L]
  have hAtWs72 : (Eq (blk0.At ws72) ⋆ Eq (tail8.At (ws72 + 64))) =
      (Eq (otk.At ws72) ⋆ Eq (scr40.At (ws72 + 32))) := by
    have hsp : blk0 = otk ++ blk0.drop 32 := (List.take_append_drop 32 blk0).symm
    conv => lhs; rw [hsp]
    rw [eq_append_At ws72 otk (blk0.drop 32)
          (le_pow64_of_le64 (by rw [hotkL, List.length_drop, hblk0L]; decide)),
        hotkL]
    conv => rhs; rw [show scr40 = blk0.drop 32 ++ tail8 from rfl,
      eq_append_At (ws72 + 32) (blk0.drop 32) tail8
        (le_pow64_of_le64 (by rw [List.length_drop, hblk0L, htail8L]; decide)),
      show (blk0.drop 32).length = 32 by simp [hblk0L]]
    simp only [BitVec.ofNat_eq_ofNat]; rw [bv_add_32_32]; ac_rfl
  step_call
  refine ⟨tag0, otk, scr40, aadBs, ctBs,
    Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ Eq (ptBs.At pt) ⋆ R,
    htag0L, hotkL, hscr40L, haadLt, by rw [hctL]; exact hptLt,
    rfl, by rw [hctL],
    by change (Eq (blk0.At ws72) ⋆ Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆
         (Eq (ctBs.At out_ws) ⋆ Eq (tag0.At tag_p) ⋆ Eq (tail8.At (ws72 + 64)) ⋆
           Eq (aadBs.At aad) ⋆ Eq (ptBs.At pt) ⋆ R)) m2 at hm2
       have hm2' : ((Eq (blk0.At ws72) ⋆ Eq (tail8.At (ws72 + 64))) ⋆
         (Eq (tag0.At tag_p) ⋆ Eq (aadBs.At aad) ⋆ Eq (ctBs.At out_ws) ⋆
           Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ Eq (ptBs.At pt) ⋆ R)) m2 :=
         sep_ac hm2
       rw [hAtWs72] at hm2'
       dsimp only [tag_p, ws72] at hm2' ⊢
       exact sep_ac hm2',
    fun scr40' m3 hscr40'L hm3 => ?_⟩
  let ws72' := otk ++ scr40'
  have hws72'L : ws72'.length = 72 := by simp [ws72', hotkL, hscr40'L]
  have hAtWs72' : Eq (ws72'.At ws72) = (Eq (otk.At ws72) ⋆ Eq (scr40'.At (ws72 + 32))) := by
    dsimp [ws72']
    rw [eq_append_At ws72 otk scr40'
          (Nat.le_trans (by rw [hotkL, hscr40'L]; decide : otk.length + scr40'.length ≤ 2 ^ 7)
            (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64))),
        hotkL]
  step_call
  refine ⟨ws72',
    Eq (ctBs.At out_ws) ⋆ Eq ((poly1305_mac otk (aeadMacData aadBs ctBs)).At tag_p) ⋆
      Eq (knBs.At kn44) ⋆ Eq (aadBs.At aad) ⋆ Eq (ptBs.At pt) ⋆ R,
    Nat.lt_of_le_of_lt (by omega : ws72'.length ≤ 72)
      (Nat.lt_of_lt_of_le (by decide : 72 < 2 ^ 7)
        (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64))),
    by rw [hws72'L]; rfl,
    by rw [hAtWs72', hAtKn]
       dsimp only [tag_p, ws72] at hm3 ⊢
       exact sep_ac hm3,
    fun m4 hm4 => ?_⟩
  wp_unfold
  rw [hws72'L] at hm4
  let tagBs := poly1305_mac otk (aeadMacData aadBs ctBs)
  have htagBsL : tagBs.length = 16 := poly1305_mac_length _ _
  have hcombEq : aeadSealCombined keyBs nonceBs aadBs ptBs = ctBs ++ tagBs := rfl
  have hAtOutAll :
      Eq (((aeadSealCombined keyBs nonceBs aadBs ptBs) ++ List.replicate 72 0).At out_ws) =
      (Eq (ctBs.At out_ws) ⋆ Eq (tagBs.At tag_p) ⋆ Eq ((List.replicate 72 0).At ws72)) := by
    rw [hcombEq, List.append_assoc,
      eq_append_At out_ws ctBs (tagBs ++ List.replicate 72 0)
        (by rw [hctL, List.length_append, htagBsL, List.length_replicate]; exact hpt88Le),
      hctL,
      eq_append_At tag_p tagBs (List.replicate 72 0)
        (Nat.le_trans (by rw [htagBsL, List.length_replicate]; decide : _ ≤ 2 ^ 7)
          (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64))),
      htagBsL]
    dsimp only [tag_p, ws72]
    simp only [BitVec.ofNat_eq_ofNat]; ac_rfl
  change (Eq ((List.replicate 72 0).At ws72) ⋆
    (Eq (ctBs.At out_ws) ⋆ Eq (tagBs.At tag_p) ⋆
      Eq (knBs.At kn44) ⋆ Eq (aadBs.At aad) ⋆ Eq (ptBs.At pt) ⋆ R)) m4 at hm4
  have hm4' : ((Eq (ctBs.At out_ws) ⋆ Eq (tagBs.At tag_p) ⋆ Eq ((List.replicate 72 0).At ws72)) ⋆
      (Eq (knBs.At kn44) ⋆ Eq (aadBs.At aad) ⋆ Eq (ptBs.At pt) ⋆ R)) m4 := sep_ac hm4
  rw [← hAtOutAll] at hm4'
  exact hQ m4 (sep_ac hm4')

public theorem aeadOpen_wp :
    ∀ args m Q X, aeadOpenEnvSpec args m Q X →
      Func.wp chaChaPolyEnv aeadOpenBody args m Q X := by
  rintro ⟨out_ws, kn44, aad, aad_len, ct_tag, ct_tag_len, ⟨⟩⟩ m Q X
    ⟨ws0, knBs, aadBs, ctTagBs, ctLen, R,
      hctTagL, hwsL, hknL, haadLt, hct88Le, rfl, rfl, hm, hQ⟩
  have hctTagLt : ctTagBs.length < 2 ^ 64 := by omega
  have hctLt : ctLen < 2 ^ 64 := by omega
  dsimp only [Func.wp, aeadOpenBody]; wp_unfold
  refine ⟨fun hshort => ?_, fun hlong => ?_⟩
  · exfalso
    rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctTagLt,
      show (16 : BitVec 64).toNat = 16 from rfl] at hshort
    omega
  · have hsub16 : BitVec.ofNat 64 ctTagBs.length - (16 : BitVec 64) = BitVec.ofNat 64 ctLen := by
      apply BitVec.eq_of_toNat_eq
      have hle16 : (16 : BitVec 64) ≤ BitVec.ofNat 64 ctTagBs.length := by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctTagLt]
        change 16 ≤ ctTagBs.length; omega
      rw [BitVec.toNat_sub_of_le hle16, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hctTagLt, Nat.mod_eq_of_lt hctLt,
        show (16 : BitVec 64).toNat = 16 from rfl]
      omega
    let keyBs := knBs.take 32
    let nonceBs := knBs.drop 32
    have hkeyL : keyBs.length = 32 := List.length_take_of_le (by omega)
    have hnonceL : nonceBs.length = 12 := by simp [nonceBs, hknL]
    have hAtKn : Eq (knBs.At kn44) = (Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32))) := by
      conv => lhs; rw [← List.take_append_drop 32 knBs]
      rw [eq_append_At kn44 keyBs nonceBs
            (le_pow64_of_le64 (by rw [hkeyL, hnonceL]; decide)), hkeyL]
      simp only [BitVec.ofNat_eq_ofNat]
    let ctBs := ctTagBs.take ctLen
    let tagIn := ctTagBs.drop ctLen
    have hctBsL : ctBs.length = ctLen := List.length_take_of_le (by omega)
    have htagInL : tagIn.length = 16 := by simp [tagIn, hctTagL]
    let tag_in := ct_tag + BitVec.ofNat 64 ctLen
    have hAtCtTag : Eq (ctTagBs.At ct_tag) = (Eq (ctBs.At ct_tag) ⋆ Eq (tagIn.At tag_in)) := by
      conv => lhs; rw [← List.take_append_drop ctLen ctTagBs]
      rw [eq_append_At ct_tag ctBs tagIn
            (by rw [hctBsL, htagInL, ← hctTagL]; exact Nat.le_of_lt hctTagLt),
          hctBsL]
    let out0 := ws0.take ctLen
    let ks0 := (ws0.drop ctLen).take 64
    let tail8 := ((ws0.drop ctLen).drop 64).take 8
    let calcTag0 := ws0.drop (ctLen + 72)
    have hout0L : out0.length = ctLen := List.length_take_of_le (by omega)
    have hks0L : ks0.length = 64 := by simp [ks0, hwsL]
    have htail8L : tail8.length = 8 := by simp [tail8, hwsL]
    have hcalc0L : calcTag0.length = 16 := by simp [calcTag0, hwsL]
    let ws72 := out_ws + BitVec.ofNat 64 ctLen
    let calc_tag := ws72 + 72
    have hAtWs0 : Eq (ws0.At out_ws) =
        (Eq (out0.At out_ws) ⋆ Eq (ks0.At ws72) ⋆
          Eq (tail8.At (ws72 + 64)) ⋆ Eq (calcTag0.At calc_tag)) := by
      have hsp : ws0 = out0 ++ (ks0 ++ (tail8 ++ calcTag0)) := by
        dsimp [out0, ks0, tail8, calcTag0]
        have hd : ws0.drop (ctLen + 72) = ((ws0.drop ctLen).drop 64).drop 8 := by
          rw [List.drop_drop, List.drop_drop, show ctLen + 64 + 8 = ctLen + 72 by omega]
        rw [hd, List.take_append_drop, List.take_append_drop, List.take_append_drop]
      conv => lhs; rw [hsp]
      rw [eq_append_At out_ws out0 (ks0 ++ (tail8 ++ calcTag0))
            (by rw [hout0L, List.length_append, hks0L, List.length_append, htail8L, hcalc0L]
                exact hct88Le),
          hout0L,
          eq_append_At ws72 ks0 (tail8 ++ calcTag0)
            (Nat.le_trans (by rw [hks0L, List.length_append, htail8L, hcalc0L]; decide : _ ≤ 2 ^ 7)
              (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64))),
          hks0L,
          eq_append_At (ws72 + 64#64) tail8 calcTag0
            (le_pow64_of_le64 (by rw [htail8L, hcalc0L]; decide)),
          htail8L]
      dsimp only [calc_tag]
      simp only [BitVec.ofNat_eq_ofNat]; rw [bv_add_64_8]; ac_rfl
    step_call
    refine ⟨ks0, keyBs, nonceBs,
      Eq (out0.At out_ws) ⋆ Eq (tail8.At (ws72 + 64)) ⋆ Eq (calcTag0.At calc_tag) ⋆
        Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆ Eq (tagIn.At tag_in) ⋆ R,
      hks0L, hkeyL, hnonceL,
      by rw [hsub16]
         rw [hAtWs0, hAtKn, hAtCtTag] at hm
         dsimp only [ws72, calc_tag, tag_in] at hm ⊢
         exact sep_ac hm,
      fun m1 hm1 => ?_⟩
    rw [hsub16] at hm1
    let blk0 := chacha20BlockBytes keyBs 0#32 nonceBs
    have hblk0L : blk0.length = 64 := chacha20BlockBytes_length _ _ _
    let otk := aeadPoly1305Key keyBs nonceBs
    have hotkL : otk.length = 32 := by
      dsimp [otk, aeadPoly1305Key]; exact List.length_take_of_le (by rw [hblk0L]; decide)
    let scr40 := blk0.drop 32 ++ tail8
    have hscr40L : scr40.length = 40 := by simp [scr40, hblk0L, htail8L]
    have hAtWs72 : (Eq (blk0.At ws72) ⋆ Eq (tail8.At (ws72 + 64))) =
        (Eq (otk.At ws72) ⋆ Eq (scr40.At (ws72 + 32))) := by
      have hsp : blk0 = otk ++ blk0.drop 32 := (List.take_append_drop 32 blk0).symm
      conv => lhs; rw [hsp]
      rw [eq_append_At ws72 otk (blk0.drop 32)
            (le_pow64_of_le64 (by rw [hotkL, List.length_drop, hblk0L]; decide)),
          hotkL]
      conv => rhs; rw [show scr40 = blk0.drop 32 ++ tail8 from rfl,
        eq_append_At (ws72 + 32) (blk0.drop 32) tail8
          (le_pow64_of_le64 (by rw [List.length_drop, hblk0L, htail8L]; decide)),
        show (blk0.drop 32).length = 32 by simp [hblk0L]]
      simp only [BitVec.ofNat_eq_ofNat]; rw [bv_add_32_32]; ac_rfl
    step_call
    refine ⟨calcTag0, otk, scr40, aadBs, ctBs,
      Eq (out0.At out_ws) ⋆ Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆
        Eq (tagIn.At tag_in) ⋆ R,
      hcalc0L, hotkL, hscr40L, haadLt, by rw [hctBsL]; exact hctLt,
      rfl, by rw [hsub16, hctBsL],
      by rw [hsub16]
         change (Eq (blk0.At ws72) ⋆ Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆
           (Eq (out0.At out_ws) ⋆ Eq (tail8.At (ws72 + 64)) ⋆ Eq (calcTag0.At calc_tag) ⋆
             Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆ Eq (tagIn.At tag_in) ⋆ R)) m1 at hm1
         have hm1' : ((Eq (blk0.At ws72) ⋆ Eq (tail8.At (ws72 + 64))) ⋆
           (Eq (calcTag0.At calc_tag) ⋆ Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆
             Eq (out0.At out_ws) ⋆ Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆
             Eq (tagIn.At tag_in) ⋆ R)) m1 := sep_ac hm1
         rw [hAtWs72] at hm1'
         dsimp only [ws72, calc_tag, tag_in] at hm1' ⊢
         exact sep_ac hm1',
      fun scr40' m2 hscr40'L hm2 => ?_⟩
    let expTag := poly1305_mac otk (aeadMacData aadBs ctBs)
    have hexpTagL : expTag.length = 16 := poly1305_mac_length _ _
    step_call
    refine ⟨tagIn, expTag,
      Eq (out0.At out_ws) ⋆ Eq (otk.At ws72) ⋆ Eq (scr40'.At (ws72 + 32)) ⋆
        Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆
        Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ R,
      htagInL, hexpTagL,
      by rw [hsub16] at hm2 ⊢
         change (Eq (expTag.At calc_tag) ⋆ Eq (otk.At ws72) ⋆ Eq (scr40'.At (ws72 + 32)) ⋆
           Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆
           (Eq (out0.At out_ws) ⋆ Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆
             Eq (tagIn.At tag_in) ⋆ R)) m2 at hm2
         dsimp only [ws72, calc_tag, tag_in] at hm2 ⊢
         exact sep_ac hm2,
      fun m3 hm3 => ?_⟩
    let ks64_1 := otk ++ scr40'.take 32
    let tail8_1 := scr40'.drop 32
    have hks64_1L : ks64_1.length = 64 := by simp [ks64_1, hotkL, hscr40'L]
    have htail8_1L : tail8_1.length = 8 := by simp [tail8_1, hscr40'L]
    have hAtKs64_1 : (Eq (otk.At ws72) ⋆ Eq (scr40'.At (ws72 + 32))) =
        (Eq (ks64_1.At ws72) ⋆ Eq (tail8_1.At (ws72 + 64))) := by
      conv => rhs; rw [show ks64_1 = otk ++ scr40'.take 32 from rfl,
        eq_append_At ws72 otk (scr40'.take 32)
          (le_pow64_of_le64 (by rw [hotkL, List.length_take_of_le (by omega)]; decide)),
        hotkL]
      have hsp : scr40' = scr40'.take 32 ++ tail8_1 := (List.take_append_drop 32 scr40').symm
      conv => lhs; rw [hsp]
      rw [eq_append_At (ws72 + 32) (scr40'.take 32) tail8_1
            (le_pow64_of_le64 (by rw [List.length_take_of_le (by omega), htail8_1L]; decide)),
          List.length_take_of_le (by omega : 32 ≤ scr40'.length)]
      simp only [BitVec.ofNat_eq_ofNat]; rw [bv_add_32_32]; ac_rfl
    step_call
    refine ⟨out0, ks64_1, ctBs, keyBs, nonceBs,
      Eq (tail8_1.At (ws72 + 64)) ⋆ Eq (expTag.At calc_tag) ⋆
        Eq (tagIn.At tag_in) ⋆ Eq (aadBs.At aad) ⋆ R,
      hout0L.trans hctBsL.symm, hks64_1L, hkeyL, hnonceL,
      by rw [hctBsL]; exact hctLt, by rw [hsub16, hctBsL],
      by rw [hsub16] at hm3 ⊢
         change (Eq (tagIn.At tag_in) ⋆ Eq (expTag.At calc_tag) ⋆
           (Eq (out0.At out_ws) ⋆ Eq (otk.At ws72) ⋆ Eq (scr40'.At (ws72 + 32)) ⋆
             Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆
             Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ R)) m3 at hm3
         have hm3a : ((Eq (otk.At ws72) ⋆ Eq (scr40'.At (ws72 + 32))) ⋆
           (Eq (out0.At out_ws) ⋆ Eq (ctBs.At ct_tag) ⋆ Eq (keyBs.At kn44) ⋆
             Eq (nonceBs.At (kn44 + 32)) ⋆ Eq (expTag.At calc_tag) ⋆
             Eq (tagIn.At tag_in) ⋆ Eq (aadBs.At aad) ⋆ R)) m3 := sep_ac hm3
         rw [hAtKs64_1] at hm3a
         dsimp only [ws72, calc_tag, tag_in] at hm3a ⊢
         exact sep_ac hm3a,
      fun ks2 m4 hks2L hm4 => ?_⟩
    wp_unfold
    let ptRaw := chacha20_xor keyBs 1#32 nonceBs ctBs
    have hptRawL : ptRaw.length = ctLen := (chacha20_xor_length _ _ _ _).trans hctBsL
    let okBool := ctEq16 tagIn expTag
    have hkeepEq : (((if okBool then 1#64 else 0#64) : Val i64) == (1 : Val i64)) = okBool := by
      cases okBool <;> decide
    step_call
    refine ⟨ptRaw,
      Eq (ks2.At ws72) ⋆ Eq (tail8_1.At (ws72 + 64)) ⋆ Eq (expTag.At calc_tag) ⋆
        Eq (knBs.At kn44) ⋆ Eq (aadBs.At aad) ⋆ Eq (ctTagBs.At ct_tag) ⋆ R,
      by rw [hptRawL]; exact hctLt,
      by rw [hsub16, hptRawL],
      by rw [hsub16] at hm4
         change (Eq (ptRaw.At out_ws) ⋆ Eq (ks2.At ws72) ⋆ Eq (ctBs.At ct_tag) ⋆
           Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆
           (Eq (tail8_1.At (ws72 + 64)) ⋆ Eq (expTag.At calc_tag) ⋆
             Eq (tagIn.At tag_in) ⋆ Eq (aadBs.At aad) ⋆ R)) m4 at hm4
         rw [hAtKn, hAtCtTag]
         exact sep_ac hm4,
      fun m5 hm5 => ?_⟩
    rw [hkeepEq] at hm5
    let ws88 := ks2 ++ (tail8_1 ++ expTag)
    have hws88L : ws88.length = 88 := by simp [ws88, hks2L, htail8_1L, hexpTagL]
    have hAtWs88 : Eq (ws88.At ws72) =
        (Eq (ks2.At ws72) ⋆ Eq (tail8_1.At (ws72 + 64)) ⋆ Eq (expTag.At calc_tag)) := by
      dsimp [ws88]
      rw [eq_append_At ws72 ks2 (tail8_1 ++ expTag)
            (Nat.le_trans
              (by rw [hks2L, List.length_append, htail8_1L, hexpTagL]; decide : _ ≤ 2 ^ 7)
              (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64))),
          hks2L,
          eq_append_At (ws72 + 64#64) tail8_1 expTag
            (le_pow64_of_le64 (by rw [htail8_1L, hexpTagL]; decide)),
          htail8_1L]
      dsimp only [calc_tag]
      simp only [BitVec.ofNat_eq_ofNat]; rw [bv_add_64_8]; ac_rfl
    step_call
    refine ⟨ws88,
      Eq ((if okBool then ptRaw else List.replicate ptRaw.length 0).At out_ws) ⋆
        Eq (knBs.At kn44) ⋆ Eq (aadBs.At aad) ⋆ Eq (ctTagBs.At ct_tag) ⋆ R,
      Nat.lt_of_le_of_lt (by omega : ws88.length ≤ 88)
        (Nat.lt_of_lt_of_le (by decide : 88 < 2 ^ 7)
          (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64))),
      by rw [hws88L]; rfl,
      by rw [hsub16, hAtWs88]
         dsimp only [ws72, calc_tag] at hm5 ⊢
         exact sep_ac hm5,
      fun m6 hm6 => ?_⟩
    wp_unfold
    rw [hws88L, hptRawL] at hm6
    let ptOut := if okBool then ptRaw else List.replicate ctLen 0
    have hptOutL : ptOut.length = ctLen := by
      dsimp [ptOut]; cases okBool <;> simp [hptRawL]
    have hopenEq : aeadOpenCT keyBs nonceBs aadBs ctBs tagIn = (okBool, ptOut) := by
      have hb : ∀ b : Bool,
          (if b then (true, ptRaw) else (false, List.replicate ctLen 0)) =
            (b, if b then ptRaw else List.replicate ctLen 0) :=
        fun b => by cases b <;> rfl
      dsimp only [aeadOpenCT, okBool, ptOut, ptRaw, expTag, otk]
      rw [hctBsL]
      exact hb _
    have hAtFinal :
        Eq ((ptOut ++ List.replicate 88 0).At out_ws) =
          (Eq (ptOut.At out_ws) ⋆ Eq ((List.replicate 88 0).At ws72)) := by
      rw [eq_append_At out_ws ptOut (List.replicate 88 0)
            (by rw [hptOutL, List.length_replicate]; exact hct88Le),
          hptOutL]
    rw [hsub16] at hm6
    change (Eq ((List.replicate 88 0).At ws72) ⋆
      (Eq (ptOut.At out_ws) ⋆ Eq (knBs.At kn44) ⋆ Eq (aadBs.At aad) ⋆
        Eq (ctTagBs.At ct_tag) ⋆ R)) m6 at hm6
    have hm6' : ((Eq (ptOut.At out_ws) ⋆ Eq ((List.replicate 88 0).At ws72)) ⋆
        (Eq (knBs.At kn44) ⋆ Eq (aadBs.At aad) ⋆ Eq (ctTagBs.At ct_tag) ⋆ R)) m6 := sep_ac hm6
    rw [← hAtFinal] at hm6'
    have hQ' := hQ m6
    dsimp only at hQ'
    rw [hopenEq] at hQ'
    exact hQ' (sep_ac hm6')

/-- Closed `ModuleOk` functional certificate for all 16 functions in `chaChaPolyMod`. -/
public theorem chaChaPolyMod_ok : ModuleOk chaChaPolyEnv chaChaPolyMod :=
  Module.moduleOk_of_checkAcyclic chaChaPolyMod_checkAcyclic
    (fun _ h => by
      simp only [chaChaPolyMod, chaChaPolyFns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ctEq16Body_wf
      · exact memzeroBytesBody_wf
      · exact ctMaskBytesBody_wf
      · exact poly1305BlocksBody_wf
      · exact poly1305StepBlockBody_wf
      · exact poly1305HornerTailBody_wf
      · exact poly1305FinishBody_wf
      · exact poly1305FeedPaddedBody_wf
      · exact poly1305AeadMacBody_wf
      · exact chachaQrMemBody_wf
      · exact chacha20BlockBody_wf
      · exact chacha20XorCoreBody_wf
      · exact poly1305MacBody_wf
      · exact chacha20XorBody_wf
      · exact aeadSealBody_wf
      · exact aeadOpenBody_wf)
    (fun _ h xs m Q X hc => by
      simp only [chaChaPolyMod, chaChaPolyFns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ctEq16_wp chaChaPolyEnv xs m Q X hc
      · exact memzeroBytes_wp chaChaPolyEnv xs m Q X hc
      · exact ctMaskBytes_wp chaChaPolyEnv xs m Q X hc
      · exact poly1305Blocks_wp chaChaPolyEnv xs m Q X hc
      · exact poly1305StepBlock_wp chaChaPolyEnv xs m Q X hc
      · exact poly1305HornerTail_wp chaChaPolyEnv xs m Q X hc
      · exact poly1305Finish_wp chaChaPolyEnv xs m Q X hc
      · exact poly1305FeedPadded_wp xs m Q X hc
      · exact poly1305AeadMac_wp xs m Q X hc
      · exact chachaQrMem_wp chaChaPolyEnv xs m Q X hc
      · exact chacha20Block_wp xs m Q X hc
      · exact chacha20XorCore_wp xs m Q X hc
      · exact poly1305Mac_wp xs m Q X hc
      · exact chacha20Xor_wp xs m Q X hc
      · exact aeadSeal_wp xs m Q X hc
      · exact aeadOpen_wp xs m Q X hc)

/-! ## 6. Constant-Time DOIT & SmoothCT Noninterference (`Func.IsCT` & `Func.wp_and_ct_conj`) -/

/-- Static DOIT safety certificate: every single function in `chaChaPolyMod` lowers exclusively to
constant-time DOIT / `FEAT_DIT` opcodes (`0` variable-latency divisions, `0` float instructions). -/
public theorem chaChaPoly_all_doitSafe :
    chaChaPolyMod.fns.all fnIsDoitSafe = true := by rfl

public theorem ctEq16_doitSafe : funcIsDoitSafe ctEq16Body = true := by rfl
public theorem ctMaskBytes_doitSafe : funcIsDoitSafe ctMaskBytesBody = true := by rfl
public theorem poly1305Blocks_doitSafe : funcIsDoitSafe poly1305BlocksBody = true := by rfl
public theorem poly1305StepBlock_doitSafe : funcIsDoitSafe poly1305StepBlockBody = true := by rfl
public theorem poly1305Finish_doitSafe : funcIsDoitSafe poly1305FinishBody = true := by rfl
public theorem chacha20Block_doitSafe : funcIsDoitSafe chacha20BlockBody = true := by rfl
public theorem poly1305Mac_doitSafe : funcIsDoitSafe poly1305MacBody = true := by rfl
public theorem chacha20Xor_doitSafe : funcIsDoitSafe chacha20XorBody = true := by rfl
public theorem aeadSeal_doitSafe : funcIsDoitSafe aeadSealBody = true := by rfl
public theorem aeadOpen_doitSafe : funcIsDoitSafe aeadOpenBody = true := by rfl

private theorem wpGen_ct_let_eq {Γ : WpEnvG LeakTrace} {rs sig : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {op : Op Val sig}
    {k : Tup Val sig → Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace} :
    wpGen ObsSem.ct Γ Q X (.let_ op k) m tr =
      op.wp (fun r => OpCode.isDoitSafe op.code = true ∧ wpGen ObsSem.ct Γ Q X (k r) m tr) := rfl

local macro "ct_step_pure" : tactic => `(tactic|
  repeat (
    rw [wpGen_ct_let_eq]
    dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, lift3, liftCmp,
      Ty.hasFloat, Ty.isFloatTree]
    try simp only [Bool.false_eq_true, ↓reduceIte, cast_eq,
      evalBits_eq_beq, evalBits_ne_bne, evalBits_ult_eq, evalBits_ule_eq]
    refine ⟨rfl, ?_⟩))

private theorem wpGen_ct_jnz_eq {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {c : Arg Val .bool}
    {t e : Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace} :
    wpGen ObsSem.ct Γ Q X (.jnz c t e) m tr =
      ((c.val = true → wpGen ObsSem.ct Γ Q X t m (tr ++ [.branch c.val])) ∧
       (c.val = false → wpGen ObsSem.ct Γ Q X e m (tr ++ [.branch c.val]))) := rfl

private theorem eq_At_to_region {base : BitVec 64} {bs : List UInt8} {n : Nat}
    (hn : bs.length = n) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (bs.At base) ⋆ R) m) : (region base n ⋆ R) m :=
  sep_mono (fun _ hf => ⟨bs, hn, hf.symm⟩) hm

private theorem wpGen_ct_load_region {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {base : BitVec 64} {len off : Nat} {t : Ty} {a : Arg Val i64}
    {R : Mem 64 → Prop} {k : Val t → Expr Val (ContG LeakTrace) rs}
    (ht : t = i8 ∨ t = i32 ∨ t = i64)
    (hm : (region base len ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 off)
    (hoff : off + t.bytes ≤ len) (hlen : len ≤ 2 ^ 64)
    (hk : ∀ v : Val t, wpGen ObsSem.ct Γ Q X (k v) m (tr ++ [.load t a.val])) :
    wpGen ObsSem.ct Γ Q X (.load t a k) m tr := by
  obtain ⟨v, hv⟩ := load_region_bits ht hoff hlen hm
  exact ⟨v, ha ▸ hv, hk v⟩

private theorem wpGen_ct_store_region {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {base : BitVec 64} {len off : Nat} {t : Ty} {v : Arg Val t} {a : Arg Val i64}
    {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (ht : t = i8 ∨ t = i32 ∨ t = i64)
    (hm : (region base len ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 off)
    (hoff : off + t.bytes ≤ len) (hlen : len ≤ 2 ^ 64)
    (hk : ∀ m', (region base len ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ [.store t a.val])) :
    wpGen ObsSem.ct Γ Q X (.store v a k) m tr := by
  obtain ⟨hok, hm'⟩ := store_region_bits v.val ht hoff hlen hm
  exact ⟨ha ▸ hok, hk _ (ha ▸ hm')⟩

private theorem wpGen_ct_call_direct {Γ : WpEnvG LeakTrace} {rs as bs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val (ContG LeakTrace) rs}
    (hspec : Γ.call f as bs (vals args) m (tr ++ [.call f])
      (fun r m' tr' => wpGen ObsSem.ct Γ Q X (k r) m' tr') X) :
    wpGen ObsSem.ct Γ Q X (.call f (as := as) (bs := bs) args k) m tr :=
  ⟨fun r m' tr' => wpGen ObsSem.ct Γ Q X (k r) m' tr', X, hspec,
    fun _ _ _ h => h, fun _ _ _ _ _ h => h⟩

/-- Public leakage trace of `ct_eq16(pa, pb)`: 4 fixed 64-bit loads, `0` branches! -/
@[expose] public def ctEq16Leak (pa pb : BitVec 64) : LeakTrace :=
  [.load i64 pa, .load i64 (pa + 8), .load i64 pb, .load i64 (pb + 8)]

/-- `ct_eq16` satisfies SmoothCT `Func.IsCT` for arbitrary secret 16-byte tags (`0` branches). -/
public theorem ctEq16_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64) (Sec := Mem 64)
      Γ ctEq16Body
      (fun (pa, pb) _ => (pa, pb, ()))
      (fun _ m => m)
      (fun (pa, pb) m => ∃ R, (region pa 16 ⋆ region pb 16 ⋆ R) m)
      (fun (pa, pb) => ctEq16Leak pa pb) := by
  rintro ⟨pa, pb⟩ m tr₀ ⟨R, hm⟩
  have h16 : 16 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have hmA : (region pa 16 ⋆ (region pb 16 ⋆ R)) m := sep_ac hm
  have hmB : (region pb 16 ⋆ (region pa 16 ⋆ R)) m := sep_ac hm
  dsimp only [Func.wpGen, ctEq16Body]
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmA (off := 0) (by simp) (by decide) h16
    fun _ => ?_
  ct_step_pure
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmA (off := 8) rfl (by decide) h16
    fun _ => ?_
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmB (off := 0) (by simp) (by decide) h16
    fun _ => ?_
  ct_step_pure
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmB (off := 8) rfl (by decide) h16
    fun _ => ?_
  ct_step_pure
  dsimp only [wpGen, vals, Arg.val]
  simp [ctEq16Leak, List.append_assoc]

/-- Two-run secret-tag noninterference for `ct_eq16`. -/
public theorem ctEq16_noninterference (Γ : WpEnvG LeakTrace) (pa pb : BitVec 64)
    {m₁ m₂ : Mem 64}
    (hv₁ : ∃ R, (region pa 16 ⋆ region pb 16 ⋆ R) m₁)
    (hv₂ : ∃ R, (region pa 16 ⋆ region pb 16 ⋆ R) m₂) :
    ∃ L : LeakTrace,
      ctEq16Body.wpGen ObsSem.ct Γ (pa, pb, ()) m₁ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      ctEq16Body.wpGen ObsSem.ct Γ (pa, pb, ()) m₂ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := (pa, pb)) (ctEq16_isCT Γ) hv₁ hv₂

/-- Conjoined functional correctness + DOIT constant-time theorem for `ct_eq16`. -/
public theorem ctEq16_functional_and_ct (Γ_fn : Env) (Γ_ct : WpEnvG LeakTrace)
    (pa pb : BitVec 64) (bsA bsB : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hA : bsA.length = 16) (hB : bsB.length = 16)
    (hm : (Eq (bsA.At pa) ⋆ Eq (bsB.At pb) ⋆ R) m) :
    ctEq16Body.wpGen (ObsSem.plain.prod ObsSem.ct) ((WpEnvG.ofEnv Γ_fn).Prod Γ_ct)
      (pa, pb, ()) m ((), [])
      (fun (r, ()) m' w =>
        (r = if ctEq16 bsA bsB then 1#64 else 0#64) ∧
        (Eq (bsA.At pa) ⋆ Eq (bsB.At pb) ⋆ R) m' ∧
        w.2 = ctEq16Leak pa pb)
      (fun _ _ _ _ _ => False) := by
  have hwp := ctEq16_wp Γ_fn (pa, pb, ()) m
    (fun (r, ()) m' =>
      (r = if ctEq16 bsA bsB then 1#64 else 0#64) ∧ (Eq (bsA.At pa) ⋆ Eq (bsB.At pb) ⋆ R) m')
    (fun _ _ _ _ => False) ⟨bsA, bsB, R, hA, hB, hm, fun m' hm' => ⟨rfl, hm'⟩⟩
  have hreg : ∃ R', (region pa 16 ⋆ region pb 16 ⋆ R') m := by
    have hm1 : (region pa 16 ⋆ (Eq (bsB.At pb) ⋆ R)) m := eq_At_to_region hA (sep_ac hm)
    have hm2 : (region pb 16 ⋆ (region pa 16 ⋆ R)) m := eq_At_to_region hB (sep_ac hm1)
    exact ⟨R, sep_ac hm2⟩
  have hct := ctEq16_isCT Γ_ct (pa, pb) m [] hreg
  have hcomb := Func.wp_and_ct_conj ctEq16Body_wf hwp (by simpa using hct)
  exact Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) ctEq16Body_wf
    (fun (r, ()) m' w ⟨⟨hr, hm'⟩, htr⟩ => ⟨hr, hm', htr⟩)
    (fun _ _ _ _ _ ⟨hf, _⟩ => False.elim hf) hcomb

/-- Public leakage trace of `poly1305_step_block(st24, key16, m0, m1, m2)`: 5 loads + 3 stores,
`0` branches across all `umulw`/`addc` limb operations! -/
@[expose] public def poly1305StepBlockLeak (st24 key16 : BitVec 64) : LeakTrace :=
  [ .load i64 key16, .load i64 (key16 + 8)
  , .load i64 st24, .load i64 (st24 + 8), .load i64 (st24 + 16)
  , .store i64 st24, .store i64 (st24 + 8), .store i64 (st24 + 16) ]

/-- `poly1305_step_block` (`umulw` + `addc` 2×64+2 limb core) satisfies `Func.IsCT`. -/
public theorem poly1305StepBlock_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64)
      (Sec := BitVec 64 × BitVec 64 × BitVec 64 × Mem 64)
      Γ poly1305StepBlockBody
      (fun (st24, key16) (m0, m1, m2, _) => (st24, key16, m0, m1, m2, ()))
      (fun _ (_, _, _, m) => m)
      (fun (st24, key16) (_, _, _, m) => ∃ R, (region st24 24 ⋆ region key16 16 ⋆ R) m)
      (fun (st24, key16) => poly1305StepBlockLeak st24 key16) := by
  rintro ⟨st24, key16⟩ ⟨m0, m1, m2, m⟩ tr₀ ⟨R, hm⟩
  have h24 : 24 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have h16 : 16 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have hmSt : (region st24 24 ⋆ (region key16 16 ⋆ R)) m := sep_ac hm
  have hmK : (region key16 16 ⋆ (region st24 24 ⋆ R)) m := sep_ac hm
  dsimp only [Func.wpGen, poly1305StepBlockBody, poly1305ClampK, poly1305StepK]
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmK (off := 0) (by simp) (by decide) h16
    fun _ => ?_
  ct_step_pure
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmK (off := 8) rfl (by decide) h16
    fun _ => ?_
  ct_step_pure
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmSt (off := 0) (by simp) (by decide) h24
    fun _ => ?_
  ct_step_pure
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmSt (off := 8) rfl (by decide) h24
    fun _ => ?_
  ct_step_pure
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmSt (off := 16) rfl (by decide) h24
    fun _ => ?_
  ct_step_pure
  refine wpGen_ct_store_region (Or.inr (Or.inr rfl)) hmSt (off := 0) (by simp) (by decide) h24
    fun m1 hm1 => ?_
  refine wpGen_ct_store_region (Or.inr (Or.inr rfl)) hm1 (off := 8) rfl (by decide) h24
    fun m2 hm2 => ?_
  refine wpGen_ct_store_region (Or.inr (Or.inr rfl)) hm2 (off := 16) rfl (by decide) h24
    fun _ _ => ?_
  dsimp only [wpGen, vals, Arg.val]
  simp [poly1305StepBlockLeak, List.append_assoc]

/-- Public leakage trace of `poly1305_finish(tag16, st24, key32)`: 5 loads + 2 stores, `0` branches
(mod-$(2^{130}-5)$ reduction uses `.select`, NOT `.jnz`!). -/
@[expose] public def poly1305FinishLeak (tag16 st24 key32 : BitVec 64) : LeakTrace :=
  [ .load i64 st24, .load i64 (st24 + 8), .load i64 (st24 + 16)
  , .load i64 (key32 + 16), .load i64 (key32 + 24)
  , .store i64 tag16, .store i64 (tag16 + 8) ]

/-- `poly1305_finish` satisfies `Func.IsCT` (`0` branches on carry / prime subtraction). -/
public theorem poly1305Finish_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64) (Sec := Mem 64)
      Γ poly1305FinishBody
      (fun (tag16, st24, key32) _ => (tag16, st24, key32, ()))
      (fun _ m => m)
      (fun (tag16, st24, key32) m =>
        ∃ R, (region tag16 16 ⋆ region st24 24 ⋆ region key32 32 ⋆ R) m)
      (fun (tag16, st24, key32) => poly1305FinishLeak tag16 st24 key32) := by
  rintro ⟨tag16, st24, key32⟩ m tr₀ ⟨R, hm⟩
  have h16 : 16 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have h24 : 24 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have h32 : 32 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have hmT : (region tag16 16 ⋆ (region st24 24 ⋆ region key32 32 ⋆ R)) m := sep_ac hm
  have hmSt : (region st24 24 ⋆ (region tag16 16 ⋆ region key32 32 ⋆ R)) m := sep_ac hm
  have hmK : (region key32 32 ⋆ (region tag16 16 ⋆ region st24 24 ⋆ R)) m := sep_ac hm
  dsimp only [Func.wpGen, poly1305FinishBody]
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmSt (off := 0) (by simp) (by decide) h24
    fun _ => ?_
  ct_step_pure
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmSt (off := 8) rfl (by decide) h24
    fun _ => ?_
  ct_step_pure
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmSt (off := 16) rfl (by decide) h24
    fun _ => ?_
  ct_step_pure
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmK (off := 16) rfl (by decide) h32
    fun _ => ?_
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmK (off := 24) rfl (by decide) h32
    fun _ => ?_
  ct_step_pure
  refine wpGen_ct_store_region (Or.inr (Or.inr rfl)) hmT (off := 0) (by simp) (by decide) h16
    fun m1 hm1 => ?_
  ct_step_pure
  refine wpGen_ct_store_region (Or.inr (Or.inr rfl)) hm1 (off := 8) rfl (by decide) h16
    fun _ _ => ?_
  dsimp only [wpGen, vals, Arg.val]
  simp [poly1305FinishLeak, List.append_assoc]

/-- Public leakage trace of `chacha_qr_mem(buf, oa, ob, oc, od)`: 4 loads + 4 stores,
`0` branches. -/
@[expose] public def chachaQrMemLeak (buf : BitVec 64) (ia ib ic id : Nat) : LeakTrace :=
  let pa := buf + BitVec.ofNat 64 (4 * ia)
  let pb := buf + BitVec.ofNat 64 (4 * ib)
  let pc := buf + BitVec.ofNat 64 (4 * ic)
  let pd := buf + BitVec.ofNat 64 (4 * id)
  [ .load i32 pa, .load i32 pb, .load i32 pc, .load i32 pd
  , .store i32 pa, .store i32 pb, .store i32 pc, .store i32 pd ]

/-- `chacha_qr_mem` satisfies `Func.IsCT` (`0` branches on secret ChaCha20 state words). -/
public theorem chachaQrMem_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × Nat × Nat × Nat × Nat) (Sec := Mem 64)
      Γ chachaQrMemBody
      (fun (buf, ia, ib, ic, id) _ =>
        (buf, BitVec.ofNat 64 (4 * ia), BitVec.ofNat 64 (4 * ib),
          BitVec.ofNat 64 (4 * ic), BitVec.ofNat 64 (4 * id), ()))
      (fun _ m => m)
      (fun (buf, ia, ib, ic, id) m =>
        ia < 16 ∧ ib < 16 ∧ ic < 16 ∧ id < 16 ∧ ∃ R, (region buf 64 ⋆ R) m)
      (fun (buf, ia, ib, ic, id) => chachaQrMemLeak buf ia ib ic id) := by
  rintro ⟨buf, ia, ib, ic, id⟩ m tr₀ ⟨hia, hib, hic, hid, R, hm⟩
  have h64 : 64 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have hi32 : i32.bytes = 4 := rfl
  dsimp only [Func.wpGen, chachaQrMemBody, chachaQrK]
  ct_step_pure
  refine wpGen_ct_load_region (Or.inr (Or.inl rfl)) hm (off := 4 * ia) rfl (by rw [hi32]; omega) h64
    fun _ => ?_
  refine wpGen_ct_load_region (Or.inr (Or.inl rfl)) hm (off := 4 * ib) rfl (by rw [hi32]; omega) h64
    fun _ => ?_
  refine wpGen_ct_load_region (Or.inr (Or.inl rfl)) hm (off := 4 * ic) rfl (by rw [hi32]; omega) h64
    fun _ => ?_
  refine wpGen_ct_load_region (Or.inr (Or.inl rfl)) hm (off := 4 * id) rfl (by rw [hi32]; omega) h64
    fun _ => ?_
  ct_step_pure
  refine wpGen_ct_store_region (Or.inr (Or.inl rfl)) hm (off := 4 * ia) rfl
    (by rw [hi32]; omega) h64 fun m1 hm1 => ?_
  refine wpGen_ct_store_region (Or.inr (Or.inl rfl)) hm1 (off := 4 * ib) rfl
    (by rw [hi32]; omega) h64 fun m2 hm2 => ?_
  refine wpGen_ct_store_region (Or.inr (Or.inl rfl)) hm2 (off := 4 * ic) rfl
    (by rw [hi32]; omega) h64 fun m3 hm3 => ?_
  refine wpGen_ct_store_region (Or.inr (Or.inl rfl)) hm3 (off := 4 * id) rfl
    (by rw [hi32]; omega) h64 fun _ _ => ?_
  dsimp only [wpGen, vals, Arg.val]
  simp [chachaQrMemLeak, List.append_assoc]

/-- Public leakage trace of `ct_mask_bytes(buf, len, keep)`: depends ONLY on `(buf, n)` and NEVER on
secret tag-validity boolean `keep`! -/
@[expose] public def ctMaskBytesLoopLeak (buf : BitVec 64) (total : Nat) : Nat → LeakTrace
  | 0 => []
  | rem + 1 =>
    let k := total - (rem + 1)
    let p := buf + BitVec.ofNat 64 k
    [.load i8 p, .store i8 p, .branch (decide (k + 1 < total))] ++
      ctMaskBytesLoopLeak buf total rem

@[expose] public def ctMaskBytesLeak (buf : BitVec 64) (n : Nat) : LeakTrace :=
  if n == 0 then [.branch true]
  else [.branch false] ++ ctMaskBytesLoopLeak buf n n

/-- `ct_mask_bytes` satisfies `Func.IsCT` with secret `(keep : Bool, m : Mem 64)`: authentication
success (`keep = true`) and authentication failure (`keep = false`) emit the **exact same**
`LeakTrace`! -/
public theorem ctMaskBytes_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × Nat) (Sec := Bool × Mem 64)
      Γ ctMaskBytesBody
      (fun (buf, n) (keep, _) => (buf, BitVec.ofNat 64 n, keep, ()))
      (fun _ (_, m) => m)
      (fun (buf, n) (_, m) => n < 2 ^ 64 ∧ ∃ R, (region buf n ⋆ R) m)
      (fun (buf, n) => ctMaskBytesLeak buf n) := by
  rintro ⟨buf, n⟩ ⟨keep, m⟩ tr₀ ⟨hnLt, R, hm⟩
  dsimp only [Func.wpGen, ctMaskBytesBody]
  ct_step_pure
  rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    dsimp only [wpGen, ctMaskBytesLeak]; simp
  · have hne0 : (BitVec.ofNat 64 n == (0 : BitVec 64)) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have h1 : (BitVec.ofNat 64 n).toNat = 0 := by rw [beq_iff_eq.mp h]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt] at h1
      omega
    rw [hne0]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
    have hnB0 : (n == 0) = false := Bool.eq_false_iff.mpr fun h => by
      have := beq_iff_eq.mp h; omega
    refine wpGen_loop_break_group
      (fun () m' tr' => (region buf n ⋆ R) m' ∧ tr' = tr₀ ++ ctMaskBytesLeak buf n)
      (fun rem (i, ()) m1 tr1 => ∃ k : Nat, k < n ∧ rem = n - 1 - k ∧
        i = BitVec.ofNat 64 k ∧ (region buf n ⋆ R) m1 ∧
        tr1 ++ ctMaskBytesLoopLeak buf n (n - k) = tr₀ ++ ctMaskBytesLeak buf n)
      (fun _ () _ _ ⟨_, htr⟩ => by simp only [Blocks.get_here]; dsimp only [wpGen]; exact htr)
      (fun B L rem ⟨i, ⟨⟩⟩ m1 tr1 hB hL ⟨k, hk, hrem, hi, hm1, htr1⟩ => ?_)
      (fun B L _ hL => by
        dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
        refine hL (n - 1) (0#64, ()) m (tr₀ ++ [.branch false])
          ⟨0, hpos, by omega, rfl, hm, ?_⟩
        simp [ctMaskBytesLeak, hnB0, List.append_assoc])
    subst hi
    simp only [Blocks.get_here]
    ct_step_pure
    have hi8 : i8.bytes = 1 := rfl
    refine wpGen_ct_load_region (Or.inl rfl) hm1 (off := k) rfl (by rw [hi8]; omega)
      (Nat.le_of_lt hnLt) fun v => ?_
    ct_step_pure
    refine wpGen_ct_store_region (Or.inl rfl) hm1 (off := k) rfl (by rw [hi8]; omega)
      (Nat.le_of_lt hnLt) fun m2 hm2 => ?_
    ct_step_pure
    rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    have hi1 : BitVec.ofNat 64 k + (1 : BitVec 64) = BitVec.ofNat 64 (k + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]
    rw [hi1]
    have hult : ((BitVec.ofNat 64 (k + 1)).ult (BitVec.ofNat 64 n)) = decide (k + 1 < n) := by
      apply Bool.eq_iff_iff.mpr
      rw [BitVec.ult_iff_toNat_lt, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64), Nat.mod_eq_of_lt hnLt]
    rw [hult]
    have hloopUnfold : ctMaskBytesLoopLeak buf n (n - k) =
        [.load i8 (buf + BitVec.ofNat 64 k), .store i8 (buf + BitVec.ofNat 64 k),
          .branch (decide (k + 1 < n))] ++ ctMaskBytesLoopLeak buf n (n - (k + 1)) := by
      have hnk : n - k = (n - (k + 1)) + 1 := by omega
      conv => lhs; rw [hnk, ctMaskBytesLoopLeak]
      have hsub : n - (n - (k + 1) + 1) = k := by omega
      simp only [hsub]
    rw [hloopUnfold, ← List.append_assoc] at htr1
    refine ⟨fun hmore => ?_, fun hdone => ?_⟩
    · have hk1 : k + 1 < n := of_decide_eq_true hmore
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hL (n - 1 - (k + 1)) (BitVec.ofNat 64 (k + 1), ()) m2 _ (by omega)
        ⟨k + 1, hk1, by omega, rfl, hm2, ?_⟩
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1
    · have hsub0 : n - (k + 1) = 0 := by
        have hnot : ¬ (k + 1 < n) := of_decide_eq_false hdone
        omega
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hB () m2 _ ⟨hm2, ?_⟩
      rw [hsub0, ctMaskBytesLoopLeak, List.append_nil] at htr1
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1

/-- Compositional CT environment `chaChaPolyCtEnv` assigning deterministic public-only leakage
summaries to the internal callees of `aead_chacha20_poly1305_seal` and
`aead_chacha20_poly1305_open`. -/
@[expose] public def memzeroBytesLeak (buf : BitVec 64) (n : Nat) : LeakTrace :=
  if n == 0 then [.branch true]
  else [.branch false] ++
    (List.range n).flatMap fun k =>
      [.store i8 (buf + BitVec.ofNat 64 k), .branch (decide (k + 1 < n))]

@[expose] public def chacha20BlockSummaryLeak (out64 key32 nonce12 : BitVec 64) : LeakTrace :=
  [.store i32 out64, .load i32 key32, .load i32 nonce12]

@[expose] public def chacha20XorCoreSummaryLeak
    (out ks64 inp : BitVec 64) (n : Nat) (kn44 : BitVec 64) : LeakTrace :=
  [.load i64 inp, .load i64 ks64, .store i64 out, .load i64 kn44, .branch (decide (64 ≤ n))]

@[expose] public def poly1305AeadMacSummaryLeak
    (tag16 ws72 aad : BitVec 64) (aadLen : Nat) (ct : BitVec 64) (ctLen : Nat) : LeakTrace :=
  [.load i64 ws72, .load i64 aad, .load i64 ct, .store i64 tag16,
   .branch (decide (aadLen % 16 ≠ 0)), .branch (decide (ctLen % 16 ≠ 0))]

@[expose] public def ctEnvEntry (targetAs targetRs : List Ty)
    (spec : SpecG LeakTrace targetAs targetRs) (as rs : List Ty) : SpecG LeakTrace as rs :=
  if h : as = targetAs ∧ rs = targetRs then
    h.1 ▸ h.2 ▸ spec
  else
    fun _ _ _ _ _ => False

@[expose] public def chaChaPolyCtEnv : WpEnvG LeakTrace where
  call
    | "ct_eq16", as, rs => ctEnvEntry [i64, i64] [i64]
        (fun (pa, pb, ()) m tr Q _ =>
          ∃ R, (region pa 16 ⋆ region pb 16 ⋆ R) m ∧
            ∀ (rc : BitVec 64) m', (region pa 16 ⋆ region pb 16 ⋆ R) m' →
              Q (rc, ()) m' (tr ++ ctEq16Leak pa pb)) as rs
    | "memzero_bytes", as, rs => ctEnvEntry [i64, i64] []
        (fun (buf, len, ()) m tr Q _ =>
          ∃ (n : Nat) (R : Mem 64 → Prop), n < 2 ^ 64 ∧ len = BitVec.ofNat 64 n ∧
            (region buf n ⋆ R) m ∧
            ∀ m', (region buf n ⋆ R) m' → Q () m' (tr ++ memzeroBytesLeak buf n)) as rs
    | "ct_mask_bytes", as, rs => ctEnvEntry [i64, i64, .bool] []
        (fun (buf, len, _, ()) m tr Q _ =>
          ∃ (n : Nat) (R : Mem 64 → Prop), n < 2 ^ 64 ∧ len = BitVec.ofNat 64 n ∧
            (region buf n ⋆ R) m ∧
            ∀ m', (region buf n ⋆ R) m' → Q () m' (tr ++ ctMaskBytesLeak buf n)) as rs
    | "chacha20_block", as, rs => ctEnvEntry [i64, i64, i32, i64] []
        (fun (out64, key32, _, nonce12, ()) m tr Q _ =>
          ∃ R, (region out64 64 ⋆ region key32 32 ⋆ region nonce12 12 ⋆ R) m ∧
            ∀ m', (region out64 64 ⋆ region key32 32 ⋆ region nonce12 12 ⋆ R) m' →
              Q () m' (tr ++ chacha20BlockSummaryLeak out64 key32 nonce12)) as rs
    | "chacha20_xor_core", as, rs => ctEnvEntry [i64, i64, i64, i64, i64, i32] []
        (fun (out, ks64, inp, len, kn44, _, ()) m tr Q _ =>
          ∃ (n : Nat) (R : Mem 64 → Prop), n < 2 ^ 64 ∧ len = BitVec.ofNat 64 n ∧
            (region out n ⋆ region ks64 64 ⋆ region inp n ⋆ region kn44 44 ⋆ R) m ∧
            ∀ m', (region out n ⋆ region ks64 64 ⋆ region inp n ⋆ region kn44 44 ⋆ R) m' →
              Q () m' (tr ++ chacha20XorCoreSummaryLeak out ks64 inp n kn44)) as rs
    | "poly1305_aead_mac", as, rs => ctEnvEntry [i64, i64, i64, i64, i64, i64] []
        (fun (tag16, ws72, aad, aad_len, ct, ct_len, ()) m tr Q _ =>
          ∃ (na nc : Nat) (R : Mem 64 → Prop),
            na < 2 ^ 64 ∧ nc < 2 ^ 64 ∧
            aad_len = BitVec.ofNat 64 na ∧ ct_len = BitVec.ofNat 64 nc ∧
            (region tag16 16 ⋆ region ws72 72 ⋆ region aad na ⋆ region ct nc ⋆ R) m ∧
            ∀ m', (region tag16 16 ⋆ region ws72 72 ⋆ region aad na ⋆ region ct nc ⋆ R) m' →
              Q () m' (tr ++ poly1305AeadMacSummaryLeak tag16 ws72 aad na ct nc)) as rs
    | _, _, _ => fun _ _ _ _ _ => False

/-- Public inputs to `aead_chacha20_poly1305_seal`: buffer addresses + public `(aadLen, ptLen)`. -/
public structure AeadSealPub where
  out_ws : BitVec 64
  kn44   : BitVec 64
  aad    : BitVec 64
  aadLen : Nat
  pt     : BitVec 64
  ptLen  : Nat

/-- Public leakage trace of `aead_chacha20_poly1305_seal`: depends ONLY on public addresses and
public byte lengths `(aadLen, ptLen)` (`0` secret branches!). -/
@[expose] public def aeadSealLeak (p : AeadSealPub) : LeakTrace :=
  let tag_p := p.out_ws + BitVec.ofNat 64 p.ptLen
  let ws72 := tag_p + 16
  [.call "chacha20_xor_core"] ++ chacha20XorCoreSummaryLeak p.out_ws ws72 p.pt p.ptLen p.kn44 ++
  [.call "chacha20_block"] ++ chacha20BlockSummaryLeak ws72 p.kn44 (p.kn44 + 32) ++
  [.call "poly1305_aead_mac"] ++
    poly1305AeadMacSummaryLeak tag_p ws72 p.aad p.aadLen p.out_ws p.ptLen ++
  [.call "memzero_bytes"] ++ memzeroBytesLeak ws72 72

/-- `aead_chacha20_poly1305_seal` satisfies SmoothCT `Func.IsCT`: secret keys, nonces, AAD bytes,
and plaintexts cannot influence the leakage trace! -/
public theorem aeadSeal_isCT :
    Func.IsCT (Pub := AeadSealPub) (Sec := Mem 64)
      chaChaPolyCtEnv aeadSealBody
      (fun p _ =>
        (p.out_ws, p.kn44, p.aad, BitVec.ofNat 64 p.aadLen, p.pt, BitVec.ofNat 64 p.ptLen, ()))
      (fun _ m => m)
      (fun p m => p.aadLen < 2 ^ 64 ∧ p.ptLen + 88 ≤ 2 ^ 64 ∧
        ∃ R, (region p.out_ws (p.ptLen + 88) ⋆ region p.kn44 44 ⋆
          region p.aad p.aadLen ⋆ region p.pt p.ptLen ⋆ R) m)
      aeadSealLeak := by
  rintro p m tr₀ ⟨haadLt, hpt88Le, R, hm⟩
  have hptLt : p.ptLen < 2 ^ 64 := by omega
  let tag_p := p.out_ws + BitVec.ofNat 64 p.ptLen
  let ws72 := tag_p + 16
  have hregWs : region p.out_ws (p.ptLen + 88) =
      (region p.out_ws p.ptLen ⋆ region tag_p 16 ⋆ region ws72 64 ⋆ region (ws72 + 64) 8) := by
    rw [region_split hpt88Le,
      show (88 : Nat) = 16 + 72 from rfl,
      region_split (Nat.le_trans (by decide : 16 + 72 ≤ 2 ^ 7)
        (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64))),
      show (72 : Nat) = 64 + 8 from rfl,
      region_split (Nat.le_trans (by decide : 64 + 8 ≤ 2 ^ 7)
        (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64)))]
    dsimp only [tag_p, ws72]
    simp only [BitVec.ofNat_eq_ofNat]; ac_rfl
  have hregWs72 : region ws72 72 = (region ws72 64 ⋆ region (ws72 + 64) 8) := by
    rw [show (72 : Nat) = 64 + 8 from rfl,
      region_split (Nat.le_trans (by decide : 72 ≤ 2 ^ 7)
        (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64)))]
    simp only [BitVec.ofNat_eq_ofNat]
  have hregKn : region p.kn44 44 = (region p.kn44 32 ⋆ region (p.kn44 + 32) 12) := by
    rw [show (44 : Nat) = 32 + 12 from rfl, region_split (le_pow64_of_le64 (by decide))]
    simp only [BitVec.ofNat_eq_ofNat]
  dsimp only [Func.wpGen, aeadSealBody]
  ct_step_pure
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  refine ⟨p.ptLen,
    region tag_p 16 ⋆ region (ws72 + 64) 8 ⋆ region p.aad p.aadLen ⋆ R,
    hptLt, rfl,
    by rw [hregWs] at hm; dsimp only [tag_p, ws72] at hm ⊢; exact sep_ac hm,
    fun m1 hm1 => ?_⟩
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  refine ⟨region p.out_ws p.ptLen ⋆ region tag_p 16 ⋆ region (ws72 + 64) 8 ⋆
      region p.aad p.aadLen ⋆ region p.pt p.ptLen ⋆ R,
    by rw [hregKn] at hm1; dsimp only [tag_p, ws72] at hm1 ⊢; exact sep_ac hm1,
    fun m2 hm2 => ?_⟩
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  refine ⟨p.aadLen, p.ptLen,
    region p.kn44 44 ⋆ region p.pt p.ptLen ⋆ R,
    haadLt, hptLt, rfl, rfl,
    by have hm2' : ((region ws72 64 ⋆ region (ws72 + 64) 8) ⋆
         ((region p.kn44 32 ⋆ region (p.kn44 + 32) 12) ⋆
           region tag_p 16 ⋆ region p.aad p.aadLen ⋆ region p.out_ws p.ptLen ⋆
           region p.pt p.ptLen ⋆ R)) m2 := by
         dsimp only [tag_p, ws72] at hm2 ⊢; exact sep_ac hm2
       rw [← hregWs72, ← hregKn] at hm2'
       dsimp only [tag_p, ws72] at hm2' ⊢; exact sep_ac hm2',
    fun m3 hm3 => ?_⟩
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  refine ⟨72,
    region tag_p 16 ⋆ region p.out_ws p.ptLen ⋆ region p.aad p.aadLen ⋆
      region p.kn44 44 ⋆ region p.pt p.ptLen ⋆ R,
    Nat.lt_of_lt_of_le (by decide : 72 < 2 ^ 7)
      (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64)),
    rfl,
    by dsimp only [tag_p, ws72] at hm3 ⊢; exact sep_ac hm3,
    fun m4 _ => ?_⟩
  dsimp only [wpGen, vals, Arg.val, aeadSealLeak]
  simp only [List.append_assoc]

/-- Two-run secret-input noninterference for `aead_chacha20_poly1305_seal`. -/
public theorem aeadSeal_noninterference (p : AeadSealPub) {m₁ m₂ : Mem 64}
    (hv₁ : p.aadLen < 2 ^ 64 ∧ p.ptLen + 88 ≤ 2 ^ 64 ∧
      ∃ R, (region p.out_ws (p.ptLen + 88) ⋆ region p.kn44 44 ⋆
        region p.aad p.aadLen ⋆ region p.pt p.ptLen ⋆ R) m₁)
    (hv₂ : p.aadLen < 2 ^ 64 ∧ p.ptLen + 88 ≤ 2 ^ 64 ∧
      ∃ R, (region p.out_ws (p.ptLen + 88) ⋆ region p.kn44 44 ⋆
        region p.aad p.aadLen ⋆ region p.pt p.ptLen ⋆ R) m₂) :
    ∃ L : LeakTrace,
      aeadSealBody.wpGen ObsSem.ct chaChaPolyCtEnv
        (p.out_ws, p.kn44, p.aad, BitVec.ofNat 64 p.aadLen, p.pt, BitVec.ofNat 64 p.ptLen, ())
        m₁ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      aeadSealBody.wpGen ObsSem.ct chaChaPolyCtEnv
        (p.out_ws, p.kn44, p.aad, BitVec.ofNat 64 p.aadLen, p.pt, BitVec.ofNat 64 p.ptLen, ())
        m₂ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := p) aeadSeal_isCT hv₁ hv₂

/-- Public inputs to `aead_chacha20_poly1305_open`: buffer addresses + public `(aadLen, ctLen)`. -/
public structure AeadOpenPub where
  out_ws : BitVec 64
  kn44   : BitVec 64
  aad    : BitVec 64
  aadLen : Nat
  ct_tag : BitVec 64
  ctLen  : Nat

/-- Public leakage trace of `aead_chacha20_poly1305_open` for any `ct_tag_len = ctLen + 16`:
depends ONLY on public pointers & public byte lengths `(aadLen, ctLen)` — **authentic tags
(`ok = 1`) and tampered/forged tags (`ok = 0`) emit the EXACT same `LeakTrace`**! -/
@[expose] public def aeadOpenLeak (p : AeadOpenPub) : LeakTrace :=
  let tag_in := p.ct_tag + BitVec.ofNat 64 p.ctLen
  let ws72 := p.out_ws + BitVec.ofNat 64 p.ctLen
  let calc_tag := ws72 + 72
  [.branch false] ++
  [.call "chacha20_block"] ++ chacha20BlockSummaryLeak ws72 p.kn44 (p.kn44 + 32) ++
  [.call "poly1305_aead_mac"] ++
    poly1305AeadMacSummaryLeak calc_tag ws72 p.aad p.aadLen p.ct_tag p.ctLen ++
  [.call "ct_eq16"] ++ ctEq16Leak tag_in calc_tag ++
  [.call "chacha20_xor_core"] ++ chacha20XorCoreSummaryLeak p.out_ws ws72 p.ct_tag p.ctLen p.kn44 ++
  [.call "ct_mask_bytes"] ++ ctMaskBytesLeak p.out_ws p.ctLen ++
  [.call "memzero_bytes"] ++ memzeroBytesLeak ws72 88

/-- `aead_chacha20_poly1305_open` satisfies SmoothCT `Func.IsCT`: secret keys, nonces, ciphertexts,
and **valid vs forged authentication tags** produce identical microarchitectural leakage traces! -/
public theorem aeadOpen_isCT :
    Func.IsCT (Pub := AeadOpenPub) (Sec := Mem 64)
      chaChaPolyCtEnv aeadOpenBody
      (fun p _ =>
        (p.out_ws, p.kn44, p.aad, BitVec.ofNat 64 p.aadLen,
          p.ct_tag, BitVec.ofNat 64 (p.ctLen + 16), ()))
      (fun _ m => m)
      (fun p m => p.aadLen < 2 ^ 64 ∧ p.ctLen + 88 ≤ 2 ^ 64 ∧
        ∃ R, (region p.out_ws (p.ctLen + 88) ⋆ region p.kn44 44 ⋆
          region p.aad p.aadLen ⋆ region p.ct_tag (p.ctLen + 16) ⋆ R) m)
      aeadOpenLeak := by
  rintro p m tr₀ ⟨haadLt, hct88Le, R, hm⟩
  have hctTagLt : p.ctLen + 16 < 2 ^ 64 := by omega
  have hctLt : p.ctLen < 2 ^ 64 := by omega
  have hnotShort : ((BitVec.ofNat 64 (p.ctLen + 16)).ult (16 : BitVec 64)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctTagLt,
      show (16 : BitVec 64).toNat = 16 from rfl] at h
    omega
  have hsub16 : BitVec.ofNat 64 (p.ctLen + 16) - (16 : BitVec 64) = BitVec.ofNat 64 p.ctLen := by
    apply BitVec.eq_of_toNat_eq
    have hle16 : (16 : BitVec 64) ≤ BitVec.ofNat 64 (p.ctLen + 16) := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctTagLt]
      change 16 ≤ p.ctLen + 16; omega
    rw [BitVec.toNat_sub_of_le hle16, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hctTagLt, Nat.mod_eq_of_lt hctLt,
      show (16 : BitVec 64).toNat = 16 from rfl]
    omega
  let tag_in := p.ct_tag + BitVec.ofNat 64 p.ctLen
  let ws72 := p.out_ws + BitVec.ofNat 64 p.ctLen
  let calc_tag := ws72 + 72
  have hregCt : region p.ct_tag (p.ctLen + 16) =
      (region p.ct_tag p.ctLen ⋆ region tag_in 16) :=
    region_split (Nat.le_of_lt hctTagLt)
  have hregWs : region p.out_ws (p.ctLen + 88) =
      (region p.out_ws p.ctLen ⋆ region ws72 64 ⋆ region (ws72 + 64) 8 ⋆ region calc_tag 16) := by
    rw [region_split hct88Le,
      show (88 : Nat) = 64 + 24 from rfl,
      region_split (Nat.le_trans (by decide : 64 + 24 ≤ 2 ^ 7)
        (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64))),
      show (24 : Nat) = 8 + 16 from rfl,
      region_split (le_pow64_of_le64 (by decide))]
    dsimp only [ws72, calc_tag]
    simp only [BitVec.ofNat_eq_ofNat]; rw [bv_add_64_8]; ac_rfl
  have hregWs72 : region ws72 72 = (region ws72 64 ⋆ region (ws72 + 64) 8) := by
    rw [show (72 : Nat) = 64 + 8 from rfl,
      region_split (Nat.le_trans (by decide : 72 ≤ 2 ^ 7)
        (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64)))]
    simp only [BitVec.ofNat_eq_ofNat]
  have hregWs88 :
      region ws72 88 = (region ws72 64 ⋆ region (ws72 + 64) 8 ⋆ region calc_tag 16) := by
    rw [show (88 : Nat) = 72 + 16 from rfl,
      region_split (Nat.le_trans (by decide : 88 ≤ 2 ^ 7)
        (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64))),
      hregWs72]
    dsimp only [calc_tag]; simp only [BitVec.ofNat_eq_ofNat, sep_assoc]
  have hregKn : region p.kn44 44 = (region p.kn44 32 ⋆ region (p.kn44 + 32) 12) := by
    rw [show (44 : Nat) = 32 + 12 from rfl, region_split (le_pow64_of_le64 (by decide))]
    simp only [BitVec.ofNat_eq_ofNat]
  dsimp only [Func.wpGen, aeadOpenBody]
  ct_step_pure
  rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
  rw [hnotShort]
  refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
  ct_step_pure
  rw [hsub16]
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  refine ⟨region p.out_ws p.ctLen ⋆ region (ws72 + 64) 8 ⋆ region calc_tag 16 ⋆
      region p.aad p.aadLen ⋆ region p.ct_tag p.ctLen ⋆ region tag_in 16 ⋆ R,
    by rw [hregWs, hregKn, hregCt] at hm
       dsimp only [ws72, calc_tag, tag_in] at hm ⊢; exact sep_ac hm,
    fun m1 hm1 => ?_⟩
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  refine ⟨p.aadLen, p.ctLen,
    region p.out_ws p.ctLen ⋆ region p.kn44 44 ⋆ region tag_in 16 ⋆ R,
    haadLt, hctLt, rfl, rfl,
    by have hm1' : ((region ws72 64 ⋆ region (ws72 + 64) 8) ⋆
         ((region p.kn44 32 ⋆ region (p.kn44 + 32) 12) ⋆
           region calc_tag 16 ⋆ region p.aad p.aadLen ⋆ region p.ct_tag p.ctLen ⋆
           region p.out_ws p.ctLen ⋆ region tag_in 16 ⋆ R)) m1 := by
         dsimp only [ws72, calc_tag, tag_in] at hm1 ⊢; exact sep_ac hm1
       rw [← hregWs72, ← hregKn] at hm1'
       dsimp only [ws72, calc_tag, tag_in] at hm1' ⊢; exact sep_ac hm1',
    fun m2 hm2 => ?_⟩
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  refine ⟨region p.out_ws p.ctLen ⋆ region ws72 72 ⋆ region p.aad p.aadLen ⋆
      region p.ct_tag p.ctLen ⋆ region p.kn44 44 ⋆ R,
    by dsimp only [ws72, calc_tag, tag_in] at hm2 ⊢; exact sep_ac hm2,
    fun rc m3 hm3 => ?_⟩
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  refine ⟨p.ctLen,
    region (ws72 + 64) 8 ⋆ region calc_tag 16 ⋆ region tag_in 16 ⋆ region p.aad p.aadLen ⋆ R,
    hctLt, rfl,
    by rw [hregWs72] at hm3
       dsimp only [ws72, calc_tag, tag_in] at hm3 ⊢; exact sep_ac hm3,
    fun m4 hm4 => ?_⟩
  dsimp only
  ct_step_pure
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  refine ⟨p.ctLen,
    region ws72 88 ⋆ region p.ct_tag (p.ctLen + 16) ⋆ region p.kn44 44 ⋆ region p.aad p.aadLen ⋆ R,
    hctLt, rfl,
    by have hm4' : (region p.out_ws p.ctLen ⋆
         ((region ws72 64 ⋆ region (ws72 + 64) 8 ⋆ region calc_tag 16) ⋆
           (region p.ct_tag p.ctLen ⋆ region tag_in 16) ⋆
           region p.kn44 44 ⋆ region p.aad p.aadLen ⋆ R)) m4 := by
         dsimp only [ws72, calc_tag, tag_in] at hm4 ⊢; exact sep_ac hm4
       rw [← hregWs88, ← hregCt] at hm4'
       exact sep_ac hm4',
    fun m5 hm5 => ?_⟩
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  refine ⟨88,
    region p.out_ws p.ctLen ⋆ region p.ct_tag (p.ctLen + 16) ⋆
      region p.kn44 44 ⋆ region p.aad p.aadLen ⋆ R,
    Nat.lt_of_lt_of_le (by decide : 88 < 2 ^ 7)
      (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64)),
    rfl,
    by dsimp only [ws72] at hm5 ⊢; exact sep_ac hm5,
    fun m6 _ => ?_⟩
  dsimp only [wpGen, vals, Arg.val, aeadOpenLeak]
  simp only [List.append_assoc]

/-- Two-run secret-input & valid-vs-tampered-tag noninterference for
`aead_chacha20_poly1305_open`. -/
public theorem aeadOpen_noninterference (p : AeadOpenPub) {m₁ m₂ : Mem 64}
    (hv₁ : p.aadLen < 2 ^ 64 ∧ p.ctLen + 88 ≤ 2 ^ 64 ∧
      ∃ R, (region p.out_ws (p.ctLen + 88) ⋆ region p.kn44 44 ⋆
        region p.aad p.aadLen ⋆ region p.ct_tag (p.ctLen + 16) ⋆ R) m₁)
    (hv₂ : p.aadLen < 2 ^ 64 ∧ p.ctLen + 88 ≤ 2 ^ 64 ∧
      ∃ R, (region p.out_ws (p.ctLen + 88) ⋆ region p.kn44 44 ⋆
        region p.aad p.aadLen ⋆ region p.ct_tag (p.ctLen + 16) ⋆ R) m₂) :
    ∃ L : LeakTrace,
      aeadOpenBody.wpGen ObsSem.ct chaChaPolyCtEnv
        (p.out_ws, p.kn44, p.aad, BitVec.ofNat 64 p.aadLen,
          p.ct_tag, BitVec.ofNat 64 (p.ctLen + 16), ())
        m₁ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      aeadOpenBody.wpGen ObsSem.ct chaChaPolyCtEnv
        (p.out_ws, p.kn44, p.aad, BitVec.ofNat 64 p.aadLen,
          p.ct_tag, BitVec.ofNat 64 (p.ctLen + 16), ())
        m₂ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := p) aeadOpen_isCT hv₁ hv₂

/-- Conjoined functional correctness + DOIT constant-time theorem for
`aead_chacha20_poly1305_open` via `Func.wp_and_ct_conj` (`ObsSem.plain.prod ObsSem.ct`). -/
public theorem aeadOpen_functional_and_ct (p : AeadOpenPub)
    (ws0 knBs aadBs ctTagBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hctTagL : ctTagBs.length = p.ctLen + 16) (hwsL : ws0.length = p.ctLen + 88)
    (hknL : knBs.length = 44) (haadL : aadBs.length = p.aadLen)
    (haadLt : p.aadLen < 2 ^ 64) (hct88Le : p.ctLen + 88 ≤ 2 ^ 64)
    (hm : (Eq (ws0.At p.out_ws) ⋆ Eq (knBs.At p.kn44) ⋆
      Eq (aadBs.At p.aad) ⋆ Eq (ctTagBs.At p.ct_tag) ⋆ R) m) :
    aeadOpenBody.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv chaChaPolyEnv).Prod chaChaPolyCtEnv)
      (p.out_ws, p.kn44, p.aad, BitVec.ofNat 64 p.aadLen,
        p.ct_tag, BitVec.ofNat 64 (p.ctLen + 16), ())
      m ((), [])
      (fun (rc, ()) m' w =>
        let (ok, ptOut) := aeadOpenCT (knBs.take 32) (knBs.drop 32) aadBs
          (ctTagBs.take p.ctLen) (ctTagBs.drop p.ctLen)
        rc = (if ok then 1#64 else 0#64) ∧
        (Eq ((ptOut ++ List.replicate 88 0).At p.out_ws) ⋆
          Eq (knBs.At p.kn44) ⋆ Eq (aadBs.At p.aad) ⋆ Eq (ctTagBs.At p.ct_tag) ⋆ R) m' ∧
        w.2 = aeadOpenLeak p)
      (fun _ _ _ _ _ => False) := by
  have hwp := aeadOpen_wp
    (p.out_ws, p.kn44, p.aad, BitVec.ofNat 64 p.aadLen,
      p.ct_tag, BitVec.ofNat 64 (p.ctLen + 16), ()) m
    (fun (rc, ()) m' =>
      let (ok, ptOut) := aeadOpenCT (knBs.take 32) (knBs.drop 32) aadBs
        (ctTagBs.take p.ctLen) (ctTagBs.drop p.ctLen)
      rc = (if ok then 1#64 else 0#64) ∧
      (Eq ((ptOut ++ List.replicate 88 0).At p.out_ws) ⋆
        Eq (knBs.At p.kn44) ⋆ Eq (aadBs.At p.aad) ⋆ Eq (ctTagBs.At p.ct_tag) ⋆ R) m')
    (fun _ _ _ _ => False)
    ⟨ws0, knBs, aadBs, ctTagBs, p.ctLen, R,
      hctTagL, hwsL, hknL, haadL ▸ haadLt, hct88Le,
      by rw [haadL], by rw [hctTagL], hm,
      fun m' hm' => ⟨rfl, hm'⟩⟩
  have hreg : p.aadLen < 2 ^ 64 ∧ p.ctLen + 88 ≤ 2 ^ 64 ∧
      ∃ R', (region p.out_ws (p.ctLen + 88) ⋆ region p.kn44 44 ⋆
        region p.aad p.aadLen ⋆ region p.ct_tag (p.ctLen + 16) ⋆ R') m := by
    refine ⟨haadLt, hct88Le, R, ?_⟩
    have hm1 := eq_At_to_region hwsL (sep_ac hm : (Eq (ws0.At p.out_ws) ⋆
      (Eq (knBs.At p.kn44) ⋆ Eq (aadBs.At p.aad) ⋆ Eq (ctTagBs.At p.ct_tag) ⋆ R)) m)
    have hm2 := eq_At_to_region hknL (sep_ac hm1 : (Eq (knBs.At p.kn44) ⋆
      (region p.out_ws (p.ctLen + 88) ⋆ Eq (aadBs.At p.aad) ⋆ Eq (ctTagBs.At p.ct_tag) ⋆ R)) m)
    have hm3 := eq_At_to_region haadL (sep_ac hm2 : (Eq (aadBs.At p.aad) ⋆
      (region p.out_ws (p.ctLen + 88) ⋆ region p.kn44 44 ⋆ Eq (ctTagBs.At p.ct_tag) ⋆ R)) m)
    have hm4 := eq_At_to_region hctTagL (sep_ac hm3 : (Eq (ctTagBs.At p.ct_tag) ⋆
      (region p.out_ws (p.ctLen + 88) ⋆ region p.kn44 44 ⋆ region p.aad p.aadLen ⋆ R)) m)
    exact sep_ac hm4
  have hct := aeadOpen_isCT p m [] hreg
  have hcomb := Func.wp_and_ct_conj aeadOpenBody_wf hwp (by simpa using hct)
  exact Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) aeadOpenBody_wf
    (fun (rc, ()) m' w ⟨⟨hrc, hm'⟩, htr⟩ => ⟨hrc, hm', htr⟩)
    (fun _ _ _ _ _ ⟨hf, _⟩ => False.elim hf) hcomb

end LeanQbe.T.Examples.Crypto.ChaChaPoly
