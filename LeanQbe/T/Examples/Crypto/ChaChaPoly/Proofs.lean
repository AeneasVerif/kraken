/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.ChaChaPoly.CtCoreProofs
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
    (⟨hovf, hQ⟩ |
      ⟨ws0, knBs, aadBs, ptBs, R, hwsL, hknL, haadLt, hptLe, hpt88Le, rfl, rfl, hm, hQ⟩)
  · dsimp only [Func.wp, aeadSealBody]; wp_unfold
    refine ⟨fun _ => hQ, fun hok => ?_⟩
    exfalso
    rw [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_toNat_lt] at hok
    have hgt : (274877906880 : BitVec 64).toNat < pt_len.toNat := by
      simpa [aeadMaxPtLen] using hovf
    exact hok hgt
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
  refine ⟨fun hgt => ?_, fun _ => ?_⟩
  · exfalso
    rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hptLt,
      show (274877906880 : BitVec 64).toNat = aeadMaxPtLen from rfl] at hgt
    omega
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
    (⟨hbad, hQ⟩ |
      ⟨ws0, knBs, aadBs, ctTagBs, ctLen, R,
        hctTagL, hwsL, hknL, haadLt, hctLe, hct88Le, rfl, rfl, hm, hQ⟩)
  · dsimp only [Func.wp, aeadOpenBody]; wp_unfold
    refine ⟨fun _ => hQ, fun hlong => ?_⟩
    rw [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_toNat_lt] at hlong
    have hge16 : 16 ≤ ct_tag_len.toNat := by
      have h16 : (16 : BitVec 64).toNat = 16 := rfl
      omega
    have hovf16 : 16 + aeadMaxPtLen < ct_tag_len.toNat := by
      rcases hbad with hlt | hgt
      · have : ¬ ct_tag_len.toNat < 16 := by omega
        exact absurd hlt this
      · exact hgt
    have hsubToNat : (ct_tag_len - (16 : BitVec 64)).toNat = ct_tag_len.toNat - 16 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using hge16))]
      rfl
    refine ⟨fun _ => hQ, fun hnotTooLong => ?_⟩
    exfalso
    rw [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_toNat_lt] at hnotTooLong
    have hmax : (274877906880 : BitVec 64).toNat = aeadMaxPtLen := rfl
    exact hnotTooLong (by omega)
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
    refine ⟨fun htooLong => ?_, fun _ => ?_⟩
    · exfalso
      rw [hsub16, BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctLt,
        show (274877906880 : BitVec 64).toNat = aeadMaxPtLen from rfl] at htooLong
      omega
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
      rw [hctBsL, decide_eq_true hctLe]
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

/-! ## 6. Compositional SmoothCT Noninterference & Closed `ModuleOkG` Certificate -/

private theorem ct_evalBits_ugt_eq {n : Nat} (a b : BitVec n) :
    CmpOp.ugt.evalBits a b = b.ult a := rfl

local macro "ct_step_pure" : tactic => `(tactic|
  repeat (
    rw [wpGen_ct_let_eq]
    dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, lift3, liftCmp,
      Ty.hasFloat, Ty.isFloatTree]
    try simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, cast_eq,
      show (8 : Nat) ≤ 64 ↔ True by decide, show (16 : Nat) ≤ 64 ↔ True by decide,
      show (32 : Nat) ≤ 64 ↔ True by decide, true_and,
      evalBits_eq_beq, evalBits_ne_bne, evalBits_ult_eq, evalBits_ule_eq, ct_evalBits_ugt_eq]
    refine ⟨by first | rfl | decide, ?_⟩))

private theorem ct_bv_add_ofNat (b : BitVec 64) (x y : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_assoc]

private theorem ct_le_pow64_of_le128 {n : Nat} (hn : n ≤ 128) : n ≤ 2 ^ 64 :=
  Nat.le_trans hn (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 7 ≤ 64))

private theorem ct_bv64_bne_zero (x : Nat) (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x != 0#64) = decide (x ≠ 0) := by
  by_cases h0 : x = 0
  · subst h0; decide
  · have hne : BitVec.ofNat 64 x ≠ 0#64 := fun h => by
      have hnat := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at hnat
      exact h0 (by simpa using hnat)
    simp [hne, h0]

private theorem ct_bv64_ult_const_iff (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 2 ^ 64) :
    ((BitVec.ofNat 64 x).ult (BitVec.ofNat 64 k)) = decide (x < k) := by
  rw [Bool.eq_iff_iff, BitVec.ult_iff_toNat_lt, decide_eq_true_eq,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hk]

private theorem ct_bv64_cugtl_const_iff (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 2 ^ 64) :
    ((BitVec.ofNat 64 k).ult (BitVec.ofNat 64 x)) = decide (k < x) :=
  ct_bv64_ult_const_iff k x hk hx

private theorem ct_bv64_beq_const_iff (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 x == BitVec.ofNat 64 k) = decide (x = k) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have hnat := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hk] at hnat
    exact hnat
  · intro h; subst h; rfl

/-- CT soundness of `poly1305_mac`. -/
public theorem poly1305Mac_ct_sound :
    ∀ args m tr Q X,
      chaChaPolyCtEnv.call "poly1305_mac" [i64, i64, i64, i64, i64] [i64] args m tr Q X →
      Func.wpGen ObsSem.ct chaChaPolyCtEnv poly1305MacBody args m tr Q X := by
  rintro ⟨tag_ws, key32, key_len, msg, msg_len, ⟨⟩⟩ m tr₀ Q X
    ⟨kLen, n, R, hkLt, hnLt, rfl, rfl, hm, hQ⟩
  revert tag_ws key32 msg hm hQ
  intro (tag_ws : BitVec 64) (key32 : BitVec 64) (msg : BitVec 64) hm hQ
  dsimp only [Func.wpGen, poly1305MacBody]
  ct_step_pure
  rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
  have hkEq : (BitVec.ofNat 64 kLen == 32) = decide (kLen = 32) :=
    ct_bv64_beq_const_iff kLen 32 hkLt (by decide)
  rw [hkEq]
  refine ⟨fun hkT => ?_, fun hkF => ?_⟩
  · have hk32 : kLen = 32 := of_decide_eq_true hkT
    have hm32 := hm hk32
    let nb := n / 16
    let rem := n % 16
    have hnbEq : BitVec.ofNat 64 n >>> ((4#64).toNat % 64) = BitVec.ofNat 64 nb := by
      have h4 : (4#64).toNat % 64 = 4 := rfl
      rw [h4]
      apply BitVec.eq_of_toNat_eq
      rw [(feedPadded_shifts hnLt).1, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hnLt)]
    have hremEq : BitVec.ofNat 64 n &&& 15#64 = BitVec.ofNat 64 rem := by
      simpa only [BitVec.ofNat_eq_ofNat] using (feedPadded_shifts hnLt).2.2.2
    have hoffEq : BitVec.ofNat 64 nb <<< ((4#64).toNat % 64) = BitVec.ofNat 64 (16 * nb) := by
      have h4 : (4#64).toNat % 64 = 4 := rfl
      rw [h4]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nb < 2 ^ 64),
        Nat.shiftLeft_eq, show nb * 2 ^ 4 = 16 * nb by omega,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * nb < 2 ^ 64)]
    have hregTag : region tag_ws 56 =
        (region tag_ws 16 ⋆ region (tag_ws + 16#64) 24 ⋆ region (tag_ws + 40#64) 16) := by
      rw [show (56 : Nat) = 16 + 40 from rfl,
        region_split (ct_le_pow64_of_le128 (by decide)),
        show (40 : Nat) = 24 + 16 from rfl,
        region_split (ct_le_pow64_of_le128 (by decide))]
      rw [show tag_ws + 16#64 + 24#64 = tag_ws + 40#64 from by rw [BitVec.add_assoc]; rfl,
        ← sep_assoc]
    have hregSt40 : region (tag_ws + 16#64) 40 =
        (region (tag_ws + 16#64) 24 ⋆ region (tag_ws + 40#64) 16) := by
      rw [show (40 : Nat) = 24 + 16 from rfl,
        region_split (ct_le_pow64_of_le128 (by decide))]
      rw [show tag_ws + 16#64 + 24#64 = tag_ws + 40#64 from by rw [BitVec.add_assoc]; rfl]
    have hregKey : region key32 32 = (region key32 16 ⋆ region (key32 + 16#64) 16) := by
      rw [show (32 : Nat) = 16 + 16 from rfl,
        region_split (ct_le_pow64_of_le128 (by decide))]
    have hregMsg : region msg n =
        (region msg (16 * nb) ⋆ region (msg + BitVec.ofNat 64 (16 * nb)) rem) := by
      rw [show n = 16 * nb + rem by omega]
      exact region_split (by omega : 16 * nb + rem ≤ 2 ^ 64)
    ct_step_pure
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨24, region tag_ws 16 ⋆ region (tag_ws + 40#64) 16 ⋆ region key32 32 ⋆
        region msg n ⋆ R,
      by decide, rfl,
      by rw [hregTag] at hm32; exact sep_ac hm32,
      fun m1 hm1 => ?_⟩
    dsimp only
    ct_step_pure
    rw [hnbEq]
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨nb, region tag_ws 16 ⋆ region (tag_ws + 40#64) 16 ⋆ region (key32 + 16#64) 16 ⋆
        region (msg + BitVec.ofNat 64 (16 * nb)) rem ⋆ R,
      by omega, rfl,
      by rw [hregKey, hregMsg] at hm1; exact sep_ac hm1,
      fun m2 hm2 => ?_⟩
    dsimp only
    ct_step_pure
    rw [hremEq]
    have hfinish : ∀ (mj : Mem 64) (trj : LeakTrace),
        (region tag_ws 16 ⋆ region (tag_ws + 16#64) 24 ⋆ region (tag_ws + 40#64) 16 ⋆
          region key32 32 ⋆ region msg n ⋆ R) mj →
        trj = tr₀ ++ [.branch (decide (kLen = 32))] ++ [.call "memzero_bytes"] ++
          memzeroBytesLeak (tag_ws + 16#64) 24 ++
          [.call "poly1305_blocks"] ++ poly1305BlocksLeak (tag_ws + 16#64) msg nb key32 ++
          [.branch (decide (rem ≠ 0))] ++
          (if rem ≠ 0 then
            [.call "poly1305_horner_tail"] ++
              poly1305HornerTailLeak (msg + BitVec.ofNat 64 (16 * nb)) rem (tag_ws + 40#64) ++
            [.load i64 (tag_ws + 40#64)] ++ [.load i64 (tag_ws + 40#64 + 8#64)] ++
              [.call "poly1305_step_block"] ++ poly1305StepBlockLeak (tag_ws + 16#64) key32
           else []) →
        wpGen ObsSem.ct chaChaPolyCtEnv Q X
          (.call "poly1305_finish" (as := [i64, i64, i64]) (bs := [])
            (Arg.var tag_ws, Arg.var (tag_ws + 16#64), Arg.var key32, ()) fun _ =>
            .call "memzero_bytes" (as := [i64, i64]) (bs := [])
              (Arg.var (tag_ws + 16#64), Arg.imm 40#64, ()) fun _ =>
              .ret (Arg.imm 1#64, ())) mj trj := by
      intro mj trj hmj htrj
      apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
      try simp only [BitVec.ofNat_eq_ofNat]
      refine ⟨region (tag_ws + 40#64) 16 ⋆ region msg n ⋆ R,
        sep_ac hmj,
        fun m3 hm3 => ?_⟩
      ct_step_pure
      apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
      try simp only [BitVec.ofNat_eq_ofNat]
      refine ⟨40, region tag_ws 16 ⋆ region key32 32 ⋆ region msg n ⋆ R,
        by decide, rfl,
        by have hm3a : (region tag_ws 16 ⋆ (region (tag_ws + 16#64) 24 ⋆
               region (tag_ws + 40#64) 16) ⋆ region key32 32 ⋆ region msg n ⋆ R) m3 :=
             sep_ac hm3
           rw [← hregSt40] at hm3a; exact sep_ac hm3a,
        fun m4 hm4 => ?_⟩
      dsimp only [wpGen, vals, Arg.val]
      have htr : trj ++ [.call "poly1305_finish"] ++
          poly1305FinishLeak tag_ws (tag_ws + 16#64) key32 ++
          [.call "memzero_bytes"] ++ memzeroBytesLeak (tag_ws + 16#64) 40 =
          tr₀ ++ poly1305MacLeak tag_ws key32 kLen msg n := by
        rw [htrj, hkT]
        simp only [poly1305MacLeak, hk32, beq_self_eq_true, ↓reduceIte, nb, rem,
          BitVec.ofNat_eq_ofNat, List.append_assoc, List.cons_append, List.nil_append]
      rw [htr]
      exact hQ 1#64 m4 (fun _ => by
        have hm4a : ((region tag_ws 16 ⋆ region (tag_ws + 16#64) 24 ⋆
            region (tag_ws + 40#64) 16) ⋆ region key32 32 ⋆ region msg n ⋆ R) m4 := by
          have hm4s : (region tag_ws 16 ⋆ (region (tag_ws + 16#64) 24 ⋆
              region (tag_ws + 40#64) 16) ⋆ region key32 32 ⋆ region msg n ⋆ R) m4 := by
            rw [← hregSt40]; exact sep_ac hm4
          exact sep_ac hm4s
        rw [← hregTag] at hm4a; exact sep_ac hm4a)
    rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    have hmoreEq : (BitVec.ofNat 64 rem != 0#64) = decide (rem ≠ 0) :=
      ct_bv64_bne_zero rem (by omega)
    rw [hmoreEq]
    refine ⟨fun hrem => ?_, fun h0 => ?_⟩
    · have hremNe : rem ≠ 0 := of_decide_eq_true hrem
      have hremPos : 1 ≤ rem := by omega
      ct_step_pure
      rw [hoffEq]
      apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
      try simp only [BitVec.ofNat_eq_ofNat]
      refine ⟨rem,
        region (tag_ws + 16#64) 24 ⋆ region msg (16 * nb) ⋆ region (key32 + 16#64) 16 ⋆
          region tag_ws 16 ⋆ region key32 16 ⋆ R,
        hremPos, by omega, rfl,
        sep_ac hm2,
        fun m3 hm3 => ?_⟩
      have hm3T : (region (tag_ws + 40#64) 16 ⋆ (region (msg + BitVec.ofNat 64 (16 * nb)) rem ⋆
          region (tag_ws + 16#64) 24 ⋆ region msg (16 * nb) ⋆ region (key32 + 16#64) 16 ⋆
          region tag_ws 16 ⋆ region key32 16 ⋆ R)) m3 :=
        sep_ac hm3
      have h16 : 16 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
      refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hm3T (off := 0)
        (by dsimp only [Arg.val]; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
        (by decide) h16 fun _ => ?_
      ct_step_pure
      refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hm3T (off := 8)
        rfl (by decide) h16 fun _ => ?_
      apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
      try simp only [BitVec.ofNat_eq_ofNat]
      refine ⟨region (msg + BitVec.ofNat 64 (16 * nb)) rem ⋆ region (tag_ws + 40#64) 16 ⋆
          region msg (16 * nb) ⋆ region (key32 + 16#64) 16 ⋆ region tag_ws 16 ⋆ R,
        sep_ac hm3,
        fun m4 hm4 => ?_⟩
      have hm4' : (region tag_ws 16 ⋆ region (tag_ws + 16#64) 24 ⋆ region (tag_ws + 40#64) 16 ⋆
          region key32 32 ⋆ region msg n ⋆ R) m4 := by
        have hm4a : (region tag_ws 16 ⋆ region (tag_ws + 16#64) 24 ⋆
            region (tag_ws + 40#64) 16 ⋆
            (region key32 16 ⋆ region (key32 + 16#64) 16) ⋆
            (region msg (16 * nb) ⋆ region (msg + BitVec.ofNat 64 (16 * nb)) rem) ⋆ R) m4 :=
          sep_ac hm4
        rw [← hregKey, ← hregMsg] at hm4a; exact hm4a
      refine hfinish m4 _ hm4' ?_
      simp only [nb, rem, eq_true (by exact hremNe : n % 16 ≠ 0),
        decide_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
    · have hrem0 : ¬ rem ≠ 0 := of_decide_eq_false h0
      have hm2' : (region tag_ws 16 ⋆ region (tag_ws + 16#64) 24 ⋆ region (tag_ws + 40#64) 16 ⋆
          region key32 32 ⋆ region msg n ⋆ R) m2 := by
        have hm2a : (region tag_ws 16 ⋆ region (tag_ws + 16#64) 24 ⋆
            region (tag_ws + 40#64) 16 ⋆
            (region key32 16 ⋆ region (key32 + 16#64) 16) ⋆
            (region msg (16 * nb) ⋆ region (msg + BitVec.ofNat 64 (16 * nb)) rem) ⋆ R) m2 :=
          sep_ac hm2
        rw [← hregKey, ← hregMsg] at hm2a; exact hm2a
      refine hfinish m2 _ hm2' ?_
      simp only [show ¬ n % 16 ≠ 0 from hrem0, ↓reduceIte, nb, rem,
        List.append_assoc, List.append_nil, List.cons_append, List.nil_append]
  · have hkNe : kLen ≠ 32 := of_decide_eq_false hkF
    ct_step_pure
    dsimp only [wpGen, vals, Arg.val]
    have hbk : (kLen == 32) = false := Bool.eq_false_iff.mpr fun h => hkNe (beq_iff_eq.mp h)
    simpa only [poly1305MacLeak, hbk, Bool.false_eq_true, ↓reduceIte, hkF, List.append_assoc] using
      hQ 0 m (fun h => absurd h hkNe)

/-- `poly1305_mac` satisfies SmoothCT `Func.IsCT`. -/
public theorem poly1305Mac_isCT :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × Nat × BitVec 64 × Nat) (Sec := Mem 64)
      chaChaPolyCtEnv poly1305MacBody
      (fun (tag_ws, key32, kLen, msg, n) _ =>
        (tag_ws, key32, BitVec.ofNat 64 kLen, msg, BitVec.ofNat 64 n, ()))
      (fun _ m => m)
      (fun (tag_ws, key32, kLen, msg, n) m =>
        kLen < 2 ^ 64 ∧ n < 2 ^ 64 ∧
        (kLen = 32 → ∃ R, (region tag_ws 56 ⋆ region key32 32 ⋆ region msg n ⋆ R) m))
      (fun (tag_ws, key32, kLen, msg, n) => poly1305MacLeak tag_ws key32 kLen msg n) := by
  rintro ⟨tag_ws, key32, kLen, msg, n⟩ m tr₀ ⟨hk, hn, hm⟩
  by_cases h32 : kLen = 32
  · obtain ⟨R, hmR⟩ := hm h32
    exact poly1305Mac_ct_sound
      (tag_ws, key32, BitVec.ofNat 64 kLen, msg, BitVec.ofNat 64 n, ()) m tr₀ _ _
      ⟨kLen, n, R, hk, hn, rfl, rfl, fun _ => hmR, fun _ _ _ => rfl⟩
  · exact poly1305Mac_ct_sound
      (tag_ws, key32, BitVec.ofNat 64 kLen, msg, BitVec.ofNat 64 n, ()) m tr₀ _ _
      ⟨kLen, n, fun _ => False, hk, hn, rfl, rfl, fun h => absurd h h32, fun _ _ _ => rfl⟩

/-- CT soundness of `chacha20_xor`. -/
public theorem chacha20Xor_ct_sound :
    ∀ args m tr Q X,
      chaChaPolyCtEnv.call "chacha20_xor" [i64, i64, i64, i64, i64, i64] [i64] args m tr Q X →
      Func.wpGen ObsSem.ct chaChaPolyCtEnv chacha20XorBody args m tr Q X := by
  rintro ⟨out, ks64, knc48, knc_len, inp, len, ⟨⟩⟩ m tr₀ Q X
    ⟨kLen, n, R, hkLt, hnLt, rfl, rfl, hm, hQ⟩
  revert out ks64 knc48 inp hm hQ
  intro (out : BitVec 64) (ks64 : BitVec 64) (knc48 : BitVec 64) (inp : BitVec 64) hm hQ
  dsimp only [Func.wpGen, chacha20XorBody]
  ct_step_pure
  rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
  have hkEq : (BitVec.ofNat 64 kLen == 48) = decide (kLen = 48) :=
    ct_bv64_beq_const_iff kLen 48 hkLt (by decide)
  rw [hkEq]
  refine ⟨fun hkT => ?_, fun hkF => ?_⟩
  · have hk48 : kLen = 48 := of_decide_eq_true hkT
    have hm48 := hm hk48
    have h48 : 48 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
    have hregKnc : region knc48 48 = (region knc48 44 ⋆ region (knc48 + 44#64) 4) := by
      rw [show (48 : Nat) = 44 + 4 from rfl, region_split h48]
    have hmK : (region knc48 48 ⋆ (region out n ⋆ region ks64 64 ⋆ region inp n ⋆ R)) m :=
      sep_ac hm48
    ct_step_pure
    refine wpGen_ct_load_region (Or.inr (Or.inl rfl)) hmK (off := 44) rfl (by decide) h48
      fun _ => ?_
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨n, region (knc48 + 44#64) 4 ⋆ R, hnLt, rfl,
      by rw [hregKnc] at hm48; exact sep_ac hm48,
      fun m1 hm1 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨64, region out n ⋆ region knc48 44 ⋆ region (knc48 + 44#64) 4 ⋆
        region inp n ⋆ R,
      ct_le_pow64_of_le128 (by decide : 64 < 128), rfl,
      sep_ac hm1,
      fun m2 hm2 => ?_⟩
    dsimp only [wpGen, vals, Arg.val]
    have htr : tr₀ ++ [.branch true, .load i32 (knc48 + 44#64), .call "chacha20_xor_core"] ++
        chacha20XorCoreLeak out ks64 inp n knc48 ++
        [.call "memzero_bytes"] ++ memzeroBytesLeak ks64 64 =
        tr₀ ++ chacha20XorLeak out ks64 knc48 kLen inp n := by
      simp only [chacha20XorLeak, hk48, beq_self_eq_true, ↓reduceIte, BitVec.ofNat_eq_ofNat,
        List.append_assoc, List.cons_append, List.nil_append]
    rw [show tr₀ ++ [.branch (decide (kLen = 48))] ++ [.load i32 (knc48 + 44#64)] ++
        [.call "chacha20_xor_core"] ++ chacha20XorCoreLeak out ks64 inp n knc48 ++
        [.call "memzero_bytes"] ++ memzeroBytesLeak ks64 64 =
        tr₀ ++ chacha20XorLeak out ks64 knc48 kLen inp n by
      simpa only [hkT, List.append_assoc, List.cons_append, List.nil_append] using htr]
    exact hQ 1#64 m2 (fun _ => by
      have hm2a : ((region knc48 44 ⋆ region (knc48 + 44#64) 4) ⋆
          region out n ⋆ region ks64 64 ⋆ region inp n ⋆ R) m2 := sep_ac hm2
      rw [← hregKnc] at hm2a; exact sep_ac hm2a)
  · have hkNe : kLen ≠ 48 := of_decide_eq_false hkF
    ct_step_pure
    dsimp only [wpGen, vals, Arg.val]
    have hbk : (kLen == 48) = false := Bool.eq_false_iff.mpr fun h => hkNe (beq_iff_eq.mp h)
    simpa only [chacha20XorLeak, hbk, Bool.false_eq_true, ↓reduceIte, hkF, List.append_assoc] using
      hQ 0 m (fun h => absurd h hkNe)

/-- `chacha20_xor` satisfies SmoothCT `Func.IsCT`. -/
public theorem chacha20Xor_isCT :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64 × Nat × BitVec 64 × Nat)
      (Sec := Mem 64)
      chaChaPolyCtEnv chacha20XorBody
      (fun (out, ks64, knc48, kLen, inp, n) _ =>
        (out, ks64, knc48, BitVec.ofNat 64 kLen, inp, BitVec.ofNat 64 n, ()))
      (fun _ m => m)
      (fun (out, ks64, knc48, kLen, inp, n) m =>
        kLen < 2 ^ 64 ∧ n < 2 ^ 64 ∧
        (kLen = 48 →
          ∃ R, (region out n ⋆ region ks64 64 ⋆ region knc48 48 ⋆ region inp n ⋆ R) m))
      (fun (out, ks64, knc48, kLen, inp, n) => chacha20XorLeak out ks64 knc48 kLen inp n) := by
  rintro ⟨out, ks64, knc48, kLen, inp, n⟩ m tr₀ ⟨hk, hn, hm⟩
  by_cases h48 : kLen = 48
  · obtain ⟨R, hmR⟩ := hm h48
    exact chacha20Xor_ct_sound
      (out, ks64, knc48, BitVec.ofNat 64 kLen, inp, BitVec.ofNat 64 n, ()) m tr₀ _ _
      ⟨kLen, n, R, hk, hn, rfl, rfl, fun _ => hmR, fun _ _ _ => rfl⟩
  · exact chacha20Xor_ct_sound
      (out, ks64, knc48, BitVec.ofNat 64 kLen, inp, BitVec.ofNat 64 n, ()) m tr₀ _ _
      ⟨kLen, n, fun _ => False, hk, hn, rfl, rfl, fun h => absurd h h48, fun _ _ _ => rfl⟩

/-- CT soundness of `aead_chacha20_poly1305_seal` covering both RFC 8439 §2.8 overflow
rejection and full AEAD seal execution. -/
public theorem aeadSeal_ct_sound :
    ∀ args m tr Q X,
      chaChaPolyCtEnv.call "aead_chacha20_poly1305_seal" [i64, i64, i64, i64, i64, i64] [i64]
        args m tr Q X →
      Func.wpGen ObsSem.ct chaChaPolyCtEnv aeadSealBody args m tr Q X := by
  rintro ⟨out_ws, kn44, aad, aad_len, pt, pt_len, ⟨⟩⟩ m tr₀ Q X
    (⟨hov, hQ⟩ |
      ⟨aadLen, ptLen, R, haadLt, hptMax, hpt88Le, rfl, rfl, hm, hQ⟩)
  · dsimp only [Func.wpGen, aeadSealBody]
    ct_step_pure
    rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    have hult : ((274877906880 : BitVec 64).ult pt_len) = true := by
      rw [show pt_len = BitVec.ofNat 64 pt_len.toNat from
          (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt pt_len.isLt])).symm,
        show (274877906880 : BitVec 64) = BitVec.ofNat 64 aeadMaxPtLen from rfl,
        ct_bv64_cugtl_const_iff pt_len.toNat aeadMaxPtLen pt_len.isLt
          (by unfold aeadMaxPtLen; omega)]
      exact decide_eq_true hov
    rw [hult]
    refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    ct_step_pure
    dsimp only [wpGen, vals, Arg.val]
    simpa only [aeadSealLeakAux, hov, ↓reduceIte, List.append_assoc] using hQ 0
  · revert out_ws kn44 aad pt hm hQ
    intro (out_ws : BitVec 64) (kn44 : BitVec 64) (aad : BitVec 64) (pt : BitVec 64) hm hQ
    have hptLt : ptLen < 2 ^ 64 := by omega
    let tag_p := out_ws + BitVec.ofNat 64 ptLen
    let ws72 := tag_p + 16#64
    have hregWs : region out_ws (ptLen + 88) =
        (region out_ws ptLen ⋆ region tag_p 16 ⋆ region ws72 64 ⋆ region (ws72 + 64#64) 8) := by
      rw [region_split hpt88Le,
        show (88 : Nat) = 16 + 72 from rfl,
        region_split (ct_le_pow64_of_le128 (by decide)),
        show (72 : Nat) = 64 + 8 from rfl,
        region_split (ct_le_pow64_of_le128 (by decide))]
      dsimp only [tag_p, ws72]
      rw [← sep_assoc, ← sep_assoc]
    have hregWs72 : region ws72 72 = (region ws72 64 ⋆ region (ws72 + 64#64) 8) := by
      rw [show (72 : Nat) = 64 + 8 from rfl, region_split (ct_le_pow64_of_le128 (by decide))]
    have hregKn : region kn44 44 = (region kn44 32 ⋆ region (kn44 + 32#64) 12) := by
      rw [show (44 : Nat) = 32 + 12 from rfl, region_split (le_pow64_of_le64 (by decide))]
    dsimp only [Func.wpGen, aeadSealBody]
    ct_step_pure
    rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    have hok : ((274877906880 : BitVec 64).ult (BitVec.ofNat 64 ptLen)) = false := by
      rw [show (274877906880 : BitVec 64) = BitVec.ofNat 64 aeadMaxPtLen from rfl,
        ct_bv64_cugtl_const_iff ptLen aeadMaxPtLen hptLt (by unfold aeadMaxPtLen; omega)]
      exact decide_eq_false (Nat.not_lt_of_ge hptMax)
    rw [hok]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
    ct_step_pure
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨ptLen,
      region tag_p 16 ⋆ region (ws72 + 64#64) 8 ⋆ region aad aadLen ⋆ R,
      hptLt, rfl,
      by rw [hregWs] at hm; dsimp only [tag_p, ws72] at hm ⊢; exact sep_ac hm,
      fun m1 hm1 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨region out_ws ptLen ⋆ region tag_p 16 ⋆ region (ws72 + 64#64) 8 ⋆
        region aad aadLen ⋆ region pt ptLen ⋆ R,
      by rw [hregKn] at hm1; dsimp only [tag_p, ws72] at hm1 ⊢; exact sep_ac hm1,
      fun m2 hm2 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨aadLen, ptLen,
      region kn44 44 ⋆ region pt ptLen ⋆ R,
      haadLt, hptLt, rfl, rfl,
      by have hm2' : ((region ws72 64 ⋆ region (ws72 + 64#64) 8) ⋆
           ((region kn44 32 ⋆ region (kn44 + 32#64) 12) ⋆
             region tag_p 16 ⋆ region aad aadLen ⋆ region out_ws ptLen ⋆
             region pt ptLen ⋆ R)) m2 := by
           dsimp only [tag_p, ws72] at hm2 ⊢; exact sep_ac hm2
         rw [← hregWs72, ← hregKn] at hm2'
         dsimp only [tag_p, ws72] at hm2' ⊢; exact sep_ac hm2',
      fun m3 hm3 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨72,
      region tag_p 16 ⋆ region out_ws ptLen ⋆ region aad aadLen ⋆
        region kn44 44 ⋆ region pt ptLen ⋆ R,
      ct_le_pow64_of_le128 (by decide : 72 < 128), rfl,
      by dsimp only [tag_p, ws72] at hm3 ⊢; exact sep_ac hm3,
      fun m4 hm4 => ?_⟩
    dsimp only [wpGen, vals, Arg.val]
    have hm4' : (region out_ws (ptLen + 88) ⋆ region kn44 44 ⋆
        region aad aadLen ⋆ region pt ptLen ⋆ R) m4 := by
      have hm4a : ((region out_ws ptLen ⋆ region tag_p 16 ⋆ region ws72 64 ⋆
          region (ws72 + 64#64) 8) ⋆
          region kn44 44 ⋆ region aad aadLen ⋆ region pt ptLen ⋆ R) m4 := by
        have hm4s : (region ws72 72 ⋆ region tag_p 16 ⋆ region out_ws ptLen ⋆
            region aad aadLen ⋆ region kn44 44 ⋆ region pt ptLen ⋆ R) m4 := by
          dsimp only [tag_p, ws72]; exact sep_ac hm4
        rw [hregWs72] at hm4s; exact sep_ac hm4s
      rw [← hregWs] at hm4a; exact sep_ac hm4a
    have htr : tr₀ ++ [.branch false, .call "chacha20_xor_core"] ++
        chacha20XorCoreLeak out_ws ws72 pt ptLen kn44 ++
        [.call "chacha20_block"] ++ chacha20BlockLeak ws72 kn44 (kn44 + 32#64) ++
        [.call "poly1305_aead_mac"] ++
        poly1305AeadMacLeak tag_p ws72 aad aadLen out_ws ptLen ++
        [.call "memzero_bytes"] ++ memzeroBytesLeak ws72 72 =
        tr₀ ++ aeadSealLeakAux out_ws kn44 aad aadLen pt ptLen := by
      have hnot : ¬ aeadMaxPtLen < ptLen := Nat.not_lt_of_ge hptMax
      simp only [aeadSealLeakAux, hnot, ↓reduceIte, tag_p, ws72, BitVec.ofNat_eq_ofNat,
        List.append_assoc, List.cons_append, List.nil_append]
    rw [show tr₀ ++ [.branch false] ++ [.call "chacha20_xor_core"] ++
        chacha20XorCoreLeak out_ws ws72 pt ptLen kn44 ++
        [.call "chacha20_block"] ++ chacha20BlockLeak ws72 kn44 (kn44 + 32#64) ++
        [.call "poly1305_aead_mac"] ++
        poly1305AeadMacLeak tag_p ws72 aad aadLen out_ws ptLen ++
        [.call "memzero_bytes"] ++ memzeroBytesLeak ws72 72 =
        tr₀ ++ aeadSealLeakAux out_ws kn44 aad aadLen pt ptLen by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr]
    exact hQ 1#64 m4 hm4'

/-- `aead_chacha20_poly1305_seal` satisfies SmoothCT `Func.IsCT`: secret keys, nonces, AAD bytes,
and plaintexts cannot influence the exact microarchitectural leakage trace! -/
public theorem aeadSeal_isCT :
    Func.IsCT (Pub := AeadSealPub) (Sec := Mem 64)
      chaChaPolyCtEnv aeadSealBody
      (fun p _ =>
        (p.out_ws, p.kn44, p.aad, BitVec.ofNat 64 p.aadLen, p.pt, BitVec.ofNat 64 p.ptLen, ()))
      (fun _ m => m)
      (fun p m => p.aadLen < 2 ^ 64 ∧ p.ptLen ≤ aeadMaxPtLen ∧ p.ptLen + 88 ≤ 2 ^ 64 ∧
        ∃ R, (region p.out_ws (p.ptLen + 88) ⋆ region p.kn44 44 ⋆
          region p.aad p.aadLen ⋆ region p.pt p.ptLen ⋆ R) m)
      aeadSealLeak := by
  rintro p m tr₀ ⟨haadLt, hptMax, hpt88Le, R, hm⟩
  exact aeadSeal_ct_sound _ m tr₀ _ _
    (Or.inr ⟨p.aadLen, p.ptLen, R, haadLt, hptMax, hpt88Le, rfl, rfl, hm, fun _ _ _ => rfl⟩)

/-- Two-run secret-input noninterference for `aead_chacha20_poly1305_seal`. -/
public theorem aeadSeal_noninterference (p : AeadSealPub) {m₁ m₂ : Mem 64}
    (hv₁ : p.aadLen < 2 ^ 64 ∧ p.ptLen ≤ aeadMaxPtLen ∧ p.ptLen + 88 ≤ 2 ^ 64 ∧
      ∃ R, (region p.out_ws (p.ptLen + 88) ⋆ region p.kn44 44 ⋆
        region p.aad p.aadLen ⋆ region p.pt p.ptLen ⋆ R) m₁)
    (hv₂ : p.aadLen < 2 ^ 64 ∧ p.ptLen ≤ aeadMaxPtLen ∧ p.ptLen + 88 ≤ 2 ^ 64 ∧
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

/-- CT soundness of `aead_chacha20_poly1305_open` covering both short/overflow rejection and
full authenticated decryption. -/
public theorem aeadOpen_ct_sound :
    ∀ args m tr Q X,
      chaChaPolyCtEnv.call "aead_chacha20_poly1305_open" [i64, i64, i64, i64, i64, i64] [i64]
        args m tr Q X →
      Func.wpGen ObsSem.ct chaChaPolyCtEnv aeadOpenBody args m tr Q X := by
  rintro ⟨out_ws, kn44, aad, aad_len, ct_tag, ct_tag_len, ⟨⟩⟩ m tr₀ Q X
    (⟨hbad, hQ⟩ |
      ⟨aadLen, ctLen, R, haadLt, hctMax, hct88Le, rfl, rfl, hm, hQ⟩)
  · dsimp only [Func.wpGen, aeadOpenBody]
    ct_step_pure
    rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    have hult16 : (ct_tag_len.ult 16) = decide (ct_tag_len.toNat < 16) := by
      rw [Bool.eq_iff_iff, BitVec.ult_iff_toNat_lt, decide_eq_true_eq]
      rfl
    rw [hult16]
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hlt16 : ct_tag_len.toNat < 16 := of_decide_eq_true hlt
      ct_step_pure
      dsimp only [wpGen, vals, Arg.val]
      simpa only [aeadOpenLeakAux, hlt16, ↓reduceIte, decide_true, List.append_assoc] using hQ 0
    · have hge16 : 16 ≤ ct_tag_len.toNat := by
        have := of_decide_eq_false hge; omega
      have hov : aeadMaxPtLen < ct_tag_len.toNat - 16 := by
        rcases hbad with h1 | h2 <;> omega
      have hsubToNat : (ct_tag_len - 16).toNat = ct_tag_len.toNat - 16 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using hge16))]
        rfl
      ct_step_pure
      rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
      have hlong : ((274877906880 : BitVec 64).ult (ct_tag_len - 16)) = true := by
        rw [show (ct_tag_len - 16) = BitVec.ofNat 64 (ct_tag_len - 16).toNat from
            (BitVec.eq_of_toNat_eq (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ct_tag_len - 16).isLt])).symm,
          hsubToNat,
          show (274877906880 : BitVec 64) = BitVec.ofNat 64 aeadMaxPtLen from rfl,
          ct_bv64_cugtl_const_iff (ct_tag_len.toNat - 16) aeadMaxPtLen (by omega)
            (by unfold aeadMaxPtLen; omega)]
        exact decide_eq_true hov
      rw [hlong]
      refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
      ct_step_pure
      dsimp only [wpGen, vals, Arg.val]
      have hnot16 : ¬ ct_tag_len.toNat < 16 := by omega
      simpa only [aeadOpenLeakAux, hnot16, hov, ↓reduceIte, decide_false, List.append_assoc,
        List.cons_append, List.nil_append] using hQ 0
  · revert out_ws kn44 aad ct_tag hm hQ
    intro (out_ws : BitVec 64) (kn44 : BitVec 64) (aad : BitVec 64) (ct_tag : BitVec 64) hm hQ
    have hctTagLt : ctLen + 16 < 2 ^ 64 := by omega
    have hctLt : ctLen < 2 ^ 64 := by omega
    have hnotShort : ((BitVec.ofNat 64 (ctLen + 16)).ult 16) = false := by
      rw [show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ct_bv64_ult_const_iff (ctLen + 16) 16 hctTagLt (by decide)]
      exact decide_eq_false (by omega)
    have hsub16 : BitVec.ofNat 64 (ctLen + 16) - 16 = BitVec.ofNat 64 ctLen := by
      rw [show BitVec.ofNat 64 (ctLen + 16) = BitVec.ofNat 64 ctLen + 16 from
        BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hctTagLt, Nat.mod_eq_of_lt hctLt]),
        BitVec.add_sub_cancel]
    have hnotLong : ((274877906880 : BitVec 64).ult (BitVec.ofNat 64 ctLen)) = false := by
      rw [show (274877906880 : BitVec 64) = BitVec.ofNat 64 aeadMaxPtLen from rfl,
        ct_bv64_cugtl_const_iff ctLen aeadMaxPtLen hctLt (by unfold aeadMaxPtLen; omega)]
      exact decide_eq_false (Nat.not_lt_of_ge hctMax)
    let tag_in := ct_tag + BitVec.ofNat 64 ctLen
    let ws72 := out_ws + BitVec.ofNat 64 ctLen
    let calc_tag := ws72 + 72#64
    have hregCt : region ct_tag (ctLen + 16) = (region ct_tag ctLen ⋆ region tag_in 16) :=
      region_split (Nat.le_of_lt hctTagLt)
    have hregWs : region out_ws (ctLen + 88) =
        (region out_ws ctLen ⋆ region ws72 64 ⋆ region (ws72 + 64#64) 8 ⋆
          region calc_tag 16) := by
      rw [region_split hct88Le,
        show (88 : Nat) = 64 + 24 from rfl,
        region_split (ct_le_pow64_of_le128 (by decide)),
        show (24 : Nat) = 8 + 16 from rfl,
        region_split (le_pow64_of_le64 (by decide))]
      dsimp only [ws72, calc_tag]
      rw [bv_add_64_8, ← sep_assoc, ← sep_assoc]
    have hregWs72 : region ws72 72 = (region ws72 64 ⋆ region (ws72 + 64#64) 8) := by
      rw [show (72 : Nat) = 64 + 8 from rfl, region_split (ct_le_pow64_of_le128 (by decide))]
    have hregWs88 :
        region ws72 88 = (region ws72 64 ⋆ region (ws72 + 64#64) 8 ⋆ region calc_tag 16) := by
      rw [show (88 : Nat) = 72 + 16 from rfl,
        region_split (ct_le_pow64_of_le128 (by decide)),
        hregWs72]
    have hregKn : region kn44 44 = (region kn44 32 ⋆ region (kn44 + 32#64) 12) := by
      rw [show (44 : Nat) = 32 + 12 from rfl, region_split (le_pow64_of_le64 (by decide))]
    dsimp only [Func.wpGen, aeadOpenBody]
    ct_step_pure
    rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    rw [hnotShort]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
    ct_step_pure
    rw [hsub16]
    rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    rw [hnotLong]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
    ct_step_pure
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨region out_ws ctLen ⋆ region (ws72 + 64#64) 8 ⋆ region calc_tag 16 ⋆
        region aad aadLen ⋆ region ct_tag ctLen ⋆ region tag_in 16 ⋆ R,
      by rw [hregWs, hregKn, hregCt] at hm
         dsimp only [ws72, calc_tag, tag_in] at hm ⊢; exact sep_ac hm,
      fun m1 hm1 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨aadLen, ctLen,
      region out_ws ctLen ⋆ region kn44 44 ⋆ region tag_in 16 ⋆ R,
      haadLt, hctLt, rfl, rfl,
      by have hm1' : ((region ws72 64 ⋆ region (ws72 + 64#64) 8) ⋆
           ((region kn44 32 ⋆ region (kn44 + 32#64) 12) ⋆
             region calc_tag 16 ⋆ region aad aadLen ⋆ region ct_tag ctLen ⋆
             region out_ws ctLen ⋆ region tag_in 16 ⋆ R)) m1 := by
           dsimp only [ws72, calc_tag, tag_in] at hm1 ⊢; exact sep_ac hm1
         rw [← hregWs72, ← hregKn] at hm1'
         dsimp only [ws72, calc_tag, tag_in] at hm1' ⊢; exact sep_ac hm1',
      fun m2 hm2 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨region out_ws ctLen ⋆ region ws72 72 ⋆ region aad aadLen ⋆
        region ct_tag ctLen ⋆ region kn44 44 ⋆ R,
      by dsimp only [ws72, calc_tag, tag_in] at hm2 ⊢; exact sep_ac hm2,
      fun rc m3 hm3 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨ctLen,
      region (ws72 + 64#64) 8 ⋆ region calc_tag 16 ⋆ region tag_in 16 ⋆
        region aad aadLen ⋆ R,
      hctLt, rfl,
      by rw [hregWs72] at hm3
         dsimp only [ws72, calc_tag, tag_in] at hm3 ⊢; exact sep_ac hm3,
      fun m4 hm4 => ?_⟩
    dsimp only
    ct_step_pure
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨ctLen,
      region ws72 88 ⋆ region ct_tag (ctLen + 16) ⋆ region kn44 44 ⋆ region aad aadLen ⋆ R,
      hctLt, rfl,
      by have hm4' : (region out_ws ctLen ⋆
           ((region ws72 64 ⋆ region (ws72 + 64#64) 8 ⋆ region calc_tag 16) ⋆
             (region ct_tag ctLen ⋆ region tag_in 16) ⋆
             region kn44 44 ⋆ region aad aadLen ⋆ R)) m4 := by
           dsimp only [ws72, calc_tag, tag_in] at hm4 ⊢; exact sep_ac hm4
         rw [← hregWs88, ← hregCt] at hm4'
         exact sep_ac hm4',
      fun m5 hm5 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨88,
      region out_ws ctLen ⋆ region ct_tag (ctLen + 16) ⋆
        region kn44 44 ⋆ region aad aadLen ⋆ R,
      ct_le_pow64_of_le128 (by decide : 88 < 128), rfl,
      by dsimp only [ws72] at hm5 ⊢; exact sep_ac hm5,
      fun m6 hm6 => ?_⟩
    dsimp only [wpGen, vals, Arg.val]
    have hm6' : (region out_ws (ctLen + 88) ⋆ region kn44 44 ⋆
        region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ R) m6 := by
      have hm6a : ((region out_ws ctLen ⋆ region ws72 64 ⋆ region (ws72 + 64#64) 8 ⋆
          region calc_tag 16) ⋆
          region kn44 44 ⋆ region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ R) m6 := by
        have hm6s : (region ws72 88 ⋆ region out_ws ctLen ⋆ region ct_tag (ctLen + 16) ⋆
            region kn44 44 ⋆ region aad aadLen ⋆ R) m6 := by
          dsimp only [ws72, calc_tag, tag_in]; exact sep_ac hm6
        rw [hregWs88] at hm6s; exact sep_ac hm6s
      rw [← hregWs] at hm6a; exact sep_ac hm6a
    have htr : tr₀ ++ [.branch false, .branch false] ++
        [.call "chacha20_block"] ++ chacha20BlockLeak ws72 kn44 (kn44 + 32#64) ++
        [.call "poly1305_aead_mac"] ++
        poly1305AeadMacLeak calc_tag ws72 aad aadLen ct_tag ctLen ++
        [.call "ct_eq16"] ++ ctEq16Leak tag_in calc_tag ++
        [.call "chacha20_xor_core"] ++ chacha20XorCoreLeak out_ws ws72 ct_tag ctLen kn44 ++
        [.call "ct_mask_bytes"] ++ ctMaskBytesLeak out_ws ctLen ++
        [.call "memzero_bytes"] ++ memzeroBytesLeak ws72 88 =
        tr₀ ++ aeadOpenLeakAux out_ws kn44 aad aadLen ct_tag (ctLen + 16) := by
      have h16 : ¬ ctLen + 16 < 16 := by omega
      have hnot : ¬ aeadMaxPtLen < ctLen := Nat.not_lt_of_ge hctMax
      simp only [aeadOpenLeakAux, h16, ↓reduceIte, Nat.add_sub_cancel, hnot,
        tag_in, ws72, calc_tag, BitVec.ofNat_eq_ofNat, List.append_assoc,
        List.cons_append, List.nil_append]
    rw [show tr₀ ++ [.branch false] ++ [.branch false] ++
        [.call "chacha20_block"] ++ chacha20BlockLeak ws72 kn44 (kn44 + 32#64) ++
        [.call "poly1305_aead_mac"] ++
        poly1305AeadMacLeak calc_tag ws72 aad aadLen ct_tag ctLen ++
        [.call "ct_eq16"] ++ ctEq16Leak tag_in calc_tag ++
        [.call "chacha20_xor_core"] ++ chacha20XorCoreLeak out_ws ws72 ct_tag ctLen kn44 ++
        [.call "ct_mask_bytes"] ++ ctMaskBytesLeak out_ws ctLen ++
        [.call "memzero_bytes"] ++ memzeroBytesLeak ws72 88 =
        tr₀ ++ aeadOpenLeakAux out_ws kn44 aad aadLen ct_tag (ctLen + 16) by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr]
    exact hQ _ m6 hm6'

/-- `aead_chacha20_poly1305_open` satisfies SmoothCT `Func.IsCT`: secret keys, nonces,
ciphertexts, and **valid vs forged authentication tags** produce identical microarchitectural
leakage traces! -/
public theorem aeadOpen_isCT :
    Func.IsCT (Pub := AeadOpenPub) (Sec := Mem 64)
      chaChaPolyCtEnv aeadOpenBody
      (fun p _ =>
        (p.out_ws, p.kn44, p.aad, BitVec.ofNat 64 p.aadLen,
          p.ct_tag, BitVec.ofNat 64 (p.ctLen + 16), ()))
      (fun _ m => m)
      (fun p m => p.aadLen < 2 ^ 64 ∧ p.ctLen ≤ aeadMaxPtLen ∧ p.ctLen + 88 ≤ 2 ^ 64 ∧
        ∃ R, (region p.out_ws (p.ctLen + 88) ⋆ region p.kn44 44 ⋆
          region p.aad p.aadLen ⋆ region p.ct_tag (p.ctLen + 16) ⋆ R) m)
      aeadOpenLeak := by
  rintro p m tr₀ ⟨haadLt, hctMax, hct88Le, R, hm⟩
  exact aeadOpen_ct_sound _ m tr₀ _ _
    (Or.inr ⟨p.aadLen, p.ctLen, R, haadLt, hctMax, hct88Le, rfl, rfl, hm, fun _ _ _ => rfl⟩)

/-- Two-run secret-input & valid-vs-tampered-tag noninterference for
`aead_chacha20_poly1305_open`. -/
public theorem aeadOpen_noninterference (p : AeadOpenPub) {m₁ m₂ : Mem 64}
    (hv₁ : p.aadLen < 2 ^ 64 ∧ p.ctLen ≤ aeadMaxPtLen ∧ p.ctLen + 88 ≤ 2 ^ 64 ∧
      ∃ R, (region p.out_ws (p.ctLen + 88) ⋆ region p.kn44 44 ⋆
        region p.aad p.aadLen ⋆ region p.ct_tag (p.ctLen + 16) ⋆ R) m₁)
    (hv₂ : p.aadLen < 2 ^ 64 ∧ p.ctLen ≤ aeadMaxPtLen ∧ p.ctLen + 88 ≤ 2 ^ 64 ∧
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
    (haadLt : p.aadLen < 2 ^ 64) (hctMax : p.ctLen ≤ aeadMaxPtLen)
    (hct88Le : p.ctLen + 88 ≤ 2 ^ 64)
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
    (Or.inr ⟨ws0, knBs, aadBs, ctTagBs, p.ctLen, R,
      hctTagL, hwsL, hknL, haadL ▸ haadLt, hctMax, hct88Le,
      by rw [haadL], by rw [hctTagL], hm,
      fun m' hm' => ⟨rfl, hm'⟩⟩)
  have hreg : p.aadLen < 2 ^ 64 ∧ p.ctLen ≤ aeadMaxPtLen ∧ p.ctLen + 88 ≤ 2 ^ 64 ∧
      ∃ R', (region p.out_ws (p.ctLen + 88) ⋆ region p.kn44 44 ⋆
        region p.aad p.aadLen ⋆ region p.ct_tag (p.ctLen + 16) ⋆ R') m := by
    refine ⟨haadLt, hctMax, hct88Le, R, ?_⟩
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

/-- Closed `ModuleOkG ObsSem.ct chaChaPolyCtEnv chaChaPolyMod` certificate covering ALL `16/16`
functions in the ChaCha20-Poly1305 AEAD module with real microarchitectural leakage traces and
zero stub specifications (`S6-02`). -/
public theorem chaChaPolyMod_ct_ok : ModuleOkG ObsSem.ct chaChaPolyCtEnv chaChaPolyMod :=
  moduleOkG_of_checkAcyclic chaChaPolyMod_checkAcyclic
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
    (fun _ h xs m tr Q X hc => by
      simp only [chaChaPolyMod, chaChaPolyFns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ctEq16_ct_sound chaChaPolyCtEnv xs m tr Q X hc
      · exact memzeroBytes_ct_sound chaChaPolyCtEnv xs m tr Q X hc
      · exact ctMaskBytes_ct_sound chaChaPolyCtEnv xs m tr Q X hc
      · exact poly1305Blocks_ct_sound chaChaPolyCtEnv xs m tr Q X hc
      · exact poly1305StepBlock_ct_sound chaChaPolyCtEnv xs m tr Q X hc
      · exact poly1305HornerTail_ct_sound chaChaPolyCtEnv xs m tr Q X hc
      · exact poly1305Finish_ct_sound chaChaPolyCtEnv xs m tr Q X hc
      · exact poly1305FeedPadded_ct_sound xs m tr Q X hc
      · exact poly1305AeadMac_ct_sound xs m tr Q X hc
      · exact chachaQrMem_ct_sound chaChaPolyCtEnv xs m tr Q X hc
      · exact chacha20Block_ct_sound xs m tr Q X hc
      · exact chacha20XorCore_ct_sound xs m tr Q X hc
      · exact poly1305Mac_ct_sound xs m tr Q X hc
      · exact chacha20Xor_ct_sound xs m tr Q X hc
      · exact aeadSeal_ct_sound xs m tr Q X hc
      · exact aeadOpen_ct_sound xs m tr Q X hc)

end LeanQbe.T.Examples.Crypto.ChaChaPoly
