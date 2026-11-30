/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0FfiPilot
public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.c0_xor_bytes
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.FfiPilot
import LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot.Basic
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `c0_xor_bytes` (`Runtime.Proofs.FfiPilot.c0_xor_bytes`)

Proves `c0_xor_bytes_wp` for `c0_xor_bytes.body` against `c0XorBytesSpec` (`Γ`-parametric,
`set_option framecalc.check true`, zero `public section`, zero legacy or hub imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.LcnfC0FfiPilot
open LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC

local macro "fp_split" : tactic => `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; c0_hsplit))
local macro "fp_straight" : tactic =>
  `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; c0_hstraight))

private theorem xor_step_frame {inPtr outPtr k keyU8 outCap : BitVec 64}
    {inData pk bs1 : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hk1 : (k + 1).toNat = k.toNat + 1) (hkLt : k.toNat < inData.length)
    (hpk : pk = Int.toBytes 1 (BitVec.setWidth 8
      (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((inData.drop k.toNat).take 1))) ^^^
        (keyU8 &&& 255#64))).toInt ++ bs1.drop 1)
    (hbs : bs1.length = outCap.toNat - k.toNat) (hle : k.toNat < outCap.toNat)
    (_hfit : outCap.toNat ≤ 2 ^ 64)
    (hm : (bytes inPtr inData ⋆
      (bytes outPtr ((inData.take k.toNat).map (· ^^^ UInt8.ofNat keyU8.toNat)) ⋆
        (bytes (outPtr + k) pk ⋆ R))) m) :
    (bytes inPtr inData ⋆
      bytes outPtr ((inData.take (k + 1).toNat).map (· ^^^ UInt8.ofNat keyU8.toNat)) ⋆
      region (outPtr + (k + 1)) (outCap.toNat - (k + 1).toNat) ⋆ R) m := by
  have htake : inData.take (k + 1).toNat = inData.take k.toNat ++ [inData[k.toNat]] := by
    rw [hk1, List.take_add_one, List.getElem?_eq_getElem hkLt, Option.toList_some]
  have hld : BitVec.ofInt 8 (Int.ofBytes ((inData.drop k.toNat).take 1)) =
      BitVec.ofNat 8 inData[k.toNat].toNat := by
    rw [FC.ofInt_ofBytes_take1 inData k.toNat hkLt]
    exact BitVec.eq_of_toNat_eq (by simp)
  have hbyte : Int.toBytes 1 (BitVec.setWidth 8
      (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((inData.drop k.toNat).take 1))) ^^^
        (keyU8 &&& 255#64))).toInt =
      [inData[k.toNat] ^^^ UInt8.ofNat keyU8.toNat] := by
    rw [hld, ← Int.toBytes_emod, Int.take, BitVec.toInt_emod_two_pow,
      ← bv8_xor_u8_eq inData[k.toNat] keyU8]
    simpa using toBytes_u8 (UInt8.ofNat (BitVec.setWidth 8
      (BitVec.setWidth 64 (BitVec.ofNat 8 inData[k.toNat].toNat) ^^^
        (keyU8 &&& 255#64))).toNat)
  have hlenMap : ((inData.take k.toNat).map (· ^^^ UInt8.ofNat keyU8.toNat)).length = k.toNat := by
    rw [List.length_map, List.length_take_of_le (by omega)]
  rw [hpk, hbyte, bytes_append _ _ _ (by simp; omega)] at hm
  rw [htake, List.map_append, List.map_singleton,
    bytes_append _ _ _ (by rw [hlenMap, List.length_singleton]; omega), hlenMap]
  have hkBv : BitVec.ofNat 64 k.toNat = k := BitVec.eq_of_toNat_eq (by simp)
  rw [hkBv]
  framecalc

/-- WP soundness proof for `c0_xor_bytes` against `c0XorBytesSpec`. -/
public theorem c0_xor_bytes_wp (Γ : Env) :
    ∀ xs m Q X, c0XorBytesSpec xs m Q X → Func.wp Γ c0_xor_bytes.body xs m Q X := by
  intro ⟨inPtr, inLen, outPtr, outCap, keyU8, flags, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, c0_xor_bytes, c0_xor_bytes_body, c0XorBytesSpec] at hPre ⊢
  by_cases hfl : flags ≠ 0#64
  · rw [ite_eq_left hfl] at hPre
    fp_split
    · fp_straight; exact hPre
    · fp_straight; exact absurd hc hfl
  · rw [ite_eq_right hfl] at hPre
    have hfl0 : flags = 0#64 := Classical.not_not.mp hfl
    by_cases hbad : inLen.toNat > 0x00ffffffffffffff ∨ inLen.toNat > outCap.toNat ∨
        inPtr.toNat + inLen.toNat ≥ 2 ^ 64 ∨ outPtr.toNat + outCap.toNat ≥ 2 ^ 64
    · rw [ite_eq_left hbad] at hPre
      fp_split
      · fp_straight; exact absurd hfl0 hc
      · fp_split
        · fp_straight; exact hPre
        · have h1 : inLen.toNat ≤ 0x00ffffffffffffff := Nat.le_of_not_lt hc
          fp_split
          · fp_straight; exact hPre
          · have h2 : inLen.toNat ≤ outCap.toNat := Nat.le_of_not_lt hc
            fp_straight
            refine LeanQbe.T.C0HeadStep.head_wp_jnz rfl ?_ ?_
            · intro _; fp_straight; exact hPre
            · intro hlt3
              dsimp only [Arg.val] at hlt3
              have h3 : inPtr.toNat + inLen.toNat < 2 ^ 64 := bv64_jnz_sub_lt_false hlt3
              fp_straight
              refine LeanQbe.T.C0HeadStep.head_wp_jnz rfl ?_ ?_
              · intro _; fp_straight; exact hPre
              · intro hlt4
                dsimp only [Arg.val] at hlt4
                have h4 : outPtr.toNat + outCap.toNat < 2 ^ 64 := bv64_jnz_sub_lt_false hlt4
                fp_straight; omega
    · rw [ite_eq_right hbad] at hPre
      rcases hPre with ⟨inData, R, hlen, hm, hPost⟩
      have hmax : inLen.toNat ≤ 0x00ffffffffffffff := by omega
      have hcap : inLen.toNat ≤ outCap.toNat := by omega
      have hinFit : inPtr.toNat + inLen.toNat < 2 ^ 64 := by omega
      have houtFit : outPtr.toNat + outCap.toNat < 2 ^ 64 := by omega
      fp_split
      · fp_straight; exact absurd hfl0 hc
      · fp_split
        · fp_straight; exact absurd hc (Nat.not_lt_of_ge hmax)
        · fp_split
          · fp_straight; exact absurd hc (Nat.not_lt_of_ge hcap)
          · fp_straight
            refine LeanQbe.T.C0HeadStep.head_wp_jnz rfl ?_ ?_
            · intro hlt3
              dsimp only [Arg.val] at hlt3
              exact absurd hlt3 (fun h => bv64_jnz_sub_lt_true hinFit h)
            · intro _
              fp_straight
              refine LeanQbe.T.C0HeadStep.head_wp_jnz rfl ?_ ?_
              · intro hlt4
                dsimp only [Arg.val] at hlt4
                exact absurd hlt4 (fun h => bv64_jnz_sub_lt_true houtFit h)
              · intro _
                fp_straight
                sym =>
                  ftactic =>
                    refine wp_loop_inv
                      (fun (k, ()) m' => k.toNat ≤ inLen.toNat ∧
                        (bytes inPtr inData ⋆
                          bytes outPtr ((inData.take k.toNat).map (· ^^^ UInt8.ofNat keyU8.toNat)) ⋆
                          region (outPtr + k) (outCap.toNat - k.toNat) ⋆ R) m')
                      (fun (k, ()) _ => inLen.toNat - k.toNat)
                      (fun J hJ => ?_) (fun J (k, ()) m' hInv ih => ?_)
                  all_goals fsteps
                  · tactic =>
                      refine ⟨Nat.zero_le _, ?_⟩
                      rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.map_nil,
                        show outPtr + 0 = outPtr from BitVec.add_zero outPtr, Nat.sub_zero]
                      framecalc [-FC.region_open]
                  · tactic =>
                      have : (k + 1).toNat = k.toNat + 1 := by
                        simp only [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]; omega
                      omega
                  · tactic =>
                      have hk1 : (k + 1).toNat = k.toNat + 1 := by
                        simp only [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]; omega
                      have hpk := ‹_ = Int.toBytes 1 _ ++ List.drop 1 _›
                      have hbs := ‹_ = outCap.toNat - k.toNat ∧ _›.1
                      refine ⟨by omega,
                        xor_step_frame hk1 (by omega) hpk hbs (by omega) (by omega) ?_⟩
                      assumption
                  · tactic =>
                      have hkEq : k = inLen := BitVec.eq_of_toNat_eq (by omega)
                      subst hkEq
                      have ht : inData.take k.toNat = inData := by rw [← hlen, List.take_length]
                      rw [show List.map (fun x => x ^^^ UInt8.ofNat keyU8.toNat) inData =
                        List.map (fun x => x ^^^ UInt8.ofNat keyU8.toNat) (inData.take k.toNat) by
                        rw [ht]]
                      framecalc [-FC.region_open]

end LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot
