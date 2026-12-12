/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519SigTryFromPhase2C
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepMemcpy

/-!
# Phase-2B Tier 2D (Final): End-to-End Proof of `InternalSignature::try_from` (`0x6001_1c42`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519SigTryFromProof`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` machine-code verification of `InternalSignature::try_from`
(`0x6001_1c42..0x6001_2cfe`, 1,379 RV32IMAC instructions, 576-byte stack frame + 96-byte callee
scratch) directly over `Boot0Steps` on `bao1x-boot0.img`:
- Proves the exact RFC 8032 canonical-scalar biconditional:
  `sretOut 0 = 0 ∧ (∀ i < 64, sretOut (i + 1) = sigBytes i)` iff `leBytesToNat S < edL`,
  and `sretOut 0 = 1` otherwise, with ZERO MMIO events and exact preservation of `sp`,
  all 12 callee-saved registers `rvCalleeSaved`, `sigBytes`, `.rodata` `L`, and `frame`.
- Exports composable `@[expose] def internalSigTryFromCallSpec`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 1. Sub-Traces & Branch Decodes (`0x6001_1c42..0x6001_2cfe`) -/

private noncomputable def tr_stf_pro : List (BitVec 32 × Nat × Operation) := [
  (0x60011c42#32, 4, .ADDI .sp .sp (.int64 (-576))),
  (0x60011c46#32, 4, .SW .ra ⟨.sp, (.int64 572)⟩), (0x60011c4a#32, 4, .SW .s0 ⟨.sp, (.int64 568)⟩),
  (0x60011c4e#32, 4, .SW .s1 ⟨.sp, (.int64 564)⟩), (0x60011c52#32, 4, .SW .s2 ⟨.sp, (.int64 560)⟩),
  (0x60011c56#32, 4, .SW .s3 ⟨.sp, (.int64 556)⟩), (0x60011c5a#32, 4, .SW .s4 ⟨.sp, (.int64 552)⟩),
  (0x60011c5e#32, 4, .SW .s5 ⟨.sp, (.int64 548)⟩), (0x60011c62#32, 4, .SW .s6 ⟨.sp, (.int64 544)⟩),
  (0x60011c66#32, 4, .SW .s7 ⟨.sp, (.int64 540)⟩), (0x60011c6a#32, 4, .SW .s8 ⟨.sp, (.int64 536)⟩),
  (0x60011c6e#32, 4, .SW .s9 ⟨.sp, (.int64 532)⟩), (0x60011c72#32, 4, .SW .s10 ⟨.sp, (.int64 528)⟩),
  (0x60011c76#32, 4, .SW .s11 ⟨.sp, (.int64 524)⟩), (0x60011c7a#32, 4, .SW .a0 ⟨.sp, (.int64 312)⟩),
  (0x60011c7e#32, 4, .ADDI .s7 .sp (.int64 456)), (0x60011c82#32, 2, .SW .a1 ⟨.sp, (.int64 4)⟩),
  (0x60011c84#32, 4, .ADDI .a1 .a1 (.int64 32)), (0x60011c88#32, 4, .ADDI .a2 .x0 (.int64 32)),
  (0x60011c8c#32, 4, .ADDI .s0 .x0 (.int64 32)), (0x60011c90#32, 2, .ADD .a0 .x0 .s7),
  (0x60011c92#32, 2, .SW .a1 ⟨.sp, (.int64 0)⟩), (0x60011c94#32, 4, .AUIPC .ra (.int64 0x2)),
  (0x60011c98#32, 4, .JALR .ra .ra (.int64 352))
] -- 24 insns
private noncomputable def tr_stf_hbit : List (BitVec 32 × Nat × Operation) := [
  (0x60011c9c#32, 4, .LB .a0 ⟨.sp, (.int64 487)⟩), (0x60011ca0#32, 4, .SLTI .a0 .a0 (.int64 0)),
  (0x60011ca4#32, 4, .XORI .a0 .a0 (.int64 1)), (0x60011ca8#32, 4, .AUIPC .ra (.int64 0xffffc)),
  (0x60011cac#32, 4, .JALR .ra .ra (.int64 640))
] -- 5 insns
private noncomputable def tr_stf_prems : List (BitVec 32 × Nat × Operation) := [
  (0x60011cb0#32, 4, .SW .a0 ⟨.sp, (.int64 308)⟩), (0x60011cb4#32, 2, .ADDI .a0 .sp (.int64 360)),
  (0x60011cb6#32, 4, .ADDI .a2 .x0 (.int64 32)), (0x60011cba#32, 4, .ADDI .s2 .sp (.int64 360)),
  (0x60011cbe#32, 2, .ADDI .a1 .x0 (.int64 0)), (0x60011cc0#32, 4, .AUIPC .ra (.int64 0x2)),
  (0x60011cc4#32, 4, .JALR .ra .ra (.int64 316))
] -- 7 insns
private noncomputable def tr_stf_upk_i : List (BitVec 32 × Nat × Operation) := [
  (0x60011cc8#32, 2, .ADDI .a0 .x0 (.int64 0)), (0x60011cca#32, 2, .ADDI .a6 .x0 (.int64 8)),
  (0x60011ccc#32, 2, .ADD .s1 .x0 .s7)
] -- 3 insns
private noncomputable def tr_stf_upk_oh : List (BitVec 32 × Nat × Operation) := [
  (0x60011cce#32, 2, .ADDI .a3 .x0 (.int64 0)), (0x60011cd0#32, 4, .SLLI .a4 .a0 2),
  (0x60011cd4#32, 2, .ADD .a4 .a4 .s2), (0x60011cd6#32, 2, .LW .a5 ⟨.a4, (.int64 0)⟩),
  (0x60011cd8#32, 2, .ADD .a2 .x0 .s1)
] -- 5 insns
private noncomputable def tr_stf_upk_in : List (BitVec 32 × Nat × Operation) := [
  (0x60011cda#32, 4, .LBU .a1 ⟨.a2, (.int64 0)⟩), (0x60011cde#32, 2, .ADDI .a2 .a2 (.int64 1)),
  (0x60011ce0#32, 4, .SLL .a1 .a1 .a3), (0x60011ce4#32, 2, .ADDI .a3 .a3 (.int64 8)),
  (0x60011ce6#32, 2, .OR .a5 .a5 .a1)
] -- 5 insns
private noncomputable def tr_stf_upk_ot : List (BitVec 32 × Nat × Operation) := [
  (0x60011cec#32, 2, .ADDI .a0 .a0 (.int64 1)), (0x60011cee#32, 2, .SW .a5 ⟨.a4, (.int64 0)⟩),
  (0x60011cf0#32, 2, .ADDI .s1 .s1 (.int64 4))
] -- 3 insns
private noncomputable def tr_stf_tobytes : List (BitVec 32 × Nat × Operation) := [
  (0x60012c20#32, 2, .ADDI .a0 .sp (.int64 360)), (0x60012c22#32, 2, .ADDI .a1 .sp (.int64 488)),
  (0x60012c24#32, 4, .AUIPC .ra (.int64 0xffffb)), (0x60012c28#32, 4, .JALR .ra .ra (.int64 972))
] -- 4 insns
private noncomputable def tr_stf_ct_i : List (BitVec 32 × Nat × Operation) := [
  (0x60012c2c#32, 2, .ADDI .s1 .x0 (.int64 1)), (0x60012c2e#32, 4, .ADDI .s2 .sp (.int64 392))
] -- 2 insns
private noncomputable def tr_stf_ct_a : List (BitVec 32 × Nat × Operation) := [
  (0x60012c32#32, 4, .LBU .a0 ⟨.s7, (.int64 0)⟩), (0x60012c36#32, 4, .LBU .a1 ⟨.s0, (.int64 0)⟩),
  (0x60012c3a#32, 2, .XOR .a0 .a0 .a1), (0x60012c3c#32, 4, .SUB .a1 .x0 .a0),
  (0x60012c40#32, 2, .OR .a0 .a0 .a1), (0x60012c42#32, 2, .SLLI .a0 .a0 24),
  (0x60012c44#32, 2, .SRAI .a0 .a0 24), (0x60012c46#32, 4, .SLTI .a0 .a0 (.int64 0)),
  (0x60012c4a#32, 4, .XORI .a0 .a0 (.int64 1)), (0x60012c4e#32, 4, .AUIPC .ra (.int64 0xffffb)),
  (0x60012c52#32, 4, .JALR .ra .ra (.int64 730))
] -- 11 insns
private noncomputable def tr_stf_ct_b : List (BitVec 32 × Nat × Operation) := [
  (0x60012c56#32, 2, .AND .s1 .s1 .a0), (0x60012c58#32, 2, .ADDI .s0 .s0 (.int64 1)),
  (0x60012c5a#32, 2, .ADDI .s7 .s7 (.int64 1))
] -- 3 insns
private noncomputable def tr_stf_fin1 : List (BitVec 32 × Nat × Operation) := [
  (0x60012c60#32, 4, .ANDI .a0 .s1 (.int64 255)), (0x60012c64#32, 4, .AUIPC .ra (.int64 0xffffb)),
  (0x60012c68#32, 4, .JALR .ra .ra (.int64 708))
] -- 3 insns
private noncomputable def tr_stf_fin2 : List (BitVec 32 × Nat × Operation) := [
  (0x60012c6c#32, 4, .LW .a1 ⟨.sp, (.int64 308)⟩), (0x60012c70#32, 2, .AND .a0 .a0 .a1),
  (0x60012c72#32, 4, .ANDI .a0 .a0 (.int64 255)), (0x60012c76#32, 4, .AUIPC .ra (.int64 0xffffb)),
  (0x60012c7a#32, 4, .JALR .ra .ra (.int64 690))
] -- 5 insns
private noncomputable def tr_stf_br : List (BitVec 32 × Nat × Operation) := [
  (0x60012c7e#32, 4, .ANDI .a1 .a0 (.int64 255)), (0x60012c82#32, 2, .ADDI .a0 .x0 (.int64 1)),
  (0x60012c84#32, 4, .LW .s0 ⟨.sp, (.int64 312)⟩)
] -- 3 insns
private noncomputable def tr_stf_ok1 : List (BitVec 32 × Nat × Operation) := [
  (0x60012c8c#32, 2, .ADDI .a0 .sp (.int64 392)), (0x60012c8e#32, 4, .ADDI .a2 .x0 (.int64 32)),
  (0x60012c92#32, 2, .LW .a1 ⟨.sp, (.int64 0)⟩), (0x60012c94#32, 4, .AUIPC .ra (.int64 0x1)),
  (0x60012c98#32, 4, .JALR .ra .ra (.int64 352))
] -- 5 insns
private noncomputable def tr_stf_ok2 : List (BitVec 32 × Nat × Operation) := [
  (0x60012c9c#32, 2, .ADDI .a0 .sp (.int64 360)), (0x60012c9e#32, 4, .ADDI .a2 .x0 (.int64 32)),
  (0x60012ca2#32, 2, .LW .a1 ⟨.sp, (.int64 4)⟩), (0x60012ca4#32, 4, .AUIPC .ra (.int64 0x1)),
  (0x60012ca8#32, 4, .JALR .ra .ra (.int64 336))
] -- 5 insns
private noncomputable def tr_stf_ok3 : List (BitVec 32 × Nat × Operation) := [
  (0x60012cac#32, 4, .ADDI .a0 .s0 (.int64 1)), (0x60012cb0#32, 2, .ADDI .a1 .sp (.int64 360)),
  (0x60012cb2#32, 4, .ADDI .a2 .x0 (.int64 64)), (0x60012cb6#32, 4, .AUIPC .ra (.int64 0x1)),
  (0x60012cba#32, 4, .JALR .ra .ra (.int64 318))
] -- 5 insns
private noncomputable def tr_stf_ok4 : List (BitVec 32 × Nat × Operation) := [
  (0x60012cbe#32, 2, .ADDI .a0 .x0 (.int64 0)), (0x60012cc0#32, 4, .SB .a0 ⟨.s0, (.int64 0)⟩)
] -- 2 insns
private noncomputable def tr_stf_sb : List (BitVec 32 × Nat × Operation) := [
  (0x60012cc0#32, 4, .SB .a0 ⟨.s0, (.int64 0)⟩)
] -- 1 insns
private noncomputable def tr_stf_epil : List (BitVec 32 × Nat × Operation) := [
  (0x60012cc4#32, 4, .LW .ra ⟨.sp, (.int64 572)⟩), (0x60012cc8#32, 4, .LW .s0 ⟨.sp, (.int64 568)⟩),
  (0x60012ccc#32, 4, .LW .s1 ⟨.sp, (.int64 564)⟩), (0x60012cd0#32, 4, .LW .s2 ⟨.sp, (.int64 560)⟩),
  (0x60012cd4#32, 4, .LW .s3 ⟨.sp, (.int64 556)⟩), (0x60012cd8#32, 4, .LW .s4 ⟨.sp, (.int64 552)⟩),
  (0x60012cdc#32, 4, .LW .s5 ⟨.sp, (.int64 548)⟩), (0x60012ce0#32, 4, .LW .s6 ⟨.sp, (.int64 544)⟩),
  (0x60012ce4#32, 4, .LW .s7 ⟨.sp, (.int64 540)⟩), (0x60012ce8#32, 4, .LW .s8 ⟨.sp, (.int64 536)⟩),
  (0x60012cec#32, 4, .LW .s9 ⟨.sp, (.int64 532)⟩), (0x60012cf0#32, 4, .LW .s10 ⟨.sp, (.int64 528)⟩),
  (0x60012cf4#32, 4, .LW .s11 ⟨.sp, (.int64 524)⟩), (0x60012cf8#32, 4, .ADDI .sp .sp (.int64 576))
] -- 14 insns

private theorem chk_stf_pro : boot0CheckTrace tr_stf_pro := by decide
private theorem chk_stf_hbit : boot0CheckTrace tr_stf_hbit := by decide
private theorem chk_stf_prems : boot0CheckTrace tr_stf_prems := by decide
private theorem chk_stf_upk_i : boot0CheckTrace tr_stf_upk_i := by decide
private theorem chk_stf_upk_oh : boot0CheckTrace tr_stf_upk_oh := by decide
private theorem chk_stf_upk_in : boot0CheckTrace tr_stf_upk_in := by decide
private theorem chk_stf_upk_ot : boot0CheckTrace tr_stf_upk_ot := by decide
private theorem chk_stf_tobytes : boot0CheckTrace tr_stf_tobytes := by decide
private theorem chk_stf_ct_i : boot0CheckTrace tr_stf_ct_i := by decide
private theorem chk_stf_ct_a : boot0CheckTrace tr_stf_ct_a := by decide
private theorem chk_stf_ct_b : boot0CheckTrace tr_stf_ct_b := by decide
private theorem chk_stf_fin1 : boot0CheckTrace tr_stf_fin1 := by decide
private theorem chk_stf_fin2 : boot0CheckTrace tr_stf_fin2 := by decide
private theorem chk_stf_br : boot0CheckTrace tr_stf_br := by decide
private theorem chk_stf_ok1 : boot0CheckTrace tr_stf_ok1 := by decide
private theorem chk_stf_ok2 : boot0CheckTrace tr_stf_ok2 := by decide
private theorem chk_stf_ok3 : boot0CheckTrace tr_stf_ok3 := by decide
private theorem chk_stf_ok4 : boot0CheckTrace tr_stf_ok4 := by decide
private theorem chk_stf_sb : boot0CheckTrace tr_stf_sb := by decide
private theorem chk_stf_epil : boot0CheckTrace tr_stf_epil := by decide

private abbrev fdS := boot0FetchDecode
private theorem dec_stf_49 :
    fdS 0x60011ce8#32 = some (4, ⟨.BNE .a3 .s0 (.int64 (-14))⟩) := by decide
private theorem dec_stf_53 :
    fdS 0x60011cf2#32 = some (4, ⟨.BNE .a0 .a6 (.int64 (-36))⟩) := by decide
private theorem dec_stf_1334 :
    fdS 0x60012c5c#32 = some (4, ⟨.BNE .s0 .s2 (.int64 (-42))⟩) := by decide
private theorem dec_stf_1346 :
    fdS 0x60012c88#32 = some (4, ⟨.BNE .a1 .a0 (.int64 56)⟩) := by decide
private theorem dec_stf_ret :
    fdS 0x60012cfc#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private theorem upk_bne49_al :
    (0x60011ce8#32 + (-14 : Int64).toBitVec.setWidth 32).toNat % 2 = 0 := by decide
private theorem upk_bne53_al :
    (0x60011cf2#32 + (-36 : Int64).toBitVec.setWidth 32).toNat % 2 = 0 := by decide
private theorem upk_bne49_t (a : BitVec 32) (ha : (a != 32#32) = true) :
    (if a != 32#32 then 0x60011ce8#32 + (-14 : Int64).toBitVec.setWidth 32
     else 0x60011ce8#32 + BitVec.ofNat 32 4) = 0x60011cda#32 := by rw [ha]; decide
private theorem upk_bne49_f :
    (if (32#32 : BitVec 32) != 32#32 then 0x60011ce8#32 + (-14 : Int64).toBitVec.setWidth 32
     else 0x60011ce8#32 + BitVec.ofNat 32 4) = 0x60011cec#32 := by decide
private theorem upk_bne53_t :
    0x60011cf2#32 + (-36 : Int64).toBitVec.setWidth 32 = 0x60011cce#32 := by decide
private theorem upk_bne53_f :
    0x60011cf2#32 + BitVec.ofNat 32 4 = 0x60011cf6#32 := by decide

private theorem sep_ac_stf {m : Mem 32} {P Q : Mem 32 → Prop} (h : P = Q) (hm : m =⋆ P) :
    m =⋆ Q := h ▸ hm

private theorem wVal_sub {base : BitVec 32} {n m off : Nat} {w : Nat → BitVec 32}
    (hV : (CryptoRegionV2.word base n w).Valid) (hOff : off + m ≤ n) (hm : 0 < m := by decide) :
    (CryptoRegionV2.word (base + BitVec.ofNat 32 (4 * off)) m (fun i => w (off + i))).Valid := by
  rcases hV with ⟨hAl, hFit⟩
  have h4 : (BitVec.ofNat 32 (4 * off)).toNat = 4 * off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * off < 2 ^ 32)]
  have hAdd : (base + BitVec.ofNat 32 (4 * off)).toNat = base.toNat + 4 * off := by
    rw [BitVec.toNat_add, h4, Nat.mod_eq_of_lt (by omega : base.toNat + 4 * off < 2 ^ 32)]
  exact ⟨by rw [hAdd]; omega, by rw [hAdd]; omega⟩

private def bytesEqUpTo (a b : Nat → UInt8) : Nat → Bool
  | 0 => true
  | n + 1 => bytesEqUpTo a b n && (a n == b n)

private theorem bytesEqUpTo_iff (a b : Nat → UInt8) :
    ∀ n : Nat, bytesEqUpTo a b n = true ↔ ∀ j < n, a j = b j
  | 0 => by simp [bytesEqUpTo]
  | n + 1 => by
    simp only [bytesEqUpTo, Bool.and_eq_true, beq_iff_eq, bytesEqUpTo_iff a b n]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      by_cases hjn : j = n
      · subst hjn; exact h2
      · exact h1 j (by omega)
    · intro h; exact ⟨fun j hj => h j (by omega), h n (by omega)⟩

private theorem wGlue {b : BitVec 32} {n1 n2 : Nat} (w1 w2 : Nat → BitVec 32)
    (hSz : 4 * (n1 + n2) ≤ 2 ^ 32) :
    ∃ w : Nat → BitVec 32,
      (CryptoRegionV2.word b n1 w1).asSep ⋆
        (CryptoRegionV2.word (b + BitVec.ofNat 32 (4 * n1)) n2 w2).asSep =
      (CryptoRegionV2.word b (n1 + n2) w).asSep := by
  refine ⟨fun i => if i < n1 then w1 i else w2 (i - n1), ?_⟩
  rw [wordRegionV2_split_at b n1 n2 _ hSz]; congr 1
  · exact wordRegionV2_congr b n1 _ _ (fun i hi => by simp [hi])
  · exact wordRegionV2_congr _ n2 _ _ (fun i _ => by simp [show ¬(n1 + i < n1) by omega])

private theorem wEmpty_matches (dmem : Mem 32) :
    (CryptoMemV2.mk .empty .empty .empty .empty .empty .empty).Matches (Eq dmem) dmem := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
  dsimp only [CryptoMemV2.asSep, CryptoRegionV2.asSep]
  simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp]

private theorem wEmpty_unmatch {dmem dmem' : Mem 32}
    (h : (CryptoMemV2.mk .empty .empty .empty .empty .empty .empty).Matches (Eq dmem) dmem') :
    dmem' = dmem := by
  have h1 := h.2.2.2.2.2.2; dsimp only [CryptoMemV2.asSep, CryptoRegionV2.asSep] at h1
  simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp] at h1; exact h1.symm

private theorem wordBytes_bytesWord_eq (bs : Nat → UInt8) (i : Nat) :
    stfWordBytes (stfBytesWord bs) i = bs i := by
  unfold stfWordBytes stfBytesWord
  rw [BitVec.toInt_ofInt, Int.toBytes_bmod_ofBytes 4 _ rfl]
  have hq : i = 4 * (i / 4) + i % 4 := (Nat.div_add_mod i 4).symm
  have hr : i % 4 < 4 := Nat.mod_lt i (by decide)
  match hm : i % 4 with
  | 0 => simp [show 4 * (i / 4) = i by omega]
  | 1 => simp [show 4 * (i / 4) + 1 = i by omega]
  | 2 => simp [show 4 * (i / 4) + 2 = i by omega]
  | 3 => simp [show 4 * (i / 4) + 3 = i by omega]
  | _ + 4 => omega

private theorem bv32_ne_of_lt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hne : a ≠ b) :
    (BitVec.ofNat 32 a == BitVec.ofNat 32 b) = false := by
  apply beq_false_of_ne; intro h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact hne h1

private theorem stfRunMcExact (env : MmioEnv 32) (tr : List (BitVec 32 × Nat × Operation))
    (hChk : boot0CheckTrace tr) {pc0 : BitVec 32} {cr0 : CryptoRegsV2} {m0 : CryptoMemV2}
    {frame : Mem 32 → Prop} {st0 : MmioState 32}
    (hPc : st0.mach.pc = pc64 pc0) (hAg : cr0.agrees m0 st0.mach.data.regs)
    (hM : m0.Matches frame st0.mach.data.dmem)
    (pc1 : BitVec 32) (m1 : CryptoMemV2)
    (hRun : (cryptoSymTraceV2 tr ⟨pc0, cr0, m0⟩).map (fun s => (s.pc, s.mem)) = some (pc1, m1)) :
    ∃ cs1 st1, cryptoSymTraceV2 tr ⟨pc0, cr0, m0⟩ = some cs1 ∧
      Boot0Steps env tr.length st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 pc1 ∧ cs1.regs.agrees m1 st1.mach.data.regs ∧
      m1.Matches frame st1.mach.data.dmem := by
  cases hT : cryptoSymTraceV2 tr ⟨pc0, cr0, m0⟩ with
  | none => rw [hT] at hRun; cases hRun
  | some cs1 =>
    rw [hT] at hRun; injection hRun with hEq
    have hP : cs1.pc = pc1 := congrArg Prod.fst hEq
    have hMe : cs1.mem = m1 := congrArg Prod.snd hEq
    obtain ⟨st1, hB, hL, hPc1, hR1, hM1⟩ := cryptoSymTraceV2_sound env tr hChk ⟨hPc, hAg, hM⟩ hT
    rw [hMe] at hR1 hM1
    exact ⟨cs1, st1, rfl, hB, hL, hPc1.trans (congrArg pc64 hP), hR1, hM1⟩

private theorem stfEvAg {m : CryptoMemV2} {cr : CryptoRegsV2} {rf : RegFile 32}
    (h : cr.agrees m rf) (r : Reg) {v : BitVec 32} (hEq : (cr.get r).eval = v) :
    rf.get r = v := (h r).1.trans hEq

private theorem stfC12Ag {m : CryptoMemV2} {cr : CryptoRegsV2} {rf : RegFile 32}
    (h : cr.agrees m rf) {c : CurveCal12}
    (hEq : CurveCal12.mk (cr.get .s0).eval (cr.get .s1).eval (cr.get .s2).eval (cr.get .s3).eval
      (cr.get .s4).eval (cr.get .s5).eval (cr.get .s6).eval (cr.get .s7).eval
      (cr.get .s8).eval (cr.get .s9).eval (cr.get .s10).eval (cr.get .s11).eval = c) :
    cal12OfRf rf = c :=
  (CurveCal12.ext (h .s0).1 (h .s1).1 (h .s2).1 (h .s3).1 (h .s4).1 (h .s5).1
    (h .s6).1 (h .s7).1 (h .s8).1 (h .s9).1 (h .s10).1 (h .s11).1).trans hEq

private theorem highBit_lt128_eq (b : UInt8) :
    ((if (b.toBitVec.signExtend 32).slt 0#32 then 1#32 else 0#32) ^^^ 1#32) =
      if b.toNat < 128 then 1#32 else 0#32 := by
  rcases b with ⟨v⟩
  change ((if (v.signExtend 32).slt 0#32 then 1#32 else 0#32) ^^^ 1#32) =
    if v.toNat < 128 then 1#32 else 0#32
  revert v; decide

private theorem ct_eq_bv8 (x : BitVec 8) :
    let d := x.zeroExtend 32
    ((if (((d ||| (0#32 - d)) <<< 24).sshiftRight 24).slt 0#32 then 1#32 else 0#32) ^^^ 1#32) =
      if x = 0#8 then 1#32 else 0#32 := by
  revert x; decide

private theorem ct_eq_byte_eq (b1 b2 : UInt8) :
    let d := b1.toBitVec.zeroExtend 32 ^^^ b2.toBitVec.zeroExtend 32
    ((if (((d ||| (0#32 - d)) <<< 24).sshiftRight 24).slt 0#32 then 1#32 else 0#32) ^^^ 1#32) =
      if b1 = b2 then 1#32 else 0#32 := by
  intro d
  have hD : d = (b1.toBitVec ^^^ b2.toBitVec).zeroExtend 32 := by
    dsimp only [d]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    change ((b1.toBitVec.setWidth 32) ^^^ (b2.toBitVec.setWidth 32)).getLsbD i =
      ((b1.toBitVec ^^^ b2.toBitVec).setWidth 32).getLsbD i
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rw [hD, ct_eq_bv8 (b1.toBitVec ^^^ b2.toBitVec)]
  by_cases hEq : b1 = b2
  · subst hEq; simp
  · have hNe : (b1.toBitVec ^^^ b2.toBitVec) ≠ 0#8 := by
      intro hz; apply hEq; apply UInt8.eq_of_toBitVec_eq
      have h1 : b1.toBitVec ^^^ (b1.toBitVec ^^^ b2.toBitVec) = b1.toBitVec ^^^ 0#8 :=
        congrArg (b1.toBitVec ^^^ ·) hz
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_zero] at h1
      exact h1.symm
    simp [hEq, hNe]

private theorem unpack4_eq_bytesWord (b0 b1 b2 b3 : UInt8) :
    ((((0#32 ||| (b0.toBitVec.zeroExtend 32 <<< 0)) |||
       (b1.toBitVec.zeroExtend 32 <<< 8)) |||
      (b2.toBitVec.zeroExtend 32 <<< 16)) |||
     (b3.toBitVec.zeroExtend 32 <<< 24)) =
      BitVec.ofInt 32 (Int.ofBytes [b0, b1, b2, b3]) := by
  have h0z : (0#32 ||| (b0.toBitVec.zeroExtend 32 <<< 0)) = b0.toBitVec.zeroExtend 32 := by simp
  rw [h0z]
  let bs : Nat → UInt8 := fun i => match i with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
  change pack4 (bs (4 * 0)) (bs (4 * 0 + 1)) (bs (4 * 0 + 2)) (bs (4 * 0 + 3)) = _
  rw [← leBytesToWord_eq_pack4 bs 0]; unfold leBytesToWord
  have hOf : Int.ofBytes [b0, b1, b2, b3] =
      ((b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 : Nat) : Int) := by
    change (((0 * 256 + (b3.toNat : Int)) * 256 + (b2.toNat : Int)) * 256 +
      (b1.toNat : Int)) * 256 + (b0.toNat : Int) = _
    omega
  rw [hOf, BitVec.ofInt_natCast]; rfl

private theorem bytesWord_toNat_eq (bs : Nat → UInt8) (k : Nat) :
    (stfBytesWord bs k).toNat =
      (bs (4 * k)).toNat + (bs (4 * k + 1)).toNat * 2 ^ 8 +
      (bs (4 * k + 2)).toNat * 2 ^ 16 + (bs (4 * k + 3)).toNat * 2 ^ 24 := by
  unfold stfBytesWord
  have hOf : Int.ofBytes [bs (4 * k), bs (4 * k + 1), bs (4 * k + 2), bs (4 * k + 3)] =
      (((bs (4 * k)).toNat + (bs (4 * k + 1)).toNat * 2 ^ 8 +
        (bs (4 * k + 2)).toNat * 2 ^ 16 + (bs (4 * k + 3)).toNat * 2 ^ 24 : Nat) : Int) := by
    change (((0 * 256 + ((bs (4 * k + 3)).toNat : Int)) * 256 +
      ((bs (4 * k + 2)).toNat : Int)) * 256 + ((bs (4 * k + 1)).toNat : Int)) * 256 +
      ((bs (4 * k)).toNat : Int) = _
    omega
  rw [hOf, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  have h0 := (bs (4 * k)).toNat_lt; have h1 := (bs (4 * k + 1)).toNat_lt
  have h2 := (bs (4 * k + 2)).toNat_lt; have h3 := (bs (4 * k + 3)).toNat_lt
  exact Nat.mod_eq_of_lt (by omega)

private theorem leBytesToNat_32_eq_words8 (bs : Nat → UInt8) :
    leBytesToNat ((List.range 32).map bs) =
      (stfBytesWord bs 0).toNat + (stfBytesWord bs 1).toNat * 2 ^ 32 +
      (stfBytesWord bs 2).toNat * 2 ^ 64 + (stfBytesWord bs 3).toNat * 2 ^ 96 +
      (stfBytesWord bs 4).toNat * 2 ^ 128 + (stfBytesWord bs 5).toNat * 2 ^ 160 +
      (stfBytesWord bs 6).toNat * 2 ^ 192 + (stfBytesWord bs 7).toNat * 2 ^ 224 := by
  have hStep : ∀ (b0 b1 b2 b3 : UInt8) (rest : List UInt8),
      leBytesToNat (b0 :: b1 :: b2 :: b3 :: rest) =
        (b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24) +
          leBytesToNat rest * 2 ^ 32 := by
    intro b0 b1 b2 b3 rest; simp only [leBytesToNat]
    have h1 : 256 = 2 ^ 8 := rfl
    omega
  have hR32 : List.range 32 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
       16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := rfl
  rw [hR32]
  simp only [List.map_cons, List.map_nil, hStep]
  rw [show leBytesToNat [] = 0 from rfl, Nat.zero_mul, Nat.add_zero]
  have hD : ∀ (a b c : Nat), (a + b * 2 ^ 32) * 2 ^ c = a * 2 ^ c + b * 2 ^ (32 + c) := by
    intro a b c; rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
  have hD1 (a b : Nat) : (a + b * 2 ^ 32) * 2 ^ 32 = a * 2 ^ 32 + b * 2 ^ 64 := hD a b 32
  have hD2 (a b : Nat) : (a + b * 2 ^ 32) * 2 ^ 64 = a * 2 ^ 64 + b * 2 ^ 96 := hD a b 64
  have hD3 (a b : Nat) : (a + b * 2 ^ 32) * 2 ^ 96 = a * 2 ^ 96 + b * 2 ^ 128 := hD a b 96
  have hD4 (a b : Nat) : (a + b * 2 ^ 32) * 2 ^ 128 = a * 2 ^ 128 + b * 2 ^ 160 := hD a b 128
  have hD5 (a b : Nat) : (a + b * 2 ^ 32) * 2 ^ 160 = a * 2 ^ 160 + b * 2 ^ 192 := hD a b 160
  have hD6 (a b : Nat) : (a + b * 2 ^ 32) * 2 ^ 192 = a * 2 ^ 192 + b * 2 ^ 224 := hD a b 192
  rw [hD1, hD2, hD3, hD4, hD5, hD6]
  simp only [bytesWord_toNat_eq]
  ac_rfl

private theorem cryptoMemV2_eq_v1_wbw {b0 b1 b2 : BitVec 32} {n0 n1 n2 : Nat}
    {w0 : Nat → BitVec 32} {bs1 : Nat → UInt8} {w2 : Nat → BitVec 32}
    {frame : Mem 32 → Prop} {dmem : Mem 32} :
    (CryptoMem.mk (.word b0 n0 w0) (.byte b1 n1 bs1) (.word b2 n2 w2)).Matches frame dmem ↔
      (CryptoMemV2.mk (.word b0 n0 w0) (.byte b1 n1 bs1) (.word b2 n2 w2)
        .empty .empty .empty).Matches frame dmem := by
  unfold CryptoMem.Matches CryptoMemV2.Matches CryptoMemV2.asSep
    CryptoRegion.Valid CryptoRegionV2.Valid CryptoRegion.asSep CryptoRegionV2.asSep
    CryptoRegion.toBytes CryptoRegionV2.toBytes CryptoRegion.base CryptoRegionV2.base
  simp only [Std.ExtHashMap.sep_emp, true_and]

/-! ## 2. `8×4` Byte-Unpack Loop (`0x6001_1cc8..0x6001_1cf6`) -/

private theorem stf_upk_step_rfl (rf : RegFile 32) (dstBase srcBase : BitVec 32)
    (dstW : Nat → BitVec 32) (sB : Nat → UInt8) (i : Nat) (hi : i < 8) :
    let m0 : CryptoMemV2 :=
      ⟨.word dstBase 8 dstW, .byte srcBase 32 sB, .empty, .empty, .empty, .empty⟩
    let r0 := mkCryptoRegsV2 rf
      [(.a0, .val (BitVec.ofNat 32 i)), (.a6, .val 8#32), (.s0, .val 32#32),
       (.s1, .ptr 1 srcBase (BitVec.ofNat 32 (4 * i))), (.s2, .ptr 0 dstBase 0#32)]
    let rawW : BitVec 32 :=
      ((((dstW i ||| ((sB (4 * i)).toBitVec.zeroExtend 32 <<< 0)) |||
         ((sB (4 * i + 1)).toBitVec.zeroExtend 32 <<< 8)) |||
        ((sB (4 * i + 2)).toBitVec.zeroExtend 32 <<< 16)) |||
       ((sB (4 * i + 3)).toBitVec.zeroExtend 32 <<< 24))
    let m1 : CryptoMemV2 :=
      ⟨.word dstBase 8 (fun j => if j == i then rawW else dstW j),
       .byte srcBase 32 sB, .empty, .empty, .empty, .empty⟩
    ∃ csH csI0 csI1 csI2 csI3 csT,
      cryptoSymTraceV2 tr_stf_upk_oh ⟨0x60011cce#32, r0, m0⟩ = some csH ∧
      cryptoSymTraceV2 tr_stf_upk_in csH = some csI0 ∧
      cryptoSymTraceV2 tr_stf_upk_in { csI0 with pc := 0x60011cda#32 } = some csI1 ∧
      cryptoSymTraceV2 tr_stf_upk_in { csI1 with pc := 0x60011cda#32 } = some csI2 ∧
      cryptoSymTraceV2 tr_stf_upk_in { csI2 with pc := 0x60011cda#32 } = some csI3 ∧
      cryptoSymTraceV2 tr_stf_upk_ot { csI3 with pc := 0x60011cec#32 } = some csT ∧
      csI0.pc = 0x60011ce8#32 ∧ (csI0.regs.get .a3).eval = 8#32 ∧
      (csI0.regs.get .s0).eval = 32#32 ∧
      csI1.pc = 0x60011ce8#32 ∧ (csI1.regs.get .a3).eval = 16#32 ∧
      (csI1.regs.get .s0).eval = 32#32 ∧
      csI2.pc = 0x60011ce8#32 ∧ (csI2.regs.get .a3).eval = 24#32 ∧
      (csI2.regs.get .s0).eval = 32#32 ∧
      csI3.pc = 0x60011ce8#32 ∧ (csI3.regs.get .a3).eval = 32#32 ∧
      (csI3.regs.get .s0).eval = 32#32 ∧
      csT.pc = 0x60011cf2#32 ∧ csT.mem = m1 ∧
      (csT.regs.get .sp).eval = rf.X2 ∧ (csT.regs.get .s7).eval = rf.X23 ∧
      (csT.regs.get .a0).eval = BitVec.ofNat 32 (i + 1) ∧ (csT.regs.get .a6).eval = 8#32 ∧
      (csT.regs.get .s0).eval = 32#32 ∧
      (csT.regs.get .s1).eval = srcBase + BitVec.ofNat 32 (4 * (i + 1)) ∧
      (csT.regs.get .s2).eval = dstBase + 0#32 := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | _ + 8, h => omega

private theorem stf_unpack_outer_step (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (dstBase srcBase : BitVec 32)
    (dstW : Nat → BitVec 32) (sB : Nat → UInt8) (i : Nat) (hi : i < 8)
    (hVDst : (CryptoRegionV2.word dstBase 8 dstW).Valid)
    (hVSrc : (CryptoRegionV2.byte srcBase 32 sB).Valid)
    (hZero : dstW i = 0#32)
    (hPc : st.mach.pc = pc64 0x60011cce#32)
    (hA0 : st.mach.data.regs.get .a0 = BitVec.ofNat 32 i)
    (hA6 : st.mach.data.regs.get .a6 = 8#32)
    (hS0 : st.mach.data.regs.get .s0 = 32#32)
    (hS1 : st.mach.data.regs.get .s1 = srcBase + BitVec.ofNat 32 (4 * i))
    (hS2 : st.mach.data.regs.get .s2 = dstBase)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word dstBase 8 dstW).asSep ⋆
      (CryptoRegionV2.byte srcBase 32 sB).asSep ⋆ frame) :
    let dstW' : Nat → BitVec 32 := fun j => if j == i then stfBytesWord sB i else dstW j
    let nextPc : BitVec 32 := if i + 1 < 8 then 0x60011cce#32 else 0x60011cf6#32
    ∃ st', Boot0Steps env 33 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 nextPc ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      st'.mach.data.regs.get .s7 = st.mach.data.regs.get .s7 ∧
      st'.mach.data.regs.get .a0 = BitVec.ofNat 32 (i + 1) ∧
      st'.mach.data.regs.get .a6 = 8#32 ∧ st'.mach.data.regs.get .s0 = 32#32 ∧
      st'.mach.data.regs.get .s1 = srcBase + BitVec.ofNat 32 (4 * (i + 1)) ∧
      st'.mach.data.regs.get .s2 = dstBase ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word dstBase 8 dstW').asSep ⋆
        (CryptoRegionV2.byte srcBase 32 sB).asSep ⋆ frame) := by
  intro dstW' nextPc
  let m0 : CryptoMemV2 :=
    ⟨.word dstBase 8 dstW, .byte srcBase 32 sB, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st.mach.data.regs
    [(.a0, .val (BitVec.ofNat 32 i)), (.a6, .val 8#32), (.s0, .val 32#32),
     (.s1, .ptr 1 srcBase (BitVec.ofNat 32 (4 * i))), (.s2, .ptr 0 dstBase 0#32)]
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, hA0, trivial⟩
    · exact ⟨Reg.noConfusion, hA6, trivial⟩
    · exact ⟨Reg.noConfusion, hS0, trivial⟩
    · exact ⟨Reg.noConfusion, hS1, rfl⟩
    · exact ⟨Reg.noConfusion, hS2.trans (BitVec.add_zero dstBase).symm, rfl⟩
  obtain ⟨csH, csI0, csI1, csI2, csI3, csT, hTH, hTI0, hTI1, hTI2, hTI3, hTT,
    hp0, ha0, hs0, hp1, ha1, hs1, hp2, ha2, hs2, hp3, ha3, hs3,
    hpT, hmT, hspT, hs7T, ha0T, ha6T, hs0T, hs1T, hs2T⟩ :=
    stf_upk_step_rfl st.mach.data.regs dstBase srcBase dstW sB i hi
  obtain ⟨stH, hBH, hLH, hMH⟩ :=
    cryptoSymTraceV2_sound env tr_stf_upk_oh chk_stf_upk_oh (cs := ⟨0x60011cce#32, r0, m0⟩)
      ⟨hPc, hAg0, cryptoMemV2_mk2_matches hVDst hVSrc hMem⟩ hTH
  obtain ⟨stI0, hBI0, hLI0, hPcI0, hRI0, hMI0⟩ :=
    cryptoSymTraceV2_sound env tr_stf_upk_in chk_stf_upk_in hMH hTI0
  obtain ⟨stB0, hSB0, hLB0, hPcB0, hRB0, hDB0⟩ :=
    boot0Step_bne env (hPcI0.trans (congrArg pc64 hp0)) dec_stf_49 upk_bne49_al
  rw [stfEvAg hRI0 .a3 ha0, stfEvAg hRI0 .s0 hs0] at hPcB0
  obtain ⟨stI1, hBI1, hLI1, hPcI1, hRI1, hMI1⟩ :=
    cryptoSymTraceV2_sound env tr_stf_upk_in chk_stf_upk_in
      ⟨hPcB0.trans (congrArg pc64 (upk_bne49_t 8#32 rfl)),
       by rw [hRB0]; exact hRI0, by rw [hDB0]; exact hMI0⟩ hTI1
  obtain ⟨stB1, hSB1, hLB1, hPcB1, hRB1, hDB1⟩ :=
    boot0Step_bne env (hPcI1.trans (congrArg pc64 hp1)) dec_stf_49 upk_bne49_al
  rw [stfEvAg hRI1 .a3 ha1, stfEvAg hRI1 .s0 hs1] at hPcB1
  obtain ⟨stI2, hBI2, hLI2, hPcI2, hRI2, hMI2⟩ :=
    cryptoSymTraceV2_sound env tr_stf_upk_in chk_stf_upk_in
      ⟨hPcB1.trans (congrArg pc64 (upk_bne49_t 16#32 rfl)),
       by rw [hRB1]; exact hRI1, by rw [hDB1]; exact hMI1⟩ hTI2
  obtain ⟨stB2, hSB2, hLB2, hPcB2, hRB2, hDB2⟩ :=
    boot0Step_bne env (hPcI2.trans (congrArg pc64 hp2)) dec_stf_49 upk_bne49_al
  rw [stfEvAg hRI2 .a3 ha2, stfEvAg hRI2 .s0 hs2] at hPcB2
  obtain ⟨stI3, hBI3, hLI3, hPcI3, hRI3, hMI3⟩ :=
    cryptoSymTraceV2_sound env tr_stf_upk_in chk_stf_upk_in
      ⟨hPcB2.trans (congrArg pc64 (upk_bne49_t 24#32 rfl)),
       by rw [hRB2]; exact hRI2, by rw [hDB2]; exact hMI2⟩ hTI3
  obtain ⟨stB3, hSB3, hLB3, hPcB3, hRB3, hDB3⟩ :=
    boot0Step_bne env (hPcI3.trans (congrArg pc64 hp3)) dec_stf_49 upk_bne49_al
  rw [stfEvAg hRI3 .a3 ha3, stfEvAg hRI3 .s0 hs3] at hPcB3
  obtain ⟨stT, hBT, hLT, hPcT, hRT, hMT⟩ :=
    cryptoSymTraceV2_sound env tr_stf_upk_ot chk_stf_upk_ot
      ⟨hPcB3.trans (congrArg pc64 upk_bne49_f),
       by rw [hRB3]; exact hRI3, by rw [hDB3]; exact hMI3⟩ hTT
  rw [hmT] at hMT
  have hA0_T : stT.mach.data.regs.get .a0 = BitVec.ofNat 32 (i + 1) := stfEvAg hRT .a0 ha0T
  have hA6_T : stT.mach.data.regs.get .a6 = 8#32 := stfEvAg hRT .a6 ha6T
  obtain ⟨stF, hSF, hLF, hPcF, hRF, hDF⟩ :=
    boot0Step_bne env (hPcT.trans (congrArg pc64 hpT)) dec_stf_53 upk_bne53_al
  have hPcFEq : stF.mach.pc = pc64 nextPc := by
    rw [hPcF, hA0_T, hA6_T]; dsimp only [nextPc]
    by_cases hlt : i + 1 < 8
    · rw [ite_eq_left hlt, show (8#32 : BitVec 32) = BitVec.ofNat 32 8 from rfl,
          bne, bv32_ne_of_lt (by omega) (by decide) (by omega),
          Bool.not_false, ite_eq_left rfl, upk_bne53_t]
    · have hi7 : i + 1 = 8 := by omega
      rw [ite_eq_right hlt, hi7, show BitVec.ofNat 32 8 = 8#32 from rfl,
          bne_self_eq_false, ite_eq_right Bool.false_ne_true, upk_bne53_f]
  have hRawEq :
      ((((dstW i ||| ((sB (4 * i)).toBitVec.zeroExtend 32 <<< 0)) |||
         ((sB (4 * i + 1)).toBitVec.zeroExtend 32 <<< 8)) |||
        ((sB (4 * i + 2)).toBitVec.zeroExtend 32 <<< 16)) |||
       ((sB (4 * i + 3)).toBitVec.zeroExtend 32 <<< 24)) = stfBytesWord sB i := by
    unfold stfBytesWord; rw [hZero]; exact unpack4_eq_bytesWord _ _ _ _
  have hMemF : stF.mach.data.dmem =⋆
      (CryptoRegionV2.word dstBase 8 dstW').asSep ⋆
      (CryptoRegionV2.byte srcBase 32 sB).asSep ⋆ frame := by
    rw [hDF]; have hS := (cryptoMemV2_mk2_unmatch hMT).2.2
    rw [wordRegionV2_congr dstBase 8 _ dstW' (fun j _ => by dsimp only [dstW']; rw [hRawEq])] at hS
    exact hS
  refine ⟨stF,
    ((((((((hBH.trans hBI0).trans (boot0Steps_one hSB0)).trans hBI1).trans
      (boot0Steps_one hSB1)).trans hBI2).trans (boot0Steps_one hSB2)).trans hBI3).trans
      (boot0Steps_one hSB3)).trans (hBT.trans (boot0Steps_one hSF)),
    by rw [hLF, hLT, hLB3, hLI3, hLB2, hLI2, hLB1, hLI1, hLB0, hLI0, hLH],
    hPcFEq,
    by rw [hRF]; exact stfEvAg hRT .sp hspT, by rw [hRF]; exact stfEvAg hRT .s7 hs7T,
    by rw [hRF]; exact hA0_T, by rw [hRF]; exact hA6_T,
    by rw [hRF]; exact stfEvAg hRT .s0 hs0T, by rw [hRF]; exact stfEvAg hRT .s1 hs1T,
    by rw [hRF]; exact (stfEvAg hRT .s2 hs2T).trans (BitVec.add_zero dstBase), hMemF⟩

private theorem stf_unpack_all (env : MmioEnv 32) (st0 : MmioState 32)
    (frame : Mem 32 → Prop) (dstBase srcBase mulSp : BitVec 32) (sB : Nat → UInt8)
    (hVDst : (CryptoRegionV2.word dstBase 8 (fun _ => 0#32)).Valid)
    (hVSrc : (CryptoRegionV2.byte srcBase 32 sB).Valid)
    (hPc : st0.mach.pc = pc64 0x60011cc8#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hS0 : st0.mach.data.regs.get .s0 = 32#32)
    (hS2 : st0.mach.data.regs.get .s2 = dstBase)
    (hS7 : st0.mach.data.regs.get .s7 = srcBase)
    (hMem : st0.mach.data.dmem =⋆
      (CryptoRegionV2.word dstBase 8 (fun _ => 0#32)).asSep ⋆
      (CryptoRegionV2.byte srcBase 32 sB).asSep ⋆ frame) :
    ∃ k st', Boot0Steps env k st0 st' ∧ st'.mmioLog = st0.mmioLog ∧
      st'.mach.pc = pc64 0x60011cf6#32 ∧ st'.mach.data.regs.get .sp = mulSp ∧
      st'.mach.data.regs.get .s7 = srcBase ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word dstBase 8 (stfBytesWord sB)).asSep ⋆
        (CryptoRegionV2.byte srcBase 32 sB).asSep ⋆ frame) := by
  let mEmp : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
  let rI := mkCryptoRegsV2 st0.mach.data.regs
    [(.sp, .val mulSp), (.s0, .val 32#32), (.s2, .val dstBase), (.s7, .val srcBase)]
  have hAgI : rI.agrees mEmp st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp, trivial⟩
    · exact ⟨by simp, hS0, trivial⟩
    · exact ⟨by simp, hS2, trivial⟩
    · exact ⟨by simp, hS7, trivial⟩
  obtain ⟨csI, stI, hTI, hBI, hLI, hPcI, hRI, hMI⟩ := stfRunMcExact env tr_stf_upk_i chk_stf_upk_i
    hPc hAgI (wEmpty_matches st0.mach.data.dmem) 0x60011cce#32 mEmp rfl
  have hEqI := Option.some.inj hTI
  have hDI : stI.mach.data.dmem = st0.mach.data.dmem := wEmpty_unmatch hMI
  let Inv : Nat → MmioState 32 → Prop := fun n s =>
    n ≤ 8 ∧ s.mach.pc = pc64 (if n < 8 then 0x60011cce#32 else 0x60011cf6#32) ∧
    s.mach.data.regs.get .sp = mulSp ∧ s.mach.data.regs.get .s7 = srcBase ∧
    s.mach.data.regs.get .a0 = BitVec.ofNat 32 n ∧ s.mach.data.regs.get .a6 = 8#32 ∧
    s.mach.data.regs.get .s0 = 32#32 ∧
    s.mach.data.regs.get .s1 = srcBase + BitVec.ofNat 32 (4 * n) ∧
    s.mach.data.regs.get .s2 = dstBase ∧
    (s.mach.data.dmem =⋆
      (CryptoRegionV2.word dstBase 8 (fun j => if j < n then stfBytesWord sB j else 0#32)).asSep ⋆
      (CryptoRegionV2.byte srcBase 32 sB).asSep ⋆ frame)
  have hStep : ∀ i s, Inv i s → i < 8 →
      ∃ k s', Boot0Steps env k s s' ∧ s'.mmioLog = s.mmioLog ∧ Inv (i + 1) s' := by
    intro i s ⟨_, hp, hsp, hs7, ha0, ha6, hs0, hs1, hs2, hm⟩ hi
    rw [ite_eq_left hi] at hp
    obtain ⟨s', hb, hl, hp', hsp', hs7', ha0', ha6', hs0', hs1', hs2', hm'⟩ :=
      stf_unpack_outer_step env s frame dstBase srcBase
        (fun j => if j < i then stfBytesWord sB j else 0#32) sB i hi hVDst hVSrc
        (ite_eq_right (Nat.lt_irrefl i)) hp ha0 ha6 hs0 hs1 hs2 hm
    refine ⟨33, s', hb, hl, by omega, hp', hsp'.trans hsp, hs7'.trans hs7, ha0', ha6', hs0',
      hs1', hs2', ?_⟩
    rw [wordRegionV2_congr dstBase 8 _ (fun j => if j < i + 1 then stfBytesWord sB j else 0#32)
      (fun j _ => by
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, show (j < i + 1) ↔ (j < i) by omega])] at hm'
    exact hm'
  have hInv0 : Inv 0 stI := by
    refine ⟨by decide, hPcI, stfEvAg hRI .sp (by rw [← hEqI]; try rfl),
      stfEvAg hRI .s7 (by rw [← hEqI]; try rfl), stfEvAg hRI .a0 (by rw [← hEqI]; try rfl),
      stfEvAg hRI .a6 (by rw [← hEqI]; try rfl), stfEvAg hRI .s0 (by rw [← hEqI]; try rfl),
      (stfEvAg hRI .s1 (v := 0#32 + srcBase) (by rw [← hEqI]; try rfl)).trans
        (by rw [BitVec.zero_add, show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]),
      stfEvAg hRI .s2 (by rw [← hEqI]; try rfl), ?_⟩
    rw [hDI]; simpa only [Nat.not_lt_zero, ↓reduceIte] using hMem
  obtain ⟨kL, stL, hBL, hLL, _, hPcL, hSpL, hS7L, _, _, _, _, _, hML⟩ :=
    boot0Steps_loop_bdd 8 Inv hStep 8 0 stI (by decide) hInv0
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hPcL
  rw [wordRegionV2_congr dstBase 8 _ (stfBytesWord sB) (fun j hj => by simp [hj])] at hML
  exact ⟨_, stL, hBI.trans hBL, hLL.trans hLI, hPcL, hSpL, hS7L, hML⟩

/-! ## 3. Prologue + High-Bit Check + `memset` + Unpack (`0x6001_1c42..0x6001_1cf6`) -/

private theorem stf_prologue_to_mont (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (spBase sret pSig ra : BitVec 32)
    (stackW : Nat → BitVec 32) (sigBytes : Nat → UInt8)
    (hPc : st.mach.pc = pc64 0x6001_1c42#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 672#32)
    (hA0 : st.mach.data.regs.get .a0 = sret) (hA1 : st.mach.data.regs.get .a1 = pSig)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpV : (CryptoRegionV2.word spBase 168 stackW).Valid)
    (hSpFit : spBase.toNat + 672 < 2 ^ 32)
    (hSigAl : pSig.toNat % 4 = 0) (hSigFit : pSig.toNat + 64 < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 168 stackW).asSep ⋆
      (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆ frame) :
    let rf0 := st.mach.data.regs
    let mulSp := spBase + 96#32
    let sB : Nat → UInt8 := fun i => sigBytes (32 + i)
    let wSaved : Nat → BitVec 32 := fun i => match i with
      | 0 => rf0.X27 | 1 => rf0.X26 | 2 => rf0.X25 | 3 => rf0.X24 | 4 => rf0.X23 | 5 => rf0.X22
      | 6 => rf0.X21 | 7 => rf0.X20 | 8 => rf0.X19 | 9 => rf0.X18 | 10 => rf0.X9 | 11 => rf0.X8
      | _ => ra
    ∃ (k : Nat) (st54 : MmioState 32) (cal24 w54 w99 wSub : Nat → BitVec 32),
      Boot0Steps env k st st54 ∧ st54.mmioLog = st.mmioLog ∧
      st54.mach.pc = pc64 0x6001_1cf6#32 ∧ st54.mach.data.regs.get .sp = mulSp ∧
      st54.mach.data.regs.get .s7 = mulSp + 456#32 ∧
      w54 0 = pSig + 32#32 ∧ w54 1 = pSig ∧
      w54 77 = (if (sB 31).toNat < 128 then 1#32 else 0#32) ∧ w54 78 = sret ∧
      (∀ i < 8, w54 (90 + i) = stfBytesWord sB i) ∧
      (st54.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 24 cal24).asSep ⋆
        (CryptoRegionV2.word mulSp 99 w54).asSep ⋆
        (CryptoRegionV2.word (mulSp + 396#32) 15 w99).asSep ⋆
        (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆
        (CryptoRegionV2.word (mulSp + 488#32) 9 wSub).asSep ⋆
        (CryptoRegionV2.word (mulSp + 524#32) 13 wSaved).asSep ⋆
        (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆ frame) := by
  intro rf0 mulSp sB wSaved
  have hMulSpN : mulSp.toNat = spBase.toNat + 96 := by
    dsimp only [mulSp]
    rw [BitVec.toNat_add, show (96#32 : BitVec 32).toNat = 96 from rfl,
        Nat.mod_eq_of_lt (by omega : spBase.toNat + 96 < 2 ^ 32)]
  have hMulSpAl : mulSp.toNat % 4 = 0 := by have := hSpV.1; rw [hMulSpN]; omega
  have hV144 : (CryptoRegionV2.word mulSp 144 (fun i => stackW (24 + i))).Valid :=
    wVal_sub hSpV (off := 24) (m := 144) (by decide)
  have hMem1 : st.mach.data.dmem =⋆
      (CryptoRegionV2.word mulSp 144 (fun i => stackW (24 + i))).asSep ⋆
      ((CryptoRegionV2.word spBase 24 stackW).asSep ⋆
       (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆ frame) := by
    rw [wordRegionV2_split_at spBase 24 144 stackW (by decide)] at hMem
    exact sep_ac_stf (by ac_rfl) hMem
  let m0 : CryptoMemV2 :=
    ⟨.word mulSp 144 (fun i => stackW (24 + i)), .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 rf0
    [(.sp, .ptr 0 mulSp 576#32), (.a0, .val sret), (.a1, .val pSig), (.ra, .val ra)]
  have hAg0 : r0.agrees m0 rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp.trans (by dsimp only [RVal.eval, mulSp]; rw [BitVec.add_assoc]; rfl), rfl⟩
    · exact ⟨by simp, hA0, trivial⟩
    · exact ⟨by simp, hA1, trivial⟩
    · exact ⟨by simp, hRa, trivial⟩
  let wP : Nat → BitVec 32 := fun i =>
    if i == 0 then pSig + 32#32 else if i == 1 then pSig else if i == 78 then sret
    else if i == 131 then rf0.X27 else if i == 132 then rf0.X26 else if i == 133 then rf0.X25
    else if i == 134 then rf0.X24 else if i == 135 then rf0.X23 else if i == 136 then rf0.X22
    else if i == 137 then rf0.X21 else if i == 138 then rf0.X20 else if i == 139 then rf0.X19
    else if i == 140 then rf0.X18 else if i == 141 then rf0.X9 else if i == 142 then rf0.X8
    else if i == 143 then ra else stackW (24 + i)
  let m1 : CryptoMemV2 := ⟨.word mulSp 144 wP, .empty, .empty, .empty, .empty, .empty⟩
  have hRunP : (cryptoSymTraceV2 tr_stf_pro ⟨0x6001_1c42#32, r0, m0⟩).map
      (fun s => (s.pc, (s.regs.get .sp).eval, (s.regs.get .a0).eval, (s.regs.get .a1).eval,
                 (s.regs.get .a2).eval, (s.regs.get .ra).eval, (s.regs.get .s0).eval,
                 (s.regs.get .s7).eval, s.mem)) =
      some (PC_MEMCPY, mulSp + 0#32, mulSp + ((0#32 + 456#32) + 0#32), pSig + 32#32, 32#32,
            0x6001_1c9c#32, 32#32, mulSp + (0#32 + 456#32), m1) := rfl
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hM1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_stf_pro chk_stf_pro ⟨0x6001_1c42#32, r0, m0⟩ _ st _ _
      ⟨hPc, hAg0, cryptoMemV2_mk1_matches hV144 hMem1⟩ hRunP
  have hM1Eq : cs1.mem = m1 := congrArg (fun x => x.2.2.2.2.2.2.2.2) hCk1
  rw [hM1Eq] at hM1
  have hSep1 := (cryptoMemV2_mk1_unmatch hM1).2
  -- Split `word mulSp 144 wP` into `99 + 15 + 8 + 9 + 13` and `spBase 24` into `20 + 4`
  have hSp24 : (CryptoRegionV2.word spBase 24 stackW).asSep =
      (CryptoRegionV2.word spBase 20 stackW).asSep ⋆
      (CryptoRegionV2.word (spBase + 80#32) 4 (fun i => stackW (20 + i))).asSep := by
    rw [wordRegionV2_split_at spBase 20 4 stackW (by decide)]
  have hSigSp : (CryptoRegionV2.byte pSig 64 sigBytes).asSep =
      (CryptoRegionV2.byte pSig 32 sigBytes).asSep ⋆
      (CryptoRegionV2.word (pSig + 32#32) 8 (stfBytesWord sB)).asSep := by
    rw [byteRegionV2_split_at pSig 32 32 sigBytes (by decide),
        stfByteRegionV2_eq_wordRegionV2 (pSig + 32#32) 8 sB]
  have hFr144 : (CryptoRegionV2.word mulSp 144 wP).asSep =
      (CryptoRegionV2.word mulSp 99 wP).asSep ⋆
      (CryptoRegionV2.word (mulSp + 396#32) 15 (fun i => wP (99 + i))).asSep ⋆
      (CryptoRegionV2.word (mulSp + 456#32) 8 (fun i => wP (114 + i))).asSep ⋆
      (CryptoRegionV2.word (mulSp + 488#32) 9 (fun i => wP (122 + i))).asSep ⋆
      (CryptoRegionV2.word (mulSp + 524#32) 13 wSaved).asSep := by
    rw [wordRegionV2_split_at mulSp 99 45 wP (by decide),
        show BitVec.ofNat 32 (4 * 99) = 396#32 from rfl,
        wordRegionV2_split_at (mulSp + 396#32) 15 30 _ (by decide),
        show mulSp + 396#32 + BitVec.ofNat 32 (4 * 15) = mulSp + 456#32 by
          rw [BitVec.add_assoc]; rfl,
        wordRegionV2_split_at (mulSp + 456#32) 8 22 _ (by decide),
        show mulSp + 456#32 + BitVec.ofNat 32 (4 * 8) = mulSp + 488#32 by
          rw [BitVec.add_assoc]; rfl,
        wordRegionV2_split_at (mulSp + 488#32) 9 13 _ (by decide),
        show mulSp + 488#32 + BitVec.ofNat 32 (4 * 9) = mulSp + 524#32 by
          rw [BitVec.add_assoc]; rfl,
        wordRegionV2_congr (mulSp + 456#32) 8 _ (fun i => wP (114 + i))
          (fun i _ => by congr 1; omega),
        wordRegionV2_congr (mulSp + 488#32) 9 _ (fun i => wP (122 + i))
          (fun i _ => by congr 1; omega),
        wordRegionV2_congr (mulSp + 524#32) 13 _ wSaved (fun i hi => by
          dsimp only [wP, wSaved]
          match i, hi with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
          | 10, _ | 11, _ | 12, _ => rfl)]
    simp only [Std.ExtHashMap.sep_assoc]
  -- Call `memcpy(mulSp + 456, pSig + 32, 32)`
  have hSp1 : st1.mach.data.regs.get .sp = (spBase + 80#32) + 16#32 := by
    rw [(hAg1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1), BitVec.add_zero]
    dsimp only [mulSp]; rw [BitVec.add_assoc]; rfl
  have hMemMc : st1.mach.data.dmem =⋆
      (CryptoRegionV2.word (spBase + 80#32) 4 (fun i => stackW (20 + i))).asSep ⋆
      (CryptoRegionV2.word (mulSp + 456#32) 8 (fun i => wP (114 + i))).asSep ⋆
      (CryptoRegionV2.word (pSig + 32#32) 8 (stfBytesWord sB)).asSep ⋆
      ((CryptoRegionV2.word spBase 20 stackW).asSep ⋆
       (CryptoRegionV2.word mulSp 99 wP).asSep ⋆
       (CryptoRegionV2.word (mulSp + 396#32) 15 (fun i => wP (99 + i))).asSep ⋆
       (CryptoRegionV2.word (mulSp + 488#32) 9 (fun i => wP (122 + i))).asSep ⋆
       (CryptoRegionV2.word (mulSp + 524#32) 13 wSaved).asSep ⋆
       (CryptoRegionV2.byte pSig 32 sigBytes).asSep ⋆ frame) := by
    rw [hFr144, hSp24, hSigSp] at hSep1; exact sep_ac_stf (by ac_rfl) hSep1
  have hSp80Al : (spBase + 80#32).toNat % 4 = 0 ∧ (spBase + 80#32).toNat + 16 < 2 ^ 32 := by
    have := hSpV.1
    rw [BitVec.toNat_add, show (80#32 : BitVec 32).toNat = 80 from rfl,
        Nat.mod_eq_of_lt (by omega : spBase.toNat + 80 < 2 ^ 32)]
    omega
  have hM456Al : (mulSp + 456#32).toNat % 4 = 0 ∧ (mulSp + 456#32).toNat + 4 * 8 < 2 ^ 32 := by
    rw [BitVec.toNat_add, hMulSpN, show (456#32 : BitVec 32).toNat = 456 from rfl,
        Nat.mod_eq_of_lt (by omega : spBase.toNat + 96 + 456 < 2 ^ 32)]
    omega
  have hSig32Al : (pSig + 32#32).toNat % 4 = 0 ∧ (pSig + 32#32).toNat + 4 * 8 < 2 ^ 32 := by
    rw [BitVec.toNat_add, show (32#32 : BitVec 32).toNat = 32 from rfl,
        Nat.mod_eq_of_lt (by omega : pSig.toNat + 32 < 2 ^ 32)]
    omega
  obtain ⟨kMc, st2, sw4', hBMc, hLMc, hPc2, _, hSp2, hCal2, hMem2⟩ :=
    bao1xBoot0_memcpy_aligned_correct env st1 _ (spBase + 80#32) (mulSp + 456#32) (pSig + 32#32)
      0x6001_1c9c#32 8 (fun i => stackW (20 + i)) (fun i => wP (114 + i)) (stfBytesWord sB)
      (hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1))) hSp1
      (((hAg1 .a0).1.trans (congrArg (fun x => x.2.2.1) hCk1)).trans (by simp))
      ((hAg1 .a1).1.trans (congrArg (fun x => x.2.2.2.1) hCk1))
      ((hAg1 .a2).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk1))
      ((hAg1 .ra).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hCk1))
      (by decide) (by decide) hSp80Al.1 hSp80Al.2 hM456Al.1 hM456Al.2 hSig32Al.1 hSig32Al.2 hMemMc
  -- High-bit check `24..28` + `subtle_black_box_framed`
  have hS0_2 : st2.mach.data.regs.get .s0 = 32#32 :=
    (hCal2 .s0 (by simp [rvCalleeSaved])).trans
      ((hAg1 .s0).1.trans (congrArg (fun x => x.2.2.2.2.2.2.1) hCk1))
  have hS7_2 : st2.mach.data.regs.get .s7 = mulSp + 456#32 :=
    (hCal2 .s7 (by simp [rvCalleeSaved])).trans
      (((hAg1 .s7).1.trans (congrArg (fun x => x.2.2.2.2.2.2.2.1) hCk1)).trans (by simp))
  have hSp2' : st2.mach.data.regs.get .sp = mulSp := by
    rw [hSp2]; dsimp only [mulSp]; rw [BitVec.add_assoc]; rfl
  have hS456Byte : (CryptoRegionV2.word (mulSp + 456#32) 8 (stfBytesWord sB)).asSep =
      (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep := by
    rw [← stfByteRegionV2_eq_wordRegionV2 (mulSp + 456#32) 8 sB]
  have hVS456 : (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).Valid := by
    dsimp only [CryptoRegionV2.Valid]; omega
  let m2 : CryptoMemV2 := ⟨.byte (mulSp + 456#32) 32 sB, .empty, .empty, .empty, .empty, .empty⟩
  let r2 := mkCryptoRegsV2 st2.mach.data.regs [(.sp, .ptr 0 (mulSp + 456#32) (-456#32))]
  have hAg2 : r2.agrees m2 st2.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp at hp; subst hp
    exact ⟨by simp, hSp2'.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; simp), rfl⟩
  have hMem2b : st2.mach.data.dmem =⋆
      (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆
      ((CryptoRegionV2.word (spBase + 80#32) 4 sw4').asSep ⋆
       (CryptoRegionV2.word (pSig + 32#32) 8 (stfBytesWord sB)).asSep ⋆
       (CryptoRegionV2.word spBase 20 stackW).asSep ⋆
       (CryptoRegionV2.word mulSp 99 wP).asSep ⋆
       (CryptoRegionV2.word (mulSp + 396#32) 15 (fun i => wP (99 + i))).asSep ⋆
       (CryptoRegionV2.word (mulSp + 488#32) 9 (fun i => wP (122 + i))).asSep ⋆
       (CryptoRegionV2.word (mulSp + 524#32) 13 wSaved).asSep ⋆
       (CryptoRegionV2.byte pSig 32 sigBytes).asSep ⋆ frame) := by
    rw [hS456Byte] at hMem2; exact sep_ac_stf (by ac_rfl) hMem2
  obtain ⟨cs3, st3, hT3, hB3, hL3, hPc3, hR3, hM3⟩ := stfRunMcExact env tr_stf_hbit chk_stf_hbit
    hPc2 hAg2 (cryptoMemV2_mk1_matches hVS456 hMem2b) PC_SUBTLE_BLACK_BOX m2 rfl
  have hEq3 := Option.some.inj hT3
  have hHbVal : st3.mach.data.regs.get .a0 = if (sB 31).toNat < 128 then 1#32 else 0#32 :=
    (stfEvAg hR3 .a0 (by rw [← hEq3]; try rfl)).trans (highBit_lt128_eq (sB 31))
  have hSp3 : st3.mach.data.regs.get .sp = (spBase + 80#32) + 16#32 :=
    (stfEvAg hR3 .sp (v := (mulSp + 456#32) + (-456#32)) (by rw [← hEq3]; try rfl)).trans (by
      rw [BitVec.add_assoc]; simp [mulSp, BitVec.add_assoc])
  have hS0_3 : st3.mach.data.regs.get .s0 = 32#32 :=
    (stfEvAg hR3 .s0 (by rw [← hEq3]; try rfl)).trans hS0_2
  have hS7_3 : st3.mach.data.regs.get .s7 = mulSp + 456#32 :=
    (stfEvAg hR3 .s7 (by rw [← hEq3]; try rfl)).trans hS7_2
  have hMem3bb : st3.mach.data.dmem =⋆
      (CryptoRegionV2.byte (spBase + 80#32) 16 (stfWordBytes sw4')).asSep ⋆
      ((CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆
       (CryptoRegionV2.word (pSig + 32#32) 8 (stfBytesWord sB)).asSep ⋆
       (CryptoRegionV2.word spBase 20 stackW).asSep ⋆
       (CryptoRegionV2.word mulSp 99 wP).asSep ⋆
       (CryptoRegionV2.word (mulSp + 396#32) 15 (fun i => wP (99 + i))).asSep ⋆
       (CryptoRegionV2.word (mulSp + 488#32) 9 (fun i => wP (122 + i))).asSep ⋆
       (CryptoRegionV2.word (mulSp + 524#32) 13 wSaved).asSep ⋆
       (CryptoRegionV2.byte pSig 32 sigBytes).asSep ⋆ frame) := by
    have hS := (cryptoMemV2_mk1_unmatch hM3).2
    rw [stfWordRegionV2_eq_byteRegionV2 (spBase + 80#32) 4 sw4'] at hS
    exact sep_ac_stf (by ac_rfl) hS
  obtain ⟨st4, sb16', hB4, hL4, hPc4, hSp4, hA0_4, hCal4, hMem4⟩ :=
    subtle_black_box_framed env st3 _ (spBase + 80#32) (stfWordBytes sw4')
      (if (sB 31).toNat < 128 then 1#32 else 0#32) 0x6001_1cb0#32
      hPc3 hSp3 hHbVal (stfEvAg hR3 .ra (by rw [← hEq3]; try rfl)) (by decide)
      (by dsimp only [CryptoRegionV2.Valid]; omega) hMem3bb
  have hA0_4' : st4.mach.data.regs.get .a0 = if (sB 31).toNat < 128 then 1#32 else 0#32 := by
    rw [hA0_4]; split <;> rfl
  -- Store `highBitOk` to `w[77]` + setup `memset(mulSp + 360, 0, 32)` (`29..35`)
  have hSp4' : st4.mach.data.regs.get .sp = mulSp := by
    rw [hSp4]; dsimp only [mulSp]; rw [BitVec.add_assoc]; rfl
  have hV99 : (CryptoRegionV2.word mulSp 99 wP).Valid :=
    wVal_sub hSpV (off := 24) (m := 99) (by decide)
  let m4 : CryptoMemV2 := ⟨.word mulSp 99 wP, .empty, .empty, .empty, .empty, .empty⟩
  let wP2 : Nat → BitVec 32 := fun j =>
    if j == 77 then (if (sB 31).toNat < 128 then 1#32 else 0#32) else wP j
  let m5 : CryptoMemV2 := ⟨.word mulSp 99 wP2, .empty, .empty, .empty, .empty, .empty⟩
  let r4 := mkCryptoRegsV2 st4.mach.data.regs
    [(.sp, .ptr 0 mulSp 0#32), (.a0, .val (if (sB 31).toNat < 128 then 1#32 else 0#32))]
  have hAg4 : r4.agrees m4 st4.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, hSp4'.trans (BitVec.add_zero mulSp).symm, rfl⟩
    · exact ⟨by simp, hA0_4', trivial⟩
  have hMem4' : st4.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 wP).asSep ⋆
      ((CryptoRegionV2.byte (spBase + 80#32) 16 sb16').asSep ⋆
       (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆
       (CryptoRegionV2.word (pSig + 32#32) 8 (stfBytesWord sB)).asSep ⋆
       (CryptoRegionV2.word spBase 20 stackW).asSep ⋆
       (CryptoRegionV2.word (mulSp + 396#32) 15 (fun i => wP (99 + i))).asSep ⋆
       (CryptoRegionV2.word (mulSp + 488#32) 9 (fun i => wP (122 + i))).asSep ⋆
       (CryptoRegionV2.word (mulSp + 524#32) 13 wSaved).asSep ⋆
       (CryptoRegionV2.byte pSig 32 sigBytes).asSep ⋆ frame) :=
    sep_ac_stf (by ac_rfl) hMem4
  obtain ⟨cs5, st5, hT5, hB5, hL5, hPc5, hR5, hM5⟩ := stfRunMcExact env tr_stf_prems chk_stf_prems
    hPc4 hAg4 (cryptoMemV2_mk1_matches hV99 hMem4') PC_MEMSET m5 rfl
  have hEq5 := Option.some.inj hT5
  -- Split `word mulSp 99 wP2` into `90 + 8 + 1` and call `memset(mulSp + 360, 0, 32)`
  have hSplit99 : (CryptoRegionV2.word mulSp 99 wP2).asSep =
      (CryptoRegionV2.word mulSp 90 wP2).asSep ⋆
      (CryptoRegionV2.word (mulSp + 360#32) 8 (fun i => wP2 (90 + i))).asSep ⋆
      (CryptoRegionV2.word (mulSp + 392#32) 1 (fun i => wP2 (98 + i))).asSep := by
    rw [wordRegionV2_split_at mulSp 90 9 wP2 (by decide),
        wordRegionV2_split_at (mulSp + BitVec.ofNat 32 (4 * 90)) 8 1 _ (by decide),
        show BitVec.ofNat 32 (4 * 90) = 360#32 from rfl,
        show mulSp + 360#32 + BitVec.ofNat 32 (4 * 8) = mulSp + 392#32 by
          rw [BitVec.add_assoc]; rfl,
        wordRegionV2_congr (mulSp + 392#32) 1 _ (fun i => wP2 (98 + i))
          (fun i _ => by congr 1; omega)]
    ac_rfl
  have hMemMs : st5.mach.data.dmem =⋆
      (CryptoRegionV2.word (mulSp + 360#32) 8 (fun i => wP2 (90 + i))).asSep ⋆
      ((CryptoRegionV2.word mulSp 90 wP2).asSep ⋆
       (CryptoRegionV2.word (mulSp + 392#32) 1 (fun i => wP2 (98 + i))).asSep ⋆
       (CryptoRegionV2.byte (spBase + 80#32) 16 sb16').asSep ⋆
       (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆
       (CryptoRegionV2.word (pSig + 32#32) 8 (stfBytesWord sB)).asSep ⋆
       (CryptoRegionV2.word spBase 20 stackW).asSep ⋆
       (CryptoRegionV2.word (mulSp + 396#32) 15 (fun i => wP (99 + i))).asSep ⋆
       (CryptoRegionV2.word (mulSp + 488#32) 9 (fun i => wP (122 + i))).asSep ⋆
       (CryptoRegionV2.word (mulSp + 524#32) 13 wSaved).asSep ⋆
       (CryptoRegionV2.byte pSig 32 sigBytes).asSep ⋆ frame) := by
    have hS := (cryptoMemV2_mk1_unmatch hM5).2
    rw [hSplit99] at hS; exact sep_ac_stf (by ac_rfl) hS
  have hM360Al : (mulSp + 360#32).toNat % 4 = 0 ∧ (mulSp + 360#32).toNat + 4 * 8 < 2 ^ 32 := by
    rw [BitVec.toNat_add, hMulSpN, show (360#32 : BitVec 32).toNat = 360 from rfl,
        Nat.mod_eq_of_lt (by omega : spBase.toNat + 96 + 360 < 2 ^ 32)]
    omega
  obtain ⟨kMs, st6, hB6, hL6, hPc6, _, hSp6, hCal6, hMem6⟩ :=
    bao1xBoot0_memset_aligned_correct env st5 _ (mulSp + 360#32) 0#32 0x6001_1cc8#32 8
      (fun i => wP2 (90 + i)) hPc5
      ((stfEvAg hR5 .a0 (v := mulSp + (0#32 + 360#32)) (by rw [← hEq5]; try rfl)).trans (by simp))
      (stfEvAg hR5 .a1 (by rw [← hEq5]; try rfl))
      (stfEvAg hR5 .a2 (by rw [← hEq5]; try rfl))
      (stfEvAg hR5 .ra (by rw [← hEq5]; try rfl))
      (by decide) (by decide) hM360Al.1 hM360Al.2 hMemMs
  have hFill0 : ((0#32 : BitVec 32) &&& 255#32) * 0x01010101#32 = 0#32 := rfl
  rw [hFill0] at hMem6
  -- Run `8×4` byte-unpack loop `36..53`!
  have hSp6' : st6.mach.data.regs.get .sp = mulSp :=
    hSp6.trans ((stfEvAg hR5 .sp (v := mulSp + 0#32) (by rw [← hEq5]; try rfl)).trans
      (BitVec.add_zero _))
  have hS0_6 : st6.mach.data.regs.get .s0 = 32#32 :=
    (hCal6 .s0 (by simp [rvCalleeSaved])).trans
      ((stfEvAg hR5 .s0 (by rw [← hEq5]; try rfl)).trans
        ((hCal4 .s0 (by simp [rvCalleeSaved])).trans hS0_3))
  have hS2_6 : st6.mach.data.regs.get .s2 = mulSp + 360#32 :=
    (hCal6 .s2 (by simp [rvCalleeSaved])).trans
      ((stfEvAg hR5 .s2 (v := mulSp + (0#32 + 360#32)) (by rw [← hEq5]; try rfl)).trans (by simp))
  have hS7_6 : st6.mach.data.regs.get .s7 = mulSp + 456#32 :=
    (hCal6 .s7 (by simp [rvCalleeSaved])).trans
      ((stfEvAg hR5 .s7 (by rw [← hEq5]; try rfl)).trans
        ((hCal4 .s7 (by simp [rvCalleeSaved])).trans hS7_3))
  have hMemUpk : st6.mach.data.dmem =⋆
      (CryptoRegionV2.word (mulSp + 360#32) 8 (fun _ => 0#32)).asSep ⋆
      (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆
      ((CryptoRegionV2.word mulSp 90 wP2).asSep ⋆
       (CryptoRegionV2.word (mulSp + 392#32) 1 (fun i => wP2 (98 + i))).asSep ⋆
       (CryptoRegionV2.byte (spBase + 80#32) 16 sb16').asSep ⋆
       (CryptoRegionV2.word (pSig + 32#32) 8 (stfBytesWord sB)).asSep ⋆
       (CryptoRegionV2.word spBase 20 stackW).asSep ⋆
       (CryptoRegionV2.word (mulSp + 396#32) 15 (fun i => wP (99 + i))).asSep ⋆
       (CryptoRegionV2.word (mulSp + 488#32) 9 (fun i => wP (122 + i))).asSep ⋆
       (CryptoRegionV2.word (mulSp + 524#32) 13 wSaved).asSep ⋆
       (CryptoRegionV2.byte pSig 32 sigBytes).asSep ⋆ frame) :=
    sep_ac_stf (by ac_rfl) hMem6
  obtain ⟨kUpk, st7, hB7, hL7, hPc7, hSp7, hS7_7, hMem7⟩ :=
    stf_unpack_all env st6 _ (mulSp + 360#32) (mulSp + 456#32) mulSp sB
      ⟨hM360Al.1, by omega⟩ hVS456 hPc6 hSp6' hS0_6 hS2_6 hS7_6 hMemUpk
  -- Reassemble `cal24` (`20 + 4`) and `w54` (`90 + 8 + 1`) and `byte pSig 64 sigBytes`!
  obtain ⟨cal24, hGCal⟩ :=
    wGlue (b := spBase) (n1 := 20) (n2 := 4) stackW (stfBytesWord sb16') (by decide)
  let w54 : Nat → BitVec 32 := fun i =>
    if i < 90 then wP2 i else if i < 98 then stfBytesWord sB (i - 90) else wP2 i
  have hGW54 : (CryptoRegionV2.word mulSp 99 w54).asSep =
      (CryptoRegionV2.word mulSp 90 wP2).asSep ⋆
      (CryptoRegionV2.word (mulSp + 360#32) 8 (stfBytesWord sB)).asSep ⋆
      (CryptoRegionV2.word (mulSp + 392#32) 1 (fun i => wP2 (98 + i))).asSep := by
    rw [wordRegionV2_split_at mulSp 90 9 w54 (by decide),
        wordRegionV2_split_at (mulSp + BitVec.ofNat 32 (4 * 90)) 8 1 _ (by decide),
        show BitVec.ofNat 32 (4 * 90) = 360#32 from rfl,
        show mulSp + 360#32 + BitVec.ofNat 32 (4 * 8) = mulSp + 392#32 by
          rw [BitVec.add_assoc]; rfl,
        wordRegionV2_congr mulSp 90 w54 wP2 (fun i hi => by dsimp only [w54]; simp [hi]),
        wordRegionV2_congr (mulSp + 360#32) 8 _ (stfBytesWord sB) (fun i hi => by
          dsimp only [w54]; simp [show ¬(90 + i < 90) by omega, show 90 + i < 98 by omega]),
        wordRegionV2_congr (mulSp + 392#32) 1 _ (fun i => wP2 (98 + i)) (fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; rfl)]
    ac_rfl
  refine ⟨_, st7, cal24, w54, (fun i => wP (99 + i)), (fun i => wP (122 + i)),
    ((((hB1.trans hBMc).trans hB3).trans hB4).trans hB5).trans (hB6.trans hB7),
    by rw [hL7, hL6, hL5, hL4, hL3, hLMc, hL1], hPc7, hSp7, hS7_7,
    rfl, rfl, rfl, rfl, fun i hi => by dsimp only [w54]; simp [show ¬(90 + i < 90) by omega,
      show 90 + i < 98 by omega], ?_⟩
  rw [← hGCal, show BitVec.ofNat 32 (4 * 20) = 80#32 from rfl,
      ← stfByteRegionV2_eq_wordRegionV2 (spBase + 80#32) 4 sb16', hGW54, hSigSp]
  exact sep_ac_stf (by ac_rfl) hMem7

/-! ## 4. 32-Byte Constant-Time Equality Loop (`0x6001_2c2c..0x6001_2c60`) -/

private theorem stf_ct_a_rfl (rf : RegFile 32) (mulSp : BitVec 32)
    (redB sB : Nat → UInt8) (i : Nat) (hi : i < 32) :
    let mA : CryptoMemV2 :=
      ⟨.byte (mulSp + 360#32) 32 redB, .byte (mulSp + 456#32) 32 sB, .empty, .empty, .empty, .empty⟩
    let rA := mkCryptoRegsV2 rf
      [(.s0, .ptr 0 (mulSp + 360#32) (BitVec.ofNat 32 i)),
       (.s7, .ptr 1 (mulSp + 456#32) (BitVec.ofNat 32 i))]
    let d := (sB i).toBitVec.zeroExtend 32 ^^^ (redB i).toBitVec.zeroExtend 32
    let a0v := ((if (((d ||| (0#32 - d)) <<< 24).sshiftRight 24).slt 0#32
                 then 1#32 else 0#32) ^^^ 1#32)
    (cryptoSymTraceV2 tr_stf_ct_a ⟨0x6001_2c32#32, rA, mA⟩).map
      (fun cs => (cs.pc, (cs.regs.get .a0).eval, (cs.regs.get .ra).eval, (cs.regs.get .sp).eval,
                  (cs.regs.get .s0).eval, (cs.regs.get .s1).eval, (cs.regs.get .s2).eval,
                  (cs.regs.get .s7).eval, cs.mem)) =
      some (PC_SUBTLE_BLACK_BOX, a0v, 0x6001_2c56#32, rf.X2,
            (mulSp + 360#32) + BitVec.ofNat 32 i, rf.X9, rf.X18,
            (mulSp + 456#32) + BitVec.ofNat 32 i, mA) := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _
  | 30, _ | 31, _ => rfl
  | _ + 32, h => omega

private theorem stf_ct_eq_all (env : MmioEnv 32) (st0 : MmioState 32)
    (frame : Mem 32 → Prop) (spBase mulSp : BitVec 32)
    (sb16 sB redB : Nat → UInt8)
    (hSpEq : mulSp = spBase + 96#32)
    (hV16 : (CryptoRegionV2.byte (spBase + 80#32) 16 sb16).Valid)
    (hVRed : (CryptoRegionV2.byte (mulSp + 360#32) 32 redB).Valid)
    (hVS : (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).Valid)
    (hPc : st0.mach.pc = pc64 0x6001_2c2c#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hS0 : st0.mach.data.regs.get .s0 = mulSp + 360#32)
    (hS7 : st0.mach.data.regs.get .s7 = mulSp + 456#32)
    (hMem : st0.mach.data.dmem =⋆
      (CryptoRegionV2.byte (spBase + 80#32) 16 sb16).asSep ⋆
      (CryptoRegionV2.byte (mulSp + 360#32) 32 redB).asSep ⋆
      (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (sb16' : Nat → UInt8),
      Boot0Steps env k st0 st' ∧ st'.mmioLog = st0.mmioLog ∧
      st'.mach.pc = pc64 0x6001_2c60#32 ∧ st'.mach.data.regs.get .sp = mulSp ∧
      st'.mach.data.regs.get .s1 = (if bytesEqUpTo sB redB 32 then 1#32 else 0#32) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.byte (spBase + 80#32) 16 sb16').asSep ⋆
        (CryptoRegionV2.byte (mulSp + 360#32) 32 redB).asSep ⋆
        (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆ frame) := by
  let mEmp : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
  let rI := mkCryptoRegsV2 st0.mach.data.regs
    [(.sp, .val mulSp), (.s0, .val (mulSp + 360#32)), (.s7, .val (mulSp + 456#32))]
  have hAgI : rI.agrees mEmp st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by simp, hSp, trivial⟩
    · exact ⟨by simp, hS0, trivial⟩
    · exact ⟨by simp, hS7, trivial⟩
  obtain ⟨csI, stI, hTI, hBI, hLI, hPcI, hRI, hMI⟩ := stfRunMcExact env tr_stf_ct_i chk_stf_ct_i
    hPc hAgI (wEmpty_matches st0.mach.data.dmem) 0x6001_2c32#32 mEmp rfl
  have hEqI := Option.some.inj hTI
  have hDI : stI.mach.data.dmem = st0.mach.data.dmem := wEmpty_unmatch hMI
  have hSpBb : mulSp = (spBase + 80#32) + 16#32 := by rw [hSpEq, BitVec.add_assoc]; rfl
  have h392 : mulSp + 392#32 = (mulSp + 360#32) + 32#32 := by rw [BitVec.add_assoc]; rfl
  let Inv : Nat → MmioState 32 → Prop := fun n s =>
    n ≤ 32 ∧ s.mach.pc = pc64 (if n < 32 then 0x6001_2c32#32 else 0x6001_2c60#32) ∧
    s.mach.data.regs.get .sp = mulSp ∧
    s.mach.data.regs.get .s0 = (mulSp + 360#32) + BitVec.ofNat 32 n ∧
    s.mach.data.regs.get .s1 = (if bytesEqUpTo sB redB n then 1#32 else 0#32) ∧
    s.mach.data.regs.get .s2 = mulSp + 392#32 ∧
    s.mach.data.regs.get .s7 = (mulSp + 456#32) + BitVec.ofNat 32 n ∧
    ∃ sb : Nat → UInt8,
      (s.mach.data.dmem =⋆
        (CryptoRegionV2.byte (spBase + 80#32) 16 sb).asSep ⋆
        (CryptoRegionV2.byte (mulSp + 360#32) 32 redB).asSep ⋆
        (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆ frame)
  have hStep : ∀ i s, Inv i s → i < 32 →
      ∃ k s', Boot0Steps env k s s' ∧ s'.mmioLog = s.mmioLog ∧ Inv (i + 1) s' := by
    intro i s ⟨_, hp, hsp, hs0, hs1, hs2, hs7, sb, hm⟩ hi
    rw [ite_eq_left hi] at hp
    let mA : CryptoMemV2 :=
      ⟨.byte (mulSp + 360#32) 32 redB, .byte (mulSp + 456#32) 32 sB, .empty, .empty, .empty, .empty⟩
    let rA := mkCryptoRegsV2 s.mach.data.regs
      [(.s0, .ptr 0 (mulSp + 360#32) (BitVec.ofNat 32 i)),
       (.s7, .ptr 1 (mulSp + 456#32) (BitVec.ofNat 32 i))]
    have hAgA : rA.agrees mA s.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_
      rcases hp_ with rfl | rfl
      · exact ⟨by simp, hs0, rfl⟩
      · exact ⟨by simp, hs7, rfl⟩
    have hMA : mA.Matches ((CryptoRegionV2.byte (spBase + 80#32) 16 sb).asSep ⋆ frame)
        s.mach.data.dmem := cryptoMemV2_mk2_matches hVRed hVS (sep_ac_stf (by ac_rfl) hm)
    obtain ⟨csA, stA, hBA, hLA, ⟨hPcA, hRA, hMA'⟩, hCkA⟩ :=
      cryptoSymTraceV2_checkpoint env tr_stf_ct_a chk_stf_ct_a ⟨0x6001_2c32#32, rA, mA⟩ _ s _ _
        ⟨hp, hAgA, hMA⟩ (stf_ct_a_rfl s.mach.data.regs mulSp redB sB i hi)
    have hMAEq : csA.mem = mA := congrArg (fun x => x.2.2.2.2.2.2.2.2) hCkA
    rw [hMAEq] at hMA'
    have hA0A : stA.mach.data.regs.get .a0 = if sB i = redB i then 1#32 else 0#32 :=
      ((hRA .a0).1.trans (congrArg (fun x => x.2.1) hCkA)).trans (ct_eq_byte_eq (sB i) (redB i))
    have hRaA : stA.mach.data.regs.get .ra = 0x6001_2c56#32 :=
      (hRA .ra).1.trans (congrArg (fun x => x.2.2.1) hCkA)
    have hSpA : stA.mach.data.regs.get .sp = (spBase + 80#32) + 16#32 :=
      ((hRA .sp).1.trans (congrArg (fun x => x.2.2.2.1) hCkA)).trans (hsp.trans hSpBb)
    have hS0A : stA.mach.data.regs.get .s0 = (mulSp + 360#32) + BitVec.ofNat 32 i :=
      (hRA .s0).1.trans (congrArg (fun x => x.2.2.2.2.1) hCkA)
    have hS1A : stA.mach.data.regs.get .s1 = (if bytesEqUpTo sB redB i then 1#32 else 0#32) :=
      ((hRA .s1).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hCkA)).trans hs1
    have hS2A : stA.mach.data.regs.get .s2 = mulSp + 392#32 :=
      ((hRA .s2).1.trans (congrArg (fun x => x.2.2.2.2.2.2.1) hCkA)).trans hs2
    have hS7A : stA.mach.data.regs.get .s7 = (mulSp + 456#32) + BitVec.ofNat 32 i :=
      (hRA .s7).1.trans (congrArg (fun x => x.2.2.2.2.2.2.2.1) hCkA)
    obtain ⟨stB, sb', hBB, hLB, hPcB, hSpB, hA0B, hCalB, hMemB⟩ :=
      subtle_black_box_framed env stA
        ((CryptoRegionV2.byte (mulSp + 360#32) 32 redB).asSep ⋆
         (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆ frame)
        (spBase + 80#32) sb
        (if sB i = redB i then 1#32 else 0#32) 0x6001_2c56#32
        (hPcA.trans (congrArg pc64 (congrArg Prod.fst hCkA))) hSpA hA0A hRaA (by decide) hV16
        (sep_ac_stf (by ac_rfl) (cryptoMemV2_mk2_unmatch hMA').2.2)
    have hA0B' : stB.mach.data.regs.get .a0 = if sB i = redB i then 1#32 else 0#32 := by
      rw [hA0B]; split <;> rfl
    let rB := mkCryptoRegsV2 stB.mach.data.regs
      [(.a0, .val (if sB i = redB i then 1#32 else 0#32)),
       (.s0, .val ((mulSp + 360#32) + BitVec.ofNat 32 i)),
       (.s1, .val (if bytesEqUpTo sB redB i then 1#32 else 0#32)),
       (.s2, .val (mulSp + 392#32)),
       (.s7, .val ((mulSp + 456#32) + BitVec.ofNat 32 i)), (.sp, .val mulSp)]
    have hAgB : rB.agrees mEmp stB.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_
      rcases hp_ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by simp, hA0B', trivial⟩
      · exact ⟨by simp, (hCalB .s0 (by simp [rvCalleeSaved])).trans hS0A, trivial⟩
      · exact ⟨by simp, (hCalB .s1 (by simp [rvCalleeSaved])).trans hS1A, trivial⟩
      · exact ⟨by simp, (hCalB .s2 (by simp [rvCalleeSaved])).trans hS2A, trivial⟩
      · exact ⟨by simp, (hCalB .s7 (by simp [rvCalleeSaved])).trans hS7A, trivial⟩
      · exact ⟨by simp, hSpB.trans hSpBb.symm, trivial⟩
    obtain ⟨csC, stC, hTC, hBC, hLC, hPcC, hRC, hMC⟩ := stfRunMcExact env tr_stf_ct_b chk_stf_ct_b
      hPcB hAgB (wEmpty_matches stB.mach.data.dmem) 0x6001_2c5c#32 mEmp rfl
    have hEqC := Option.some.inj hTC
    have hDC : stC.mach.data.dmem = stB.mach.data.dmem := wEmpty_unmatch hMC
    have hi1 : BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 1) :=
      (BitVec.ofNat_add i 1).symm
    have hS0C : stC.mach.data.regs.get .s0 = (mulSp + 360#32) + BitVec.ofNat 32 (i + 1) := by
      rw [stfEvAg hRC .s0 (v := ((mulSp + 360#32) + BitVec.ofNat 32 i) + 1#32)
        (by rw [← hEqC]; rfl), BitVec.add_assoc, hi1]
    have hS2C : stC.mach.data.regs.get .s2 = mulSp + 392#32 :=
      stfEvAg hRC .s2 (v := mulSp + 392#32) (by rw [← hEqC]; rfl)
    obtain ⟨stD, hSD, hLD, hPcD, hRD, hDD⟩ := boot0Step_bne env hPcC dec_stf_1334 (by decide)
    have hPcDEq : stD.mach.pc = pc64 (if i + 1 < 32 then 0x6001_2c32#32 else 0x6001_2c60#32) := by
      rw [hPcD, hS0C, hS2C, h392]
      by_cases hlt : i + 1 < 32
      · have hNe :
            ((mulSp + 360#32) + BitVec.ofNat 32 (i + 1) != (mulSp + 360#32) + 32#32) = true := by
          apply bne_iff_ne.mpr; intro h
          have h1 : BitVec.ofNat 32 (i + 1) = 32#32 := by
            have := congrArg (· - (mulSp + 360#32)) h
            simpa [BitVec.add_comm, BitVec.add_sub_cancel] using this
          have h2 := congrArg BitVec.toNat h1
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
          have h32 : (32#32 : BitVec 32).toNat = 32 := rfl; omega
        rw [ite_eq_left hlt, hNe]; rfl
      · have hi31 : i + 1 = 32 := by omega
        rw [ite_eq_right hlt, hi31, show BitVec.ofNat 32 32 = 32#32 from rfl,
            bne_self_eq_false]; rfl
    have hS1C : stC.mach.data.regs.get .s1 =
        if bytesEqUpTo sB redB (i + 1) then 1#32 else 0#32 := by
      rw [stfEvAg hRC .s1
        (v := (if bytesEqUpTo sB redB i then 1#32 else 0#32) &&&
              (if sB i = redB i then 1#32 else 0#32)) (by rw [← hEqC]; rfl)]
      dsimp only [bytesEqUpTo]
      by_cases hb : bytesEqUpTo sB redB i = true <;> by_cases hCur : sB i = redB i <;>
        simp [hb, hCur]
    refine ⟨_, stD, ((hBA.trans hBB).trans hBC).trans (boot0Steps_one hSD),
      by rw [hLD, hLC, hLB, hLA], by omega, hPcDEq,
      by rw [hRD]; exact stfEvAg hRC .sp (v := mulSp) (by rw [← hEqC]; rfl),
      by rw [hRD]; exact hS0C, by rw [hRD]; exact hS1C, by rw [hRD]; exact hS2C,
      by rw [hRD, stfEvAg hRC .s7 (v := ((mulSp + 456#32) + BitVec.ofNat 32 i) + 1#32)
           (by rw [← hEqC]; rfl), BitVec.add_assoc, hi1],
      sb', by rw [hDD, hDC]; exact sep_ac_stf (by ac_rfl) hMemB⟩
  have hInv0 : Inv 0 stI := by
    refine ⟨by decide, hPcI, stfEvAg hRI .sp (v := mulSp) (by rw [← hEqI]; rfl),
      (stfEvAg hRI .s0 (v := mulSp + 360#32) (by rw [← hEqI]; rfl)).trans (by simp),
      (stfEvAg hRI .s1 (v := 0#32 + 1#32) (by rw [← hEqI]; rfl)).trans (by simp [bytesEqUpTo]),
      stfEvAg hRI .s2 (v := mulSp + 392#32) (by rw [← hEqI]; rfl),
      (stfEvAg hRI .s7 (v := mulSp + 456#32) (by rw [← hEqI]; rfl)).trans (by simp),
      sb16, by rw [hDI]; exact hMem⟩
  obtain ⟨kL, stL, hBL, hLL, _, hPcL, hSpL, _, hS1L, _, _, sb16', hML⟩ :=
    boot0Steps_loop_bdd 32 Inv hStep 32 0 stI (by decide) hInv0
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hPcL
  exact ⟨_, stL, sb16', hBI.trans hBL, hLL.trans hLI, hPcL, hSpL, hS1L, hML⟩

/-! ## 5. Epilogue (`0x6001_2cc4..0x6001_2cfe`), Final Check, & Canonical Branch (`Ok` / `Err`) -/

private theorem stf_epilogue (env : MmioEnv 32) (stE : MmioState 32)
    (frame : Mem 32 → Prop) (spBase sret pSig ra : BitVec 32)
    (cal20 c4 w90' w360' w392' w424' wSub wSaved : Nat → BitVec 32)
    (sB sretOut sigBytes : Nat → UInt8)
    (hSpAl : spBase.toNat % 4 = 0) (hSpFit : spBase.toNat + 672 < 2 ^ 32)
    (hRaAl : ra.toNat % 2 = 0) (hSavRa : wSaved 12 = ra)
    (hPcE : stE.mach.pc = pc64 0x6001_2cc4#32)
    (hSpE : stE.mach.data.regs.get .sp = spBase + 96#32)
    (hMemE : stE.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 20 cal20).asSep ⋆
      (CryptoRegionV2.word (spBase + 80#32) 4 c4).asSep ⋆
      (CryptoRegionV2.word (spBase + 96#32) 90 w90').asSep ⋆
      (CryptoRegionV2.word ((spBase + 96#32) + 360#32) 8 w360').asSep ⋆
      (CryptoRegionV2.word ((spBase + 96#32) + 392#32) 8 w392').asSep ⋆
      (CryptoRegionV2.word ((spBase + 96#32) + 424#32) 8 w424').asSep ⋆
      (CryptoRegionV2.byte ((spBase + 96#32) + 456#32) 32 sB).asSep ⋆
      (CryptoRegionV2.word ((spBase + 96#32) + 488#32) 9 wSub).asSep ⋆
      (CryptoRegionV2.word ((spBase + 96#32) + 524#32) 13 wSaved).asSep ⋆
      (CryptoRegionV2.byte sret 65 sretOut).asSep ⋆
      (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆ frame) :
    ∃ (kE : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32),
      Boot0Steps env kE stE st' ∧ st'.mmioLog = stE.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 672#32 ∧
      cal12OfRf st'.mach.data.regs = ⟨wSaved 11, wSaved 10, wSaved 9, wSaved 8, wSaved 7,
        wSaved 6, wSaved 5, wSaved 4, wSaved 3, wSaved 2, wSaved 1, wSaved 0⟩ ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 168 stackW').asSep ⋆
        (CryptoRegionV2.byte sret 65 sretOut).asSep ⋆
        (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆ frame) := by
  let mulSp := spBase + 96#32
  have hMulN : mulSp.toNat = spBase.toNat + 96 := by
    dsimp only [mulSp]
    rw [BitVec.toNat_add, show (96#32 : BitVec 32).toNat = 96 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hVSav : (CryptoRegionV2.word (mulSp + 524#32) 13 wSaved).Valid := by
    have h1 : (mulSp + 524#32).toNat = spBase.toNat + 620 := by
      rw [BitVec.toNat_add, hMulN, show (524#32 : BitVec 32).toNat = 524 from rfl,
          Nat.mod_eq_of_lt (by omega : spBase.toNat + 96 + 524 < 2 ^ 32)]
    exact ⟨by rw [h1]; omega, by rw [h1]; omega⟩
  let mE : CryptoMemV2 :=
    ⟨.word (mulSp + 524#32) 13 wSaved, .empty, .empty, .empty, .empty, .empty⟩
  let rE := mkCryptoRegsV2 stE.mach.data.regs [(.sp, .ptr 0 (mulSp + 524#32) (-524#32))]
  have hAgE : rE.agrees mE stE.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp at hp; subst hp
    exact ⟨by simp,
      hSpE.trans (by dsimp only [RVal.eval, mulSp]; rw [BitVec.add_assoc]; simp), rfl⟩
  let epFr : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 20 cal20).asSep ⋆
    (CryptoRegionV2.word (spBase + 80#32) 4 c4).asSep ⋆
    (CryptoRegionV2.word mulSp 90 w90').asSep ⋆
    (CryptoRegionV2.word (mulSp + 360#32) 8 w360').asSep ⋆
    (CryptoRegionV2.word (mulSp + 392#32) 8 w392').asSep ⋆
    (CryptoRegionV2.word (mulSp + 424#32) 8 w424').asSep ⋆
    (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆
    (CryptoRegionV2.word (mulSp + 488#32) 9 wSub).asSep ⋆
    (CryptoRegionV2.byte sret 65 sretOut).asSep ⋆
    (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆ frame
  obtain ⟨csE, stE1, hTE, hBE, hLE, hPcE1, hRE1, hME1⟩ := stfRunMcExact env tr_stf_epil
    chk_stf_epil hPcE hAgE
    (cryptoMemV2_mk1_matches (frame := epFr) hVSav
      (sep_ac_stf (by dsimp only [epFr, mulSp]; ac_rfl) hMemE))
    0x6001_2cfc#32 mE rfl
  have hEqE := Option.some.inj hTE
  have hRaE1 : stE1.mach.data.regs.get .ra = ra :=
    (stfEvAg hRE1 .ra (by rw [← hEqE]; try rfl)).trans hSavRa
  obtain ⟨stR, hSR, hLR, hPcR, hRR, hDR⟩ := boot0Step_ret env hPcE1 hRaE1 hRaAl dec_stf_ret
  obtain ⟨g1, hg1⟩ := wGlue (b := spBase) (n1 := 20) (n2 := 4) cal20 c4 (by decide)
  obtain ⟨g2, hg2⟩ := wGlue (b := spBase) (n1 := 24) (n2 := 90) g1 w90' (by decide)
  obtain ⟨g3, hg3⟩ := wGlue (b := spBase) (n1 := 114) (n2 := 8) g2 w360' (by decide)
  obtain ⟨g4, hg4⟩ := wGlue (b := spBase) (n1 := 122) (n2 := 8) g3 w392' (by decide)
  obtain ⟨g5, hg5⟩ := wGlue (b := spBase) (n1 := 130) (n2 := 8) g4 w424' (by decide)
  obtain ⟨g6, hg6⟩ := wGlue (b := spBase) (n1 := 138) (n2 := 8) g5 (stfBytesWord sB) (by decide)
  obtain ⟨g7, hg7⟩ := wGlue (b := spBase) (n1 := 146) (n2 := 9) g6 wSub (by decide)
  obtain ⟨g8, hg8⟩ := wGlue (b := spBase) (n1 := 155) (n2 := 13) g7 wSaved (by decide)
  refine ⟨_, stR, g8, hBE.trans (boot0Steps_one hSR), hLR.trans hLE, hPcR, ?_, ?_, ?_⟩
  · rw [hRR]
    exact (stfEvAg hRE1 .sp (v := (mulSp + 524#32) + ((-524#32) + 576#32))
      (by rw [← hEqE]; try rfl)).trans
      (by dsimp only [mulSp]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl)
  · rw [hRR]; exact stfC12Ag hRE1 (by rw [← hEqE]; try rfl)
  · rw [hDR]; have hS := (cryptoMemV2_mk1_unmatch hME1).2
    rw [← hg8, ← hg7, ← hg6, ← hg5, ← hg4, ← hg3, ← hg2, ← hg1]
    rw [show spBase + BitVec.ofNat 32 (4 * 20) = spBase + 80#32 from rfl,
        show spBase + BitVec.ofNat 32 (4 * 24) = mulSp from rfl,
        show spBase + BitVec.ofNat 32 (4 * 114) = mulSp + 360#32 by
          dsimp only [mulSp]; rw [BitVec.add_assoc]; rfl,
        show spBase + BitVec.ofNat 32 (4 * 122) = mulSp + 392#32 by
          dsimp only [mulSp]; rw [BitVec.add_assoc]; rfl,
        show spBase + BitVec.ofNat 32 (4 * 130) = mulSp + 424#32 by
          dsimp only [mulSp]; rw [BitVec.add_assoc]; rfl,
        show spBase + BitVec.ofNat 32 (4 * 138) = mulSp + 456#32 by
          dsimp only [mulSp]; rw [BitVec.add_assoc]; rfl,
        show spBase + BitVec.ofNat 32 (4 * 146) = mulSp + 488#32 by
          dsimp only [mulSp]; rw [BitVec.add_assoc]; rfl,
        show spBase + BitVec.ofNat 32 (4 * 155) = mulSp + 524#32 by
          dsimp only [mulSp]; rw [BitVec.add_assoc]; rfl,
        ← stfByteRegionV2_eq_wordRegionV2 (mulSp + 456#32) 8 sB]
    exact sep_ac_stf (by dsimp only [epFr, mulSp]; ac_rfl) hS

private theorem stf_ok_branch (env : MmioEnv 32) (stJ : MmioState 32)
    (frame : Mem 32 → Prop) (spBase sret pSig ra : BitVec 32)
    (cal20 w90 w98 w99 wSub wSaved : Nat → BitVec 32)
    (sb16_2 redB sB sretInit sigBytes : Nat → UInt8)
    (hPcJOk : stJ.mach.pc = pc64 0x6001_2c8c#32)
    (hSpJ : stJ.mach.data.regs.get .sp = spBase + 96#32)
    (hS0J : stJ.mach.data.regs.get .s0 = sret)
    (hW0 : w90 0 = pSig + 32#32) (hW1 : w90 1 = pSig)
    (hSpAl : spBase.toNat % 4 = 0) (hSpFit : spBase.toNat + 672 < 2 ^ 32)
    (hSretAl : sret.toNat % 4 = 0) (hSretFit : sret.toNat + 65 < 2 ^ 32)
    (hSigAl : pSig.toNat % 4 = 0) (hSigFit : pSig.toNat + 64 < 2 ^ 32)
    (hRaAl : ra.toNat % 2 = 0) (hSavRa : wSaved 12 = ra)
    (hMemJ : stJ.mach.data.dmem =⋆
      (CryptoRegionV2.word (spBase + 96#32) 90 w90).asSep ⋆
      ((CryptoRegionV2.byte (spBase + 80#32) 16 sb16_2).asSep ⋆
       ((CryptoRegionV2.word spBase 20 cal20).asSep ⋆
        (CryptoRegionV2.byte ((spBase + 96#32) + 360#32) 32 redB).asSep ⋆
        (CryptoRegionV2.word ((spBase + 96#32) + 392#32) 1 w98).asSep ⋆
        (CryptoRegionV2.word ((spBase + 96#32) + 396#32) 15 w99).asSep ⋆
        (CryptoRegionV2.byte ((spBase + 96#32) + 456#32) 32 sB).asSep ⋆
        (CryptoRegionV2.word ((spBase + 96#32) + 488#32) 9 wSub).asSep ⋆
        (CryptoRegionV2.word ((spBase + 96#32) + 524#32) 13 wSaved).asSep ⋆
        (CryptoRegionV2.byte sret 65 sretInit).asSep ⋆
        (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆ frame))) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32) (sretOut : Nat → UInt8),
      Boot0Steps env k stJ st' ∧ st'.mmioLog = stJ.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 672#32 ∧
      cal12OfRf st'.mach.data.regs = ⟨wSaved 11, wSaved 10, wSaved 9, wSaved 8, wSaved 7,
        wSaved 6, wSaved 5, wSaved 4, wSaved 3, wSaved 2, wSaved 1, wSaved 0⟩ ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 168 stackW').asSep ⋆
        (CryptoRegionV2.byte sret 65 sretOut).asSep ⋆
        (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆ frame) ∧
      sretOut 0 = 0 ∧ (∀ i < 64, sretOut (i + 1) = sigBytes i) := by
  let mulSp := spBase + 96#32
  have hMulN : mulSp.toNat = spBase.toNat + 96 := by
    dsimp only [mulSp]
    rw [BitVec.toNat_add, show (96#32 : BitVec 32).toNat = 96 from rfl,
        Nat.mod_eq_of_lt (by omega : spBase.toNat + 96 < 2 ^ 32)]
  have hSpBb : mulSp = (spBase + 80#32) + 16#32 := by dsimp only [mulSp]; rw [BitVec.add_assoc]; rfl
  have hV90 : (CryptoRegionV2.word mulSp 90 w90).Valid :=
    ⟨by rw [hMulN]; omega, by rw [hMulN]; omega⟩
  have hVSret : (CryptoRegionV2.byte sret 65 sretInit).Valid := by
    dsimp only [CryptoRegionV2.Valid]; omega
  let mEmp : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
  let m90 : CryptoMemV2 := ⟨.word mulSp 90 w90, .empty, .empty, .empty, .empty, .empty⟩
  have hSplit99 : (CryptoRegionV2.word (mulSp + 396#32) 15 w99).asSep =
      (CryptoRegionV2.word (mulSp + 396#32) 7 w99).asSep ⋆
      (CryptoRegionV2.word (mulSp + 424#32) 8 (fun i => w99 (7 + i))).asSep := by
    rw [wordRegionV2_split_at (mulSp + 396#32) 7 8 w99 (by decide),
        show mulSp + 396#32 + BitVec.ofNat 32 (4 * 7) = mulSp + 424#32 by
          rw [BitVec.add_assoc]; rfl]
  obtain ⟨w392_0, hGW392⟩ :=
    wGlue (b := mulSp + 392#32) (n1 := 1) (n2 := 7) w98 w99 (by decide)
  rw [show (mulSp + 392#32) + BitVec.ofNat 32 (4 * 1) = mulSp + 396#32 by
        rw [BitVec.add_assoc]; rfl] at hGW392
  have hSigSplit : (CryptoRegionV2.byte pSig 64 sigBytes).asSep =
      (CryptoRegionV2.word pSig 8 (stfBytesWord sigBytes)).asSep ⋆
      (CryptoRegionV2.word (pSig + 32#32) 8 (fun i => stfBytesWord sigBytes (8 + i))).asSep := by
    rw [stfByteRegionV2_eq_wordRegionV2 pSig 16 sigBytes,
        wordRegionV2_split_at pSig 8 8 (stfBytesWord sigBytes) (by decide)]
  have hSp80Al : (spBase + 80#32).toNat % 4 = 0 ∧ (spBase + 80#32).toNat + 16 < 2 ^ 32 := by
    rw [BitVec.toNat_add, show (80#32 : BitVec 32).toNat = 80 from rfl,
        Nat.mod_eq_of_lt (by omega : spBase.toNat + 80 < 2 ^ 32)]
    omega
  have hM360Al : (mulSp + 360#32).toNat % 4 = 0 ∧ (mulSp + 360#32).toNat + 4 * 8 < 2 ^ 32 := by
    rw [BitVec.toNat_add, hMulN, show (360#32 : BitVec 32).toNat = 360 from rfl,
        Nat.mod_eq_of_lt (by omega : spBase.toNat + 96 + 360 < 2 ^ 32)]
    omega
  have hM392Al : (mulSp + 392#32).toNat % 4 = 0 ∧ (mulSp + 392#32).toNat + 4 * 8 < 2 ^ 32 := by
    rw [BitVec.toNat_add, hMulN, show (392#32 : BitVec 32).toNat = 392 from rfl,
        Nat.mod_eq_of_lt (by omega : spBase.toNat + 96 + 392 < 2 ^ 32)]
    omega
  have hSig32Al : (pSig + 32#32).toNat % 4 = 0 ∧ (pSig + 32#32).toNat + 4 * 8 < 2 ^ 32 := by
    rw [BitVec.toNat_add, show (32#32 : BitVec 32).toNat = 32 from rfl,
        Nat.mod_eq_of_lt (by omega : pSig.toNat + 32 < 2 ^ 32)]
    omega
  -- ok1: `memcpy(mulSp + 392, pSig + 32, 32)`
  let rO1 := mkCryptoRegsV2 stJ.mach.data.regs [(.sp, .ptr 0 mulSp 0#32)]
  have hAgO1 : rO1.agrees m90 stJ.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp at hp; subst hp
    exact ⟨by simp, hSpJ.trans (BitVec.add_zero mulSp).symm, rfl⟩
  obtain ⟨csO1, stO1, hTO1, hBO1, hLO1, hPcO1, hRO1, hMO1⟩ :=
    stfRunMcExact env tr_stf_ok1 chk_stf_ok1 hPcJOk hAgO1
      (cryptoMemV2_mk1_matches hV90 hMemJ) PC_MEMCPY m90 rfl
  have hEqO1 := Option.some.inj hTO1
  have hMemO1 : stO1.mach.data.dmem =⋆
      (CryptoRegionV2.word (spBase + 80#32) 4 (stfBytesWord sb16_2)).asSep ⋆
      (CryptoRegionV2.word (mulSp + 392#32) 8 w392_0).asSep ⋆
      (CryptoRegionV2.word (pSig + 32#32) 8 (fun i => stfBytesWord sigBytes (8 + i))).asSep ⋆
      ((CryptoRegionV2.word spBase 20 cal20).asSep ⋆
       (CryptoRegionV2.word mulSp 90 w90).asSep ⋆
       (CryptoRegionV2.word (mulSp + 360#32) 8 (stfBytesWord redB)).asSep ⋆
       (CryptoRegionV2.word (mulSp + 424#32) 8 (fun i => w99 (7 + i))).asSep ⋆
       (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆
       (CryptoRegionV2.word (mulSp + 488#32) 9 wSub).asSep ⋆
       (CryptoRegionV2.word (mulSp + 524#32) 13 wSaved).asSep ⋆
       (CryptoRegionV2.byte sret 65 sretInit).asSep ⋆
       (CryptoRegionV2.word pSig 8 (stfBytesWord sigBytes)).asSep ⋆ frame) := by
    have hS := (cryptoMemV2_mk1_unmatch hMO1).2
    rw [stfByteRegionV2_eq_wordRegionV2 (spBase + 80#32) 4 sb16_2,
        stfByteRegionV2_eq_wordRegionV2 (mulSp + 360#32) 8 redB, hSplit99, hSigSplit] at hS
    rw [← hGW392]; exact sep_ac_stf (by dsimp only [mulSp]; ac_rfl) hS
  obtain ⟨kMc1, stM1, c4_1, hBMc1, hLMc1, hPcM1, _, hSpM1, hCalM1, hMemM1⟩ :=
    bao1xBoot0_memcpy_aligned_correct env stO1 _ (spBase + 80#32) (mulSp + 392#32) (pSig + 32#32)
      0x6001_2c9c#32 8 (stfBytesWord sb16_2) w392_0 (fun i => stfBytesWord sigBytes (8 + i)) hPcO1
      ((stfEvAg hRO1 .sp (v := mulSp + 0#32) (by rw [← hEqO1]; rfl)).trans
        ((BitVec.add_zero mulSp).trans hSpBb))
      ((stfEvAg hRO1 .a0 (v := mulSp + (0#32 + 392#32)) (by rw [← hEqO1]; rfl)).trans (by simp))
      ((stfEvAg hRO1 .a1 (by rw [← hEqO1]; try rfl)).trans hW0)
      (stfEvAg hRO1 .a2 (by rw [← hEqO1]; try rfl))
      (stfEvAg hRO1 .ra (by rw [← hEqO1]; try rfl))
      (by decide) (by decide) hSp80Al.1 hSp80Al.2 hM392Al.1 hM392Al.2 hSig32Al.1 hSig32Al.2 hMemO1
  have hS0M1 : stM1.mach.data.regs.get .s0 = sret :=
    (hCalM1 .s0 (by simp [rvCalleeSaved])).trans
      ((stfEvAg hRO1 .s0 (by rw [← hEqO1]; try rfl)).trans hS0J)
  -- ok2: `memcpy(mulSp + 360, pSig, 32)`
  let rO2 := mkCryptoRegsV2 stM1.mach.data.regs [(.sp, .ptr 0 mulSp 0#32)]
  have hAgO2 : rO2.agrees m90 stM1.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp at hp; subst hp
    exact ⟨by simp, (hSpM1.trans hSpBb.symm).trans (BitVec.add_zero mulSp).symm, rfl⟩
  let frO2 : Mem 32 → Prop :=
    (CryptoRegionV2.word (spBase + 80#32) 4 c4_1).asSep ⋆
    (CryptoRegionV2.word (mulSp + 360#32) 8 (stfBytesWord redB)).asSep ⋆
    (CryptoRegionV2.word pSig 8 (stfBytesWord sigBytes)).asSep ⋆
    (CryptoRegionV2.word (mulSp + 392#32) 8 (fun i => stfBytesWord sigBytes (8 + i))).asSep ⋆
    (CryptoRegionV2.word (pSig + 32#32) 8 (fun i => stfBytesWord sigBytes (8 + i))).asSep ⋆
    (CryptoRegionV2.word spBase 20 cal20).asSep ⋆
    (CryptoRegionV2.word (mulSp + 424#32) 8 (fun i => w99 (7 + i))).asSep ⋆
    (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆
    (CryptoRegionV2.word (mulSp + 488#32) 9 wSub).asSep ⋆
    (CryptoRegionV2.word (mulSp + 524#32) 13 wSaved).asSep ⋆
    (CryptoRegionV2.byte sret 65 sretInit).asSep ⋆ frame
  obtain ⟨csO2, stO2, hTO2, hBO2, hLO2, hPcO2, hRO2, hMO2⟩ :=
    stfRunMcExact env tr_stf_ok2 chk_stf_ok2 hPcM1 hAgO2
      (cryptoMemV2_mk1_matches (frame := frO2) hV90
        (sep_ac_stf (by dsimp only [frO2]; ac_rfl) hMemM1))
      PC_MEMCPY m90 rfl
  have hEqO2 := Option.some.inj hTO2
  have hMemO2 : stO2.mach.data.dmem =⋆
      (CryptoRegionV2.word (spBase + 80#32) 4 c4_1).asSep ⋆
      (CryptoRegionV2.word (mulSp + 360#32) 8 (stfBytesWord redB)).asSep ⋆
      (CryptoRegionV2.word pSig 8 (stfBytesWord sigBytes)).asSep ⋆
      ((CryptoRegionV2.word mulSp 90 w90).asSep ⋆
       (CryptoRegionV2.word (mulSp + 392#32) 8 (fun i => stfBytesWord sigBytes (8 + i))).asSep ⋆
       (CryptoRegionV2.word (pSig + 32#32) 8 (fun i => stfBytesWord sigBytes (8 + i))).asSep ⋆
       (CryptoRegionV2.word spBase 20 cal20).asSep ⋆
       (CryptoRegionV2.word (mulSp + 424#32) 8 (fun i => w99 (7 + i))).asSep ⋆
       (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆
       (CryptoRegionV2.word (mulSp + 488#32) 9 wSub).asSep ⋆
       (CryptoRegionV2.word (mulSp + 524#32) 13 wSaved).asSep ⋆
       (CryptoRegionV2.byte sret 65 sretInit).asSep ⋆ frame) :=
    sep_ac_stf (by dsimp only [frO2]; ac_rfl) (cryptoMemV2_mk1_unmatch hMO2).2
  obtain ⟨kMc2, stM2, c4_2, hBMc2, hLMc2, hPcM2, _, hSpM2, hCalM2, hMemM2⟩ :=
    bao1xBoot0_memcpy_aligned_correct env stO2 _ (spBase + 80#32) (mulSp + 360#32) pSig
      0x6001_2cac#32 8 c4_1 (stfBytesWord redB) (stfBytesWord sigBytes) hPcO2
      ((stfEvAg hRO2 .sp (v := mulSp + 0#32) (by rw [← hEqO2]; rfl)).trans
        ((BitVec.add_zero mulSp).trans hSpBb))
      ((stfEvAg hRO2 .a0 (v := mulSp + (0#32 + 360#32)) (by rw [← hEqO2]; rfl)).trans (by simp))
      ((stfEvAg hRO2 .a1 (by rw [← hEqO2]; try rfl)).trans hW1)
      (stfEvAg hRO2 .a2 (by rw [← hEqO2]; try rfl))
      (stfEvAg hRO2 .ra (by rw [← hEqO2]; try rfl))
      (by decide) (by decide) hSp80Al.1 hSp80Al.2 hM360Al.1 hM360Al.2 hSigAl (by omega) hMemO2
  have hS0M2 : stM2.mach.data.regs.get .s0 = sret :=
    (hCalM2 .s0 (by simp [rvCalleeSaved])).trans
      ((stfEvAg hRO2 .s0 (by rw [← hEqO2]; try rfl)).trans hS0M1)
  -- ok3: `memcpy(sret + 1, mulSp + 360, 64)` via `bao1xBoot0_memcpy_unaligned_64_to1`!
  let rO3 := mkCryptoRegsV2 stM2.mach.data.regs [(.sp, .val mulSp), (.s0, .val sret)]
  have hAgO3 : rO3.agrees mEmp stM2.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, hSpM2.trans hSpBb.symm, trivial⟩
    · exact ⟨by simp, hS0M2, trivial⟩
  obtain ⟨csO3, stO3, hTO3, hBO3, hLO3, hPcO3, hRO3, hMO3⟩ :=
    stfRunMcExact env tr_stf_ok3 chk_stf_ok3 hPcM2 hAgO3 (wEmpty_matches stM2.mach.data.dmem)
      PC_MEMCPY mEmp rfl
  have hEqO3 := Option.some.inj hTO3; have hDO3 := wEmpty_unmatch hMO3
  have hMrg16 : (CryptoRegionV2.word (mulSp + 360#32) 16 (stfBytesWord sigBytes)).asSep =
      (CryptoRegionV2.word (mulSp + 360#32) 8 (stfBytesWord sigBytes)).asSep ⋆
      (CryptoRegionV2.word (mulSp + 392#32) 8 (fun i => stfBytesWord sigBytes (8 + i))).asSep := by
    rw [wordRegionV2_split_at (mulSp + 360#32) 8 8 (stfBytesWord sigBytes) (by decide),
        show mulSp + 360#32 + BitVec.ofNat 32 (4 * 8) = mulSp + 392#32 by
          rw [BitVec.add_assoc]; rfl]
  have hMemO3 : stO3.mach.data.dmem =⋆
      (CryptoRegionV2.word (spBase + 80#32) 4 c4_2).asSep ⋆
      (CryptoRegionV2.byte sret 65 sretInit).asSep ⋆
      (CryptoRegionV2.word (mulSp + 360#32) 16 (stfBytesWord sigBytes)).asSep ⋆
      ((CryptoRegionV2.word spBase 20 cal20).asSep ⋆
       (CryptoRegionV2.word mulSp 90 w90).asSep ⋆
       (CryptoRegionV2.word (mulSp + 424#32) 8 (fun i => w99 (7 + i))).asSep ⋆
       (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆
       (CryptoRegionV2.word (mulSp + 488#32) 9 wSub).asSep ⋆
       (CryptoRegionV2.word (mulSp + 524#32) 13 wSaved).asSep ⋆
       (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆ frame) := by
    rw [hDO3, hMrg16, hSigSplit]; exact sep_ac_stf (by ac_rfl) hMemM2
  have hM360W64 : (mulSp + 360#32).toNat + 64 < 2 ^ 32 := by
    rw [BitVec.toNat_add, hMulN, show (360#32 : BitVec 32).toNat = 360 from rfl,
        Nat.mod_eq_of_lt (by omega : spBase.toNat + 96 + 360 < 2 ^ 32)]
    omega
  obtain ⟨kMc3, stM3, c4_3, sret1, hBMc3, hLMc3, hPcM3, hSpM3, hCalM3, hMemM3, _, hSret1⟩ :=
    bao1xBoot0_memcpy_unaligned_64_to1 env stO3 _ (spBase + 80#32) sret (mulSp + 360#32)
      0x6001_2cbe#32 c4_2 (stfBytesWord sigBytes) sretInit hPcO3
      ((stfEvAg hRO3 .sp (by rw [← hEqO3]; try rfl)).trans hSpBb)
      (stfEvAg hRO3 .a0 (by rw [← hEqO3]; try rfl))
      (stfEvAg hRO3 .a1 (by rw [← hEqO3]; try rfl))
      (stfEvAg hRO3 .a2 (by rw [← hEqO3]; try rfl))
      (stfEvAg hRO3 .ra (by rw [← hEqO3]; try rfl))
      (by decide) hSp80Al.1 hSp80Al.2 hSretAl hSretFit hM360Al.1 hM360W64 hMemO3
  -- ok4: `ADDI a0 x0 0; SB a0 [sret+0]`
  let mS1 : CryptoMemV2 := ⟨.byte sret 65 sret1, .empty, .empty, .empty, .empty, .empty⟩
  let sretOut : Nat → UInt8 := fun j => if j == 0 then 0 else sret1 j
  let mS2 : CryptoMemV2 := ⟨.byte sret 65 sretOut, .empty, .empty, .empty, .empty, .empty⟩
  let rO4 := mkCryptoRegsV2 stM3.mach.data.regs [(.sp, .val mulSp), (.s0, .ptr 0 sret 0#32)]
  have hAgO4 : rO4.agrees mS1 stM3.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, hSpM3.trans hSpBb.symm, trivial⟩
    · exact ⟨by simp, ((hCalM3 .s0 (by simp [rvCalleeSaved])).trans
        (stfEvAg hRO3 .s0 (by rw [← hEqO3]; try rfl))).trans (BitVec.add_zero sret).symm, rfl⟩
  let frO4 : Mem 32 → Prop :=
    (CryptoRegionV2.word (spBase + 80#32) 4 c4_3).asSep ⋆
    (CryptoRegionV2.word (mulSp + 360#32) 16 (stfBytesWord sigBytes)).asSep ⋆
    (CryptoRegionV2.word spBase 20 cal20).asSep ⋆
    (CryptoRegionV2.word mulSp 90 w90).asSep ⋆
    (CryptoRegionV2.word (mulSp + 424#32) 8 (fun i => w99 (7 + i))).asSep ⋆
    (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆
    (CryptoRegionV2.word (mulSp + 488#32) 9 wSub).asSep ⋆
    (CryptoRegionV2.word (mulSp + 524#32) 13 wSaved).asSep ⋆
    (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆ frame
  obtain ⟨csO4, stO4, hTO4, hBO4, hLO4, hPcO4, hRO4, hMO4⟩ :=
    stfRunMcExact env tr_stf_ok4 chk_stf_ok4 hPcM3 hAgO4
      (cryptoMemV2_mk1_matches (frame := frO4) hVSret
        (sep_ac_stf (by dsimp only [frO4]; ac_rfl) hMemM3))
      0x6001_2cc4#32 mS2 rfl
  have hEqO4 := Option.some.inj hTO4
  have hMemO4 : stO4.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 20 cal20).asSep ⋆
      (CryptoRegionV2.word (spBase + 80#32) 4 c4_3).asSep ⋆
      (CryptoRegionV2.word mulSp 90 w90).asSep ⋆
      (CryptoRegionV2.word (mulSp + 360#32) 8 (stfBytesWord sigBytes)).asSep ⋆
      (CryptoRegionV2.word (mulSp + 392#32) 8 (fun i => stfBytesWord sigBytes (8 + i))).asSep ⋆
      (CryptoRegionV2.word (mulSp + 424#32) 8 (fun i => w99 (7 + i))).asSep ⋆
      (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆
      (CryptoRegionV2.word (mulSp + 488#32) 9 wSub).asSep ⋆
      (CryptoRegionV2.word (mulSp + 524#32) 13 wSaved).asSep ⋆
      (CryptoRegionV2.byte sret 65 sretOut).asSep ⋆
      (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆ frame := by
    have hS := (cryptoMemV2_mk1_unmatch hMO4).2
    dsimp only [frO4] at hS
    rw [hMrg16] at hS; exact sep_ac_stf (by ac_rfl) hS
  obtain ⟨kE, st', stackW', hBE, hLE, hPc', hSp', hCal', hMem'⟩ :=
    stf_epilogue env stO4 frame spBase sret pSig ra cal20 c4_3 w90 (stfBytesWord sigBytes)
      (fun i => stfBytesWord sigBytes (8 + i)) (fun i => w99 (7 + i)) wSub wSaved sB sretOut
      sigBytes hSpAl hSpFit hRaAl hSavRa hPcO4 (stfEvAg hRO4 .sp (by rw [← hEqO4]; try rfl)) hMemO4
  refine ⟨_, st', stackW', sretOut,
    (((((hBO1.trans hBMc1).trans hBO2).trans hBMc2).trans hBO3).trans hBMc3).trans
      (hBO4.trans hBE),
    by rw [hLE, hLO4, hLMc3, hLO3, hLMc2, hLO2, hLMc1, hLO1],
    hPc', hSp', hCal', hMem', rfl, fun i hi => by
      dsimp only [sretOut]
      rw [beq_false_of_ne (Nat.succ_ne_zero i), ite_eq_right Bool.false_ne_true,
          hSret1 i hi, wordBytes_bytesWord_eq]⟩

private theorem stf_branch_and_epilogue (env : MmioEnv 32) (st0 : MmioState 32)
    (frame : Mem 32 → Prop) (spBase sret pSig ra : BitVec 32)
    (cal20 w90 w98 w99 wSub wSaved : Nat → BitVec 32)
    (sb16 redB sB sretInit sigBytes : Nat → UInt8)
    (hCan : (∀ j < 32, sB j = redB j) ∧ (sB 31).toNat < 128 ↔
      leBytesToNat ((List.range 32).map sB) < edL)
    (hPc : st0.mach.pc = pc64 0x6001_2c60#32)
    (hSp : st0.mach.data.regs.get .sp = spBase + 96#32)
    (hS1 : st0.mach.data.regs.get .s1 = (if bytesEqUpTo sB redB 32 then 1#32 else 0#32))
    (hW0 : w90 0 = pSig + 32#32) (hW1 : w90 1 = pSig)
    (hW77 : w90 77 = (if (sB 31).toNat < 128 then 1#32 else 0#32)) (hW78 : w90 78 = sret)
    (hSpAl : spBase.toNat % 4 = 0) (hSpFit : spBase.toNat + 672 < 2 ^ 32)
    (hSretAl : sret.toNat % 4 = 0) (hSretFit : sret.toNat + 65 < 2 ^ 32)
    (hSigAl : pSig.toNat % 4 = 0) (hSigFit : pSig.toNat + 64 < 2 ^ 32)
    (hRaAl : ra.toNat % 2 = 0)
    (hSavRa : wSaved 12 = ra)
    (hMem : st0.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 20 cal20).asSep ⋆
      (CryptoRegionV2.byte (spBase + 80#32) 16 sb16).asSep ⋆
      (CryptoRegionV2.word (spBase + 96#32) 90 w90).asSep ⋆
      (CryptoRegionV2.byte ((spBase + 96#32) + 360#32) 32 redB).asSep ⋆
      (CryptoRegionV2.word ((spBase + 96#32) + 392#32) 1 w98).asSep ⋆
      (CryptoRegionV2.word ((spBase + 96#32) + 396#32) 15 w99).asSep ⋆
      (CryptoRegionV2.byte ((spBase + 96#32) + 456#32) 32 sB).asSep ⋆
      (CryptoRegionV2.word ((spBase + 96#32) + 488#32) 9 wSub).asSep ⋆
      (CryptoRegionV2.word ((spBase + 96#32) + 524#32) 13 wSaved).asSep ⋆
      (CryptoRegionV2.byte sret 65 sretInit).asSep ⋆
      (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆ frame) :
    let sList := (List.range 32).map sB
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32) (sretOut : Nat → UInt8),
      Boot0Steps env k st0 st' ∧ st'.mmioLog = st0.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 672#32 ∧
      cal12OfRf st'.mach.data.regs = ⟨wSaved 11, wSaved 10, wSaved 9, wSaved 8, wSaved 7,
        wSaved 6, wSaved 5, wSaved 4, wSaved 3, wSaved 2, wSaved 1, wSaved 0⟩ ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 168 stackW').asSep ⋆
        (CryptoRegionV2.byte sret 65 sretOut).asSep ⋆
        (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆ frame) ∧
      sretOut 0 = (if leBytesToNat sList < edL then 0 else 1) ∧
      (leBytesToNat sList < edL → ∀ i < 64, sretOut (i + 1) = sigBytes i) := by
  intro sList
  let mulSp := spBase + 96#32
  have hMulN : mulSp.toNat = spBase.toNat + 96 := by
    dsimp only [mulSp]
    rw [BitVec.toNat_add, show (96#32 : BitVec 32).toNat = 96 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hSpBb : mulSp = (spBase + 80#32) + 16#32 := by dsimp only [mulSp]; rw [BitVec.add_assoc]; rfl
  have hV16 : (CryptoRegionV2.byte (spBase + 80#32) 16 sb16).Valid := by
    dsimp only [CryptoRegionV2.Valid]
    rw [BitVec.toNat_add, show (80#32 : BitVec 32).toNat = 80 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  have hV90 : (CryptoRegionV2.word mulSp 90 w90).Valid :=
    ⟨by rw [hMulN]; omega, by rw [hMulN]; omega⟩
  have hVSret : (CryptoRegionV2.byte sret 65 sretInit).Valid := by
    dsimp only [CryptoRegionV2.Valid]; omega
  let frRest : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 20 cal20).asSep ⋆
    (CryptoRegionV2.byte (mulSp + 360#32) 32 redB).asSep ⋆
    (CryptoRegionV2.word (mulSp + 392#32) 1 w98).asSep ⋆
    (CryptoRegionV2.word (mulSp + 396#32) 15 w99).asSep ⋆
    (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆
    (CryptoRegionV2.word (mulSp + 488#32) 9 wSub).asSep ⋆
    (CryptoRegionV2.word (mulSp + 524#32) 13 wSaved).asSep ⋆
    (CryptoRegionV2.byte sret 65 sretInit).asSep ⋆
    (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆ frame
  -- 1. `fin1` + `black_box` + `fin2` + `black_box` + `br` + `BNE`
  let mEmp : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
  let rF1 := mkCryptoRegsV2 st0.mach.data.regs
    [(.sp, .val mulSp), (.s1, .val (if bytesEqUpTo sB redB 32 then 1#32 else 0#32))]
  have hAgF1 : rF1.agrees mEmp st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, hSp, trivial⟩
    · exact ⟨by simp, hS1, trivial⟩
  obtain ⟨csF1, stF1, hTF1, hBF1, hLF1, hPcF1, hRF1, hMF1⟩ :=
    stfRunMcExact env tr_stf_fin1 chk_stf_fin1 hPc hAgF1 (wEmpty_matches st0.mach.data.dmem)
      PC_SUBTLE_BLACK_BOX mEmp rfl
  have hEqF1 := Option.some.inj hTF1; have hDF1 := wEmpty_unmatch hMF1
  have hA0F1 : stF1.mach.data.regs.get .a0 = if bytesEqUpTo sB redB 32 then 1#32 else 0#32 := by
    rw [stfEvAg hRF1 .a0 (v := (if bytesEqUpTo sB redB 32 then 1#32 else 0#32) &&& 255#32)
      (by rw [← hEqF1]; rfl)]
    cases bytesEqUpTo sB redB 32 <;> rfl
  obtain ⟨stB1, sb16_1, hBB1, hLB1, hPcB1, hSpB1, hA0B1, _, hMemB1⟩ :=
    subtle_black_box_framed env stF1 ((CryptoRegionV2.word mulSp 90 w90).asSep ⋆ frRest)
      (spBase + 80#32) sb16 (if bytesEqUpTo sB redB 32 then 1#32 else 0#32) 0x6001_2c6c#32
      hPcF1 ((stfEvAg hRF1 .sp (v := mulSp) (by rw [← hEqF1]; rfl)).trans hSpBb) hA0F1
      (stfEvAg hRF1 .ra (by rw [← hEqF1]; try rfl)) (by decide) hV16
      (by rw [hDF1]; exact sep_ac_stf (by dsimp only [frRest, mulSp]; ac_rfl) hMem)
  have hA0B1' : stB1.mach.data.regs.get .a0 = if bytesEqUpTo sB redB 32 then 1#32 else 0#32 := by
    rw [hA0B1]; cases bytesEqUpTo sB redB 32 <;> rfl
  let m90 : CryptoMemV2 := ⟨.word mulSp 90 w90, .empty, .empty, .empty, .empty, .empty⟩
  let rF2 := mkCryptoRegsV2 stB1.mach.data.regs
    [(.sp, .ptr 0 mulSp 0#32), (.a0, .val (if bytesEqUpTo sB redB 32 then 1#32 else 0#32))]
  have hAgF2 : rF2.agrees m90 stB1.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, (hSpB1.trans hSpBb.symm).trans (BitVec.add_zero mulSp).symm, rfl⟩
    · exact ⟨by simp, hA0B1', trivial⟩
  obtain ⟨csF2, stF2, hTF2, hBF2, hLF2, hPcF2, hRF2, hMF2⟩ :=
    stfRunMcExact env tr_stf_fin2 chk_stf_fin2 hPcB1 hAgF2
      (cryptoMemV2_mk1_matches
        (frame := (CryptoRegionV2.byte (spBase + 80#32) 16 sb16_1).asSep ⋆ frRest)
        hV90 (sep_ac_stf (by ac_rfl) hMemB1))
      PC_SUBTLE_BLACK_BOX m90 rfl
  have hEqF2 := Option.some.inj hTF2
  have hCanVal : stF2.mach.data.regs.get .a0 = if leBytesToNat sList < edL then 1#32 else 0#32 := by
    rw [stfEvAg hRF2 .a0
        (v := ((if bytesEqUpTo sB redB 32 then 1#32 else 0#32) &&& w90 77) &&& 255#32)
      (by rw [← hEqF2]; rfl), hW77]
    have hBeq := bytesEqUpTo_iff sB redB 32
    cases hb : bytesEqUpTo sB redB 32 <;> by_cases h2 : (sB 31).toNat < 128
    · have hc : ¬(leBytesToNat sList < edL) := fun h => by
        have h1 := hBeq.mpr (hCan.mpr h).1; rw [hb] at h1; cases h1
      simp [h2, hc]
    · have hc : ¬(leBytesToNat sList < edL) := fun h => h2 (hCan.mpr h).2
      simp [h2, hc]
    · have hc : leBytesToNat sList < edL := hCan.mp ⟨hBeq.mp hb, h2⟩
      simp [h2, hc]
    · have hc : ¬(leBytesToNat sList < edL) := fun h => h2 (hCan.mpr h).2
      simp [h2, hc]
  obtain ⟨stB2, sb16_2, hBB2, hLB2, hPcB2, hSpB2, hA0B2, _, hMemB2⟩ :=
    subtle_black_box_framed env stF2 ((CryptoRegionV2.word mulSp 90 w90).asSep ⋆ frRest)
      (spBase + 80#32) sb16_1 (if leBytesToNat sList < edL then 1#32 else 0#32) 0x6001_2c7e#32
      hPcF2 ((stfEvAg hRF2 .sp (v := mulSp + 0#32) (by rw [← hEqF2]; rfl)).trans
        ((BitVec.add_zero mulSp).trans hSpBb))
      hCanVal (stfEvAg hRF2 .ra (by rw [← hEqF2]; try rfl)) (by decide) hV16
      (sep_ac_stf (by ac_rfl) (cryptoMemV2_mk1_unmatch hMF2).2)
  have hA0B2' : stB2.mach.data.regs.get .a0 = if leBytesToNat sList < edL then 1#32 else 0#32 := by
    rw [hA0B2]; split <;> rfl
  let rBr := mkCryptoRegsV2 stB2.mach.data.regs
    [(.sp, .ptr 0 mulSp 0#32), (.a0, .val (if leBytesToNat sList < edL then 1#32 else 0#32))]
  have hAgBr : rBr.agrees m90 stB2.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, (hSpB2.trans hSpBb.symm).trans (BitVec.add_zero mulSp).symm, rfl⟩
    · exact ⟨by simp, hA0B2', trivial⟩
  obtain ⟨csBr, stBr, hTBr, hBBr, hLBr, hPcBr, hRBr, hMBr⟩ :=
    stfRunMcExact env tr_stf_br chk_stf_br hPcB2 hAgBr
      (cryptoMemV2_mk1_matches
        (frame := (CryptoRegionV2.byte (spBase + 80#32) 16 sb16_2).asSep ⋆ frRest)
        hV90 (sep_ac_stf (by ac_rfl) hMemB2))
      0x6001_2c88#32 m90 rfl
  have hEqBr := Option.some.inj hTBr
  have hA1Br : stBr.mach.data.regs.get .a1 = if leBytesToNat sList < edL then 1#32 else 0#32 := by
    rw [stfEvAg hRBr .a1 (v := (if leBytesToNat sList < edL then 1#32 else 0#32) &&& 255#32)
      (by rw [← hEqBr]; rfl)]
    split <;> rfl
  have hA0Br : stBr.mach.data.regs.get .a0 = 1#32 := stfEvAg hRBr .a0 (by rw [← hEqBr]; try rfl)
  have hS0Br : stBr.mach.data.regs.get .s0 = sret :=
    (stfEvAg hRBr .s0 (by rw [← hEqBr]; try rfl)).trans hW78
  have hSpBr : stBr.mach.data.regs.get .sp = mulSp :=
    (stfEvAg hRBr .sp (v := mulSp + 0#32) (by rw [← hEqBr]; rfl)).trans (BitVec.add_zero mulSp)
  obtain ⟨stJ, hSJ, hLJ, hPcJ, hRJ, hDJ⟩ := boot0Step_bne env hPcBr dec_stf_1346 (by decide)
  have hMemJ : stJ.mach.data.dmem =⋆
      (CryptoRegionV2.word mulSp 90 w90).asSep ⋆
      ((CryptoRegionV2.byte (spBase + 80#32) 16 sb16_2).asSep ⋆ frRest) := by
    rw [hDJ]; exact (cryptoMemV2_mk1_unmatch hMBr).2
  have hBaseSteps : Boot0Steps env _ st0 stJ ∧ stJ.mmioLog = st0.mmioLog :=
    ⟨((((hBF1.trans hBB1).trans hBF2).trans hBB2).trans hBBr).trans (boot0Steps_one hSJ),
     by rw [hLJ, hLBr, hLB2, hLF2, hLB1, hLF1]⟩
  -- Branch on `leBytesToNat sList < edL`!
  by_cases hLt : leBytesToNat sList < edL
  · -- OK branch (`BNE 1 1` not taken -> `0x6001_2c8c`): 3 `memcpy`s + `SB 0 [sret+0]`!
    have hPcJOk : stJ.mach.pc = pc64 0x6001_2c8c#32 := by
      rw [hPcJ, hA1Br, hA0Br, ite_eq_left hLt]; rfl
    obtain ⟨kOk, st', stackW', sretOut, hBOk, hLOk, hPc', hSp', hCal', hMem', hD0, hCp⟩ :=
      stf_ok_branch env stJ frame spBase sret pSig ra cal20 w90 w98 w99 wSub wSaved sb16_2 redB sB
        sretInit sigBytes hPcJOk (by rw [hRJ]; exact hSpBr) (by rw [hRJ]; exact hS0Br) hW0 hW1
        hSpAl hSpFit hSretAl hSretFit hSigAl hSigFit hRaAl hSavRa hMemJ
    exact ⟨_, st', stackW', sretOut, hBaseSteps.1.trans hBOk, hLOk.trans hBaseSteps.2,
      hPc', hSp', hCal', hMem', by rw [ite_eq_left hLt]; exact hD0, fun _ => hCp⟩
  · -- ERR branch (`BNE 0 1` taken -> `0x6001_2cc0`): `SB 1 [sret+0]`!
    have hSplit99 : (CryptoRegionV2.word (mulSp + 396#32) 15 w99).asSep =
        (CryptoRegionV2.word (mulSp + 396#32) 7 w99).asSep ⋆
        (CryptoRegionV2.word (mulSp + 424#32) 8 (fun i => w99 (7 + i))).asSep := by
      rw [wordRegionV2_split_at (mulSp + 396#32) 7 8 w99 (by decide),
          show mulSp + 396#32 + BitVec.ofNat 32 (4 * 7) = mulSp + 424#32 by
            rw [BitVec.add_assoc]; rfl]
    obtain ⟨w392_0, hGW392⟩ :=
      wGlue (b := mulSp + 392#32) (n1 := 1) (n2 := 7) w98 w99 (by decide)
    rw [show (mulSp + 392#32) + BitVec.ofNat 32 (4 * 1) = mulSp + 396#32 by
          rw [BitVec.add_assoc]; rfl] at hGW392
    have hPcJErr : stJ.mach.pc = pc64 0x6001_2cc0#32 := by
      rw [hPcJ, hA1Br, hA0Br, ite_eq_right hLt]; rfl
    let mS0 : CryptoMemV2 := ⟨.byte sret 65 sretInit, .empty, .empty, .empty, .empty, .empty⟩
    let sretOut : Nat → UInt8 := fun j => if j == 0 then 1 else sretInit j
    let mS1 : CryptoMemV2 := ⟨.byte sret 65 sretOut, .empty, .empty, .empty, .empty, .empty⟩
    let rEr := mkCryptoRegsV2 stJ.mach.data.regs
      [(.sp, .val mulSp), (.a0, .val 1#32), (.s0, .ptr 0 sret 0#32)]
    have hAgEr : rEr.agrees mS0 stJ.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨by simp, by rw [hRJ]; exact hSpBr, trivial⟩
      · exact ⟨by simp, by rw [hRJ]; exact hA0Br, trivial⟩
      · exact ⟨by simp, by rw [hRJ]; exact hS0Br.trans (BitVec.add_zero sret).symm, rfl⟩
    let frEr : Mem 32 → Prop :=
      (CryptoRegionV2.word spBase 20 cal20).asSep ⋆
      (CryptoRegionV2.byte (spBase + 80#32) 16 sb16_2).asSep ⋆
      (CryptoRegionV2.word mulSp 90 w90).asSep ⋆
      (CryptoRegionV2.byte (mulSp + 360#32) 32 redB).asSep ⋆
      (CryptoRegionV2.word (mulSp + 392#32) 1 w98).asSep ⋆
      (CryptoRegionV2.word (mulSp + 396#32) 15 w99).asSep ⋆
      (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆
      (CryptoRegionV2.word (mulSp + 488#32) 9 wSub).asSep ⋆
      (CryptoRegionV2.word (mulSp + 524#32) 13 wSaved).asSep ⋆
      (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆ frame
    obtain ⟨csEr, stEr, hTEr, hBEr, hLEr, hPcEr, hREr, hMEr⟩ :=
      stfRunMcExact env tr_stf_sb chk_stf_sb hPcJErr hAgEr
        (cryptoMemV2_mk1_matches (frame := frEr) hVSret
          (sep_ac_stf (by dsimp only [frEr, frRest]; ac_rfl) hMemJ))
        0x6001_2cc4#32 mS1 rfl
    have hEqEr := Option.some.inj hTEr
    have hMemEr : stEr.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 20 cal20).asSep ⋆
        (CryptoRegionV2.word (spBase + 80#32) 4 (stfBytesWord sb16_2)).asSep ⋆
        (CryptoRegionV2.word mulSp 90 w90).asSep ⋆
        (CryptoRegionV2.word (mulSp + 360#32) 8 (stfBytesWord redB)).asSep ⋆
        (CryptoRegionV2.word (mulSp + 392#32) 8 w392_0).asSep ⋆
        (CryptoRegionV2.word (mulSp + 424#32) 8 (fun i => w99 (7 + i))).asSep ⋆
        (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆
        (CryptoRegionV2.word (mulSp + 488#32) 9 wSub).asSep ⋆
        (CryptoRegionV2.word (mulSp + 524#32) 13 wSaved).asSep ⋆
        (CryptoRegionV2.byte sret 65 sretOut).asSep ⋆
        (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆ frame := by
      have hS := (cryptoMemV2_mk1_unmatch hMEr).2
      dsimp only [frEr] at hS
      rw [stfByteRegionV2_eq_wordRegionV2 (spBase + 80#32) 4 sb16_2,
          stfByteRegionV2_eq_wordRegionV2 (mulSp + 360#32) 8 redB, hSplit99] at hS
      rw [← hGW392]; exact sep_ac_stf (by ac_rfl) hS
    obtain ⟨kE, st', stackW', hBE, hLE, hPc', hSp', hCal', hMem'⟩ :=
      stf_epilogue env stEr frame spBase sret pSig ra cal20 (stfBytesWord sb16_2) w90
        (stfBytesWord redB)
        w392_0 (fun i => w99 (7 + i)) wSub wSaved sB sretOut sigBytes hSpAl hSpFit hRaAl hSavRa
        hPcEr (stfEvAg hREr .sp (by rw [← hEqEr]; try rfl)) hMemEr
    refine ⟨_, st', stackW', sretOut, (hBaseSteps.1.trans hBEr).trans hBE,
      by rw [hLE, hLEr, hBaseSteps.2], hPc', hSp', hCal', hMem',
      by simp [sretOut, hLt], fun h => absurd h hLt⟩

/-! ## 6. Headline Theorem `bao1xBoot0_internalSignature_tryFrom_correct` & `CryptoCallSpec` -/

/-- **Universal Machine-Code Correctness of `InternalSignature::try_from` (`0x6001_1c42`):**
Directly on `bao1x-boot0.img` under `Boot0Steps` (`<= std3`), for ANY valid `672`-byte (`168`-word)
stack, `4`-byte-aligned `65`-byte `sret` buffer, `4`-byte-aligned `64`-byte signature `(R, S)`, and
`.rodata` `L` slice at `0x6001_6980`, executes `InternalSignature::try_from` (all 1,379 insns:
prologue, `memcpy`, high-bit check, `memset`, `8×4` unpack, inlined `Scalar29::montgomery_mul`,
`Scalar29::sub_l`, `Scalar29::to_bytes`, 32-byte `ct_eq`, canonical branch + unaligned 64-byte
`memcpy(sret + 1, src, 64)`, epilogue) with ZERO MMIO events, restoring `sp` & all 12
`rvCalleeSaved` registers, and proving the exact RFC 8032 canonical biconditional:
- `sretOut 0 = 0` and `∀ i < 64, sretOut (i + 1) = sigBytes i` iff `leBytesToNat S < edL`;
- `sretOut 0 = 1` otherwise! -/
theorem bao1xBoot0_internalSignature_tryFrom_correct (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (spBase sret pSig ra : BitVec 32)
    (stackW : Nat → BitVec 32) (sretInit sigBytes : Nat → UInt8)
    (hPc : st.mach.pc = pc64 0x6001_1c42#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 672#32)
    (hA0 : st.mach.data.regs.get .a0 = sret) (hA1 : st.mach.data.regs.get .a1 = pSig)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpV : (CryptoRegionV2.word spBase 168 stackW).Valid)
    (hSpFit : spBase.toNat + 672 < 2 ^ 32)
    (hSretAl : sret.toNat % 4 = 0) (hSretFit : sret.toNat + 65 < 2 ^ 32)
    (hSigAl : pSig.toNat % 4 = 0) (hSigFit : pSig.toNat + 64 < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 168 stackW).asSep ⋆
      (CryptoRegionV2.byte sret 65 sretInit).asSep ⋆
      (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) :
    let sBytes : List UInt8 := (List.range 32).map (fun i => sigBytes (32 + i))
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32) (sretOut : Nat → UInt8),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 672#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 168 stackW').asSep ⋆
        (CryptoRegionV2.byte sret 65 sretOut).asSep ⋆
        (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) ∧
      sretOut 0 = (if leBytesToNat sBytes < edL then 0 else 1) ∧
      (leBytesToNat sBytes < edL → ∀ i < 64, sretOut (i + 1) = sigBytes i) := by
  intro sBytes
  let rf0 := st.mach.data.regs
  let mulSp := spBase + 96#32
  let sB : Nat → UInt8 := fun i => sigBytes (32 + i)
  let roSep := (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep
  -- 1. Prologue + memcpy + high-bit check + memset + 8×4 unpack (0..53)
  obtain ⟨kPro, st54, cal24, w54, w99, wSub0, hBPro, hLPro, hPc54, hSp54, hS7_54,
    hW0, hW1, hW77, hW78, hUnp, hMem54⟩ :=
    stf_prologue_to_mont env st
      ((CryptoRegionV2.byte sret 65 sretInit).asSep ⋆ roSep ⋆ frame)
      spBase sret pSig ra stackW sigBytes hPc hSp hA0 hA1 hRa hSpV hSpFit hSigAl hSigFit
      (sep_ac_stf (by ac_rfl) hMem)
  -- 2. Inlined `Scalar29::montgomery_mul(s, R)` (`54..1313`, 1,260 steps)
  let wSav : Nat → BitVec 32 := fun i => match i with
    | 0 => rf0.X27 | 1 => rf0.X26 | 2 => rf0.X25 | 3 => rf0.X24 | 4 => rf0.X23 | 5 => rf0.X22
    | 6 => rf0.X21 | 7 => rf0.X20 | 8 => rf0.X19 | 9 => rf0.X18 | 10 => rf0.X9 | 11 => rf0.X8
    | _ => ra
  have hVW54 : (CryptoRegionV2.word mulSp 99 w54).Valid := by
    have := wVal_sub hSpV (off := 24) (m := 99) (by decide)
    exact ⟨this.1, this.2⟩
  let frMont : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 24 cal24).asSep ⋆
    (CryptoRegionV2.word (mulSp + 396#32) 15 w99).asSep ⋆
    (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆
    (CryptoRegionV2.word (mulSp + 488#32) 9 wSub0).asSep ⋆
    (CryptoRegionV2.word (mulSp + 524#32) 13 wSav).asSep ⋆
    (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆
    (CryptoRegionV2.byte sret 65 sretInit).asSep ⋆ roSep ⋆ frame
  obtain ⟨st1314, w1314, hBMont, hLMont, hPc1314, hSp1314, hS7_1314, hA0_1314, hA1_1314,
    hS0_1314, hRa1314, hVW1314, hMem1314, hMontSpec, hMontBnd, hM0, hM1, hM77, hM78⟩ :=
    sigTryFrom_mont_red_correct env st54 frMont mulSp w54 hPc54 hSp54 hVW54
      (sep_ac_stf (by dsimp only [frMont, mulSp, wSav, sB]; ac_rfl) hMem54)
  -- 3. `Scalar29::sub_l(mulSp + 488, mulSp + 360)` (`0x6000_df36 -> 0x6001_2c20`)
  have hSplit1314 : (CryptoRegionV2.word mulSp 99 w1314).asSep =
      (CryptoRegionV2.word mulSp 90 w1314).asSep ⋆
      (CryptoRegionV2.word (mulSp + 360#32) 9 (fun i => w1314 (90 + i))).asSep := by
    rw [wordRegionV2_split_at mulSp 90 9 w1314 (by decide)]
  have hVCal24 : (CryptoRegionV2.word spBase 24 cal24).Valid := ⟨hSpV.1, by omega⟩
  have hVOutSub : (CryptoRegionV2.word (mulSp + 488#32) 9 wSub0).Valid := by
    have hV := wVal_sub hSpV (off := 146) (m := 9) (by decide)
    have hEq : spBase + BitVec.ofNat 32 (4 * 146) = mulSp + 488#32 := by
      dsimp only [mulSp]; rw [BitVec.add_assoc]; rfl
    rw [hEq] at hV; exact ⟨hV.1, hV.2⟩
  have hOutFit : (mulSp + 488#32).toNat + 36 < 2 ^ 32 := by
    have h1 : (mulSp + 488#32).toNat = spBase.toNat + 584 := by
      dsimp only [mulSp]
      rw [BitVec.add_assoc, show (96#32 + 488#32 : BitVec 32) = 584#32 from rfl,
          BitVec.toNat_add, show (584#32 : BitVec 32).toNat = 584 from rfl,
          Nat.mod_eq_of_lt (by omega : spBase.toNat + 584 < 2 ^ 32)]
    omega
  have hVInSub : (CryptoRegionV2.word (mulSp + 360#32) 9 (fun i => w1314 (90 + i))).Valid := by
    have hV := wVal_sub hVW1314 (off := 90) (m := 9) (by decide)
    exact ⟨hV.1, hV.2⟩
  have hMemSub : st1314.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 24 cal24).asSep ⋆
      (CryptoRegionV2.word (mulSp + 488#32) 9 wSub0).asSep ⋆
      (CryptoRegionV2.word (mulSp + 360#32) 9 (fun i => w1314 (90 + i))).asSep ⋆
      roSep ⋆
      ((CryptoRegionV2.word mulSp 90 w1314).asSep ⋆
       (CryptoRegionV2.word (mulSp + 396#32) 15 w99).asSep ⋆
       (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆
       (CryptoRegionV2.word (mulSp + 524#32) 13 wSav).asSep ⋆
       (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆
       (CryptoRegionV2.byte sret 65 sretInit).asSep ⋆ frame) := by
    rw [hSplit1314] at hMem1314
    exact sep_ac_stf (by dsimp only [frMont]; ac_rfl) hMem1314
  obtain ⟨kSub, stSub, cal24', subW, hBSub, hLSub, hPcSub, hSpSub, hCalSub, hMemSub',
    hSubSpec, hSubLt29, hSubVal⟩ :=
    bao1xBoot0_scalar29_sub_l_correct env st1314 _ spBase (mulSp + 488#32) (mulSp + 360#32)
      0x6001_2c20#32 cal24 wSub0 (fun i => w1314 (90 + i)) hPc1314 hSp1314 hA0_1314 hA1_1314
      hRa1314 (by decide) hVCal24 hVOutSub hOutFit hVInSub hMontBnd hMemSub
  -- Algebraic proof: `scalar29Val subW = leBytesToNat sBytes % edL` and `(subW 8).toNat < 2 ^ 24`!
  let sLimbs : Fin 9 → BitVec 32 := unpackWords8ToScalar29 (fun i => w54 (90 + i.val))
  have hSVal : scalar29Val sLimbs = leBytesToNat sBytes := by
    have hw8 : (fun i : Fin 8 => w54 (90 + i.val)) = fun i : Fin 8 => stfBytesWord sB i.val :=
      funext fun i => hUnp i.val i.isLt
    dsimp only [sLimbs]; rw [hw8, unpackWords8ToScalar29_val]
    exact (leBytesToNat_32_eq_words8 sB).symm
  have hSubModL : scalar29Val (fun i => subW i.val) = leBytesToNat sBytes % edL := by
    have hEq1 : (fun i : Fin 9 => subW i.val) = dalekScalarSubLSpec
        (dalekScalarMontReduceSpec (dalekScalarMulInternal sLimbs scalarR)) := by
      funext i; rw [hSubSpec i]
      congr 1; funext j; exact hMontSpec j
    rw [hEq1, ← hSVal]
    exact (scalar_mont_mul_R_eq_mod_L sLimbs
      (unpackWords8ToScalar29_lt_29 _) (unpackWords8ToScalar29_lt_24_8 _)).2.2
  have hSub8Lt24 : (subW 8).toNat < 2 ^ 24 := by
    have hLtL : scalar29Val (fun i => subW i.val) < edL := by
      rw [hSubModL]; exact Nat.mod_lt _ (by decide)
    have hGe : (subW 8).toNat * 2 ^ 232 ≤ scalar29Val (fun i => subW i.val) := by
      unfold scalar29Val; exact Nat.le_add_left _ _
    have hProd : (subW 8).toNat * 2 ^ 232 < 2 ^ 24 * 2 ^ 232 :=
      Nat.lt_of_le_of_lt hGe (Nat.lt_trans hLtL (by decide : edL < 2 ^ 24 * 2 ^ 232))
    exact Nat.lt_of_mul_lt_mul_right hProd
  -- 4. `tr_stf_tobytes` (`1314..1317`) + `scalar29_to_bytes` (`0x6000_dff0 -> 0x6001_2c2c`)
  let mEmp : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
  let rTb := mkCryptoRegsV2 stSub.mach.data.regs
    [(.sp, .val mulSp), (.s0, .val (mulSp + 360#32)), (.s7, .val (mulSp + 456#32))]
  have hAgTb : rTb.agrees mEmp stSub.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by simp, hSpSub, trivial⟩
    · exact ⟨by simp, (hCalSub .s0 (by simp)).trans hS0_1314, trivial⟩
    · exact ⟨by simp, (hCalSub .s7 (by simp)).trans (hS7_1314.trans hS7_54), trivial⟩
  obtain ⟨csTb, stTb, hTTb, hBTb, hLTb, hPcTb, hRTb, hMTb⟩ :=
    stfRunMcExact env tr_stf_tobytes chk_stf_tobytes hPcSub hAgTb
      (wEmpty_matches stSub.mach.data.dmem) PC_SCALAR29_TO_BYTES mEmp rfl
  have hEqTb := Option.some.inj hTTb; have hDTb := wEmpty_unmatch hMTb
  have hCal24Sp : (CryptoRegionV2.word spBase 24 cal24').asSep =
      (CryptoRegionV2.word spBase 16 cal24').asSep ⋆
      (CryptoRegionV2.word (spBase + 64#32) 8 (fun i => cal24' (16 + i))).asSep := by
    rw [wordRegionV2_split_at spBase 16 8 cal24' (by decide)]
  have hIn9Sp : (CryptoRegionV2.word (mulSp + 360#32) 9 (fun i => w1314 (90 + i))).asSep =
      (CryptoRegionV2.byte (mulSp + 360#32) 32 (stfWordBytes (fun i => w1314 (90 + i)))).asSep ⋆
      (CryptoRegionV2.word (mulSp + 392#32) 1 (fun i => w1314 (98 + i))).asSep := by
    rw [wordRegionV2_split_at (mulSp + 360#32) 8 1 (fun i => w1314 (90 + i)) (by decide),
        show mulSp + 360#32 + BitVec.ofNat 32 (4 * 8) = mulSp + 392#32 by
          rw [BitVec.add_assoc]; rfl,
        stfWordRegionV2_eq_byteRegionV2 (mulSp + 360#32) 8 _,
        wordRegionV2_congr (mulSp + 392#32) 1 _ (fun i => w1314 (98 + i))
          (fun i _ => by congr 1; omega)]
  have hVSp8 : (CryptoRegionV2.word (spBase + 64#32) 8 (fun i => cal24' (16 + i))).Valid :=
    wVal_sub hVCal24 (off := 16) (m := 8) (by decide)
  have hVRedB : (CryptoRegionV2.byte (mulSp + 360#32) 32
      (stfWordBytes (fun i => w1314 (90 + i)))).Valid := by
    have := hVInSub.2; dsimp only [CryptoRegionV2.Valid]; omega
  have hMemTbV1 : (CryptoMem.mk (.word (spBase + 64#32) 8 (fun i => cal24' (16 + i)))
      (.byte (mulSp + 360#32) 32 (stfWordBytes (fun i => w1314 (90 + i))))
      (.word (mulSp + 488#32) 9 subW)).Matches
      ((CryptoRegionV2.word spBase 16 cal24').asSep ⋆
       (CryptoRegionV2.word (mulSp + 392#32) 1 (fun i => w1314 (98 + i))).asSep ⋆
       roSep ⋆ (CryptoRegionV2.word mulSp 90 w1314).asSep ⋆
       (CryptoRegionV2.word (mulSp + 396#32) 15 w99).asSep ⋆
       (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆
       (CryptoRegionV2.word (mulSp + 524#32) 13 wSav).asSep ⋆
       (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆
       (CryptoRegionV2.byte sret 65 sretInit).asSep ⋆ frame) stTb.mach.data.dmem := by
    rw [cryptoMemV2_eq_v1_wbw]
    refine cryptoMemV2_mk3_matches hVSp8 hVRedB hVOutSub ?_
    rw [hDTb]; rw [hCal24Sp, hIn9Sp] at hMemSub'; exact sep_ac_stf (by ac_rfl) hMemSub'
  obtain ⟨st2B, sw8', redB, hB2B, hL2B, hPc2B, hSp2B, hCal2B, hMem2B, hRedVal⟩ :=
    bao1xBoot0_scalar29_to_bytes_correct env stTb _ (spBase + 64#32) (mulSp + 360#32)
      (mulSp + 488#32) (fun i => cal24' (16 + i)) (stfWordBytes (fun i => w1314 (90 + i))) subW
      0x6001_2c2c#32 hPcTb
      ((stfEvAg hRTb .sp (v := mulSp) (by rw [← hEqTb]; rfl)).trans
        (by dsimp only [mulSp]; rw [BitVec.add_assoc]; rfl))
      (stfEvAg hRTb .a0 (by rw [← hEqTb]; try rfl))
      (stfEvAg hRTb .a1 (by rw [← hEqTb]; try rfl))
      (stfEvAg hRTb .ra (by rw [← hEqTb]; try rfl)) (by decide)
      (fun i hi => hSubLt29 i (by omega)) hSub8Lt24 hMemTbV1
  rw [cryptoMemV2_eq_v1_wbw] at hMem2B
  -- 5. 32-byte `ct_eq` loop (`1318..1334`)
  have hSw8Sp : (CryptoRegionV2.word (spBase + 64#32) 8 sw8').asSep =
      (CryptoRegionV2.word (spBase + 64#32) 4 sw8').asSep ⋆
      (CryptoRegionV2.byte (spBase + 80#32) 16 (stfWordBytes (fun i => sw8' (4 + i)))).asSep := by
    rw [wordRegionV2_split_at (spBase + 64#32) 4 4 sw8' (by decide),
        show spBase + 64#32 + BitVec.ofNat 32 (4 * 4) = spBase + 80#32 by
          rw [BitVec.add_assoc]; rfl,
        stfWordRegionV2_eq_byteRegionV2 (spBase + 80#32) 4 _]
  obtain ⟨cal20, hGCal20⟩ := wGlue (b := spBase) (n1 := 16) (n2 := 4) cal24' sw8' (by decide)
  have hV16 : (CryptoRegionV2.byte (spBase + 80#32) 16
      (stfWordBytes (fun i => sw8' (4 + i)))).Valid := by
    dsimp only [CryptoRegionV2.Valid]
    rw [BitVec.toNat_add, show (80#32 : BitVec 32).toNat = 80 from rfl,
        Nat.mod_eq_of_lt (by omega : spBase.toNat + 80 < 2 ^ 32)]
    omega
  have hVS456 : (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).Valid := by
    dsimp only [CryptoRegionV2.Valid]
    have hMN : mulSp.toNat = spBase.toNat + 96 := by
      dsimp only [mulSp]
      rw [BitVec.toNat_add, show (96#32 : BitVec 32).toNat = 96 from rfl,
          Nat.mod_eq_of_lt (by omega : spBase.toNat + 96 < 2 ^ 32)]
    rw [BitVec.toNat_add, hMN, show (456#32 : BitVec 32).toNat = 456 from rfl,
        Nat.mod_eq_of_lt (by omega : spBase.toNat + 96 + 456 < 2 ^ 32)]; omega
  have hMemCt : st2B.mach.data.dmem =⋆
      (CryptoRegionV2.byte (spBase + 80#32) 16 (stfWordBytes (fun i => sw8' (4 + i)))).asSep ⋆
      (CryptoRegionV2.byte (mulSp + 360#32) 32 redB).asSep ⋆
      (CryptoRegionV2.byte (mulSp + 456#32) 32 sB).asSep ⋆
      ((CryptoRegionV2.word spBase 20 cal20).asSep ⋆
       (CryptoRegionV2.word mulSp 90 w1314).asSep ⋆
       (CryptoRegionV2.word (mulSp + 392#32) 1 (fun i => w1314 (98 + i))).asSep ⋆
       (CryptoRegionV2.word (mulSp + 396#32) 15 w99).asSep ⋆
       (CryptoRegionV2.word (mulSp + 488#32) 9 subW).asSep ⋆
       (CryptoRegionV2.word (mulSp + 524#32) 13 wSav).asSep ⋆
       (CryptoRegionV2.byte sret 65 sretInit).asSep ⋆
       (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆ roSep ⋆ frame) := by
    have hS := (cryptoMemV2_mk3_unmatch hMem2B).2.2.2
    rw [hSw8Sp] at hS; rw [← hGCal20, show BitVec.ofNat 32 (4 * 16) = 64#32 from rfl]
    exact sep_ac_stf (by ac_rfl) hS
  have hSp2B' : st2B.mach.data.regs.get .sp = mulSp := by
    rw [hSp2B]; dsimp only [mulSp]; rw [BitVec.add_assoc]; rfl
  obtain ⟨kCt, stCt, sb16', hBCt, hLCt, hPcCt, hSpCt, hS1Ct, hMemCt'⟩ :=
    stf_ct_eq_all env st2B _ spBase mulSp (stfWordBytes (fun i => sw8' (4 + i))) sB redB rfl
      hV16 hVRedB hVS456 hPc2B hSp2B'
      ((hCal2B .s0 (by simp)).trans (stfEvAg hRTb .s0 (by rw [← hEqTb]; try rfl)))
      ((hCal2B .s7 (by simp)).trans (stfEvAg hRTb .s7 (by rw [← hEqTb]; try rfl))) hMemCt
  -- 6. Canonical biconditional + branch + epilogue (`1335..1378`)
  have hCan : (∀ j < 32, sB j = redB j) ∧ (sB 31).toNat < 128 ↔
      leBytesToNat ((List.range 32).map sB) < edL := by
    have hC := canonical_bytes_iff_lt_edL sB redB (hRedVal.trans hSubModL)
    exact ⟨fun ⟨h1, h2⟩ => hC.mp ⟨fun i hi => (h1 i hi).symm, h2⟩,
      fun h => let ⟨h1, h2⟩ := hC.mpr h; ⟨fun i hi => (h1 i hi).symm, h2⟩⟩
  obtain ⟨kFin, st', stackW', sretOut, hBFin, hLFin, hPc', hSp', hCal12', hMem', hDisc, hCopy⟩ :=
    stf_branch_and_epilogue env stCt (roSep ⋆ frame) spBase sret pSig ra cal20 w1314
      (fun i => w1314 (98 + i)) w99 subW wSav
      sb16' redB sB sretInit sigBytes hCan hPcCt hSpCt hS1Ct (hM0.trans hW0) (hM1.trans hW1)
      (hM77.trans hW77) (hM78.trans hW78) hSpV.1 hSpFit hSretAl hSretFit
      hSigAl hSigFit hRaAl rfl (sep_ac_stf (by dsimp only [mulSp]; ac_rfl) hMemCt')
  refine ⟨_, st', stackW', sretOut,
    (((((hBPro.trans hBMont).trans hBSub).trans hBTb).trans hB2B).trans hBCt).trans hBFin,
    by rw [hLFin, hLCt, hL2B, hLTb, hLSub, hLMont, hLPro],
    hPc', hSp', curveCalleeRegs_of_cal12_eq hCal12', sep_ac_stf (by ac_rfl) hMem', hDisc, hCopy⟩

/-- **Composable `CryptoCallSpec` for `InternalSignature::try_from` (`0x6001_1c42`, `168` words):**
Ready to plug directly into `VerifyingKey::verify_prehashed` (`0x6000_6c72`) and
`VerifyingKey::verify_strict` (`0x6001_3816`)! -/
@[expose] def internalSigTryFromCallSpec (env : MmioEnv 32) :
    CryptoCallSpec env 0x6001_1c42#32 where
  Pre rf P := ∃ (spBase sret pSig : BitVec 32) (stackW : Nat → BitVec 32)
      (sretInit sigBytes : Nat → UInt8),
    rf.get .sp = spBase + 672#32 ∧ rf.get .a0 = sret ∧ rf.get .a1 = pSig ∧
    (CryptoRegionV2.word spBase 168 stackW).Valid ∧ spBase.toNat + 672 < 2 ^ 32 ∧
    sret.toNat % 4 = 0 ∧ sret.toNat + 65 < 2 ^ 32 ∧
    pSig.toNat % 4 = 0 ∧ pSig.toNat + 64 < 2 ^ 32 ∧
    P = ((CryptoRegionV2.word spBase 168 stackW).asSep ⋆
         (CryptoRegionV2.byte sret 65 sretInit).asSep ⋆
         (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆
         (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep)
  Post rf rf' Q :=
    rf'.get .sp = rf.get .sp ∧
    (∀ r ∈ rvCalleeSaved, rf'.get r = rf.get r) ∧
    ∃ (spBase : BitVec 32) (stackW' : Nat → BitVec 32) (sretOut sigBytes : Nat → UInt8),
      rf.get .sp = spBase + 672#32 ∧
      Q = ((CryptoRegionV2.word spBase 168 stackW').asSep ⋆
           (CryptoRegionV2.byte (rf.get .a0) 65 sretOut).asSep ⋆
           (CryptoRegionV2.byte (rf.get .a1) 64 sigBytes).asSep ⋆
           (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep) ∧
      let sBytes := (List.range 32).map (fun i => sigBytes (32 + i))
      sretOut 0 = (if leBytesToNat sBytes < edL then 0 else 1) ∧
      (leBytesToNat sBytes < edL → ∀ i < 64, sretOut (i + 1) = sigBytes i)
  sound st P frame ra hPc hRa hAl hMem hPre := by
    rcases hPre with ⟨spBase, sret, pSig, stackW, sretInit, sigBytes,
      hSp, hA0, hA1, hSpV, hSpFit, hSretAl, hSretFit, hSigAl, hSigFit, hPEq⟩
    rw [hPEq] at hMem
    obtain ⟨k, st', stackW', sretOut, hB, hL, hPc', hSp', hCal, hMem', hDisc, hCopy⟩ :=
      bao1xBoot0_internalSignature_tryFrom_correct env st frame spBase sret pSig ra
        stackW sretInit sigBytes hPc hSp hA0 hA1 hRa hAl hSpV hSpFit hSretAl hSretFit
        hSigAl hSigFit (by simpa only [Std.ExtHashMap.sep_assoc] using hMem)
    refine ⟨k, st',
      (CryptoRegionV2.word spBase 168 stackW').asSep ⋆
      (CryptoRegionV2.byte sret 65 sretOut).asSep ⋆
      (CryptoRegionV2.byte pSig 64 sigBytes).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep,
      hB, hL, hPc', by simpa only [Std.ExtHashMap.sep_assoc] using hMem',
      hSp'.trans hSp.symm, hCal, spBase, stackW', sretOut, sigBytes, hSp,
      by rw [hA0, hA1], hDisc, hCopy⟩

end

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_internalSignature_tryFrom_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_internalSignature_tryFrom_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.internalSigTryFromCallSpec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms internalSigTryFromCallSpec

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
