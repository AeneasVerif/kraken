/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core0Phase1Loop

/-!
# Core 0 Phase-0C Co-Z Table Construction (`P256.Verify4Bio.Core0Phase0C`)

Exact `CoreIoExec 0` verification of Core 0's Phase-0C Co-Z table construction (`0xbba..0xcc0`):
- Send `1Q` (`3, 0, x1Q, y1Q`) to C1/C2, fetch `RP`, run `bc_dblu`, `copy8`,
- 3× forward `bc_zaddu` + overlay store loop (`i = 0, 1, 2`),
- Send `Z_final` to C2, receive `dP` from C2, multiply by `constInv2PR3Words`,
- 3× backward `bc_bwd_norm` + send normalized `7Q, 5Q, 3Q` + update `invZ` (`j = 3, 2, 1`),
- Receive `u1, u2` from C2, send `0, 1, u1, u2` to C1, `wait_c1`, set `isInf := 1`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_getElem imemAgreeOutside readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

private theorem c0p0c_getSReg_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl

private theorem c0p0c_slots_write_hi {im0 im1 : Imem} {s : C0Slots} (hsm : s.inMem im0)
    (hag : imemAgreeOutside im0 im1 1016 1024) : s.inMem im1 := fun j => by
  have hjN := c0Slot_toNat (k := j.val) (by omega)
  exact (readWords_eq_of_agreeOutside hag (by omega) (by omega) (Or.inl (by omega))).trans (hsm j)

private theorem c0p0c_slots_set_agree {im0 im1 : Imem} {s : C0Slots} {d : Fin 8} {ws : L32}
    (hsm : s.inMem im0) (hag : imemAgreeOutside im0 im1 ((c0Slot d.val).toNat / 4)
      ((c0Slot d.val).toNat / 4 + 8)) (hrd : readWords im1 (c0Slot d.val) 8 = ws) :
    (setC0Slot s d ws).inMem im1 := fun j => by
  dsimp only [setC0Slot]
  by_cases hj : j = d
  · subst hj; simp only [↓reduceIte]; exact hrd
  · rw [ite_eq_right hj]
    exact (c0Slot_agree_ne (by omega) (by omega) (fun h => hj (Fin.ext h)) hag).trans (hsm j)

private theorem c0p0c_slots_set_mul {im0 im1 : Imem} {s : C0Slots} {d : Fin 8} {ws : L32}
    (hd : d.val ≤ 6) (hsm : s.inMem im0)
    (hag : ∀ idx : BitVec 10,
      (idx.toNat < (c0Sp.toNat - 64) / 4 ∨ c0Sp.toNat / 4 ≤ idx.toNat) →
      (idx.toNat < (c0Slot d.val).toNat / 4 ∨ (c0Slot d.val).toNat / 4 + 8 ≤ idx.toNat) →
      im1.readWord idx = im0.readWord idx)
    (hrd : readWords im1 (c0Slot d.val) 8 = ws) :
    (setC0Slot s d ws).inMem im1 := fun j => by
  dsimp only [setC0Slot]
  by_cases hj : j = d
  · subst hj; simp only [↓reduceIte]; exact hrd
  · rw [ite_eq_right hj]
    exact (c0Slot_read_of_agree_mul hd (by omega) (fun h => hj (Fin.ext h)) hag).trans (hsm j)

private theorem c0p0c_slots_set_fetch {im0 im1 : Imem} {s : C0Slots} {d : Fin 8} {ws : L32}
    (hsm : s.inMem im0)
    (hag : ∀ idx : BitVec 10, idx.toNat ≠ 1016 →
      (idx.toNat < (c0Slot d.val).toNat / 4 ∨ (c0Slot d.val).toNat / 4 + 8 ≤ idx.toNat) →
      im1.readWord idx = im0.readWord idx)
    (hrd : readWords im1 (c0Slot d.val) 8 = ws) :
    (setC0Slot s d ws).inMem im1 := fun j => by
  dsimp only [setC0Slot]
  by_cases hj : j = d
  · subst hj; simp only [↓reduceIte]; exact hrd
  · rw [ite_eq_right hj]
    have hjN := c0Slot_toNat (k := j.val) (by omega)
    have hdN := c0Slot_toNat (k := d.val) (by omega)
    have hne : j.val ≠ d.val := fun h => hj (Fin.ext h)
    refine (List.ext_getElem (by simp [readWords_length]) fun i hi _ => ?_).trans (hsm j)
    rw [readWords_length] at hi
    rw [readWords_getElem im1 _ 8 i hi (by omega), readWords_getElem im0 _ 8 i hi (by omega)]
    have hidx : ((c0Slot j.val + w32 (4 * i)).extractLsb' 2 10).toNat =
      (c0Slot j.val).toNat / 4 + i := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
        Nat.shiftRight_eq_div_pow]; omega
    exact hag _ (by omega) (by omega)

private theorem c0p0c_valid_set {s : C0Slots} (hv : s.valid) (d : Fin 8) {ws : L32}
    (hL : ws.length = 8) (hLt : words32Nat ws < p256) : (setC0Slot s d ws).valid := fun j => by
  dsimp only [setC0Slot]
  by_cases hj : j = d
  · subst hj; simp only [↓reduceIte]; exact ⟨hL, hLt⟩
  · rw [ite_eq_right hj]; exact hv j

/-! ## 1. Certified Phase-0C Blocks -/

private noncomputable def p0cSend1QOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xbba, .imm .addi .x13 .x0 3, 2), (0xbbc, .fifoPush 0 .x13, 2), (0xbbe, .fifoPushZero 0, 2)]
private noncomputable def p0cFetchRPOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xbc8, .imm .addi .x10 .x2 0x40, 2), (0xbca, .imm .addi .x11 .x0 1, 2)]
private noncomputable def p0cDbluPtrOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xbce, .imm .auipc .x10 .x0 0, 4), (0xbd2, .imm .addi .x10 .x10 450, 4)]
private noncomputable def p0cCopyOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xbd8, .imm .addi .x10 .x2 0x40, 2), (0xbda, .imm .addi .x11 .x2 0xc0, 2)]
private noncomputable def p0cInitIOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xbde, .sw .x0 .x2 0x12c, 4)]
private noncomputable def p0cZadduPtrOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xbe2, .imm .auipc .x10 .x0 0, 4), (0xbe6, .imm .addi .x10 .x10 462, 4)]
private noncomputable def p0cSt1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xbec, .lw .x14 .x2 0x12c, 4), (0xbf0, .imm .slli .x11 .x14 1, 4),
   (0xbf4, .imm .addi .x10 .x2 0x40, 2)]
private noncomputable def p0cSt2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xbf8, .lw .x14 .x2 0x12c, 4), (0xbfc, .imm .slli .x11 .x14 1, 4),
   (0xc00, .imm .addi .x11 .x11 1, 2), (0xc02, .imm .addi .x10 .x2 0x60, 2)]
private noncomputable def p0cLwIOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc06, .lw .x14 .x2 0x12c, 4)]
private noncomputable def p0cStHOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc0c, .imm .addi .x11 .x14 5, 4), (0xc10, .imm .addi .x10 .x2 0xa0, 2)]
private noncomputable def p0cIncIOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc14, .lw .x14 .x2 0x12c, 4), (0xc18, .imm .addi .x14 .x14 1, 2),
   (0xc1a, .sw .x14 .x2 0x12c, 4), (0xc1e, .imm .addi .x13 .x0 3, 2)]
private noncomputable def p0cFetchInvOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc2c, .imm .addi .x10 .x2 0xa0, 2), (0xc2e, .imm .addi .x11 .x0 4, 2)]
private noncomputable def p0cMulInvOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc32, .imm .addi .x10 .x2 0x80, 2), (0xc34, .imm .addi .x11 .x2 0x80, 2),
   (0xc36, .imm .addi .x12 .x2 0xa0, 2)]
private noncomputable def p0cInitJOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc3a, .imm .addi .x14 .x0 3, 2), (0xc3c, .sw .x14 .x2 0x12c, 4)]
private noncomputable def p0cBwdLw1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xc40, .lw .x14 .x2 0x12c, 4)]
private noncomputable def p0cBwdSub1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xc44, .imm .addi .x11 .x14 (-1), 4)]
private noncomputable def p0cBwdSh1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xc48, .imm .slli .x11 .x11 1, 2), (0xc4a, .bin .add .x10 .x0 .x2, 2)]
private noncomputable def p0cBwdLw2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xc4e, .lw .x14 .x2 0x12c, 4)]
private noncomputable def p0cBwdSub2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xc52, .imm .addi .x11 .x14 (-1), 4)]
private noncomputable def p0cBwdSh2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xc56, .imm .slli .x11 .x11 1, 2), (0xc58, .imm .addi .x11 .x11 1, 2),
   (0xc5a, .imm .addi .x10 .x2 0x20, 2)]
private noncomputable def p0cBwdPtrOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc5e, .imm .auipc .x10 .x0 0, 4), (0xc62, .imm .addi .x10 .x10 368, 4)]
private noncomputable def p0cBwdHdrOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc68, .lw .x14 .x2 0x12c, 4), (0xc6c, .imm .addi .x13 .x0 3, 2),
   (0xc6e, .fifoPush 0 .x13, 2), (0xc70, .fifoPush 0 .x14, 2)]
private noncomputable def p0cBwdChkOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc7a, .lw .x14 .x2 0x12c, 4), (0xc7e, .imm .addi .x13 .x0 1, 2)]
private noncomputable def p0cBwdLdHOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc84, .imm .addi .x11 .x14 4, 4), (0xc88, .imm .addi .x10 .x2 0xa0, 2)]
private noncomputable def p0cBwdMulHOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc8c, .imm .addi .x10 .x2 0x80, 2), (0xc8e, .imm .addi .x11 .x2 0x80, 2),
   (0xc90, .imm .addi .x12 .x2 0xa0, 2)]
private noncomputable def p0cBwdLw3Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xc94, .lw .x14 .x2 0x12c, 4)]
private noncomputable def p0cBwdDecOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc98, .imm .addi .x14 .x14 (-1), 2)]
private noncomputable def p0cBwdSwOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xc9a, .sw .x14 .x2 0x12c, 4)]
private noncomputable def p0cEndPushOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xca8, .fifoPushZero 0, 2), (0xcaa, .imm .addi .x13 .x0 1, 2),
   (0xcac, .fifoPush 0 .x13, 2)]
private noncomputable def p0cSetInfOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xcb8, .imm .addi .x13 .x0 1, 2), (0xcba, .sw .x13 .x2 0x130, 4), (0xcbe, .nop, 2)]

private theorem cert_p0cSend1Q : decodeMegaBlock 0 0xbba 3 = some p0cSend1QOps := by decide
private theorem cert_p0cP16X1 :
    decodeMegaBlock 0 0xbc0 1 = some [(0xbc0, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_p0cP16X1J : checkJalAt 0 0xbc2 .x1 (c0RelI64 0x8d4 0xbc2) 2 = true := by decide
private theorem cert_p0cP18Y1 :
    decodeMegaBlock 0 0xbc4 1 = some [(0xbc4, .imm .addi .x10 .x2 0x20, 2)] := by decide
private theorem cert_p0cP18Y1J : checkJalAt 0 0xbc6 .x1 (c0RelI64 0x8f8 0xbc6) 2 = true := by decide
private theorem cert_p0cFetchRP : decodeMegaBlock 0 0xbc8 2 = some p0cFetchRPOps := by decide
private theorem cert_p0cFetchRPJ : checkJalAt 0 0xbcc .x1 (c0RelI64 0x94c 0xbcc) 2 = true :=
    by decide
private theorem cert_p0cDbluPtr : decodeMegaBlock 0 0xbce 2 = some p0cDbluPtrOps := by decide
private theorem cert_p0cDbluJ : checkJalAt 0 0xbd6 .x1 (c0RelI64 0x984 0xbd6) 2 = true := by decide
private theorem cert_p0cCopy : decodeMegaBlock 0 0xbd8 2 = some p0cCopyOps := by decide
private theorem cert_p0cCopyJ : checkJalAt 0 0xbdc .x1 (c0RelI64 0x7b0 0xbdc) 2 = true := by decide
private theorem cert_p0cInitI : decodeMegaBlock 0 0xbde 1 = some p0cInitIOps := by decide
private theorem cert_p0cZadduPtr : decodeMegaBlock 0 0xbe2 2 = some p0cZadduPtrOps := by decide
private theorem cert_p0cZadduJ : checkJalAt 0 0xbea .x1 (c0RelI64 0x984 0xbea) 2 = true := by decide
private theorem cert_p0cSt1 : decodeMegaBlock 0 0xbec 3 = some p0cSt1Ops := by decide
private theorem cert_p0cSt1J : checkJalAt 0 0xbf6 .x1 (c0RelI64 0x964 0xbf6) 2 = true := by decide
private theorem cert_p0cSt2 : decodeMegaBlock 0 0xbf8 4 = some p0cSt2Ops := by decide
private theorem cert_p0cSt2J : checkJalAt 0 0xc04 .x1 (c0RelI64 0x964 0xc04) 2 = true := by decide
private theorem cert_p0cLwI : decodeMegaBlock 0 0xc06 1 = some p0cLwIOps := by decide
private theorem cert_p0cBrI0 : checkBranchAt 0 0xc0a 0 .x14 .x0 10 2 = true := by decide
private theorem cert_p0cStH : decodeMegaBlock 0 0xc0c 2 = some p0cStHOps := by decide
private theorem cert_p0cStHJ : checkJalAt 0 0xc12 .x1 (c0RelI64 0x964 0xc12) 2 = true := by decide
private theorem cert_p0cIncI : decodeMegaBlock 0 0xc14 4 = some p0cIncIOps := by decide
private theorem cert_p0cBrFwd : checkBranchAt 0 0xc20 2 .x14 .x13 (-62) 4 = true := by decide
private theorem cert_p0cPushZ :
    decodeMegaBlock 0 0xc24 1 = some [(0xc24, .imm .addi .x10 .x2 0x80, 2)] := by decide
private theorem cert_p0cPushZJ : checkJalAt 0 0xc26 .x1 (c0RelI64 0x8f8 0xc26) 2 = true := by decide
private theorem cert_p0cPopDP :
    decodeMegaBlock 0 0xc28 1 = some [(0xc28, .imm .addi .x10 .x2 0x80, 2)] := by decide
private theorem cert_p0cPopDPJ : checkJalAt 0 0xc2a .x1 (c0RelI64 0x91c 0xc2a) 2 = true := by decide
private theorem cert_p0cFetchInv : decodeMegaBlock 0 0xc2c 2 = some p0cFetchInvOps := by decide
private theorem cert_p0cFetchInvJ : checkJalAt 0 0xc30 .x1 (c0RelI64 0x94c 0xc30) 2 = true :=
    by decide
private theorem cert_p0cMulInv : decodeMegaBlock 0 0xc32 3 = some p0cMulInvOps := by decide
private theorem cert_p0cMulInvJ : checkJalAt 0 0xc38 .x1 (c0RelI64 0x942 0xc38) 2 = true :=
    by decide
private theorem cert_p0cInitJ : decodeMegaBlock 0 0xc3a 2 = some p0cInitJOps := by decide
private theorem cert_p0cBwdLw1 : decodeMegaBlock 0 0xc40 1 = some p0cBwdLw1Ops := by decide
private theorem cert_p0cBwdSub1 : decodeMegaBlock 0 0xc44 1 = some p0cBwdSub1Ops := by decide
private theorem cert_p0cBwdSh1 : decodeMegaBlock 0 0xc48 2 = some p0cBwdSh1Ops := by decide
private theorem cert_p0cBwdLd1J : checkJalAt 0 0xc4c .x1 (c0RelI64 0x96c 0xc4c) 2 = true :=
    by decide
private theorem cert_p0cBwdLw2 : decodeMegaBlock 0 0xc4e 1 = some p0cBwdLw2Ops := by decide
private theorem cert_p0cBwdSub2 : decodeMegaBlock 0 0xc52 1 = some p0cBwdSub2Ops := by decide
private theorem cert_p0cBwdSh2 : decodeMegaBlock 0 0xc56 3 = some p0cBwdSh2Ops := by decide
private theorem cert_p0cBwdLd2J : checkJalAt 0 0xc5c .x1 (c0RelI64 0x96c 0xc5c) 2 = true :=
    by decide
private theorem cert_p0cBwdPtr : decodeMegaBlock 0 0xc5e 2 = some p0cBwdPtrOps := by decide
private theorem cert_p0cBwdBcJ : checkJalAt 0 0xc66 .x1 (c0RelI64 0x984 0xc66) 2 = true := by decide
private theorem cert_p0cBwdHdr : decodeMegaBlock 0 0xc68 4 = some p0cBwdHdrOps := by decide
private theorem cert_p0cBwdPX :
    decodeMegaBlock 0 0xc72 1 = some [(0xc72, .imm .addi .x10 .x2 0x40, 2)] := by decide
private theorem cert_p0cBwdPXJ : checkJalAt 0 0xc74 .x1 (c0RelI64 0x8d4 0xc74) 2 = true := by decide
private theorem cert_p0cBwdPY :
    decodeMegaBlock 0 0xc76 1 = some [(0xc76, .imm .addi .x10 .x2 0x60, 2)] := by decide
private theorem cert_p0cBwdPYJ : checkJalAt 0 0xc78 .x1 (c0RelI64 0x8f8 0xc78) 2 = true := by decide
private theorem cert_p0cBwdChk : decodeMegaBlock 0 0xc7a 2 = some p0cBwdChkOps := by decide
private theorem cert_p0cBwdBr : checkBranchAt 0 0xc80 0 .x14 .x13 32 4 = true := by decide
private theorem cert_p0cBwdLdH : decodeMegaBlock 0 0xc84 2 = some p0cBwdLdHOps := by decide
private theorem cert_p0cBwdLdHJ : checkJalAt 0 0xc8a .x1 (c0RelI64 0x96c 0xc8a) 2 = true :=
    by decide
private theorem cert_p0cBwdMulH : decodeMegaBlock 0 0xc8c 3 = some p0cBwdMulHOps := by decide
private theorem cert_p0cBwdMulHJ : checkJalAt 0 0xc92 .x1 (c0RelI64 0x942 0xc92) 2 = true :=
    by decide
private theorem cert_p0cBwdLw3 : decodeMegaBlock 0 0xc94 1 = some p0cBwdLw3Ops := by decide
private theorem cert_p0cBwdDec : decodeMegaBlock 0 0xc98 1 = some p0cBwdDecOps := by decide
private theorem cert_p0cBwdSw : decodeMegaBlock 0 0xc9a 1 = some p0cBwdSwOps := by decide
private theorem cert_p0cBwdJmp : checkJalAt 0 0xc9e .x0 (c0RelI64 0xc40 0xc9e) 2 = true := by decide
private theorem cert_p0cPopU1 :
    decodeMegaBlock 0 0xca0 1 = some [(0xca0, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_p0cPopU1J : checkJalAt 0 0xca2 .x1 (c0RelI64 0x91c 0xca2) 2 = true := by decide
private theorem cert_p0cPopU2 :
    decodeMegaBlock 0 0xca4 1 = some [(0xca4, .imm .addi .x10 .x2 0x20, 2)] := by decide
private theorem cert_p0cPopU2J : checkJalAt 0 0xca6 .x1 (c0RelI64 0x91c 0xca6) 2 = true := by decide
private theorem cert_p0cEndPush : decodeMegaBlock 0 0xca8 3 = some p0cEndPushOps := by decide
private theorem cert_p0cPushU1 :
    decodeMegaBlock 0 0xcae 1 = some [(0xcae, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_p0cPushU1J : checkJalAt 0 0xcb0 .x1 (c0RelI64 0x8d4 0xcb0) 2 = true :=
    by decide
private theorem cert_p0cPushU2 :
    decodeMegaBlock 0 0xcb2 1 = some [(0xcb2, .imm .addi .x10 .x2 0x20, 2)] := by decide
private theorem cert_p0cPushU2J : checkJalAt 0 0xcb4 .x1 (c0RelI64 0x8d4 0xcb4) 2 = true :=
    by decide
private theorem cert_p0cEndWait : checkJalAt 0 0xcb6 .x1 (c0RelI64 0x89c 0xcb6) 2 = true :=
    by decide
private theorem cert_p0cSetInf : decodeMegaBlock 0 0xcb8 3 = some p0cSetInfOps := by decide

private theorem c0_bc_read_helper {prog : List (BitVec 16)} {addr : Nat}
    (heq : (List.range prog.length).map (fun i => rodataHalfAt 0 (addr + 2 * i)) = prog) :
    ∀ i (hi : i < prog.length), rodataHalfAt 0 (addr + 2 * i) = prog[i]'hi := by
  intro i hi
  have h := congrArg (fun l : List (BitVec 16) => l.getD i 0#16) heq
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some] at h
  exact h

private theorem c0_zaddu_opM : ∀ hw ∈ c0BcZaddu,
    (hw.toNat / 4096) % 16 ∈ ([0, 1, 2, 3, 15] : List Nat) := by
  intro hw h
  have h1 : c0BcZaddu.all (fun x => decide ((x.toNat / 4096) % 16 ∈ ([0, 1, 2, 3,
    15] : List Nat))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h1 hw h)
private theorem c0_zaddu_term : ∃ hw ∈ c0BcZaddu, (hw.toNat / 4096) % 16 = 15 :=
  ⟨0xf000#16, by decide, by decide⟩
private theorem c0_dblu_opM : ∀ hw ∈ c0BcDblu,
    (hw.toNat / 4096) % 16 ∈ ([0, 1, 2, 3, 15] : List Nat) := by
  intro hw h
  have h1 : c0BcDblu.all (fun x => decide ((x.toNat / 4096) % 16 ∈ ([0, 1, 2, 3, 15] : List Nat))) =
    true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h1 hw h)
private theorem c0_dblu_term : ∃ hw ∈ c0BcDblu, (hw.toNat / 4096) % 16 = 15 :=
  ⟨0xf000#16, by decide, by decide⟩
private theorem c0_bwd_opM : ∀ hw ∈ c0BcBwdNorm,
    (hw.toNat / 4096) % 16 ∈ ([0, 1, 2, 3, 15] : List Nat) := by
  intro hw h
  have h1 : c0BcBwdNorm.all (fun x => decide ((x.toNat / 4096) % 16 ∈ ([0, 1, 2, 3,
    15] : List Nat))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h1 hw h)
private theorem c0_bwd_term : ∃ hw ∈ c0BcBwdNorm, (hw.toNat / 4096) % 16 = 15 :=
  ⟨0xf000#16, by decide, by decide⟩

/-! ## 2. Forward `bc_zaddu` Iteration (`0xbe2..0xc24`) & Backward `bc_bwd_norm` Iteration
(`0xc40..0xca0`) -/

private theorem c0_p0c_fwd_iter_exec (idx : Nat) (hidx : idx < 3) (c0 : CSt) (im0 : Imem)
    (s : C0Slots) (hsv : s.validMask (fun i => decide (i.val ≠ 7))) (hsm : s.inMem im0)
    (hiM : im0.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 idx)
    (hpc : c0.pc = 0xbe2#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    let rZ := c0BcProgSpec c0BcZaddu s
    let ovlOps :=
      c0StOvlComm (w32 (2 * idx)) (rZ.2 ⟨2, by decide⟩) ++
      c0StOvlComm (w32 (2 * idx + 1)) (rZ.2 ⟨3, by decide⟩) ++
      (if idx = 0 then [] else c0StOvlComm (w32 (idx + 5)) (rZ.2 ⟨5, by decide⟩))
    ∃ tr c1 im1,
      commProj tr = rZ.1 ++ ovlOps ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = (if idx + 1 < 3 then 0xbe2#32 else 0xc24#32) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧ rZ.2.valid ∧ rZ.2.inMem im1 ∧
      im1.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 (idx + 1) ∧
      (∀ w : BitVec 10, 1008 ≤ w.toNat ∧ w.toNat < 1016 → im1.readWord w = im0.readWord w) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have h12cL : isLocalWordAddr (c0Sp + 0x12c#32) := by refine ⟨?_, ?_⟩ <;> decide
  have h12cS : isMegaStackWordAddr 0 (c0Sp + 0x12c#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  -- 1. c0_run_bc(bc_zaddu)
  let rP := evalMegaBlock p0cZadduPtrOps c0 im0 []
  have hblkP := coreIoExec_of_megaBlock 0 2 0xbe2 p0cZadduPtrOps cert_p0cZadduPtr c0 im0 []
    hpc hnt hnp hld (by simp [p0cZadduPtrOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkP
  have hpcP : rP.1.pc = 0xbea#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntP : rP.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpP : rP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hjBc := coreIoExec_jal_tgt 0 0xbea .x1 (c0RelI64 0x984 0xbea) 2 0x984#32 0xbec#32
    cert_p0cZadduJ (by decide) (by decide) (by decide) rP.1 im0 hpcP hntP hnpP hld
  let cJB := { setSReg rP.1 .x1 0xbec#32 with pc := 0x984#32 }
  have hBcRes := c0_run_bc_masked_exec c0BcZaddu 0x0db0 cJB im0 0xbec#32 s
    (fun i => decide (i.val ≠ 7))
    (by decide) (by decide) (by decide) (c0_bc_read_helper c0_bc_zaddu_eq) c0_zaddu_opM
      c0_zaddu_term
    (by decide) hsv hsm rfl (by simp only [cJB, setSReg_trapped, hntP]) (by simp only [cJB,
      setSReg_pendingWb, hnpP])
    hld (by simp only [cJB, rP, p0cZadduPtrOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, hsp])
    (by simp only [cJB, rP, p0cZadduPtrOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10, reduceCtorEq,
      ↓reduceIte, hpc, i64w (0 : Int64) 0#32, i64w (462 : Int64) 462#32]; decide)
    (by simp only [cJB, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  rcases hZeq : c0BcProgSpec c0BcZaddu s with ⟨cmZ, sZ⟩
  rw [hZeq] at hBcRes
  obtain ⟨trBc, cBc, imBc, hcmBc, hexBc, hpcBc, hntBc, hnpBc, hldBc, _, hspBc, hsZmV, hsmZ,
    hpresBc⟩ := hBcRes
  have hsZv : sZ.valid := fun i => hsZmV i (by
    have h : ∀ j : Fin 8, c0BcMaskOut c0BcZaddu (fun k => decide (k.val ≠ 7)) j = true := by decide
    exact h i)
  have hiBc : imBc.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 idx :=
    (hpresBc _ (Or.inr (by decide))).trans hiM
  -- 2. st_ovl(slot 2, 2*idx)
  let rS1 := evalMegaBlock p0cSt1Ops cBc imBc []
  have hblkS1 := coreIoExec_of_megaBlock 0 3 0xbec p0cSt1Ops cert_p0cSt1 cBc imBc []
    hpcBc hntBc hnpBc hldBc (by simp only [p0cSt1Ops, MegaBlockPre, MegaMiniPre, hspBc,
      i64w (0x12c : Int64) 0x12c#32, h12cL, and_self])
  dsimp only at hblkS1
  have hpcS1 : rS1.1.pc = 0xbf6#32 := by rw [evalMegaBlock_pc, hpcBc]; decide
  have hntS1 : rS1.1.trapped = false := (evalMegaBlock_trapped ..).trans hntBc
  have hnpS1 : rS1.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpBc
  have hjS1 := coreIoExec_jal_tgt 0 0xbf6 .x1 (c0RelI64 0x964 0xbf6) 2 0x964#32 0xbf8#32
    cert_p0cSt1J (by decide) (by decide) (by decide) rS1.1 imBc hpcS1 hntS1 hnpS1 hldBc
  let cJS1 := { setSReg rS1.1 .x1 0xbf8#32 with pc := 0x964#32 }
  have h2idx : w32 idx <<< (1 : Int64).toBitVec.toNat = w32 (2 * idx) := by
    match idx, hidx with | 0, _ | 1, _ | 2, _ => decide
  obtain ⟨trS1, cS1, hcmS1, hexS1, hpcS1', hntS1', hnpS1', _, hspS1⟩ :=
    c0_st_ovl_exec cJS1 imBc (c0Slot 2) (w32 (2 * idx)) 0xbf8#32 (sZ ⟨2, by decide⟩)
      (hsZv ⟨2, by decide⟩).1 (by decide) (by decide) (hsmZ ⟨2, by decide⟩) rfl
      (by simp only [cJS1, setSReg_trapped, hntS1]) (by simp only [cJS1, setSReg_pendingWb, hnpS1])
      hldBc (by simp only [cJS1, rS1, p0cSt1Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hspBc])
      (by simp only [cJS1, rS1, p0cSt1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10,
        getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hspBc,
        i64w (0x40 : Int64) 0x40#32]; decide)
      (by simp only [cJS1, rS1, p0cSt1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
        getSReg_setSReg_same _ hw11, getSReg_setSReg_same _ hw14, reduceCtorEq, ↓reduceIte, hspBc,
        i64w (0x12c : Int64) 0x12c#32, hiBc, h2idx])
      (by simp only [cJS1, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  -- 3. st_ovl(slot 3, 2*idx + 1)
  let rS2 := evalMegaBlock p0cSt2Ops cS1 imBc []
  have hblkS2 := coreIoExec_of_megaBlock 0 4 0xbf8 p0cSt2Ops cert_p0cSt2 cS1 imBc []
    hpcS1' hntS1' hnpS1' hldBc (by simp only [p0cSt2Ops, MegaBlockPre, MegaMiniPre, hspS1,
      i64w (0x12c : Int64) 0x12c#32, h12cL, and_self])
  dsimp only at hblkS2
  have hpcS2 : rS2.1.pc = 0xc04#32 := by rw [evalMegaBlock_pc, hpcS1']; decide
  have hntS2 : rS2.1.trapped = false := (evalMegaBlock_trapped ..).trans hntS1'
  have hnpS2 : rS2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpS1'
  have hjS2 := coreIoExec_jal_tgt 0 0xc04 .x1 (c0RelI64 0x964 0xc04) 2 0x964#32 0xc06#32
    cert_p0cSt2J (by decide) (by decide) (by decide) rS2.1 imBc hpcS2 hntS2 hnpS2 hldBc
  let cJS2 := { setSReg rS2.1 .x1 0xc06#32 with pc := 0x964#32 }
  have h2idx1 : w32 (2 * idx) + 1#32 = w32 (2 * idx + 1) := by
    match idx, hidx with | 0, _ | 1, _ | 2, _ => decide
  obtain ⟨trS2, cS2, hcmS2, hexS2, hpcS2', hntS2', hnpS2', _, hspS2⟩ :=
    c0_st_ovl_exec cJS2 imBc (c0Slot 3) (w32 (2 * idx + 1)) 0xc06#32 (sZ ⟨3, by decide⟩)
      (hsZv ⟨3, by decide⟩).1 (by decide) (by decide) (hsmZ ⟨3, by decide⟩) rfl
      (by simp only [cJS2, setSReg_trapped, hntS2]) (by simp only [cJS2, setSReg_pendingWb, hnpS2])
      hldBc (by simp only [cJS2, rS2, p0cSt2Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hspS1])
      (by simp only [cJS2, rS2, p0cSt2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10,
        getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hspS1,
        i64w (0x60 : Int64) 0x60#32]; decide)
      (by simp only [cJS2, rS2, p0cSt2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
        getSReg_setSReg_same _ hw11, getSReg_setSReg_same _ hw14, reduceCtorEq, ↓reduceIte, hspS1,
        i64w (0x12c : Int64) 0x12c#32, i64w (1 : Int64) 1#32, hiBc, h2idx, h2idx1])
      (by simp only [cJS2, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  -- 4. Optional st_ovl(slot 5, idx + 5) if idx ≠ 0 -> 0xc14
  let rLw := evalMegaBlock p0cLwIOps cS2 imBc []
  have hblkLw := coreIoExec_of_megaBlock 0 1 0xc06 p0cLwIOps cert_p0cLwI cS2 imBc []
    hpcS2' hntS2' hnpS2' hldBc (by simp only [p0cLwIOps, MegaBlockPre, MegaMiniPre, hspS2,
      i64w (0x12c : Int64) 0x12c#32, h12cL, and_self])
  dsimp only at hblkLw
  have hpcLw : rLw.1.pc = 0xc0a#32 := by rw [evalMegaBlock_pc, hpcS2']; decide
  have hntLw : rLw.1.trapped = false := (evalMegaBlock_trapped ..).trans hntS2'
  have hnpLw : rLw.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpS2'
  have h14Lw : getSReg rLw.1 .x14 = w32 idx := by
    simp only [rLw, p0cLwIOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_same _ hw14, hspS2, i64w (0x12c : Int64) 0x12c#32, hiBc]
  have h2Lw : getSReg rLw.1 .x2 = c0Sp := by
    simp only [rLw, p0cLwIOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hspS2]
  have hbrI0 := coreIoExec_branch_tgt 0 0xc0a 0 .x14 .x0 10 2 0xc14#32 0xc0c#32 cert_p0cBrI0
    (by decide) (by decide) (by decide) rLw.1 imBc hpcLw hntLw hnpLw hldBc
  obtain ⟨trH, cH, hcmH, hexH, hpcH, hntH, hnpH, hspH⟩ :
      ∃ trH cH,
        commProj trH = (if idx = 0 then [] else c0StOvlComm (w32 (idx + 5)) (sZ ⟨5, by decide⟩)) ∧
        CoreIoExec 0 trH (fun c im => c = rLw.1 ∧ im = imBc) (fun c im => c = cH ∧ im = imBc) ∧
        cH.pc = 0xc14#32 ∧ cH.trapped = false ∧ cH.pendingWb = none ∧ getSReg cH .x2 = c0Sp := by
    by_cases h0 : idx = 0
    · subst h0
      have hcT : branchCond 0 (getSReg rLw.1 .x14) (getSReg rLw.1 .x0) = true := by
        rw [h14Lw, c0p0c_getSReg_x0]; rfl
      have hbr' : CoreIoExec 0 [(0xc0a#32, .pure)] (fun c im => c = rLw.1 ∧ im = imBc)
          (fun c im => c = { rLw.1 with pc := 0xc14#32 } ∧ im = imBc ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcT] using hbrI0
      exact ⟨_, { rLw.1 with pc := 0xc14#32 }, rfl,
        hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩), rfl, hntLw, hnpLw,
        by rw [getSReg_with_pc]; exact h2Lw⟩
    · have hcF : branchCond 0 (getSReg rLw.1 .x14) (getSReg rLw.1 .x0) = false := by
        rw [h14Lw, c0p0c_getSReg_x0]
        rcases (by omega : idx = 1 ∨ idx = 2) with rfl | rfl <;> decide
      have hbr' : CoreIoExec 0 [(0xc0a#32, .pure)] (fun c im => c = rLw.1 ∧ im = imBc)
          (fun c im => c = { rLw.1 with pc := 0xc0c#32 } ∧ im = imBc ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcF] using hbrI0
      let rSH := evalMegaBlock p0cStHOps { rLw.1 with pc := 0xc0c#32 } imBc []
      have hblkSH := coreIoExec_of_megaBlock 0 2 0xc0c p0cStHOps cert_p0cStH
        { rLw.1 with pc := 0xc0c#32 } imBc [] rfl hntLw hnpLw hldBc
        (by simp [p0cStHOps, MegaBlockPre, MegaMiniPre])
      dsimp only at hblkSH
      have hpcSH : rSH.1.pc = 0xc12#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
      have hntSH : rSH.1.trapped = false := (evalMegaBlock_trapped ..).trans hntLw
      have hnpSH : rSH.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpLw
      have hjSH := coreIoExec_jal_tgt 0 0xc12 .x1 (c0RelI64 0x964 0xc12) 2 0x964#32 0xc14#32
        cert_p0cStHJ (by decide) (by decide) (by decide) rSH.1 imBc hpcSH hntSH hnpSH hldBc
      let cJSH := { setSReg rSH.1 .x1 0xc14#32 with pc := 0x964#32 }
      have hidx5 : w32 idx + 5#32 = w32 (idx + 5) := by
        match idx, hidx with | 0, _ | 1, _ | 2, _ => decide
      obtain ⟨trSH, cSH, hcmSH, hexSH, hpcSH', hntSH', hnpSH', _, hspSH⟩ :=
        c0_st_ovl_exec cJSH imBc (c0Slot 5) (w32 (idx + 5)) 0xc14#32 (sZ ⟨5, by decide⟩)
          (hsZv ⟨5, by decide⟩).1 (by decide) (by decide) (hsmZ ⟨5, by decide⟩) rfl
          (by simp only [cJSH, setSReg_trapped, hntSH]) (by simp only [cJSH, setSReg_pendingWb,
            hnpSH])
          hldBc (by simp only [cJSH, rSH, p0cStHOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
            getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
            reduceCtorEq, ↓reduceIte, h2Lw])
          (by simp only [cJSH, rSH, p0cStHOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
            getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10,
            getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte, h2Lw,
            i64w (0xa0 : Int64) 0xa0#32]; decide)
          (by simp only [cJSH, rSH, p0cStHOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
            getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
            getSReg_setSReg_same _ hw11, reduceCtorEq, ↓reduceIte, h14Lw,
            i64w (5 : Int64) 5#32, hidx5])
          (by simp only [cJSH, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      refine ⟨_, cSH, ?_,
        (((hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
          (hblkSH.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hjSH.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hexSH.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)),
        hpcSH', hntSH', hnpSH', hspSH⟩
      rw [ite_eq_right h0]
      simp only [commProj_append, show commProj [(0xc0a#32, .pure)] = [] from rfl,
        show commProj (evalMegaBlock p0cStHOps { rLw.1 with pc := 0xc0c#32 } imBc []).2.2.2 =
          [] from rfl, show commProj [(0xc12#32, .pure)] = [] from rfl, hcmSH, List.nil_append]
  -- 5. Increment i, store to 0x12c(sp), branch blt i, 3, 0xbe2
  let rInc := evalMegaBlock p0cIncIOps cH imBc []
  have hblkInc := coreIoExec_of_megaBlock 0 4 0xc14 p0cIncIOps cert_p0cIncI cH imBc []
    hpcH hntH hnpH hldBc (by simp only [p0cIncIOps, MegaBlockPre, MegaMiniPre, execMegaMini,
      getSReg_with_pc, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hspH,
      i64w (0x12c : Int64) 0x12c#32, h12cL, h12cS, and_self])
  dsimp only at hblkInc
  have hidx1 : w32 idx + 1#32 = w32 (idx + 1) := by
    match idx, hidx with | 0, _ | 1, _ | 2, _ => decide
  let imEnd := imBc.writeWord ((c0Sp + 0x12c#32).extractLsb' 2 10) (w32 (idx + 1))
  have himEnd : rInc.2.1 = imEnd := by
    simp only [rInc, p0cIncIOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw14, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hspH,
      i64w (0x12c : Int64) 0x12c#32, i64w (1 : Int64) 1#32, hiBc, hidx1, imEnd]
  have hagEnd : imemAgreeOutside imBc imEnd 1019 1020 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 0x12c#32) (by decide) (by decide) (by decide)
  have hldEnd : MegaImemLoaded 0 imEnd := megaImemLoaded_writeWord_stack hldBc h12cS
  have hpcInc : rInc.1.pc = 0xc20#32 := by rw [evalMegaBlock_pc, hpcH]; decide
  have hntInc : rInc.1.trapped = false := (evalMegaBlock_trapped ..).trans hntH
  have hnpInc : rInc.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpH
  have h14Inc : getSReg rInc.1 .x14 = w32 (idx + 1) := by
    simp only [rInc, p0cIncIOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_same _ hw14, reduceCtorEq, ↓reduceIte, hspH,
      i64w (0x12c : Int64) 0x12c#32, i64w (1 : Int64) 1#32, hiBc, hidx1]
  have h13Inc : getSReg rInc.1 .x13 = 3#32 := by
    simp only [rInc, p0cIncIOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw13, c0p0c_getSReg_x0, BitVec.zero_add, i64w (3 : Int64) 3#32]
  have h2Inc : getSReg rInc.1 .x2 = c0Sp := by
    simp only [rInc, p0cIncIOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hspH]
  have hbrF := coreIoExec_branch_tgt 0 0xc20 2 .x14 .x13 (-62) 4 0xbe2#32 0xc24#32 cert_p0cBrFwd
    (by decide) (by decide) (by decide) rInc.1 imEnd hpcInc hntInc hnpInc hldEnd
  have hbcEq : branchCond 2 (getSReg rInc.1 .x14) (getSReg rInc.1 .x13) = decide (idx + 1 < 3) := by
    rw [h14Inc, h13Inc]
    rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2) with rfl | rfl | rfl <;> decide
  let cNext := { rInc.1 with pc := if idx + 1 < 3 then 0xbe2#32 else 0xc24#32 }
  have hbrF' : CoreIoExec 0 [(0xc20#32, .pure)] (fun c im => c = rInc.1 ∧ im = imEnd)
      (fun c im => c = cNext ∧ im = imEnd ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) := by
    have h1 := hbrF; rw [hbcEq] at h1
    by_cases hlt : idx + 1 < 3 <;> simpa [hlt, cNext] using h1
  have hexAll : CoreIoExec 0 _ (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = cNext ∧ im = imEnd ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) :=
    (((((((((((hblkP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hjBc.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexBc.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkS1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjS1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexS1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkS2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjS2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexS2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkLw.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexH |>.trans
      (hblkInc.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himEnd ▸ h.2.1⟩))) |>.trans hbrF'
  refine ⟨_, cNext, imEnd, ?_, hexAll, rfl, hntInc, hnpInc, hldEnd,
    by rw [getSReg_with_pc]; exact h2Inc, hsZv,
    c0p0c_slots_write_hi hsmZ (imemAgreeOutside_mono hagEnd (by decide) (by decide)),
    WordMem.readWord_writeWord_same ..,
    fun w hw => by rw [hagEnd w (Or.inl (by omega)), hpresBc w (Or.inl hw)]⟩
  simp only [commProj_append, show commProj (evalMegaBlock p0cZadduPtrOps c0 im0 []).2.2.2 =
      [] from rfl, show commProj [(0xbea#32, .pure)] = [] from rfl, hcmBc,
    show commProj (evalMegaBlock p0cSt1Ops cBc imBc []).2.2.2 = [] from rfl,
    show commProj [(0xbf6#32, .pure)] = [] from rfl, hcmS1,
    show commProj (evalMegaBlock p0cSt2Ops cS1 imBc []).2.2.2 = [] from rfl,
    show commProj [(0xc04#32, .pure)] = [] from rfl, hcmS2,
    show commProj (evalMegaBlock p0cLwIOps cS2 imBc []).2.2.2 = [] from rfl, hcmH,
    show commProj (evalMegaBlock p0cIncIOps cH imBc []).2.2.2 = [] from rfl,
    show commProj [(0xc20#32, .pure)] = [] from rfl, List.nil_append, List.append_nil,
    List.append_assoc]

private theorem c0_p0c_bwd_iter_pre_exec (j : Nat) (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    (c0 : CSt) (im0 : Imem) (s : C0Slots) (xOvl yOvl : L32)
    (hsv : s.valid) (hsm : s.inMem im0)
    (hxL : xOvl.length = 8) (hxLt : words32Nat xOvl < p256)
    (hyL : yOvl.length = 8) (hyLt : words32Nat yOvl < p256)
    (hjM : im0.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 j)
    (hpc : c0.pc = 0xc40#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    let sIn := setC0Slot (setC0Slot s ⟨0, by decide⟩ xOvl) ⟨1, by decide⟩ yOvl
    let rN := c0BcProgSpec c0BcBwdNorm sIn
    ∃ tr cChk imBc,
      commProj tr =
        c0FetchComm 6#32 (w32 (2 * (j - 1))) xOvl ++
        c0FetchComm 6#32 (w32 (2 * (j - 1) + 1)) yOvl ++
        rN.1 ++ [.fifoPush 0 3#32, .fifoPush 0 (w32 j)] ++
        (rN.2 ⟨2, by decide⟩).map (.fifoPush 0) ++ (rN.2 ⟨3, by decide⟩).map (.fifoPush 2) ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = cChk ∧ im = imBc) ∧
      cChk.pc = 0xc80#32 ∧ cChk.trapped = false ∧ cChk.pendingWb = none ∧
      MegaImemLoaded 0 imBc ∧ getSReg cChk .x2 = c0Sp ∧
      getSReg cChk .x14 = w32 j ∧ getSReg cChk .x13 = 1#32 ∧
      rN.2.valid ∧ rN.2.inMem imBc ∧
      imBc.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 j ∧
      (∀ w : BitVec 10, 1008 ≤ w.toNat ∧ w.toNat < 1016 → imBc.readWord w = im0.readWord w) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have h12cL : isLocalWordAddr (c0Sp + 0x12c#32) := by refine ⟨?_, ?_⟩ <;> decide
  have hjm1 : w32 j + (-1 : Int64).toBitVec.setWidth 32 = w32 (j - 1) := by
    rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl <;> decide
  have h2jm1 : w32 (j - 1) <<< (1 : Int64).toBitVec.toNat = w32 (2 * (j - 1)) := by
    rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl <;> decide
  have h2jm1p1 : w32 (2 * (j - 1)) + 1#32 = w32 (2 * (j - 1) + 1) := by
    rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl <;> decide
  -- 1. Load xOvl -> slot 0 via ld_ovl(slot 0, 2*(j-1))
  let rL1 := evalMegaBlock p0cBwdLw1Ops c0 im0 []
  have hblkL1 := coreIoExec_of_megaBlock 0 1 0xc40 p0cBwdLw1Ops cert_p0cBwdLw1 c0 im0 []
    hpc hnt hnp hld (by simp only [p0cBwdLw1Ops, MegaBlockPre, MegaMiniPre, hsp,
      i64w (0x12c : Int64) 0x12c#32, h12cL, and_self])
  dsimp only at hblkL1
  have hpcL1 : rL1.1.pc = 0xc44#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntL1 : rL1.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpL1 : rL1.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h14L1 : getSReg rL1.1 .x14 = w32 j := by
    simp only [rL1, p0cBwdLw1Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_same _ hw14, hsp, i64w (0x12c : Int64) 0x12c#32, hjM]
  have h2L1 : getSReg rL1.1 .x2 = c0Sp := by
    simp only [rL1, p0cBwdLw1Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hsp]
  -- Isolated 1-op (-1 : Int64) block at 0xc44
  let rSub1 := evalMegaBlock p0cBwdSub1Ops rL1.1 im0 []
  have hblkSub1 := coreIoExec_of_megaBlock 0 1 0xc44 p0cBwdSub1Ops cert_p0cBwdSub1 rL1.1 im0 []
    hpcL1 hntL1 hnpL1 hld (by trivial)
  have htrSub1 : commProj rSub1.2.2.2 = [] := rfl
  have hpcSub1 : rSub1.1.pc = 0xc48#32 := by rw [evalMegaBlock_pc, hpcL1]; decide
  have h11Sub1 : getSReg rSub1.1 .x11 = w32 (j - 1) := by
    change getSReg { setSReg rL1.1 .x11 (getSReg rL1.1 .x14 + (-1 : Int64).toBitVec.setWidth 32)
      with pc := rL1.1.pc + 4#32 } .x11 = w32 (j - 1)
    rw [getSReg_with_pc, getSReg_setSReg_same _ hw11, h14L1, hjm1]
  have h2Sub1 : getSReg rSub1.1 .x2 = c0Sp := by
    change getSReg { setSReg rL1.1 .x11 _ with pc := _ } .x2 = c0Sp
    rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2L1]
  obtain ⟨cSub1, hcSub1⟩ : ∃ c, rSub1.1 = c := ⟨_, rfl⟩
  have hblkSub1' : CoreIoExec 0 rSub1.2.2.2 (fun c im => c = rL1.1 ∧ im = im0)
      (fun c im => c = cSub1 ∧ im = im0) :=
    hblkSub1.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcSub1 ▸ h.1, h.2.1⟩)
  rw [hcSub1] at hpcSub1 h11Sub1 h2Sub1
  have hntSub1 : cSub1.trapped = false := hcSub1 ▸ (evalMegaBlock_trapped ..).trans hntL1
  have hnpSub1 : cSub1.pendingWb = none := hcSub1 ▸ (evalMegaBlock_pendingWb ..).trans hnpL1
  let rSh1 := evalMegaBlock p0cBwdSh1Ops cSub1 im0 []
  have hblkSh1 := coreIoExec_of_megaBlock 0 2 0xc48 p0cBwdSh1Ops cert_p0cBwdSh1 cSub1 im0 []
    hpcSub1 hntSub1 hnpSub1 hld (by simp [p0cBwdSh1Ops, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkSh1
  have hpcSh1 : rSh1.1.pc = 0xc4c#32 := by rw [evalMegaBlock_pc, hpcSub1]; decide
  have hntSh1 : rSh1.1.trapped = false := (evalMegaBlock_trapped ..).trans hntSub1
  have hnpSh1 : rSh1.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpSub1
  have hjLd1 := coreIoExec_jal_tgt 0 0xc4c .x1 (c0RelI64 0x96c 0xc4c) 2 0x96c#32 0xc4e#32
    cert_p0cBwdLd1J (by decide) (by decide) (by decide) rSh1.1 im0 hpcSh1 hntSh1 hnpSh1 hld
  let cJL1 := { setSReg rSh1.1 .x1 0xc4e#32 with pc := 0x96c#32 }
  obtain ⟨trLd1, cLd1, im1, hcmLd1, hexLd1, hpcLd1, hntLd1, hnpLd1, hld1, hag1, hrdX1, _, hspLd1⟩ :=
    c0_ld_ovl_exec cJL1 im0 (c0Slot 0) (w32 (2 * (j - 1))) 0xc4e#32 xOvl hxL
      (by decide) (by decide) (by decide) rfl
      (by simp only [cJL1, setSReg_trapped, hntSh1]) (by simp only [cJL1, setSReg_pendingWb,
        hnpSh1])
      hld (by simp only [cJL1, rSh1, p0cBwdSh1Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
        reduceCtorEq, ↓reduceIte, h2Sub1])
      (by simp only [cJL1, rSh1, p0cBwdSh1Ops, evalMegaBlock, execMegaMini, evalMegaBinOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10,
        getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte, c0p0c_getSReg_x0, h2Sub1,
        BitVec.zero_add]; rfl)
      (by simp only [cJL1, rSh1, p0cBwdSh1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
        getSReg_setSReg_same _ hw11, reduceCtorEq, ↓reduceIte, h11Sub1, h2jm1])
      (by simp only [cJL1, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hjM1 : im1.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 j := by
    rw [hag1 _ (by decide) (Or.inr (by decide))]; exact hjM
  -- 2. Load yOvl -> slot 1 via ld_ovl(slot 1, 2*(j-1) + 1)
  let rL2 := evalMegaBlock p0cBwdLw2Ops cLd1 im1 []
  have hblkL2 := coreIoExec_of_megaBlock 0 1 0xc4e p0cBwdLw2Ops cert_p0cBwdLw2 cLd1 im1 []
    hpcLd1 hntLd1 hnpLd1 hld1 (by simp only [p0cBwdLw2Ops, MegaBlockPre, MegaMiniPre, hspLd1,
      i64w (0x12c : Int64) 0x12c#32, h12cL, and_self])
  dsimp only at hblkL2
  have hpcL2 : rL2.1.pc = 0xc52#32 := by rw [evalMegaBlock_pc, hpcLd1]; decide
  have hntL2 : rL2.1.trapped = false := (evalMegaBlock_trapped ..).trans hntLd1
  have hnpL2 : rL2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpLd1
  have h14L2 : getSReg rL2.1 .x14 = w32 j := by
    simp only [rL2, p0cBwdLw2Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_same _ hw14, hspLd1, i64w (0x12c : Int64) 0x12c#32, hjM1]
  have h2L2 : getSReg rL2.1 .x2 = c0Sp := by
    simp only [rL2, p0cBwdLw2Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hspLd1]
  -- Isolated 1-op (-1 : Int64) block at 0xc52
  let rSub2 := evalMegaBlock p0cBwdSub2Ops rL2.1 im1 []
  have hblkSub2 := coreIoExec_of_megaBlock 0 1 0xc52 p0cBwdSub2Ops cert_p0cBwdSub2 rL2.1 im1 []
    hpcL2 hntL2 hnpL2 hld1 (by trivial)
  have htrSub2 : commProj rSub2.2.2.2 = [] := rfl
  have hpcSub2 : rSub2.1.pc = 0xc56#32 := by rw [evalMegaBlock_pc, hpcL2]; decide
  have h11Sub2 : getSReg rSub2.1 .x11 = w32 (j - 1) := by
    change getSReg { setSReg rL2.1 .x11 (getSReg rL2.1 .x14 + (-1 : Int64).toBitVec.setWidth 32)
      with pc := rL2.1.pc + 4#32 } .x11 = w32 (j - 1)
    rw [getSReg_with_pc, getSReg_setSReg_same _ hw11, h14L2, hjm1]
  have h2Sub2 : getSReg rSub2.1 .x2 = c0Sp := by
    change getSReg { setSReg rL2.1 .x11 _ with pc := _ } .x2 = c0Sp
    rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2L2]
  obtain ⟨cSub2, hcSub2⟩ : ∃ c, rSub2.1 = c := ⟨_, rfl⟩
  have hblkSub2' : CoreIoExec 0 rSub2.2.2.2 (fun c im => c = rL2.1 ∧ im = im1)
      (fun c im => c = cSub2 ∧ im = im1) :=
    hblkSub2.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcSub2 ▸ h.1, h.2.1⟩)
  rw [hcSub2] at hpcSub2 h11Sub2 h2Sub2
  have hntSub2 : cSub2.trapped = false := hcSub2 ▸ (evalMegaBlock_trapped ..).trans hntL2
  have hnpSub2 : cSub2.pendingWb = none := hcSub2 ▸ (evalMegaBlock_pendingWb ..).trans hnpL2
  let rSh2 := evalMegaBlock p0cBwdSh2Ops cSub2 im1 []
  have hblkSh2 := coreIoExec_of_megaBlock 0 3 0xc56 p0cBwdSh2Ops cert_p0cBwdSh2 cSub2 im1 []
    hpcSub2 hntSub2 hnpSub2 hld1 (by simp [p0cBwdSh2Ops, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkSh2
  have hpcSh2 : rSh2.1.pc = 0xc5c#32 := by rw [evalMegaBlock_pc, hpcSub2]; decide
  have hntSh2 : rSh2.1.trapped = false := (evalMegaBlock_trapped ..).trans hntSub2
  have hnpSh2 : rSh2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpSub2
  have hjLd2 := coreIoExec_jal_tgt 0 0xc5c .x1 (c0RelI64 0x96c 0xc5c) 2 0x96c#32 0xc5e#32
    cert_p0cBwdLd2J (by decide) (by decide) (by decide) rSh2.1 im1 hpcSh2 hntSh2 hnpSh2 hld1
  let cJL2 := { setSReg rSh2.1 .x1 0xc5e#32 with pc := 0x96c#32 }
  obtain ⟨trLd2, cLd2, im2, hcmLd2, hexLd2, hpcLd2, hntLd2, hnpLd2, hld2, hag2, hrdY2, _, hspLd2⟩ :=
    c0_ld_ovl_exec cJL2 im1 (c0Slot 1) (w32 (2 * (j - 1) + 1)) 0xc5e#32 yOvl hyL
      (by decide) (by decide) (by decide) rfl
      (by simp only [cJL2, setSReg_trapped, hntSh2]) (by simp only [cJL2, setSReg_pendingWb,
        hnpSh2])
      hld1 (by simp only [cJL2, rSh2, p0cBwdSh2Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
        reduceCtorEq, ↓reduceIte, h2Sub2])
      (by simp only [cJL2, rSh2, p0cBwdSh2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10,
        getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte, h2Sub2,
        i64w (0x20 : Int64) 0x20#32]; decide)
      (by simp only [cJL2, rSh2, p0cBwdSh2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
        getSReg_setSReg_same _ hw11, reduceCtorEq, ↓reduceIte, h11Sub2, i64w (1 : Int64) 1#32,
        h2jm1, h2jm1p1])
      (by simp only [cJL2, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  let sIn := setC0Slot (setC0Slot s ⟨0, by decide⟩ xOvl) ⟨1, by decide⟩ yOvl
  have hsInV : sIn.valid := c0p0c_valid_set (c0p0c_valid_set hsv ⟨0, by decide⟩ hxL hxLt) ⟨1,
    by decide⟩ hyL hyLt
  have hsInM : sIn.inMem im2 :=
    c0p0c_slots_set_fetch (c0p0c_slots_set_fetch hsm hag1 hrdX1) hag2 hrdY2
  have hjM2 : im2.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 j := by
    rw [hag2 _ (by decide) (Or.inr (by decide))]; exact hjM1
  -- 3. c0_run_bc(bc_bwd_norm)
  let rPtr := evalMegaBlock p0cBwdPtrOps cLd2 im2 []
  have hblkPtr := coreIoExec_of_megaBlock 0 2 0xc5e p0cBwdPtrOps cert_p0cBwdPtr cLd2 im2 []
    hpcLd2 hntLd2 hnpLd2 hld2 (by simp [p0cBwdPtrOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkPtr
  have hpcPtr : rPtr.1.pc = 0xc66#32 := by rw [evalMegaBlock_pc, hpcLd2]; decide
  have hntPtr : rPtr.1.trapped = false := (evalMegaBlock_trapped ..).trans hntLd2
  have hnpPtr : rPtr.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpLd2
  have hjBc := coreIoExec_jal_tgt 0 0xc66 .x1 (c0RelI64 0x984 0xc66) 2 0x984#32 0xc68#32
    cert_p0cBwdBcJ (by decide) (by decide) (by decide) rPtr.1 im2 hpcPtr hntPtr hnpPtr hld2
  let cJB := { setSReg rPtr.1 .x1 0xc68#32 with pc := 0x984#32 }
  have hBcRes := c0_run_bc_exec c0BcBwdNorm 0x0dce cJB im2 0xc68#32 sIn
    (by decide) (by decide) (by decide) (c0_bc_read_helper c0_bc_bwd_norm_eq) c0_bwd_opM c0_bwd_term
    hsInV hsInM rfl (by simp only [cJB, setSReg_trapped, hntPtr])
    (by simp only [cJB, setSReg_pendingWb, hnpPtr]) hld2
    (by simp only [cJB, rPtr, p0cBwdPtrOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, hspLd2])
    (by simp only [cJB, rPtr, p0cBwdPtrOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10, reduceCtorEq,
      ↓reduceIte, hpcLd2, i64w (0 : Int64) 0#32, i64w (368 : Int64) 368#32]; decide)
    (by simp only [cJB, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  rcases hNeq : c0BcProgSpec c0BcBwdNorm sIn with ⟨cmN, sN⟩
  rw [hNeq] at hBcRes
  obtain ⟨trBc, cBc, imBc, hcmBc, hexBc, hpcBc, hntBc, hnpBc, hldBc, _, hspBc, hsmN, hpresBc⟩ :=
    hBcRes
  have hsNv : sN.valid := by
    have hv := (c0BcProgSpec_toFp c0BcBwdNorm sIn hsInV).1; rw [hNeq] at hv; exact hv
  have hjBcM : imBc.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 j :=
    (hpresBc _ (Or.inr (by decide))).trans hjM2
  -- 4. Push 3, j to F0; push16(slot 2 = xOut); push18(slot 3 = yOut); check j == 1
  let rHdr := evalMegaBlock p0cBwdHdrOps cBc imBc []
  have hblkHdr := coreIoExec_of_megaBlock 0 4 0xc68 p0cBwdHdrOps cert_p0cBwdHdr cBc imBc []
    hpcBc hntBc hnpBc hldBc (by simp only [p0cBwdHdrOps, MegaBlockPre, MegaMiniPre, hspBc,
      i64w (0x12c : Int64) 0x12c#32, h12cL, and_self])
  dsimp only at hblkHdr
  have hpcHdr : rHdr.1.pc = 0xc72#32 := by rw [evalMegaBlock_pc, hpcBc]; decide
  have hntHdr : rHdr.1.trapped = false := (evalMegaBlock_trapped ..).trans hntBc
  have hnpHdr : rHdr.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpBc
  have h2Hdr : getSReg rHdr.1 .x2 = c0Sp := by
    simp only [rHdr, p0cBwdHdrOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hspBc]
  have hcmHdr : commProj rHdr.2.2.2 = [.fifoPush 0 3#32, .fifoPush 0 (w32 j)] := by
    simp only [rHdr, p0cBwdHdrOps, evalMegaBlock, execMegaMini, evalMegaImmOp, commProj,
      BioIoOp.isComm, ↓reduceIte, Bool.false_eq_true, getSReg_with_pc, getSReg_setSReg_same _ hw13,
      getSReg_setSReg_same _ hw14, getSReg_setSReg_ite _ hw13, reduceCtorEq, hspBc,
        c0p0c_getSReg_x0,
      BitVec.zero_add, i64w (0x12c : Int64) 0x12c#32, i64w (3 : Int64) 3#32, hjBcM]
  obtain ⟨trPX, cPX, hcmPX, hexPX, hpcPX, hntPX, hnpPX, hspPX⟩ :=
    c0_call_1arg_push_exec 0xc72 2 0 (by decide) (Or.inl ⟨rfl,
      by decide⟩) (.imm .addi .x10 .x2 0x40)
      cert_p0cBwdPX (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaImmOp, hsp, hpc,
          i64w (0x40 : Int64) 0x40#32,
          show c0Sp + 0x40#32 = c0Slot 2 from by decide,
            show (0xc72#32 : W32) + 2#32 = 0xc74#32 from rfl])
      0x8d4 rfl cert_p0cBwdPXJ (by decide) (by decide) rHdr.1 imBc (sN ⟨2, by decide⟩)
      (hsNv ⟨2, by decide⟩).1 (hsmN ⟨2, by decide⟩) hpcHdr hntHdr hnpHdr hldBc h2Hdr
  obtain ⟨trPY, cPY, hcmPY, hexPY, hpcPY, hntPY, hnpPY, hspPY⟩ :=
    c0_call_1arg_push_exec 0xc76 3 2 (by decide) (Or.inr ⟨rfl,
      by decide⟩) (.imm .addi .x10 .x2 0x60)
      cert_p0cBwdPY (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaImmOp, hsp, hpc,
          i64w (0x60 : Int64) 0x60#32,
          show c0Sp + 0x60#32 = c0Slot 3 from by decide,
            show (0xc76#32 : W32) + 2#32 = 0xc78#32 from rfl])
      0x8f8 rfl cert_p0cBwdPYJ (by decide) (by decide) cPX imBc (sN ⟨3, by decide⟩)
      (hsNv ⟨3, by decide⟩).1 (hsmN ⟨3, by decide⟩) hpcPX hntPX hnpPX hldBc hspPX
  let rChk := evalMegaBlock p0cBwdChkOps cPY imBc []
  have hblkChk := coreIoExec_of_megaBlock 0 2 0xc7a p0cBwdChkOps cert_p0cBwdChk cPY imBc []
    hpcPY hntPY hnpPY hldBc (by simp only [p0cBwdChkOps, MegaBlockPre, MegaMiniPre, hspPY,
      i64w (0x12c : Int64) 0x12c#32, h12cL, and_self])
  dsimp only at hblkChk
  have hpcChk : rChk.1.pc = 0xc80#32 := by rw [evalMegaBlock_pc, hpcPY]; decide
  have hntChk : rChk.1.trapped = false := (evalMegaBlock_trapped ..).trans hntPY
  have hnpChk : rChk.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpPY
  have h14Chk : getSReg rChk.1 .x14 = w32 j := by
    simp only [rChk, p0cBwdChkOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_same _ hw14, reduceCtorEq, ↓reduceIte, hspPY,
      i64w (0x12c : Int64) 0x12c#32, hjBcM]
  have h13Chk : getSReg rChk.1 .x13 = 1#32 := by
    simp only [rChk, p0cBwdChkOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw13, c0p0c_getSReg_x0, BitVec.zero_add, i64w (1 : Int64) 1#32]
  have h2Chk : getSReg rChk.1 .x2 = c0Sp := by
    simp only [rChk, p0cBwdChkOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hspPY]
  have hPreEx : CoreIoExec 0 _ (fun c im => c = c0 ∧ im = im0) (fun c im => c = rChk.1 ∧
    im = imBc) :=
    (((((((((((((((hblkL1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      hblkSub1').trans
      (hblkSh1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjLd1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexLd1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkL2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      hblkSub2').trans
      (hblkSh2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjLd2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexLd2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkPtr.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjBc.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexBc.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkHdr.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexPX.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))) |>.trans
      (hexPY.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans
      (hblkChk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))
  refine ⟨_, rChk.1, imBc, ?_, hPreEx, hpcChk, hntChk, hnpChk, hldBc, h2Chk, h14Chk, h13Chk,
    by rw [hNeq]; exact hsNv, by rw [hNeq]; exact hsmN, hjBcM,
    fun w hw => by
      have h0N : (c0Slot 0).toNat / 4 = 944 := by decide
      have h1N : (c0Slot 1).toNat / 4 = 952 := by decide
      rw [hpresBc w (Or.inl hw), hag2 w (by omega) (Or.inr (by omega)),
        hag1 w (by omega) (Or.inr (by omega))]⟩
  rw [hNeq]
  dsimp only [rHdr] at hcmHdr
  simp only [commProj_append,
    show commProj (evalMegaBlock p0cBwdLw1Ops c0 im0 []).2.2.2 = [] from rfl, htrSub1,
    show commProj (evalMegaBlock p0cBwdSh1Ops cSub1 im0 []).2.2.2 = [] from rfl,
    show commProj [(0xc4c#32, .pure)] = [] from rfl, hcmLd1,
    show commProj (evalMegaBlock p0cBwdLw2Ops cLd1 im1 []).2.2.2 = [] from rfl, htrSub2,
    show commProj (evalMegaBlock p0cBwdSh2Ops cSub2 im1 []).2.2.2 = [] from rfl,
    show commProj [(0xc5c#32, .pure)] = [] from rfl, hcmLd2,
    show commProj (evalMegaBlock p0cBwdPtrOps cLd2 im2 []).2.2.2 = [] from rfl,
    show commProj [(0xc66#32, .pure)] = [] from rfl, hcmBc, hcmHdr, hcmPX, hcmPY,
    show commProj (evalMegaBlock p0cBwdChkOps cPY imBc []).2.2.2 = [] from rfl,
    List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte,
    show (2 = 0) = False from by decide]

private theorem c0_p0c_bwd_iter_exec (j : Nat) (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    (c0 : CSt) (im0 : Imem) (s : C0Slots) (xOvl yOvl hOvl : L32)
    (hsv : s.valid) (hsm : s.inMem im0)
    (hxL : xOvl.length = 8) (hxLt : words32Nat xOvl < p256)
    (hyL : yOvl.length = 8) (hyLt : words32Nat yOvl < p256)
    (hhL : hOvl.length = 8) (hhLt : words32Nat hOvl < p256)
    (hjM : im0.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 j)
    (hpc : c0.pc = 0xc40#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    let sIn := setC0Slot (setC0Slot s ⟨0, by decide⟩ xOvl) ⟨1, by decide⟩ yOvl
    let rN := c0BcProgSpec c0BcBwdNorm sIn
    let xOut := rN.2 ⟨2, by decide⟩
    let yOut := rN.2 ⟨3, by decide⟩
    let invZNext := natToWords32 8 (montMul (words32Nat (rN.2 ⟨4, by decide⟩)) (words32Nat hOvl))
    let sEnd := if j = 1 then rN.2
      else setC0Slot (setC0Slot rN.2 ⟨5, by decide⟩ hOvl) ⟨4, by decide⟩ invZNext
    let tailOps := if j = 1 then []
      else c0FetchComm 6#32 (w32 (j + 4)) hOvl ++ c0P0MulComm (rN.2 ⟨4, by decide⟩) hOvl
    ∃ tr c1 im1,
      commProj tr =
        c0FetchComm 6#32 (w32 (2 * (j - 1))) xOvl ++
        c0FetchComm 6#32 (w32 (2 * (j - 1) + 1)) yOvl ++
        rN.1 ++ [.fifoPush 0 3#32, .fifoPush 0 (w32 j)] ++
        xOut.map (.fifoPush 0) ++ yOut.map (.fifoPush 2) ++ tailOps ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = (if j = 1 then 0xca0#32 else 0xc40#32) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧ sEnd.valid ∧ sEnd.inMem im1 ∧
      (j ≠ 1 → im1.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 (j - 1)) ∧
      (∀ w : BitVec 10, 1008 ≤ w.toNat ∧ w.toNat < 1016 → im1.readWord w = im0.readWord w) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have h12cL : isLocalWordAddr (c0Sp + 0x12c#32) := by refine ⟨?_, ?_⟩ <;> decide
  have h12cS : isMegaStackWordAddr 0 (c0Sp + 0x12c#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have hjm1 : w32 j + (-1 : Int64).toBitVec.setWidth 32 = w32 (j - 1) := by
    rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl <;> decide
  let sIn := setC0Slot (setC0Slot s ⟨0, by decide⟩ xOvl) ⟨1, by decide⟩ yOvl
  obtain ⟨trPre, cChk, imBc, hcmPre, hPreEx, hpcChk, hntChk, hnpChk, hldBc, h2Chk, h14Chk, h13Chk,
    hsNv, hsmN, hjBcM, hpresPre⟩ :=
    c0_p0c_bwd_iter_pre_exec j hj1 hj3 c0 im0 s xOvl yOvl hsv hsm hxL hxLt hyL hyLt hjM
      hpc hnt hnp hld hsp
  rcases hNeq : c0BcProgSpec c0BcBwdNorm sIn with ⟨cmN, sN⟩
  rw [hNeq] at hcmPre hsNv hsmN
  dsimp only at hcmPre hsNv hsmN
  have hbr := coreIoExec_branch_tgt 0 0xc80 0 .x14 .x13 32 4 0xca0#32 0xc84#32 cert_p0cBwdBr
    (by decide) (by decide) (by decide) cChk imBc hpcChk hntChk hnpChk hldBc
  by_cases hjEq1 : j = 1
  · subst hjEq1
    have hcT : branchCond 0 (getSReg cChk .x14) (getSReg cChk .x13) = true := by
      rw [h14Chk, h13Chk]
      rfl
    have hbr' : CoreIoExec 0 [(0xc80#32, .pure)] (fun c im => c = cChk ∧ im = imBc)
        (fun c im => c = { cChk with pc := 0xca0#32 } ∧ im = imBc ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcT] using hbr
    refine ⟨_, { cChk with pc := 0xca0#32 }, imBc, ?_, hPreEx.trans hbr', rfl, hntChk, hnpChk,
      hldBc, by rw [getSReg_with_pc]; exact h2Chk, by rw [hNeq]; exact hsNv,
      by rw [hNeq]; exact hsmN, fun h => absurd rfl h, hpresPre⟩
    rw [hNeq]
    simp only [commProj_append, hcmPre, show commProj [(0xc80#32, .pure)] = [] from rfl,
      List.append_nil, List.append_assoc, ↓reduceIte]
  · have hcF : branchCond 0 (getSReg cChk .x14) (getSReg cChk .x13) = false := by
      rw [h14Chk, h13Chk]
      rcases (by omega : j = 2 ∨ j = 3) with rfl | rfl <;> decide
    have hbr' : CoreIoExec 0 [(0xc80#32, .pure)] (fun c im => c = cChk ∧ im = imBc)
        (fun c im => c = { cChk with pc := 0xc84#32 } ∧ im = imBc ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcF] using hbr
    -- 5. ld_ovl(slot 5, j + 4) = hOvl; p0_mul(slot 4, slot 4, slot 5); j := j - 1; j 0xc40
    let rLH := evalMegaBlock p0cBwdLdHOps { cChk with pc := 0xc84#32 } imBc []
    have hblkLH := coreIoExec_of_megaBlock 0 2 0xc84 p0cBwdLdHOps cert_p0cBwdLdH
      { cChk with pc := 0xc84#32 } imBc [] rfl hntChk hnpChk hldBc
      (by simp [p0cBwdLdHOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkLH
    have hpcLH : rLH.1.pc = 0xc8a#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
    have hntLH : rLH.1.trapped = false := (evalMegaBlock_trapped ..).trans hntChk
    have hnpLH : rLH.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpChk
    have hjLH := coreIoExec_jal_tgt 0 0xc8a .x1 (c0RelI64 0x96c 0xc8a) 2 0x96c#32 0xc8c#32
      cert_p0cBwdLdHJ (by decide) (by decide) (by decide) rLH.1 imBc hpcLH hntLH hnpLH hldBc
    let cJLH := { setSReg rLH.1 .x1 0xc8c#32 with pc := 0x96c#32 }
    have hj4 : w32 j + 4#32 = w32 (j + 4) := by
      rcases (by omega : j = 2 ∨ j = 3) with rfl | rfl <;> decide
    obtain ⟨trLH, cLH, imLH, hcmLH, hexLH, hpcLH', hntLH', hnpLH', hldLH, hagLH, hrdH, _, hspLH⟩ :=
      c0_ld_ovl_exec cJLH imBc (c0Slot 5) (w32 (j + 4)) 0xc8c#32 hOvl hhL
        (by decide) (by decide) (by decide) rfl
        (by simp only [cJLH, setSReg_trapped, hntLH]) (by simp only [cJLH, setSReg_pendingWb,
          hnpLH])
        hldBc (by simp only [cJLH, rLH, p0cBwdLdHOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          reduceCtorEq, ↓reduceIte, h2Chk])
        (by simp only [cJLH, rLH, p0cBwdLdHOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10,
          getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte, h2Chk,
          i64w (0xa0 : Int64) 0xa0#32]; decide)
        (by simp only [cJLH, rLH, p0cBwdLdHOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
          getSReg_setSReg_same _ hw11, reduceCtorEq, ↓reduceIte, h14Chk, i64w (4 : Int64) 4#32,
            hj4])
        (by simp only [cJLH, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
    have hsmLH : (setC0Slot sN ⟨5, by decide⟩ hOvl).inMem imLH :=
      c0p0c_slots_set_fetch hsmN hagLH hrdH
    obtain ⟨trMs, cMs, hcmMs, hexMs, hpcMs, hntMs, hnpMs, h1Ms, h2Ms, h10Ms, h11Ms, h12Ms⟩ :=
      c0_call_setup3_exec 0xc8c 0xc92 0x942 0xc94 4 4 5 3 2 p0cBwdMulHOps cert_p0cBwdMulH
        (fun c im hpc hsp => by
          refine ⟨by simp [p0cBwdMulHOps, MegaBlockPre, MegaMiniPre], rfl,
            by rw [evalMegaBlock_pc, hpc]; decide, rfl, ?_, ?_, ?_, ?_⟩
          all_goals simp only [p0cBwdMulHOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
            getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
            getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hsp,
            i64w (0x80 : Int64) 0x80#32, i64w (0xa0 : Int64) 0xa0#32] <;> decide)
        cert_p0cBwdMulHJ (by decide) (by decide) (by decide) cLH imLH hpcLH' hntLH' hnpLH' hldLH
          hspLH
    obtain ⟨trM, cM, imM, hcmM, hexM, hpcM, hntM, hnpM, hldM, hagM, hrdInv, _, hspM⟩ :=
      c0_p0_mul_exec cMs imLH (c0Slot 4) (c0Slot 4) (c0Slot 5) 0xc94#32
        (sN ⟨4, by decide⟩) hOvl (hsNv ⟨4, by decide⟩).1 hhL (hsNv ⟨4, by decide⟩).2 hhLt
        hpcMs hntMs hnpMs hldLH h2Ms h1Ms (by decide) h10Ms h11Ms h12Ms
        (by decide) (by decide) (by decide) (by decide) (by decide) (hsmLH ⟨4,
          by decide⟩) (by decide)
        (by decide) (by decide) hrdH (by decide)
    let invZNext := natToWords32 8 (montMul (words32Nat (sN ⟨4, by decide⟩)) (words32Nat hOvl))
    have ⟨hinvL, hinvLt⟩ := c0_natToWords_lt (montMul_lt (words32Nat (sN ⟨4,
      by decide⟩)) (words32Nat hOvl))
    have hjMM : imM.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = w32 j := by
      rw [c0Word_agree_mul (by decide) hagM _ (by decide), hagLH _ (by decide) (Or.inr (by decide))]
      exact hjBcM
    -- lw a4, 0x12c(sp); addi a4, a4, -1 (isolated!); sw a4, 0x12c(sp); j 0xc40
    let rL3 := evalMegaBlock p0cBwdLw3Ops cM imM []
    have hblkL3 := coreIoExec_of_megaBlock 0 1 0xc94 p0cBwdLw3Ops cert_p0cBwdLw3 cM imM []
      hpcM hntM hnpM hldM (by simp only [p0cBwdLw3Ops, MegaBlockPre, MegaMiniPre, hspM,
        i64w (0x12c : Int64) 0x12c#32, h12cL, and_self])
    dsimp only at hblkL3
    have hpcL3 : rL3.1.pc = 0xc98#32 := by rw [evalMegaBlock_pc, hpcM]; decide
    have hntL3 : rL3.1.trapped = false := (evalMegaBlock_trapped ..).trans hntM
    have hnpL3 : rL3.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpM
    have h14L3 : getSReg rL3.1 .x14 = w32 j := by
      simp only [rL3, p0cBwdLw3Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_same _ hw14, hspM, i64w (0x12c : Int64) 0x12c#32, hjMM]
    have h2L3 : getSReg rL3.1 .x2 = c0Sp := by
      simp only [rL3, p0cBwdLw3Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hspM]
    let rDec := evalMegaBlock p0cBwdDecOps rL3.1 imM []
    have hblkDec := coreIoExec_of_megaBlock 0 1 0xc98 p0cBwdDecOps cert_p0cBwdDec rL3.1 imM []
      hpcL3 hntL3 hnpL3 hldM (by trivial)
    have htrDec : commProj rDec.2.2.2 = [] := rfl
    have hpcDec : rDec.1.pc = 0xc9a#32 := by rw [evalMegaBlock_pc, hpcL3]; decide
    have h14Dec : getSReg rDec.1 .x14 = w32 (j - 1) := by
      change getSReg { setSReg rL3.1 .x14 (getSReg rL3.1 .x14 + (-1 : Int64).toBitVec.setWidth 32)
        with pc := rL3.1.pc + 2#32 } .x14 = w32 (j - 1)
      rw [getSReg_with_pc, getSReg_setSReg_same _ hw14, h14L3, hjm1]
    have h2Dec : getSReg rDec.1 .x2 = c0Sp := by
      change getSReg { setSReg rL3.1 .x14 _ with pc := _ } .x2 = c0Sp
      rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2L3]
    obtain ⟨cDec, hcDec⟩ : ∃ c, rDec.1 = c := ⟨_, rfl⟩
    have hblkDec' : CoreIoExec 0 rDec.2.2.2 (fun c im => c = rL3.1 ∧ im = imM)
        (fun c im => c = cDec ∧ im = imM) :=
      hblkDec.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcDec ▸ h.1, h.2.1⟩)
    rw [hcDec] at hpcDec h14Dec h2Dec
    have hntDec : cDec.trapped = false := hcDec ▸ (evalMegaBlock_trapped ..).trans hntL3
    have hnpDec : cDec.pendingWb = none := hcDec ▸ (evalMegaBlock_pendingWb ..).trans hnpL3
    let rSw := evalMegaBlock p0cBwdSwOps cDec imM []
    have hblkSw := coreIoExec_of_megaBlock 0 1 0xc9a p0cBwdSwOps cert_p0cBwdSw cDec imM []
      hpcDec hntDec hnpDec hldM (by simp only [p0cBwdSwOps, MegaBlockPre, MegaMiniPre, h2Dec,
        i64w (0x12c : Int64) 0x12c#32, h12cS, and_self])
    dsimp only at hblkSw
    let imEnd := imM.writeWord ((c0Sp + 0x12c#32).extractLsb' 2 10) (w32 (j - 1))
    have himEnd : rSw.2.1 = imEnd := by
      simp only [rSw, p0cBwdSwOps, evalMegaBlock, execMegaMini, h2Dec, h14Dec,
        i64w (0x12c : Int64) 0x12c#32, imEnd]
    have hagEnd : imemAgreeOutside imM imEnd 1019 1020 :=
      imemAgreeOutside_writeWord_addr (a := c0Sp + 0x12c#32) (by decide) (by decide) (by decide)
    have hldEnd : MegaImemLoaded 0 imEnd := megaImemLoaded_writeWord_stack hldM h12cS
    have hpcSw : rSw.1.pc = 0xc9e#32 := by rw [evalMegaBlock_pc, hpcDec]; decide
    have hntSw : rSw.1.trapped = false := (evalMegaBlock_trapped ..).trans hntDec
    have hnpSw : rSw.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpDec
    have hjBk := coreIoExec_jal_tgt 0 0xc9e .x0 (c0RelI64 0xc40 0xc9e) 2 0xc40#32 0xca0#32
      cert_p0cBwdJmp (by decide) (by decide) (by decide) rSw.1 imEnd hpcSw hntSw hnpSw hldEnd
    have hexTail :=
      ((((((((((hPreEx.trans (hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hblkLH.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hjLH.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexLH.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexMs).trans
        (hexM.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hblkL3.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        hblkDec').trans
        (hblkSw.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himEnd ▸ h.2.1⟩))).trans hjBk)
    refine ⟨_, { rSw.1 with pc := 0xc40#32 }, imEnd, ?_, hexTail, (by rw [ite_eq_right hjEq1]),
      hntSw,
      hnpSw, hldEnd,
      (by simp only [rSw, p0cBwdSwOps, evalMegaBlock, execMegaMini, getSReg_with_pc, h2Dec]),
      (by rw [hNeq, ite_eq_right hjEq1]
          exact c0p0c_valid_set (c0p0c_valid_set hsNv ⟨5, by decide⟩ hhL hhLt) ⟨4,
            by decide⟩ hinvL hinvLt),
      (by rw [hNeq, ite_eq_right hjEq1]
          exact c0p0c_slots_write_hi (c0p0c_slots_set_mul (by decide) hsmLH hagM hrdInv)
            (imemAgreeOutside_mono hagEnd (by decide) (by decide))),
      fun _ => WordMem.readWord_writeWord_same ..,
      fun w hw => by
        have h5N : (c0Slot 5).toNat / 4 = 984 := by decide
        rw [hagEnd w (Or.inl (by omega)), c0Word_agree_mul (by decide) hagM w (by omega),
          hagLH w (by omega) (Or.inr (by omega)), hpresPre w hw]⟩
    rw [hNeq, ite_eq_right hjEq1]
    simp only [commProj_append, hcmPre,
      show commProj [(0xc80#32, .pure)] = [] from rfl,
      show commProj (evalMegaBlock p0cBwdLdHOps { cChk with pc := 0xc84#32 } imBc []).2.2.2 =
        [] from rfl, show commProj [(0xc8a#32, .pure)] = [] from rfl,
      hcmLH, hcmMs, hcmM,
      show commProj (evalMegaBlock p0cBwdLw3Ops cM imM []).2.2.2 = [] from rfl, htrDec,
      show commProj (evalMegaBlock p0cBwdSwOps cDec imM []).2.2.2 = [] from rfl,
      show commProj [(0xc9e#32, .pure)] = [] from rfl,
      List.nil_append, List.append_nil, List.append_assoc]

/-! ## 3. Complete Phase-0C Co-Z Table Construction (`0xbba..0xcc0`) -/

noncomputable def c0Phase0CSpec (qxM qyM dP u1 u2 : L32) (sInit : C0Slots) :
    List BioIoOp × L32 × L32 × L32 × L32 × L32 × L32 × L32 :=
  let s0 := setC0Slot (setC0Slot (setC0Slot sInit ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM)
    ⟨2, by decide⟩ constRPWords
  let rDblu := c0BcProgSpec c0BcDblu s0
  let sD := setC0Slot rDblu.2 ⟨2, by decide⟩ (rDblu.2 ⟨6, by decide⟩)
  let rZ0 := c0BcProgSpec c0BcZaddu sD
  let rZ1 := c0BcProgSpec c0BcZaddu rZ0.2
  let rZ2 := c0BcProgSpec c0BcZaddu rZ1.2
  let zFinal := rZ2.2 ⟨4, by decide⟩
  let invZ3 := natToWords32 8 (montMul (words32Nat dP) (words32Nat constInv2PR3Words))
  let sM0 := setC0Slot (setC0Slot rZ2.2 ⟨5, by decide⟩ constInv2PR3Words) ⟨4, by decide⟩ invZ3
  let sB3 := setC0Slot (setC0Slot sM0 ⟨0, by decide⟩ (rZ2.2 ⟨2, by decide⟩))
    ⟨1, by decide⟩ (rZ2.2 ⟨3, by decide⟩)
  let rN3 := c0BcProgSpec c0BcBwdNorm sB3
  let x7Q := rN3.2 ⟨2, by decide⟩
  let y7Q := rN3.2 ⟨3, by decide⟩
  let h3 := rZ2.2 ⟨5, by decide⟩
  let invZ2 := natToWords32 8 (montMul (words32Nat (rN3.2 ⟨4, by decide⟩)) (words32Nat h3))
  let sM2 := setC0Slot (setC0Slot rN3.2 ⟨5, by decide⟩ h3) ⟨4, by decide⟩ invZ2
  let sB2 := setC0Slot (setC0Slot sM2 ⟨0, by decide⟩ (rZ1.2 ⟨2, by decide⟩))
    ⟨1, by decide⟩ (rZ1.2 ⟨3, by decide⟩)
  let rN2 := c0BcProgSpec c0BcBwdNorm sB2
  let x5Q := rN2.2 ⟨2, by decide⟩
  let y5Q := rN2.2 ⟨3, by decide⟩
  let h2 := rZ1.2 ⟨5, by decide⟩
  let invZ1 := natToWords32 8 (montMul (words32Nat (rN2.2 ⟨4, by decide⟩)) (words32Nat h2))
  let sM1 := setC0Slot (setC0Slot rN2.2 ⟨5, by decide⟩ h2) ⟨4, by decide⟩ invZ1
  let sB1 := setC0Slot (setC0Slot sM1 ⟨0, by decide⟩ (rZ0.2 ⟨2, by decide⟩))
    ⟨1, by decide⟩ (rZ0.2 ⟨3, by decide⟩)
  let rN1 := c0BcProgSpec c0BcBwdNorm sB1
  let x3Q := rN1.2 ⟨2, by decide⟩
  let y3Q := rN1.2 ⟨3, by decide⟩
  let ops :=
    [.fifoPush 0 3#32, .fifoPush 0 0#32] ++ qxM.map (.fifoPush 0) ++ qyM.map (.fifoPush 2) ++
    c0FetchComm 4#32 1#32 constRPWords ++ rDblu.1 ++
    rZ0.1 ++ c0StOvlComm 0#32 (rZ0.2 ⟨2, by decide⟩) ++ c0StOvlComm 1#32 (rZ0.2 ⟨3, by decide⟩) ++
    rZ1.1 ++ c0StOvlComm 2#32 (rZ1.2 ⟨2, by decide⟩) ++ c0StOvlComm 3#32 (rZ1.2 ⟨3, by decide⟩) ++
      c0StOvlComm 6#32 h2 ++
    rZ2.1 ++ c0StOvlComm 4#32 (rZ2.2 ⟨2, by decide⟩) ++ c0StOvlComm 5#32 (rZ2.2 ⟨3, by decide⟩) ++
      c0StOvlComm 7#32 h3 ++
    zFinal.map (.fifoPush 2) ++ dP.map (.fifoPop 3) ++
    c0FetchComm 4#32 4#32 constInv2PR3Words ++ c0P0MulComm dP constInv2PR3Words ++
    c0FetchComm 6#32 4#32 (rZ2.2 ⟨2, by decide⟩) ++ c0FetchComm 6#32 5#32 (rZ2.2 ⟨3, by decide⟩) ++
      rN3.1 ++ [.fifoPush 0 3#32, .fifoPush 0 3#32] ++ x7Q.map (.fifoPush 0) ++
        y7Q.map (.fifoPush 2) ++
      c0FetchComm 6#32 7#32 h3 ++ c0P0MulComm (rN3.2 ⟨4, by decide⟩) h3 ++
    c0FetchComm 6#32 2#32 (rZ1.2 ⟨2, by decide⟩) ++ c0FetchComm 6#32 3#32 (rZ1.2 ⟨3, by decide⟩) ++
      rN2.1 ++ [.fifoPush 0 3#32, .fifoPush 0 2#32] ++ x5Q.map (.fifoPush 0) ++
        y5Q.map (.fifoPush 2) ++
      c0FetchComm 6#32 6#32 h2 ++ c0P0MulComm (rN2.2 ⟨4, by decide⟩) h2 ++
    c0FetchComm 6#32 0#32 (rZ0.2 ⟨2, by decide⟩) ++ c0FetchComm 6#32 1#32 (rZ0.2 ⟨3, by decide⟩) ++
      rN1.1 ++ [.fifoPush 0 3#32, .fifoPush 0 1#32] ++ x3Q.map (.fifoPush 0) ++
        y3Q.map (.fifoPush 2) ++
    u1.map (.fifoPop 3) ++ u2.map (.fifoPop 3) ++
    [.fifoPush 0 0#32, .fifoPush 0 1#32] ++ u1.map (.fifoPush 0) ++ u2.map (.fifoPush 0) ++
    c0WaitComm
  (ops, zFinal, x7Q, y7Q, x5Q, y5Q, x3Q, y3Q)

private theorem c0_phase0c_fwd_all_exec (c0 : CSt) (im0 : Imem) (sInit : C0Slots)
    (qxM qyM : L32) (hsV : sInit.validMask (fun i => decide (i.val < 2))) (hsM : sInit.inMem im0)
    (hqx : sInit ⟨0, by decide⟩ = qxM) (hqy : sInit ⟨1, by decide⟩ = qyM)
    (hpc : c0.pc = 0xbba#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    let s0 := setC0Slot (setC0Slot (setC0Slot sInit ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM)
      ⟨2, by decide⟩ constRPWords
    let rDblu := c0BcProgSpec c0BcDblu s0
    let sD := setC0Slot rDblu.2 ⟨2, by decide⟩ (rDblu.2 ⟨6, by decide⟩)
    let rZ0 := c0BcProgSpec c0BcZaddu sD
    let rZ1 := c0BcProgSpec c0BcZaddu rZ0.2
    let rZ2 := c0BcProgSpec c0BcZaddu rZ1.2
    ∃ tr c1 im1,
      commProj tr =
        [.fifoPush 0 3#32, .fifoPush 0 0#32] ++ qxM.map (.fifoPush 0) ++ qyM.map (.fifoPush 2) ++
        c0FetchComm 4#32 1#32 constRPWords ++ rDblu.1 ++
        rZ0.1 ++ c0StOvlComm 0#32 (rZ0.2 ⟨2, by decide⟩) ++
          c0StOvlComm 1#32 (rZ0.2 ⟨3, by decide⟩) ++
        rZ1.1 ++ c0StOvlComm 2#32 (rZ1.2 ⟨2, by decide⟩) ++
          c0StOvlComm 3#32 (rZ1.2 ⟨3, by decide⟩) ++
          c0StOvlComm 6#32 (rZ1.2 ⟨5, by decide⟩) ++
        rZ2.1 ++ c0StOvlComm 4#32 (rZ2.2 ⟨2, by decide⟩) ++
          c0StOvlComm 5#32 (rZ2.2 ⟨3, by decide⟩) ++
          c0StOvlComm 7#32 (rZ2.2 ⟨5, by decide⟩) ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = 0xc24#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧ rZ0.2.valid ∧ rZ1.2.valid ∧ rZ2.2.valid ∧ rZ2.2.inMem im1 ∧
      (∀ w : BitVec 10, 1008 ≤ w.toNat ∧ w.toNat < 1016 → im1.readWord w = im0.readWord w) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have h12cS : isMegaStackWordAddr 0 (c0Sp + 0x12c#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have hqxL : qxM.length = 8 := hqx ▸ (hsV ⟨0, by decide⟩ (by decide)).1
  have hqyL : qyM.length = 8 := hqy ▸ (hsV ⟨1, by decide⟩ (by decide)).1
  have hRPL : constRPWords.length = 8 := by decide
  have hRPLt : words32Nat constRPWords < p256 := by decide
  -- 1. Send 3, 0, x1Q, y1Q; fetch RP -> slot 2
  let r0 := evalMegaBlock p0cSend1QOps c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 0 3 0xbba p0cSend1QOps cert_p0cSend1Q c0 im0 []
    hpc hnt hnp hld (by simp [p0cSend1QOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblk0
  have hpc0 : r0.1.pc = 0xbc0#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h2_0 : getSReg r0.1 .x2 = c0Sp := by
    simp only [r0, p0cSend1QOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hsp]
  have hcm0 : commProj r0.2.2.2 = [.fifoPush 0 3#32, .fifoPush 0 0#32] := by
    simp only [r0, p0cSend1QOps, evalMegaBlock, execMegaMini, evalMegaImmOp, commProj,
      BioIoOp.isComm, ↓reduceIte, Bool.false_eq_true, getSReg_with_pc,
      getSReg_setSReg_same _ hw13, c0p0c_getSReg_x0, BitVec.zero_add, i64w (3 : Int64) 3#32]
  obtain ⟨trPX, cPX, hcmPX, hexPX, hpcPX, hntPX, hnpPX, hspPX⟩ :=
    c0_call_1arg_push_exec 0xbc0 0 0 (by decide) (Or.inl ⟨rfl, by decide⟩) (.bin .add .x10 .x0 .x2)
      cert_p0cP16X1 (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaBinOp, c0p0c_getSReg_x0, hsp, hpc,
          BitVec.zero_add, show c0Sp = c0Slot 0 from rfl,
            show (0xbc0#32 : W32) + 2#32 = 0xbc2#32 from rfl])
      0x8d4 rfl cert_p0cP16X1J (by decide) (by decide) r0.1 im0 qxM hqxL (hqx ▸ hsM ⟨0, by decide⟩)
      hpc0 hnt0 hnp0 hld h2_0
  obtain ⟨trPY, cPY, hcmPY, hexPY, hpcPY, hntPY, hnpPY, hspPY⟩ :=
    c0_call_1arg_push_exec 0xbc4 1 2 (by decide) (Or.inr ⟨rfl,
      by decide⟩) (.imm .addi .x10 .x2 0x20)
      cert_p0cP18Y1 (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaImmOp, hsp, hpc,
          i64w (0x20 : Int64) 0x20#32,
          show c0Sp + 0x20#32 = c0Slot 1 from by decide,
            show (0xbc4#32 : W32) + 2#32 = 0xbc6#32 from rfl])
      0x8f8 rfl cert_p0cP18Y1J (by decide) (by decide) cPX im0 qyM hqyL (hqy ▸ hsM ⟨1, by decide⟩)
      hpcPX hntPX hnpPX hld hspPX
  let rFRP := evalMegaBlock p0cFetchRPOps cPY im0 []
  have hblkFRP := coreIoExec_of_megaBlock 0 2 0xbc8 p0cFetchRPOps cert_p0cFetchRP cPY im0 []
    hpcPY hntPY hnpPY hld (by simp [p0cFetchRPOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkFRP
  have hpcFRP : rFRP.1.pc = 0xbcc#32 := by rw [evalMegaBlock_pc, hpcPY]; decide
  have hntFRP : rFRP.1.trapped = false := (evalMegaBlock_trapped ..).trans hntPY
  have hnpFRP : rFRP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpPY
  have hjFRP := coreIoExec_jal_tgt 0 0xbcc .x1 (c0RelI64 0x94c 0xbcc) 2 0x94c#32 0xbce#32
    cert_p0cFetchRPJ (by decide) (by decide) (by decide) rFRP.1 im0 hpcFRP hntFRP hnpFRP hld
  let cJRP := { setSReg rFRP.1 .x1 0xbce#32 with pc := 0x94c#32 }
  obtain ⟨trRP, cRP, imRP, hcmRP, hexRP, hpcRP, hntRP, hnpRP, hldRP, hagRP, hrdRP, _, hspRP⟩ :=
    c0_fetch_const_exec cJRP im0 (c0Slot 2) 1#32 0xbce#32 constRPWords hRPL
      (by decide) (by decide) (by decide) rfl
      (by simp only [cJRP, setSReg_trapped, hntFRP]) (by simp only [cJRP, setSReg_pendingWb,
        hnpFRP])
      hld (by simp only [cJRP, rFRP, p0cFetchRPOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
        reduceCtorEq, ↓reduceIte, hspPY])
      (by simp only [cJRP, rFRP, p0cFetchRPOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte, hspPY,
        i64w (0x40 : Int64) 0x40#32]; decide)
      (by simp only [cJRP, rFRP, p0cFetchRPOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw11,
        reduceCtorEq, ↓reduceIte, c0p0c_getSReg_x0, BitVec.zero_add, i64w (1 : Int64) 1#32])
      (by simp only [cJRP, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hs0Eq : setC0Slot (setC0Slot sInit ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM = sInit := by
    funext i; dsimp only [setC0Slot]
    by_cases h1 : i = ⟨1, by decide⟩
    · subst h1; rw [ite_eq_left rfl, hqy]
    · rw [ite_eq_right h1]; by_cases h0 : i = ⟨0, by decide⟩
      · subst h0; rw [ite_eq_left rfl, hqx]
      · rw [ite_eq_right h0]
  let s0 := setC0Slot (setC0Slot (setC0Slot sInit ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM)
    ⟨2, by decide⟩ constRPWords
  have hs0V : s0.validMask (fun i => decide (i.val < 3)) := fun i hi => by
    dsimp only [s0]; rw [hs0Eq]; dsimp only [setC0Slot]
    by_cases h2 : i = ⟨2, by decide⟩
    · rw [ite_eq_left h2]; exact ⟨hRPL, hRPLt⟩
    · rw [ite_eq_right h2]
      have hlt2 : i.val < 2 := by
        have h3 := of_decide_eq_true hi
        have hne : i.val ≠ 2 := fun h => h2 (Fin.ext h)
        omega
      exact hsV i (decide_eq_true hlt2)
  have hs0M : s0.inMem imRP := by
    dsimp only [s0]; rw [hs0Eq]; exact c0p0c_slots_set_fetch hsM hagRP hrdRP
  -- 2. c0_run_bc(bc_dblu) + copy8(slot 2, slot 6) + init i := 0
  let rDP := evalMegaBlock p0cDbluPtrOps cRP imRP []
  have hblkDP := coreIoExec_of_megaBlock 0 2 0xbce p0cDbluPtrOps cert_p0cDbluPtr cRP imRP []
    hpcRP hntRP hnpRP hldRP (by simp [p0cDbluPtrOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkDP
  have hpcDP : rDP.1.pc = 0xbd6#32 := by rw [evalMegaBlock_pc, hpcRP]; decide
  have hntDP : rDP.1.trapped = false := (evalMegaBlock_trapped ..).trans hntRP
  have hnpDP : rDP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpRP
  have hjDb := coreIoExec_jal_tgt 0 0xbd6 .x1 (c0RelI64 0x984 0xbd6) 2 0x984#32 0xbd8#32
    cert_p0cDbluJ (by decide) (by decide) (by decide) rDP.1 imRP hpcDP hntDP hnpDP hldRP
  let cJDb := { setSReg rDP.1 .x1 0xbd8#32 with pc := 0x984#32 }
  have hDbRes := c0_run_bc_masked_exec c0BcDblu 0x0d90 cJDb imRP 0xbd8#32 s0
    (fun i => decide (i.val < 3))
    (by decide) (by decide) (by decide) (c0_bc_read_helper c0_bc_dblu_eq) c0_dblu_opM c0_dblu_term
    (by decide) hs0V hs0M rfl (by simp only [cJDb, setSReg_trapped, hntDP])
    (by simp only [cJDb, setSReg_pendingWb, hnpDP]) hldRP
    (by simp only [cJDb, rDP, p0cDbluPtrOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, hspRP])
    (by simp only [cJDb, rDP, p0cDbluPtrOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10, reduceCtorEq,
      ↓reduceIte, hpcRP, i64w (0 : Int64) 0#32, i64w (450 : Int64) 450#32]; decide)
    (by simp only [cJDb, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  rcases hDbeq : c0BcProgSpec c0BcDblu s0 with ⟨cmDb, sDb⟩
  rw [hDbeq] at hDbRes
  obtain ⟨trDb, cDb, imDb, hcmDb, hexDb, hpcDb, hntDb, hnpDb, hldDb, _, hspDb, hsDbmV, hsmDb,
    hpresDb⟩ := hDbRes
  have hsDbV : sDb.validMask (fun i => decide (i.val ≠ 7)) := fun i hi => hsDbmV i (by
    have h : ∀ j : Fin 8, j.val ≠ 7 → c0BcMaskOut c0BcDblu (fun k => decide (k.val < 3)) j = true :=
      by decide
    exact h i (of_decide_eq_true hi))
  let rCp := evalMegaBlock p0cCopyOps cDb imDb []
  have hblkCp := coreIoExec_of_megaBlock 0 2 0xbd8 p0cCopyOps cert_p0cCopy cDb imDb []
    hpcDb hntDb hnpDb hldDb (by simp [p0cCopyOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkCp
  have hpcCp : rCp.1.pc = 0xbdc#32 := by rw [evalMegaBlock_pc, hpcDb]; decide
  have hntCp : rCp.1.trapped = false := (evalMegaBlock_trapped ..).trans hntDb
  have hnpCp : rCp.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpDb
  have hjCp := coreIoExec_jal_tgt 0 0xbdc .x1 (c0RelI64 0x7b0 0xbdc) 2 0x7b0#32 0xbde#32
    cert_p0cCopyJ (by decide) (by decide) (by decide) rCp.1 imDb hpcCp hntCp hnpCp hldDb
  let cJCp := { setSReg rCp.1 .x1 0xbde#32 with pc := 0x7b0#32 }
  obtain ⟨trCp, cCp, imCp, hcmCp, hexCp, hpcCp', hntCp', hnpCp', hldCp, hagCp, hrdCp, hfrCp⟩ :=
    c0_copy8_exec cJCp imDb (c0Slot 2) (c0Slot 6) 0xbde#32 (sDb ⟨6, by decide⟩)
      (hsDbV ⟨6, by decide⟩ (by decide)).1 rfl
      (by simp only [cJCp, setSReg_trapped, hntCp]) (by simp only [cJCp, setSReg_pendingWb, hnpCp])
      hldDb (by simp only [cJCp, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJCp, rCp, p0cCopyOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte, hspDb,
        i64w (0x40 : Int64) 0x40#32]; decide)
      (by simp only [cJCp, rCp, p0cCopyOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
        getSReg_setSReg_same _ hw11, reduceCtorEq, ↓reduceIte, hspDb,
        i64w (0xc0 : Int64) 0xc0#32]; decide)
      (by decide) (by decide) (hsmDb ⟨6, by decide⟩) (by decide) (by decide) (by decide) (by decide)
  have hspCp : getSReg cCp .x2 = c0Sp := by
    rw [hfrCp .x2 (by decide) (by decide) (by decide) (by decide)]
    simp only [cJCp, rCp, p0cCopyOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
      reduceCtorEq, ↓reduceIte, hspDb]
  let rI0 := evalMegaBlock p0cInitIOps cCp imCp []
  have hblkI0 := coreIoExec_of_megaBlock 0 1 0xbde p0cInitIOps cert_p0cInitI cCp imCp []
    hpcCp' hntCp' hnpCp' hldCp (by simp only [p0cInitIOps, MegaBlockPre, MegaMiniPre, hspCp,
      i64w (0x12c : Int64) 0x12c#32, h12cS, and_self])
  dsimp only at hblkI0
  let imI0 := imCp.writeWord ((c0Sp + 0x12c#32).extractLsb' 2 10) 0#32
  have himI0 : rI0.2.1 = imI0 := by
    simp only [rI0, p0cInitIOps, evalMegaBlock, execMegaMini, hspCp, c0p0c_getSReg_x0,
      i64w (0x12c : Int64) 0x12c#32, imI0]
  have hagI0 : imemAgreeOutside imCp imI0 1019 1020 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 0x12c#32) (by decide) (by decide) (by decide)
  have hldI0 : MegaImemLoaded 0 imI0 := megaImemLoaded_writeWord_stack hldCp h12cS
  have hpcI0 : rI0.1.pc = 0xbe2#32 := by rw [evalMegaBlock_pc, hpcCp']; decide
  have hntI0 : rI0.1.trapped = false := (evalMegaBlock_trapped ..).trans hntCp'
  have hnpI0 : rI0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpCp'
  have hspI0 : getSReg rI0.1 .x2 = c0Sp := by
    simp only [rI0, p0cInitIOps, evalMegaBlock, execMegaMini, getSReg_with_pc, hspCp]
  let sD := setC0Slot sDb ⟨2, by decide⟩ (sDb ⟨6, by decide⟩)
  have hsDV : sD.validMask (fun i => decide (i.val ≠ 7)) := fun i hi => by
    dsimp only [sD, setC0Slot]
    by_cases h2 : i = ⟨2, by decide⟩
    · rw [ite_eq_left h2]; exact hsDbV ⟨6, by decide⟩ (by decide)
    · rw [ite_eq_right h2]; exact hsDbV i hi
  have hsDM : sD.inMem imI0 :=
    c0p0c_slots_write_hi (c0p0c_slots_set_agree hsmDb hagCp hrdCp)
      (imemAgreeOutside_mono hagI0 (by decide) (by decide))
  -- 3. Three forward iterations (idx = 0, 1, 2)
  rcases hZ0 : c0BcProgSpec c0BcZaddu sD with ⟨cmZ0, sZ0⟩
  rcases hZ1 : c0BcProgSpec c0BcZaddu sZ0 with ⟨cmZ1, sZ1⟩
  rcases hZ2 : c0BcProgSpec c0BcZaddu sZ1 with ⟨cmZ2, sZ2⟩
  obtain ⟨trF0, cF0, imF0, hcmF0, hexF0, hpcF0, hntF0, hnpF0, hldF0, hspF0, hsZ0V, hsZ0M, hiF0,
    hprF0⟩ :=
    c0_p0c_fwd_iter_exec 0 (by decide) rI0.1 imI0 sD hsDV hsDM
      (WordMem.readWord_writeWord_same ..) hpcI0 hntI0 hnpI0 hldI0 hspI0
  rw [hZ0] at hcmF0 hsZ0V hsZ0M; dsimp only at hcmF0 hsZ0V hsZ0M
  obtain ⟨trF1, cF1, imF1, hcmF1, hexF1, hpcF1, hntF1, hnpF1, hldF1, hspF1, hsZ1V, hsZ1M, hiF1,
    hprF1⟩ :=
    c0_p0c_fwd_iter_exec 1 (by decide) cF0 imF0 sZ0 (fun i _ => hsZ0V i) hsZ0M hiF0
      (by simpa using hpcF0) hntF0 hnpF0 hldF0 hspF0
  rw [hZ1] at hcmF1 hsZ1V hsZ1M; dsimp only at hcmF1 hsZ1V hsZ1M
  obtain ⟨trF2, cF2, imF2, hcmF2, hexF2, hpcF2, hntF2, hnpF2, hldF2, hspF2, hsZ2V, hsZ2M, _,
    hprF2⟩ :=
    c0_p0c_fwd_iter_exec 2 (by decide) cF1 imF1 sZ1 (fun i _ => hsZ1V i) hsZ1M hiF1
      (by simpa using hpcF1) hntF1 hnpF1 hldF1 hspF1
  rw [hZ2] at hcmF2 hsZ2V hsZ2M; dsimp only at hcmF2 hsZ2V hsZ2M
  have hexAll :=
    ((((((((((((((hblk0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hexPX.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexPY.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkFRP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjFRP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexRP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkDP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjDb.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexDb.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkCp.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjCp.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexCp.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkI0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himI0 ▸ h.2.1⟩))).trans
      (hexF0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))) |>.trans
      (hexF1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans hexF2
  refine ⟨_, cF2, imF2, ?_, hexAll, by simpa using hpcF2, hntF2, hnpF2, hldF2, hspF2,
    by rw [hDbeq]; dsimp only; rw [show setC0Slot sDb ⟨2, by decide⟩ (sDb ⟨6,
      by decide⟩) = sD from rfl, hZ0]; exact hsZ0V,
    by rw [hDbeq]; dsimp only; rw [show setC0Slot sDb ⟨2, by decide⟩ (sDb ⟨6,
      by decide⟩) = sD from rfl, hZ0]; dsimp only; rw [hZ1]; exact hsZ1V,
    by rw [hDbeq]; dsimp only; rw [show setC0Slot sDb ⟨2, by decide⟩ (sDb ⟨6,
      by decide⟩) = sD from rfl, hZ0]; dsimp only; rw [hZ1]; dsimp only; rw [hZ2]; exact hsZ2V,
    by rw [hDbeq]; dsimp only; rw [show setC0Slot sDb ⟨2, by decide⟩ (sDb ⟨6,
      by decide⟩) = sD from rfl, hZ0]; dsimp only; rw [hZ1]; dsimp only; rw [hZ2]; exact hsZ2M,
    fun w hw => by
      have h2N : (c0Slot 2).toNat / 4 = 960 := by decide
      rw [hprF2 w hw, hprF1 w hw, hprF0 w hw, hagI0 w (Or.inl (by omega)),
        hagCp w (Or.inr (by omega)), hpresDb w (Or.inl hw), hagRP w (by omega) (Or.inr (by omega))]⟩
  rw [hDbeq]; dsimp only
  rw [show setC0Slot sDb ⟨2, by decide⟩ (sDb ⟨6, by decide⟩) = sD from rfl, hZ0]; dsimp only
  rw [hZ1]; dsimp only; rw [hZ2]; dsimp only
  dsimp only [r0] at hcm0
  simp only [commProj_append, hcm0, hcmPX, hcmPY,
    show commProj (evalMegaBlock p0cFetchRPOps cPY im0 []).2.2.2 = [] from rfl,
    show commProj [(0xbcc#32, .pure)] = [] from rfl, hcmRP,
    show commProj (evalMegaBlock p0cDbluPtrOps cRP imRP []).2.2.2 = [] from rfl,
    show commProj [(0xbd6#32, .pure)] = [] from rfl, hcmDb,
    show commProj (evalMegaBlock p0cCopyOps cDb imDb []).2.2.2 = [] from rfl,
    show commProj [(0xbdc#32, .pure)] = [] from rfl, hcmCp,
    show commProj (evalMegaBlock p0cInitIOps cCp imCp []).2.2.2 = [] from rfl,
    hcmF0, hcmF1, hcmF2, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte,
    show (1 = 0) = False from by decide, show (2 = 0) = False from by decide]

theorem c0_phase0c_exec (c0 : CSt) (im0 : Imem) (sInit : C0Slots)
    (qxM qyM dP u1 u2 : L32) (hsV : sInit.validMask (fun i =>
      decide (i.val < 2))) (hsM : sInit.inMem im0)
    (hqx : sInit ⟨0, by decide⟩ = qxM) (hqy : sInit ⟨1, by decide⟩ = qyM)
    (hdPL : dP.length = 8) (hdPLt : words32Nat dP < p256)
    (hu1L : u1.length = 8) (hu2L : u2.length = 8)
    (hpc : c0.pc = 0xbba#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    let res := c0Phase0CSpec qxM qyM dP u1 u2 sInit
    ∃ tr c1 im1,
      commProj tr = res.1 ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = 0xcc0#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧
      readWords im1 (c0Slot 0) 8 = u1 ∧ readWords im1 (c0Slot 1) 8 = u2 ∧
      readWords im1 (c0Slot 2) 8 = res.2.2.2.2.2.2.1 ∧
      res.2.2.2.2.2.2.1.length = 8 ∧ words32Nat res.2.2.2.2.2.2.1 < p256 ∧
      im1.readWord ((c0Sp + 0x130#32).extractLsb' 2 10) = 1#32 ∧
      (∀ w : BitVec 10, 1008 ≤ w.toNat ∧ w.toNat < 1016 → im1.readWord w = im0.readWord w) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have h12cS : isMegaStackWordAddr 0 (c0Sp + 0x12c#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h130S : isMegaStackWordAddr 0 (c0Sp + 0x130#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  -- 1. Forward Co-Z phase (0xbba..0xc24)
  let s0 := setC0Slot (setC0Slot (setC0Slot sInit ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM)
    ⟨2, by decide⟩ constRPWords
  rcases hDb : c0BcProgSpec c0BcDblu s0 with ⟨cmDb, sDb⟩
  let sD := setC0Slot sDb ⟨2, by decide⟩ (sDb ⟨6, by decide⟩)
  rcases hZ0 : c0BcProgSpec c0BcZaddu sD with ⟨cmZ0, sZ0⟩
  rcases hZ1 : c0BcProgSpec c0BcZaddu sZ0 with ⟨cmZ1, sZ1⟩
  rcases hZ2 : c0BcProgSpec c0BcZaddu sZ1 with ⟨cmZ2, sZ2⟩
  obtain ⟨trFwd, cFwd, imFwd, hcmFwd, hexFwd, hpcFwd, hntFwd, hnpFwd, hldFwd, hspFwd,
    hsZ0V, hsZ1V, hsZ2V, hsZ2M, hprFwd⟩ :=
    c0_phase0c_fwd_all_exec c0 im0 sInit qxM qyM hsV hsM hqx hqy hpc hnt hnp hld hsp
  rw [show setC0Slot (setC0Slot (setC0Slot sInit ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM)
    ⟨2, by decide⟩ constRPWords = s0 from rfl, hDb] at hcmFwd hsZ0V hsZ1V hsZ2V hsZ2M
  dsimp only at hcmFwd hsZ0V hsZ1V hsZ2V hsZ2M
  rw [show setC0Slot sDb ⟨2, by decide⟩ (sDb ⟨6, by decide⟩) = sD from rfl,
    hZ0] at hcmFwd hsZ0V hsZ1V hsZ2V hsZ2M
  dsimp only at hcmFwd hsZ0V hsZ1V hsZ2V hsZ2M
  rw [hZ1] at hcmFwd hsZ1V hsZ2V hsZ2M; dsimp only at hcmFwd hsZ1V hsZ2V hsZ2M
  rw [hZ2] at hcmFwd hsZ2V hsZ2M; dsimp only at hcmFwd hsZ2V hsZ2M
  -- 2. Send Z_final (slot 4), pop dP (slot 4), fetch constInv2PR3Words (slot 5), mul -> invZ3
  -- (slot 4)
  obtain ⟨trPZ, cPZ, hcmPZ, hexPZ, hpcPZ, hntPZ, hnpPZ, hspPZ⟩ :=
    c0_call_1arg_push_exec 0xc24 4 2 (by decide) (Or.inr ⟨rfl,
      by decide⟩) (.imm .addi .x10 .x2 0x80)
      cert_p0cPushZ (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaImmOp, hsp, hpc,
          i64w (0x80 : Int64) 0x80#32,
          show c0Sp + 0x80#32 = c0Slot 4 from by decide,
            show (0xc24#32 : W32) + 2#32 = 0xc26#32 from rfl])
      0x8f8 rfl cert_p0cPushZJ (by decide) (by decide) cFwd imFwd (sZ2 ⟨4, by decide⟩)
      (hsZ2V ⟨4, by decide⟩).1 (hsZ2M ⟨4, by decide⟩) hpcFwd hntFwd hnpFwd hldFwd hspFwd
  obtain ⟨trDP, cDP, imDP, hcmDP, hexDP, hpcDP, hntDP, hnpDP, hldDP, hspDP, hagDP, hrdDP⟩ :=
    c0_call_1arg_pop19_exec 0xc28 4 (by decide) (by decide) (.imm .addi .x10 .x2 0x80)
      cert_p0cPopDP (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaImmOp, hsp, hpc,
          i64w (0x80 : Int64) 0x80#32,
          show c0Sp + 0x80#32 = c0Slot 4 from by decide,
            show (0xc28#32 : W32) + 2#32 = 0xc2a#32 from rfl])
      cert_p0cPopDPJ (by decide) (by decide) cPZ imFwd dP hdPL hpcPZ hntPZ hnpPZ hldFwd hspPZ
  let rFI := evalMegaBlock p0cFetchInvOps cDP imDP []
  have hblkFI := coreIoExec_of_megaBlock 0 2 0xc2c p0cFetchInvOps cert_p0cFetchInv cDP imDP []
    hpcDP hntDP hnpDP hldDP (by simp [p0cFetchInvOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkFI
  have hpcFI : rFI.1.pc = 0xc30#32 := by rw [evalMegaBlock_pc, hpcDP]; decide
  have hntFI : rFI.1.trapped = false := (evalMegaBlock_trapped ..).trans hntDP
  have hnpFI : rFI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpDP
  have hjFI := coreIoExec_jal_tgt 0 0xc30 .x1 (c0RelI64 0x94c 0xc30) 2 0x94c#32 0xc32#32
    cert_p0cFetchInvJ (by decide) (by decide) (by decide) rFI.1 imDP hpcFI hntFI hnpFI hldDP
  let cJFI := { setSReg rFI.1 .x1 0xc32#32 with pc := 0x94c#32 }
  obtain ⟨trFI, cFI, imFI, hcmFI, hexFI, hpcFI', hntFI', hnpFI', hldFI, hagFI, hrdInvC, _, hspFI⟩ :=
    c0_fetch_const_exec cJFI imDP (c0Slot 5) 4#32 0xc32#32 constInv2PR3Words (by decide)
      (by decide) (by decide) (by decide) rfl
      (by simp only [cJFI, setSReg_trapped, hntFI]) (by simp only [cJFI, setSReg_pendingWb, hnpFI])
      hldDP (by simp only [cJFI, rFI, p0cFetchInvOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
        reduceCtorEq, ↓reduceIte, hspDP])
      (by simp only [cJFI, rFI, p0cFetchInvOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte, hspDP,
        i64w (0xa0 : Int64) 0xa0#32]; decide)
      (by simp only [cJFI, rFI, p0cFetchInvOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw11,
        reduceCtorEq, ↓reduceIte, c0p0c_getSReg_x0, BitVec.zero_add, i64w (4 : Int64) 4#32])
      (by simp only [cJFI, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hrdDPFI : readWords imFI (c0Slot 4) 8 = dP := by
    have h4N : (c0Slot 4).toNat / 4 = 976 := by decide
    have h5N : (c0Slot 5).toNat / 4 = 984 := by decide
    refine (List.ext_getElem (by simp [readWords_length]) fun i hi _ => ?_).trans hrdDP
    rw [readWords_length] at hi
    rw [readWords_getElem imFI _ 8 i hi (by decide), readWords_getElem imDP _ 8 i hi (by decide)]
    have hidx : ((c0Slot 4 + w32 (4 * i)).extractLsb' 2 10).toNat = 976 + i := by
      have h4B : (c0Slot 4).toNat = 3904 := by decide
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
        Nat.shiftRight_eq_div_pow]; omega
    exact hagFI _ (by omega) (Or.inl (by omega))
  obtain ⟨trMs, cMs, hcmMs, hexMs, hpcMs, hntMs, hnpMs, h1Ms, h2Ms, h10Ms, h11Ms, h12Ms⟩ :=
    c0_call_setup3_exec 0xc32 0xc38 0x942 0xc3a 4 4 5 3 2 p0cMulInvOps cert_p0cMulInv
      (fun c im hpc hsp => by
        refine ⟨by simp [p0cMulInvOps, MegaBlockPre, MegaMiniPre], rfl,
          by rw [evalMegaBlock_pc, hpc]; decide, rfl, ?_, ?_, ?_, ?_⟩
        all_goals simp only [p0cMulInvOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hsp,
          i64w (0x80 : Int64) 0x80#32, i64w (0xa0 : Int64) 0xa0#32] <;> decide)
      cert_p0cMulInvJ (by decide) (by decide) (by decide) cFI imFI hpcFI' hntFI' hnpFI' hldFI hspFI
  obtain ⟨trM, cM, imM, hcmM, hexM, hpcM, hntM, hnpM, hldM, hagM, hrdInv3, _, hspM⟩ :=
    c0_p0_mul_exec cMs imFI (c0Slot 4) (c0Slot 4) (c0Slot 5) 0xc3a#32 dP constInv2PR3Words
      hdPL (by decide) hdPLt constInv2PR3_lt hpcMs hntMs hnpMs hldFI h2Ms h1Ms (by decide)
      h10Ms h11Ms h12Ms (by decide) (by decide) (by decide) (by decide) (by decide) hrdDPFI
      (by decide) (by decide) (by decide) hrdInvC (by decide)
  obtain ⟨invZ3, hinvZ3Eq⟩ : ∃ w, natToWords32 8
    (montMul (words32Nat dP) (words32Nat constInv2PR3Words)) = w := ⟨_, rfl⟩
  rw [hinvZ3Eq] at hrdInv3
  have ⟨hi3L, hi3Lt⟩ : invZ3.length = 8 ∧ words32Nat invZ3 < p256 :=
    hinvZ3Eq ▸ c0_natToWords_lt (montMul_lt (words32Nat dP) (words32Nat constInv2PR3Words))
  let rJ3 := evalMegaBlock p0cInitJOps cM imM []
  have hblkJ3 := coreIoExec_of_megaBlock 0 2 0xc3a p0cInitJOps cert_p0cInitJ cM imM []
    hpcM hntM hnpM hldM (by simp only [p0cInitJOps, MegaBlockPre, MegaMiniPre, execMegaMini,
      getSReg_with_pc, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hspM,
      i64w (0x12c : Int64) 0x12c#32, h12cS, and_self])
  dsimp only at hblkJ3
  let imJ3 := imM.writeWord ((c0Sp + 0x12c#32).extractLsb' 2 10) 3#32
  have himJ3 : rJ3.2.1 = imJ3 := by
    simp only [rJ3, p0cInitJOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw14, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hspM,
      c0p0c_getSReg_x0, BitVec.zero_add, i64w (3 : Int64) 3#32, i64w (0x12c : Int64) 0x12c#32, imJ3]
  have hagJ3 : imemAgreeOutside imM imJ3 1019 1020 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 0x12c#32) (by decide) (by decide) (by decide)
  have hldJ3 : MegaImemLoaded 0 imJ3 := megaImemLoaded_writeWord_stack hldM h12cS
  have hpcJ3 : rJ3.1.pc = 0xc40#32 := by rw [evalMegaBlock_pc, hpcM]; decide
  have hntJ3 : rJ3.1.trapped = false := (evalMegaBlock_trapped ..).trans hntM
  have hnpJ3 : rJ3.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpM
  have hspJ3 : getSReg rJ3.1 .x2 = c0Sp := by
    simp only [rJ3, p0cInitJOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hspM]
  let sM0 := setC0Slot (setC0Slot sZ2 ⟨5, by decide⟩ constInv2PR3Words) ⟨4, by decide⟩ invZ3
  have hsM0V : sM0.valid := c0p0c_valid_set (c0p0c_valid_set hsZ2V ⟨5,
    by decide⟩ (by decide) constInv2PR3_lt)
    ⟨4, by decide⟩ hi3L hi3Lt
  have hsM0M : sM0.inMem imJ3 := by
    have h1 : (setC0Slot (setC0Slot sZ2 ⟨4, by decide⟩ dP) ⟨5,
      by decide⟩ constInv2PR3Words).inMem imFI :=
      c0p0c_slots_set_fetch (c0p0c_slots_set_agree hsZ2M hagDP hrdDP) hagFI hrdInvC
    have h2 : sM0.inMem imM := by
      have heq : sM0 = setC0Slot (setC0Slot (setC0Slot sZ2 ⟨4, by decide⟩ dP) ⟨5, by decide⟩
          constInv2PR3Words) ⟨4, by decide⟩ invZ3 := by
        funext i
        dsimp only [sM0, setC0Slot]
        rcases i with ⟨n, hn⟩
        match n, hn with
        | 4, _ | 5, _ => simp
        | 0, _ | 1, _ | 2, _ | 3, _ | 6, _ | 7, _ => simp
      rw [heq]; exact c0p0c_slots_set_mul (by decide) h1 hagM hrdInv3
    exact c0p0c_slots_write_hi h2 (imemAgreeOutside_mono hagJ3 (by decide) (by decide))
  -- 3. Three backward norm iterations (j = 3, 2, 1)
  let sB3 := setC0Slot (setC0Slot sM0 ⟨0, by decide⟩ (sZ2 ⟨2, by decide⟩)) ⟨1, by decide⟩ (sZ2 ⟨3,
    by decide⟩)
  rcases hN3 : c0BcProgSpec c0BcBwdNorm sB3 with ⟨cmN3, sN3⟩
  obtain ⟨invZ2, hinvZ2Eq⟩ : ∃ w, natToWords32 8 (montMul (words32Nat (sN3 ⟨4,
    by decide⟩)) (words32Nat (sZ2 ⟨5, by decide⟩))) = w := ⟨_, rfl⟩
  let sM2 := setC0Slot (setC0Slot sN3 ⟨5, by decide⟩ (sZ2 ⟨5, by decide⟩)) ⟨4, by decide⟩ invZ2
  obtain ⟨trB3, cB3, imB3, hcmB3, hexB3, hpcB3, hntB3, hnpB3, hldB3, hspB3, hsB3V, hsB3M, hjB3,
    hprB3⟩ :=
    c0_p0c_bwd_iter_exec 3 (by decide) (by decide) rJ3.1 imJ3 sM0
      (sZ2 ⟨2, by decide⟩) (sZ2 ⟨3, by decide⟩) (sZ2 ⟨5, by decide⟩) hsM0V hsM0M
      (hsZ2V ⟨2, by decide⟩).1 (hsZ2V ⟨2, by decide⟩).2 (hsZ2V ⟨3, by decide⟩).1 (hsZ2V ⟨3,
        by decide⟩).2
      (hsZ2V ⟨5, by decide⟩).1 (hsZ2V ⟨5, by decide⟩).2 (WordMem.readWord_writeWord_same ..)
      hpcJ3 hntJ3 hnpJ3 hldJ3 hspJ3
  rw [show setC0Slot (setC0Slot sM0 ⟨0, by decide⟩ (sZ2 ⟨2, by decide⟩)) ⟨1, by decide⟩ (sZ2 ⟨3,
    by decide⟩) = sB3 from rfl, hN3] at hcmB3 hsB3V hsB3M
  dsimp only at hcmB3 hsB3V hsB3M
  rw [hinvZ2Eq] at hsB3V hsB3M
  have hsB3V' : sM2.valid := by rw [ite_eq_right (by decide)] at hsB3V; exact hsB3V
  have hsB3M' : sM2.inMem imB3 := by rw [ite_eq_right (by decide)] at hsB3M; exact hsB3M
  let sB2 := setC0Slot (setC0Slot sM2 ⟨0, by decide⟩ (sZ1 ⟨2, by decide⟩)) ⟨1, by decide⟩ (sZ1 ⟨3,
    by decide⟩)
  rcases hN2 : c0BcProgSpec c0BcBwdNorm sB2 with ⟨cmN2, sN2⟩
  obtain ⟨invZ1, hinvZ1Eq⟩ : ∃ w, natToWords32 8 (montMul (words32Nat (sN2 ⟨4,
    by decide⟩)) (words32Nat (sZ1 ⟨5, by decide⟩))) = w := ⟨_, rfl⟩
  let sM1 := setC0Slot (setC0Slot sN2 ⟨5, by decide⟩ (sZ1 ⟨5, by decide⟩)) ⟨4, by decide⟩ invZ1
  obtain ⟨trB2, cB2, imB2, hcmB2, hexB2, hpcB2, hntB2, hnpB2, hldB2, hspB2, hsB2V, hsB2M, hjB2,
    hprB2⟩ :=
    c0_p0c_bwd_iter_exec 2 (by decide) (by decide) cB3 imB3 sM2
      (sZ1 ⟨2, by decide⟩) (sZ1 ⟨3, by decide⟩) (sZ1 ⟨5, by decide⟩) hsB3V' hsB3M'
      (hsZ1V ⟨2, by decide⟩).1 (hsZ1V ⟨2, by decide⟩).2 (hsZ1V ⟨3, by decide⟩).1 (hsZ1V ⟨3,
        by decide⟩).2
      (hsZ1V ⟨5, by decide⟩).1 (hsZ1V ⟨5, by decide⟩).2 (hjB3 (by decide))
      (by simpa using hpcB3) hntB3 hnpB3 hldB3 hspB3
  rw [show setC0Slot (setC0Slot sM2 ⟨0, by decide⟩ (sZ1 ⟨2, by decide⟩)) ⟨1, by decide⟩ (sZ1 ⟨3,
    by decide⟩) = sB2 from rfl, hN2] at hcmB2 hsB2V hsB2M
  dsimp only at hcmB2 hsB2V hsB2M
  rw [hinvZ1Eq] at hsB2V hsB2M
  have hsB2V' : sM1.valid := by rw [ite_eq_right (by decide)] at hsB2V; exact hsB2V
  have hsB2M' : sM1.inMem imB2 := by rw [ite_eq_right (by decide)] at hsB2M; exact hsB2M
  let sB1 := setC0Slot (setC0Slot sM1 ⟨0, by decide⟩ (sZ0 ⟨2, by decide⟩)) ⟨1, by decide⟩ (sZ0 ⟨3,
    by decide⟩)
  rcases hN1 : c0BcProgSpec c0BcBwdNorm sB1 with ⟨cmN1, sN1⟩
  obtain ⟨trB1, cB1, imB1, hcmB1, hexB1, hpcB1, hntB1, hnpB1, hldB1, hspB1, hsB1V, hsB1M, _,
    hprB1⟩ :=
    c0_p0c_bwd_iter_exec 1 (by decide) (by decide) cB2 imB2 sM1
      (sZ0 ⟨2, by decide⟩) (sZ0 ⟨3, by decide⟩) (sZ0 ⟨5, by decide⟩) hsB2V' hsB2M'
      (hsZ0V ⟨2, by decide⟩).1 (hsZ0V ⟨2, by decide⟩).2 (hsZ0V ⟨3, by decide⟩).1 (hsZ0V ⟨3,
        by decide⟩).2
      (hsZ0V ⟨5, by decide⟩).1 (hsZ0V ⟨5, by decide⟩).2 (hjB2 (by decide))
      (by simpa using hpcB2) hntB2 hnpB2 hldB2 hspB2
  rw [show setC0Slot (setC0Slot sM1 ⟨0, by decide⟩ (sZ0 ⟨2, by decide⟩)) ⟨1, by decide⟩ (sZ0 ⟨3,
    by decide⟩) = sB1 from rfl, hN1] at hcmB1 hsB1V hsB1M
  dsimp only at hcmB1 hsB1V hsB1M
  have hsN1V : sN1.valid := by simp only [↓reduceIte] at hsB1V; exact hsB1V
  have hsN1M : sN1.inMem imB1 := by simp only [↓reduceIte] at hsB1M; exact hsB1M
  -- 4. Pop u1, u2; push 0, 1, u1, u2; wait_c1; li a3, 1; sw a3, 0x130(sp); nop -> 0xcc0
  obtain ⟨trPU1, cPU1, imU1, hcmPU1, hexPU1, hpcPU1, hntPU1, hnpPU1, hldU1, hspPU1, hagU1, hrdU1⟩ :=
    c0_call_1arg_pop19_exec 0xca0 0 (by decide) (by decide) (.bin .add .x10 .x0 .x2)
      cert_p0cPopU1 (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaBinOp, c0p0c_getSReg_x0, hsp, hpc,
          BitVec.zero_add, show c0Sp = c0Slot 0 from rfl,
            show (0xca0#32 : W32) + 2#32 = 0xca2#32 from rfl])
      cert_p0cPopU1J (by decide) (by decide) cB1 imB1 u1 hu1L (by simpa using hpcB1) hntB1 hnpB1
        hldB1 hspB1
  obtain ⟨trPU2, cPU2, imU2, hcmPU2, hexPU2, hpcPU2, hntPU2, hnpPU2, hldU2, hspPU2, hagU2, hrdU2⟩ :=
    c0_call_1arg_pop19_exec 0xca4 1 (by decide) (by decide) (.imm .addi .x10 .x2 0x20)
      cert_p0cPopU2 (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaImmOp, hsp, hpc,
          i64w (0x20 : Int64) 0x20#32,
          show c0Sp + 0x20#32 = c0Slot 1 from by decide,
            show (0xca4#32 : W32) + 2#32 = 0xca6#32 from rfl])
      cert_p0cPopU2J (by decide) (by decide) cPU1 imU1 u2 hu2L hpcPU1 hntPU1 hnpPU1 hldU1 hspPU1
  have hrdU1_2 : readWords imU2 (c0Slot 0) 8 = u1 :=
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hagU2).trans hrdU1
  let rEP := evalMegaBlock p0cEndPushOps cPU2 imU2 []
  have hblkEP := coreIoExec_of_megaBlock 0 3 0xca8 p0cEndPushOps cert_p0cEndPush cPU2 imU2 []
    hpcPU2 hntPU2 hnpPU2 hldU2 (by simp [p0cEndPushOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkEP
  have hpcEP : rEP.1.pc = 0xcae#32 := by rw [evalMegaBlock_pc, hpcPU2]; decide
  have hntEP : rEP.1.trapped = false := (evalMegaBlock_trapped ..).trans hntPU2
  have hnpEP : rEP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpPU2
  have hspEP : getSReg rEP.1 .x2 = c0Sp := by
    simp only [rEP, p0cEndPushOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspPU2]
  have hcmEP : commProj rEP.2.2.2 = [.fifoPush 0 0#32, .fifoPush 0 1#32] := by
    simp only [rEP, p0cEndPushOps, evalMegaBlock, execMegaMini, evalMegaImmOp, commProj,
      BioIoOp.isComm, ↓reduceIte, Bool.false_eq_true, getSReg_with_pc,
      getSReg_setSReg_same _ hw13, c0p0c_getSReg_x0, BitVec.zero_add, i64w (1 : Int64) 1#32]
  obtain ⟨trSU1, cSU1, hcmSU1, hexSU1, hpcSU1, hntSU1, hnpSU1, hspSU1⟩ :=
    c0_call_1arg_push_exec 0xcae 0 0 (by decide) (Or.inl ⟨rfl, by decide⟩) (.bin .add .x10 .x0 .x2)
      cert_p0cPushU1 (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaBinOp, c0p0c_getSReg_x0, hsp, hpc,
          BitVec.zero_add, show c0Sp = c0Slot 0 from rfl,
            show (0xcae#32 : W32) + 2#32 = 0xcb0#32 from rfl])
      0x8d4 rfl cert_p0cPushU1J (by decide) (by decide) rEP.1 imU2 u1 hu1L hrdU1_2 hpcEP hntEP hnpEP
        hldU2 hspEP
  obtain ⟨trSU2, cSU2, hcmSU2, hexSU2, hpcSU2, hntSU2, hnpSU2, hspSU2⟩ :=
    c0_call_1arg_push_exec 0xcb2 1 0 (by decide) (Or.inl ⟨rfl,
      by decide⟩) (.imm .addi .x10 .x2 0x20)
      cert_p0cPushU2 (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaImmOp, hsp, hpc,
          i64w (0x20 : Int64) 0x20#32,
          show c0Sp + 0x20#32 = c0Slot 1 from by decide,
            show (0xcb2#32 : W32) + 2#32 = 0xcb4#32 from rfl])
      0x8d4 rfl cert_p0cPushU2J (by decide) (by decide) cSU1 imU2 u2 hu2L hrdU2 hpcSU1 hntSU1 hnpSU1
        hldU2 hspSU1
  obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hspW⟩ :=
    c0_call_wait_c1_exec 0xcb6 (by decide) cert_p0cEndWait (by decide) (by decide)
      cSU2 imU2 hpcSU2 hntSU2 hnpSU2 hldU2 hspSU2
  let rInf := evalMegaBlock p0cSetInfOps cW imU2 []
  let imEnd := imU2.writeWord ((c0Sp + 0x130#32).extractLsb' 2 10) 1#32
  have hblkInf : CoreIoExec 0 rInf.2.2.2
      (fun c im => (∃ v, c = setSReg cW .x13 v) ∧ im = imU2)
      (fun c im => c = rInf.1 ∧ im = imEnd ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_of_megaBlock 0 3 0xcb8 p0cSetInfOps cert_p0cSetInf (setSReg cW .x13 v)
      imU2 []
      (by simp only [setSReg_pc, hpcW]) (by simp only [setSReg_trapped, hntW])
      (by simp only [setSReg_pendingWb, hnpW]) hldU2
      (by simp only [p0cSetInfOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspW, i64w (0x130 : Int64) 0x130#32,
        h130S, and_self])
    dsimp only at h1
    have htr : (evalMegaBlock p0cSetInfOps (setSReg cW .x13 v) imU2 []).2.2.2 = rInf.2.2.2 := rfl
    have him : (evalMegaBlock p0cSetInfOps (setSReg cW .x13 v) imU2 []).2.1 = imEnd := by
      simp only [p0cSetInfOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_same _ hw13, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspW,
        c0p0c_getSReg_x0, BitVec.zero_add, i64w (1 : Int64) 1#32, i64w (0x130 : Int64) 0x130#32,
          imEnd]
    have hc : (evalMegaBlock p0cSetInfOps (setSReg cW .x13 v) imU2 []).1 = rInf.1 := by
      dsimp only [rInf, p0cSetInfOps, evalMegaBlock, execMegaMini, evalMegaImmOp]
      simp only [c0p0c_getSReg_x0, setSReg]; rw [regFile_set_x13_ow]
    rw [htr] at h1
    exact h1.conseq (fun _ _ h => h) (fun c im h => ⟨hc ▸ h.1, him ▸ h.2.1, h.2.2⟩)
  have hagInf : imemAgreeOutside imU2 imEnd 1020 1021 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 0x130#32) (by decide) (by decide) (by decide)
  have hldEnd : MegaImemLoaded 0 imEnd := megaImemLoaded_writeWord_stack hldU2 h130S
  have hspecEq : c0Phase0CSpec qxM qyM dP u1 u2 sInit =
      ([.fifoPush 0 3#32, .fifoPush 0 0#32] ++ qxM.map (.fifoPush 0) ++ qyM.map (.fifoPush 2) ++
       c0FetchComm 4#32 1#32 constRPWords ++ cmDb ++
       cmZ0 ++ c0StOvlComm 0#32 (sZ0 ⟨2, by decide⟩) ++ c0StOvlComm 1#32 (sZ0 ⟨3, by decide⟩) ++
       cmZ1 ++ c0StOvlComm 2#32 (sZ1 ⟨2, by decide⟩) ++ c0StOvlComm 3#32 (sZ1 ⟨3, by decide⟩) ++
         c0StOvlComm 6#32 (sZ1 ⟨5, by decide⟩) ++
       cmZ2 ++ c0StOvlComm 4#32 (sZ2 ⟨2, by decide⟩) ++ c0StOvlComm 5#32 (sZ2 ⟨3, by decide⟩) ++
         c0StOvlComm 7#32 (sZ2 ⟨5, by decide⟩) ++
       (sZ2 ⟨4, by decide⟩).map (.fifoPush 2) ++ dP.map (.fifoPop 3) ++
       c0FetchComm 4#32 4#32 constInv2PR3Words ++ c0P0MulComm dP constInv2PR3Words ++
       c0FetchComm 6#32 4#32 (sZ2 ⟨2, by decide⟩) ++ c0FetchComm 6#32 5#32 (sZ2 ⟨3, by decide⟩) ++
         cmN3 ++ [.fifoPush 0 3#32, .fifoPush 0 3#32] ++ (sN3 ⟨2, by decide⟩).map (.fifoPush 0) ++
         (sN3 ⟨3, by decide⟩).map (.fifoPush 2) ++
         c0FetchComm 6#32 7#32 (sZ2 ⟨5, by decide⟩) ++
           c0P0MulComm (sN3 ⟨4, by decide⟩) (sZ2 ⟨5, by decide⟩) ++
       c0FetchComm 6#32 2#32 (sZ1 ⟨2, by decide⟩) ++ c0FetchComm 6#32 3#32 (sZ1 ⟨3, by decide⟩) ++
         cmN2 ++ [.fifoPush 0 3#32, .fifoPush 0 2#32] ++ (sN2 ⟨2, by decide⟩).map (.fifoPush 0) ++
         (sN2 ⟨3, by decide⟩).map (.fifoPush 2) ++
         c0FetchComm 6#32 6#32 (sZ1 ⟨5, by decide⟩) ++
           c0P0MulComm (sN2 ⟨4, by decide⟩) (sZ1 ⟨5, by decide⟩) ++
       c0FetchComm 6#32 0#32 (sZ0 ⟨2, by decide⟩) ++ c0FetchComm 6#32 1#32 (sZ0 ⟨3, by decide⟩) ++
         cmN1 ++ [.fifoPush 0 3#32, .fifoPush 0 1#32] ++ (sN1 ⟨2, by decide⟩).map (.fifoPush 0) ++
         (sN1 ⟨3, by decide⟩).map (.fifoPush 2) ++
       u1.map (.fifoPop 3) ++ u2.map (.fifoPop 3) ++
       [.fifoPush 0 0#32, .fifoPush 0 1#32] ++ u1.map (.fifoPush 0) ++ u2.map (.fifoPush 0) ++
       c0WaitComm,
       sZ2 ⟨4, by decide⟩, sN3 ⟨2, by decide⟩, sN3 ⟨3, by decide⟩, sN2 ⟨2, by decide⟩,
       sN2 ⟨3, by decide⟩, sN1 ⟨2, by decide⟩, sN1 ⟨3, by decide⟩) := by
    unfold c0Phase0CSpec; dsimp only
    rw [show setC0Slot (setC0Slot (setC0Slot sInit ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM)
      ⟨2, by decide⟩ constRPWords = s0 from rfl, hDb]; dsimp only
    rw [show setC0Slot sDb ⟨2, by decide⟩ (sDb ⟨6, by decide⟩) = sD from rfl, hZ0]; dsimp only
    rw [hZ1]; dsimp only; rw [hZ2]; dsimp only
    rw [hinvZ3Eq]
    rw [show setC0Slot (setC0Slot (setC0Slot (setC0Slot sZ2 ⟨5, by decide⟩ constInv2PR3Words)
      ⟨4, by decide⟩ invZ3) ⟨0, by decide⟩ (sZ2 ⟨2, by decide⟩)) ⟨1, by decide⟩ (sZ2 ⟨3,
        by decide⟩) = sB3 from rfl, hN3]; dsimp only
    rw [hinvZ2Eq]
    rw [show setC0Slot (setC0Slot (setC0Slot (setC0Slot sN3 ⟨5, by decide⟩ (sZ2 ⟨5, by decide⟩))
      ⟨4, by decide⟩ invZ2) ⟨0, by decide⟩ (sZ1 ⟨2, by decide⟩)) ⟨1, by decide⟩ (sZ1 ⟨3,
        by decide⟩) = sB2 from rfl, hN2]; dsimp only
    rw [hinvZ1Eq]
    rw [show setC0Slot (setC0Slot (setC0Slot (setC0Slot sN2 ⟨5, by decide⟩ (sZ1 ⟨5, by decide⟩))
      ⟨4, by decide⟩ invZ1) ⟨0, by decide⟩ (sZ0 ⟨2, by decide⟩)) ⟨1, by decide⟩ (sZ0 ⟨3,
        by decide⟩) = sB1 from rfl, hN1]
  have hexAll :=
    ((((((((((((((((hexFwd.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hexPZ.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexDP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkFI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjFI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexFI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexMs).trans
      (hexM.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkJ3.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himJ3 ▸ h.2.1⟩))).trans
      (hexB3.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexB2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexB1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexPU1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexPU2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkEP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexSU1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))) |>.trans
      (hexSU2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans hexW |>.trans hblkInf
  refine ⟨_, rInf.1, imEnd, ?_, hexAll, (by rw [evalMegaBlock_pc, hpcW]; decide),
    (evalMegaBlock_trapped ..).trans hntW, (evalMegaBlock_pendingWb ..).trans hnpW, hldEnd,
    (by simp only [rInf, p0cSetInfOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspW]),
    (readWords_eq_of_agreeOutside hagInf (by decide) (by decide) (Or.inl (by decide))).trans
      hrdU1_2,
    (readWords_eq_of_agreeOutside hagInf (by decide) (by decide) (Or.inl (by decide))).trans hrdU2,
    (by
      rw [hspecEq]
      exact (readWords_eq_of_agreeOutside hagInf (by decide) (by decide) (Or.inl (by decide))).trans
        ((c0Slot_agree_ne (by decide) (by decide) (by decide) hagU2).trans
          ((c0Slot_agree_ne (by decide) (by decide) (by decide) hagU1).trans (hsN1M ⟨2,
            by decide⟩)))),
    (by rw [hspecEq]; exact (hsN1V ⟨2, by decide⟩).1),
    (by rw [hspecEq]; exact (hsN1V ⟨2, by decide⟩).2), WordMem.readWord_writeWord_same ..,
    fun w hw => by
      have h0N : (c0Slot 0).toNat / 4 = 944 := by decide
      have h1N : (c0Slot 1).toNat / 4 = 952 := by decide
      have h4N : (c0Slot 4).toNat / 4 = 976 := by decide
      have h5N : (c0Slot 5).toNat / 4 = 984 := by decide
      rw [hagInf w (Or.inl (by omega)), hagU2 w (Or.inr (by omega)), hagU1 w (Or.inr (by omega)),
        hprB1 w hw, hprB2 w hw, hprB3 w hw, hagJ3 w (Or.inl (by omega)),
        c0Word_agree_mul (by decide) hagM w (by omega), hagFI w (by omega) (Or.inr (by omega)),
        hagDP w (Or.inr (by omega)), hprFwd w hw]⟩
  rw [hspecEq]
  dsimp only [rEP] at hcmEP
  simp only [commProj_append, hcmFwd, hcmPZ, hcmDP,
    show commProj (evalMegaBlock p0cFetchInvOps cDP imDP []).2.2.2 = [] from rfl,
    show commProj [(0xc30#32, .pure)] = [] from rfl, hcmFI, hcmMs, hcmM,
    show commProj (evalMegaBlock p0cInitJOps cM imM []).2.2.2 = [] from rfl,
    hcmB3, hcmB2, hcmB1, hcmPU1, hcmPU2, hcmEP, hcmSU1, hcmSU2, hcmW,
    show commProj rInf.2.2.2 = [] from rfl,
    List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte,
    show (2 = 0) = False from by decide, show (3 = 1) = False from by decide,
    show (2 = 1) = False from by decide]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
