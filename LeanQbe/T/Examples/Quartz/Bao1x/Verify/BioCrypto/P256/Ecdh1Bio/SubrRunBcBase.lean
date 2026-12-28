/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.SubrMontRedFifo
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# 1-Core P-256 ECDH: 9-Slot Bytecode Interpreter `run_bc` (`0x2d8`) & `run_dbl_2y` (`0x2d0`)

Verifies `.Lbc_dec` (`0x2c0..0x2cc`), `run_bc` (`0x2d8..0x322`), and `run_dbl_2y` (`0x2d0..0x322`)
over `EcdhRun` by structural induction on `ops : List Bc9Op` in `.rodata` (`hwsAt progPtr
(encodeBc9Prog ops)`), connecting directly to `Curve2YMath.evalBc9Mont` over stack slots `S0..S8`
(`sp0 + 32 .. sp0 + 319`), with public-only `(pcs, obs)` trace determined solely by `ops`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. 9-Slot Stack Frame & `Bc9Op` Decode Arithmetic -/

/-- Byte address of bytecode stack slot `i : Fin 9` (`S0 = sp0 + 0x20 .. S8 = sp0 + 0x120`). -/
noncomputable def slotPtr (sp0 : BitVec 32) (i : Fin 9) : BitVec 32 :=
  sp0 + BitVec.ofNat 32 (32 * (i.val + 1))

/-- 288-byte separating conjunction of the 9 Montgomery field-element stack slots `S0..S8`. -/
noncomputable def slots9At (sp0 : BitVec 32) (S : Fin 9 → Fe8) : Mem 32 → Prop :=
  fe8At (slotPtr sp0 0) (S 0) ⋆ fe8At (slotPtr sp0 1) (S 1) ⋆
  fe8At (slotPtr sp0 2) (S 2) ⋆ fe8At (slotPtr sp0 3) (S 3) ⋆
  fe8At (slotPtr sp0 4) (S 4) ⋆ fe8At (slotPtr sp0 5) (S 5) ⋆
  fe8At (slotPtr sp0 6) (S 6) ⋆ fe8At (slotPtr sp0 7) (S 7) ⋆
  fe8At (slotPtr sp0 8) (S 8)

theorem slotPtr_aligned {sp0 : BitVec 32} (hsp : isAligned .W32 sp0 = true) (i : Fin 9) :
    isAligned .W32 (slotPtr sp0 i) = true := by
  dsimp only [slotPtr]
  exact isAligned32_add_const hsp _ (by omega)

theorem slotPtr_in_range {sp0 : BitVec 32}
    (hsp : 0x0d30 ≤ sp0.toNat ∧ sp0.toNat + 0x140 ≤ 0x1000) (i : Fin 9) :
    0x0d30 ≤ (slotPtr sp0 i).toNat ∧ (slotPtr sp0 i).toNat + 32 ≤ 0x1000 := by
  have hi := i.isLt
  dsimp only [slotPtr]
  rw [BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

theorem slots9At_extract {sp0 : BitVec 32} {S : Fin 9 → Fe8} (d : Fin 9) :
    ∃ Rest : Mem 32 → Prop,
      (∀ (dm : Mem 32) (F : Mem 32 → Prop),
        (dm =⋆ F ⋆ slots9At sp0 S) → (dm =⋆ F ⋆ fe8At (slotPtr sp0 d) (S d) ⋆ Rest)) ∧
      (∀ (v : Fe8) (dm : Mem 32) (F : Mem 32 → Prop),
        (dm =⋆ F ⋆ fe8At (slotPtr sp0 d) v ⋆ Rest) →
        (dm =⋆ F ⋆ slots9At sp0 (fun i => if i = d then v else S i))) := by
  have hpull :
      ∃ Rest : Mem 32 → Prop,
        ∀ (v : Fe8),
          slots9At sp0 (fun i => if i = d then v else S i) =
          (fe8At (slotPtr sp0 d) v ⋆ Rest) := by
    have hdEq : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by
      rcases d with ⟨k, hk⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rcases hdEq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨fe8At (slotPtr sp0 1) (S 1) ⋆ (fe8At (slotPtr sp0 2) (S 2) ⋆
          (fe8At (slotPtr sp0 3) (S 3) ⋆ (fe8At (slotPtr sp0 4) (S 4) ⋆
          (fe8At (slotPtr sp0 5) (S 5) ⋆ (fe8At (slotPtr sp0 6) (S 6) ⋆
          (fe8At (slotPtr sp0 7) (S 7) ⋆ fe8At (slotPtr sp0 8) (S 8))))))),
        fun v => by unfold slots9At; simp only [Fin.reduceEq, ↓reduceIte, Std.ExtHashMap.sep_assoc]⟩
    · refine ⟨fe8At (slotPtr sp0 0) (S 0) ⋆ (fe8At (slotPtr sp0 2) (S 2) ⋆
          (fe8At (slotPtr sp0 3) (S 3) ⋆ (fe8At (slotPtr sp0 4) (S 4) ⋆
          (fe8At (slotPtr sp0 5) (S 5) ⋆ (fe8At (slotPtr sp0 6) (S 6) ⋆
          (fe8At (slotPtr sp0 7) (S 7) ⋆ fe8At (slotPtr sp0 8) (S 8))))))),
        fun v => by
          unfold slots9At; simp only [Fin.reduceEq, ↓reduceIte, Std.ExtHashMap.sep_assoc]
          rw [Std.ExtHashMap.sep_comm_l]⟩
    · refine ⟨fe8At (slotPtr sp0 0) (S 0) ⋆ (fe8At (slotPtr sp0 1) (S 1) ⋆
          (fe8At (slotPtr sp0 3) (S 3) ⋆ (fe8At (slotPtr sp0 4) (S 4) ⋆
          (fe8At (slotPtr sp0 5) (S 5) ⋆ (fe8At (slotPtr sp0 6) (S 6) ⋆
          (fe8At (slotPtr sp0 7) (S 7) ⋆ fe8At (slotPtr sp0 8) (S 8))))))),
        fun v => by
          unfold slots9At; simp only [Fin.reduceEq, ↓reduceIte, Std.ExtHashMap.sep_assoc]
          rw [Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 1) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 0) _)]⟩
    · refine ⟨fe8At (slotPtr sp0 0) (S 0) ⋆ (fe8At (slotPtr sp0 1) (S 1) ⋆
          (fe8At (slotPtr sp0 2) (S 2) ⋆ (fe8At (slotPtr sp0 4) (S 4) ⋆
          (fe8At (slotPtr sp0 5) (S 5) ⋆ (fe8At (slotPtr sp0 6) (S 6) ⋆
          (fe8At (slotPtr sp0 7) (S 7) ⋆ fe8At (slotPtr sp0 8) (S 8))))))),
        fun v => by
          unfold slots9At; simp only [Fin.reduceEq, ↓reduceIte, Std.ExtHashMap.sep_assoc]
          rw [Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 2) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 1) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 0) _)]⟩
    · refine ⟨fe8At (slotPtr sp0 0) (S 0) ⋆ (fe8At (slotPtr sp0 1) (S 1) ⋆
          (fe8At (slotPtr sp0 2) (S 2) ⋆ (fe8At (slotPtr sp0 3) (S 3) ⋆
          (fe8At (slotPtr sp0 5) (S 5) ⋆ (fe8At (slotPtr sp0 6) (S 6) ⋆
          (fe8At (slotPtr sp0 7) (S 7) ⋆ fe8At (slotPtr sp0 8) (S 8))))))),
        fun v => by
          unfold slots9At; simp only [Fin.reduceEq, ↓reduceIte, Std.ExtHashMap.sep_assoc]
          rw [Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 3) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 2) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 1) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 0) _)]⟩
    · refine ⟨fe8At (slotPtr sp0 0) (S 0) ⋆ (fe8At (slotPtr sp0 1) (S 1) ⋆
          (fe8At (slotPtr sp0 2) (S 2) ⋆ (fe8At (slotPtr sp0 3) (S 3) ⋆
          (fe8At (slotPtr sp0 4) (S 4) ⋆ (fe8At (slotPtr sp0 6) (S 6) ⋆
          (fe8At (slotPtr sp0 7) (S 7) ⋆ fe8At (slotPtr sp0 8) (S 8))))))),
        fun v => by
          unfold slots9At; simp only [Fin.reduceEq, ↓reduceIte, Std.ExtHashMap.sep_assoc]
          rw [Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 4) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 3) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 2) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 1) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 0) _)]⟩
    · refine ⟨fe8At (slotPtr sp0 0) (S 0) ⋆ (fe8At (slotPtr sp0 1) (S 1) ⋆
          (fe8At (slotPtr sp0 2) (S 2) ⋆ (fe8At (slotPtr sp0 3) (S 3) ⋆
          (fe8At (slotPtr sp0 4) (S 4) ⋆ (fe8At (slotPtr sp0 5) (S 5) ⋆
          (fe8At (slotPtr sp0 7) (S 7) ⋆ fe8At (slotPtr sp0 8) (S 8))))))),
        fun v => by
          unfold slots9At; simp only [Fin.reduceEq, ↓reduceIte, Std.ExtHashMap.sep_assoc]
          rw [Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 5) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 4) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 3) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 2) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 1) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 0) _)]⟩
    · refine ⟨fe8At (slotPtr sp0 0) (S 0) ⋆ (fe8At (slotPtr sp0 1) (S 1) ⋆
          (fe8At (slotPtr sp0 2) (S 2) ⋆ (fe8At (slotPtr sp0 3) (S 3) ⋆
          (fe8At (slotPtr sp0 4) (S 4) ⋆ (fe8At (slotPtr sp0 5) (S 5) ⋆
          (fe8At (slotPtr sp0 6) (S 6) ⋆ fe8At (slotPtr sp0 8) (S 8))))))),
        fun v => by
          unfold slots9At; simp only [Fin.reduceEq, ↓reduceIte, Std.ExtHashMap.sep_assoc]
          rw [Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 6) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 5) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 4) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 3) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 2) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 1) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 0) _)]⟩
    · refine ⟨fe8At (slotPtr sp0 0) (S 0) ⋆ (fe8At (slotPtr sp0 1) (S 1) ⋆
          (fe8At (slotPtr sp0 2) (S 2) ⋆ (fe8At (slotPtr sp0 3) (S 3) ⋆
          (fe8At (slotPtr sp0 4) (S 4) ⋆ (fe8At (slotPtr sp0 5) (S 5) ⋆
          (fe8At (slotPtr sp0 6) (S 6) ⋆ fe8At (slotPtr sp0 7) (S 7))))))),
        fun v => by
          unfold slots9At; simp only [Fin.reduceEq, ↓reduceIte, Std.ExtHashMap.sep_assoc]
          rw [Std.ExtHashMap.sep_comm (fe8At (slotPtr sp0 7) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 6) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 5) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 4) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 3) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 2) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 1) _),
            Std.ExtHashMap.sep_comm_l (fe8At (slotPtr sp0 0) _)]⟩
  obtain ⟨B, hB⟩ := hpull
  have hS : (fun i => if i = d then S d else S i) = S := by
    funext i
    by_cases hi : i = d
    · subst hi; simp
    · simp [hi]
  have hE : slots9At sp0 S = (fe8At (slotPtr sp0 d) (S d) ⋆ B) := by
    simpa [hS] using hB (S d)
  exact ⟨B, fun dm F h => by rwa [hE, ← Std.ExtHashMap.sep_assoc] at h,
    fun v dm F h => by rwa [Std.ExtHashMap.sep_assoc, ← hB v] at h⟩

theorem slots9At_readable {sp0 : BitVec 32} {S : Fin 9 → Fe8} {F R : Mem 32 → Prop}
    {dm : Mem 32} (h : dm =⋆ F ⋆ (slots9At sp0 S ⋆ R)) (i : Fin 9) :
    Fe8Readable dm (slotPtr sp0 i) (S i) := by
  obtain ⟨Rest, hExt, _⟩ := slots9At_extract (sp0 := sp0) (S := S) i
  have h1 := hExt dm (F ⋆ R) (by ecancel)
  exact fe8Readable_of_sep (R := (F ⋆ R) ⋆ Rest) (by ecancel)

/-- Exact `.Lbc_dec` (`0x2c0..0x2ca`) ALU ops. -/
noncomputable def bcDecOps : List (Nat × Operation) :=
  [(4, .ANDI .a5 .a4 (.int64 15)), (2, .ADDI .a5 .a5 (.int64 1)),
   (2, .SLLI .a5 .a5 5), (2, .ADD .a5 .a5 .sp), (2, .SRLI .a4 .a4 4)]

private theorem evalAluOps_bcDec (rf : RegFile 32) :
    let rf' := evalAluOps rf bcDecOps
    let nib := rf.get .a4 &&& 15#32
    rf'.get .a5 = ((nib + 1#32) <<< 5) + rf.get .sp ∧
    rf'.get .a4 = (rf.get .a4).ushiftRight 4 ∧
    (∀ r, r ≠ .a4 → r ≠ .a5 → rf'.get r = rf.get r) := by
  dsimp only [bcDecOps, evalAluOps, evalAluOp32]
  have h15 : BitVec.setWidth 32 (15 : Int64).toBitVec = 15#32 := by decide
  have h1 : BitVec.setWidth 32 (1 : Int64).toBitVec = 1#32 := by decide
  rw [h15, h1]
  refine ⟨?_, ?_, fun r h4 h5 => ?_⟩
  · simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  · simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  · simp only [RegFile.get_set_of_ne _ h4.symm, RegFile.get_set_of_ne _ h5.symm]

private theorem evalAluOps_bcDec_eq {r0 r1 : RegFile 32} (h : r1 = evalAluOps r0 bcDecOps) :
    let nib := r0.get .a4 &&& 15#32
    r1.get .a5 = ((nib + 1#32) <<< 5) + r0.get .sp ∧
    r1.get .a4 = (r0.get .a4).ushiftRight 4 ∧
    (∀ r, r ≠ .a4 → r ≠ .a5 → r1.get r = r0.get r) :=
  h ▸ evalAluOps_bcDec r0

private theorem bcDec_nibble_slot (sp0 : BitVec 32) (i : Fin 9) :
    ((BitVec.ofNat 32 i.val + 1#32) <<< 5) + sp0 = slotPtr sp0 i := by
  dsimp only [slotPtr]
  apply BitVec.eq_of_toNat_eq
  have hi := i.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem bc9_decode_aux {opc d s1 s2 : Nat}
    (ho : opc < 4) (hd : d < 9) (h1 : s1 < 9) (h2 : s2 < 9) :
    let w : BitVec 32 := (BitVec.ofNat 16 (opc * 4096 + s2 * 256 + s1 * 16 + d)).zeroExtend 32
    w.ushiftRight 12 = BitVec.ofNat 32 opc ∧
    w &&& 15#32 = BitVec.ofNat 32 d ∧
    (w.ushiftRight 4) &&& 15#32 = BitVec.ofNat 32 s1 ∧
    ((w.ushiftRight 4).ushiftRight 4) &&& 15#32 = BitVec.ofNat 32 s2 := by
  intro w
  have hw : w.toNat = opc * 4096 + s2 * 256 + s1 * 16 + d := by
    dsimp only [w, BitVec.zeroExtend]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have h15 : (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 := rfl
  have hshr : ∀ (x : BitVec 32) (n : Nat), (x.ushiftRight n).toNat = x.toNat / 2 ^ n := by
    intro x n
    change (x >>> n).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [hshr, hw, BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod, hw, BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod, hshr, hw,
      BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod, hshr, hshr, hw,
      BitVec.toNat_ofNat]; omega

private theorem bc9Op_decode_fields (op : Bc9Op) :
    let w : BitVec 32 := op.encode.zeroExtend 32
    let opc := w.ushiftRight 12
    let n0 := w &&& 15#32
    let n1 := (w.ushiftRight 4) &&& 15#32
    let n2 := ((w.ushiftRight 4).ushiftRight 4) &&& 15#32
    match op with
    | .mul d s1 s2 =>
      opc = 0#32 ∧ n0 = BitVec.ofNat 32 d.val ∧ n1 = BitVec.ofNat 32 s1.val ∧
        n2 = BitVec.ofNat 32 s2.val
    | .sqr d s1 =>
      opc = 1#32 ∧ n0 = BitVec.ofNat 32 d.val ∧ n1 = BitVec.ofNat 32 s1.val ∧ n2 = 0#32
    | .add d s1 s2 =>
      opc = 2#32 ∧ n0 = BitVec.ofNat 32 d.val ∧ n1 = BitVec.ofNat 32 s1.val ∧
        n2 = BitVec.ofNat 32 s2.val
    | .sub d s1 s2 =>
      opc = 3#32 ∧ n0 = BitVec.ofNat 32 d.val ∧ n1 = BitVec.ofNat 32 s1.val ∧
        n2 = BitVec.ofNat 32 s2.val := by
  cases op with
  | mul d s1 s2 =>
    have h := bc9_decode_aux (opc := 0) (by decide) d.isLt s1.isLt s2.isLt
    dsimp only [Bc9Op.encode]
    rw [show s2.val * 256 + s1.val * 16 + d.val =
      0 * 4096 + s2.val * 256 + s1.val * 16 + d.val by omega]
    exact h
  | sqr d s1 =>
    have h := bc9_decode_aux (opc := 1) (s2 := 0) (by decide) d.isLt s1.isLt (by decide)
    dsimp only [Bc9Op.encode]
    rw [show 0x1000 + s1.val * 16 + d.val =
      1 * 4096 + 0 * 256 + s1.val * 16 + d.val by omega]
    exact h
  | add d s1 s2 =>
    have h := bc9_decode_aux (opc := 2) (by decide) d.isLt s1.isLt s2.isLt
    dsimp only [Bc9Op.encode]
    rw [show 0x2000 + s2.val * 256 + s1.val * 16 + d.val =
      2 * 4096 + s2.val * 256 + s1.val * 16 + d.val by omega]
    exact h
  | sub d s1 s2 =>
    have h := bc9_decode_aux (opc := 3) (by decide) d.isLt s1.isLt s2.isLt
    dsimp only [Bc9Op.encode]
    rw [show 0x3000 + s2.val * 256 + s1.val * 16 + d.val =
      3 * 4096 + s2.val * 256 + s1.val * 16 + d.val by omega]
    exact h

/-! ## 2. Public Trace Builders for `run_bc` & `run_dbl_2y` -/

noncomputable def bcDecLeak (retPc : BitVec 32) : LeakTrace 32 :=
  aluBlockLeak 0#32 0x2c0 bcDecOps ++ [.fetch 0x2cc#32 2, .jalr (retPc &&& ~~~1#32)]

noncomputable def bcOpHeadLeak (sp0 ptr : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x2dc#32 2, .load sp0 .W32,
   .fetch 0x2de#32 4, .load ptr .W16,
   .fetch 0x2e2#32 2,
   .fetch 0x2e4#32 2, .store sp0 .W32,
   .fetch 0x2e6#32 4, .fetch 0x2ea#32 2, .fetch 0x2ec#32 4, .branch false,
   .fetch 0x2f0#32 4, .jump] ++ bcDecLeak 0x2f4#32 ++
  [.fetch 0x2f4#32 2, .fetch 0x2f6#32 4, .jump] ++ bcDecLeak 0x2fa#32 ++
  [.fetch 0x2fa#32 2, .fetch 0x2fc#32 4, .jump] ++ bcDecLeak 0x300#32 ++
  [.fetch 0x300#32 2]

noncomputable def bcOpPcsObs (sp0 ptr : BitVec 32) (op : Bc9Op) :
    List (BitVec 32) × List BioObsStep :=
  let hd := bcOpHeadLeak sp0 ptr
  match op with
  | .mul d s1 s2 =>
    let dL : LeakTrace 32 := [.fetch 0x302#32 4, .branch true, .fetch 0x318#32 2, .jump]
    let (mp, mo) := feMulPcsObs sp0 (slotPtr sp0 d) (slotPtr sp0 s1) (slotPtr sp0 s2) 0x31a#32
    let tl : LeakTrace 32 := [.fetch 0x31a#32 2, .jump]
    (fetchPcsOfLeak hd ++ fetchPcsOfLeak dL ++ mp ++ fetchPcsOfLeak tl,
     obsTraceOfLeak hd ++ obsTraceOfLeak dL ++ mo ++ obsTraceOfLeak tl)
  | .sqr d s1 =>
    let dL : LeakTrace 32 :=
      [.fetch 0x302#32 4, .branch false, .fetch 0x306#32 2, .fetch 0x308#32 4, .branch true,
       .fetch 0x316#32 2, .fetch 0x318#32 2, .jump]
    let (mp, mo) := feMulPcsObs sp0 (slotPtr sp0 d) (slotPtr sp0 s1) (slotPtr sp0 s1) 0x31a#32
    let tl : LeakTrace 32 := [.fetch 0x31a#32 2, .jump]
    (fetchPcsOfLeak hd ++ fetchPcsOfLeak dL ++ mp ++ fetchPcsOfLeak tl,
     obsTraceOfLeak hd ++ obsTraceOfLeak dL ++ mo ++ obsTraceOfLeak tl)
  | .add d s1 s2 =>
    let l : LeakTrace 32 :=
      hd ++ [.fetch 0x302#32 4, .branch false, .fetch 0x306#32 2, .fetch 0x308#32 4, .branch false,
             .fetch 0x30c#32 2, .fetch 0x30e#32 4, .branch true, .fetch 0x31c#32 2, .jump] ++
      feAddBodyLeak 0x944#32 (slotPtr sp0 s1) (slotPtr sp0 s2) ++
      [.fetch (0x944#32 + 194#32) 2, .jump] ++
      lazyFoldAddLeak 0x88c#32 (slotPtr sp0 d) 0x31e#32 ++
      [.fetch 0x31e#32 2, .jump]
    (fetchPcsOfLeak l, obsTraceOfLeak l)
  | .sub d s1 s2 =>
    let l : LeakTrace 32 :=
      hd ++ [.fetch 0x302#32 4, .branch false, .fetch 0x306#32 2, .fetch 0x308#32 4, .branch false,
             .fetch 0x30c#32 2, .fetch 0x30e#32 4, .branch false, .fetch 0x312#32 2, .jump] ++
      feSubBodyLeak 0xa08#32 (slotPtr sp0 s1) (slotPtr sp0 s2) ++
      [.fetch (0xa08#32 + 190#32) 2, .jump] ++
      lazyFoldSubLeak 0x8e8#32 (slotPtr sp0 d) 0x314#32 ++
      [.fetch 0x314#32 2, .jump]
    (fetchPcsOfLeak l, obsTraceOfLeak l)

noncomputable def bcLoopPcsObs (sp0 savedRa : BitVec 32) : BitVec 32 → List Bc9Op →
    List (BitVec 32) × List BioObsStep
  | ptr, [] =>
    let l : LeakTrace 32 :=
      [.fetch 0x2dc#32 2, .load sp0 .W32, .fetch 0x2de#32 4, .load ptr .W16,
       .fetch 0x2e2#32 2, .fetch 0x2e4#32 2, .store sp0 .W32,
       .fetch 0x2e6#32 4, .fetch 0x2ea#32 2, .fetch 0x2ec#32 4, .branch true,
       .fetch 0x320#32 2, .load (sp0 + 4#32) .W32, .fetch 0x322#32 2,
       .jalr (savedRa &&& ~~~1#32)]
    (fetchPcsOfLeak l, obsTraceOfLeak l)
  | ptr, op :: rest =>
    let (p1, o1) := bcOpPcsObs sp0 ptr op
    let (p2, o2) := bcLoopPcsObs sp0 savedRa (ptr + 2#32) rest
    (p1 ++ p2, o1 ++ o2)

noncomputable def runBcPcsObs (sp0 progPtr savedRa : BitVec 32) (ops : List Bc9Op) :
    List (BitVec 32) × List BioObsStep :=
  let proL : LeakTrace 32 :=
    [.fetch 0x2d8#32 2, .store (sp0 + 4#32) .W32, .fetch 0x2da#32 2, .store sp0 .W32]
  let (lp, lo) := bcLoopPcsObs sp0 savedRa progPtr ops
  (fetchPcsOfLeak proL ++ lp, obsTraceOfLeak proL ++ lo)

noncomputable def runDbl2yPcsObs (sp0 savedRa : BitVec 32) :
    List (BitVec 32) × List BioObsStep :=
  let (rp, ro) := runBcPcsObs sp0 0x0cc0#32 savedRa bcDbl2yProg
  ([0x2d0#32, 0x2d4#32] ++ rp, [mkStepObs 0x2d0#32, mkStepObs 0x2d4#32] ++ ro)

/-! ## 3. Pure `.Lbc_dec` (`0x2c0`) & Single-Op Execution (`0x2dc → 0x2dc`) -/

theorem bcDec_pure_spec {d : MachineData 32} {tr : LeakTrace 32} :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .a3) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs = evalAluOps d.regs bcDecOps ∧
        st.leak = tr ++ bcDecLeak (d.regs.get .a3))
      ⟨⟨d, pcAt 0#32 0x2c0⟩, tr⟩ := by
  refine ecdh_aluBlock_step (byteLen := 12) bcDecOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hpcC : 0x2c0 + blockByteSize bcDecOps = 0x2cc := rfl
  rw [hpcC]
  have ha3 : (evalAluOps d.regs bcDecOps).get .a3 = d.regs.get .a3 :=
    (evalAluOps_bcDec d.regs).2.2 .a3 (by decide) (by decide)
  refine reloc_jr_step (off := 0x2cc) (sz := 2) (rs1 := .a3)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)) ?_
  rw [ha3]
  refine .done _ ⟨rfl, rfl, rfl, ?_⟩
  dsimp only [bcDecLeak]
  simp only [List.append_assoc, BitVec.zero_add]

theorem bcOp_head_pure {sp0 ptr : BitVec 32} {op : Bc9Op} {d : MachineData 32}
    {Rhw Rsp : Mem 32 → Prop} {tr : LeakTrace 32}
    (hspAl : isAligned .W32 sp0 = true) (hptrAl : isAligned .W16 ptr = true)
    (hsp : d.regs.get .sp = sp0)
    (hmemSp : d.dmem =⋆ Eq ((UInt32.ofBitVec ptr).At sp0) ⋆ Rsp)
    (hmemHw : d.dmem =⋆ Eq ((UInt16.ofBitVec op.encode).At ptr) ⋆ Rhw) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = pcAt 0#32 0x302 ∧
        (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆ Rsp) ∧
        st.ms.data.regs.get .sp = sp0 ∧
        (match op with
         | .mul dst s1 s2 =>
           st.ms.data.regs.get .t0 = 0#32 ∧ st.ms.data.regs.get .a0 = slotPtr sp0 dst ∧
           st.ms.data.regs.get .a1 = slotPtr sp0 s1 ∧ st.ms.data.regs.get .a2 = slotPtr sp0 s2
         | .sqr dst s1 =>
           st.ms.data.regs.get .t0 = 1#32 ∧ st.ms.data.regs.get .a0 = slotPtr sp0 dst ∧
           st.ms.data.regs.get .a1 = slotPtr sp0 s1
         | .add dst s1 s2 =>
           st.ms.data.regs.get .t0 = 2#32 ∧ st.ms.data.regs.get .a0 = slotPtr sp0 dst ∧
           st.ms.data.regs.get .a1 = slotPtr sp0 s1 ∧ st.ms.data.regs.get .a2 = slotPtr sp0 s2
         | .sub dst s1 s2 =>
           st.ms.data.regs.get .t0 = 3#32 ∧ st.ms.data.regs.get .a0 = slotPtr sp0 dst ∧
           st.ms.data.regs.get .a1 = slotPtr sp0 s1 ∧ st.ms.data.regs.get .a2 = slotPtr sp0 s2) ∧
        st.leak = tr ++ bcOpHeadLeak sp0 ptr)
      ⟨⟨d, pcAt 0#32 0x2dc⟩, tr⟩ := by
  rcases d with ⟨rf, dm, csrs⟩
  dsimp only at hsp hmemSp hmemHw
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .sp) (v := ptr)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp, BitVec.add_zero]; exact hmemSp) (by rw [hsp, BitVec.add_zero]; exact hspAl) ?_
  have ha3_1 : (rf.set .a3 ptr).get .a3 = ptr := RegFile.get_set_same _ (by decide) _
  refine reloc_lhu_off (sz := 4) (off := 0) (rd := .a4) (rs1 := .a3) (v := op.encode)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [ha3_1, BitVec.add_zero]; exact hmemHw) (by rw [ha3_1, BitVec.add_zero]; exact hptrAl) ?_
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a3 .a3 (.int64 2))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hsp1 : (evalAluOps ((rf.set .a3 ptr).set .a4 (op.encode.zeroExtend 32))
      [(2, .ADDI .a3 .a3 (.int64 2))]).get .sp = sp0 := by
    dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), hsp]
  have ha3_2 : (evalAluOps ((rf.set .a3 ptr).set .a4 (op.encode.zeroExtend 32))
      [(2, .ADDI .a3 .a3 (.int64 2))]).get .a3 = ptr + 2#32 := by
    dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), ha3_1]
    wnf_bv
  refine reloc_sw_off (sz := 2) (off := 0) (rs1 := .sp) (rs2 := .a3) (old := ptr) (R := Rsp)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp1, BitVec.add_zero]; exact hmemSp) (by rw [hsp1, BitVec.add_zero]; exact hspAl)
    fun dm1 hdm1 => ?_
  rw [hsp1, ha3_2, BitVec.add_zero] at hdm1
  refine ecdh_aluBlock_step (byteLen := 6) [(4, .SRLI .t0 .a4 12), (2, .ADDI .a5 .x0 (.int64 15))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hf := bc9Op_decode_fields op
  have ht0Ne15 : ((op.encode.zeroExtend 32).ushiftRight 12 == 15#32) = false := by
    cases op <;> simp only [hf.1] <;> decide
  have hbeqF : ((evalAluOps (evalAluOps ((rf.set .a3 ptr).set .a4 (op.encode.zeroExtend 32))
      [(2, .ADDI .a3 .a3 (.int64 2))])
      [(4, .SRLI .t0 .a4 12), (2, .ADDI .a5 .x0 (.int64 15))]).get .t0 ==
      (evalAluOps (evalAluOps ((rf.set .a3 ptr).set .a4 (op.encode.zeroExtend 32))
      [(2, .ADDI .a3 .a3 (.int64 2))])
      [(4, .SRLI .t0 .a4 12), (2, .ADDI .a5 .x0 (.int64 15))]).get .a5) = false := by
    dsimp only [evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, RegFile.get_x0, BitVec.zero_add]
    exact ht0Ne15
  refine reloc_beq_step (off := 0x2ec) (sz := 4) (rs1 := .t0) (rs2 := .a5) (delta := 52)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (fun h => by rw [hbeqF] at h; cases h) (fun h => by rw [hbeqF] at h; cases h)
    (fun h => by rw [hbeqF] at h; cases h) ?_
  dsimp only
  rw [hbeqF]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- 3 calls to .Lbc_dec (0x2f0, 0x2f6, 0x2fc)
  refine reloc_jal_step (off := 0x2f0) (sz := 4) (rd := .a3) (delta := -48)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpc0 : pcAt 0#32 (((0x2f0 : Nat) : Int) + (-48 : Int64).toInt).toNat = pcAt 0#32 0x2c0 := by
    unfold pcAt; decide
  rw [hpc0]
  refine eventually_trans _ _ _ _ bcDec_pure_spec fun st1 ⟨hpc1, hdm1', hrf1, hlk1⟩ => ?_
  rcases st1 with ⟨⟨⟨rf1, dm1', csrs1⟩, pc1⟩, tr1⟩
  dsimp only at hpc1 hdm1' hrf1 hlk1
  have hpc2f4 : pc1 = pcAt 0#32 0x2f4 := by
    rw [hpc1, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  subst hpc2f4 hdm1'
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADD .a0 .x0 .a5)]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x2f6) (sz := 4) (rd := .a3) (delta := -54)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpc1' : pcAt 0#32 (((0x2f6 : Nat) : Int) + (-54 : Int64).toInt).toNat = pcAt 0#32 0x2c0 := by
    unfold pcAt; decide
  rw [hpc1']
  refine eventually_trans _ _ _ _ bcDec_pure_spec fun st2 ⟨hpc2, hdm2', hrf2, hlk2⟩ => ?_
  rcases st2 with ⟨⟨⟨rf2, dm2', csrs2⟩, pc2⟩, tr2⟩
  dsimp only at hpc2 hdm2' hrf2 hlk2
  have hpc2fa : pc2 = pcAt 0#32 0x2fa := by
    rw [hpc2, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  subst hpc2fa hdm2'
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADD .a1 .x0 .a5)]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x2fc) (sz := 4) (rd := .a3) (delta := -60)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpc2' : pcAt 0#32 (((0x2fc : Nat) : Int) + (-60 : Int64).toInt).toNat = pcAt 0#32 0x2c0 := by
    unfold pcAt; decide
  rw [hpc2']
  refine eventually_trans _ _ _ _ bcDec_pure_spec fun st3 ⟨hpc3, hdm3', hrf3, hlk3⟩ => ?_
  rcases st3 with ⟨⟨⟨rf3, dm3', csrs3⟩, pc3⟩, tr3⟩
  dsimp only at hpc3 hdm3' hrf3 hlk3
  have hpc300 : pc3 = pcAt 0#32 0x300 := by
    rw [hpc3, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  subst hpc300 hdm3'
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADD .a2 .x0 .a5)]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hd1 := evalAluOps_bcDec_eq hrf1
  have hd2 := evalAluOps_bcDec_eq hrf2
  have hd3 := evalAluOps_bcDec_eq hrf3
  dsimp only at hd1 hd2 hd3
  have hbaseRegs :
      rf1.get .sp = sp0 ∧ rf1.get .t0 = (op.encode.zeroExtend 32).ushiftRight 12 ∧
      rf1.get .a5 = (((op.encode.zeroExtend 32 &&& 15#32) + 1#32) <<< 5) + sp0 ∧
      rf1.get .a4 = (op.encode.zeroExtend 32).ushiftRight 4 := by
    have hsp' := hd1.2.2 .sp (by decide) (by decide)
    have ht0' := hd1.2.2 .t0 (by decide) (by decide)
    have ha5' := hd1.1
    have ha4' := hd1.2.1
    dsimp only [evalAluOps, evalAluOp32] at hsp' ht0' ha5' ha4'
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hsp] at hsp' ht0' ha5' ha4'
    exact ⟨hsp', ht0', ha5', ha4'⟩
  have hmidRegs :
      rf2.get .sp = sp0 ∧ rf2.get .t0 = (op.encode.zeroExtend 32).ushiftRight 12 ∧
      rf2.get .a0 = rf1.get .a5 ∧
      rf2.get .a5 = ((((op.encode.zeroExtend 32).ushiftRight 4 &&& 15#32) + 1#32) <<< 5) + sp0 ∧
      rf2.get .a4 = ((op.encode.zeroExtend 32).ushiftRight 4).ushiftRight 4 := by
    have hsp' := hd2.2.2 .sp (by decide) (by decide)
    have ht0' := hd2.2.2 .t0 (by decide) (by decide)
    have ha0' := hd2.2.2 .a0 (by decide) (by decide)
    have ha5' := hd2.1
    have ha4' := hd2.2.1
    dsimp only [evalAluOps, evalAluOp32] at hsp' ht0' ha0' ha5' ha4'
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, RegFile.get_x0, BitVec.zero_add,
      hbaseRegs.1, hbaseRegs.2.1, hbaseRegs.2.2.2] at hsp' ht0' ha0' ha5' ha4'
    exact ⟨hsp', ht0', ha0', ha5', ha4'⟩
  have hfinRegs :
      rf3.get .sp = sp0 ∧ rf3.get .t0 = (op.encode.zeroExtend 32).ushiftRight 12 ∧
      rf3.get .a0 = rf1.get .a5 ∧ rf3.get .a1 = rf2.get .a5 ∧
      rf3.get .a5 =
        (((((op.encode.zeroExtend 32).ushiftRight 4).ushiftRight 4 &&& 15#32) + 1#32) <<< 5) +
          sp0 := by
    have hsp' := hd3.2.2 .sp (by decide) (by decide)
    have ht0' := hd3.2.2 .t0 (by decide) (by decide)
    have ha0' := hd3.2.2 .a0 (by decide) (by decide)
    have ha1' := hd3.2.2 .a1 (by decide) (by decide)
    have ha5' := hd3.1
    dsimp only [evalAluOps, evalAluOp32] at hsp' ht0' ha0' ha1' ha5'
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, RegFile.get_x0, BitVec.zero_add,
      hmidRegs.1, hmidRegs.2.1, hmidRegs.2.2.1, hmidRegs.2.2.2.2] at hsp' ht0' ha0' ha1' ha5'
    exact ⟨hsp', ht0', ha0', ha1', ha5'⟩
  refine .done _ ⟨rfl, hdm1, ?_, ?_, ?_⟩
  · dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), hfinRegs.1]
  · dsimp only [evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, RegFile.get_x0, BitVec.zero_add,
      hfinRegs.2.1, hfinRegs.2.2.1, hfinRegs.2.2.2.1, hfinRegs.2.2.2.2,
      hbaseRegs.2.2.1, hmidRegs.2.2.2.1]
    cases op with
    | mul dst s1 s2 =>
      dsimp only at hf
      rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2,
        bcDec_nibble_slot sp0 dst, bcDec_nibble_slot sp0 s1, bcDec_nibble_slot sp0 s2]
      exact ⟨rfl, rfl, rfl, rfl⟩
    | sqr dst s1 =>
      dsimp only at hf
      rw [hf.1, hf.2.1, hf.2.2.1, bcDec_nibble_slot sp0 dst, bcDec_nibble_slot sp0 s1]
      exact ⟨rfl, rfl, rfl⟩
    | add dst s1 s2 =>
      dsimp only at hf
      rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2,
        bcDec_nibble_slot sp0 dst, bcDec_nibble_slot sp0 s1, bcDec_nibble_slot sp0 s2]
      exact ⟨rfl, rfl, rfl, rfl⟩
    | sub dst s1 s2 =>
      dsimp only at hf
      rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2,
        bcDec_nibble_slot sp0 dst, bcDec_nibble_slot sp0 s1, bcDec_nibble_slot sp0 s2]
      exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [hlk3, hlk2, hlk1]
    simp only [hsp, ha3_1, hsp1, BitVec.add_zero]
    rw [RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide),
      RegFile.get_set_same _ (by decide)]
    dsimp only [bcOpHeadLeak, bcDecLeak, aluBlockLeak, blockByteSize]
    simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]

/-! ## 4. Single-Op Dispatch (`0x2dc → 0x2dc`), Loop Induction & `run_bc` / `run_dbl_2y` -/

theorem ecdhPureLeakOk_bcOpHead {sp0 ptr : BitVec 32}
    (hsp : 0x0d30 ≤ sp0.toNat ∧ sp0.toNat < 0x1000) :
    EcdhPureLeakOk (bcOpHeadLeak sp0 ptr) := by
  have hdec : ∀ r, EcdhPureLeakOk (bcDecLeak r) := fun r =>
    EcdhPureLeakOk.append (ecdhPureLeakOk_aluBlock (by decide +kernel))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h))
  unfold bcOpHeadLeak
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_fetch_store
        (by simp only [fetchPcsOfLeak]; decide +kernel) fun a _ h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
            LeakEvent.store.injEq] at h
          rcases h with ⟨rfl, _⟩; exact hsp)
      (hdec 0x2f4#32))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h)))
      (hdec 0x2fa#32))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h)))
      (hdec 0x300#32))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h))


theorem nat_mod_eq_fpSub_of_int_mod {x a b : Nat}
    (h : (x : Int) % p256 = ((a : Int) - b) % p256) :
    x % p256 = fpSub a b % p256 := by
  unfold fpSub
  have hp : (0 : Nat) < p256 := by decide
  have ha : a % p256 < p256 := Nat.mod_lt _ hp
  have hb : b % p256 < p256 := Nat.mod_lt _ hp
  have h1 : ((x % p256 : Nat) : Int) = (x : Int) % p256 := by rw [Int.natCast_emod]
  have h2 : (((a % p256 + (p256 - b % p256)) % p256 : Nat) : Int) =
      ((a : Int) - b) % p256 := by
    rw [Int.natCast_emod, Int.natCast_add, Int.ofNat_sub (by omega),
      Int.natCast_emod, Int.natCast_emod]
    have hdivA := Nat.div_add_mod a p256
    have hdivB := Nat.div_add_mod b p256
    have hdiff : ((a : Int) % p256 + ((p256 : Int) - (b : Int) % p256)) =
        ((a : Int) - b) + (p256 : Int) * (1 + (b / p256 : Nat) - (a / p256 : Nat)) := by
      have haI : (a : Int) = (p256 : Int) * (a / p256 : Nat) + (a % p256 : Nat) := by omega
      have hbI : (b : Int) = (p256 : Int) * (b / p256 : Nat) + (b % p256 : Nat) := by omega
      rw [← Int.natCast_emod, ← Int.natCast_emod]
      grind
    rw [hdiff, Int.add_mul_emod_self_left]
  rw [Nat.mod_mod]
  omega

theorem isAligned_u16_add2 {ptr : BitVec 32} (hpAl : isAligned .W16 ptr = true) :
    isAligned .W16 (ptr + 2#32) = true := by
  rw [isAligned_iff_mod] at hpAl ⊢
  simp only [MemWidth.bytes, BitVec.toNat_add, BitVec.toNat_ofNat] at hpAl ⊢
  omega

theorem sp_sub16_rng {sp0 : BitVec 32}
    (hspRng : 0x0d30 ≤ (sp0 - 16#32).toNat ∧ sp0.toNat + 0x140 ≤ 0x1000 ∧ 0x0d30 ≤ sp0.toNat) :
    0x0d30 ≤ (sp0 - 16#32).toNat ∧ (sp0 - 16#32).toNat + 12 ≤ 0x1000 := by
  have hspSub : (sp0 - 16#32).toNat = sp0.toNat - 16 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  omega

theorem pc_setWidth_of_ret_bc {pc : Int64} {ra : BitVec 32}
    (h : pc = Int64.ofBitVec ((ra &&& ~~~1#32).zeroExtend 64)) :
    pc.toBitVec.setWidth 32 = ra &&& ~~~1#32 := by
  rw [h]; unfold BitVec.zeroExtend; apply BitVec.eq_of_toNat_eq
  simp only [Int64.toBitVec_ofBitVec, BitVec.toNat_setWidth]
  have := (ra &&& ~~~1#32).isLt; omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
