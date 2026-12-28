/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.IoKit
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Memory/Field Wrappers & Register-Preserving `copy_w`/`cmov_w`/`zero_w` (`SubrMemUtil`)

Pure RV32IMC + `{x26, x27}` Kraken `Eventually (byteStepCT ...)` specifications on `ecdhImg`
directly reusing `P256.Subr` (`copy_w`, `cmov_w`, `zero_w`):
1. `ecdh_aluBlock_step` (O(chunks) multi-instruction pure-ALU stepping helper on `ecdhImg`).
2. `fe8At` ↔ `wordsAt` separation-logic bridges (`fe8At_eq_wordsAt`, `wordsAt_append`).
3. `ecdh_copyW_ptrs_spec`, `ecdh_zeroW_gp_spec`, `ecdh_cmovW_regs_spec`.
4. Tail-call wrappers: `zero8` (`0x864`), `copy8_r` (`0x868`), `cmov8_r` (`0x874`),
   `cmov8` (`0x87c`), `copy16` (`0x880`), `copy8` (`0x884`), `cmov16` (`0x888`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Fast Chunk-Sliced ALU Block Stepper & `fe8At` ↔ `wordsAt` Bridges -/

/-- Step a straight-line pure-ALU block at offset `off` inside `ecdhImg` in ONE call via
chunk-aware `bioSliceHws` (O(chunks) kernel depth, zero `ecdhImg` unfolding). -/
theorem ecdh_aluBlock_step {off byteLen : Nat} (ops : List (Nat × Operation))
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (he : off % 2 = 0) (hle : off + byteLen ≤ 3054)
    (hlen : (bioSliceHws p256_ecdh_1core off (off + byteLen)).length * 2 = byteLen)
    (hblk : decodeHwsAluBlock (bioSliceHws p256_ecdh_1core off (off + byteLen)) 0 ops.length =
      some ops)
    (hcont : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32) post
      ⟨⟨{ d with regs := evalAluOps d.regs ops }, pcAt 0#32 (off + blockByteSize ops)⟩,
        tr ++ aluBlockLeak 0#32 off ops⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32) post
      ⟨⟨d, pcAt 0#32 off⟩, tr⟩ := by
  have h1527 : bioRegionsHwLen p256_ecdh_1core.textRegions = 1527 := by decide
  have hsub : SubImageAt ecdhImg
      (bioHalfwordsToBytes (bioSliceHws p256_ecdh_1core off (off + byteLen))) 0#32
      (BitVec.ofNat 32 off) :=
    subImageAt_bioImage_of_hwSlice he (by rw [h1527]; decide) (by rw [h1527]; omega)
      (by
        have hlen' : (bioSliceHws p256_ecdh_1core off (off + byteLen)).length =
            (off + byteLen - off) / 2 := by omega
        rw [hlen']; rfl)
  have hsz : (bioHalfwordsToBytes (bioSliceHws p256_ecdh_1core off (off + byteLen))).size =
      byteLen := by rw [size_bioHalfwordsToBytes]; omega
  have hbaseAl : (BitVec.ofNat 32 off).toNat % 2 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)]; exact he
  have hfitSub : (BitVec.ofNat 32 off).toNat +
      (bioHalfwordsToBytes (bioSliceHws p256_ecdh_1core off (off + byteLen))).size ≤ 2 ^ 32 := by
    rw [hsz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)]; omega
  have hpc0 : pcAt (BitVec.ofNat 32 off) 0 = pcAt 0#32 off := by
    unfold pcAt; simp [BitVec.zero_add, BitVec.add_zero]
  have hpc1 : pcAt (BitVec.ofNat 32 off) (0 + blockByteSize ops) =
      pcAt 0#32 (off + blockByteSize ops) := by
    unfold pcAt; simp only [Nat.zero_add, BitVec.zero_add, BitVec.ofNat_add]
  have hlk : aluBlockLeak (BitVec.ofNat 32 off) 0 ops = aluBlockLeak 0#32 off ops := by
    suffices ∀ (k : Nat) (l : List (Nat × Operation)),
        aluBlockLeak (BitVec.ofNat 32 off) k l = aluBlockLeak 0#32 (off + k) l by
      simpa using this 0 ops
    intro k l
    induction l generalizing k with
    | nil => rfl
    | cons hd rest ih =>
      rcases hd with ⟨sz, op⟩
      simp only [aluBlockLeak, BitVec.zero_add, BitVec.ofNat_add, List.cons.injEq, true_and]
      simpa [Nat.add_assoc] using ih (k + sz)
  have hstepSub : Eventually
      (byteStepCT Config.rv32imc CtProfile.bao1x
        (bioHalfwordsToBytes (bioSliceHws p256_ecdh_1core off (off + byteLen)))
        (BitVec.ofNat 32 off))
      (fun st => st = ⟨⟨{ d with regs := evalAluOps d.regs ops },
        pcAt 0#32 (off + blockByteSize ops)⟩, tr ++ aluBlockLeak 0#32 off ops⟩)
      ⟨⟨d, pcAt (BitVec.ofNat 32 off) 0⟩, tr⟩ := by
    refine reloc_aluBlock_step ops hbaseAl hfitSub (decodeAluBlock_of_hws (by decide) hblk) ?_
    rw [hpc1, hlk]; exact .done _ rfl
  have hstepImg := eventually_byteStepCT_subimage hsub hstepSub
  rw [hpc0] at hstepImg
  exact eventually_trans _ _ _ _ hstepImg fun st hst => hst ▸ hcont

private theorem u32_toBytes_eq' (w : BitVec 32) :
    (UInt32.ofBitVec w).toBytes = u32ToLEBytes w := by
  have hbyte : ∀ (x : Int) (k : Nat),
      x % 256 = (((w.toNat / 2 ^ k) % 256 : Nat) : Int) →
      (x.take 8).toNat.toUInt8 = UInt8.ofBitVec (w.extractLsb' k 8) := fun x k hx => by
    have htake : x.take 8 = x % 256 := rfl
    rw [htake, hx, Int.toNat_natCast]
    apply UInt8.toBitVec_inj.mp; rw [UInt8.toBitVec_ofBitVec]; apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 8 ((w.toNat / 2 ^ k) % 256)).toNat = (w.extractLsb' k 8).toNat
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hw := w.isLt
  have hmod : w.toInt = (w.toNat : Int) ∨ w.toInt = (w.toNat : Int) - 2 ^ 32 := by
    rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def]; split <;> omega
  simp only [UInt32.toBytes, u32ToLEBytes, Int.toBytes]
  rw [hbyte _ 0 (by rcases hmod with h | h <;> omega),
    hbyte _ 8 (by rcases hmod with h | h <;> omega),
    hbyte _ 16 (by rcases hmod with h | h <;> omega),
    hbyte _ 24 (by rcases hmod with h | h <;> omega)]

theorem wordsAt_eq_bytesAt_pub (base : BitVec 32) (ws : List (BitVec 32))
    (hfit : 4 * ws.length ≤ 2 ^ 32) :
    wordsAt base ws = Eq ((words32ToBytes ws).At base) := by
  induction ws generalizing base with
  | nil =>
    funext m
    have h0 : ([] : List UInt8).At base = ∅ := by
      apply Std.ExtHashMap.ext_getElem?; intro k
      rw [Std.ExtHashMap.getElem?_empty,
        Std.ExtHashMap.getElem?_eq_none (by simp [_root_.mem_At_iff])]
    rw [wordsAt, words32ToBytes, h0]
  | cons w rest ih =>
    have hfit' : 4 * rest.length ≤ 2 ^ 32 := by simp at hfit; omega
    rw [wordsAt, ih (base + 4#32) hfit', words32ToBytes,
      show (UInt32.ofBitVec w).At base = (u32ToLEBytes w).At base by
        rw [UInt32.At, u32_toBytes_eq']]
    have hsep := Mem.At_append_sep (u32ToLEBytes w) (words32ToBytes rest) base
      (by rw [words32ToBytes_length]; simp [u32ToLEBytes] at *; omega)
    simpa [u32ToLEBytes] using hsep.symm

private theorem u32At_sep_eq_empty (a w : BitVec 32) :
    (Eq ((UInt32.ofBitVec w).At a) ⋆ Eq ∅) = Eq ((UInt32.ofBitVec w).At a) := by
  have h1 : (Eq ((UInt32.ofBitVec w).At a) ⋆ Eq ∅) = wordsAt a [w] := rfl
  rw [h1, wordsAt_eq_bytesAt_pub _ _ (by simp)]
  simp [words32ToBytes, UInt32.At, u32_toBytes_eq']

/-- Equivalence between `fe8At a x` and `wordsAt a x.toList`. -/
theorem fe8At_eq_wordsAt (a : BitVec 32) (x : Fe8) :
    fe8At a x = wordsAt a x.toList := by
  simp only [fe8At, Fe8.toList, wordsAt, BitVec.add_assoc,
    show (4#32 + 4#32 : BitVec 32) = 8#32 by decide,
    show (8#32 + 4#32 : BitVec 32) = 12#32 by decide,
    show (12#32 + 4#32 : BitVec 32) = 16#32 by decide,
    show (16#32 + 4#32 : BitVec 32) = 20#32 by decide,
    show (20#32 + 4#32 : BitVec 32) = 24#32 by decide,
    show (24#32 + 4#32 : BitVec 32) = 28#32 by decide,
    u32At_sep_eq_empty, Std.ExtHashMap.sep_assoc]

theorem wordsAt_append (a : BitVec 32) (xs ys : List (BitVec 32))
    (hfit : 4 * (xs.length + ys.length) ≤ 2 ^ 32) :
    wordsAt a (xs ++ ys) = (wordsAt a xs ⋆ wordsAt (a + BitVec.ofNat 32 (4 * xs.length)) ys) := by
  rw [wordsAt_eq_bytesAt_pub _ _ (by rw [List.length_append]; exact hfit),
    wordsAt_eq_bytesAt_pub _ _ (by omega), wordsAt_eq_bytesAt_pub _ _ (by omega),
    words32ToBytes_append]
  have hsep := Mem.At_append_sep (words32ToBytes xs) (words32ToBytes ys) a
    (by rw [words32ToBytes_length, words32ToBytes_length]; omega)
  rwa [words32ToBytes_length] at hsep

theorem fe8_ofList_toList (ws : List (BitVec 32)) (h : ws.length = 8) :
    ∃ x : Fe8, x.toList = ws := by
  match ws, h with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    exact ⟨⟨w0, w1, w2, w3, w4, w5, w6, w7⟩, rfl⟩

theorem fe8_zero_toList :
    (⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ : Fe8).toList = List.replicate 8 0#32 := rfl

theorem fe8_zero_val :
    (⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ : Fe8).val = 0 := by decide

theorem cmovWords_zero (dst src : List (BitVec 32)) (h : src.length = dst.length) :
    cmovWords 0#32 dst src = dst := by
  induction dst generalizing src with
  | nil => cases src with | nil => rfl | cons _ _ => cases h
  | cons d ds ih =>
    cases src with
    | nil => cases h
    | cons s ss =>
      simp only [cmovWords, BitVec.and_zero, BitVec.xor_zero, List.cons.injEq, true_and]
      exact ih ss (Nat.succ.inj h)

theorem cmovWords_allOnes (dst src : List (BitVec 32)) (h : src.length = dst.length) :
    cmovWords 0xffffffff#32 dst src = src := by
  induction dst generalizing src with
  | nil => cases src with | nil => rfl | cons _ _ => cases h
  | cons d ds ih =>
    cases src with
    | nil => cases h
    | cons s ss =>
      simp only [cmovWords, List.cons.injEq]
      exact ⟨by wnf_bv, ih ss (Nat.succ.inj h)⟩

private theorem bv32_pred_eq (k : Nat) :
    BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem sep_rot2 {A B C D E : Mem 32 → Prop} {m : Mem 32}
    (h : m =⋆ A ⋆ B ⋆ (C ⋆ D ⋆ E)) : m =⋆ C ⋆ D ⋆ (A ⋆ B ⋆ E) := by
  have heq : (A ⋆ B ⋆ (C ⋆ D ⋆ E)) = (C ⋆ D ⋆ (A ⋆ B ⋆ E)) := by ecancel
  exact heq ▸ h

private theorem sep_rot1 {A B C : Mem 32 → Prop} {m : Mem 32}
    (h : m =⋆ A ⋆ (B ⋆ C)) : m =⋆ B ⋆ (A ⋆ C) := by
  have heq : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by ecancel
  exact heq ▸ h

private theorem bv32_bne_zero {k : Nat} (hlt : k < 2 ^ 32) :
    (BitVec.ofNat 32 k != 0#32) = decide (k ≠ 0) := by
  by_cases h0 : k = 0
  · subst h0
    decide
  · simp only [h0, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
    intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
    exact h0 ht

private theorem evalAluOps_inc3 (rf : RegFile 32) :
    let rf' := evalAluOps rf
      [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 4)),
       (2, .ADDI .a2 .a2 (.int64 (-1)))]
    rf'.get .a0 = rf.get .a0 + 4#32 ∧ rf'.get .a1 = rf.get .a1 + 4#32 ∧
    rf'.get .a2 = rf.get .a2 + (-1 : Int64).toBitVec.setWidth 32 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    rf'.get .gp = rf.get .gp ∧ rf'.get .s0 = rf.get .s0 ∧
    rf'.get .s1 = rf.get .s1 ∧ rf'.get .t0 = rf.get .t0 := by
  cases rf; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_inc2 (rf : RegFile 32) :
    let rf' := evalAluOps rf
      [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 (-1)))]
    rf'.get .a0 = rf.get .a0 + 4#32 ∧
    rf'.get .a1 = rf.get .a1 + (-1 : Int64).toBitVec.setWidth 32 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧ rf'.get .gp = rf.get .gp := by
  cases rf; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_cmovBody (rf : RegFile 32) :
    let rf' := evalAluOps rf
      [(2, .XOR .a4 .a4 .a3), (4, .AND .a4 .a4 .t0), (2, .XOR .a3 .a3 .a4)]
    rf'.get .a3 = rf.get .a3 ^^^ ((rf.get .a4 ^^^ rf.get .a3) &&& rf.get .t0) ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧ rf'.get .gp = rf.get .gp ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧ rf'.get .t0 = rf.get .t0 := by
  cases rf; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Register-Preserving `copy_w`, `zero_w`, and `cmov_w` -/

private theorem copyW_iter_step {m : Nat} {sp dp x y : BitVec 32} {dm : MachineData 32}
    {F : Mem 32 → Prop} {t0 : LeakTrace 32}
    (hlt : m + 1 < 2 ^ 32) (hsA : isAligned .W32 sp = true) (hdA : isAligned .W32 dp = true)
    (ha0 : dm.regs.get .a0 = sp) (ha1 : dm.regs.get .a1 = dp)
    (ha2 : dm.regs.get .a2 = BitVec.ofNat 32 (m + 1))
    (hm : dm.dmem =⋆ Eq ((UInt32.ofBitVec x).At sp) ⋆ Eq ((UInt32.ofBitVec y).At dp) ⋆ F) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x copyWSubr 0xb20#32)
      (fun st =>
        st.ms.pc = (if m = 0 then pcAt 0xb20#32 12 else pcAt 0xb20#32 0) ∧
        st.ms.data.regs.get .a0 = sp + 4#32 ∧ st.ms.data.regs.get .a1 = dp + 4#32 ∧
        st.ms.data.regs.get .a2 = BitVec.ofNat 32 m ∧
        st.ms.data.regs.get .sp = dm.regs.get .sp ∧ st.ms.data.regs.get .ra = dm.regs.get .ra ∧
        (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec x).At sp) ⋆ Eq ((UInt32.ofBitVec x).At dp) ⋆ F) ∧
        st.leak = t0 ++ [.fetch 0xb20#32 2, .load sp .W32, .fetch (0xb20#32 + 2#32) 2,
          .store dp .W32, .fetch (0xb20#32 + 4#32) 2, .fetch (0xb20#32 + 6#32) 2,
          .fetch (0xb20#32 + 8#32) 2, .fetch (0xb20#32 + 10#32) 2, .branch (decide (m ≠ 0))])
      ⟨⟨dm, pcAt 0xb20#32 0⟩, t0⟩ := by
  have hsz : copyWSubr.size = 14 := by rw [copyWSubr, size_bioHalfwordsToBytes]; decide
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a0) (v := x)
    (by decide) (by rw [hsz]; decide) (by rw [hsz]; decide)
    (decodeAt_of_hws (hws := copyWHws) (by decide) (by decide))
    (by rw [ha0, BitVec.add_zero]; ecancel) (by rw [ha0, BitVec.add_zero]; exact hsA) ?_
  refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .a3) (rs1 := .a1) (old := y)
    (by decide) (by rw [hsz]; decide) (by rw [hsz]; decide)
    (decodeAt_of_hws (hws := copyWHws) (by decide) (by decide))
    (by rw [RegFile.get_set_of_ne _ (by decide), ha1, BitVec.add_zero]; ecancel)
    (by rw [RegFile.get_set_of_ne _ (by decide), ha1, BitVec.add_zero]; exact hdA) fun dm1 hdm1 =>
      ?_
  refine reloc_aluBlock_step [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 4)),
    (2, .ADDI .a2 .a2 (.int64 (-1)))] (by decide) (by rw [hsz]; decide)
    (decodeAluBlock_of_hws (hws := copyWHws) (off := 4)
      (ops := [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 4)),
               (2, .ADDI .a2 .a2 (.int64 (-1)))]) (by decide) (by decide)) ?_
  let rf1 := evalAluOps (dm.regs.set .a3 x) [(2, .ADDI .a0 .a0 (.int64 4)),
    (2, .ADDI .a1 .a1 (.int64 4)), (2, .ADDI .a2 .a2 (.int64 (-1)))]
  have hinc := evalAluOps_inc3 (dm.regs.set .a3 x)
  have ha0n : rf1.get .a0 = sp + 4#32 := by rw [hinc.1, RegFile.get_set_of_ne _ (by decide), ha0]
  have ha1n : rf1.get .a1 = dp + 4#32 := by rw [hinc.2.1, RegFile.get_set_of_ne _ (by decide), ha1]
  have ha2n : rf1.get .a2 = BitVec.ofNat 32 m := by
    rw [hinc.2.2.1, RegFile.get_set_of_ne _ (by decide), ha2, bv32_pred_eq]
  have hbr : (rf1.get .a2 != rf1.get .x0) = decide (m ≠ 0) := by
    rw [ha2n, RegFile.get_x0]; exact bv32_bne_zero (by omega)
  refine reloc_bne_step (off := 10) (sz := 2) (rs1 := .a2) (rs2 := .x0) (delta := -10)
    (by decide) (by rw [hsz]; decide) (by rw [hsz]; decide)
    (decodeAt_of_hws (hws := copyWHws) (by decide) (by decide))
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
  dsimp only; rw [hbr]
  refine .done _ ⟨by cases m <;> rfl, ha0n, ha1n, ha2n,
    by rw [hinc.2.2.2.1, RegFile.get_set_of_ne _ (by decide)],
    by rw [hinc.2.2.2.2.1, RegFile.get_set_of_ne _ (by decide)],
    by rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
         ha1, BitVec.add_zero] at hdm1; ecancel,
    by rw [RegFile.get_set_of_ne _ (by decide), ha0, ha1, BitVec.add_zero, BitVec.add_zero]
       dsimp only [aluBlockLeak]
       simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.add_zero]⟩

/-- `copy_w` (`0xb20`) spec exporting final incremented `a0 = srcPtr + 4*n`, `a1 = dstPtr + 4*n`. -/
theorem ecdh_copyW_ptrs_spec {srcPtr dstPtr : BitVec 32} {src dst : List (BitVec 32)}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hne : 1 ≤ src.length) (hlt : src.length < 2 ^ 32) (hlen : dst.length = src.length)
    (hsAl : isAligned .W32 srcPtr = true) (hdAl : isAligned .W32 dstPtr = true)
    (ha0 : d.regs.get .a0 = srcPtr) (ha1 : d.regs.get .a1 = dstPtr)
    (ha2 : d.regs.get .a2 = BitVec.ofNat 32 src.length)
    (hmem : d.dmem =⋆ wordsAt srcPtr src ⋆ wordsAt dstPtr dst ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = srcPtr + BitVec.ofNat 32 (4 * src.length) ∧
        st.ms.data.regs.get .a1 = dstPtr + BitVec.ofNat 32 (4 * src.length) ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (st.ms.data.dmem =⋆ wordsAt srcPtr src ⋆ wordsAt dstPtr src ⋆ R) ∧
        st.leak = tr ++ copyWLoopLeak 0xb20#32 srcPtr dstPtr src.length ++
          [.fetch (0xb20#32 + 12#32) 2, .jalr ((d.regs.get .ra) &&& ~~~1#32)])
      ⟨⟨d, pcAt 0xb20#32 0⟩, tr⟩ := by
  obtain ⟨k, hk⟩ : ∃ k, src.length = k + 1 := ⟨src.length - 1, by omega⟩
  rw [hk] at hlt hlen ha2 ⊢
  suffices hloop : ∀ (m : Nat), m + 1 < 2 ^ 32 → ∀ (sp dp : BitVec 32)
      (xs ys : List (BitVec 32)) (dm : MachineData 32) (F : Mem 32 → Prop) (t0 : LeakTrace 32),
      xs.length = m + 1 → ys.length = m + 1 →
      isAligned .W32 sp = true → isAligned .W32 dp = true →
      dm.regs.get .a0 = sp → dm.regs.get .a1 = dp →
      dm.regs.get .a2 = BitVec.ofNat 32 (m + 1) →
      (dm.dmem =⋆ wordsAt sp xs ⋆ wordsAt dp ys ⋆ F) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x copyWSubr 0xb20#32)
        (fun st =>
          st.ms.pc = Int64.ofBitVec (((dm.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
          st.ms.data.regs.get .a0 = sp + BitVec.ofNat 32 (4 * (m + 1)) ∧
          st.ms.data.regs.get .a1 = dp + BitVec.ofNat 32 (4 * (m + 1)) ∧
          st.ms.data.regs.get .sp = dm.regs.get .sp ∧ st.ms.data.regs.get .ra = dm.regs.get .ra ∧
          (st.ms.data.dmem =⋆ wordsAt sp xs ⋆ wordsAt dp xs ⋆ F) ∧
          st.leak = t0 ++ copyWLoopLeak 0xb20#32 sp dp (m + 1) ++
            [.fetch (0xb20#32 + 12#32) 2, .jalr ((dm.regs.get .ra) &&& ~~~1#32)])
        ⟨⟨dm, pcAt 0xb20#32 0⟩, t0⟩ from
    eventually_byteStepCT_subimage copyW_subimage_ecdh_1core
      (hloop k hlt srcPtr dstPtr src dst d R tr hk hlen hsAl hdAl ha0 ha1 ha2 hmem)
  have hsz : copyWSubr.size = 14 := by rw [copyWSubr, size_bioHalfwordsToBytes]; decide
  intro m
  induction m with
  | zero =>
    intro hlt' sp dp xs ys dm F t0 hxs hys hsA hdA ha0' ha1' ha2' hm'
    match xs, ys, hxs, hys with
    | [x], [y], _, _ =>
      dsimp only [wordsAt] at hm'
      refine eventually_trans _ _ _ _
        (copyW_iter_step hlt' hsA hdA ha0' ha1' ha2' (F := Eq ∅ ⋆ Eq ∅ ⋆ F) (by ecancel)) ?_
      rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, ha01, ha11, _, hsp1, hra1, hdm1, hlk1⟩
      dsimp only at hpc1 ha01 ha11 hsp1 hra1 hdm1 hlk1; simp only [↓reduceIte] at hpc1; subst hpc1
      refine reloc_ret_step (off := 12) (sz := 2)
        (by decide) (by rw [hsz]; decide) (by rw [hsz]; decide)
        (decodeAt_of_hws (hws := copyWHws) (by decide) (by decide)) ?_
      refine .done _ ⟨by rw [hra1], ha01, ha11, hsp1, hra1, by dsimp only [wordsAt]; ecancel, ?_⟩
      rw [hlk1, hra1]; dsimp only [copyWLoopLeak]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
  | succ j ih =>
    intro hlt' sp dp xs ys dm F t0 hxs hys hsA hdA ha0' ha1' ha2' hm'
    match xs, ys, hxs, hys with
    | x :: xr, y :: yr, hxr, hyr =>
      dsimp only [wordsAt] at hm'
      refine eventually_trans _ _ _ _
        (copyW_iter_step hlt' hsA hdA ha0' ha1' ha2' (F :=
          wordsAt (sp + 4#32) xr ⋆ wordsAt (dp + 4#32) yr ⋆ F) (by ecancel)) ?_
      rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, ha01, ha11, ha21, hsp1, hra1, hdm1, hlk1⟩
      dsimp only at hpc1 ha01 ha11 ha21 hsp1 hra1 hdm1 hlk1
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc1; subst hpc1
      refine eventually_trans _ _ _ _
        (ih (by omega) (sp + 4#32) (dp + 4#32) xr yr d1
          (Eq ((UInt32.ofBitVec x).At sp) ⋆ Eq ((UInt32.ofBitVec x).At dp) ⋆ F) tr1
          (Nat.succ.inj hxr) (Nat.succ.inj hyr)
          (isAligned32_add_const hsA 4 (by decide)) (isAligned32_add_const hdA 4 (by decide))
          ha01 ha11 ha21 (sep_rot2 hdm1)) ?_
      rintro st ⟨hpc, ha0f, ha1f, hspf, hraf, hdmf, hlkf⟩
      refine .done _ ⟨by rw [hpc, hra1],
        by rw [ha0f, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
           simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
        by rw [ha1f, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
           simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
        by rw [hspf, hsp1], by rw [hraf, hra1], by dsimp only [wordsAt]; ecancel,
        by rw [hlkf, hlk1, hra1]; dsimp only [copyWLoopLeak]
           simp only [List.append_assoc, List.cons_append, List.nil_append]⟩

private theorem zeroW_iter_step {m : Nat} {dp y : BitVec 32} {dm : MachineData 32}
    {F : Mem 32 → Prop} {t0 : LeakTrace 32}
    (hlt : m + 1 < 2 ^ 32) (hdA : isAligned .W32 dp = true)
    (ha0 : dm.regs.get .a0 = dp) (ha1 : dm.regs.get .a1 = BitVec.ofNat 32 (m + 1))
    (hm : dm.dmem =⋆ Eq ((UInt32.ofBitVec y).At dp) ⋆ F) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x zeroWSubr 0xb48#32)
      (fun st =>
        st.ms.pc = (if m = 0 then pcAt 0xb48#32 10 else pcAt 0xb48#32 0) ∧
        st.ms.data.regs.get .a0 = dp + 4#32 ∧ st.ms.data.regs.get .a1 = BitVec.ofNat 32 m ∧
        st.ms.data.regs.get .sp = dm.regs.get .sp ∧ st.ms.data.regs.get .ra = dm.regs.get .ra ∧
        st.ms.data.regs.get .gp = dm.regs.get .gp ∧
        (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec 0#32).At dp) ⋆ F) ∧
        st.leak = t0 ++ [.fetch 0xb48#32 4, .store dp .W32, .fetch (0xb48#32 + 4#32) 2,
          .fetch (0xb48#32 + 6#32) 2, .fetch (0xb48#32 + 8#32) 2, .branch (decide (m ≠ 0))])
      ⟨⟨dm, pcAt 0xb48#32 0⟩, t0⟩ := by
  have hsz : zeroWSubr.size = 12 := by rw [zeroWSubr, size_bioHalfwordsToBytes]; decide
  refine reloc_sw_off (sz := 4) (off := 0) (rs2 := .x0) (rs1 := .a0) (old := y)
    (by decide) (by rw [hsz]; decide) (by rw [hsz]; decide)
    (decodeAt_of_hws (hws := zeroWHws) (by decide) (by decide))
    (by rw [ha0, BitVec.add_zero]; exact hm)
      (by rw [ha0, BitVec.add_zero]; exact hdA) fun dm1 hdm1 => ?_
  refine reloc_aluBlock_step [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 (-1)))]
    (by decide) (by rw [hsz]; decide)
    (decodeAluBlock_of_hws (hws := zeroWHws) (off := 4)
      (ops :=
        [(2, .ADDI .a0 .a0 (.int64 4)),
          (2, .ADDI .a1 .a1 (.int64 (-1)))]) (by decide) (by decide)) ?_
  let rf1 := evalAluOps dm.regs [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 (-1)))]
  have hinc := evalAluOps_inc2 dm.regs
  have ha0n : rf1.get .a0 = dp + 4#32 := by rw [hinc.1, ha0]
  have ha1n : rf1.get .a1 = BitVec.ofNat 32 m := by
    rw [hinc.2.1, ha1, bv32_pred_eq]
  have hbr : (rf1.get .a1 != rf1.get .x0) = decide (m ≠ 0) := by
    rw [ha1n, RegFile.get_x0]; exact bv32_bne_zero (by omega)
  refine reloc_bne_step (off := 8) (sz := 2) (rs1 := .a1) (rs2 := .x0) (delta := -8)
    (by decide) (by rw [hsz]; decide) (by rw [hsz]; decide)
    (decodeAt_of_hws (hws := zeroWHws) (by decide) (by decide))
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
  dsimp only; rw [hbr]
  refine .done _ ⟨by cases m <;> rfl, ha0n, ha1n, hinc.2.2.1, hinc.2.2.2.1, hinc.2.2.2.2,
    by rw [RegFile.get_x0, ha0, BitVec.add_zero] at hdm1; exact hdm1,
    by rw [ha0, BitVec.add_zero]; dsimp only [aluBlockLeak]
       simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.add_zero]⟩

/-- `zero_w` (`0xb48`) spec additionally exporting `gp` preservation (used by `ct_scan_tbl`). -/
theorem ecdh_zeroW_gp_spec {dstPtr : BitVec 32} {dst : List (BitVec 32)}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hne : 1 ≤ dst.length) (hlt : dst.length < 2 ^ 32) (hdAl : isAligned .W32 dstPtr = true)
    (ha0 : d.regs.get .a0 = dstPtr) (ha1 : d.regs.get .a1 = BitVec.ofNat 32 dst.length)
    (hmem : d.dmem =⋆ wordsAt dstPtr dst ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        st.ms.data.regs.get .gp = d.regs.get .gp ∧
        (st.ms.data.dmem =⋆ wordsAt dstPtr (List.replicate dst.length 0#32) ⋆ R) ∧
        st.leak = tr ++ zeroWLoopLeak 0xb48#32 dstPtr dst.length ++
          [.fetch (0xb48#32 + 10#32) 2, .jalr ((d.regs.get .ra) &&& ~~~1#32)])
      ⟨⟨d, pcAt 0xb48#32 0⟩, tr⟩ := by
  obtain ⟨k, hk⟩ : ∃ k, dst.length = k + 1 := ⟨dst.length - 1, by omega⟩
  rw [hk] at hlt ha1 ⊢
  suffices hloop : ∀ (m : Nat), m + 1 < 2 ^ 32 → ∀ (dp : BitVec 32)
      (ys : List (BitVec 32)) (dm : MachineData 32) (F : Mem 32 → Prop) (t0 : LeakTrace 32),
      ys.length = m + 1 → isAligned .W32 dp = true →
      dm.regs.get .a0 = dp → dm.regs.get .a1 = BitVec.ofNat 32 (m + 1) →
      (dm.dmem =⋆ wordsAt dp ys ⋆ F) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x zeroWSubr 0xb48#32)
        (fun st =>
          st.ms.pc = Int64.ofBitVec (((dm.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
          st.ms.data.regs.get .sp = dm.regs.get .sp ∧ st.ms.data.regs.get .ra = dm.regs.get .ra ∧
          st.ms.data.regs.get .gp = dm.regs.get .gp ∧
          (st.ms.data.dmem =⋆ wordsAt dp (List.replicate (m + 1) 0#32) ⋆ F) ∧
          st.leak = t0 ++ zeroWLoopLeak 0xb48#32 dp (m + 1) ++
            [.fetch (0xb48#32 + 10#32) 2, .jalr ((dm.regs.get .ra) &&& ~~~1#32)])
        ⟨⟨dm, pcAt 0xb48#32 0⟩, t0⟩ from
    eventually_byteStepCT_subimage zeroW_subimage_ecdh_1core
      (hloop k hlt dstPtr dst d R tr hk hdAl ha0 ha1 hmem)
  have hsz : zeroWSubr.size = 12 := by rw [zeroWSubr, size_bioHalfwordsToBytes]; decide
  intro m
  induction m with
  | zero =>
    intro hlt' dp ys dm F t0 hys hdA ha0' ha1' hm'
    match ys, hys with
    | [y], _ =>
      dsimp only [wordsAt] at hm'
      refine eventually_trans _ _ _ _ (zeroW_iter_step hlt' hdA ha0' ha1' (F :=
        Eq ∅ ⋆ F) (by ecancel)) ?_
      rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, _, _, hsp1, hra1, hgp1, hdm1, hlk1⟩
      dsimp only at hpc1 hsp1 hra1 hgp1 hdm1 hlk1; simp only [↓reduceIte] at hpc1; subst hpc1
      refine reloc_ret_step (off := 10) (sz := 2)
        (by decide) (by rw [hsz]; decide) (by rw [hsz]; decide)
        (decodeAt_of_hws (hws := zeroWHws) (by decide) (by decide)) ?_
      refine .done _ ⟨by
        rw [hra1], hsp1, hra1, hgp1, by dsimp only [wordsAt, List.replicate]; ecancel, ?_⟩
      rw [hlk1, hra1]; dsimp only [zeroWLoopLeak]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
  | succ j ih =>
    intro hlt' dp ys dm F t0 hys hdA ha0' ha1' hm'
    match ys, hys with
    | y :: yr, hyr =>
      dsimp only [wordsAt] at hm'
      refine eventually_trans _ _ _ _
        (zeroW_iter_step hlt' hdA ha0' ha1' (F := wordsAt (dp + 4#32) yr ⋆ F) (by ecancel)) ?_
      rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, ha01, ha11, hsp1, hra1, hgp1, hdm1, hlk1⟩
      dsimp only at hpc1 ha01 ha11 hsp1 hra1 hgp1 hdm1 hlk1
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc1; subst hpc1
      refine eventually_trans _ _ _ _
        (ih (by omega) (dp + 4#32) yr d1 (Eq ((UInt32.ofBitVec 0#32).At dp) ⋆ F) tr1
          (Nat.succ.inj hyr) (isAligned32_add_const hdA 4 (by decide)) ha01 ha11 (sep_rot1 hdm1)) ?_
      rintro st ⟨hpc, hsp, hra, hgp, hdmf, hlkf⟩
      refine .done _ ⟨by rw [hpc, hra1], by rw [hsp, hsp1], by rw [hra, hra1], by rw [hgp, hgp1],
        by dsimp only [wordsAt, List.replicate] at hdmf ⊢; ecancel,
        by rw [hlkf, hlk1, hra1]; dsimp only [zeroWLoopLeak]
           simp only [List.append_assoc, List.cons_append, List.nil_append]⟩

private theorem cmovW_iter_step {m : Nat} {dp sp mask dv sv : BitVec 32} {dm : MachineData 32}
    {F : Mem 32 → Prop} {t0 : LeakTrace 32}
    (hlt : m + 1 < 2 ^ 32) (hdA : isAligned .W32 dp = true) (hsA : isAligned .W32 sp = true)
    (ha0 : dm.regs.get .a0 = dp) (ha1 : dm.regs.get .a1 = sp)
    (ha2 : dm.regs.get .a2 = BitVec.ofNat 32 (m + 1)) (ht0 : dm.regs.get .t0 = mask)
    (hm : dm.dmem =⋆ Eq ((UInt32.ofBitVec dv).At dp) ⋆ Eq ((UInt32.ofBitVec sv).At sp) ⋆ F) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x cmovWSubr 0xb30#32)
      (fun st =>
        st.ms.pc = (if m = 0 then pcAt 0xb30#32 22 else pcAt 0xb30#32 0) ∧
        st.ms.data.regs.get .a0 = dp + 4#32 ∧ st.ms.data.regs.get .a1 = sp + 4#32 ∧
        st.ms.data.regs.get .a2 = BitVec.ofNat 32 m ∧
        st.ms.data.regs.get .sp = dm.regs.get .sp ∧ st.ms.data.regs.get .ra = dm.regs.get .ra ∧
        st.ms.data.regs.get .gp = dm.regs.get .gp ∧ st.ms.data.regs.get .s0 = dm.regs.get .s0 ∧
        st.ms.data.regs.get .s1 = dm.regs.get .s1 ∧ st.ms.data.regs.get .t0 = mask ∧
        (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec (dv ^^^ ((sv ^^^ dv) &&& mask))).At dp) ⋆
          Eq ((UInt32.ofBitVec sv).At sp) ⋆ F) ∧
        st.leak = t0 ++ [.fetch 0xb30#32 2, .load dp .W32, .fetch (0xb30#32 + 2#32) 2,
          .load sp .W32, .fetch (0xb30#32 + 4#32) 2, .fetch (0xb30#32 + 6#32) 4,
          .fetch (0xb30#32 + 10#32) 2, .fetch (0xb30#32 + 12#32) 2, .store dp .W32,
          .fetch (0xb30#32 + 14#32) 2, .fetch (0xb30#32 + 16#32) 2,
          .fetch (0xb30#32 + 18#32) 2, .fetch (0xb30#32 + 20#32) 2, .branch (decide (m ≠ 0))])
      ⟨⟨dm, pcAt 0xb30#32 0⟩, t0⟩ := by
  have hsz : cmovWSubr.size = 24 := by rw [cmovWSubr, size_bioHalfwordsToBytes]; decide
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a0) (v := dv)
    (by decide) (by rw [hsz]; decide) (by rw [hsz]; decide)
    (decodeAt_of_hws (hws := cmovWHws) (by decide) (by decide))
    (by rw [ha0, BitVec.add_zero]; ecancel) (by rw [ha0, BitVec.add_zero]; exact hdA) ?_
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .a4) (rs1 := .a1) (v := sv)
    (by decide) (by rw [hsz]; decide) (by rw [hsz]; decide)
    (decodeAt_of_hws (hws := cmovWHws) (by decide) (by decide))
    (by rw [RegFile.get_set_of_ne _ (by decide), ha1, BitVec.add_zero]; ecancel)
    (by rw [RegFile.get_set_of_ne _ (by decide), ha1, BitVec.add_zero]; exact hsA) ?_
  refine reloc_aluBlock_step [(2, .XOR .a4 .a4 .a3), (4, .AND .a4 .a4 .t0), (2, .XOR .a3 .a3 .a4)]
    (by decide) (by rw [hsz]; decide)
    (decodeAluBlock_of_hws (hws := cmovWHws) (off := 4)
      (ops := [(2, .XOR .a4 .a4 .a3), (4, .AND .a4 .a4 .t0), (2, .XOR .a3 .a3 .a4)])
      (by decide) (by decide)) ?_
  let rfB := evalAluOps ((dm.regs.set .a3 dv).set .a4 sv)
    [(2, .XOR .a4 .a4 .a3), (4, .AND .a4 .a4 .t0), (2, .XOR .a3 .a3 .a4)]
  have hcb := evalAluOps_cmovBody ((dm.regs.set .a3 dv).set .a4 sv)
  have ha3v : rfB.get .a3 = dv ^^^ ((sv ^^^ dv) &&& mask) := by
    rw [hcb.1, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), ht0]
  have ha0b : rfB.get .a0 = dp := by
    rw [hcb.2.1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha0]
  refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .a3) (rs1 := .a0) (old := dv)
    (by decide) (by rw [hsz]; decide) (by rw [hsz]; decide)
    (decodeAt_of_hws (hws := cmovWHws) (by decide) (by decide))
    (by dsimp only; rw [ha0b, BitVec.add_zero]; ecancel)
    (by dsimp only; rw [ha0b, BitVec.add_zero]; exact hdA) fun dm1 hdm1 => ?_
  refine reloc_aluBlock_step [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 4)),
    (2, .ADDI .a2 .a2 (.int64 (-1)))] (by decide) (by rw [hsz]; decide)
    (decodeAluBlock_of_hws (hws := cmovWHws) (off := 14)
      (ops := [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 4)),
               (2, .ADDI .a2 .a2 (.int64 (-1)))]) (by decide) (by decide)) ?_
  let rf1 := evalAluOps rfB [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 4)),
    (2, .ADDI .a2 .a2 (.int64 (-1)))]
  have hinc := evalAluOps_inc3 rfB
  have ha0n : rf1.get .a0 = dp + 4#32 := by rw [hinc.1, ha0b]
  have ha1n : rf1.get .a1 = sp + 4#32 := by
    rw [hinc.2.1, hcb.2.2.1, RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), ha1]
  have ha2n : rf1.get .a2 = BitVec.ofNat 32 m := by
    rw [hinc.2.2.1, hcb.2.2.2.1, RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), ha2, bv32_pred_eq]
  have hbr : (rf1.get .a2 != rf1.get .x0) = decide (m ≠ 0) := by
    rw [ha2n, RegFile.get_x0]; exact bv32_bne_zero (by omega)
  refine reloc_bne_step (off := 20) (sz := 2) (rs1 := .a2) (rs2 := .x0) (delta := -20)
    (by decide) (by rw [hsz]; decide) (by rw [hsz]; decide)
    (decodeAt_of_hws (hws := cmovWHws) (by decide) (by decide))
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
  dsimp only; rw [hbr]
  refine .done _ ⟨by cases m <;> rfl, ha0n, ha1n, ha2n,
    by rw [hinc.2.2.2.1, hcb.2.2.2.2.1, RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide)],
    by rw [hinc.2.2.2.2.1, hcb.2.2.2.2.2.1, RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide)],
    by rw [hinc.2.2.2.2.2.1, hcb.2.2.2.2.2.2.1, RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide)],
    by rw [hinc.2.2.2.2.2.2.1, hcb.2.2.2.2.2.2.2.1, RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide)],
    by rw [hinc.2.2.2.2.2.2.2.1, hcb.2.2.2.2.2.2.2.2.1, RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide)],
    by rw [hinc.2.2.2.2.2.2.2.2, hcb.2.2.2.2.2.2.2.2.2, RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), ht0],
    by dsimp only at hdm1; rw [ha3v, ha0b, BitVec.add_zero] at hdm1; ecancel,
    by
      dsimp only
      rw [ha0b, RegFile.get_set_of_ne _ (by decide), ha0, ha1, BitVec.add_zero, BitVec.add_zero]
      dsimp only [aluBlockLeak, blockByteSize]
      simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.add_zero]⟩

/-- `cmov_w` (`0xb30`) spec additionally exporting `gp, s0, s1` preservation (for `ct_scan_tbl`). -/
theorem ecdh_cmovW_regs_spec {dstPtr srcPtr mask : BitVec 32} {dst src : List (BitVec 32)}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hne : 1 ≤ dst.length) (hlt : dst.length < 2 ^ 32) (hlen : src.length = dst.length)
    (hdAl : isAligned .W32 dstPtr = true) (hsAl : isAligned .W32 srcPtr = true)
    (ha0 : d.regs.get .a0 = dstPtr) (ha1 : d.regs.get .a1 = srcPtr)
    (ha2 : d.regs.get .a2 = BitVec.ofNat 32 dst.length) (ht0 : d.regs.get .t0 = mask)
    (hmem : d.dmem =⋆ wordsAt dstPtr dst ⋆ wordsAt srcPtr src ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        st.ms.data.regs.get .gp = d.regs.get .gp ∧ st.ms.data.regs.get .s0 = d.regs.get .s0 ∧
        st.ms.data.regs.get .s1 = d.regs.get .s1 ∧ st.ms.data.regs.get .t0 = mask ∧
        (st.ms.data.dmem =⋆ wordsAt dstPtr (cmovWords mask dst src) ⋆ wordsAt srcPtr src ⋆ R) ∧
        st.leak = tr ++ cmovWLoopLeak 0xb30#32 dstPtr srcPtr dst.length ++
          [.fetch (0xb30#32 + 22#32) 2, .jalr ((d.regs.get .ra) &&& ~~~1#32)])
      ⟨⟨d, pcAt 0xb30#32 0⟩, tr⟩ := by
  obtain ⟨k, hk⟩ : ∃ k, dst.length = k + 1 := ⟨dst.length - 1, by omega⟩
  rw [hk] at hlt hlen ha2 ⊢
  suffices hloop : ∀ (m : Nat), m + 1 < 2 ^ 32 → ∀ (dp sp : BitVec 32)
      (ds ss : List (BitVec 32)) (dm : MachineData 32) (F : Mem 32 → Prop) (t0 : LeakTrace 32),
      ds.length = m + 1 → ss.length = m + 1 →
      isAligned .W32 dp = true → isAligned .W32 sp = true →
      dm.regs.get .a0 = dp → dm.regs.get .a1 = sp →
      dm.regs.get .a2 = BitVec.ofNat 32 (m + 1) → dm.regs.get .t0 = mask →
      (dm.dmem =⋆ wordsAt dp ds ⋆ wordsAt sp ss ⋆ F) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x cmovWSubr 0xb30#32)
        (fun st =>
          st.ms.pc = Int64.ofBitVec (((dm.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
          st.ms.data.regs.get .sp = dm.regs.get .sp ∧ st.ms.data.regs.get .ra = dm.regs.get .ra ∧
          st.ms.data.regs.get .gp = dm.regs.get .gp ∧ st.ms.data.regs.get .s0 = dm.regs.get .s0 ∧
          st.ms.data.regs.get .s1 = dm.regs.get .s1 ∧ st.ms.data.regs.get .t0 = mask ∧
          (st.ms.data.dmem =⋆ wordsAt dp (cmovWords mask ds ss) ⋆ wordsAt sp ss ⋆ F) ∧
          st.leak = t0 ++ cmovWLoopLeak 0xb30#32 dp sp (m + 1) ++
            [.fetch (0xb30#32 + 22#32) 2, .jalr ((dm.regs.get .ra) &&& ~~~1#32)])
        ⟨⟨dm, pcAt 0xb30#32 0⟩, t0⟩ from
    eventually_byteStepCT_subimage cmovW_subimage_ecdh_1core
      (hloop k hlt dstPtr srcPtr dst src d R tr hk hlen hdAl hsAl ha0 ha1 ha2 ht0 hmem)
  have hsz : cmovWSubr.size = 24 := by rw [cmovWSubr, size_bioHalfwordsToBytes]; decide
  intro m
  induction m with
  | zero =>
    intro hlt' dp sp ds ss dm F t0 hds hss hdA hsA ha0' ha1' ha2' ht0' hm'
    match ds, ss, hds, hss with
    | [dv], [sv], _, _ =>
      dsimp only [wordsAt] at hm'
      refine eventually_trans _ _ _ _
        (cmovW_iter_step hlt' hdA hsA ha0' ha1' ha2' ht0' (F := Eq ∅ ⋆ Eq ∅ ⋆ F) (by ecancel)) ?_
      rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, _, _, _, hsp1, hra1, hgp1, hs01, hs11, ht01, hdm1, hlk1⟩
      dsimp only at hpc1 hsp1 hra1 hgp1 hs01 hs11 ht01 hdm1 hlk1
      simp only [↓reduceIte] at hpc1; subst hpc1
      refine reloc_ret_step (off := 22) (sz := 2)
        (by decide) (by rw [hsz]; decide) (by rw [hsz]; decide)
        (decodeAt_of_hws (hws := cmovWHws) (by decide) (by decide)) ?_
      refine .done _ ⟨by rw [hra1], hsp1, hra1, hgp1, hs01, hs11, ht01,
        by dsimp only [wordsAt, cmovWords]; ecancel, ?_⟩
      rw [hlk1, hra1]; dsimp only [cmovWLoopLeak]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
  | succ j ih =>
    intro hlt' dp sp ds ss dm F t0 hds hss hdA hsA ha0' ha1' ha2' ht0' hm'
    match ds, ss, hds, hss with
    | dv :: dr, sv :: sr, hdr, hsr =>
      dsimp only [wordsAt] at hm'
      refine eventually_trans _ _ _ _
        (cmovW_iter_step hlt' hdA hsA ha0' ha1' ha2' ht0'
          (F := wordsAt (dp + 4#32) dr ⋆ wordsAt (sp + 4#32) sr ⋆ F) (by ecancel)) ?_
      rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, ha01, ha11, ha21, hsp1, hra1, hgp1, hs01, hs11, ht01, hdm1,
        hlk1⟩
      dsimp only at hpc1 ha01 ha11 ha21 hsp1 hra1 hgp1 hs01 hs11 ht01 hdm1 hlk1
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc1; subst hpc1
      refine eventually_trans _ _ _ _
        (ih (by omega) (dp + 4#32) (sp + 4#32) dr sr d1
          (Eq ((UInt32.ofBitVec (dv ^^^ ((sv ^^^ dv) &&& mask))).At dp) ⋆
            Eq ((UInt32.ofBitVec sv).At sp) ⋆ F) tr1
          (Nat.succ.inj hdr) (Nat.succ.inj hsr)
          (isAligned32_add_const hdA 4 (by decide)) (isAligned32_add_const hsA 4 (by decide))
          ha01 ha11 ha21 ht01 (sep_rot2 hdm1)) ?_
      rintro st ⟨hpc, hsp, hra, hgp, hs0, hs1, ht0f, hdmf, hlkf⟩
      refine .done _ ⟨by rw [hpc, hra1], by rw [hsp, hsp1], by rw [hra, hra1], by rw [hgp, hgp1],
        by rw [hs0, hs01], by rw [hs1, hs11], ht0f,
        by dsimp only [wordsAt, cmovWords] at hdmf ⊢; ecancel,
        by rw [hlkf, hlk1, hra1]; dsimp only [cmovWLoopLeak]
           simp only [List.append_assoc, List.cons_append, List.nil_append]⟩

/-! ## 3. Tail-Call Wrappers (`0x864..0x88a`) -/

/-- `zero8` (`0x864`): zeroes an 8-word `Fe8` at `a0`. -/
noncomputable def zero8Leak (dstPtr ra : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x864#32 2, .fetch 0x866#32 2, .jump] ++
  zeroWLoopLeak 0xb48#32 dstPtr 8 ++ [.fetch (0xb48#32 + 10#32) 2, .jalr (ra &&& ~~~1#32)]

theorem ecdh_zero8_spec {dstPtr : BitVec 32} {old : Fe8} {d : MachineData 32}
    {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hdAl : isAligned .W32 dstPtr = true) (ha0 : d.regs.get .a0 = dstPtr)
    (hmem : d.dmem =⋆ fe8At dstPtr old ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (st.ms.data.dmem =⋆ fe8At dstPtr ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ ⋆ R) ∧
        st.leak = tr ++ zero8Leak dstPtr (d.regs.get .ra))
      ⟨⟨d, pcAt 0x864#32 0⟩, tr⟩ := by
  have hpc0 : pcAt 0x864#32 0 = pcAt 0#32 0x864 := by unfold pcAt; simp
  rw [hpc0]
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a1 .x0 (.int64 8))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (sz := 2) (rd := .x0) (delta := 0x2e2)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcB : pcAt 0#32 (((0x864 + blockByteSize [(2, .ADDI .a1 .x0 (.int64 8))] : Nat) : Int) +
      (0x2e2 : Int64).toInt).toNat = pcAt 0xb48#32 0 := by unfold pcAt blockByteSize; decide
  rw [hpcB]
  have hlen8 : old.toList.length = 8 := rfl
  rw [fe8At_eq_wordsAt] at hmem
  refine eventually_trans _ _ _ _ (ecdh_zeroW_spec (dstPtr := dstPtr) (dst := old.toList)
    (by rw [hlen8]; decide) (by rw [hlen8]; decide) hdAl
    (by dsimp only; rw [RegFile.set_x0]; dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), ha0])
    (by dsimp only; rw [RegFile.set_x0, hlen8]; dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide)
    hmem) fun st ⟨hpc, hsp, hra, hdm, hlk⟩ =>
    .done _ ⟨by
      dsimp only at hpc; rw [RegFile.set_x0] at hpc; dsimp only [evalAluOps, evalAluOp32] at hpc
      rwa [RegFile.get_set_of_ne _ (by decide)] at hpc,
      by dsimp only at hsp; rw [RegFile.set_x0] at hsp; dsimp only [evalAluOps, evalAluOp32] at hsp
         rwa [RegFile.get_set_of_ne _ (by decide)] at hsp,
      by dsimp only at hra; rw [RegFile.set_x0] at hra; dsimp only [evalAluOps, evalAluOp32] at hra
         rwa [RegFile.get_set_of_ne _ (by decide)] at hra,
      by rw [fe8At_eq_wordsAt, fe8_zero_toList]; exact hdm,
      by rw [hlk, hlen8]; dsimp only; rw [RegFile.set_x0]
         dsimp only [evalAluOps, evalAluOp32, zero8Leak, aluBlockLeak, blockByteSize]
         rw [RegFile.get_set_of_ne _ (by decide)]
         simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]⟩

/-- `copy8` (`0x884`): copies 8 words (`Fe8`) from `a0` to `a1` (exporting `a0+32`, `a1+32`). -/
noncomputable def copy8Leak (srcPtr dstPtr ra : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x884#32 2, .fetch 0x886#32 2, .jump] ++
  copyWLoopLeak 0xb20#32 srcPtr dstPtr 8 ++ [.fetch (0xb20#32 + 12#32) 2, .jalr (ra &&& ~~~1#32)]

theorem ecdh_copy8_spec {srcPtr dstPtr : BitVec 32} {src old : Fe8} {d : MachineData 32}
    {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hsAl : isAligned .W32 srcPtr = true) (hdAl : isAligned .W32 dstPtr = true)
    (ha0 : d.regs.get .a0 = srcPtr) (ha1 : d.regs.get .a1 = dstPtr)
    (hmem : d.dmem =⋆ fe8At srcPtr src ⋆ fe8At dstPtr old ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = srcPtr + 32#32 ∧ st.ms.data.regs.get .a1 = dstPtr + 32#32 ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (st.ms.data.dmem =⋆ fe8At srcPtr src ⋆ fe8At dstPtr src ⋆ R) ∧
        st.leak = tr ++ copy8Leak srcPtr dstPtr (d.regs.get .ra))
      ⟨⟨d, pcAt 0x884#32 0⟩, tr⟩ := by
  have hpc0 : pcAt 0x884#32 0 = pcAt 0#32 0x884 := by unfold pcAt; simp
  rw [hpc0]
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a2 .x0 (.int64 8))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (sz := 2) (rd := .x0) (delta := 0x29a)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcB : pcAt 0#32 (((0x884 + blockByteSize [(2, .ADDI .a2 .x0 (.int64 8))] : Nat) : Int) +
      (0x29a : Int64).toInt).toNat = pcAt 0xb20#32 0 := by unfold pcAt blockByteSize; decide
  rw [hpcB]
  have hs8 : src.toList.length = 8 := rfl
  have ho8 : old.toList.length = 8 := rfl
  rw [fe8At_eq_wordsAt, fe8At_eq_wordsAt] at hmem
  refine eventually_trans _ _ _ _ (ecdh_copyW_ptrs_spec (srcPtr := srcPtr) (dstPtr := dstPtr)
    (src := src.toList) (dst := old.toList)
    (by rw [hs8]; decide) (by rw [hs8]; decide) (by rw [hs8, ho8]) hsAl hdAl
    (by dsimp only; rw [RegFile.set_x0]; dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), ha0])
    (by dsimp only; rw [RegFile.set_x0]; dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), ha1])
    (by dsimp only; rw [RegFile.set_x0, hs8]; dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide)
    hmem) fun st ⟨hpc, ha0f, ha1f, hsp, hra, hdm, hlk⟩ =>
    .done _ ⟨by
      dsimp only at hpc; rw [RegFile.set_x0] at hpc; dsimp only [evalAluOps, evalAluOp32] at hpc
      rwa [RegFile.get_set_of_ne _ (by decide)] at hpc,
      by rw [hs8] at ha0f; exact ha0f, by rw [hs8] at ha1f; exact ha1f,
      by dsimp only at hsp; rw [RegFile.set_x0] at hsp; dsimp only [evalAluOps, evalAluOp32] at hsp
         rwa [RegFile.get_set_of_ne _ (by decide)] at hsp,
      by dsimp only at hra; rw [RegFile.set_x0] at hra; dsimp only [evalAluOps, evalAluOp32] at hra
         rwa [RegFile.get_set_of_ne _ (by decide)] at hra,
      by rw [fe8At_eq_wordsAt, fe8At_eq_wordsAt]; exact hdm,
      by rw [hlk, hs8]; dsimp only; rw [RegFile.set_x0]
         dsimp only [evalAluOps, evalAluOp32, copy8Leak, aluBlockLeak, blockByteSize]
         rw [RegFile.get_set_of_ne _ (by decide)]
         simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]⟩

/-- `copy16` (`0x880`): copies 16 words (`Fe8 × Fe8`) from `a0` to `a1`
(exporting `a0+64`, `a1+64`). -/
noncomputable def copy16Leak (srcPtr dstPtr ra : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x880#32 2, .fetch 0x882#32 2, .jump] ++
  copyWLoopLeak 0xb20#32 srcPtr dstPtr 16 ++ [.fetch (0xb20#32 + 12#32) 2, .jalr (ra &&& ~~~1#32)]

theorem ecdh_copy16_spec {srcPtr dstPtr : BitVec 32} {sx sy dx dy : Fe8} {d : MachineData 32}
    {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hsAl : isAligned .W32 srcPtr = true) (hdAl : isAligned .W32 dstPtr = true)
    (ha0 : d.regs.get .a0 = srcPtr) (ha1 : d.regs.get .a1 = dstPtr)
    (hmem : d.dmem =⋆ fe8At srcPtr sx ⋆ fe8At (srcPtr + 32#32) sy ⋆
      fe8At dstPtr dx ⋆ fe8At (dstPtr + 32#32) dy ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = srcPtr + 64#32 ∧ st.ms.data.regs.get .a1 = dstPtr + 64#32 ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (st.ms.data.dmem =⋆ fe8At srcPtr sx ⋆ fe8At (srcPtr + 32#32) sy ⋆
          fe8At dstPtr sx ⋆ fe8At (dstPtr + 32#32) sy ⋆ R) ∧
        st.leak = tr ++ copy16Leak srcPtr dstPtr (d.regs.get .ra))
      ⟨⟨d, pcAt 0x880#32 0⟩, tr⟩ := by
  have hpc0 : pcAt 0x880#32 0 = pcAt 0#32 0x880 := by unfold pcAt; simp
  rw [hpc0]
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a2 .x0 (.int64 16))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (sz := 2) (rd := .x0) (delta := 0x29e)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcB : pcAt 0#32 (((0x880 + blockByteSize [(2, .ADDI .a2 .x0 (.int64 16))] : Nat) : Int) +
      (0x29e : Int64).toInt).toNat = pcAt 0xb20#32 0 := by unfold pcAt blockByteSize; decide
  rw [hpcB]
  have hs16 : (sx.toList ++ sy.toList).length = 16 := rfl
  have hd16 : (dx.toList ++ dy.toList).length = 16 := rfl
  have h8 : ∀ f : Fe8, f.toList.length = 8 := fun _ => rfl
  have hlen32 : ∀ f : Fe8, BitVec.ofNat 32 (4 * f.toList.length) = 32#32 := fun _ => rfl
  have hmem' : d.dmem =⋆ wordsAt srcPtr (sx.toList ++ sy.toList) ⋆
      wordsAt dstPtr (dx.toList ++ dy.toList) ⋆ R := by
    rw [wordsAt_append _ _ _ (by rw [h8, h8]; decide), wordsAt_append _ _ _
      (by rw [h8, h8]; decide),
      ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt, hlen32,
        hlen32]
    simpa only [Std.ExtHashMap.sep_assoc] using hmem
  refine eventually_trans _ _ _ _ (ecdh_copyW_ptrs_spec (srcPtr := srcPtr) (dstPtr := dstPtr)
    (src := sx.toList ++ sy.toList) (dst := dx.toList ++ dy.toList)
    (by rw [hs16]; decide) (by rw [hs16]; decide) (by rw [hs16, hd16]) hsAl hdAl
    (by dsimp only; rw [RegFile.set_x0]; dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), ha0])
    (by dsimp only; rw [RegFile.set_x0]; dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), ha1])
    (by dsimp only; rw [RegFile.set_x0, hs16]; dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide)
    hmem') fun st ⟨hpc, ha0f, ha1f, hsp, hra, hdm, hlk⟩ =>
    .done _ ⟨by
      dsimp only at hpc; rw [RegFile.set_x0] at hpc; dsimp only [evalAluOps, evalAluOp32] at hpc
      rwa [RegFile.get_set_of_ne _ (by decide)] at hpc,
      by rw [hs16] at ha0f; exact ha0f, by rw [hs16] at ha1f; exact ha1f,
      by dsimp only at hsp; rw [RegFile.set_x0] at hsp; dsimp only [evalAluOps, evalAluOp32] at hsp
         rwa [RegFile.get_set_of_ne _ (by decide)] at hsp,
      by dsimp only at hra; rw [RegFile.set_x0] at hra; dsimp only [evalAluOps, evalAluOp32] at hra
         rwa [RegFile.get_set_of_ne _ (by decide)] at hra,
      by rw [wordsAt_append _ _ _ (by rw [h8, h8]; decide),
           wordsAt_append _ _ _ (by rw [h8, h8]; decide),
           ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt,
           hlen32] at hdm
         simpa only [Std.ExtHashMap.sep_assoc] using hdm,
      by rw [hlk, hs16]; dsimp only; rw [RegFile.set_x0]
         dsimp only [evalAluOps, evalAluOp32, copy16Leak, aluBlockLeak, blockByteSize]
         rw [RegFile.get_set_of_ne _ (by decide)]
         simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]⟩

/-- `copy8_r` (`0x868`): copies `const_r_mod_p` (`0xbf0`) into `a0`. -/
noncomputable def copy8RLeak (dstPtr ra : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x868#32 2, .fetch 0x86a#32 4, .fetch 0x86e#32 4, .fetch 0x872#32 2, .jump] ++
  copy8Leak 0xbf0#32 dstPtr ra

theorem ecdh_copy8R_spec {dstPtr : BitVec 32} {old : Fe8} {d : MachineData 32}
    {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hdAl : isAligned .W32 dstPtr = true) (ha0 : d.regs.get .a0 = dstPtr)
    (hmem : d.dmem =⋆ fe8At 0xbf0#32 constRModPFe8 ⋆ fe8At dstPtr old ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (st.ms.data.dmem =⋆ fe8At 0xbf0#32 constRModPFe8 ⋆ fe8At dstPtr constRModPFe8 ⋆ R) ∧
        st.leak = tr ++ copy8RLeak dstPtr (d.regs.get .ra))
      ⟨⟨d, pcAt 0x868#32 0⟩, tr⟩ := by
  have hpc0 : pcAt 0x868#32 0 = pcAt 0#32 0x868 := by unfold pcAt; simp
  rw [hpc0]
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADD .a1 .x0 .a0)]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_auipc_step (sz := 4) (rd := .a0) (imm := 0)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)) ?_
  refine ecdh_aluBlock_step (byteLen := 4) [(4, .ADDI .a0 .a0 (.int64 0x386))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (sz := 2) (rd := .x0) (delta := 0x12)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcB : pcAt 0#32 (((0x868 + blockByteSize [(2, .ADD .a1 .x0 .a0)] + 4 +
      blockByteSize [(4, .ADDI .a0 .a0 (.int64 0x386))] : Nat) : Int) +
        (0x12 : Int64).toInt).toNat =
      pcAt 0x884#32 0 := by unfold pcAt blockByteSize; decide
  rw [hpcB]
  refine eventually_trans _ _ _ _ (ecdh_copy8_spec (srcPtr := 0xbf0#32) (dstPtr := dstPtr)
    (src := constRModPFe8) (old := old) (by decide) hdAl
    (by dsimp only; rw [RegFile.set_x0]; dsimp only [evalAluOps, evalAluOp32, blockByteSize]
        rw [RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide)]; decide)
    (by dsimp only; rw [RegFile.set_x0]; dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide), RegFile.get_x0, ha0, BitVec.zero_add])
    hmem) fun st ⟨hpc, _, _, hsp, hra, hdm, hlk⟩ =>
    .done _ ⟨by
      dsimp only at hpc; rw [RegFile.set_x0] at hpc; dsimp only [evalAluOps, evalAluOp32] at hpc
      rwa [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide)] at hpc,
      by dsimp only at hsp; rw [RegFile.set_x0] at hsp; dsimp only [evalAluOps, evalAluOp32] at hsp
         rwa [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_of_ne _ (by decide)] at hsp,
      by dsimp only at hra; rw [RegFile.set_x0] at hra; dsimp only [evalAluOps, evalAluOp32] at hra
         rwa [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_of_ne _ (by decide)] at hra,
      hdm, by rw [hlk]; dsimp only; rw [RegFile.set_x0]
              dsimp only [evalAluOps, evalAluOp32, copy8RLeak, aluBlockLeak, blockByteSize]
              rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_of_ne _ (by decide)]
              simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]⟩

/-- `cmov8` (`0x87c`): conditionally overwrites `Fe8` at `a0` with `Fe8` at `a1`
under `t0 = mask`. -/
noncomputable def cmov8Leak (dstPtr srcPtr ra : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x87c#32 2, .fetch 0x87e#32 2, .jump] ++
  cmovWLoopLeak 0xb30#32 dstPtr srcPtr 8 ++ [.fetch (0xb30#32 + 22#32) 2, .jalr (ra &&& ~~~1#32)]

theorem ecdh_cmov8_spec {dstPtr srcPtr mask : BitVec 32} {dst src : Fe8} {d : MachineData 32}
    {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32)
    (hdAl : isAligned .W32 dstPtr = true) (hsAl : isAligned .W32 srcPtr = true)
    (ha0 : d.regs.get .a0 = dstPtr) (ha1 : d.regs.get .a1 = srcPtr) (ht0 : d.regs.get .t0 = mask)
    (hmem : d.dmem =⋆ fe8At dstPtr dst ⋆ fe8At srcPtr src ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        st.ms.data.regs.get .t0 = mask ∧
        (st.ms.data.dmem =⋆ fe8At dstPtr (if mask == 0#32 then dst else src) ⋆ fe8At srcPtr src ⋆
          R) ∧
        st.leak = tr ++ cmov8Leak dstPtr srcPtr (d.regs.get .ra))
      ⟨⟨d, pcAt 0x87c#32 0⟩, tr⟩ := by
  have hpc0 : pcAt 0x87c#32 0 = pcAt 0#32 0x87c := by unfold pcAt; simp
  rw [hpc0]
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a2 .x0 (.int64 8))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (sz := 2) (rd := .x0) (delta := 0x2b2)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcB : pcAt 0#32 (((0x87c + blockByteSize [(2, .ADDI .a2 .x0 (.int64 8))] : Nat) : Int) +
      (0x2b2 : Int64).toInt).toNat = pcAt 0xb30#32 0 := by unfold pcAt blockByteSize; decide
  rw [hpcB]
  have hd8 : dst.toList.length = 8 := rfl
  have hs8 : src.toList.length = 8 := rfl
  rw [fe8At_eq_wordsAt, fe8At_eq_wordsAt] at hmem
  refine eventually_trans _ _ _ _ (ecdh_cmovW_spec (dstPtr := dstPtr) (srcPtr := srcPtr)
    (mask := mask) (dst := dst.toList) (src := src.toList)
    (by rw [hd8]; decide) (by rw [hd8]; decide) (by rw [hd8, hs8]) hdAl hsAl
    (by dsimp only; rw [RegFile.set_x0]; dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), ha0])
    (by dsimp only; rw [RegFile.set_x0]; dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), ha1])
    (by dsimp only; rw [RegFile.set_x0, hd8]; dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide)
    (by dsimp only; rw [RegFile.set_x0]; dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), ht0])
    hmem) fun st ⟨hpc, hsp, hra, ht0f, hdm, hlk⟩ =>
    .done _ ⟨by
      dsimp only at hpc; rw [RegFile.set_x0] at hpc; dsimp only [evalAluOps, evalAluOp32] at hpc
      rwa [RegFile.get_set_of_ne _ (by decide)] at hpc,
      by dsimp only at hsp; rw [RegFile.set_x0] at hsp; dsimp only [evalAluOps, evalAluOp32] at hsp
         rwa [RegFile.get_set_of_ne _ (by decide)] at hsp,
      by dsimp only at hra; rw [RegFile.set_x0] at hra; dsimp only [evalAluOps, evalAluOp32] at hra
         rwa [RegFile.get_set_of_ne _ (by decide)] at hra, ht0f,
      by rcases hmask with rfl | rfl
         · rw [cmovWords_zero dst.toList src.toList (by rw [hd8, hs8])] at hdm
           simpa [fe8At_eq_wordsAt] using hdm
         · rw [cmovWords_allOnes dst.toList src.toList (by rw [hd8, hs8])] at hdm
           simpa [fe8At_eq_wordsAt] using hdm,
      by rw [hlk, hd8]; dsimp only; rw [RegFile.set_x0]
         dsimp only [evalAluOps, evalAluOp32, cmov8Leak, aluBlockLeak, blockByteSize]
         rw [RegFile.get_set_of_ne _ (by decide)]
         simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]⟩

/-- `cmov8_r` (`0x874`): conditionally overwrites `Fe8` at `a0` with `const_r_mod_p` (`0xbf0`). -/
noncomputable def cmov8RLeak (dstPtr ra : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x874#32 4, .fetch 0x878#32 4] ++ cmov8Leak dstPtr 0xbf0#32 ra

theorem ecdh_cmov8R_spec {dstPtr mask : BitVec 32} {dst : Fe8} {d : MachineData 32}
    {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32)
    (hdAl : isAligned .W32 dstPtr = true) (ha0 : d.regs.get .a0 = dstPtr)
    (ht0 : d.regs.get .t0 = mask)
    (hmem : d.dmem =⋆ fe8At dstPtr dst ⋆ fe8At 0xbf0#32 constRModPFe8 ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        st.ms.data.regs.get .t0 = mask ∧
        (st.ms.data.dmem =⋆ fe8At dstPtr (if mask == 0#32 then dst else constRModPFe8) ⋆
          fe8At 0xbf0#32 constRModPFe8 ⋆ R) ∧
        st.leak = tr ++ cmov8RLeak dstPtr (d.regs.get .ra))
      ⟨⟨d, pcAt 0x874#32 0⟩, tr⟩ := by
  have hpc0 : pcAt 0x874#32 0 = pcAt 0#32 0x874 := by unfold pcAt; simp
  rw [hpc0]
  refine reloc_auipc_step (sz := 4) (rd := .a1) (imm := 0)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)) ?_
  refine ecdh_aluBlock_step (byteLen := 4) [(4, .ADDI .a1 .a1 (.int64 0x37c))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hpcB : pcAt 0#32 (0x874 + 4 + blockByteSize [(4, .ADDI .a1 .a1 (.int64 0x37c))]) =
      pcAt 0x87c#32 0 := by unfold pcAt blockByteSize; decide
  rw [hpcB]
  refine eventually_trans _ _ _ _ (ecdh_cmov8_spec (dstPtr := dstPtr) (srcPtr := 0xbf0#32)
    (mask := mask) (dst := dst) (src := constRModPFe8) hmask hdAl (by decide)
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha0])
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide)]; decide)
    (by dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ht0])
    hmem) fun st ⟨hpc, hsp, hra, ht0f, hdm, hlk⟩ =>
    .done _ ⟨by dsimp only [evalAluOps, evalAluOp32] at hpc
                rwa [RegFile.get_set_of_ne _ (by decide),
                  RegFile.get_set_of_ne _ (by decide)] at hpc,
      by dsimp only [evalAluOps, evalAluOp32] at hsp
         rwa [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)] at hsp,
      by dsimp only [evalAluOps, evalAluOp32] at hra
         rwa [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)] at hra,
      ht0f, hdm,
      by rw [hlk]; dsimp only [evalAluOps, evalAluOp32, cmov8RLeak, aluBlockLeak]
         rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]
         simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]⟩

/-- `cmov16` (`0x888`): conditionally overwrites 16 words (`Fe8 × Fe8`) at `a0` with `a1`,
additionally preserving `gp, s0, s1` (used by `ct_scan_tbl`). -/
noncomputable def cmov16Leak (dstPtr srcPtr ra : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x888#32 2, .fetch 0x88a#32 2, .jump] ++
  cmovWLoopLeak 0xb30#32 dstPtr srcPtr 16 ++ [.fetch (0xb30#32 + 22#32) 2, .jalr (ra &&& ~~~1#32)]

theorem ecdh_cmov16_spec {dstPtr srcPtr mask : BitVec 32} {dx dy sx sy : Fe8}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32)
    (hdAl : isAligned .W32 dstPtr = true) (hsAl : isAligned .W32 srcPtr = true)
    (ha0 : d.regs.get .a0 = dstPtr) (ha1 : d.regs.get .a1 = srcPtr) (ht0 : d.regs.get .t0 = mask)
    (hmem : d.dmem =⋆ fe8At dstPtr dx ⋆ fe8At (dstPtr + 32#32) dy ⋆
      fe8At srcPtr sx ⋆ fe8At (srcPtr + 32#32) sy ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        st.ms.data.regs.get .gp = d.regs.get .gp ∧ st.ms.data.regs.get .s0 = d.regs.get .s0 ∧
        st.ms.data.regs.get .s1 = d.regs.get .s1 ∧ st.ms.data.regs.get .t0 = mask ∧
        (st.ms.data.dmem =⋆
          fe8At dstPtr (if mask == 0#32 then dx else sx) ⋆
          fe8At (dstPtr + 32#32) (if mask == 0#32 then dy else sy) ⋆
          fe8At srcPtr sx ⋆ fe8At (srcPtr + 32#32) sy ⋆ R) ∧
        st.leak = tr ++ cmov16Leak dstPtr srcPtr (d.regs.get .ra))
      ⟨⟨d, pcAt 0x888#32 0⟩, tr⟩ := by
  have hpc0 : pcAt 0x888#32 0 = pcAt 0#32 0x888 := by unfold pcAt; simp
  rw [hpc0]
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a2 .x0 (.int64 16))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (sz := 2) (rd := .x0) (delta := 0x2a6)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcB : pcAt 0#32 (((0x888 + blockByteSize [(2, .ADDI .a2 .x0 (.int64 16))] : Nat) : Int) +
      (0x2a6 : Int64).toInt).toNat = pcAt 0xb30#32 0 := by unfold pcAt blockByteSize; decide
  rw [hpcB]
  have hd16 : (dx.toList ++ dy.toList).length = 16 := rfl
  have hs16 : (sx.toList ++ sy.toList).length = 16 := rfl
  have h8 : ∀ f : Fe8, f.toList.length = 8 := fun _ => rfl
  have hlen32 : ∀ f : Fe8, BitVec.ofNat 32 (4 * f.toList.length) = 32#32 := fun _ => rfl
  have hmem' : d.dmem =⋆ wordsAt dstPtr (dx.toList ++ dy.toList) ⋆
      wordsAt srcPtr (sx.toList ++ sy.toList) ⋆ R := by
    rw [wordsAt_append _ _ _ (by rw [h8, h8]; decide), wordsAt_append _ _ _
      (by rw [h8, h8]; decide),
      ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt, hlen32,
        hlen32]
    simpa only [Std.ExtHashMap.sep_assoc] using hmem
  refine eventually_trans _ _ _ _ (ecdh_cmovW_regs_spec (dstPtr := dstPtr) (srcPtr := srcPtr)
    (mask := mask) (dst := dx.toList ++ dy.toList) (src := sx.toList ++ sy.toList)
    (by rw [hd16]; decide) (by rw [hd16]; decide) (by rw [hd16, hs16]) hdAl hsAl
    (by dsimp only; rw [RegFile.set_x0]; dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), ha0])
    (by dsimp only; rw [RegFile.set_x0]; dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), ha1])
    (by dsimp only; rw [RegFile.set_x0, hd16]; dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide)
    (by dsimp only; rw [RegFile.set_x0]; dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), ht0])
    hmem') fun st ⟨hpc, hsp, hra, hgp, hs0, hs1, ht0f, hdm, hlk⟩ =>
    .done _ ⟨by
      dsimp only at hpc; rw [RegFile.set_x0] at hpc; dsimp only [evalAluOps, evalAluOp32] at hpc
      rwa [RegFile.get_set_of_ne _ (by decide)] at hpc,
      by dsimp only at hsp; rw [RegFile.set_x0] at hsp; dsimp only [evalAluOps, evalAluOp32] at hsp
         rwa [RegFile.get_set_of_ne _ (by decide)] at hsp,
      by dsimp only at hra; rw [RegFile.set_x0] at hra; dsimp only [evalAluOps, evalAluOp32] at hra
         rwa [RegFile.get_set_of_ne _ (by decide)] at hra,
      by dsimp only at hgp; rw [RegFile.set_x0] at hgp; dsimp only [evalAluOps, evalAluOp32] at hgp
         rwa [RegFile.get_set_of_ne _ (by decide)] at hgp,
      by dsimp only at hs0; rw [RegFile.set_x0] at hs0; dsimp only [evalAluOps, evalAluOp32] at hs0
         rwa [RegFile.get_set_of_ne _ (by decide)] at hs0,
      by dsimp only at hs1; rw [RegFile.set_x0] at hs1; dsimp only [evalAluOps, evalAluOp32] at hs1
         rwa [RegFile.get_set_of_ne _ (by decide)] at hs1, ht0f,
      by rcases hmask with rfl | rfl
         · rw [cmovWords_zero (dx.toList ++ dy.toList) (sx.toList ++ sy.toList)
           (by rw [hd16, hs16]),
             wordsAt_append _ _ _ (by rw [h8, h8]; decide),
             wordsAt_append _ _ _ (by rw [h8, h8]; decide), ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt,
             ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt, hlen32, hlen32] at hdm
           simp only [beq_self_eq_true, ↓reduceIte]; simpa only [Std.ExtHashMap.sep_assoc] using hdm
         · rw [cmovWords_allOnes (dx.toList ++ dy.toList) (sx.toList ++ sy.toList)
           (by rw [hd16, hs16]),
             wordsAt_append _ _ _ (by rw [h8, h8]; decide),
             wordsAt_append _ _ _ (by rw [h8, h8]; decide), ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt,
             ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt, hlen32] at hdm
           simp only [show (0xffffffff#32 == 0#32) = false by decide, Bool.false_eq_true,
             ↓reduceIte]
           simpa only [Std.ExtHashMap.sep_assoc] using hdm,
      by rw [hlk, hd16]; dsimp only; rw [RegFile.set_x0]
         dsimp only [evalAluOps, evalAluOp32, cmov16Leak, aluBlockLeak, blockByteSize]
         rw [RegFile.get_set_of_ne _ (by decide)]
         simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
