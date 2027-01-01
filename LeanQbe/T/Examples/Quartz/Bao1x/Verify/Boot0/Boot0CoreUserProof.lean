/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0EarlyInitKit
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CfgStepCases
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0WordTree4
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0RomGmp
import LeanQbe.T.OpsLemmas

/-!
# O(5) SRAM+Branch Symbolic Executor & `Coreuser::set` Proof (`CoreUserBoot0Init`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CoreUserProof`)

Strictly `<= std3`, zero-`sorry` machine-code verification of Theorem 4
(`bao1xBoot0_coreUser_set_init`): full `1,314`-step execution of `Coreuser::set`
(`0x6000_2c08..0x6000_2c18` via `0x6000_7f3e..0x6000_81fe`) on `bao1x-boot0.img`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

noncomputable section

/-! ## 1. Pure-GMP ROM Readers, Decode Cache, and Fast `Tree4` Regs/SRAM -/

private theorem nat_lt4_cases {n : Nat} (h : n < 4) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    cases n with
    | zero => exact Or.inr (Or.inl rfl)
    | succ n =>
      cases n with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ n =>
        cases n with
        | zero => exact Or.inr (Or.inr (Or.inr rfl))
        | succ m => exact absurd h (Nat.not_lt.mpr (Nat.add_le_add_right (Nat.zero_le m) 4))

private theorem shr1024_eq (x e : Nat) (he : e < 1024) : shr1024 x e = x / 2 ^ e := by
  delta shr1024
  change (match e / 256 with | 0 => x | 1 => x / cPow256 | 2 => x / cPow512 | _ => x / pow2_768) /
    2 ^ (e % 256) = x / 2 ^ e
  have hdm := Nat.div_add_mod e 256
  have hq : e / 256 < 4 := Nat.div_lt_of_lt_mul he
  have h256 : cPow256 = 2 ^ 256 := pow2_256_eq
  have h512 : cPow512 = 2 ^ 256 * 2 ^ 256 := by change cPow256 * cPow256 = _; rw [h256]
  have h768 : pow2_768 = (2 ^ 256 * 2 ^ 256) * 2 ^ 256 := by
    change cPow512 * cPow256 = _; rw [h512, h256]
  rcases nat_lt4_cases hq with h0 | h1 | h2 | h3
  · rw [h0]; change x / 2 ^ (e % 256) = x / 2 ^ e
    rw [h0, Nat.mul_zero, Nat.zero_add] at hdm; rw [hdm]
  · rw [h1]; change (x / cPow256) / 2 ^ (e % 256) = x / 2 ^ e
    rw [h256, Nat.div_div_eq_div_mul, ← Nat.pow_add]; rw [h1, Nat.mul_one] at hdm; rw [hdm]
  · rw [h2]; change (x / cPow512) / 2 ^ (e % 256) = x / 2 ^ e
    rw [h512, Nat.div_div_eq_div_mul, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    rw [h2] at hdm; rw [show 256 + (256 + e % 256) = e by rw [← Nat.add_assoc]; exact hdm]
  · rw [h3]; change (x / pow2_768) / 2 ^ (e % 256) = x / 2 ^ e
    rw [h768, Nat.div_div_eq_div_mul, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
        ← Nat.pow_add]
    rw [h3] at hdm
    rw [show 256 + (256 + (256 + e % 256)) = e by
      rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hdm]

private def romByteFast (off : Nat) : UInt8 :=
  (shr1024 (boot0ChunkAt (off / 128)) ((off % 128) * 8) % 256).toUInt8

private def romU32Fast (off : Nat) : BitVec 32 :=
  let cIdx := off / 128
  let bOff := off % 128
  match Nat.ble bOff 124 with
  | true => BitVec.ofNat 32 (shr1024 (boot0ChunkAt cIdx) (bOff * 8) % 4294967296)
  | false =>
    BitVec.ofNat 32
      ((boot0ChunkAt cIdx / pow2_1008) % 65536 + (boot0ChunkAt (cIdx + 1) % 65536) * 65536)

private theorem romByteFast_eq {off : Nat} (hk : off < bao1xBoot0Size) :
    romByteFast off = boot0ByteAt off := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  unfold romByteFast
  have he : (off % 128) * 8 < 1024 :=
    Nat.mul_lt_mul_of_pos_right (Nat.mod_lt off (by decide)) (by decide)
  change (shr1024 (boot0ChunkAt (off / 128)) ((off % 128) * 8) % 256) % 256 =
    (boot0ByteAt off).toNat
  rw [shr1024_eq _ _ he, Nat.mod_mod, ← boot0ByteAt_toNat_lt off hk]

private theorem romU32Fast_eq {off : Nat} (hEven : off % 2 = 0) (hBnd : off + 4 ≤ bao1xBoot0Size) :
    romU32Fast off = boot0U32At off := by
  apply BitVec.eq_of_toNat_eq
  rw [boot0U32At_toNat_eq off hEven hBnd]
  unfold romU32Fast chunkReadU32Fast; dsimp only
  cases hb : Nat.ble (off % 128) 124 with
  | true =>
    have hLe : off % 128 ≤ 124 := Nat.le_of_ble_eq_true hb
    have he : (off % 128) * 8 < 1024 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hLe) (by decide)
    dsimp only; simp only [hLe, ↓reduceIte, BitVec.toNat_ofNat]
    rw [shr1024_eq _ _ he, show (2 ^ 32 : Nat) = 4294967296 from rfl, Nat.mod_mod]
  | false =>
    have hNot : ¬off % 128 ≤ 124 := fun h => by rw [Nat.ble_eq.mpr h] at hb; cases hb
    dsimp only; simp only [hNot, ↓reduceIte, BitVec.toNat_ofNat]
    have hLt : (boot0ChunkAt (off / 128) / pow2_1008) % 65536 +
        (boot0ChunkAt (off / 128 + 1) % 65536) * 65536 < 2 ^ 32 := by
      have h1 : (boot0ChunkAt (off / 128) / pow2_1008) % 65536 < 65536 := Nat.mod_lt _ (by decide)
      have h2 : boot0ChunkAt (off / 128 + 1) % 65536 ≤ 65535 :=
        Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right h1 _)
        (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 65536 h2) _) (by decide))
    exact Nat.mod_eq_of_lt hLt

private def decodeOfWord32 (w : Nat) : Option (Nat × Kraken.RISCV.Instr) :=
  match Nat.beq (w % 4) 3 with
  | true => (Kraken.RISCV.decode32 .RV32 (BitVec.ofNat 32 w)).map (4, ·)
  | false => (Kraken.RISCV.decode16 .RV32 (BitVec.ofNat 16 (w % 65536))).map (2, ·)

private theorem decodeOfWord32_eq (w : Nat) :
    (if (BitVec.ofNat 16 (w % 65536)).extractLsb' 0 2 == 3#2 then
      (Kraken.RISCV.decode32 .RV32 (BitVec.ofNat 32 w)).map (4, ·)
    else (Kraken.RISCV.decode16 .RV32 (BitVec.ofNat 16 (w % 65536))).map (2, ·)) =
    decodeOfWord32 w := by
  have hv : ((BitVec.ofNat 16 (w % 65536)).extractLsb' 0 2).toNat = w % 4 := by
    rw [bv_extractLsb'_toNat, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.mod_mod_of_dvd _ (by decide)]
  unfold decodeOfWord32
  cases hb : Nat.beq (w % 4) 3 with
  | true =>
    have hEq : ((BitVec.ofNat 16 (w % 65536)).extractLsb' 0 2 == 3#2) = true :=
      beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (hv.trans (Nat.eq_of_beq_eq_true hb)))
    simp only [hEq, ↓reduceIte]
  | false =>
    have hNe : ((BitVec.ofNat 16 (w % 65536)).extractLsb' 0 2 == 3#2) = false :=
      beq_false_of_ne (fun hEq => by
        have h3 := congrArg BitVec.toNat hEq; rw [hv] at h3; rw [h3] at hb; cases hb)
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]

private def fetchNatB (p : Nat) : Option (Nat × Kraken.RISCV.Instr) :=
  match Nat.ble BOOT0_START.toNat p && Nat.blt (p - BOOT0_START.toNat) 0x14004 && (p % 2 == 0) with
  | true => decodeOfWord32 (rawU32Fast (p - BOOT0_START.toNat))
  | false => none

private theorem fetchNatB_sound {pc : BitVec 32} {res : Nat × Kraken.RISCV.Instr}
    (h : fetchNatB pc.toNat = some res) : boot0FetchDecode pc = some res := by
  unfold fetchNatB at h
  cases hc : Nat.ble BOOT0_START.toNat pc.toNat &&
      Nat.blt (pc.toNat - BOOT0_START.toNat) 0x14004 && (pc.toNat % 2 == 0) with
  | false => rw [hc] at h; cases h
  | true =>
    rw [hc] at h; dsimp only at h
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hc
    rcases hc with ⟨⟨hLo, hLt⟩, hEven⟩
    apply boot0FetchDecode_of_fast hLo hLt hEven
    unfold boot0FetchDecodeFast fetchDecodeFast
    have hSz : pc.toNat < BOOT0_START.toNat + bao1xBoot0Size := by
      rw [← Nat.add_sub_of_le hLo]
      exact Nat.add_lt_add_left (Nat.lt_trans hLt (by decide)) _
    have h2 : pc.toNat - BOOT0_START.toNat + 2 ≤ bao1xBoot0Size :=
      Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt hLt) 2) (by decide)
    have h4 : pc.toNat - BOOT0_START.toNat + 4 ≤ bao1xBoot0Size :=
      Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt hLt) 4) (by decide)
    simp only [hLo, hSz, hEven, h2, h4, and_self, ↓reduceIte]
    rw [decodeOfWord32_eq]; exact h

private theorem fetchNatB_lt_pow32 {p : Nat} {res : Nat × Kraken.RISCV.Instr}
    (h : fetchNatB p = some res) : p < 2 ^ 32 := by
  unfold fetchNatB at h
  cases hc : Nat.ble BOOT0_START.toNat p && Nat.blt (p - BOOT0_START.toNat) 0x14004 &&
      (p % 2 == 0) with
  | false => rw [hc] at h; cases h
  | true =>
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hc
    rw [← Nat.add_sub_of_le hc.1.1]
    exact Nat.lt_trans (Nat.add_lt_add_left hc.1.2 _) (by decide)

private abbrev DecodeCache := Tree4 (Option (BitVec 32 × Nat × Kraken.RISCV.Instr))

private def withRoot {α β : Type} : Tree4 α → (Tree4 α → β) → β
  | .leaf v, k => k (.leaf v)
  | .node c0 c1 c2 c3, k => k (.node c0 c1 c2 c3)

private theorem withRoot_eq {α β : Type} (t : Tree4 α) (k : Tree4 α → β) :
    withRoot t k = k t := by cases t <;> rfl

private def CacheOk (t : DecodeCache) : Prop :=
  ∀ (idx : Nat) (pc : BitVec 32) (res : Nat × Kraken.RISCV.Instr),
    idx < 1024 → t.get 5 idx = some (pc, res) → boot0FetchDecode pc = some res

private def cacheFetch (cache : DecodeCache) (pc : BitVec 32) : Option (Nat × Kraken.RISCV.Instr) :=
  match cache.get 5 ((pc.toNat / 2) % 1024) with
  | some (pc', res) => match pc' == pc with | true => some res | false => fetchNatB pc.toNat
  | none => fetchNatB pc.toNat

private theorem cacheFetch_sound {cache : DecodeCache} (hOk : CacheOk cache) {pc : BitVec 32}
    {res : Nat × Kraken.RISCV.Instr} (h : cacheFetch cache pc = some res) :
    boot0FetchDecode pc = some res := by
  unfold cacheFetch at h
  cases hg : cache.get 5 ((pc.toNat / 2) % 1024) with
  | none => rw [hg] at h; exact fetchNatB_sound h
  | some entry =>
    rcases entry with ⟨pc', r'⟩; rw [hg] at h; dsimp only at h
    cases heq : (pc' == pc) with
    | false => rw [heq] at h; exact fetchNatB_sound h
    | true =>
      rw [heq] at h; injection h with hR; subst hR
      have hPc : pc' = pc := beq_iff_eq.mp heq; subst hPc
      exact hOk _ pc' r' (Nat.mod_lt _ (by decide)) hg

private theorem cacheOk_set {t : DecodeCache} (hOk : CacheOk t) {idx : Nat} (hIdx : idx < 1024)
    {pc : BitVec 32} {res : Nat × Kraken.RISCV.Instr} (hDec : boot0FetchDecode pc = some res) :
    CacheOk (t.set 5 idx (some (pc, res))) := by
  intro j pc' res' hj hg
  by_cases he : j = idx
  · subst he; rw [Tree4.get_set_same] at hg
    injection hg with hPair
    have h1 : pc = pc' := congrArg Prod.fst hPair
    have h2 : res = res' := congrArg Prod.snd hPair
    rw [← h1, ← h2]; exact hDec
  · rw [Tree4.get_set_ne 5 t idx j _ hIdx hj (Ne.symm he)] at hg
    exact hOk j pc' res' hj hg

private def forceReg {α : Type} (r : Reg) (k : Reg → α) : α :=
  match r with
  | .x0 => k .x0 | .x1 => k .x1 | .x2 => k .x2 | .x3 => k .x3
  | .x4 => k .x4 | .x5 => k .x5 | .x6 => k .x6 | .x7 => k .x7
  | .x8 => k .x8 | .x9 => k .x9 | .x10 => k .x10 | .x11 => k .x11
  | .x12 => k .x12 | .x13 => k .x13 | .x14 => k .x14 | .x15 => k .x15
  | .x16 => k .x16 | .x17 => k .x17 | .x18 => k .x18 | .x19 => k .x19
  | .x20 => k .x20 | .x21 => k .x21 | .x22 => k .x22 | .x23 => k .x23
  | .x24 => k .x24 | .x25 => k .x25 | .x26 => k .x26 | .x27 => k .x27
  | .x28 => k .x28 | .x29 => k .x29 | .x30 => k .x30 | .x31 => k .x31

private theorem forceReg_eq {α : Type} (r : Reg) (k : Reg → α) : forceReg r k = k r := by
  cases r <;> rfl

private def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with | 0 => k 0 | m + 1 => k (m + 1)

private theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

private def forceInt64 {α : Type} (i : Int64) (k : Int64 → α) : α :=
  forceNat i.toBitVec.toNat fun n => k (Int64.ofBitVec (BitVec.ofNat 64 n))

private theorem forceInt64_eq {α : Type} (i : Int64) (k : Int64 → α) : forceInt64 i k = k i := by
  unfold forceInt64
  rw [forceNat_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq, Int64.ofBitVec_toBitVec]

private def forceBv32 {α : Type} (x : BitVec 32) (k : BitVec 32 → α) : α :=
  forceNat x.toNat fun n => k (BitVec.ofNat 32 n)

private theorem forceBv32_eq {α : Type} (x : BitVec 32) (k : BitVec 32 → α) :
    forceBv32 x k = k x := by
  unfold forceBv32; rw [forceNat_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private def forceConstExpr {α : Type} (e : ConstExpr) (k : ConstExpr → α) : α :=
  match e with
  | .int64 i => forceInt64 i fun i' => k (.int64 i')
  | _ => k e

private theorem forceConstExpr_eq {α : Type} (e : ConstExpr) (k : ConstExpr → α) :
    forceConstExpr e k = k e := by
  unfold forceConstExpr; cases e with
  | int64 i => exact forceInt64_eq i _
  | _ => rfl

private def forceMemExpr {α : Type} (m : MemExpr) (k : MemExpr → α) : α :=
  forceReg m.base fun b' => forceConstExpr m.offset fun o' => k { base := b', offset := o' }

private theorem forceMemExpr_eq {α : Type} (m : MemExpr) (k : MemExpr → α) :
    forceMemExpr m k = k m := by
  rcases m with ⟨b, o⟩; unfold forceMemExpr; rw [forceReg_eq, forceConstExpr_eq]

private def forceOp {α : Type} (op : Operation) (k : Operation → α) : α :=
  match op with
  | .LUI rd e => forceReg rd fun rd' => forceConstExpr e fun e' => k (.LUI rd' e')
  | .AUIPC rd e => forceReg rd fun rd' => forceConstExpr e fun e' => k (.AUIPC rd' e')
  | .JAL rd e => forceReg rd fun rd' => forceConstExpr e fun e' => k (.JAL rd' e')
  | .JALR rd rs1 e =>
    forceReg rd fun rd' => forceReg rs1 fun rs1' => forceConstExpr e fun e' =>
      k (.JALR rd' rs1' e')
  | .BEQ r1 r2 e =>
    forceReg r1 fun r1' => forceReg r2 fun r2' => forceConstExpr e fun e' => k (.BEQ r1' r2' e')
  | .BNE r1 r2 e =>
    forceReg r1 fun r1' => forceReg r2 fun r2' => forceConstExpr e fun e' => k (.BNE r1' r2' e')
  | .BLTU r1 r2 e =>
    forceReg r1 fun r1' => forceReg r2 fun r2' => forceConstExpr e fun e' => k (.BLTU r1' r2' e')
  | .BGEU r1 r2 e =>
    forceReg r1 fun r1' => forceReg r2 fun r2' => forceConstExpr e fun e' => k (.BGEU r1' r2' e')
  | .ADDI rd rs1 e =>
    forceReg rd fun rd' => forceReg rs1 fun rs1' => forceConstExpr e fun e' =>
      k (.ADDI rd' rs1' e')
  | .XORI rd rs1 e =>
    forceReg rd fun rd' => forceReg rs1 fun rs1' => forceConstExpr e fun e' =>
      k (.XORI rd' rs1' e')
  | .ORI rd rs1 e =>
    forceReg rd fun rd' => forceReg rs1 fun rs1' => forceConstExpr e fun e' =>
      k (.ORI rd' rs1' e')
  | .ANDI rd rs1 e =>
    forceReg rd fun rd' => forceReg rs1 fun rs1' => forceConstExpr e fun e' =>
      k (.ANDI rd' rs1' e')
  | .SLLI rd rs1 sh =>
    forceReg rd fun rd' => forceReg rs1 fun rs1' => forceNat sh fun sh' => k (.SLLI rd' rs1' sh')
  | .ADD rd rs1 rs2 =>
    forceReg rd fun rd' => forceReg rs1 fun rs1' => forceReg rs2 fun rs2' =>
      k (.ADD rd' rs1' rs2')
  | .SUB rd rs1 rs2 =>
    forceReg rd fun rd' => forceReg rs1 fun rs1' => forceReg rs2 fun rs2' =>
      k (.SUB rd' rs1' rs2')
  | .SLL rd rs1 rs2 =>
    forceReg rd fun rd' => forceReg rs1 fun rs1' => forceReg rs2 fun rs2' =>
      k (.SLL rd' rs1' rs2')
  | .OR rd rs1 rs2 =>
    forceReg rd fun rd' => forceReg rs1 fun rs1' => forceReg rs2 fun rs2' =>
      k (.OR rd' rs1' rs2')
  | .AND rd rs1 rs2 =>
    forceReg rd fun rd' => forceReg rs1 fun rs1' => forceReg rs2 fun rs2' =>
      k (.AND rd' rs1' rs2')
  | .SW rs2 m => forceReg rs2 fun rs2' => forceMemExpr m fun m' => k (.SW rs2' m')
  | .SB rs2 m => forceReg rs2 fun rs2' => forceMemExpr m fun m' => k (.SB rs2' m')
  | .LW rd m => forceReg rd fun rd' => forceMemExpr m fun m' => k (.LW rd' m')
  | .LBU rd m => forceReg rd fun rd' => forceMemExpr m fun m' => k (.LBU rd' m')
  | op => k op

private theorem forceOp_eq {α : Type} (op : Operation) (k : Operation → α) :
    forceOp op k = k op := by
  unfold forceOp; cases op with
  | LUI _ _ | AUIPC _ _ | JAL _ _ => dsimp only; rw [forceReg_eq, forceConstExpr_eq]
  | JALR _ _ _ | BEQ _ _ _ | BNE _ _ _ | BLTU _ _ _ | BGEU _ _ _
  | ADDI _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _ =>
    dsimp only; rw [forceReg_eq, forceReg_eq, forceConstExpr_eq]
  | SLLI _ _ _ => dsimp only; rw [forceReg_eq, forceReg_eq, forceNat_eq]
  | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | OR _ _ _ | AND _ _ _ =>
    dsimp only; rw [forceReg_eq, forceReg_eq, forceReg_eq]
  | SW _ _ | SB _ _ | LW _ _ | LBU _ _ => dsimp only; rw [forceReg_eq, forceMemExpr_eq]
  | _ => rfl

private def buildRangeChunk : Nat → Nat → DecodeCache → Nat × DecodeCache
  | 0, off, t => (off, t)
  | fuel + 1, off, t =>
    let p := BOOT0_START.toNat + off
    match fetchNatB p with
    | none => (off, t)
    | some (sz, ⟨op⟩) =>
      forceNat p fun p' =>
      forceNat sz fun sz' =>
      forceOp op fun op' =>
        let pc := BitVec.ofNat 32 p'
        buildRangeChunk fuel (off + sz') (t.set 5 ((p' / 2) % 1024) (some (pc, sz', ⟨op'⟩)))

private def buildRangeLoop : Nat → Nat → DecodeCache → DecodeCache
  | 0, _, t => t
  | n + 1, off, t =>
    let (off', t') := buildRangeChunk 16 off t
    withRoot t' fun t'' => buildRangeLoop n off' t''

private theorem buildRangeChunk_ok : ∀ (fuel off : Nat) (t : DecodeCache),
    CacheOk t → CacheOk (buildRangeChunk fuel off t).2
  | 0, _, _, hOk => hOk
  | fuel + 1, off, t, hOk => by
    unfold buildRangeChunk; dsimp only
    cases hf : fetchNatB (BOOT0_START.toNat + off) with
    | none => exact hOk
    | some pair =>
      rcases pair with ⟨sz, ⟨op⟩⟩; dsimp only
      rw [forceNat_eq, forceNat_eq, forceOp_eq]
      have hLt := fetchNatB_lt_pow32 hf
      have hPcTo : (BitVec.ofNat 32 (BOOT0_START.toNat + off)).toNat = BOOT0_START.toNat + off := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
      have hDec : boot0FetchDecode (BitVec.ofNat 32 (BOOT0_START.toNat + off)) = some (sz, ⟨op⟩) :=
        fetchNatB_sound (by rw [hPcTo]; exact hf)
      exact buildRangeChunk_ok fuel (off + sz) _
        (cacheOk_set hOk (Nat.mod_lt ((BOOT0_START.toNat + off) / 2) (by decide)) hDec)

private theorem buildRangeLoop_ok : ∀ (n off : Nat) (t : DecodeCache),
    CacheOk t → CacheOk (buildRangeLoop n off t)
  | 0, _, _, hOk => hOk
  | n + 1, off, t, hOk => by
    unfold buildRangeLoop; dsimp only; rw [withRoot_eq]
    exact buildRangeLoop_ok n _ _ (buildRangeChunk_ok 16 off t hOk)

private abbrev FastRegs := Tree4 (Option (BitVec 32))
private def fastRegsEmpty : FastRegs := .leaf none

private def fastRegsGet (fr : FastRegs) (r : Reg) : Option (BitVec 32) :=
  if r.toFin.val == 0 then some 0#32 else fr.get 3 r.toFin.val

private def fastRegsSet (fr : FastRegs) (r : Reg) (v : Option (BitVec 32)) : FastRegs :=
  if r.toFin.val == 0 then fr
  else match v with
    | none => fr.set 3 r.toFin.val none
    | some x => forceBv32 x fun x' => fr.set 3 r.toFin.val (some x')

private def fastRegsAgrees (fr : FastRegs) (rf : RegFile 32) : Prop :=
  ∀ (r : Reg) (v : BitVec 32), fastRegsGet fr r = some v → rf.get r = v

private theorem reg_toFin_lt64 (r : Reg) : r.toFin.val < 4 ^ 3 :=
  Nat.lt_trans r.toFin.isLt (by decide)
private theorem reg_toFin_eq_zero_iff (r : Reg) : r.toFin.val = 0 ↔ r = .x0 :=
  ⟨fun h => Reg.toFin_inj.mp (Fin.ext h), fun h => by subst h; rfl⟩

private theorem fastRegsEmpty_agrees (rf : RegFile 32) : fastRegsAgrees fastRegsEmpty rf := by
  intro r v h; unfold fastRegsGet fastRegsEmpty at h
  by_cases h0 : (r.toFin.val == 0) = true
  · have hr : r = .x0 := (reg_toFin_eq_zero_iff r).mp (beq_iff_eq.mp h0)
    subst hr; simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
  · simp only [h0, Tree4.get] at h; cases h

private theorem fastRegsSet_eq (fr : FastRegs) (r : Reg) (v : Option (BitVec 32)) :
    fastRegsSet fr r v = if r.toFin.val == 0 then fr else fr.set 3 r.toFin.val v := by
  unfold fastRegsSet; cases v with
  | none => rfl
  | some x => simp only [forceBv32_eq]

private theorem fastRegsSet_agrees {fr : FastRegs} {rf : RegFile 32}
    (hA : fastRegsAgrees fr rf) (r : Reg) (v : BitVec 32) (sv : Option (BitVec 32))
    (hv : ∀ x, sv = some x → x = v) :
    fastRegsAgrees (fastRegsSet fr r sv) (rf.set r v) := by
  intro r' x hx
  by_cases h0 : r' = .x0
  · subst h0; unfold fastRegsGet at hx
    have hz : (Reg.x0.toFin.val == 0) = true := rfl
    simp only [hz, ↓reduceIte, Option.some.injEq] at hx; subst hx
    by_cases hr : r = .x0
    · subst hr; rfl
    · rw [regFile_get_set_ne rf r .x0 hr]; rfl
  · have h0b : (r'.toFin.val == 0) = false :=
      beq_false_of_ne (fun e => h0 ((reg_toFin_eq_zero_iff r').mp e))
    by_cases he : r' = r
    · subst he; rw [fastRegsSet_eq] at hx; unfold fastRegsGet at hx
      simp only [h0b, Bool.false_eq_true, ↓reduceIte, Tree4.get_set_same] at hx
      rw [regFile_get_set_eq rf r' h0, ← hv x hx]
    · have hOldF : fastRegsGet (fastRegsSet fr r sv) r' = fastRegsGet fr r' := by
        rw [fastRegsSet_eq]; unfold fastRegsGet
        simp only [h0b, Bool.false_eq_true, ↓reduceIte]
        by_cases hr0 : r = .x0
        · subst hr0; rfl
        · have hr0b : (r.toFin.val == 0) = false :=
            beq_false_of_ne (fun e => hr0 ((reg_toFin_eq_zero_iff r).mp e))
          simp only [hr0b, Bool.false_eq_true, ↓reduceIte]
          exact Tree4.get_set_ne 3 fr r.toFin.val r'.toFin.val sv (reg_toFin_lt64 r)
            (reg_toFin_lt64 r') (fun h => he (Reg.toFin_inj.mp (Fin.ext h)).symm)
      rw [hOldF] at hx
      rw [regFile_get_set_ne rf r r' (Ne.symm he)]
      exact hA r' x hx

private theorem fastRegsSet_agrees_same {fr : FastRegs} {rf : RegFile 32} (r : Reg) (v : BitVec 32)
    (hA : fastRegsAgrees fr rf) (hrv : rf.get r = v) :
    fastRegsAgrees (fastRegsSet fr r (some v)) rf := by
  have h1 := fastRegsSet_agrees hA r v (some v) (fun _ h => (Option.some.inj h).symm)
  intro r' x hx
  have h2 := h1 r' x hx
  by_cases he : r' = r
  · subst he
    by_cases h0 : r' = .x0
    · subst h0; rw [← h2]; rfl
    · rw [regFile_get_set_eq rf r' h0] at h2; exact hrv.trans h2
  · rw [regFile_get_set_ne rf r r' (Ne.symm he)] at h2; exact h2

/-! ## 2. O(5) Pure-Nat SRAM Window (`FastSram`) & Byte/Word Bridges -/

private abbrev FastSram := Tree4 (Option UInt8)
private def fastSramEmpty : FastSram := .leaf none

private def fastSramSetBytes (t : FastSram) (off : Nat) : List (Option UInt8) → FastSram
  | [] => t
  | b :: bs => fastSramSetBytes (t.set 5 off b) (off + 1) bs

private def fastSramSetWord32 (t : FastSram) (off : Nat) (v : Option (BitVec 32)) : FastSram :=
  match v with
  | some x =>
    let n := x.toNat
    fastSramSetBytes t off
      [some n.toUInt8, some (n / 256).toUInt8, some (n / 65536).toUInt8,
       some (n / 16777216).toUInt8]
  | none => fastSramSetBytes t off [none, none, none, none]

private def fastSramGetWord32 (t : FastSram) (off : Nat) : Option (BitVec 32) :=
  match t.get 5 off, t.get 5 (off + 1), t.get 5 (off + 2), t.get 5 (off + 3) with
  | some b0, some b1, some b2, some b3 =>
    some (BitVec.ofNat 32 (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))))
  | _, _, _, _ => none

private def fastSramAgrees (base : BitVec 32) (t : FastSram) (dmem : Mem 32) : Prop :=
  ∀ (off : Nat) (b : UInt8), off < 1024 → t.get 5 off = some b →
    dmem.get? (base + BitVec.ofNat 32 off) = some b

private theorem fastSramEmpty_agrees (base : BitVec 32) (dmem : Mem 32) :
    fastSramAgrees base fastSramEmpty dmem := by
  intro _ _ _ h; cases h

private theorem bv32_ofInt_ofBytes4 (b0 b1 b2 b3 : UInt8) :
    BitVec.ofInt 32 (Int.ofBytes [b0, b1, b2, b3]) =
      BitVec.ofNat 32 (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) := by
  unfold Int.ofBytes
  simp only [List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add]
  have hEq : ((((b3.toNat : Int) * 256 + b2.toNat) * 256 + b1.toNat) * 256 + b0.toNat) =
      ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) : Nat) : Int) := by
    simp only [Int.natCast_add, Int.natCast_mul]
    have h1 : (b3.toNat : Int) * 256 + b2.toNat = b2.toNat + 256 * b3.toNat := by
      rw [Int.add_comm, Int.mul_comm]
    have h2 : ((b2.toNat : Int) + 256 * b3.toNat) * 256 + b1.toNat =
        b1.toNat + 256 * ((b2.toNat : Int) + 256 * b3.toNat) := by
      rw [Int.add_comm, Int.mul_comm]
    have h3 : ((b1.toNat : Int) + 256 * ((b2.toNat : Int) + 256 * b3.toNat)) * 256 + b0.toNat =
        b0.toNat + 256 * ((b1.toNat : Int) + 256 * ((b2.toNat : Int) + 256 * b3.toNat)) := by
      rw [Int.add_comm, Int.mul_comm]
    rw [h1, h2, h3]; rfl
  rw [hEq, BitVec.ofInt_natCast]

private theorem int_toBytes_sub_pow256 : ∀ (k : Nat) (v c : Int),
    Int.toBytes k (v - c * (256 : Int) ^ k) = Int.toBytes k v
  | 0, _, _ => rfl
  | k + 1, v, c => by
    rw [Int.toBytes.eq_2, Int.toBytes.eq_2]
    have hPow : c * (256 : Int) ^ (k + 1) = (c * (256 : Int) ^ k) * 256 := by
      rw [Int.pow_succ, Int.mul_assoc]
    have hMod : (v - c * (256 : Int) ^ (k + 1)).take 8 = v.take 8 := by
      unfold Int.take
      rw [hPow, Int.sub_eq_add_neg, ← Int.neg_mul]
      exact Int.add_mul_emod_self_right v (-(c * (256 : Int) ^ k)) 256
    have hDiv : (v - c * (256 : Int) ^ (k + 1)) / 256 = v / 256 - c * (256 : Int) ^ k := by
      rw [hPow]; exact Int.sub_mul_ediv_right v (c * (256 : Int) ^ k) (by decide)
    rw [hMod, hDiv, int_toBytes_sub_pow256 k (v / 256) c]

private theorem nat_toUInt8_mod256 (n : Nat) : (n % 256).toUInt8 = n.toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (n % 256) % 256 = n % 256; exact Nat.mod_mod n 256

private theorem int_toBytes4_nat (n : Nat) :
    Int.toBytes 4 (n : Int) =
      [n.toUInt8, (n / 256).toUInt8, (n / 65536).toUInt8, (n / 16777216).toUInt8] := by
  rw [Int.toBytes.eq_2, Int.toBytes.eq_2, Int.toBytes.eq_2, Int.toBytes.eq_2, Int.toBytes.eq_1]
  unfold Int.take
  simp only [show (2 : Int) ^ 8 = (256 : Nat) from rfl, show (256 : Int) = (256 : Nat) from rfl,
    ← Int.natCast_emod, ← Int.natCast_ediv, Int.toNat_natCast, nat_toUInt8_mod256,
    Nat.div_div_eq_div_mul]

private theorem int_toBytes4_bv32 (x : BitVec 32) :
    Int.toBytes 4 x.toInt =
      [x.toNat.toUInt8, (x.toNat / 256).toUInt8,
       (x.toNat / 65536).toUInt8, (x.toNat / 16777216).toUInt8] := by
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · exact int_toBytes4_nat x.toNat
  · have h := int_toBytes_sub_pow256 4 (x.toNat : Int) 1
    rw [Int.one_mul] at h
    exact h.trans (int_toBytes4_nat x.toNat)

private theorem int_toBytes1_bv8 (v : BitVec 8) :
    Int.toBytes 1 v.toInt = [v.toNat.toUInt8] := by
  have hNat : ∀ n : Nat, Int.toBytes 1 (n : Int) = [n.toUInt8] := fun n => by
    rw [Int.toBytes.eq_2, Int.toBytes.eq_1]; unfold Int.take
    simp only [show (2 : Int) ^ 8 = (256 : Nat) from rfl, ← Int.natCast_emod,
      Int.toNat_natCast, nat_toUInt8_mod256]
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · exact hNat v.toNat
  · have h1 := int_toBytes_sub_pow256 1 (v.toNat : Int) 1
    rw [Int.one_mul, show (256 : Int) ^ 1 = ((2 ^ 8 : Nat) : Int) from rfl] at h1
    exact h1.trans (hNat v.toNat)

private theorem fastSramSetBytes_get_out :
    ∀ (bs : List (Option UInt8)) (t : FastSram) (off j : Nat),
      off + bs.length ≤ 1024 → j < 1024 → (j < off ∨ off + bs.length ≤ j) →
      (fastSramSetBytes t off bs).get 5 j = t.get 5 j
  | [], _, _, _, _, _, _ => rfl
  | b :: bs, t, off, j, hLen, hj, hOut => by
    have hOffLt : off < 1024 :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos bs.length)) hLen
    have hNe : off ≠ j := by
      rcases hOut with hLo | hHi
      · exact Nat.ne_of_gt hLo
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hHi)
    have hLen1 : (off + 1) + bs.length ≤ 1024 := by
      rw [Nat.add_assoc, Nat.add_comm 1 bs.length]; exact hLen
    have hOut1 : j < off + 1 ∨ (off + 1) + bs.length ≤ j := by
      rcases hOut with hLo | hHi
      · exact Or.inl (Nat.lt_succ_of_lt hLo)
      · exact Or.inr (by rw [Nat.add_assoc, Nat.add_comm 1 bs.length]; exact hHi)
    rw [fastSramSetBytes, fastSramSetBytes_get_out bs _ (off + 1) j hLen1 hj hOut1,
        Tree4.get_set_ne 5 t off j b hOffLt hj hNe]

private theorem fastSramSetBytes_get_in :
    ∀ (bs : List (Option UInt8)) (t : FastSram) (off j : Nat),
      off + bs.length ≤ 1024 → (hGe : off ≤ j) → (hLt : j < off + bs.length) →
      (fastSramSetBytes t off bs).get 5 j =
        bs[j - off]'(Nat.sub_lt_left_of_lt_add hGe (Nat.add_comm off bs.length ▸ hLt))
  | [], _, off, j, _, hGe, hLt =>
    absurd hGe (Nat.not_le.mpr (by simpa only [List.length_nil, Nat.add_zero] using hLt))
  | b :: bs, t, off, j, hLen, hGe, hLt => by
    have hLen1 : (off + 1) + bs.length ≤ 1024 := by
      rw [Nat.add_assoc, Nat.add_comm 1 bs.length]; exact hLen
    have hjLt : j < 1024 := Nat.lt_of_lt_of_le hLt hLen
    by_cases he : j = off
    · subst he
      rw [fastSramSetBytes, fastSramSetBytes_get_out bs _ (j + 1) j hLen1 hjLt
            (Or.inl (Nat.lt_succ_self j)), Tree4.get_set_same]
      simp only [Nat.sub_self, List.getElem_cons_zero]
    · have hGe1 : off + 1 ≤ j := Nat.lt_of_le_of_ne hGe (Ne.symm he)
      have hLt1 : j < (off + 1) + bs.length := by
        rw [Nat.add_assoc, Nat.add_comm 1 bs.length]; exact hLt
      rw [fastSramSetBytes, fastSramSetBytes_get_in bs _ (off + 1) j hLen1 hGe1 hLt1]
      have hSub : j - off = (j - (off + 1)) + 1 := by
        rw [Nat.sub_add_eq,
            Nat.sub_add_cancel (Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hGe (Ne.symm he)))]
      simp only [hSub, List.getElem_cons_succ]

private theorem sram_addr_eq_of_in_win {fb addr : BitVec 32} {n : Nat}
    (hSpanBase : InSramSpan fb 1024) (hLo : fb.toNat ≤ addr.toNat)
    (hHi : addr.toNat + n ≤ fb.toNat + 1024) :
    InSramSpan addr n ∧ fb + BitVec.ofNat 32 (addr.toNat - fb.toNat) = addr ∧
    addr.toNat - fb.toNat + n ≤ 1024 := by
  have hOffBnd : addr.toNat - fb.toNat + n ≤ 1024 := by
    rw [← Nat.sub_add_comm hLo]; exact Nat.sub_le_of_le_add (Nat.add_comm 1024 _ ▸ hHi)
  refine ⟨⟨Nat.le_trans hSpanBase.1 hLo, Nat.le_trans hHi hSpanBase.2⟩, ?_, hOffBnd⟩
  apply BitVec.eq_of_toNat_eq
  have hNW : fb.toNat + (addr.toNat - fb.toNat) < 2 ^ 32 := by
    rw [Nat.add_sub_of_le hLo]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ n) (Nat.le_trans hHi hSpanBase.2))
      sram_top_lt_pow32
  rw [bv32_add_ofNat_toNat hNW, Nat.add_sub_of_le hLo]

private theorem fastSram_agrees_storeBytes {base : BitVec 32} {t : FastSram} {dmem : Mem 32}
    {off : Nat} {bs : List UInt8} {obs : List (Option UInt8)}
    (hSpanBase : InSramSpan base 1024) (hA : fastSramAgrees base t dmem)
    (hLenEq : obs.length = bs.length) (hBnd : off + bs.length ≤ 1024)
    (hMatch : ∀ (k : Nat) (hk : k < bs.length) (b : UInt8),
      obs[k]'(hLenEq.symm ▸ hk) = some b → b = bs[k]'hk) :
    fastSramAgrees base (fastSramSetBytes t off obs)
      (Mem.storeBytes dmem (base + BitVec.ofNat 32 off) bs) := by
  intro j b hj hget
  have hlen32 : bs.length ≤ 2 ^ 32 :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_left _ off) hBnd) (by decide)
  by_cases hIn : off ≤ j ∧ j < off + bs.length
  · have hIdxLt : j - off < bs.length :=
      Nat.sub_lt_left_of_lt_add hIn.1 (Nat.add_comm off bs.length ▸ hIn.2)
    have hOffEq : base + BitVec.ofNat 32 j =
        (base + BitVec.ofNat 32 off) + BitVec.ofNat 32 (j - off) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le hIn.1]
    rw [hOffEq, storeBytes_get?_inside hlen32 hIdxLt]
    rw [fastSramSetBytes_get_in obs t off j (hLenEq.symm ▸ hBnd) hIn.1
        (hLenEq.symm ▸ hIn.2)] at hget
    exact congrArg some (hMatch (j - off) hIdxLt b hget).symm
  · have hOutNat : j < off ∨ off + bs.length ≤ j := by
      by_cases h1 : j < off
      · exact Or.inl h1
      · exact Or.inr (Nat.le_of_not_lt fun h2 => hIn ⟨Nat.le_of_not_lt h1, h2⟩)
    rw [fastSramSetBytes_get_out obs t off j (hLenEq.symm ▸ hBnd) hj
        (hLenEq.symm ▸ hOutNat)] at hget
    rw [storeBytes_get?_outside hlen32]
    · exact hA j b hj hget
    · intro idx hidx heq
      have hTo := congrArg BitVec.toNat heq
      have hNW1 : base.toNat + j < 2 ^ 32 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj base.toNat)
          (Nat.le_trans hSpanBase.2 (Nat.le_of_lt sram_top_lt_pow32))
      have hOffIdx : off + idx < 1024 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx off) hBnd
      have hNW2 : base.toNat + (off + idx) < 2 ^ 32 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hOffIdx base.toNat)
          (Nat.le_trans hSpanBase.2 (Nat.le_of_lt sram_top_lt_pow32))
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv32_add_ofNat_toNat hNW1,
          bv32_add_ofNat_toNat hNW2] at hTo
      have hEqJ : j = off + idx := Nat.add_left_cancel hTo
      rcases hOutNat with hLo | hHi
      · exact Nat.not_le.mpr hLo (hEqJ ▸ Nat.le_add_right off idx)
      · exact Nat.not_le.mpr (Nat.add_lt_add_left hidx off) (hEqJ ▸ hHi)

private theorem fastSram_agrees_set_byte {base : BitVec 32} {t : FastSram} {dmem : Mem 32}
    (hSpanBase : InSramSpan base 1024) (hA : fastSramAgrees base t dmem)
    {off : Nat} (hoff : off < 1024) (v : BitVec 8) (sv : Option UInt8)
    (hv : ∀ b, sv = some b → b = v.toNat.toUInt8) :
    fastSramAgrees base (t.set 5 off sv)
      (Mem.storeInt dmem (base + BitVec.ofNat 32 off) 1 v.toInt) := by
  rw [LeanQbe.T.mem_storeInt_def, int_toBytes1_bv8]
  exact fastSram_agrees_storeBytes (obs := [sv]) hSpanBase hA rfl hoff (fun k hk b hb => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    subst hk0; exact hv b hb)

private theorem fastSram_agrees_set_word32 {base : BitVec 32} {t : FastSram} {dmem : Mem 32}
    (hSpanBase : InSramSpan base 1024) (hA : fastSramAgrees base t dmem)
    {off : Nat} (hoff : off + 4 ≤ 1024) (v : BitVec 32) (sv : Option (BitVec 32))
    (hv : ∀ x, sv = some x → x = v) :
    fastSramAgrees base (fastSramSetWord32 t off sv)
      (Mem.storeInt dmem (base + BitVec.ofNat 32 off) 4 v.toInt) := by
  rw [LeanQbe.T.mem_storeInt_def, int_toBytes4_bv32]
  cases sv with
  | none =>
    exact fastSram_agrees_storeBytes (obs := [none, none, none, none]) hSpanBase hA rfl hoff
      (fun k hk _ hb => by rcases nat_lt4_cases hk with rfl | rfl | rfl | rfl <;> cases hb)
  | some x =>
    have hxv := hv x rfl; subst hxv
    exact fastSram_agrees_storeBytes hSpanBase hA rfl hoff
      (fun k hk _ hb => by
        rcases nat_lt4_cases hk with rfl | rfl | rfl | rfl <;> exact (Option.some.inj hb).symm)

private theorem fastSram_getWord32_sound {base : BitVec 32} {t : FastSram} {dmem : Mem 32}
    (hA : fastSramAgrees base t dmem) {off : Nat} (hoff : off + 4 ≤ 1024)
    {x : BitVec 32} (hGet : fastSramGetWord32 t off = some x) :
    ∃ raw : Int, Mem.loadInt dmem (base + BitVec.ofNat 32 off) 4 = some raw ∧
      BitVec.ofInt 32 raw = x := by
  unfold fastSramGetWord32 at hGet
  cases h0 : t.get 5 off with
  | none => rw [h0] at hGet; cases hGet
  | some b0 =>
    cases h1 : t.get 5 (off + 1) with
    | none => rw [h0, h1] at hGet; cases hGet
    | some b1 =>
      cases h2 : t.get 5 (off + 2) with
      | none => rw [h0, h1, h2] at hGet; cases hGet
      | some b2 =>
        cases h3 : t.get 5 (off + 3) with
        | none => rw [h0, h1, h2, h3] at hGet; cases hGet
        | some b3 =>
          rw [h0, h1, h2, h3] at hGet
          injection hGet with hx
          have hAll : ∀ (i : Nat) (hi : i < ([b0, b1, b2, b3] : List UInt8).length),
              dmem.get? ((base + BitVec.ofNat 32 off) + BitVec.ofNat 32 i) =
                some ([b0, b1, b2, b3])[i] := by
            intro i hi
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            rcases nat_lt4_cases hi with rfl | rfl | rfl | rfl
            · simp only [Nat.add_zero]
              exact hA off b0 (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hoff) h0
            · exact hA (off + 1) b1
                (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 4) off) hoff) h1
            · exact hA (off + 2) b2
                (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 4) off) hoff) h2
            · exact hA (off + 3) b3
                (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) off) hoff) h3
          have hLb : Mem.loadBytes dmem (base + BitVec.ofNat 32 off) 4 = some [b0, b1, b2, b3] :=
            mem_loadBytes_eq_some_of_get? hAll
          refine ⟨Int.ofBytes [b0, b1, b2, b3], ?_, ?_⟩
          · rw [LeanQbe.T.mem_loadInt_def, hLb]; rfl
          · rw [bv32_ofInt_ofBytes4, hx]

/-! ## 3. Flat-Tuple O(5) SRAM + Branch Symbolic Executor -/

/-- `(frameBase, pc, regs, sram, emitted, anyWrites32)` (zero pub `.olean` structure leak!). -/
private abbrev SramSymState :=
  BitVec 32 × BitVec 32 × FastRegs × FastSram × List (MmioEvent 32) × List (BitVec 32)

private def sramSymMatches (sym : SramSymState) (st : MmioState 32) : Prop :=
  st.mach.pc = pc64 sym.2.1 ∧
  fastRegsAgrees sym.2.2.1 st.mach.data.regs ∧
  fastSramAgrees sym.1 sym.2.2.2.1 st.mach.data.dmem

private def sramSymBranch (fb pc nextPc : BitVec 32) (r : FastRegs) (sram : FastSram)
    (em : List (MmioEvent 32)) (aw : List (BitVec 32)) (imm : Int64) (cond : Bool) :
    Option SramSymState :=
  match cond with
  | true =>
    let dst := pc + imm.toBitVec.setWidth 32
    match Nat.beq (dst.toNat % 2) 0 with
    | true => some (fb, dst, r, sram, em, aw)
    | false => none
  | false => some (fb, nextPc, r, sram, em, aw)

private def sramSymExecOp (sz : Nat) (op : Operation) (sym : SramSymState) : Option SramSymState :=
  let (fb, pc, r, sram, em, aw) := sym
  let nextPc := pc + BitVec.ofNat 32 sz
  match op with
  | .LUI rd (.int64 imm) =>
    some (fb, nextPc, fastRegsSet r rd (some ((imm.toBitVec.setWidth 32) <<< 12)), sram, em, aw)
  | .AUIPC rd (.int64 imm) =>
    some (fb, nextPc, fastRegsSet r rd (some (pc + ((imm.toBitVec.setWidth 32) <<< 12))),
      sram, em, aw)
  | .JAL rd (.int64 imm) =>
    let dst := pc + imm.toBitVec.setWidth 32
    match Nat.beq (dst.toNat % 2) 0 with
    | true => some (fb, dst, fastRegsSet r rd (some nextPc), sram, em, aw)
    | false => none
  | .JALR rd rs1 (.int64 imm) =>
    match fastRegsGet r rs1 with
    | some base =>
      let dst := (base + imm.toBitVec.setWidth 32) &&& ~~~1#32
      match Nat.beq (dst.toNat % 2) 0 with
      | true => some (fb, dst, fastRegsSet r rd (some nextPc), sram, em, aw)
      | false => none
    | none => none
  | .BEQ r1 r2 (.int64 imm) =>
    match fastRegsGet r r1, fastRegsGet r r2 with
    | some a, some b => sramSymBranch fb pc nextPc r sram em aw imm (a == b)
    | _, _ => none
  | .BNE r1 r2 (.int64 imm) =>
    match fastRegsGet r r1, fastRegsGet r r2 with
    | some a, some b => sramSymBranch fb pc nextPc r sram em aw imm (a != b)
    | _, _ => none
  | .BLTU r1 r2 (.int64 imm) =>
    match fastRegsGet r r1, fastRegsGet r r2 with
    | some a, some b => sramSymBranch fb pc nextPc r sram em aw imm (a.ult b)
    | _, _ => none
  | .BGEU r1 r2 (.int64 imm) =>
    match fastRegsGet r r1, fastRegsGet r r2 with
    | some a, some b => sramSymBranch fb pc nextPc r sram em aw imm (!a.ult b)
    | _, _ => none
  | .ADDI rd rs1 (.int64 imm) =>
    some (fb, nextPc, fastRegsSet r rd ((fastRegsGet r rs1).map (· + imm.toBitVec.setWidth 32)),
      sram, em, aw)
  | .XORI rd rs1 (.int64 imm) =>
    some (fb, nextPc, fastRegsSet r rd ((fastRegsGet r rs1).map (· ^^^ imm.toBitVec.setWidth 32)),
      sram, em, aw)
  | .ORI rd rs1 (.int64 imm) =>
    some (fb, nextPc, fastRegsSet r rd ((fastRegsGet r rs1).map (· ||| imm.toBitVec.setWidth 32)),
      sram, em, aw)
  | .ANDI rd rs1 (.int64 imm) =>
    some (fb, nextPc, fastRegsSet r rd ((fastRegsGet r rs1).map (· &&& imm.toBitVec.setWidth 32)),
      sram, em, aw)
  | .SLLI rd rs1 sh =>
    match Nat.blt sh 32 with
    | true =>
      some (fb, nextPc,
        fastRegsSet r rd ((fastRegsGet r rs1).map (fun (x : BitVec 32) => x <<< sh)),
        sram, em, aw)
    | false => none
  | .ADD rd rs1 rs2 =>
    some (fb, nextPc, fastRegsSet r rd (optBin (· + ·) (fastRegsGet r rs1) (fastRegsGet r rs2)),
      sram, em, aw)
  | .SUB rd rs1 rs2 =>
    some (fb, nextPc, fastRegsSet r rd (optBin (· - ·) (fastRegsGet r rs1) (fastRegsGet r rs2)),
      sram, em, aw)
  | .SLL rd rs1 rs2 =>
    some (fb, nextPc, fastRegsSet r rd
      (optBin (fun a b => a <<< (b.toNat % 32)) (fastRegsGet r rs1) (fastRegsGet r rs2)),
      sram, em, aw)
  | .OR rd rs1 rs2 =>
    some (fb, nextPc, fastRegsSet r rd (optBin (· ||| ·) (fastRegsGet r rs1) (fastRegsGet r rs2)),
      sram, em, aw)
  | .AND rd rs1 rs2 =>
    some (fb, nextPc, fastRegsSet r rd (optBin (· &&& ·) (fastRegsGet r rs1) (fastRegsGet r rs2)),
      sram, em, aw)
  | .SW rs2 { base := breg, offset := .int64 imm } =>
    match fastRegsGet r breg with
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      match isAligned .W32 addr with
      | true =>
        match boot0Aperture addr == .m0 || boot0Aperture addr == .m1 with
        | true =>
          let em' := match fastRegsGet r rs2 with
            | some v => em ++ [.write addr v 32]
            | none => em
          let aw' := if aw.contains addr then aw else addr :: aw
          some (fb, nextPc, r, sram, em', aw')
        | false =>
          match Nat.ble fb.toNat addr.toNat && Nat.ble (addr.toNat + 4) (fb.toNat + 1024) with
          | true =>
            some (fb, nextPc, r, fastSramSetWord32 sram (addr.toNat - fb.toNat) (fastRegsGet r rs2),
              em, aw)
          | false => none
      | false => none
    | none => none
  | .SB rs2 { base := breg, offset := .int64 imm } =>
    match fastRegsGet r breg with
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      match Nat.ble fb.toNat addr.toNat && Nat.ble (addr.toNat + 1) (fb.toNat + 1024) with
      | true =>
        let sv : Option UInt8 := (fastRegsGet r rs2).map (fun v => (v.setWidth 8).toNat.toUInt8)
        some (fb, nextPc, r, sram.set 5 (addr.toNat - fb.toNat) sv, em, aw)
      | false => none
    | none => none
  | .LW rd { base := breg, offset := .int64 imm } =>
    match fastRegsGet r breg with
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      match isAligned .W32 addr with
      | true =>
        match boot0Aperture addr == .m0 || boot0Aperture addr == .m1 with
        | true => some (fb, nextPc, fastRegsSet r rd none, sram, em, aw)
        | false =>
          match Nat.ble BOOT0_START.toNat addr.toNat &&
                Nat.ble (addr.toNat + 4) (BOOT0_START.toNat + bao1xBoot0Size) with
          | true =>
            some (fb, nextPc, fastRegsSet r rd (some (romU32Fast (addr.toNat - BOOT0_START.toNat))),
              sram, em, aw)
          | false =>
            match Nat.ble fb.toNat addr.toNat && Nat.ble (addr.toNat + 4) (fb.toNat + 1024) with
            | true =>
              some (fb, nextPc, fastRegsSet r rd (fastSramGetWord32 sram (addr.toNat - fb.toNat)),
                sram, em, aw)
            | false => none
      | false => none
    | none => none
  | .LBU rd { base := breg, offset := .int64 imm } =>
    match fastRegsGet r breg with
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      match Nat.ble BOOT0_START.toNat addr.toNat &&
            Nat.blt addr.toNat (BOOT0_START.toNat + bao1xBoot0Size) with
      | true =>
        some (fb, nextPc, fastRegsSet r rd
          (some ((romByteFast (addr.toNat - BOOT0_START.toNat)).toBitVec.zeroExtend 32)),
          sram, em, aw)
      | false =>
        match Nat.ble fb.toNat addr.toNat && Nat.ble (addr.toNat + 1) (fb.toNat + 1024) with
        | true =>
          some (fb, nextPc, fastRegsSet r rd
            ((sram.get 5 (addr.toNat - fb.toNat)).map (fun b => b.toBitVec.zeroExtend 32)),
            sram, em, aw)
        | false => none
    | none => none
  | _ => none

private def sramSymStep (cache : DecodeCache) (sym : SramSymState) : Option SramSymState :=
  match cacheFetch cache sym.2.1 with
  | none => none
  | some (sz, ⟨op⟩) => sramSymExecOp sz op sym

private def sramSymSteps (cache : DecodeCache) : Nat → SramSymState → Option SramSymState
  | 0, sym     => some sym
  | n + 1, sym =>
    match sramSymStep cache sym with
    | none      => none
    | some sym' => sramSymSteps cache n sym'

/-! ## 4. Factored Soundness via `Boot0VerifierCore.symExecStep_sound_full` -/

private def fastRegsToSym (fr : FastRegs) : SymRegs := fun r => fastRegsGet fr r

private theorem fastRegsToSym_get (fr : FastRegs) (r : Reg) :
    (fastRegsToSym fr).get r = fastRegsGet fr r := by
  unfold SymRegs.get fastRegsToSym fastRegsGet
  by_cases h0 : r = .x0
  · subst h0; rfl
  · have h0b : (r.toFin.val == 0) = false :=
      beq_false_of_ne (fun e => h0 ((reg_toFin_eq_zero_iff r).mp e))
    simp only [h0, h0b, Bool.false_eq_true, ↓reduceIte]

private theorem fastRegsAgrees_of_sym_set {fr : FastRegs} {rf : RegFile 32} {rd : Reg}
    {sv : Option (BitVec 32)} (hA : ((fastRegsToSym fr).set rd sv).agrees rf) :
    fastRegsAgrees (fastRegsSet fr rd sv) rf := by
  intro r x hx
  apply hA r x
  unfold SymRegs.get SymRegs.set
  by_cases h0 : r = .x0
  · subst h0; unfold fastRegsGet at hx
    have hz : (Reg.x0.toFin.val == 0) = true := rfl
    simp only [hz, ↓reduceIte] at hx; exact hx
  · have h0b : (r.toFin.val == 0) = false :=
      beq_false_of_ne (fun e => h0 ((reg_toFin_eq_zero_iff r).mp e))
    simp only [h0, ↓reduceIte]
    by_cases hrd0 : rd = .x0
    · subst hrd0
      have hz : (Reg.x0.toFin.val == 0) = true := rfl
      rw [fastRegsSet_eq] at hx; unfold fastRegsGet at hx
      simp only [h0b, hz, Bool.false_eq_true, ↓reduceIte] at hx
      simp only [↓reduceIte]; unfold fastRegsToSym fastRegsGet
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]; exact hx
    · have hrd0b : (rd.toFin.val == 0) = false :=
        beq_false_of_ne (fun e => hrd0 ((reg_toFin_eq_zero_iff rd).mp e))
      simp only [hrd0, ↓reduceIte]
      by_cases he : r = rd
      · subst he; rw [fastRegsSet_eq] at hx; unfold fastRegsGet at hx
        simp only [h0b, Bool.false_eq_true, ↓reduceIte, Tree4.get_set_same] at hx
        simp only [↓reduceIte]; exact hx
      · simp only [he, ↓reduceIte]
        rw [fastRegsSet_eq] at hx; unfold fastRegsGet at hx
        simp only [h0b, hrd0b, Bool.false_eq_true, ↓reduceIte] at hx
        rw [Tree4.get_set_ne 3 fr rd.toFin.val r.toFin.val sv (reg_toFin_lt64 rd) (reg_toFin_lt64 r)
          (fun h => he (Reg.toFin_inj.mp (Fin.ext h)).symm)] at hx
        unfold fastRegsToSym fastRegsGet; simp only [h0b, Bool.false_eq_true, ↓reduceIte]; exact hx

private abbrev SramStepPost (env : MmioEnv 32) (sym sym' : SramSymState) (st : MmioState 32) :
    Prop :=
  sym'.1 = sym.1 ∧
  ∃ st', Boot0Step env st st' ∧
    Bao1xMmioMemLayout st'.mach.data.dmem ∧
    SramMapped st'.mach.data.dmem ∧
    IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
    sramSymMatches sym' st' ∧
    MmioLogExtends st.mmioLog st'.mmioLog ∧
    HasOrderedMmio st'.mmioLog sym'.2.2.2.2.1 ∧
    (∀ a ∈ sym'.2.2.2.2.2, ∃ v, HasMmioEvent st'.mmioLog (.write a v 32))

private theorem sramSym_alu_of_sym (env : MmioEnv 32)
    {fb pc pc' : BitVec 32} {sz : Nat} {r : FastRegs} {sram : FastSram}
    {em : List (MmioEvent 32)} {aw : List (BitVec 32)} {st : MmioState 32}
    {op : Operation} {rd : Reg} {sv : Option (BitVec 32)}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hSram : SramMapped st.mach.data.dmem)
    (hMatch : sramSymMatches (fb, pc, r, sram, em, aw) st)
    (hOrd : HasOrderedMmio st.mmioLog em)
    (hAny : ∀ a ∈ aw, ∃ v, HasMmioEvent st.mmioLog (.write a v 32))
    (hd : boot0FetchDecode pc = some (sz, ⟨op⟩))
    (hAlu : symExecAlu sz op { pc := pc, regs := fastRegsToSym r } =
      some { pc := pc', regs := (fastRegsToSym r).set rd sv }) :
    SramStepPost env (fb, pc, r, sram, em, aw) (fb, pc', fastRegsSet r rd sv, sram, em, aw) st := by
  have hAgSym : (fastRegsToSym r).agrees st.mach.data.regs := fun r' x hx => by
    rw [fastRegsToSym_get] at hx; exact hMatch.2.1 r' x hx
  have hStepSym : symExecStep { pc := pc, regs := fastRegsToSym r } =
      some { pc := pc', regs := (fastRegsToSym r).set rd sv } := by
    unfold symExecStep symExecOp; rw [hd]; dsimp only; rw [hAlu]
  rcases symExecStep_sound_full env (sym := { pc := pc, regs := fastRegsToSym r })
      hLayout (fun _ h => by cases h) ⟨hMatch.1, hAgSym, fun _ h => by cases h⟩ trivial hStepSym
    with ⟨_, st', hS, hL', hD', hCsr', hM', hExt', _⟩
  have hNonCsr : symStepIsNonCsr { pc := pc, regs := fastRegsToSym r } = true := by
    unfold symStepIsNonCsr; rw [hd]; dsimp only; rw [hAlu]; rfl
  refine ⟨rfl, st', hS, hL', hD'.symm ▸ hSram,
    by rw [hCsr' hNonCsr]; exact IrqCsrsEq.refl _,
    ⟨hM'.1, fastRegsAgrees_of_sym_set hM'.2.1, hD'.symm ▸ hMatch.2.2⟩,
    hExt', hasOrderedMmio_of_extends hExt' hOrd,
    fun a ha => by rcases hAny a ha with ⟨v, hv⟩; exact ⟨v, hasMmioEvent_of_extends hExt' hv⟩⟩

private theorem sramPost_reg_step {env : MmioEnv 32}
    {fb pc pc' : BitVec 32} {r : FastRegs} {sram : FastSram}
    {em : List (MmioEvent 32)} {aw : List (BitVec 32)} {st st' : MmioState 32}
    {rd : Reg} {v : BitVec 32} {sv : Option (BitVec 32)}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hSram : SramMapped st.mach.data.dmem)
    (hMatch : sramSymMatches (fb, pc, r, sram, em, aw) st)
    (hOrd : HasOrderedMmio st.mmioLog em)
    (hAny : ∀ a ∈ aw, ∃ v, HasMmioEvent st.mmioLog (.write a v 32))
    (hS : Boot0Step env st st') (hPc' : st'.mach.pc = pc64 pc')
    (hD' : st'.mach.data.dmem = st.mach.data.dmem)
    (hR' : st'.mach.data.regs = st.mach.data.regs.set rd v)
    (hC' : st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick })
    (hL' : st'.mmioLog = st.mmioLog) (hv : ∀ x, sv = some x → x = v) :
    SramStepPost env (fb, pc, r, sram, em, aw) (fb, pc', fastRegsSet r rd sv, sram, em, aw) st :=
  ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
    by rw [hC']; exact IrqCsrsEq.refl _,
    ⟨hPc', by rw [hR']; exact fastRegsSet_agrees hMatch.2.1 rd v sv hv, hD'.symm ▸ hMatch.2.2⟩,
    by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd, by rw [hL']; exact hAny⟩

private theorem sramSym_branch_sound (env : MmioEnv 32)
    {fb pc : BitVec 32} {sz : Nat} {r : FastRegs} {sram : FastSram}
    {em : List (MmioEvent 32)} {aw : List (BitVec 32)} {sym' : SramSymState} {st : MmioState 32}
    {op : Operation} {imm : Int64} {cond : Bool}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hSram : SramMapped st.mach.data.dmem)
    (hMatch : sramSymMatches (fb, pc, r, sram, em, aw) st)
    (hOrd : HasOrderedMmio st.mmioLog em)
    (hAny : ∀ a ∈ aw, ∃ v, HasMmioEvent st.mmioLog (.write a v 32))
    (hd : boot0FetchDecode pc = some (sz, ⟨op⟩))
    (hBr : match op with
      | .BEQ r1 r2 (.int64 i)  =>
        cond = (st.mach.data.regs.get r1 == st.mach.data.regs.get r2) ∧
        pc + imm.toBitVec.setWidth 32 = pc + i.toBitVec.setWidth 32
      | .BNE r1 r2 (.int64 i)  =>
        cond = (st.mach.data.regs.get r1 != st.mach.data.regs.get r2) ∧
        pc + imm.toBitVec.setWidth 32 = pc + i.toBitVec.setWidth 32
      | .BLTU r1 r2 (.int64 i) =>
        cond = (st.mach.data.regs.get r1).ult (st.mach.data.regs.get r2) ∧
        pc + imm.toBitVec.setWidth 32 = pc + i.toBitVec.setWidth 32
      | .BGEU r1 r2 (.int64 i) =>
        cond = !(st.mach.data.regs.get r1).ult (st.mach.data.regs.get r2) ∧
        pc + imm.toBitVec.setWidth 32 = pc + i.toBitVec.setWidth 32
      | _ => False)
    (hStep : sramSymBranch fb pc (pc + BitVec.ofNat 32 sz) r sram em aw imm cond = some sym') :
    SramStepPost env (fb, pc, r, sram, em, aw) sym' st := by
  unfold sramSymBranch at hStep
  cases cond with
  | true =>
    dsimp only at hStep
    cases hAl : Nat.beq ((pc + imm.toBitVec.setWidth 32).toNat % 2) 0 with
    | false => rw [hAl] at hStep; cases hStep
    | true =>
      rw [hAl] at hStep; injection hStep with hEq; subst hEq
      rcases boot0Step_branch_ex (env := env) hMatch.1 hd (cond := true)
          (tgt := pc + imm.toBitVec.setWidth 32) hBr (fun _ => Nat.eq_of_beq_eq_true hAl)
        with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
      exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
        by rw [hC']; exact IrqCsrsEq.refl _,
        ⟨hPc', by rw [hR']; exact hMatch.2.1, hD'.symm ▸ hMatch.2.2⟩,
        by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd, by rw [hL']; exact hAny⟩
  | false =>
    injection hStep with hEq; subst hEq
    rcases boot0Step_branch_ex (env := env) hMatch.1 hd (cond := false)
        (tgt := pc + imm.toBitVec.setWidth 32) hBr (fun h => by cases h)
      with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
    exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
      by rw [hC']; exact IrqCsrsEq.refl _,
      ⟨hPc', by rw [hR']; exact hMatch.2.1, hD'.symm ▸ hMatch.2.2⟩,
      by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd, by rw [hL']; exact hAny⟩

private theorem isAligned32_mod4 {a : BitVec 32} (h : isAligned .W32 a = true) :
    a.toNat % 4 = 0 := by
  unfold isAligned at h
  have hEq : a.extractLsb' 0 2 = 0#2 := beq_iff_eq.mp h
  have hTo := congrArg BitVec.toNat hEq
  rw [bv_extractLsb'_toNat, Nat.pow_zero, Nat.div_one] at hTo; exact hTo

private theorem sramSym_sw_sound (env : MmioEnv 32)
    {fb pc : BitVec 32} {sz : Nat} {r : FastRegs} {sram : FastSram}
    {em : List (MmioEvent 32)} {aw : List (BitVec 32)} {sym' : SramSymState} {st : MmioState 32}
    {rs2 : Reg} {dst : MemExpr}
    (hSpanBase : InSramSpan fb 1024)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hSram : SramMapped st.mach.data.dmem)
    (hMatch : sramSymMatches (fb, pc, r, sram, em, aw) st)
    (hOrd : HasOrderedMmio st.mmioLog em)
    (hAny : ∀ a ∈ aw, ∃ v, HasMmioEvent st.mmioLog (.write a v 32))
    (hd : boot0FetchDecode pc = some (sz, ⟨.SW rs2 dst⟩))
    (hStep : sramSymExecOp sz (.SW rs2 dst) (fb, pc, r, sram, em, aw) = some sym') :
    SramStepPost env (fb, pc, r, sram, em, aw) sym' st := by
  rcases dst with ⟨breg, off⟩; cases off with
  | int64 imm =>
    unfold sramSymExecOp at hStep; dsimp only at hStep
    cases hB : fastRegsGet r breg with
    | none => rw [hB] at hStep; cases hStep
    | some base =>
      rw [hB] at hStep; dsimp only at hStep
      let addr := base + imm.toBitVec.setWidth 32
      cases hAl : isAligned .W32 addr with
      | false => rw [hAl] at hStep; cases hStep
      | true =>
        rw [hAl] at hStep; dsimp only at hStep
        have hRsB := hMatch.2.1 breg base hB
        cases hApB : (boot0Aperture addr == .m0 || boot0Aperture addr == .m1) with
        | true =>
          rw [hApB] at hStep; injection hStep with hEq; subst hEq
          have hAp : boot0Aperture addr = .m0 ∨ boot0Aperture addr = .m1 := by
            rcases (Bool.or_eq_true _ _).mp hApB with h0 | h1
            · exact Or.inl (beq_iff_eq.mp h0)
            · exact Or.inr (beq_iff_eq.mp h1)
          rcases boot0Step_mmio_sw_ex (env := env) hLayout hMatch.1 hd (addr := addr)
              (val := st.mach.data.regs.get rs2) (by rw [hRsB]) rfl hAl hAp
            with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
          refine ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
            by rw [hC']; exact IrqCsrsEq.refl _,
            ⟨hPc', by rw [hR']; exact hMatch.2.1, hD'.symm ▸ hMatch.2.2⟩,
            ⟨[_], hL'⟩, ?_, ?_⟩
          · rw [hL']
            cases hRs2 : fastRegsGet r rs2 with
            | none => exact hasOrderedMmio_cons_head _ hOrd
            | some v =>
              rw [hMatch.2.1 rs2 v hRs2]
              exact hasOrderedMmio_snoc_new _ hOrd (MmioLogExtends.refl _)
          · intro a ha; rw [hL']
            change a ∈ (if aw.contains addr then aw else addr :: aw) at ha
            cases hc : aw.contains addr with
            | true =>
              simp only [hc, ↓reduceIte] at ha
              rcases hAny a ha with ⟨v, hv⟩; exact ⟨v, List.mem_cons_of_mem _ hv⟩
            | false =>
              simp only [hc, Bool.false_eq_true, ↓reduceIte] at ha
              rcases List.mem_cons.mp ha with rfl | hTail
              · exact ⟨st.mach.data.regs.get rs2, List.mem_cons_self ..⟩
              · rcases hAny a hTail with ⟨v, hv⟩; exact ⟨v, List.mem_cons_of_mem _ hv⟩
        | false =>
          rw [hApB] at hStep; dsimp only at hStep
          cases hWin : Nat.ble fb.toNat addr.toNat &&
              Nat.ble (addr.toNat + 4) (fb.toNat + 1024) with
          | false => rw [hWin] at hStep; cases hStep
          | true =>
            rw [hWin] at hStep; injection hStep with hEq; subst hEq
            simp only [Bool.and_eq_true, Nat.ble_eq] at hWin
            rcases sram_addr_eq_of_in_win hSpanBase hWin.1 hWin.2
              with ⟨hSpanAddr, hAddrEq, hOffBnd⟩
            rcases boot0Step_sram_sw_ex (env := env) hSram hMatch.1 hd (addr := addr)
                (val := st.mach.data.regs.get rs2) (by rw [hRsB]) rfl hAl hSpanAddr
              with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
            have hAgr' := fastSram_agrees_set_word32 hSpanBase hMatch.2.2 hOffBnd
              (st.mach.data.regs.get rs2) (fastRegsGet r rs2)
              (fun x hx => (hMatch.2.1 rs2 x hx).symm)
            rw [hAddrEq, ← hD'] at hAgr'
            exact ⟨rfl, st', hS, hD'.symm ▸ sram_storeInt_preserves_layout hLayout hSpanAddr _,
              hD'.symm ▸ sram_storeInt_preserves_sramMapped hSram addr 4 (by decide) _,
              by rw [hC']; exact IrqCsrsEq.refl _,
              ⟨hPc', by rw [hR']; exact hMatch.2.1, hAgr'⟩,
              by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd,
              by rw [hL']; exact hAny⟩
  | _ => cases hStep

private theorem sramSym_sb_sound (env : MmioEnv 32)
    {fb pc : BitVec 32} {sz : Nat} {r : FastRegs} {sram : FastSram}
    {em : List (MmioEvent 32)} {aw : List (BitVec 32)} {sym' : SramSymState} {st : MmioState 32}
    {rs2 : Reg} {dst : MemExpr}
    (hSpanBase : InSramSpan fb 1024)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hSram : SramMapped st.mach.data.dmem)
    (hMatch : sramSymMatches (fb, pc, r, sram, em, aw) st)
    (hOrd : HasOrderedMmio st.mmioLog em)
    (hAny : ∀ a ∈ aw, ∃ v, HasMmioEvent st.mmioLog (.write a v 32))
    (hd : boot0FetchDecode pc = some (sz, ⟨.SB rs2 dst⟩))
    (hStep : sramSymExecOp sz (.SB rs2 dst) (fb, pc, r, sram, em, aw) = some sym') :
    SramStepPost env (fb, pc, r, sram, em, aw) sym' st := by
  rcases dst with ⟨breg, off⟩; cases off with
  | int64 imm =>
    unfold sramSymExecOp at hStep; dsimp only at hStep
    cases hB : fastRegsGet r breg with
    | none => rw [hB] at hStep; cases hStep
    | some base =>
      rw [hB] at hStep; dsimp only at hStep
      let addr := base + imm.toBitVec.setWidth 32
      cases hWin : Nat.ble fb.toNat addr.toNat && Nat.ble (addr.toNat + 1) (fb.toNat + 1024) with
      | false => rw [hWin] at hStep; cases hStep
      | true =>
        rw [hWin] at hStep; injection hStep with hEq; subst hEq
        simp only [Bool.and_eq_true, Nat.ble_eq] at hWin
        rcases sram_addr_eq_of_in_win hSpanBase hWin.1 hWin.2 with ⟨hSpanAddr, hAddrEq, hOffBnd⟩
        rcases boot0Step_sram_sb_ex (env := env) hSram hMatch.1 hd (addr := addr)
            (val := st.mach.data.regs.get rs2) (by rw [hMatch.2.1 breg base hB]) rfl hSpanAddr
          with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
        have hAgr' := fastSram_agrees_set_byte hSpanBase hMatch.2.2 hOffBnd
          ((st.mach.data.regs.get rs2).setWidth 8)
          ((fastRegsGet r rs2).map (fun v => (v.setWidth 8).toNat.toUInt8))
          (fun b hb => by
            cases hRs2 : fastRegsGet r rs2 with
            | none => rw [hRs2] at hb; cases hb
            | some x =>
              rw [hRs2] at hb; simp only [Option.map_some, Option.some.injEq] at hb
              rw [← hb, ← hMatch.2.1 rs2 x hRs2])
        rw [hAddrEq, ← hD'] at hAgr'
        exact ⟨rfl, st', hS, hD'.symm ▸ sram_storeInt_preserves_layout hLayout hSpanAddr _,
          hD'.symm ▸ sram_storeInt_preserves_sramMapped hSram addr 1 (by decide) _,
          by rw [hC']; exact IrqCsrsEq.refl _,
          ⟨hPc', by rw [hR']; exact hMatch.2.1, hAgr'⟩,
          by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hOrd,
          by rw [hL']; exact hAny⟩
  | _ => cases hStep

private theorem sramSym_lw_sound (env : MmioEnv 32)
    {fb pc : BitVec 32} {sz : Nat} {r : FastRegs} {sram : FastSram}
    {em : List (MmioEvent 32)} {aw : List (BitVec 32)} {sym' : SramSymState} {st : MmioState 32}
    {rd : Reg} {src : MemExpr}
    (hSpanBase : InSramSpan fb 1024)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hSram : SramMapped st.mach.data.dmem)
    (hMatch : sramSymMatches (fb, pc, r, sram, em, aw) st)
    (hOrd : HasOrderedMmio st.mmioLog em)
    (hAny : ∀ a ∈ aw, ∃ v, HasMmioEvent st.mmioLog (.write a v 32))
    (hd : boot0FetchDecode pc = some (sz, ⟨.LW rd src⟩))
    (hStep : sramSymExecOp sz (.LW rd src) (fb, pc, r, sram, em, aw) = some sym') :
    SramStepPost env (fb, pc, r, sram, em, aw) sym' st := by
  rcases src with ⟨breg, off⟩; cases off with
  | int64 imm =>
    unfold sramSymExecOp at hStep; dsimp only at hStep
    cases hB : fastRegsGet r breg with
    | none => rw [hB] at hStep; cases hStep
    | some base =>
      rw [hB] at hStep; dsimp only at hStep
      let addr := base + imm.toBitVec.setWidth 32
      cases hAl : isAligned .W32 addr with
      | false => rw [hAl] at hStep; cases hStep
      | true =>
        rw [hAl] at hStep; dsimp only at hStep
        have hRsB := hMatch.2.1 breg base hB
        cases hApB : (boot0Aperture addr == .m0 || boot0Aperture addr == .m1) with
        | true =>
          rw [hApB] at hStep; injection hStep with hEq; subst hEq
          have hAp : boot0Aperture addr = .m0 ∨ boot0Aperture addr = .m1 := by
            rcases (Bool.or_eq_true _ _).mp hApB with h0 | h1
            · exact Or.inl (beq_iff_eq.mp h0)
            · exact Or.inr (beq_iff_eq.mp h1)
          rcases boot0Step_mmio_lw_ex (env := env) hLayout hMatch.1 hd (addr := addr)
              (by rw [hRsB]) hAl hAp
            with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
          exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
            by rw [hC']; exact IrqCsrsEq.refl _,
            ⟨hPc',
              by rw [hR']; exact fastRegsSet_agrees hMatch.2.1 rd _ none (fun _ h => by cases h),
              hD'.symm ▸ hMatch.2.2⟩,
            ⟨[_], hL'⟩, by rw [hL']; exact hasOrderedMmio_cons_head _ hOrd,
            fun a ha => by
              rw [hL']; rcases hAny a ha with ⟨v, hv⟩; exact ⟨v, List.mem_cons_of_mem _ hv⟩⟩
        | false =>
          rw [hApB] at hStep; dsimp only at hStep
          cases hRom : Nat.ble BOOT0_START.toNat addr.toNat &&
              Nat.ble (addr.toNat + 4) (BOOT0_START.toNat + bao1xBoot0Size) with
          | true =>
            rw [hRom] at hStep; injection hStep with hEq; subst hEq
            simp only [Bool.and_eq_true, Nat.ble_eq] at hRom
            rcases boot0Step_rom_lw_ex (env := env) hLayout hMatch.1 hd (addr := addr)
                (by rw [hRsB]) hAl hRom.1 hRom.2
              with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
            have hEven : (addr.toNat - BOOT0_START.toNat) % 2 = 0 := by
              have h4 := isAligned32_mod4 hAl
              have h2 : addr.toNat % 2 = 0 := by
                rw [← Nat.mod_mod_of_dvd addr.toNat (by decide : 2 ∣ 4), h4]
              have h1 := Nat.div_add_mod addr.toNat 2; rw [h2, Nat.add_zero] at h1
              have hb : BOOT0_START.toNat = 2 * (BOOT0_START.toNat / 2) := by decide
              have hsub : addr.toNat - BOOT0_START.toNat =
                  2 * (addr.toNat / 2 - BOOT0_START.toNat / 2) := by rw [Nat.mul_sub, h1, ← hb]
              rw [hsub, Nat.mul_mod_right]
            have hBnd : addr.toNat - BOOT0_START.toNat + 4 ≤ bao1xBoot0Size := by
              rw [← Nat.sub_add_comm hRom.1]
              exact Nat.sub_le_of_le_add (Nat.add_comm bao1xBoot0Size _ ▸ hRom.2)
            exact sramPost_reg_step hLayout hSram hMatch hOrd hAny hS hPc' hD' hR' hC' hL'
              (fun _ hx => (Option.some.inj hx).symm.trans (romU32Fast_eq hEven hBnd))
          | false =>
            rw [hRom] at hStep; dsimp only at hStep
            cases hWin : Nat.ble fb.toNat addr.toNat &&
                Nat.ble (addr.toNat + 4) (fb.toNat + 1024) with
            | false => rw [hWin] at hStep; cases hStep
            | true =>
              rw [hWin] at hStep; injection hStep with hEq; subst hEq
              simp only [Bool.and_eq_true, Nat.ble_eq] at hWin
              rcases sram_addr_eq_of_in_win hSpanBase hWin.1 hWin.2
                with ⟨hSpanAddr, hAddrEq, hOffBnd⟩
              rcases sram_loadInt_isSome hSram hSpanAddr with ⟨raw, hRaw⟩
              rcases boot0Step_mem_lw_ex (env := env) hMatch.1 hd (addr := addr) (raw := raw)
                  (by rw [hRsB]) hAl hRaw
                with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
              exact sramPost_reg_step hLayout hSram hMatch hOrd hAny hS hPc' hD' hR' hC' hL'
                (fun x hx => by
                  rcases fastSram_getWord32_sound hMatch.2.2 hOffBnd hx with ⟨raw', hRaw', hEqX⟩
                  rw [hAddrEq, hRaw] at hRaw'
                  injection hRaw' with hRR; rw [← hEqX, hRR])
  | _ => cases hStep

private theorem sramSym_lbu_sound (env : MmioEnv 32)
    {fb pc : BitVec 32} {sz : Nat} {r : FastRegs} {sram : FastSram}
    {em : List (MmioEvent 32)} {aw : List (BitVec 32)} {sym' : SramSymState} {st : MmioState 32}
    {rd : Reg} {src : MemExpr}
    (hSpanBase : InSramSpan fb 1024)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hSram : SramMapped st.mach.data.dmem)
    (hMatch : sramSymMatches (fb, pc, r, sram, em, aw) st)
    (hOrd : HasOrderedMmio st.mmioLog em)
    (hAny : ∀ a ∈ aw, ∃ v, HasMmioEvent st.mmioLog (.write a v 32))
    (hd : boot0FetchDecode pc = some (sz, ⟨.LBU rd src⟩))
    (hStep : sramSymExecOp sz (.LBU rd src) (fb, pc, r, sram, em, aw) = some sym') :
    SramStepPost env (fb, pc, r, sram, em, aw) sym' st := by
  rcases src with ⟨breg, off⟩; cases off with
  | int64 imm =>
    unfold sramSymExecOp at hStep; dsimp only at hStep
    cases hB : fastRegsGet r breg with
    | none => rw [hB] at hStep; cases hStep
    | some base =>
      rw [hB] at hStep; dsimp only at hStep
      let addr := base + imm.toBitVec.setWidth 32
      have hRsB := hMatch.2.1 breg base hB
      cases hRom : Nat.ble BOOT0_START.toNat addr.toNat &&
          Nat.blt addr.toNat (BOOT0_START.toNat + bao1xBoot0Size) with
      | true =>
        rw [hRom] at hStep; injection hStep with hEq; subst hEq
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hRom
        have hOffLt : addr.toNat - BOOT0_START.toNat < bao1xBoot0Size :=
          Nat.sub_lt_left_of_lt_add hRom.1 (Nat.add_comm BOOT0_START.toNat _ ▸ hRom.2)
        have hAddrEq : BOOT0_START + BitVec.ofNat 32 (addr.toNat - BOOT0_START.toNat) = addr := by
          apply BitVec.eq_of_toNat_eq
          have hNW : BOOT0_START.toNat + (addr.toNat - BOOT0_START.toNat) < 2 ^ 32 := by
            rw [Nat.add_sub_of_le hRom.1]; exact addr.isLt
          rw [bv32_add_ofNat_toNat hNW, Nat.add_sub_of_le hRom.1]
        have hLd0 := hLayout.2.1 (addr.toNat - BOOT0_START.toNat) hOffLt
        rw [hAddrEq] at hLd0
        rcases boot0Step_mem_lbu_ex (env := env) hMatch.1 hd (addr := addr) (by rw [hRsB]) hLd0
          with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
        exact sramPost_reg_step hLayout hSram hMatch hOrd hAny hS hPc' hD' hR' hC' hL'
          (fun _ hx => by
            have h1 := (Option.some.inj hx).symm
            rw [romByteFast_eq hOffLt] at h1; exact h1)
      | false =>
        rw [hRom] at hStep; dsimp only at hStep
        cases hWin : Nat.ble fb.toNat addr.toNat &&
            Nat.ble (addr.toNat + 1) (fb.toNat + 1024) with
        | false => rw [hWin] at hStep; cases hStep
        | true =>
          rw [hWin] at hStep; injection hStep with hEq; subst hEq
          simp only [Bool.and_eq_true, Nat.ble_eq] at hWin
          rcases sram_addr_eq_of_in_win hSpanBase hWin.1 hWin.2 with ⟨hSpanAddr, hAddrEq, hOffBnd⟩
          rcases hSram addr hSpanAddr.1
              (Nat.lt_of_lt_of_le (Nat.lt_succ_self addr.toNat) hSpanAddr.2)
            with ⟨b, hb⟩
          have hLb : Mem.loadBytes st.mach.data.dmem addr 1 = some [b] := by
            rw [LeanQbe.T.mem_loadBytes_def]
            simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, hb,
              List.mapM_cons, id_eq, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
              Option.bind_some]
          have hLd : Mem.loadInt st.mach.data.dmem addr 1 = some (b.toNat : Int) := by
            rw [LeanQbe.T.mem_loadInt_def, hLb]; simp [Int.ofBytes]
          rcases boot0Step_mem_lbu_ex (env := env) hMatch.1 hd (addr := addr) (by rw [hRsB]) hLd
            with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
          exact sramPost_reg_step hLayout hSram hMatch hOrd hAny hS hPc' hD' hR' hC' hL'
            (fun x hx => by
              cases hg : sram.get 5 (addr.toNat - fb.toNat) with
              | none => rw [hg] at hx; cases hx
              | some b' =>
                rw [hg] at hx; simp only [Option.map_some, Option.some.injEq] at hx
                have hb' := hMatch.2.2 (addr.toNat - fb.toNat) b' hOffBnd hg
                rw [hAddrEq, hb] at hb'; injection hb' with hbb; rw [← hx, hbb])
  | _ => cases hStep

private theorem sramSymStep_sound (env : MmioEnv 32) {cache : DecodeCache}
    (hCache : CacheOk cache) {sym sym' : SramSymState} {st : MmioState 32}
    (hSpanBase : InSramSpan sym.1 1024)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hSram : SramMapped st.mach.data.dmem)
    (hMatch : sramSymMatches sym st)
    (hOrd : HasOrderedMmio st.mmioLog sym.2.2.2.2.1)
    (hAny : ∀ a ∈ sym.2.2.2.2.2, ∃ v, HasMmioEvent st.mmioLog (.write a v 32))
    (hStep : sramSymStep cache sym = some sym') :
    SramStepPost env sym sym' st := by
  rcases sym with ⟨fb, pc, r, sram, em, aw⟩
  unfold sramSymStep at hStep
  cases hf : cacheFetch cache pc with
  | none => rw [hf] at hStep; cases hStep
  | some pair =>
    rcases pair with ⟨sz, ⟨op⟩⟩
    rw [hf] at hStep
    have hd : boot0FetchDecode pc = some (sz, ⟨op⟩) := cacheFetch_sound hCache hf
    unfold sramSymExecOp at hStep
    cases op with
    | LUI rd imm =>
      cases imm with
      | int64 i =>
        injection hStep with hEq; subst hEq
        exact sramSym_alu_of_sym env hLayout hSram hMatch hOrd hAny hd rfl
      | _ => cases hStep
    | AUIPC rd imm =>
      cases imm with
      | int64 i =>
        injection hStep with hEq; subst hEq
        exact sramSym_alu_of_sym env hLayout hSram hMatch hOrd hAny hd rfl
      | _ => cases hStep
    | JAL rd target =>
      cases target with
      | int64 imm =>
        dsimp only at hStep
        cases hAl : Nat.beq ((pc + imm.toBitVec.setWidth 32).toNat % 2) 0 with
        | false => rw [hAl] at hStep; cases hStep
        | true =>
          rw [hAl] at hStep; injection hStep with hEq; subst hEq
          exact sramSym_alu_of_sym env hLayout hSram hMatch hOrd hAny hd
            (by unfold symExecAlu; simp only [Nat.eq_of_beq_eq_true hAl, ↓reduceIte])
      | _ => cases hStep
    | JALR rd rs1 off =>
      cases off with
      | int64 imm =>
        dsimp only at hStep
        cases hB : fastRegsGet r rs1 with
        | none => rw [hB] at hStep; cases hStep
        | some base =>
          rw [hB] at hStep; dsimp only at hStep
          cases hAl : Nat.beq (((base + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 2) 0 with
          | false => rw [hAl] at hStep; cases hStep
          | true =>
            rw [hAl] at hStep; injection hStep with hEq; subst hEq
            exact sramSym_alu_of_sym env hLayout hSram hMatch hOrd hAny hd
              (by unfold symExecAlu; simp only [fastRegsToSym_get, hB,
                    Nat.eq_of_beq_eq_true hAl, ↓reduceIte])
      | _ => cases hStep
    | BEQ r1 r2 target =>
      cases target with
      | int64 imm =>
        dsimp only at hStep
        cases h1 : fastRegsGet r r1 with
        | none => rw [h1] at hStep; cases hStep
        | some a =>
          cases h2 : fastRegsGet r r2 with
          | none => rw [h1, h2] at hStep; cases hStep
          | some b =>
            rw [h1, h2] at hStep
            exact sramSym_branch_sound env hLayout hSram hMatch hOrd hAny hd
              ⟨by rw [hMatch.2.1 r1 a h1, hMatch.2.1 r2 b h2], rfl⟩ hStep
      | _ => cases hStep
    | BNE r1 r2 target =>
      cases target with
      | int64 imm =>
        dsimp only at hStep
        cases h1 : fastRegsGet r r1 with
        | none => rw [h1] at hStep; cases hStep
        | some a =>
          cases h2 : fastRegsGet r r2 with
          | none => rw [h1, h2] at hStep; cases hStep
          | some b =>
            rw [h1, h2] at hStep
            exact sramSym_branch_sound env hLayout hSram hMatch hOrd hAny hd
              ⟨by rw [hMatch.2.1 r1 a h1, hMatch.2.1 r2 b h2], rfl⟩ hStep
      | _ => cases hStep
    | BLTU r1 r2 target =>
      cases target with
      | int64 imm =>
        dsimp only at hStep
        cases h1 : fastRegsGet r r1 with
        | none => rw [h1] at hStep; cases hStep
        | some a =>
          cases h2 : fastRegsGet r r2 with
          | none => rw [h1, h2] at hStep; cases hStep
          | some b =>
            rw [h1, h2] at hStep
            exact sramSym_branch_sound env hLayout hSram hMatch hOrd hAny hd
              ⟨by rw [hMatch.2.1 r1 a h1, hMatch.2.1 r2 b h2], rfl⟩ hStep
      | _ => cases hStep
    | BGEU r1 r2 target =>
      cases target with
      | int64 imm =>
        dsimp only at hStep
        cases h1 : fastRegsGet r r1 with
        | none => rw [h1] at hStep; cases hStep
        | some a =>
          cases h2 : fastRegsGet r r2 with
          | none => rw [h1, h2] at hStep; cases hStep
          | some b =>
            rw [h1, h2] at hStep
            exact sramSym_branch_sound env hLayout hSram hMatch hOrd hAny hd
              ⟨by rw [hMatch.2.1 r1 a h1, hMatch.2.1 r2 b h2], rfl⟩ hStep
      | _ => cases hStep
    | ADDI rd rs1 imm =>
      cases imm with
      | int64 i =>
        injection hStep with hEq; subst hEq
        exact sramSym_alu_of_sym env hLayout hSram hMatch hOrd hAny hd
          (by unfold symExecAlu; dsimp only; rw [fastRegsToSym_get])
      | _ => cases hStep
    | XORI rd rs1 imm =>
      cases imm with
      | int64 i =>
        injection hStep with hEq; subst hEq
        exact sramSym_alu_of_sym env hLayout hSram hMatch hOrd hAny hd
          (by unfold symExecAlu; dsimp only; rw [fastRegsToSym_get])
      | _ => cases hStep
    | ORI rd rs1 imm =>
      cases imm with
      | int64 i =>
        injection hStep with hEq; subst hEq
        exact sramSym_alu_of_sym env hLayout hSram hMatch hOrd hAny hd
          (by unfold symExecAlu; dsimp only; rw [fastRegsToSym_get])
      | _ => cases hStep
    | ANDI rd rs1 imm =>
      cases imm with
      | int64 i =>
        injection hStep with hEq; subst hEq
        exact sramSym_alu_of_sym env hLayout hSram hMatch hOrd hAny hd
          (by unfold symExecAlu; dsimp only; rw [fastRegsToSym_get])
      | _ => cases hStep
    | SLLI rd rs1 sh =>
      dsimp only at hStep
      cases hSh : Nat.blt sh 32 with
      | false => rw [hSh] at hStep; cases hStep
      | true =>
        rw [hSh] at hStep; injection hStep with hEq; subst hEq
        exact sramSym_alu_of_sym env hLayout hSram hMatch hOrd hAny hd
          (by unfold symExecAlu; simp only [fastRegsToSym_get, Nat.blt_eq.mp hSh, ↓reduceIte])
    | ADD rd rs1 rs2 =>
      injection hStep with hEq; subst hEq
      exact sramSym_alu_of_sym env hLayout hSram hMatch hOrd hAny hd
        (by unfold symExecAlu; dsimp only; rw [fastRegsToSym_get, fastRegsToSym_get])
    | SUB rd rs1 rs2 =>
      injection hStep with hEq; subst hEq
      exact sramSym_alu_of_sym env hLayout hSram hMatch hOrd hAny hd
        (by unfold symExecAlu; dsimp only; rw [fastRegsToSym_get, fastRegsToSym_get])
    | SLL rd rs1 rs2 =>
      injection hStep with hEq; subst hEq
      exact sramSym_alu_of_sym env hLayout hSram hMatch hOrd hAny hd
        (by unfold symExecAlu; dsimp only; rw [fastRegsToSym_get, fastRegsToSym_get])
    | OR rd rs1 rs2 =>
      injection hStep with hEq; subst hEq
      exact sramSym_alu_of_sym env hLayout hSram hMatch hOrd hAny hd
        (by unfold symExecAlu; dsimp only; rw [fastRegsToSym_get, fastRegsToSym_get])
    | AND rd rs1 rs2 =>
      injection hStep with hEq; subst hEq
      exact sramSym_alu_of_sym env hLayout hSram hMatch hOrd hAny hd
        (by unfold symExecAlu; dsimp only; rw [fastRegsToSym_get, fastRegsToSym_get])
    | SW _ _ =>
      exact sramSym_sw_sound env hSpanBase hLayout hSram hMatch hOrd hAny hd hStep
    | SB _ _ =>
      exact sramSym_sb_sound env hSpanBase hLayout hSram hMatch hOrd hAny hd hStep
    | LW _ _ =>
      exact sramSym_lw_sound env hSpanBase hLayout hSram hMatch hOrd hAny hd hStep
    | LBU _ _ =>
      exact sramSym_lbu_sound env hSpanBase hLayout hSram hMatch hOrd hAny hd hStep
    | _ => cases hStep

private theorem sramSymSteps_sound (env : MmioEnv 32) {cache : DecodeCache}
    (hCache : CacheOk cache) :
    ∀ (n : Nat) {sym sym' : SramSymState} {st : MmioState 32},
      InSramSpan sym.1 1024 →
      Bao1xMmioMemLayout st.mach.data.dmem → SramMapped st.mach.data.dmem →
      sramSymMatches sym st →
      HasOrderedMmio st.mmioLog sym.2.2.2.2.1 →
      (∀ a ∈ sym.2.2.2.2.2, ∃ v, HasMmioEvent st.mmioLog (.write a v 32)) →
      sramSymSteps cache n sym = some sym' →
      sym'.1 = sym.1 ∧
      ∃ st', Boot0Steps env n st st' ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        SramMapped st'.mach.data.dmem ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        sramSymMatches sym' st' ∧
        MmioLogExtends st.mmioLog st'.mmioLog ∧
        HasOrderedMmio st'.mmioLog sym'.2.2.2.2.1 ∧
        (∀ a ∈ sym'.2.2.2.2.2, ∃ v, HasMmioEvent st'.mmioLog (.write a v 32))
  | 0, _, _, st, _, hLayout, hSram, hMatch, hOrd, hAny, hSteps => by
    injection hSteps with hEq; subst hEq
    exact ⟨rfl, st, .refl (cfg := bao1xCfg) st, hLayout, hSram, IrqCsrsEq.refl _, hMatch,
      MmioLogExtends.refl _, hOrd, hAny⟩
  | n + 1, sym, sym', st, hSpan, hLayout, hSram, hMatch, hOrd, hAny, hSteps => by
    change (match sramSymStep cache sym with
      | none => none | some sym1 => sramSymSteps cache n sym1) = some sym' at hSteps
    cases h1 : sramSymStep cache sym with
    | none => rw [h1] at hSteps; cases hSteps
    | some sym1 =>
      rw [h1] at hSteps
      rcases sramSymStep_sound env hCache hSpan hLayout hSram hMatch hOrd hAny h1
        with ⟨hFb1, st1, hS1, hL1, hSr1, hIrq1, hM1, hExt1, hOrd1, hAny1⟩
      rcases sramSymSteps_sound env hCache n (hFb1.symm ▸ hSpan) hL1 hSr1 hM1 hOrd1 hAny1 hSteps
        with ⟨hFb2, st2, hS2, hL2, hSr2, hIrq2, hM2, hExt2, hOrd2, hAny2⟩
      exact ⟨hFb2.trans hFb1, st2, .step hS1 hS2, hL2, hSr2, hIrq1.trans hIrq2, hM2,
        hExt1.trans hExt2, hOrd2, hAny2⟩

/-! ## 5. Strict Divide-and-Conquer Runner & Theorem 4 (`bao1xBoot0_coreUser_set_init`) -/

private def sramSymForceAw (fb pc : BitVec 32) (r : FastRegs) (sram : FastSram)
    (em : List (MmioEvent 32)) : List (BitVec 32) → SramSymState
  | [] => (fb, pc, r, sram, em, [])
  | a :: as => (fb, pc, r, sram, em, a :: as)

private def sramSymForceEm (fb pc : BitVec 32) (r : FastRegs) (sram : FastSram)
    (aw : List (BitVec 32)) : List (MmioEvent 32) → SramSymState
  | [] => sramSymForceAw fb pc r sram [] aw
  | e :: es => sramSymForceAw fb pc r sram (e :: es) aw

private def sramSymForceSram (fb pc : BitVec 32) (r : FastRegs)
    (em : List (MmioEvent 32)) (aw : List (BitVec 32)) : FastSram → SramSymState
  | .leaf v => sramSymForceEm fb pc r (.leaf v) aw em
  | .node a b c d => sramSymForceEm fb pc r (.node a b c d) aw em

private def sramSymForceMk (fb pc : BitVec 32) (em : List (MmioEvent 32)) (aw : List (BitVec 32))
    (r : FastRegs) (sram : FastSram) : SramSymState :=
  match r with
  | .leaf v => sramSymForceSram fb pc (.leaf v) em aw sram
  | .node a b c d => sramSymForceSram fb pc (.node a b c d) em aw sram

private theorem sramSymForceMk_eq (fb pc : BitVec 32) (em : List (MmioEvent 32))
    (aw : List (BitVec 32)) (r : FastRegs) (sram : FastSram) :
    sramSymForceMk fb pc em aw r sram = (fb, pc, r, sram, em, aw) := by
  cases r <;> cases sram <;> cases em <;> cases aw <;> rfl

private def sramSymStepStrict (cache : DecodeCache) : SramSymState → Option SramSymState
  | (fb, pc, r, sram, em, aw) =>
    match sramSymStep cache (fb, pc, r, sram, em, aw) with
    | none => none
    | some (fb', pc', r', sram', em', aw') =>
      forceBv32 pc' fun pc'' => some (sramSymForceMk fb' pc'' em' aw' r' sram')

private theorem sramSymStepStrict_eq (cache : DecodeCache) (s : SramSymState) :
    sramSymStepStrict cache s = sramSymStep cache s := by
  rcases s with ⟨fb, pc, r, sram, em, aw⟩
  unfold sramSymStepStrict; dsimp only
  cases h : sramSymStep cache (fb, pc, r, sram, em, aw) with
  | none => rfl
  | some s' =>
    rcases s' with ⟨fb', pc', r', sram', em', aw'⟩
    dsimp only; rw [forceBv32_eq, sramSymForceMk_eq]

private def sramSymStepsFast (cache : DecodeCache) :
    Nat → Nat → SramSymState → Option SramSymState
  | 0, n, sym     => if n == 0 then some sym else none
  | f + 1, n, sym =>
    if n == 0 then some sym
    else if n == 1 then sramSymStepStrict cache sym
    else
      let half := n / 2
      match sramSymStepsFast cache f half sym with
      | none      => none
      | some sym1 => sramSymStepsFast cache f (n - half) sym1

private theorem sramSymStepsFast_sound (env : MmioEnv 32) {cache : DecodeCache}
    (hCache : CacheOk cache) :
    ∀ (fuel n : Nat) {sym sym' : SramSymState} {st : MmioState 32},
      InSramSpan sym.1 1024 →
      Bao1xMmioMemLayout st.mach.data.dmem → SramMapped st.mach.data.dmem →
      sramSymMatches sym st →
      HasOrderedMmio st.mmioLog sym.2.2.2.2.1 →
      (∀ a ∈ sym.2.2.2.2.2, ∃ v, HasMmioEvent st.mmioLog (.write a v 32)) →
      sramSymStepsFast cache fuel n sym = some sym' →
      sym'.1 = sym.1 ∧
      ∃ st', Boot0Steps env n st st' ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        SramMapped st'.mach.data.dmem ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        sramSymMatches sym' st' ∧
        MmioLogExtends st.mmioLog st'.mmioLog ∧
        HasOrderedMmio st'.mmioLog sym'.2.2.2.2.1 ∧
        (∀ a ∈ sym'.2.2.2.2.2, ∃ v, HasMmioEvent st'.mmioLog (.write a v 32))
  | 0, n, sym, sym', st, _, hLayout, hSram, hMatch, hOrd, hAny, hSteps => by
    unfold sramSymStepsFast at hSteps
    by_cases h0 : (n == 0) = true
    · have hn0 : n = 0 := beq_iff_eq.mp h0; subst hn0
      simp only [h0, ↓reduceIte, Option.some.injEq] at hSteps; subst hSteps
      exact ⟨rfl, st, .refl (cfg := bao1xCfg) st, hLayout, hSram, IrqCsrsEq.refl _, hMatch,
        MmioLogExtends.refl _, hOrd, hAny⟩
    · simp only [h0] at hSteps; cases hSteps
  | f + 1, n, sym, sym', st, hSpan, hLayout, hSram, hMatch, hOrd, hAny, hSteps => by
    unfold sramSymStepsFast at hSteps
    by_cases h0 : (n == 0) = true
    · have hn0 : n = 0 := beq_iff_eq.mp h0; subst hn0
      simp only [h0, ↓reduceIte, Option.some.injEq] at hSteps; subst hSteps
      exact ⟨rfl, st, .refl (cfg := bao1xCfg) st, hLayout, hSram, IrqCsrsEq.refl _, hMatch,
        MmioLogExtends.refl _, hOrd, hAny⟩
    · simp only [h0] at hSteps
      by_cases h1 : (n == 1) = true
      · have hn1 : n = 1 := beq_iff_eq.mp h1; subst hn1
        simp only [h1, ↓reduceIte, sramSymStepStrict_eq] at hSteps
        rcases sramSymStep_sound env hCache hSpan hLayout hSram hMatch hOrd hAny hSteps
          with ⟨hFb1, st1, hS1, hL1, hSr1, hIrq1, hM1, hExt1, hOrd1, hAny1⟩
        exact ⟨hFb1, st1, .step hS1 (.refl (cfg := bao1xCfg) st1), hL1, hSr1, hIrq1, hM1, hExt1,
          hOrd1, hAny1⟩
      · simp only [h1] at hSteps
        cases hL : sramSymStepsFast cache f (n / 2) sym with
        | none => rw [hL] at hSteps; cases hSteps
        | some sym1 =>
          rw [hL] at hSteps
          rcases sramSymStepsFast_sound env hCache f (n / 2) hSpan hLayout hSram hMatch hOrd hAny hL
            with ⟨hFb1, st1, hS1, hL1, hSr1, hIrq1, hM1, hExt1, hOrd1, hAny1⟩
          rcases sramSymStepsFast_sound env hCache f (n - n / 2) (hFb1.symm ▸ hSpan) hL1 hSr1 hM1
              hOrd1 hAny1 hSteps
            with ⟨hFb2, st2, hS2, hL2, hSr2, hIrq2, hM2, hExt2, hOrd2, hAny2⟩
          have hSum : n / 2 + (n - n / 2) = n := Nat.add_sub_of_le (Nat.div_le_self n 2)
          exact ⟨hFb2.trans hFb1, st2, hSum ▸ boot0Steps_trans hS1 hS2, hL2, hSr2,
            hIrq1.trans hIrq2, hM2, hExt1.trans hExt2, hOrd2, hAny2⟩

private def COREUSER_FRAME_BASE : BitVec 32 := 0x611f_f660#32

private def coreUserStartSym : SramSymState :=
  (COREUSER_FRAME_BASE, 0x6000_2c08#32, fastRegsSet fastRegsEmpty .sp (some 0x611f_f9cc#32),
   fastSramEmpty, [], [])

private def coreUserCache : DecodeCache :=
  buildRangeLoop 4 0x8160 (buildRangeLoop 5 0x13e68 (buildRangeLoop 1 0x13df4 (.leaf none)))

private def coreUserBodyObs (s : SramSymState) :=
  (s.2.1, fastRegsGet s.2.2.1 .t0, fastRegsGet s.2.2.1 .sp,
   s.2.2.2.1.get 5 872, s.2.2.2.1.get 5 873, s.2.2.2.1.get 5 874, s.2.2.2.1.get 5 875,
   s.2.2.2.2.1, s.2.2.2.2.2.contains (HW_COREUSER_BASE + 0x08#32),
   s.2.2.2.2.2.contains (HW_COREUSER_BASE + 0x0c#32))

private theorem coreUser_body_exec :
    withRoot coreUserCache
      (fun c => (sramSymStepsFast c 12 1304 coreUserStartSym).map coreUserBodyObs) =
      some (0x6000_81da#32, some HW_COREUSER_BASE, some 0x611f_f67c#32,
            some (0x18 : UInt8), some (0x2c : UInt8), some (0x00 : UInt8), some (0x60 : UInt8),
            [MmioEvent.write (HW_COREUSER_BASE + 0x10#32) 0#32 32], true, true) := rfl

private theorem coreUser_ctrl_dec :
    boot0FetchDecode 0x6000_81da#32 = some (4, ⟨.LW .a0 { base := .t0, offset := .int64 0 }⟩) ∧
    boot0FetchDecode 0x6000_81de#32 = some (4, ⟨.ORI .a0 .a0 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6000_81e2#32 = some (4, ⟨.SW .a0 { base := .t0, offset := .int64 0 }⟩) :=
  ⟨fetchNatB_sound rfl, fetchNatB_sound rfl, fetchNatB_sound rfl⟩

private def coreUserEpIn : SramSymState :=
  (COREUSER_FRAME_BASE, 0x6000_81e6#32, fastRegsSet fastRegsEmpty .sp (some 0x611f_f67c#32),
   fastSramSetWord32 fastSramEmpty 872 (some 0x6000_2c18#32), [], [])

private theorem coreUser_epilogue_exec :
    (sramSymSteps (.leaf none) 7 coreUserEpIn).map
      (fun s => (s.2.1, fastRegsGet s.2.2.1 .sp, s.2.2.2.2.1)) =
      some (0x6000_2c18#32, some 0x611f_f9cc#32, []) := rfl

private theorem coreUser_sramRa4 {sram : FastSram} {dmem : Mem 32}
    (hAgr1 : fastSramAgrees COREUSER_FRAME_BASE sram dmem)
    (hb0 : sram.get 5 872 = some 0x18) (hb1 : sram.get 5 873 = some 0x2c)
    (hb2 : sram.get 5 874 = some 0x00) (hb3 : sram.get 5 875 = some 0x60) :
    fastSramAgrees COREUSER_FRAME_BASE
      (fastSramSetWord32 fastSramEmpty 872 (some 0x6000_2c18#32)) dmem := by
  intro off b hoff hg
  change (fastSramSetBytes fastSramEmpty 872 [some 0x18, some 0x2c, some 0x00, some 0x60]).get 5
    off = some b at hg
  by_cases hIn : 872 ≤ off ∧ off < 872 + 4
  · have hSubLt : off - 872 < 4 :=
      Nat.sub_lt_left_of_lt_add hIn.1 (Nat.add_comm 872 4 ▸ hIn.2)
    rw [fastSramSetBytes_get_in [some 0x18, some 0x2c, some 0x00, some 0x60] fastSramEmpty 872
      off (by decide) hIn.1 hIn.2] at hg
    rcases nat_lt4_cases hSubLt with h0 | h1 | h2 | h3
    · have hOff : off = 872 := by rw [← Nat.add_sub_of_le hIn.1, h0, Nat.add_zero]
      subst hOff; simp only [h0, List.getElem_cons_zero] at hg
      rw [← Option.some.inj hg]; exact hAgr1 872 0x18 (by decide) hb0
    · have hOff : off = 873 := by rw [← Nat.add_sub_of_le hIn.1, h1]
      subst hOff; simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero] at hg
      rw [← Option.some.inj hg]; exact hAgr1 873 0x2c (by decide) hb1
    · have hOff : off = 874 := by rw [← Nat.add_sub_of_le hIn.1, h2]
      subst hOff; simp only [h2, List.getElem_cons_succ, List.getElem_cons_zero] at hg
      rw [← Option.some.inj hg]; exact hAgr1 874 0x00 (by decide) hb2
    · have hOff : off = 875 := by rw [← Nat.add_sub_of_le hIn.1, h3]
      subst hOff; simp only [h3, List.getElem_cons_succ, List.getElem_cons_zero] at hg
      rw [← Option.some.inj hg]; exact hAgr1 875 0x60 (by decide) hb3
  · have hOut : off < 872 ∨ 872 + 4 ≤ off := by
      by_cases h1 : off < 872
      · exact Or.inl h1
      · exact Or.inr (Nat.le_of_not_lt fun h2 => hIn ⟨Nat.le_of_not_lt h1, h2⟩)
    rw [fastSramSetBytes_get_out [some 0x18, some 0x2c, some 0x00, some 0x60] fastSramEmpty 872
      off (by decide) hoff hOut] at hg
    cases hg

/-- **Theorem 4 (`bao1xBoot0_coreUser_set_init`, `<= std3`):**
Directly on `bao1x-boot0.img` under `Boot0Steps`:
Starting at `0x6000_2c08` with `sp = 0x611f_f9cc` (exact postcondition of Theorem 3!), constructs
`Coreuser::new()` on stack (`HW_COREUSER_BASE = 0xE000_2000`), calls and executes ALL `1314`
machine instructions of `Coreuser::set()` (`0x6000_7f3e..0x6000_81fe`, including all 9 `memcpy`
calls and the 8-entry ASID LUT loop), enables `CONTROL.ENABLE` (bit 0 = `1`), and returns cleanly
to `0x6000_2c18` with `sp = 0x611f_f9cc`, preserving `Bao1xMmioMemLayout`, `SramMapped`, and
`IrqCsrsEq`, while establishing **`CoreUserBoot0Init st'.mmioLog`** for EVERY `env : MmioEnv 32`! -/
public theorem bao1xBoot0_coreUser_set_init (env : MmioEnv 32) (st0 : MmioState 32)
    (hPc0 : st0.mach.pc = pc64 0x6000_2c08#32)
    (hSp0 : st0.mach.data.regs.get .sp = 0x611f_f9cc#32)
    (hLayout : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hSram : SramMapped st0.mach.data.dmem) :
    ∃ st', Boot0Steps env 1314 st0 st' ∧
      st'.mach.pc = pc64 0x6000_2c18#32 ∧
      st'.mach.data.regs.get .sp = 0x611f_f9cc#32 ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      SramMapped st'.mach.data.dmem ∧
      IrqCsrsEq st0.mach.data.csrs st'.mach.data.csrs ∧
      MmioLogExtends st0.mmioLog st'.mmioLog ∧
      CoreUserBoot0Init st'.mmioLog := by
  have hSpanFrame : InSramSpan COREUSER_FRAME_BASE 1024 := by
    unfold InSramSpan COREUSER_FRAME_BASE; decide
  have hEmptyCache : CacheOk (.leaf none) := fun _ _ _ _ h => by cases h
  have hCacheOk : CacheOk coreUserCache :=
    buildRangeLoop_ok 4 0x8160 _
      (buildRangeLoop_ok 5 0x13e68 _ (buildRangeLoop_ok 1 0x13df4 _ hEmptyCache))
  have hBodyExec : (sramSymStepsFast coreUserCache 12 1304 coreUserStartSym).map coreUserBodyObs =
      some (0x6000_81da#32, some HW_COREUSER_BASE, some 0x611f_f67c#32,
            some (0x18 : UInt8), some (0x2c : UInt8), some (0x00 : UInt8), some (0x60 : UInt8),
            [MmioEvent.write (HW_COREUSER_BASE + 0x10#32) 0#32 32], true, true) := by
    rw [← withRoot_eq coreUserCache
      (fun c => (sramSymStepsFast c 12 1304 coreUserStartSym).map coreUserBodyObs)]
    exact coreUser_body_exec
  have hM0 : sramSymMatches coreUserStartSym st0 :=
    ⟨hPc0, fastRegsSet_agrees_same .sp _ (fastRegsEmpty_agrees _) hSp0, fastSramEmpty_agrees _ _⟩
  cases hExec : sramSymStepsFast coreUserCache 12 1304 coreUserStartSym with
  | none => rw [hExec] at hBodyExec; cases hBodyExec
  | some sym1 =>
    rw [hExec] at hBodyExec
    have hObs := Option.some.inj hBodyExec
    rcases sramSymStepsFast_sound env hCacheOk 12 1304 (sym := coreUserStartSym) hSpanFrame hLayout
        hSram hM0 trivial (fun _ h => by cases h) hExec
      with ⟨hFb1, st1, hSteps1, hL1, hSr1, hIrq1, hM1, hExt1, hOrd1, hAny1⟩
    have hPc1 : st1.mach.pc = pc64 0x6000_81da#32 := by
      have hp : sym1.2.1 = 0x6000_81da#32 := congrArg Prod.fst hObs; rw [hM1.1, hp]
    have ht0_1 : st1.mach.data.regs.get .t0 = HW_COREUSER_BASE :=
      hM1.2.1 .t0 _ (congrArg (fun x => x.2.1) hObs)
    have hsp_1 : st1.mach.data.regs.get .sp = 0x611f_f67c#32 :=
      hM1.2.1 .sp _ (congrArg (fun x => x.2.2.1) hObs)
    have hEm1 : sym1.2.2.2.2.1 = [MmioEvent.write (HW_COREUSER_BASE + 0x10#32) 0#32 32] :=
      congrArg (fun x => x.2.2.2.2.2.2.2.1) hObs
    have hUv0_1 : HasMmioEvent st1.mmioLog (.write (HW_COREUSER_BASE + 0x10#32) 0#32 32) := by
      rw [hEm1] at hOrd1; exact hOrd1
    have hMapLo_1 : ∃ v, HasMmioEvent st1.mmioLog (.write (HW_COREUSER_BASE + 0x08#32) v 32) :=
      hAny1 _ (List.contains_iff_mem.mp (congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hObs))
    have hMapHi_1 : ∃ v, HasMmioEvent st1.mmioLog (.write (HW_COREUSER_BASE + 0x0c#32) v 32) :=
      hAny1 _ (List.contains_iff_mem.mp (congrArg (fun x => x.2.2.2.2.2.2.2.2.2) hObs))
    -- 3 steps: CONTROL |= 1 (`0x6000_81da..0x6000_81e2`)
    rcases boot0Step_mmio_lw_ex (env := env) hL1 hPc1 coreUser_ctrl_dec.1
        (addr := HW_COREUSER_BASE) (by rw [ht0_1]; decide) (by decide) (Or.inr (by decide))
      with ⟨st2, hS2, hPc2, hD2, hR2, hC2, hLog2, _⟩
    rcases boot0Step_ori_ex (env := env) (st := st2) (by rw [hPc2]; rfl) coreUser_ctrl_dec.2.1
      with ⟨st3, hS3, hPc3, hD3, hR3, hC3, hLog3, _⟩
    have hCtrlVal : st3.mach.data.regs.get .a0 &&& 1#32 = 1#32 := by
      rw [hR3, regFile_get_set_eq _ .a0 (by decide)]
      have h1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := rfl
      rw [h1]; exact bv32_or_and_self _ _
    have ht0_3 : st3.mach.data.regs.get .t0 = HW_COREUSER_BASE := by
      rw [hR3, regFile_get_set_ne _ .a0 .t0 (by decide), hR2,
        regFile_get_set_ne _ .a0 .t0 (by decide), ht0_1]
    rcases boot0Step_mmio_sw_ex (env := env) (hD3.symm ▸ hD2.symm ▸ hL1)
        (by rw [hPc3]; rfl) coreUser_ctrl_dec.2.2
        (addr := HW_COREUSER_BASE) (val := st3.mach.data.regs.get .a0) (by rw [ht0_3]; decide) rfl
        (by decide) (Or.inr (by decide))
      with ⟨st4, hS4, hPc4, hD4, hR4, hC4, hLog4, _⟩
    have hD41 : st4.mach.data.dmem = st1.mach.data.dmem := (hD4.trans hD3).trans hD2
    have hExt14 : MmioLogExtends st1.mmioLog st4.mmioLog := by
      rw [hLog4, hLog3, hLog2]; exact ⟨[_, _], rfl⟩
    have hCtrlEv4 : ∃ v, v &&& 1#32 = 1#32 ∧
        HasMmioEvent st4.mmioLog (.write HW_COREUSER_BASE v 32) :=
      ⟨st3.mach.data.regs.get .a0, hCtrlVal, by rw [hLog4]; exact List.mem_cons_self ..⟩
    -- 7 steps: epilogue (`0x6000_81e6..0x6000_81fe` returning via saved `ra`)
    have hSp4 : st4.mach.data.regs.get .sp = 0x611f_f67c#32 := by
      rw [hR4, hR3, regFile_get_set_ne _ .a0 .sp (by decide), hR2,
        regFile_get_set_ne _ .a0 .sp (by decide), hsp_1]
    have hSramRa4 : fastSramAgrees COREUSER_FRAME_BASE
        (fastSramSetWord32 fastSramEmpty 872 (some 0x6000_2c18#32)) st4.mach.data.dmem := by
      rw [hD41]
      have hAgr1 := hM1.2.2; rw [hFb1] at hAgr1
      exact coreUser_sramRa4 hAgr1
        (congrArg (fun x => x.2.2.2.1) hObs)
        (congrArg (fun x => x.2.2.2.2.1) hObs)
        (congrArg (fun x => x.2.2.2.2.2.1) hObs)
        (congrArg (fun x => x.2.2.2.2.2.2.1) hObs)
    cases hEp : sramSymSteps (.leaf none) 7 coreUserEpIn with
    | none => have hc := coreUser_epilogue_exec; rw [hEp] at hc; cases hc
    | some symEnd =>
      have hObsEp : (symEnd.2.1, fastRegsGet symEnd.2.2.1 .sp, symEnd.2.2.2.2.1) =
          (0x6000_2c18#32, some 0x611f_f9cc#32, []) := by
        have hc := coreUser_epilogue_exec; rw [hEp] at hc; exact Option.some.inj hc
      rcases sramSymSteps_sound env hEmptyCache 7 (sym := coreUserEpIn) hSpanFrame
          (hD41.symm ▸ hL1) (hD41.symm ▸ hSr1)
          ⟨by rw [hPc4]; rfl, fastRegsSet_agrees_same .sp _ (fastRegsEmpty_agrees _) hSp4,
            hSramRa4⟩
          trivial (fun _ h => by cases h) hEp
        with ⟨_, stEnd, hStepsEp, hLEnd, hSrEnd, hIrqEp, hMEnd, hExtEp, _, _⟩
      have hPcEnd : stEnd.mach.pc = pc64 0x6000_2c18#32 := by
        have hp : symEnd.2.1 = 0x6000_2c18#32 := congrArg Prod.fst hObsEp; rw [hMEnd.1, hp]
      have hSpEnd : stEnd.mach.data.regs.get .sp = 0x611f_f9cc#32 :=
        hMEnd.2.1 .sp _ (congrArg (fun x => x.2.1) hObsEp)
      have hExt1End : MmioLogExtends st1.mmioLog stEnd.mmioLog := hExt14.trans hExtEp
      have hIrq14 : IrqCsrsEq st1.mach.data.csrs st4.mach.data.csrs := by
        rw [hC4, hC3, hC2]; exact IrqCsrsEq.refl _
      rcases hMapLo_1 with ⟨vLo, hLo⟩
      rcases hMapHi_1 with ⟨vHi, hHi⟩
      rcases hCtrlEv4 with ⟨vCtrl, hCtrlBit, hCtrlEv⟩
      exact ⟨stEnd, boot0Steps_trans hSteps1 (.step hS2 (.step hS3 (.step hS4 hStepsEp))),
        hPcEnd, hSpEnd, hLEnd, hSrEnd, (hIrq1.trans hIrq14).trans hIrqEp,
        hExt1.trans hExt1End,
        ⟨hasMmioEvent_of_extends hExt1End hUv0_1,
         ⟨vLo, hasMmioEvent_of_extends hExt1End hLo⟩,
         ⟨vHi, hasMmioEvent_of_extends hExt1End hHi⟩,
         ⟨vCtrl, hCtrlBit, hasMmioEvent_of_extends hExtEp hCtrlEv⟩⟩⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
