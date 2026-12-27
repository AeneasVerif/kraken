module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.StepEngine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SharedSubs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FieldMath2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SafeGcdMath

/-!
# 4-Core X25519 (`x25519_4bio`): SafeGCD & Canonical Freeze Subroutines

Proves exact `CoreIoExec` specifications for all 5 SafeGCD/freeze subroutines across Cores 0, 1, 2:
1. Core 0 `divsteps_n` (`0x0bb4 -> ret`, calling `0x0a50 divsteps_swar_half` twice) →
`divstepsN_bv32`
2. Core 0 `fe_freeze` (`0x0bf4 -> ret`) → `feFreeze8`
3. Core 0 `.Linit_p` (`0x0c70 -> ret`) → `p25519Limbs`
4. Core 1 `sg_update_fg` (`0x0bac -> ret`, for `nU ∈ [1..8]`) → `sgUpdateFg`
5. Core 2 `sg_update_de` (`0x0c9c -> ret`) → `sgUpdateDeBv`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside
   getSReg setSReg)

@[expose] public section

/-! ## 1. Pure Secret-Independent IO Trace Builders -/

/-- Exact pure trace of one 22-insn `DIVSTEP2_SWAR` step starting at `pc`. -/
def c0SwarStepTr (pc : Nat) : List (BitVec 32 × BioIoOp) :=
  purePcs ([0, 4, 8, 10, 12, 14, 16, 20, 22, 24, 28, 32, 36, 38, 40, 44, 46, 48, 52, 54, 56, 58].map
    (fun d => BitVec.ofNat 32 (pc + d)))

/-- Exact pure trace of one 5-step loop block of `divsteps_swar_half` (`0x0a58..0x0b88`). -/
def c0SwarBlockTr : List (BitVec 32 × BioIoOp) :=
  c0SwarStepTr 0x0a58 ++ c0SwarStepTr 0x0a94 ++ c0SwarStepTr 0x0ad0 ++
  c0SwarStepTr 0x0b0c ++ c0SwarStepTr 0x0b48 ++ purePcs [0x0b84#32, 0x0b88#32]

/-- Exact pure trace of `divsteps_swar_half` (`nBlocks` blocks of 5 steps + unpack + ret). -/
def c0SwarHalfTr (nBlocks : Nat) : List (BitVec 32 × BioIoOp) :=
  purePcs [0x0a50#32, 0x0a52#32, 0x0a54#32] ++
  (List.replicate nBlocks c0SwarBlockTr).flatten ++
  purePcs ([0x0b8c, 0x0b90, 0x0b94, 0x0b98, 0x0b9a, 0x0b9c, 0x0b9e, 0x0ba0, 0x0ba2, 0x0ba4,
    0x0ba6, 0x0ba8, 0x0baa, 0x0bac, 0x0bae, 0x0bb0].map (BitVec.ofNat 32))

/-- Exact pure trace of Core 0 `divsteps_n` (`0x0bb4 -> ret`). -/
def c0DivstepsNTr (nBlocks : Nat) : List (BitVec 32 × BioIoOp) :=
  purePcs [0x0bb4#32, 0x0bb8#32] ++ c0SwarHalfTr nBlocks ++
  purePcs [0x0bba#32, 0x0bbc#32, 0x0bbe#32, 0x0bc0#32, 0x0bc2#32] ++ c0SwarHalfTr nBlocks ++
  purePcs ([0x0bc4, 0x0bc8, 0x0bcc, 0x0bd0, 0x0bd4, 0x0bd6, 0x0bd8, 0x0bdc, 0x0be0, 0x0be4,
    0x0be8, 0x0bea, 0x0bec, 0x0bee, 0x0bf0, 0x0bf2].map (BitVec.ofNat 32))

/-- Exact pure trace of Core 0 `fe_freeze` (`0x0bf4 -> ret`). -/
def c0FeFreezeTr : List (BitVec 32 × BioIoOp) :=
  let lp1 := purePcs ([0x0c0c, 0x0c0e, 0x0c10, 0x0c14, 0x0c16, 0x0c18,
    0x0c1a].map (BitVec.ofNat 32))
  let lp2 := purePcs ([0x0c2c, 0x0c30, 0x0c34, 0x0c38, 0x0c3a, 0x0c3c, 0x0c3e, 0x0c40].map
    (BitVec.ofNat 32))
  let lp3 := purePcs ([0x0c56, 0x0c58, 0x0c5a, 0x0c5c, 0x0c60, 0x0c62, 0x0c64, 0x0c66, 0x0c68,
    0x0c6a].map (BitVec.ofNat 32))
  purePcs ([0x0bf4, 0x0bf8, 0x0bfc, 0x0bfe, 0x0c00, 0x0c04, 0x0c08,
    0x0c0a].map (BitVec.ofNat 32)) ++
  (List.replicate 7 lp1).flatten ++
  purePcs ([0x0c1c, 0x0c1e, 0x0c20, 0x0c22, 0x0c24, 0x0c26, 0x0c28].map (BitVec.ofNat 32)) ++
  (List.replicate 8 lp2).flatten ++
  purePcs ([0x0c42, 0x0c44, 0x0c48, 0x0c4a, 0x0c4c, 0x0c50, 0x0c52,
    0x0c54].map (BitVec.ofNat 32)) ++
  (List.replicate 8 lp3).flatten ++
  purePcs [0x0c6c#32, 0x0c6e#32]

/-- Exact 8 limbs of `p25519 = 2^255 - 19` written by C0 `.Linit_p`. -/
def p25519Limbs : List (BitVec 32) :=
  [0xffffffed#32, 0xffffffff#32, 0xffffffff#32, 0xffffffff#32,
   0xffffffff#32, 0xffffffff#32, 0xffffffff#32, 0x7fffffff#32]

/-- Exact pure trace of Core 0 `.Linit_p` (`0x0c70 -> ret`). -/
def c0InitPTr : List (BitVec 32 × BioIoOp) :=
  let lp := purePcs [0x0c7a#32, 0x0c7c#32, 0x0c7e#32, 0x0c80#32]
  purePcs [0x0c70#32, 0x0c72#32, 0x0c74#32, 0x0c76#32, 0x0c78#32] ++
  (List.replicate 6 lp).flatten ++
  purePcs [0x0c82#32, 0x0c84#32, 0x0c86#32]

/-- Exact pure trace of Core 1 `sg_update_fg` (`0x0bac -> ret`, `nU ≥ 1` limbs = `nU + 1`). -/
def c1SgUpdateFgTr (nU : Nat) : List (BitVec 32 × BioIoOp) :=
  let head := purePcs ([0x0bac, 0x0bae, 0x0bb0, 0x0bb4, 0x0bb8, 0x0bbc, 0x0bc0, 0x0bc2, 0x0bc4,
    0x0bc8, 0x0bca, 0x0bcc, 0x0bd0].map (BitVec.ofNat 32))
  let pre := purePcs [0x0bd4#32, 0x0bd6#32, 0x0bd8#32, 0x0bdc#32]
  let post := purePcs ([0x0bec, 0x0bee, 0x0bf0, 0x0bf4, 0x0bf6, 0x0bf8, 0x0bfc, 0x0c00, 0x0c02,
    0x0c04, 0x0c06, 0x0c08, 0x0c0c, 0x0c10, 0x0c14, 0x0c18, 0x0c1a, 0x0c1c, 0x0c20].map
    (BitVec.ofNat 32))
  let iterU := pre ++ purePcs [0x0be0#32, 0x0be4#32, 0x0be8#32] ++ post
  let iterS := pre ++ purePcs [0x0c34#32, 0x0c38#32, 0x0c3c#32, 0x0c40#32] ++ post
  head ++ (List.replicate (nU - 1) iterU).flatten ++ iterS ++
  purePcs [0x0c24#32, 0x0c28#32, 0x0c2c#32, 0x0c30#32, 0x0c32#32]

/-- Exact pure trace of Core 2 `sg_update_de` (`0x0c9c -> ret`). -/
def c2SgUpdateDeTr : List (BitVec 32 × BioIoOp) :=
  let p1 := purePcs ([0x0ca4, 0x0ca6, 0x0ca8, 0x0cac, 0x0cb0, 0x0cb4, 0x0cb8, 0x0cba, 0x0cbc,
    0x0cc0, 0x0cc2, 0x0cc4, 0x0cc8, 0x0ccc, 0x0cce, 0x0cd0, 0x0cd2, 0x0cd4, 0x0cd8, 0x0cda,
    0x0cdc].map (BitVec.ofNat 32))
  let p2 := purePcs ([0x0d38, 0x0d3a, 0x0d3c, 0x0d40, 0x0d42, 0x0d44, 0x0d48, 0x0d4c, 0x0d4e,
    0x0d50].map (BitVec.ofNat 32))
  purePcs [0x0c9c#32, 0x0c9e#32, 0x0ca0#32] ++
  (List.replicate 8 p1).flatten ++
  purePcs ([0x0ce0, 0x0ce4, 0x0ce8, 0x0cec, 0x0cf0, 0x0cf4, 0x0cf8, 0x0cfc, 0x0cfe, 0x0d00,
    0x0d02, 0x0d04, 0x0d06, 0x0d08, 0x0d0c, 0x0d10, 0x0d14, 0x0d16, 0x0d18, 0x0d1c, 0x0d1e,
    0x0d20, 0x0d22, 0x0d24, 0x0d28, 0x0d2a, 0x0d2c, 0x0d30, 0x0d34].map (BitVec.ofNat 32)) ++
  (List.replicate 6 p2).flatten ++
  purePcs [0x0d52#32]

end

/-! ## 2. Shared Helpers -/

private theorem bv32_add_ofNat_sg (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

private theorem isLocalWordAddr_ofs_sg (base : BitVec 32) (ofs : Nat)
    (hhi : base.toNat + ofs + 4 ≤ 0x1000) (hal : base.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isLocalWordAddr (base + BitVec.ofNat 32 ofs) := by
  have htoNat : (base + BitVec.ofNat 32 ofs).toNat = base.toNat + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ofs % 2 ^ 32 = ofs := Nat.mod_eq_of_lt (by omega)
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega⟩

private theorem isCoreStackAddr_ofs_sg (cid : CoreId) (base : BitVec 32) (ofs : Nat)
    (hlo : coreStackBase cid ≤ base.toNat) (hhi : base.toNat + ofs + 4 ≤ 0x1000)
    (hal : base.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isCoreStackAddr cid (base + BitVec.ofNat 32 ofs) := by
  have htoNat : (base + BitVec.ofNat 32 ofs).toNat = base.toNat + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ofs % 2 ^ 32 = ofs := Nat.mod_eq_of_lt (by omega)
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega, by omega⟩

private theorem bv32_idx_ofs_sg (base : BitVec 32) (k : Nat)
    (hhi : base.toNat + 4 * k + 4 ≤ 0x1000) (hal : base.toNat % 4 = 0) :
    ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = base.toNat / 4 + k := by
  have htoNat : (base + BitVec.ofNat 32 (4 * k)).toNat = base.toNat + 4 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : (4 * k) % 2 ^ 32 = 4 * k := Nat.mod_eq_of_lt (by omega)
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.extractLsb'_toNat, htoNat, Nat.shiftRight_eq_div_pow]
  have : (base.toNat + 4 * k) / 4 < 1024 := by omega
  rw [Nat.mod_eq_of_lt this]; omega

private theorem readWord_writeWord_ne_sg (im : Imem) (i j : BitVec 10) (v : BitVec 32)
    (hne : j ≠ i) : (im.writeWord i v).readWord j = im.readWord j := by
  rw [readWord_writeWord_ite, beq_false_of_ne hne]; rfl

private theorem readWord_writeWord_eq_sg (im : Imem) (i : BitVec 10) (v : BitVec 32) :
    (im.writeWord i v).readWord i = v := by
  rw [readWord_writeWord_ite, beq_self_eq_true]; rfl

private theorem readWords_writeWord_outside_sg (im : Imem) (idx : BitVec 10) (v : BitVec 32)
    (base : BitVec 32) (n : Nat) (hhi : base.toNat + 4 * n ≤ 0x1000) (hal : base.toNat % 4 = 0)
    (hout : idx.toNat < base.toNat / 4 ∨ base.toNat / 4 + n ≤ idx.toNat) :
    readWords (im.writeWord idx v) base n = readWords im base n := by
  have hag : imemAgreeOutside im (im.writeWord idx v) idx.toNat (idx.toNat + 1) :=
    imemAgreeOutside_writeWord (by omega) (by omega) v
  induction n generalizing base with
  | zero => rfl
  | succ m ih =>
    simp only [readWords, List.cons.injEq]
    refine ⟨?_, ih (base + 4#32) (by
        have h4 : (base + 4#32).toNat = base.toNat + 4 := by
          rw [BitVec.toNat_add]; have : (4#32 : BitVec 32).toNat = 4 := rfl; omega
        omega)
      (by have h4 : (base + 4#32).toNat = base.toNat + 4 := by
            rw [BitVec.toNat_add]; have : (4#32 : BitVec 32).toNat = 4 := rfl; omega
          omega)
      (by have h4 : (base + 4#32).toNat = base.toNat + 4 := by
            rw [BitVec.toNat_add]; have : (4#32 : BitVec 32).toNat = 4 := rfl; omega
          omega)⟩
    have h0 := bv32_idx_ofs_sg base 0 (by omega) hal
    rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero] at h0
    apply readWord_writeWord_ne_sg
    intro heq; have := congrArg BitVec.toNat heq; omega

/-! ## 3. Core 0 `divsteps_swar_half` (`0x0a50`) & `divsteps_n` (`0x0bb4`) -/

private noncomputable def c0SwarInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0a50, .imm .addi .x8 .x0 1, 2), (0x0a52, .imm .lui .x9 .x0 16, 2),
   (0x0a54, .imm .addi .x4 .x7 0, 4)]

private noncomputable def c0SwarStepA1Ops (pc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .imm .slli .x13 .x12 31, 4), (pc + 4, .imm .srai .x14 .x10 31, 4),
   (pc + 8, .imm .srai .x13 .x13 31, 2), (pc + 10, .bin .and .x14 .x14 .x13, 2),
   (pc + 12, .bin .xor .x10 .x10 .x14, 2), (pc + 14, .imm .addi .x10 .x10 (-1), 2)]

private noncomputable def c0SwarStepA2Ops (pc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(pc + 16, .bin .and .x15 .x11 .x13, 4), (pc + 20, .bin .xor .x15 .x15 .x14, 2),
   (pc + 22, .bin .sub .x15 .x15 .x14, 2), (pc + 24, .bin .xor .x3 .x11 .x12, 4),
   (pc + 28, .bin .and .x3 .x3 .x14, 4), (pc + 32, .bin .xor .x11 .x11 .x3, 4),
   (pc + 36, .bin .add .x12 .x12 .x15, 2), (pc + 38, .imm .srai .x12 .x12 1, 2)]

private noncomputable def c0SwarStepBOps (pc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(pc + 40, .bin .and .x15 .x8 .x13, 4), (pc + 44, .bin .xor .x15 .x15 .x14, 2),
   (pc + 46, .bin .sub .x15 .x15 .x14, 2), (pc + 48, .bin .xor .x13 .x8 .x9, 4),
   (pc + 52, .bin .and .x13 .x13 .x14, 2), (pc + 54, .bin .xor .x8 .x8 .x13, 2),
   (pc + 56, .bin .add .x9 .x9 .x15, 2), (pc + 58, .imm .slli .x8 .x8 1, 2)]

private noncomputable def c0SwarUnpackAOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0b8c, .imm .lui .x15 .x0 393216, 4), (0x0b90, .imm .lui .x14 .x0 6, 4),
   (0x0b94, .bin .add .x13 .x8 .x14, 4), (0x0b98, .imm .slli .x13 .x13 16, 2),
   (0x0b9a, .imm .srli .x13 .x13 16, 2), (0x0b9c, .bin .sub .x13 .x13 .x14, 2),
   (0x0b9e, .bin .sub .x8 .x8 .x13, 2), (0x0ba0, .bin .add .x8 .x8 .x15, 2),
   (0x0ba2, .imm .srli .x8 .x8 16, 2), (0x0ba4, .bin .sub .x8 .x8 .x14, 2)]

private noncomputable def c0SwarUnpackBOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ba6, .bin .add .x15 .x0 .x9, 2), (0x0ba8, .imm .slli .x15 .x15 16, 2),
   (0x0baa, .imm .srai .x15 .x15 16, 2), (0x0bac, .bin .sub .x9 .x9 .x15, 2),
   (0x0bae, .imm .srai .x9 .x9 16, 2)]

private noncomputable def c0DivMidOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0bba, .bin .add .x26 .x0 .x13, 2), (0x0bbc, .bin .add .x27 .x0 .x8, 2),
   (0x0bbe, .bin .add .x5 .x0 .x15, 2), (0x0bc0, .bin .add .x6 .x0 .x9, 2)]

private noncomputable def c0DivMulAOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0bc4, .bin .mul .x14 .x13 .x26, 4), (0x0bc8, .bin .mul .x3 .x8 .x5, 4),
   (0x0bcc, .bin .mul .x4 .x13 .x27, 4), (0x0bd0, .bin .mul .x11 .x8 .x6, 4),
   (0x0bd4, .bin .add .x14 .x14 .x3, 2), (0x0bd6, .bin .add .x4 .x4 .x11, 2),
   (0x0bd8, .bin .mul .x3 .x15 .x27, 4), (0x0bdc, .bin .mul .x6 .x9 .x6, 4)]

private noncomputable def c0DivMulBOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0be0, .bin .mul .x11 .x15 .x26, 4), (0x0be4, .bin .mul .x5 .x9 .x5, 4),
   (0x0be8, .bin .add .x6 .x6 .x3, 2), (0x0bea, .bin .add .x5 .x5 .x11, 2),
   (0x0bec, .bin .add .x8 .x0 .x14, 2), (0x0bee, .bin .add .x9 .x0 .x4, 2),
   (0x0bf0, .lw .x1 .x2 100, 2)]

private theorem c0Swar_dec1 :
    decodeSLBlock4 0 0x0a50 3 = some c0SwarInitOps ∧
    (decodeSLBlock4 0 0x0a58 6 = some (c0SwarStepA1Ops 0x0a58) ∧
     decodeSLBlock4 0 0x0a68 8 = some (c0SwarStepA2Ops 0x0a58) ∧
     decodeSLBlock4 0 0x0a80 8 = some (c0SwarStepBOps 0x0a58)) ∧
    (decodeSLBlock4 0 0x0a94 6 = some (c0SwarStepA1Ops 0x0a94) ∧
     decodeSLBlock4 0 0x0aa4 8 = some (c0SwarStepA2Ops 0x0a94) ∧
     decodeSLBlock4 0 0x0abc 8 = some (c0SwarStepBOps 0x0a94)) ∧
    (decodeSLBlock4 0 0x0ad0 6 = some (c0SwarStepA1Ops 0x0ad0) ∧
     decodeSLBlock4 0 0x0ae0 8 = some (c0SwarStepA2Ops 0x0ad0) ∧
     decodeSLBlock4 0 0x0af8 8 = some (c0SwarStepBOps 0x0ad0)) ∧
    (decodeSLBlock4 0 0x0b0c 6 = some (c0SwarStepA1Ops 0x0b0c) ∧
     decodeSLBlock4 0 0x0b1c 8 = some (c0SwarStepA2Ops 0x0b0c) ∧
     decodeSLBlock4 0 0x0b34 8 = some (c0SwarStepBOps 0x0b0c)) ∧
    (decodeSLBlock4 0 0x0b48 6 = some (c0SwarStepA1Ops 0x0b48) ∧
     decodeSLBlock4 0 0x0b58 8 = some (c0SwarStepA2Ops 0x0b48) ∧
     decodeSLBlock4 0 0x0b70 8 = some (c0SwarStepBOps 0x0b48)) :=
  ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

private theorem c0Swar_dec2 :
    decodeSLBlock4 0 0x0b84 1 = some [(0x0b84, .imm .addi .x4 .x4 (-1), 4)] ∧
    checkBranch4At 0 0x0b88 1 .x4 .x0 (-304) 4 = true ∧
    decodeSLBlock4 0 0x0b8c 10 = some c0SwarUnpackAOps ∧
    decodeSLBlock4 0 0x0ba6 5 = some c0SwarUnpackBOps ∧
    checkJalr4At 0 0x0bb0 .x1 = true ∧
    decodeSLBlock4 0 0x0bb4 1 = some [(0x0bb4, .sw .x1 .x2 100, 4)] ∧
    checkJal4At 0 0x0bb8 .x1 (-360) 2 = true ∧
    decodeSLBlock4 0 0x0bba 4 = some c0DivMidOps ∧
    checkJal4At 0 0x0bc2 .x1 (-370) 2 = true ∧
    decodeSLBlock4 0 0x0bc4 8 = some c0DivMulAOps ∧
    decodeSLBlock4 0 0x0be0 7 = some c0DivMulBOps ∧
    checkJalr4At 0 0x0bf2 .x1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c0SwarStepA1_exec (pc : Nat) (c0 : BioCoreState) (im0 : Imem)
    (hd : decodeSLBlock4 0 pc 6 = some (c0SwarStepA1Ops pc))
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    let a3 := (c0.regs.X12 <<< 31).sshiftRight 31
    let a4 := c0.regs.X10.sshiftRight 31 &&& a3
    ∃ c1 : BioCoreState,
      CoreIoExec 0 (purePcs ([0, 4, 8, 10, 12, 14].map (fun d => BitVec.ofNat 32 (pc + d))))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (pc + 16) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X4 = c0.regs.X4 ∧
      c1.regs.X5 = c0.regs.X5 ∧ c1.regs.X6 = c0.regs.X6 ∧ c1.regs.X7 = c0.regs.X7 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask ∧
      c1.regs.X8 = c0.regs.X8 ∧ c1.regs.X9 = c0.regs.X9 ∧
      c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.regs.X13 = a3 ∧ c1.regs.X14 = a4 ∧
      c1.regs.X10 = (c0.regs.X10 ^^^ a4) + 0xffffffff#32 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢; subst tr; subst pw; subst pc'
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  have h31 : (31 : Int64).toBitVec.toNat = 31 := by decide
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hx := coreIoExec_of_slBlock4 0 6 pc (c0SwarStepA1Ops pc) c0' im0 [] hd hload rfl rfl rfl (by
    dsimp only [SLBlock4Pre, c0SwarStepA1Ops, Mini4Pre, execMini4]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0SwarStepA1Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hx
  rcases hx with ⟨hex, _, _, _, _⟩
  simp only [hm1, h31, bv32_add_ofNat_sg, Nat.add_assoc] at hex
  have htr : [(BitVec.ofNat 32 pc, BioIoOp.pure), (BitVec.ofNat 32 (pc + 4), .pure),
      (BitVec.ofNat 32 (pc + 8), .pure), (BitVec.ofNat 32 (pc + 10), .pure),
      (BitVec.ofNat 32 (pc + 12), .pure), (BitVec.ofNat 32 (pc + 14), .pure)] =
      purePcs ([0, 4, 8, 10, 12, 14].map (fun d => BitVec.ofNat 32 (pc + d))) := by
    simp only [purePcs, List.map, Nat.add_zero]
  rw [htr] at hex
  exact ⟨_, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

private theorem c0SwarStepA2_exec (pc : Nat) (c0 : BioCoreState) (im0 : Imem)
    (hd : decodeSLBlock4 0 (pc + 16) 8 = some (c0SwarStepA2Ops pc))
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (pc + 16)) :
    let a5_fg := ((c0.regs.X11 &&& c0.regs.X13) ^^^ c0.regs.X14) - c0.regs.X14
    ∃ c1 : BioCoreState,
      CoreIoExec 0 (purePcs ([16, 20, 22, 24, 28, 32, 36, 38].map (fun d =>
        BitVec.ofNat 32 (pc + d))))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (pc + 40) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X4 = c0.regs.X4 ∧
      c1.regs.X5 = c0.regs.X5 ∧ c1.regs.X6 = c0.regs.X6 ∧ c1.regs.X7 = c0.regs.X7 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask ∧
      c1.regs.X8 = c0.regs.X8 ∧ c1.regs.X9 = c0.regs.X9 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X13 = c0.regs.X13 ∧ c1.regs.X14 = c0.regs.X14 ∧
      c1.regs.X11 = c0.regs.X11 ^^^ ((c0.regs.X11 ^^^ c0.regs.X12) &&& c0.regs.X14) ∧
      c1.regs.X12 = (c0.regs.X12 + a5_fg).sshiftRight 1 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢; subst tr; subst pw; subst pc'
  have h1n : (1 : Int64).toBitVec.toNat = 1 := by decide
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 (pc + 16), ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hx := coreIoExec_of_slBlock4 0 8 (pc + 16) (c0SwarStepA2Ops pc) c0' im0 [] hd hload rfl rfl
    rfl (by dsimp only [SLBlock4Pre, c0SwarStepA2Ops, Mini4Pre, execMini4]
            exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0SwarStepA2Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hx
  rcases hx with ⟨hex, _, _, _, _⟩
  simp only [h1n, bv32_add_ofNat_sg, Nat.add_assoc] at hex
  have htr : [(BitVec.ofNat 32 (pc + 16), BioIoOp.pure), (BitVec.ofNat 32 (pc + 20), .pure),
      (BitVec.ofNat 32 (pc + 22), .pure), (BitVec.ofNat 32 (pc + 24), .pure),
      (BitVec.ofNat 32 (pc + 28), .pure), (BitVec.ofNat 32 (pc + 32), .pure),
      (BitVec.ofNat 32 (pc + 36), .pure), (BitVec.ofNat 32 (pc + 38), .pure)] =
      purePcs ([16, 20, 22, 24, 28, 32, 36, 38].map (fun d => BitVec.ofNat 32 (pc + d))) := by
    simp only [purePcs, List.map]
  rw [htr] at hex
  exact ⟨_, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

private theorem c0SwarStepB_exec (pc : Nat) (c0 : BioCoreState) (im0 : Imem)
    (hd : decodeSLBlock4 0 (pc + 40) 8 = some (c0SwarStepBOps pc))
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (pc + 40)) :
    let a5_uv := ((c0.regs.X8 &&& c0.regs.X13) ^^^ c0.regs.X14) - c0.regs.X14
    ∃ c1 : BioCoreState,
      CoreIoExec 0 (purePcs ([40, 44, 46, 48, 52, 54, 56, 58].map (fun d =>
        BitVec.ofNat 32 (pc + d))))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (pc + 60) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X4 = c0.regs.X4 ∧
      c1.regs.X5 = c0.regs.X5 ∧ c1.regs.X6 = c0.regs.X6 ∧ c1.regs.X7 = c0.regs.X7 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.regs.X8 = (c0.regs.X8 ^^^ ((c0.regs.X8 ^^^ c0.regs.X9) &&& c0.regs.X14)) <<< 1 ∧
      c1.regs.X9 = c0.regs.X9 + a5_uv := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢; subst tr; subst pw; subst pc'
  have h1n : (1 : Int64).toBitVec.toNat = 1 := by decide
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 (pc + 40), ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hx := coreIoExec_of_slBlock4 0 8 (pc + 40) (c0SwarStepBOps pc) c0' im0 [] hd hload rfl rfl
    rfl (by dsimp only [SLBlock4Pre, c0SwarStepBOps, Mini4Pre, execMini4]
            exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0SwarStepBOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hx
  rcases hx with ⟨hex, _, _, _, _⟩
  simp only [h1n, bv32_add_ofNat_sg, Nat.add_assoc] at hex
  have htr : [(BitVec.ofNat 32 (pc + 40), BioIoOp.pure), (BitVec.ofNat 32 (pc + 44), .pure),
      (BitVec.ofNat 32 (pc + 46), .pure), (BitVec.ofNat 32 (pc + 48), .pure),
      (BitVec.ofNat 32 (pc + 52), .pure), (BitVec.ofNat 32 (pc + 54), .pure),
      (BitVec.ofNat 32 (pc + 56), .pure), (BitVec.ofNat 32 (pc + 58), .pure)] =
      purePcs ([40, 44, 46, 48, 52, 54, 56, 58].map (fun d => BitVec.ofNat 32 (pc + d))) := by
    simp only [purePcs, List.map]
  rw [htr] at hex
  exact ⟨_, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c0SwarStep_exec (pc : Nat) (c0 : BioCoreState) (im0 : Imem)
    (hd : decodeSLBlock4 0 pc 6 = some (c0SwarStepA1Ops pc) ∧
      decodeSLBlock4 0 (pc + 16) 8 = some (c0SwarStepA2Ops pc) ∧
      decodeSLBlock4 0 (pc + 40) 8 = some (c0SwarStepBOps pc))
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    let st := divstep2SwarStep ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12, c0.regs.X8, c0.regs.X9⟩
    ∃ c1 : BioCoreState,
      CoreIoExec 0 (c0SwarStepTr pc)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (pc + 60) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X4 = c0.regs.X4 ∧
      c1.regs.X5 = c0.regs.X5 ∧ c1.regs.X6 = c0.regs.X6 ∧ c1.regs.X7 = c0.regs.X7 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask ∧
      c1.regs.X10 = st.m ∧ c1.regs.X11 = st.f0 ∧ c1.regs.X12 = st.g0 ∧
      c1.regs.X8 = st.uv ∧ c1.regs.X9 = st.qr := by
  rcases c0SwarStepA1_exec pc c0 im0 hd.1 hload hnt hnp hpc with
    ⟨c1, hex1, hnt1, hnp1, hc1_pc, hc1_x1, hc1_x2, hc1_x4, hc1_x5, hc1_x6, hc1_x7, hc1_gm, hc1_em,
     hc1_x8, hc1_x9, hc1_x11, hc1_x12, hc1_x13, hc1_x14, hc1_x10⟩
  rcases c0SwarStepA2_exec pc c1 im0 hd.2.1 hload hnt1 hnp1 hc1_pc with
    ⟨c2, hex2, hnt2, hnp2, hc2_pc, hc2_x1, hc2_x2, hc2_x4, hc2_x5, hc2_x6, hc2_x7, hc2_gm, hc2_em,
     hc2_x8, hc2_x9, hc2_x10, hc2_x13, hc2_x14, hc2_x11, hc2_x12⟩
  rcases c0SwarStepB_exec pc c2 im0 hd.2.2 hload hnt2 hnp2 hc2_pc with
    ⟨c3, hex3, hnt3, hnp3, hc3_pc, hc3_x1, hc3_x2, hc3_x4, hc3_x5, hc3_x6, hc3_x7, hc3_gm, hc3_em,
     hc3_x10, hc3_x11, hc3_x12, hc3_x8, hc3_x9⟩
  have hcomp := (hex1.trans hex2).trans hex3
  have htr : ((purePcs ([0, 4, 8, 10, 12, 14].map (fun d => BitVec.ofNat 32 (pc + d))) ++
      purePcs ([16, 20, 22, 24, 28, 32, 36, 38].map (fun d => BitVec.ofNat 32 (pc + d)))) ++
      purePcs ([40, 44, 46, 48, 52, 54, 56, 58].map (fun d => BitVec.ofNat 32 (pc + d)))) =
      c0SwarStepTr pc := by
    simp only [c0SwarStepTr, purePcs, List.map, List.cons_append, List.nil_append]
  rw [htr] at hcomp
  have hm1eq : (0xffffffff#32 : BitVec 32) = BitVec.ofInt 32 (-1) := by decide
  dsimp only [divstep2SwarStep]
  exact ⟨c3, hcomp, hnt3, hnp3, hc3_pc,
    by rw [hc3_x1, hc2_x1, hc1_x1], by rw [hc3_x2, hc2_x2, hc1_x2],
    by rw [hc3_x4, hc2_x4, hc1_x4], by rw [hc3_x5, hc2_x5, hc1_x5],
    by rw [hc3_x6, hc2_x6, hc1_x6], by rw [hc3_x7, hc2_x7, hc1_x7],
    by rw [hc3_gm, hc2_gm, hc1_gm], by rw [hc3_em, hc2_em, hc1_em],
    by rw [hc3_x10, hc2_x10, hc1_x10, hm1eq],
    by rw [hc3_x11, hc2_x11, hc1_x11, hc1_x12, hc1_x14],
    by rw [hc3_x12, hc2_x12, hc1_x11, hc1_x12, hc1_x13, hc1_x14],
    by rw [hc3_x8, hc2_x8, hc2_x9, hc2_x14, hc1_x8, hc1_x9, hc1_x14],
    by rw [hc3_x9, hc2_x8, hc2_x9, hc2_x13, hc2_x14, hc1_x8, hc1_x9, hc1_x13, hc1_x14]⟩

private theorem c0SwarBlock_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0a58#32) :
    let st := divstep2SwarN 5 ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12, c0.regs.X8, c0.regs.X9⟩
    let cnt' := c0.regs.X4 + 0xffffffff#32
    ∃ c1 : BioCoreState,
      CoreIoExec 0 c0SwarBlockTr
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (if cnt' != 0#32 then 0x0a58#32 else 0x0b8c#32) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X4 = cnt' ∧
      c1.regs.X5 = c0.regs.X5 ∧ c1.regs.X6 = c0.regs.X6 ∧ c1.regs.X7 = c0.regs.X7 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask ∧
      c1.regs.X10 = st.m ∧ c1.regs.X11 = st.f0 ∧ c1.regs.X12 = st.g0 ∧
      c1.regs.X8 = st.uv ∧ c1.regs.X9 = st.qr := by
  rcases c0SwarStep_exec 0x0a58 c0 im0 c0Swar_dec1.2.1 hload hnt hnp hpc with
    ⟨c1, hex1, hnt1, hnp1, hc1_pc, hc1_x1, hc1_x2, hc1_x4, hc1_x5, hc1_x6, hc1_x7, hc1_gm, hc1_em,
     hc1_m, hc1_f, hc1_g, hc1_uv, hc1_qr⟩
  rcases c0SwarStep_exec 0x0a94 c1 im0 c0Swar_dec1.2.2.1 hload hnt1 hnp1 hc1_pc with
    ⟨c2, hex2, hnt2, hnp2, hc2_pc, hc2_x1, hc2_x2, hc2_x4, hc2_x5, hc2_x6, hc2_x7,
     hc2_gm, hc2_em, hc2_m, hc2_f, hc2_g, hc2_uv, hc2_qr⟩
  rcases c0SwarStep_exec 0x0ad0 c2 im0 c0Swar_dec1.2.2.2.1 hload hnt2 hnp2 hc2_pc with
    ⟨c3, hex3, hnt3, hnp3, hc3_pc, hc3_x1, hc3_x2, hc3_x4, hc3_x5, hc3_x6, hc3_x7,
     hc3_gm, hc3_em, hc3_m, hc3_f, hc3_g, hc3_uv, hc3_qr⟩
  rcases c0SwarStep_exec 0x0b0c c3 im0 c0Swar_dec1.2.2.2.2.1 hload hnt3 hnp3 hc3_pc with
    ⟨c4, hex4, hnt4, hnp4, hc4_pc, hc4_x1, hc4_x2, hc4_x4, hc4_x5,
     hc4_x6, hc4_x7, hc4_gm, hc4_em, hc4_m, hc4_f, hc4_g, hc4_uv, hc4_qr⟩
  rcases c0SwarStep_exec 0x0b48 c4 im0 c0Swar_dec1.2.2.2.2.2 hload hnt4 hnp4 hc4_pc with
    ⟨c5, hex5, hnt5, hnp5, hc5_pc, hc5_x1, hc5_x2, hc5_x4, hc5_x5, hc5_x6, hc5_x7, hc5_gm, hc5_em,
     hc5_m, hc5_f, hc5_g, hc5_uv, hc5_qr⟩
  have htail : ∃ c6 : BioCoreState,
      CoreIoExec 0 (purePcs [0x0b84#32, 0x0b88#32])
        (fun c im => c = c5 ∧ im = im0) (fun c im => c = c6 ∧ im = im0) ∧
      c6.trapped = false ∧ c6.pendingWb = none ∧
      c6.pc = (if c5.regs.X4 + 0xffffffff#32 != 0#32 then 0x0a58#32 else 0x0b8c#32) ∧
      c6.regs.X1 = c5.regs.X1 ∧ c6.regs.X2 = c5.regs.X2 ∧ c6.regs.X4 = c5.regs.X4 + 0xffffffff#32 ∧
      c6.regs.X5 = c5.regs.X5 ∧ c6.regs.X6 = c5.regs.X6 ∧ c6.regs.X7 = c5.regs.X7 ∧
      c6.gpioMask = c5.gpioMask ∧ c6.eventMask = c5.eventMask ∧
      c6.regs.X10 = c5.regs.X10 ∧ c6.regs.X11 = c5.regs.X11 ∧ c6.regs.X12 = c5.regs.X12 ∧
      c6.regs.X8 = c5.regs.X8 ∧ c6.regs.X9 = c5.regs.X9 := by
    rcases c5 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hnt5 hnp5 hc5_pc ⊢; subst tr; subst pw; subst pc'
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    let c5' : BioCoreState :=
      ⟨0x0b84#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hD := coreIoExec_of_slBlock4 0 1 0x0b84 [(0x0b84, .imm .addi .x4 .x4 (-1), 4)] c5' im0 []
      c0Swar_dec2.1 hload rfl rfl rfl (by
        dsimp only [SLBlock4Pre, Mini4Pre, execMini4]
        exact ⟨trivial, trivial⟩)
    dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set,
      c5'] at hD
    rcases hD with ⟨hexD, hldD, _, _, _⟩
    simp only [hm1] at hexD
    let cMid : BioCoreState :=
      ⟨0x0b88#32, ⟨x1, x2, x3, x4 + 0xffffffff#32, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14,
        x15⟩,
       gm, em, false, none⟩
    have hexBr := coreIoExec_branch4_tgt 0 0x0b88 1 .x4 .x0 (-304) 4 0x0a58#32 0x0b8c#32 cMid im0
      c0Swar_dec2.2.1 (by decide) rfl hldD rfl rfl rfl
    dsimp only [getSReg, BioRegs.get, cMid] at hexBr
    have hc := hexD.trans hexBr
    simp only [List.cons_append, List.nil_append] at hc
    refine ⟨{ cMid with pc := (if (x4 + 0xffffffff#32 != 0#32) then 0x0a58#32 else 0x0b8c#32) },
      hc, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    dsimp only
  rcases htail with ⟨c6, hex6, hnt6, hnp6, hc6_pc, hc6_x1, hc6_x2, hc6_x4, hc6_x5, hc6_x6, hc6_x7,
    hc6_gm, hc6_em, hc6_m, hc6_f, hc6_g, hc6_uv, hc6_qr⟩
  have hcomp := ((((hex1.trans hex2).trans hex3).trans hex4).trans hex5).trans hex6
  have htr : (((((c0SwarStepTr 0x0a58 ++ c0SwarStepTr 0x0a94) ++ c0SwarStepTr 0x0ad0) ++
      c0SwarStepTr 0x0b0c) ++ c0SwarStepTr 0x0b48) ++ purePcs [0x0b84#32, 0x0b88#32]) =
      c0SwarBlockTr := by simp only [c0SwarBlockTr, List.append_assoc]
  rw [htr] at hcomp
  have hx4 : c5.regs.X4 = c0.regs.X4 := by rw [hc5_x4, hc4_x4, hc3_x4, hc2_x4, hc1_x4]
  have hs1 : SwarRegState.mk c1.regs.X10 c1.regs.X11 c1.regs.X12 c1.regs.X8 c1.regs.X9 =
      divstep2SwarStep ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12, c0.regs.X8, c0.regs.X9⟩ := by
    rw [hc1_m, hc1_f, hc1_g, hc1_uv, hc1_qr]
  have hs2 : SwarRegState.mk c2.regs.X10 c2.regs.X11 c2.regs.X12 c2.regs.X8 c2.regs.X9 =
      divstep2SwarStep (divstep2SwarStep ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12, c0.regs.X8,
        c0.regs.X9⟩) := by
    rw [hc2_m, hc2_f, hc2_g, hc2_uv, hc2_qr, hs1]
  have hs3 : SwarRegState.mk c3.regs.X10 c3.regs.X11 c3.regs.X12 c3.regs.X8 c3.regs.X9 =
      divstep2SwarStep (divstep2SwarStep (divstep2SwarStep ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12,
        c0.regs.X8, c0.regs.X9⟩)) := by
    rw [hc3_m, hc3_f, hc3_g, hc3_uv, hc3_qr, hs2]
  have hs4 : SwarRegState.mk c4.regs.X10 c4.regs.X11 c4.regs.X12 c4.regs.X8 c4.regs.X9 =
      divstep2SwarStep (divstep2SwarStep (divstep2SwarStep (divstep2SwarStep ⟨c0.regs.X10,
        c0.regs.X11, c0.regs.X12, c0.regs.X8, c0.regs.X9⟩))) := by
    rw [hc4_m, hc4_f, hc4_g, hc4_uv, hc4_qr, hs3]
  have hst5 : SwarRegState.mk c5.regs.X10 c5.regs.X11 c5.regs.X12 c5.regs.X8 c5.regs.X9 =
      divstep2SwarN 5 ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12, c0.regs.X8, c0.regs.X9⟩ := by
    rw [hc5_m, hc5_f, hc5_g, hc5_uv, hc5_qr, hs4]; rfl
  exact ⟨c6, hcomp, hnt6, hnp6, by rw [hc6_pc, hx4],
    by rw [hc6_x1, hc5_x1, hc4_x1, hc3_x1, hc2_x1, hc1_x1],
    by rw [hc6_x2, hc5_x2, hc4_x2, hc3_x2, hc2_x2, hc1_x2],
    by rw [hc6_x4, hx4],
    by rw [hc6_x5, hc5_x5, hc4_x5, hc3_x5, hc2_x5, hc1_x5],
    by rw [hc6_x6, hc5_x6, hc4_x6, hc3_x6, hc2_x6, hc1_x6],
    by rw [hc6_x7, hc5_x7, hc4_x7, hc3_x7, hc2_x7, hc1_x7],
    by rw [hc6_gm, hc5_gm, hc4_gm, hc3_gm, hc2_gm, hc1_gm],
    by rw [hc6_em, hc5_em, hc4_em, hc3_em, hc2_em, hc1_em],
    by rw [hc6_m]; exact congrArg SwarRegState.m hst5,
    by rw [hc6_f]; exact congrArg SwarRegState.f0 hst5,
    by rw [hc6_g]; exact congrArg SwarRegState.g0 hst5,
    by rw [hc6_uv]; exact congrArg SwarRegState.uv hst5,
    by rw [hc6_qr]; exact congrArg SwarRegState.qr hst5⟩

private theorem divstep2SwarN_add (a b : Nat) (st : SwarRegState) :
    divstep2SwarN (a + b) st = divstep2SwarN b (divstep2SwarN a st) := by
  induction a generalizing st with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [show k + 1 + b = (k + b) + 1 by omega, divstep2SwarN, divstep2SwarN, ih]

private theorem c0SwarInit_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0a50#32) :
    ∃ c1 : BioCoreState,
      CoreIoExec 0 (purePcs [0x0a50#32, 0x0a52#32, 0x0a54#32])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x0a58#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X4 = c0.regs.X7 ∧
      c1.regs.X5 = c0.regs.X5 ∧ c1.regs.X6 = c0.regs.X6 ∧ c1.regs.X7 = c0.regs.X7 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.regs.X8 = 0x00000001#32 ∧ c1.regs.X9 = 0x00010000#32 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢; subst tr; subst pw; subst pc'
  have h1' : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h16' : (16 : Int64).toBitVec.setWidth 32 <<< 12 = 0x00010000#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x0a50#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hx := coreIoExec_of_slBlock4 0 3 0x0a50 c0SwarInitOps c0' im0 [] c0Swar_dec1.1
    hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c0SwarInitOps, Mini4Pre, execMini4]
      exact ⟨trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0SwarInitOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hx
  rcases hx with ⟨hex, _, _, _, _⟩
  simp only [h1', h0', h16', BitVec.zero_add, BitVec.add_zero, bv32_add_ofNat_sg] at hex
  have htr : [(BitVec.ofNat 32 0x0a50, BioIoOp.pure), (BitVec.ofNat 32 0x0a52, .pure),
      (BitVec.ofNat 32 0x0a54, .pure)] = purePcs [0x0a50#32, 0x0a52#32, 0x0a54#32] := rfl
  rw [htr] at hex
  exact ⟨_, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c0SwarUnpack_exec (cU : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hntU : cU.trapped = false) (hnpU : cU.pendingWb = none)
    (hpcU : cU.pc = 0x0b8c#32) :
    let uv := unpackBiasedUV cU.regs.X8
    let qr := unpackSignedQR cU.regs.X9
    ∃ cF : BioCoreState,
      CoreIoExec 0 (purePcs ([0x0b8c, 0x0b90, 0x0b94, 0x0b98, 0x0b9a, 0x0b9c, 0x0b9e, 0x0ba0,
        0x0ba2, 0x0ba4, 0x0ba6, 0x0ba8, 0x0baa, 0x0bac, 0x0bae, 0x0bb0].map (BitVec.ofNat 32)))
        (fun c im => c = cU ∧ im = im0) (fun c im => c = cF ∧ im = im0) ∧
      cF.trapped = false ∧ cF.pendingWb = none ∧ cF.pc = (cU.regs.X1 &&& ~~~1#32) ∧
      cF.regs.X1 = cU.regs.X1 ∧ cF.regs.X2 = cU.regs.X2 ∧
      cF.regs.X5 = cU.regs.X5 ∧ cF.regs.X6 = cU.regs.X6 ∧ cF.regs.X7 = cU.regs.X7 ∧
      cF.gpioMask = cU.gpioMask ∧ cF.eventMask = cU.eventMask ∧
      cF.regs.X10 = cU.regs.X10 ∧ cF.regs.X11 = cU.regs.X11 ∧ cF.regs.X12 = cU.regs.X12 ∧
      cF.regs.X13 = uv.1 ∧ cF.regs.X8 = uv.2 ∧ cF.regs.X15 = qr.1 ∧ cF.regs.X9 = qr.2 := by
  rcases cU with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hntU hnpU hpcU ⊢; subst tr; subst pw; subst pc'
  have hbh : (393216 : Int64).toBitVec.setWidth 32 <<< 12 = 0x60000000#32 := by decide
  have hb : (6 : Int64).toBitVec.setWidth 32 <<< 12 = 0x00006000#32 := by decide
  have h16n : (16 : Int64).toBitVec.toNat = 16 := by decide
  let cU' : BioCoreState :=
    ⟨0x0b8c#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hA := coreIoExec_of_slBlock4 0 10 0x0b8c c0SwarUnpackAOps cU' im0 [] c0Swar_dec2.2.2.1
    hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c0SwarUnpackAOps, Mini4Pre, execMini4]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0SwarUnpackAOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cU'] at hA
  rcases hA with ⟨hexA, hldA, _, _, _⟩
  simp only [hbh, hb, h16n, bv32_add_ofNat_sg] at hexA
  let u := (((x8 + 0x00006000#32) <<< 16).ushiftRight 16) - 0x00006000#32
  let v := (((x8 - u) + 0x60000000#32).ushiftRight 16) - 0x00006000#32
  let cA : BioCoreState :=
    ⟨0x0ba6#32, ⟨x1, x2, x3, x4, x5, x6, x7, v, x9, x10, x11, x12, u, 0x00006000#32,
      0x60000000#32⟩, gm, em, false, none⟩
  have hB := coreIoExec_of_slBlock4 0 5 0x0ba6 c0SwarUnpackBOps cA im0 [] c0Swar_dec2.2.2.2.1
    hldA rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c0SwarUnpackBOps, Mini4Pre, execMini4]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0SwarUnpackBOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cA] at hB
  rcases hB with ⟨hexB, hldB, _, _, _⟩
  simp only [h16n, BitVec.zero_add, bv32_add_ofNat_sg] at hexB
  let q := (x9 <<< 16).sshiftRight 16
  let r := (x9 - q).sshiftRight 16
  let cB : BioCoreState :=
    ⟨0x0bb0#32, ⟨x1, x2, x3, x4, x5, x6, x7, v, r, x10, x11, x12, u, 0x00006000#32, q⟩,
     gm, em, false, none⟩
  have hexR := coreIoExec_jalr4 0 0x0bb0 .x1 cB im0 c0Swar_dec2.2.2.2.2.1 hldB rfl rfl rfl
  dsimp only [getSReg, BioRegs.get, cB] at hexR
  have hc := (hexA.trans hexB).trans hexR
  have htr : ([(BitVec.ofNat 32 0x0b8c, BioIoOp.pure), (BitVec.ofNat 32 0x0b90, .pure),
      (BitVec.ofNat 32 0x0b94, .pure), (BitVec.ofNat 32 0x0b98, .pure),
      (BitVec.ofNat 32 0x0b9a, .pure), (BitVec.ofNat 32 0x0b9c, .pure),
      (BitVec.ofNat 32 0x0b9e, .pure), (BitVec.ofNat 32 0x0ba0, .pure),
      (BitVec.ofNat 32 0x0ba2, .pure), (BitVec.ofNat 32 0x0ba4, .pure)] ++
      [(BitVec.ofNat 32 0x0ba6, .pure), (BitVec.ofNat 32 0x0ba8, .pure),
      (BitVec.ofNat 32 0x0baa, .pure), (BitVec.ofNat 32 0x0bac, .pure),
      (BitVec.ofNat 32 0x0bae, .pure)]) ++ [(0x0bb0#32, .pure)] =
      purePcs ([0x0b8c, 0x0b90, 0x0b94, 0x0b98, 0x0b9a, 0x0b9c, 0x0b9e, 0x0ba0, 0x0ba2, 0x0ba4,
        0x0ba6, 0x0ba8, 0x0baa, 0x0bac, 0x0bae, 0x0bb0].map (BitVec.ofNat 32)) := rfl
  rw [htr] at hc
  dsimp only [unpackBiasedUV, unpackSignedQR]
  exact ⟨_, hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c0SwarHalf_exec (nBlocks : Nat) (hnb : nBlocks = 2 ∨ nBlocks = 3)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0a50#32) (hx7 : c0.regs.X7 = BitVec.ofNat 32 nBlocks) :
    let h := divstepsSwarHalf (5 * nBlocks) c0.regs.X10 c0.regs.X11 c0.regs.X12
    ∃ c1 : BioCoreState,
      CoreIoExec 0 (c0SwarHalfTr nBlocks)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X5 = c0.regs.X5 ∧ c1.regs.X6 = c0.regs.X6 ∧ c1.regs.X7 = c0.regs.X7 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask ∧
      c1.regs.X10 = h.m ∧ c1.regs.X11 = h.f0 ∧ c1.regs.X12 = h.g0 ∧
      c1.regs.X13 = h.u ∧ c1.regs.X8 = h.v ∧ c1.regs.X15 = h.q ∧ c1.regs.X9 = h.r := by
  rcases c0SwarInit_exec c0 im0 hload hnt hnp hpc with ⟨c1, hex0, hnt1, hnp1, hc1_pc, hc1_x1,
    hc1_x2, hc1_x4, hc1_x5, hc1_x6, hc1_x7, hc1_gm, hc1_em, hc1_m, hc1_f, hc1_g, hc1_uv, hc1_qr⟩
  rcases hnb with rfl | rfl
  · -- `nBlocks = 2` (10 divsteps)
    rcases c0SwarBlock_exec c1 im0 hload hnt1 hnp1 hc1_pc with
      ⟨c2, hex1, hnt2, hnp2, hc2_pc, hc2_x1, hc2_x2, hc2_x4, hc2_x5, hc2_x6, hc2_x7, hc2_gm, hc2_em,
       hc2_m, hc2_f, hc2_g, hc2_uv, hc2_qr⟩
    rw [hc1_x4, hx7] at hc2_pc hc2_x4
    rw [show (2#32 + 0xffffffff#32 : BitVec 32) = 1#32 from by decide] at hc2_pc hc2_x4
    rw [show (if (1#32 != 0#32) then (0x0a58#32 : BitVec 32) else 0x0b8c#32) =
      0x0a58#32 from rfl] at hc2_pc
    rcases c0SwarBlock_exec c2 im0 hload hnt2 hnp2 hc2_pc with
      ⟨c3, hex2, hnt3, hnp3, hc3_pc, hc3_x1, hc3_x2, _, hc3_x5, hc3_x6, hc3_x7, hc3_gm, hc3_em,
       hc3_m, hc3_f, hc3_g, hc3_uv, hc3_qr⟩
    rw [hc2_x4] at hc3_pc
    rw [show (1#32 + 0xffffffff#32 : BitVec 32) = 0#32 from by decide] at hc3_pc
    rw [show (if (0#32 != 0#32) then (0x0a58#32 : BitVec 32) else 0x0b8c#32) =
      0x0b8c#32 from rfl] at hc3_pc
    rcases c0SwarUnpack_exec c3 im0 hload hnt3 hnp3 hc3_pc with
      ⟨cF, hexU, hntF, hnpF, hcF_pc, hcF_x1, hcF_x2, hcF_x5, hcF_x6, hcF_x7, hcF_gm, hcF_em,
       hcF_m, hcF_f, hcF_g, hcF_u, hcF_v, hcF_q, hcF_r⟩
    have hcomp := ((hex0.trans hex1).trans hex2).trans hexU
    have htr : (((purePcs [0x0a50#32, 0x0a52#32, 0x0a54#32] ++ c0SwarBlockTr) ++ c0SwarBlockTr) ++
        purePcs ([0x0b8c, 0x0b90, 0x0b94, 0x0b98, 0x0b9a, 0x0b9c, 0x0b9e, 0x0ba0, 0x0ba2, 0x0ba4,
          0x0ba6, 0x0ba8, 0x0baa, 0x0bac, 0x0bae, 0x0bb0].map (BitVec.ofNat 32))) =
        c0SwarHalfTr 2 := by
      simp only [c0SwarHalfTr, List.replicate, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.append_assoc]
    rw [htr] at hcomp
    have hst10 : SwarRegState.mk c3.regs.X10 c3.regs.X11 c3.regs.X12 c3.regs.X8 c3.regs.X9 =
        divstep2SwarN (5 * 2) ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12, 0x00000001#32,
          0x00010000#32⟩ := by
      rw [show (5 * 2 : Nat) = 5 + 5 from rfl, divstep2SwarN_add]
      have hs2 : SwarRegState.mk c2.regs.X10 c2.regs.X11 c2.regs.X12 c2.regs.X8 c2.regs.X9 =
          divstep2SwarN 5 ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12, 0x00000001#32,
            0x00010000#32⟩ := by
        rw [hc2_m, hc2_f, hc2_g, hc2_uv, hc2_qr, hc1_m, hc1_f, hc1_g, hc1_uv, hc1_qr]
      rw [hc3_m, hc3_f, hc3_g, hc3_uv, hc3_qr, hs2]
    have hm10 : c3.regs.X10 = (divstep2SwarN (5 * 2) ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12,
        0x00000001#32, 0x00010000#32⟩).m := congrArg SwarRegState.m hst10
    have hf10 : c3.regs.X11 = (divstep2SwarN (5 * 2) ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12,
        0x00000001#32, 0x00010000#32⟩).f0 := congrArg SwarRegState.f0 hst10
    have hg10 : c3.regs.X12 = (divstep2SwarN (5 * 2) ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12,
        0x00000001#32, 0x00010000#32⟩).g0 := congrArg SwarRegState.g0 hst10
    have huv10 : c3.regs.X8 = (divstep2SwarN (5 * 2) ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12,
        0x00000001#32, 0x00010000#32⟩).uv := congrArg SwarRegState.uv hst10
    have hqr10 : c3.regs.X9 = (divstep2SwarN (5 * 2) ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12,
        0x00000001#32, 0x00010000#32⟩).qr := congrArg SwarRegState.qr hst10
    dsimp only [divstepsSwarHalf]
    have hx1 : c3.regs.X1 = c0.regs.X1 := by rw [hc3_x1, hc2_x1, hc1_x1]
    exact ⟨cF, hcomp, hntF, hnpF, by rw [hcF_pc, hx1], by rw [hcF_x1, hx1],
      by rw [hcF_x2, hc3_x2, hc2_x2, hc1_x2], by rw [hcF_x5, hc3_x5, hc2_x5, hc1_x5],
      by rw [hcF_x6, hc3_x6, hc2_x6, hc1_x6], by rw [hcF_x7, hc3_x7, hc2_x7, hc1_x7],
      by rw [hcF_gm, hc3_gm, hc2_gm, hc1_gm], by rw [hcF_em, hc3_em, hc2_em, hc1_em],
      by rw [hcF_m, hm10], by rw [hcF_f, hf10], by rw [hcF_g, hg10],
      by rw [hcF_u, huv10], by rw [hcF_v, huv10], by rw [hcF_q, hqr10], by rw [hcF_r, hqr10]⟩
  · -- `nBlocks = 3` (15 divsteps)
    rcases c0SwarBlock_exec c1 im0 hload hnt1 hnp1 hc1_pc with
      ⟨c2, hex1, hnt2, hnp2, hc2_pc, hc2_x1, hc2_x2, hc2_x4, hc2_x5, hc2_x6, hc2_x7, hc2_gm, hc2_em,
       hc2_m, hc2_f, hc2_g, hc2_uv, hc2_qr⟩
    rw [hc1_x4, hx7] at hc2_pc hc2_x4
    rw [show (3#32 + 0xffffffff#32 : BitVec 32) = 2#32 from by decide] at hc2_pc hc2_x4
    rw [show (if (2#32 != 0#32) then (0x0a58#32 : BitVec 32) else 0x0b8c#32) =
      0x0a58#32 from rfl] at hc2_pc
    rcases c0SwarBlock_exec c2 im0 hload hnt2 hnp2 hc2_pc with
      ⟨c3, hex2, hnt3, hnp3, hc3_pc, hc3_x1, hc3_x2, hc3_x4, hc3_x5, hc3_x6, hc3_x7, hc3_gm, hc3_em,
       hc3_m, hc3_f, hc3_g, hc3_uv, hc3_qr⟩
    rw [hc2_x4] at hc3_pc hc3_x4
    rw [show (2#32 + 0xffffffff#32 : BitVec 32) = 1#32 from by decide] at hc3_pc hc3_x4
    rw [show (if (1#32 != 0#32) then (0x0a58#32 : BitVec 32) else 0x0b8c#32) =
      0x0a58#32 from rfl] at hc3_pc
    rcases c0SwarBlock_exec c3 im0 hload hnt3 hnp3 hc3_pc with
      ⟨c4, hex3, hnt4, hnp4, hc4_pc, hc4_x1, hc4_x2, _, hc4_x5, hc4_x6, hc4_x7, hc4_gm, hc4_em,
       hc4_m, hc4_f, hc4_g, hc4_uv, hc4_qr⟩
    rw [hc3_x4] at hc4_pc
    rw [show (1#32 + 0xffffffff#32 : BitVec 32) = 0#32 from by decide] at hc4_pc
    rw [show (if (0#32 != 0#32) then (0x0a58#32 : BitVec 32) else 0x0b8c#32) =
      0x0b8c#32 from rfl] at hc4_pc
    rcases c0SwarUnpack_exec c4 im0 hload hnt4 hnp4 hc4_pc with
      ⟨cF, hexU, hntF, hnpF, hcF_pc, hcF_x1, hcF_x2, hcF_x5, hcF_x6, hcF_x7, hcF_gm, hcF_em,
       hcF_m, hcF_f, hcF_g, hcF_u, hcF_v, hcF_q, hcF_r⟩
    have hcomp := (((hex0.trans hex1).trans hex2).trans hex3).trans hexU
    have htr : ((((purePcs [0x0a50#32, 0x0a52#32, 0x0a54#32] ++ c0SwarBlockTr) ++ c0SwarBlockTr) ++
        c0SwarBlockTr) ++
        purePcs ([0x0b8c, 0x0b90, 0x0b94, 0x0b98, 0x0b9a, 0x0b9c, 0x0b9e, 0x0ba0, 0x0ba2, 0x0ba4,
          0x0ba6, 0x0ba8, 0x0baa, 0x0bac, 0x0bae, 0x0bb0].map (BitVec.ofNat 32))) =
        c0SwarHalfTr 3 := by
      simp only [c0SwarHalfTr, List.replicate, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.append_assoc]
    rw [htr] at hcomp
    have hst15 : SwarRegState.mk c4.regs.X10 c4.regs.X11 c4.regs.X12 c4.regs.X8 c4.regs.X9 =
        divstep2SwarN (5 * 3) ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12, 0x00000001#32,
          0x00010000#32⟩ := by
      rw [show (5 * 3 : Nat) = 5 + 5 + 5 from rfl, divstep2SwarN_add, divstep2SwarN_add]
      have hs2 : SwarRegState.mk c2.regs.X10 c2.regs.X11 c2.regs.X12 c2.regs.X8 c2.regs.X9 =
          divstep2SwarN 5 ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12, 0x00000001#32,
            0x00010000#32⟩ := by
        rw [hc2_m, hc2_f, hc2_g, hc2_uv, hc2_qr, hc1_m, hc1_f, hc1_g, hc1_uv, hc1_qr]
      have hs3 : SwarRegState.mk c3.regs.X10 c3.regs.X11 c3.regs.X12 c3.regs.X8 c3.regs.X9 =
          divstep2SwarN 5 (divstep2SwarN 5 ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12, 0x00000001#32,
            0x00010000#32⟩) := by
        rw [hc3_m, hc3_f, hc3_g, hc3_uv, hc3_qr, hs2]
      rw [hc4_m, hc4_f, hc4_g, hc4_uv, hc4_qr, hs3]
    have hm15 : c4.regs.X10 = (divstep2SwarN (5 * 3) ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12,
        0x00000001#32, 0x00010000#32⟩).m := congrArg SwarRegState.m hst15
    have hf15 : c4.regs.X11 = (divstep2SwarN (5 * 3) ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12,
        0x00000001#32, 0x00010000#32⟩).f0 := congrArg SwarRegState.f0 hst15
    have hg15 : c4.regs.X12 = (divstep2SwarN (5 * 3) ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12,
        0x00000001#32, 0x00010000#32⟩).g0 := congrArg SwarRegState.g0 hst15
    have huv15 : c4.regs.X8 = (divstep2SwarN (5 * 3) ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12,
        0x00000001#32, 0x00010000#32⟩).uv := congrArg SwarRegState.uv hst15
    have hqr15 : c4.regs.X9 = (divstep2SwarN (5 * 3) ⟨c0.regs.X10, c0.regs.X11, c0.regs.X12,
        0x00000001#32, 0x00010000#32⟩).qr := congrArg SwarRegState.qr hst15
    dsimp only [divstepsSwarHalf]
    have hx1 : c4.regs.X1 = c0.regs.X1 := by rw [hc4_x1, hc3_x1, hc2_x1, hc1_x1]
    exact ⟨cF, hcomp, hntF, hnpF, by rw [hcF_pc, hx1], by rw [hcF_x1, hx1],
      by rw [hcF_x2, hc4_x2, hc3_x2, hc2_x2, hc1_x2], by rw [hcF_x5, hc4_x5, hc3_x5, hc2_x5,
        hc1_x5],
      by rw [hcF_x6, hc4_x6, hc3_x6, hc2_x6, hc1_x6], by rw [hcF_x7, hc4_x7, hc3_x7, hc2_x7,
        hc1_x7],
      by rw [hcF_gm, hc4_gm, hc3_gm, hc2_gm, hc1_gm], by rw [hcF_em, hc4_em, hc3_em, hc2_em,
        hc1_em],
      by rw [hcF_m, hm15], by rw [hcF_f, hf15], by rw [hcF_g, hg15],
      by rw [hcF_u, huv15], by rw [hcF_v, huv15], by rw [hcF_q, hqr15], by rw [hcF_r, hqr15]⟩

private theorem c0DivProl_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0bb4#32) (h100 : isCoreStackAddr 0 (c0.regs.X2 + 100#32)) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0 (purePcs [0x0bb4#32, 0x0bb8#32])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X2 + 100#32).extractLsb' 2 10) c0.regs.X1 ∧
      coreImemLoaded 0 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x0a50#32 ∧ c1.regs.X1 = 0x0bba#32 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X7 = c0.regs.X7 ∧ c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 ∧
      c1.regs.X12 = c0.regs.X12 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h100 ⊢; subst tr; subst pw; subst pc'
  have h100' : (100 : Int64).toBitVec.setWidth 32 = 100#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x0bb4#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hS := coreIoExec_of_slBlock4 0 1 0x0bb4 [(0x0bb4, .sw .x1 .x2 100, 4)] c0' im0 []
    c0Swar_dec2.2.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
      rw [h100']; exact ⟨h100, trivial⟩)
  dsimp only [evalSLBlock4, execMini4, getSReg, BioRegs.get, c0'] at hS
  rcases hS with ⟨hexS, hld1, _, _, _⟩
  simp only [h100'] at hexS hld1
  let cA : BioCoreState :=
    ⟨0x0bb8#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  let im1 := im0.writeWord ((x2 + 100#32).extractLsb' 2 10) x1
  have hexJ := coreIoExec_jal4_tgt 0 0x0bb8 .x1 (-360) 2 0x0bba#32 0x0a50#32 cA im1
    c0Swar_dec2.2.2.2.2.2.2.1 rfl (by decide) hld1 rfl rfl rfl
  have hc := hexS.trans hexJ
  have htr : [(BitVec.ofNat 32 0x0bb4, BioIoOp.pure)] ++ [(0x0bb8#32, .pure)] =
      purePcs [0x0bb4#32, 0x0bb8#32] := rfl
  rw [htr] at hc
  exact ⟨_, im1, hc, rfl, hld1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c0DivMid_exec (c2 : BioCoreState) (im1 : Imem)
    (hld1 : coreImemLoaded 0 im1) (hnt2 : c2.trapped = false) (hnp2 : c2.pendingWb = none)
    (hpc2 : c2.pc = 0x0bba#32) :
    ∃ c3 : BioCoreState,
      CoreIoExec 0 (purePcs [0x0bba#32, 0x0bbc#32, 0x0bbe#32, 0x0bc0#32, 0x0bc2#32])
        (fun c im => c = c2 ∧ im = im1) (fun c im => c = c3 ∧ im = im1) ∧
      c3.trapped = false ∧ c3.pendingWb = none ∧ c3.pc = 0x0a50#32 ∧ c3.regs.X1 = 0x0bc4#32 ∧
      c3.regs.X2 = c2.regs.X2 ∧ c3.regs.X7 = c2.regs.X7 ∧
      c3.regs.X10 = c2.regs.X10 ∧ c3.regs.X11 = c2.regs.X11 ∧ c3.regs.X12 = c2.regs.X12 ∧
      c3.gpioMask = c2.regs.X13 ∧ c3.eventMask = c2.regs.X8 ∧
      c3.regs.X5 = c2.regs.X15 ∧ c3.regs.X6 = c2.regs.X9 := by
  rcases c2 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt2 hnp2 hpc2 ⊢; subst tr; subst pw; subst pc'
  let c2' : BioCoreState :=
    ⟨0x0bba#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hM := coreIoExec_of_slBlock4 0 4 0x0bba c0DivMidOps c2' im1 []
    c0Swar_dec2.2.2.2.2.2.2.2.1 hld1 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c0DivMidOps, Mini4Pre, execMini4]
      exact ⟨trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0DivMidOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c2'] at hM
  rcases hM with ⟨hexM, hldM, _, _, _⟩
  simp only [BitVec.zero_add, bv32_add_ofNat_sg] at hexM
  let cM : BioCoreState :=
    ⟨0x0bc2#32, ⟨x1, x2, x3, x4, x15, x9, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     x13, x8, false, none⟩
  have hexJ := coreIoExec_jal4_tgt 0 0x0bc2 .x1 (-370) 2 0x0bc4#32 0x0a50#32 cM im1
    c0Swar_dec2.2.2.2.2.2.2.2.2.1 rfl (by decide) hldM rfl rfl rfl
  have hc := hexM.trans hexJ
  have htr : [(BitVec.ofNat 32 0x0bba, BioIoOp.pure), (BitVec.ofNat 32 0x0bbc, .pure),
      (BitVec.ofNat 32 0x0bbe, .pure), (BitVec.ofNat 32 0x0bc0, .pure)] ++ [(0x0bc2#32, .pure)] =
      purePcs [0x0bba#32, 0x0bbc#32, 0x0bbe#32, 0x0bc0#32, 0x0bc2#32] := rfl
  rw [htr] at hc
  exact ⟨_, hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c0DivMul_exec (c4 : BioCoreState) (im1 : Imem)
    (hld1 : coreImemLoaded 0 im1) (hnt4 : c4.trapped = false) (hnp4 : c4.pendingWb = none)
    (hpc4 : c4.pc = 0x0bc4#32) (h100_4 : isLocalWordAddr (c4.regs.X2 + 100#32)) :
    ∃ c5 : BioCoreState,
      CoreIoExec 0 (purePcs ([0x0bc4, 0x0bc8, 0x0bcc, 0x0bd0, 0x0bd4, 0x0bd6, 0x0bd8, 0x0bdc,
        0x0be0, 0x0be4, 0x0be8, 0x0bea, 0x0bec, 0x0bee, 0x0bf0, 0x0bf2].map (BitVec.ofNat 32)))
        (fun c im => c = c4 ∧ im = im1) (fun c im => c = c5 ∧ im = im1) ∧
      c5.trapped = false ∧ c5.pendingWb = none ∧
      c5.pc = (im1.readWord ((c4.regs.X2 + 100#32).extractLsb' 2 10) &&& ~~~1#32) ∧
      c5.regs.X1 = im1.readWord ((c4.regs.X2 + 100#32).extractLsb' 2 10) ∧
      c5.regs.X2 = c4.regs.X2 ∧ c5.regs.X7 = c4.regs.X7 ∧ c5.regs.X10 = c4.regs.X10 ∧
      c5.regs.X8 = c4.regs.X13 * c4.gpioMask + c4.regs.X8 * c4.regs.X5 ∧
      c5.regs.X9 = c4.regs.X13 * c4.eventMask + c4.regs.X8 * c4.regs.X6 ∧
      c5.regs.X5 = c4.regs.X9 * c4.regs.X5 + c4.regs.X15 * c4.gpioMask ∧
      c5.regs.X6 = c4.regs.X9 * c4.regs.X6 + c4.regs.X15 * c4.eventMask := by
  rcases c4 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt4 hnp4 hpc4 h100_4 ⊢; subst tr; subst pw; subst pc'
  have h100' : (100 : Int64).toBitVec.setWidth 32 = 100#32 := by decide
  let c4' : BioCoreState :=
    ⟨0x0bc4#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hA := coreIoExec_of_slBlock4 0 8 0x0bc4 c0DivMulAOps c4' im1 []
    c0Swar_dec2.2.2.2.2.2.2.2.2.2.1 hld1 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c0DivMulAOps, Mini4Pre, execMini4]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0DivMulAOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c4'] at hA
  rcases hA with ⟨hexA, hldA, _, _, _⟩
  simp only [bv32_add_ofNat_sg] at hexA
  let cA : BioCoreState :=
    ⟨0x0be0#32, ⟨x1, x2, x15 * em, x13 * em + x8 * x6, x5, x9 * x6, x7, x8, x9, x10, x8 * x6,
      x12, x13, x13 * gm + x8 * x5, x15⟩, gm, em, false, none⟩
  have hB := coreIoExec_of_slBlock4 0 7 0x0be0 c0DivMulBOps cA im1 []
    c0Swar_dec2.2.2.2.2.2.2.2.2.2.2.1 hldA rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c0DivMulBOps, Mini4Pre, execMini4, evalBinOp4,
        getSReg, setSReg, BioRegs.get, BioRegs.set, cA]
      rw [h100']; exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, h100_4, trivial⟩)
  dsimp only [evalSLBlock4, c0DivMulBOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cA] at hB
  rcases hB with ⟨hexB, hldB, _, _, _⟩
  simp only [h100', BitVec.zero_add, bv32_add_ofNat_sg] at hexB
  let cB : BioCoreState :=
    ⟨0x0bf2#32, ⟨im1.readWord ((x2 + 100#32).extractLsb' 2 10), x2, x15 * em, x13 * em + x8 * x6,
      x9 * x5 + x15 * gm, x9 * x6 + x15 * em, x7, x13 * gm + x8 * x5, x13 * em + x8 * x6,
      x10, x15 * gm, x12, x13, x13 * gm + x8 * x5, x15⟩, gm, em, false, none⟩
  have hexR :=
    coreIoExec_jalr4 0 0x0bf2 .x1 cB im1 c0Swar_dec2.2.2.2.2.2.2.2.2.2.2.2 hldB rfl rfl rfl
  dsimp only [getSReg, BioRegs.get, cB] at hexR
  have hc := (hexA.trans hexB).trans hexR
  have htr : ([(BitVec.ofNat 32 0x0bc4, BioIoOp.pure), (BitVec.ofNat 32 0x0bc8, .pure),
      (BitVec.ofNat 32 0x0bcc, .pure), (BitVec.ofNat 32 0x0bd0, .pure),
      (BitVec.ofNat 32 0x0bd4, .pure), (BitVec.ofNat 32 0x0bd6, .pure),
      (BitVec.ofNat 32 0x0bd8, .pure), (BitVec.ofNat 32 0x0bdc, .pure)] ++
      [(BitVec.ofNat 32 0x0be0, .pure), (BitVec.ofNat 32 0x0be4, .pure),
      (BitVec.ofNat 32 0x0be8, .pure), (BitVec.ofNat 32 0x0bea, .pure),
      (BitVec.ofNat 32 0x0bec, .pure), (BitVec.ofNat 32 0x0bee, .pure),
      (BitVec.ofNat 32 0x0bf0, .pure)]) ++ [(0x0bf2#32, .pure)] =
      purePcs ([0x0bc4, 0x0bc8, 0x0bcc, 0x0bd0, 0x0bd4, 0x0bd6, 0x0bd8, 0x0bdc,
        0x0be0, 0x0be4, 0x0be8, 0x0bea, 0x0bec, 0x0bee, 0x0bf0, 0x0bf2].map (BitVec.ofNat 32)) :=
          rfl
  rw [htr] at hc
  exact ⟨_, hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public section

/-- **Core 0 `divsteps_n` (`0x0bb4 -> ret`, `nBlocks ∈ {2, 3}`, Zero-Kraken-TCB).** -/
theorem divsteps_n_c0_exec (nBlocks : Nat) (hnb : nBlocks = 2 ∨ nBlocks = 3)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0bb4#32) (hx7 : c0.regs.X7 = BitVec.ofNat 32 nBlocks)
    (hspLo : coreStackBase 0 ≤ c0.regs.X2.toNat) (hspHi : c0.regs.X2.toNat + 104 ≤ 0x1000)
    (hspAl : c0.regs.X2.toNat % 4 = 0) :
    let res := divstepsN_bv32 nBlocks c0.regs.X10 c0.regs.X11 c0.regs.X12
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0 (c0DivstepsNTr nBlocks)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X2 + 100#32).extractLsb' 2 10) c0.regs.X1 ∧
      coreImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (c0.regs.X2.toNat / 4 + 25) (c0.regs.X2.toNat / 4 + 26) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X7 = c0.regs.X7 ∧
      c1.regs.X10 = res.1 ∧ c1.regs.X8 = res.2.1 ∧ c1.regs.X9 = res.2.2.1 ∧
      c1.regs.X5 = res.2.2.2.1 ∧ c1.regs.X6 = res.2.2.2.2 := by
  have h100 : isCoreStackAddr 0 (c0.regs.X2 + 100#32) :=
    isCoreStackAddr_ofs_sg 0 c0.regs.X2 100 hspLo (by omega) hspAl (by decide)
  have h100i : ((c0.regs.X2 + 100#32).extractLsb' 2 10).toNat = c0.regs.X2.toNat / 4 + 25 := by
    have := bv32_idx_ofs_sg c0.regs.X2 25 (by omega) hspAl
    rwa [show BitVec.ofNat 32 (4 * 25) = 100#32 from rfl] at this
  rcases c0DivProl_exec c0 im0 hload hnt hnp hpc h100 with
    ⟨c1, im1, hexP, him1, hld1, hnt1, hnp1, hc1_pc, hc1_x1, hc1_x2, hc1_x7,
     hc1_x10, hc1_x11, hc1_x12⟩
  rcases c0SwarHalf_exec nBlocks hnb c1 im1 hld1 hnt1 hnp1 hc1_pc (by rw [hc1_x7]; exact hx7) with
    ⟨c2, hexH1, hnt2, hnp2, hc2_pc, _, hc2_x2, _, _, hc2_x7, _, _, hc2_m, hc2_f, hc2_g, hc2_u,
     hc2_v, hc2_q, hc2_r⟩
  rw [hc1_x1] at hc2_pc
  have hc2_pc' : c2.pc = 0x0bba#32 := by rw [hc2_pc]; decide
  rcases c0DivMid_exec c2 im1 hld1 hnt2 hnp2 hc2_pc' with
    ⟨c3, hexM, hnt3, hnp3, hc3_pc, hc3_x1, hc3_x2, hc3_x7, hc3_m, hc3_f, hc3_g,
     hc3_u1, hc3_v1, hc3_q1, hc3_r1⟩
  rcases c0SwarHalf_exec nBlocks hnb c3 im1 hld1 hnt3 hnp3 hc3_pc
    (by rw [hc3_x7, hc2_x7, hc1_x7]; exact hx7) with
    ⟨c4, hexH2, hnt4, hnp4, hc4_pc, _, hc4_x2, hc4_q1, hc4_r1, hc4_x7, hc4_u1, hc4_v1,
     hc4_m, _, _, hc4_u2, hc4_v2, hc4_q2, hc4_r2⟩
  rw [hc3_x1] at hc4_pc
  have hc4_pc' : c4.pc = 0x0bc4#32 := by rw [hc4_pc]; decide
  have hc4_sp : c4.regs.X2 = c0.regs.X2 := by rw [hc4_x2, hc3_x2, hc2_x2, hc1_x2]
  rcases c0DivMul_exec c4 im1 hld1 hnt4 hnp4 hc4_pc'
    (by rw [hc4_sp]; exact ⟨h100.2.1, h100.2.2⟩) with
    ⟨c5, hexF, hnt5, hnp5, hc5_pc, hc5_x1, hc5_x2, hc5_x7, hc5_m, hc5_u, hc5_v, hc5_q, hc5_r⟩
  have hcomp := (((hexP.trans hexH1).trans hexM).trans hexH2).trans hexF
  have htr : ((((purePcs [0x0bb4#32, 0x0bb8#32] ++ c0SwarHalfTr nBlocks) ++
      purePcs [0x0bba#32, 0x0bbc#32, 0x0bbe#32, 0x0bc0#32, 0x0bc2#32]) ++ c0SwarHalfTr nBlocks) ++
      purePcs ([0x0bc4, 0x0bc8, 0x0bcc, 0x0bd0, 0x0bd4, 0x0bd6, 0x0bd8, 0x0bdc, 0x0be0, 0x0be4,
        0x0be8, 0x0bea, 0x0bec, 0x0bee, 0x0bf0, 0x0bf2].map (BitVec.ofNat 32))) =
      c0DivstepsNTr nBlocks := by simp only [c0DivstepsNTr, List.append_assoc]
  rw [htr] at hcomp
  have hra1 : im1.readWord ((c0.regs.X2 + 100#32).extractLsb' 2 10) = c0.regs.X1 := by
    rw [him1]; exact readWord_writeWord_eq_sg _ _ _
  have hag : imemAgreeOutside im0 im1 (c0.regs.X2.toNat / 4 + 25) (c0.regs.X2.toNat / 4 + 26) := by
    rw [him1]; exact imemAgreeOutside_writeWord (by omega) (by omega) _
  dsimp only [divstepsN_bv32]
  rw [hc1_x10, hc1_x11, hc1_x12] at hc2_m hc2_f hc2_g hc2_u hc2_v hc2_q hc2_r
  rw [hc3_m, hc3_f, hc3_g, hc2_m, hc2_f, hc2_g] at hc4_m hc4_u2 hc4_v2 hc4_q2 hc4_r2
  exact ⟨c5, im1, hcomp, him1, hld1, hag, hnt5, hnp5,
    by rw [hc5_pc, hc4_sp, hra1], by rw [hc5_x1, hc4_sp, hra1],
    by rw [hc5_x2, hc4_sp], by rw [hc5_x7, hc4_x7, hc3_x7, hc2_x7, hc1_x7],
    by rw [hc5_m, hc4_m],
    by rw [hc5_u, hc4_u2, hc4_u1, hc3_u1, hc2_u, hc4_v2, hc4_q1, hc3_q1, hc2_q],
    by rw [hc5_v, hc4_u2, hc4_v1, hc3_v1, hc2_v, hc4_v2, hc4_r1, hc3_r1, hc2_r],
    by rw [hc5_q, hc4_r2, hc4_q1, hc3_q1, hc2_q, hc4_q2, hc4_u1, hc3_u1, hc2_u, BitVec.add_comm],
    by rw [hc5_r, hc4_r2, hc4_r1, hc3_r1, hc2_r, hc4_q2, hc4_v1, hc3_v1, hc2_v, BitVec.add_comm]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
