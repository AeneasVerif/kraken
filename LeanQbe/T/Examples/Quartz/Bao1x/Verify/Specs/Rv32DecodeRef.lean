/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode

public section

/-!
# Plain-Lean RISC-V Decode & RV32C Decompressor Specification
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.Rv32DecodeRef`)

Clean, zero-custom-axiom (`<= std3`, `0` `sorry`, `0` `native_decide`, `0` warnings) reference
specifications and symbolic proofs for the Baochip-1x `VexRiscvAxi4` Fetch→Decode frontend
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode`):

1. **Plain-Lean RISC-V Reference Specs:**
   - `Rv32IsaLegal (ins : BitVec 32) : Bool` and `isDcacheMgmt (ins : BitVec 32) : Bool`
     (`MISC-MEM` `f3 = 5 ∧ rs2 = 0`).
   - `rvcLegal (c : BitVec 16) : Bool` and `rv32ExpandSpec (c : BitVec 16) : BitVec 32`
     (mnemonic-named RV32C expansion matching RISC-V Spec Ch. 16).
   - `Rv32Opcode`, `Rv32Class`, `rv32Classify`, and `ctrlOfClass`.
2. **Pure-Lean Architectural Soundness Theorems:**
     - `rv32ExpandSpec_legal`: every legal 16-bit RV32C halfword expands to a legal 32-bit RV32
     instruction.
   - `rv32Decode_invariants`: for every classified legal instruction:
     `rfWe → rd ≠ 0`, `isAluCompare → srcUseSubLess ∧ ¬src2ForceZero`,
     `isCsr → src1Ctrl ∈ {rs1, urs1}`, `memEn → ¬(memLrsc ∧ memAmo) ∧ (memAmo → memWr)`.
   - `rv32Classify_sound_legal` and `isFenceI_spec`.
3. **Axiom hygiene (`audit_axioms`) (`!isUnsafe` & `<= std3`).**
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.Rv32DecodeRef

/-! ## 1. Plain-Lean RV32 Encoders, Field Extractors & Legal Predicates -/

abbrev opLoad    : BitVec 7 := Arch.VexRiscv.Decode.opLoad
abbrev opMiscMem : BitVec 7 := Arch.VexRiscv.Decode.opMiscMem
abbrev opImm     : BitVec 7 := Arch.VexRiscv.Decode.opImm
abbrev opAuipc   : BitVec 7 := Arch.VexRiscv.Decode.opAuipc
abbrev opStore   : BitVec 7 := Arch.VexRiscv.Decode.opStore
abbrev opAmo     : BitVec 7 := Arch.VexRiscv.Decode.opAmo
abbrev opReg     : BitVec 7 := Arch.VexRiscv.Decode.opReg
abbrev opLui     : BitVec 7 := Arch.VexRiscv.Decode.opLui
abbrev opBranch  : BitVec 7 := Arch.VexRiscv.Decode.opBranch
abbrev opJalr    : BitVec 7 := Arch.VexRiscv.Decode.opJalr
abbrev opJal     : BitVec 7 := Arch.VexRiscv.Decode.opJal
abbrev opSystem  : BitVec 7 := Arch.VexRiscv.Decode.opSystem

@[expose] def encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5)
    (op : BitVec 7) : BitVec 32 :=
  f7 ++ (rs2 ++ (rs1 ++ (f3 ++ (rd ++ op))))

@[expose] def encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5)
    (op : BitVec 7) : BitVec 32 :=
  imm12 ++ (rs1 ++ (f3 ++ (rd ++ op)))

@[expose] def encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) (op : BitVec 7) :
    BitVec 32 :=
  imm12.extractLsb' 5 7 ++ (rs2 ++ (rs1 ++ (f3 ++ (imm12.extractLsb' 0 5 ++ op))))

@[expose] def encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) : BitVec 32 :=
  imm13.extractLsb' 12 1 ++ (imm13.extractLsb' 5 6 ++ (rs2 ++ (rs1 ++ (f3 ++
    (imm13.extractLsb' 1 4 ++ (imm13.extractLsb' 11 1 ++ opBranch))))))

@[expose] def encU (imm20 : BitVec 20) (rd : BitVec 5) (op : BitVec 7) : BitVec 32 :=
  imm20 ++ (rd ++ op)

@[expose] def encJ (imm21 : BitVec 21) (rd : BitVec 5) : BitVec 32 :=
  imm21.extractLsb' 20 1 ++ (imm21.extractLsb' 1 10 ++ (imm21.extractLsb' 11 1 ++
    (imm21.extractLsb' 12 8 ++ (rd ++ opJal))))

/-- Baochip-1x custom DCache management instruction (`MISC-MEM`, `funct3 = 5`, `rs2 = 0`). -/
@[expose] def isDcacheMgmt (ins : BitVec 32) : Bool :=
  (ins.extractLsb' 0 7 == opMiscMem) &&
  (ins.extractLsb' 12 3 == 5#3) &&
  (ins.extractLsb' 20 5 == 0#5)

/-- Canonical RISC-V `FENCE` (`MISC-MEM`, `funct3 = 0`). -/
@[expose] def isFence (ins : BitVec 32) : Bool :=
  (ins.extractLsb' 0 7 == opMiscMem) && (ins.extractLsb' 12 3 == 0#3)

/-- Canonical RISC-V `FENCE.I` (`MISC-MEM`, `funct3 = 1`). -/
@[expose] def isFenceI (ins : BitVec 32) : Bool :=
  (ins.extractLsb' 0 7 == opMiscMem) && (ins.extractLsb' 12 3 == 1#3)

/-- Loose silicon `FENCE.I` match (caveat: distinguishes `FENCE.I` on all legal words via 5 bits:
`ins[3] = 1, ins[4] = 0, ins[5] = 0, ins[12] = 1, ins[14] = 0`). -/
def siliconIsFenceI (ins : BitVec 32) : Bool :=
  (ins &&& 0x00005038#32) == 0x00001008#32

/-- Plain-Lean RV32IMAC + `Zknd`/`Zkne` + `Zicsr` + Sv32 `SFENCE.VMA` + `FENCE`/`FENCE.I` +
privileged instruction legality predicate. -/
@[expose] def Rv32IsaLegal (ins : BitVec 32) : Bool :=
  let op  := ins.extractLsb' 0 7
  let rd  := ins.extractLsb' 7 5
  let f3  := ins.extractLsb' 12 3
  let rs2 := ins.extractLsb' 20 5
  let f7  := ins.extractLsb' 25 7
  let f5  := ins.extractLsb' 27 5
  let f7Z   := f7 == 0#7
  let f7Alt := f7 == 0b0100000#7
  let isLoad  := (op == opLoad) && (f3 == 0#3 || f3 == 1#3 || f3 == 2#3 || f3 == 4#3 || f3 == 5#3)
  let isStore := (op == opStore) && (f3 == 0#3 || f3 == 1#3 || f3 == 2#3)
  let isRegOp := op == opReg
  let isM     := isRegOp && (f7 == 1#7)
  let isAes   := isRegOp && (f3 == 0#3) && (ins.extractLsb' 28 2 == 2#2) && ins.getLsbD 25
  let amoOp   := (op == opAmo) && (f3 == 2#3)
  let isLr    := amoOp && (f5 == 2#5) && (rs2 == 0#5)
  let isSc    := amoOp && (f5 == 3#5)
  let isAmo   := amoOp && (f5 == 0#5 || f5 == 1#5 || f5 == 4#5 || f5 == 8#5 ||
                           f5 == 12#5 || f5 == 16#5 || f5 == 20#5 || f5 == 24#5 || f5 == 28#5)
  let isSys   := op == opSystem
  let isCsr   := isSys && !(f3 == 0#3 || f3 == 4#3)
  let isSf    := isSys && (f3 == 0#3) && (f7 == 9#7) && (rd == 0#5)
  let isU     := (op == opLui) || (op == opAuipc)
  let isJ     := (op == opJal) || ((op == opJalr) && (f3 == 0#3))
  let isBr    := (op == opBranch) && !(f3 == 2#3 || f3 == 3#3)
  let isOpi   := (op == opImm) &&
    (f3 == 0#3 || f3 == 2#3 || f3 == 3#3 || f3 == 4#3 || f3 == 6#3 || f3 == 7#3 ||
     (f3 == 1#3 && f7Z) || (f3 == 5#3 && (f7Z || f7Alt)))
  let isOpr   := isRegOp && (f7Z || (f7Alt && (f3 == 0#3 || f3 == 5#3)))
  let isPriv  := ins == 0x00000073#32 || ins == 0x00100073#32 ||
                 ins == 0x30200073#32 || ins == 0x10200073#32 || ins == 0x10500073#32
  isLoad || isStore || isOpi || isOpr || isM || isAes || isLr || isSc || isAmo ||
  isCsr || isSf || isU || isJ || isBr || isPriv || isFence ins || isFenceI ins

/-! ## 2. RV32C Compressed Legality & Mnemonic-Named Expansion Spec (RISC-V Ch. 16) -/

/-- Plain-Lean RV32C compressed legality predicate (all 27 RV32C instructions). -/
@[expose] def rvcLegal (c : BitVec 16) : Bool :=
  let op    := c.extractLsb' 0 2
  let f3    := c.extractLsb' 13 3
  let b12   := c.getLsbD 12
  let rdNz  := c.extractLsb' 7 5 != 0#5
  let rs2Nz := c.extractLsb' 2 5 != 0#5
  if op == 0#2 then
    if f3 == 0#3 then c.extractLsb' 5 8 != 0#8        -- C.ADDI4SPN (nzuimm != 0)
    else f3 == 2#3 || f3 == 6#3                       -- C.LW, C.SW
  else if op == 1#2 then
    if f3 == 3#3 then (c.extractLsb' 12 1 ++ c.extractLsb' 2 5 != 0#6) && rdNz -- C.ADDI16SP / C.LUI
    -- C.SRLI/SRAI/ANDI/CA-ALU
    else if f3 == 4#3 then (c.extractLsb' 10 2 == 2#2) || !b12
    -- C.NOP/ADDI, C.JAL, C.LI, C.J, C.BEQZ, C.BNEZ
    else true
  else if op == 2#2 then
    if f3 == 0#3 then !b12                            -- C.SLLI (shamt[5] = 0)
    else if f3 == 2#3 then rdNz                       -- C.LWSP (rd != x0)
    else if f3 == 4#3 then b12 || rs2Nz || rdNz       -- C.JR/MV/EBREAK/JALR/ADD
    else f3 == 6#3                                    -- C.SWSP
  else false

/-- Plain-Lean mnemonic-named RV32C 16-bit → 32-bit expansion specification (RISC-V Spec Ch. 16). -/
@[expose] def rv32ExpandSpec (c : BitVec 16) : BitVec 32 :=
  let op    := c.extractLsb' 0 2
  let f3    := c.extractLsb' 13 3
  let b12   := c.extractLsb' 12 1
  let rd    := c.extractLsb' 7 5
  let rs2   := c.extractLsb' 2 5
  let rs1p  := 1#2 ++ c.extractLsb' 7 3
  let rs2p  := 1#2 ++ c.extractLsb' 2 3
  let ciImm     := BitVec.signExtend 12 (b12 ++ rs2)
  let lwImm     := 0#5 ++ (c.extractLsb' 5 1 ++ (c.extractLsb' 10 3 ++ (c.extractLsb' 6 1 ++ 0#2)))
  let jImm21    := BitVec.signExtend 21
    (b12 ++ (c.extractLsb' 8 1 ++ (c.extractLsb' 9 2 ++ (c.extractLsb' 6 1 ++ (c.extractLsb' 7 1 ++
     (c.extractLsb' 2 1 ++ (c.extractLsb' 11 1 ++ (c.extractLsb' 3 3 ++ 0#1))))))))
  let addi4Imm  :=
    0#2 ++ (c.extractLsb' 7 4 ++ (c.extractLsb' 11 2 ++ (c.extractLsb' 5 1 ++ (c.extractLsb' 6 1 ++
      0#2))))
  let addi16Imm := BitVec.signExtend 8
    (b12 ++ (c.extractLsb' 3 2 ++ (c.extractLsb' 5 1 ++ (c.extractLsb' 2 1 ++
      c.extractLsb' 6 1)))) ++ 0#4
  let lwspImm   := 0#4 ++ (c.extractLsb' 2 2 ++ (b12 ++ (c.extractLsb' 4 3 ++ 0#2)))
  let swspImm   := 0#4 ++ (c.extractLsb' 7 2 ++ (c.extractLsb' 9 4 ++ 0#2))
  let bImm13    := BitVec.signExtend 13
    (b12 ++ (c.extractLsb' 5 2 ++ (c.extractLsb' 2 1 ++ (c.extractLsb' 10 2 ++
      (c.extractLsb' 3 2 ++ 0#1)))))
  if op == 0#2 then
    if f3 == 0#3 then encI addi4Imm 2#5 0#3 rs2p opImm          -- C.ADDI4SPN
    else if f3 == 2#3 then encI lwImm rs1p 2#3 rs2p opLoad      -- C.LW
    else encS lwImm rs2p rs1p 2#3 opStore                       -- C.SW
  else if op == 1#2 then
    if f3 == 0#3 then encI ciImm rd 0#3 rd opImm                -- C.NOP / C.ADDI
    else if f3 == 1#3 then encJ jImm21 1#5                      -- C.JAL
    else if f3 == 2#3 then encI ciImm 0#5 0#3 rd opImm          -- C.LI
    else if f3 == 3#3 then
      if rd == 2#5 then encI addi16Imm 2#5 0#3 2#5 opImm        -- C.ADDI16SP
      else encU (BitVec.signExtend 20 (b12 ++ rs2)) rd opLui    -- C.LUI
    else if f3 == 4#3 then
      let sub := c.extractLsb' 10 2
      if sub == 0#2 then encI (0#7 ++ rs2) rs1p 5#3 rs1p opImm            -- C.SRLI
      else if sub == 1#2 then encI (0b0100000#7 ++ rs2) rs1p 5#3 rs1p opImm -- C.SRAI
      else if sub == 2#2 then encI ciImm rs1p 7#3 rs1p opImm              -- C.ANDI
      else
        let c6_5 := c.extractLsb' 5 2
        let caF7 : BitVec 7 := if c6_5 == 0#2 then 0b0100000#7 else 0#7
        let caF3 : BitVec 3 :=
          if c6_5 == 0#2 then 0#3 else if c6_5 == 1#2 then 4#3 else if c6_5 == 2#2 then 6#3 else 7#3
        encR caF7 rs2p rs1p caF3 rs1p opReg                                -- C.SUB/XOR/OR/AND
    else if f3 == 5#3 then encJ jImm21 0#5                      -- C.J
    else encB bImm13 0#5 rs1p (BitVec.zeroExtend 3 (f3.extractLsb' 0 1))  -- C.BEQZ / C.BNEZ
  else if op == 2#2 then
    if f3 == 0#3 then encI (0#7 ++ rs2) rd 1#3 rd opImm         -- C.SLLI
    else if f3 == 2#3 then encI lwspImm 2#5 2#3 rd opLoad       -- C.LWSP
    else if f3 == 4#3 then
      if rs2 == 0#5 then
        if b12 != 0#1 then
          if rd != 0#5 then encI 0#12 rd 0#3 1#5 opJalr         -- C.JALR
          else 0x00100073#32                                    -- C.EBREAK
        else encI 0#12 rd 0#3 0#5 opJalr                        -- C.JR
      else encR 0#7 rs2 (if b12 != 0#1 then rd else 0#5) 0#3 rd opReg -- C.MV / C.ADD
    else encS swspImm rs2 2#5 2#3 opStore                       -- C.SWSP
  else 0#32

/-! ### Generic Symbolic Bitvector Helpers (`<= std3`, Zero Blowup) -/

private theorem bv_cases2 (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have h : x.toNat < 4 := x.isLt
  match hx : x.toNat with
  | 0 => left; exact BitVec.eq_of_toNat_eq hx
  | 1 => right; left; exact BitVec.eq_of_toNat_eq hx
  | 2 => right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 3 => right; right; right; exact BitVec.eq_of_toNat_eq hx
  | _ + 4 => omega

private theorem bv_cases3 (x : BitVec 3) :
    x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨ x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by
  have h : x.toNat < 8 := x.isLt
  match hx : x.toNat with
  | 0 => left; exact BitVec.eq_of_toNat_eq hx
  | 1 => right; left; exact BitVec.eq_of_toNat_eq hx
  | 2 => right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 3 => right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 4 => right; right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 5 => right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 6 => right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 7 => right; right; right; right; right; right; right; exact BitVec.eq_of_toNat_eq hx
  | _ + 8 => omega

private theorem extract_append_lo {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).extractLsb' 0 n = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_append, hi]

private theorem extract_append_hi {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).extractLsb' n m = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hge : ¬(n + i < n) := by omega
  simp [BitVec.getLsbD_append, hi, hge]

private theorem extract_append_ge {m n s len : Nat} (a : BitVec m) (b : BitVec n) (hs : n ≤ s) :
    (a ++ b).extractLsb' s len = a.extractLsb' (s - n) len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hge : ¬(s + i < n) := by omega
  have heq : s + i - n = s - n + i := by omega
  simp [BitVec.getLsbD_append, hi, hge, heq]

private theorem extract_append_lt {m n s len : Nat} (a : BitVec m) (b : BitVec n) (h : s +
  len ≤ n) :
    (a ++ b).extractLsb' s len = b.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hlt : s + i < n := by omega
  simp [BitVec.getLsbD_append, hi, hlt]

private theorem legal_encI_opImm (imm12 : BitVec 12) (rs1 rd : BitVec 5) (f3 : BitVec 3)
    (hf3 : f3 = 0#3 ∨ f3 = 7#3 ∨ (f3 = 1#3 ∧ imm12.extractLsb' 5 7 = 0#7) ∨
           (f3 = 5#3 ∧ (imm12.extractLsb' 5 7 = 0#7 ∨ imm12.extractLsb' 5 7 = 0b0100000#7))) :
    Rv32IsaLegal (encI imm12 rs1 f3 rd opImm) = true := by
  unfold Rv32IsaLegal encI
  have hop : (imm12 ++ (rs1 ++ (f3 ++ (rd ++ opImm)))).extractLsb' 0 7 = opImm := by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lo]
  have hf3e : (imm12 ++ (rs1 ++ (f3 ++ (rd ++ opImm)))).extractLsb' 12 3 = f3 := by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]
  have hf7e : (imm12 ++ (rs1 ++ (f3 ++ (rd ++ opImm)))).extractLsb' 25 7 = imm12.extractLsb' 5 7 :=
    by
    rw [extract_append_ge _ _ (by omega)]
  rw [hop, hf3e, hf7e]
  rcases hf3 with rfl | rfl | ⟨rfl, h7⟩ | ⟨rfl, h7 | h7⟩
  · simp
  · simp
  · simp [h7]
  · simp [h7]
  · simp [h7]

private theorem legal_encI_opLoad (imm12 : BitVec 12) (rs1 rd : BitVec 5) :
    Rv32IsaLegal (encI imm12 rs1 2#3 rd opLoad) = true := by
  unfold Rv32IsaLegal encI
  have hop : (imm12 ++ (rs1 ++ (2#3 ++ (rd ++ opLoad)))).extractLsb' 0 7 = opLoad := by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lo]
  have hf3e : (imm12 ++ (rs1 ++ (2#3 ++ (rd ++ opLoad)))).extractLsb' 12 3 = 2#3 := by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]
  rw [hop, hf3e]; simp

private theorem legal_encS_opStore (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) :
    Rv32IsaLegal (encS imm12 rs2 rs1 2#3 opStore) = true := by
  unfold Rv32IsaLegal encS
  have hop : (imm12.extractLsb' 5 7 ++ (rs2 ++ (rs1 ++ (2#3 ++ (imm12.extractLsb' 0 5 ++
    opStore))))).extractLsb' 0 7 = opStore := by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_lo]
  have hf3e : (imm12.extractLsb' 5 7 ++ (rs2 ++ (rs1 ++ (2#3 ++ (imm12.extractLsb' 0 5 ++
    opStore))))).extractLsb' 12 3 = 2#3 := by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_hi]
  rw [hop, hf3e]; simp

private theorem legal_encI_opJalr (imm12 : BitVec 12) (rs1 rd : BitVec 5) :
    Rv32IsaLegal (encI imm12 rs1 0#3 rd opJalr) = true := by
  unfold Rv32IsaLegal encI
  have hop : (imm12 ++ (rs1 ++ (0#3 ++ (rd ++ opJalr)))).extractLsb' 0 7 = opJalr := by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lo]
  have hf3e : (imm12 ++ (rs1 ++ (0#3 ++ (rd ++ opJalr)))).extractLsb' 12 3 = 0#3 := by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]
  rw [hop, hf3e]; simp

private theorem legal_encJ (imm21 : BitVec 21) (rd : BitVec 5) :
    Rv32IsaLegal (encJ imm21 rd) = true := by
  unfold Rv32IsaLegal encJ
  have hop : (imm21.extractLsb' 20 1 ++ (imm21.extractLsb' 1 10 ++ (imm21.extractLsb' 11 1 ++
      (imm21.extractLsb' 12 8 ++ (rd ++ opJal))))).extractLsb' 0 7 = opJal := by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_lo]
  rw [hop]; simp

private theorem legal_encU_opLui (imm20 : BitVec 20) (rd : BitVec 5) :
    Rv32IsaLegal (encU imm20 rd opLui) = true := by
  unfold Rv32IsaLegal encU
  have hop : (imm20 ++ (rd ++ opLui)).extractLsb' 0 7 = opLui := by
    rw [extract_append_lt _ _ (by omega), extract_append_lo]
  rw [hop]; simp

private theorem legal_encB_eq_ne (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (hf3 : f3 = 0#3 ∨ f3 = 1#3) :
    Rv32IsaLegal (encB imm13 rs2 rs1 f3) = true := by
  unfold Rv32IsaLegal encB
  have hop : (imm13.extractLsb' 12 1 ++ (imm13.extractLsb' 5 6 ++ (rs2 ++ (rs1 ++ (f3 ++
      (imm13.extractLsb' 1 4 ++ (imm13.extractLsb' 11 1 ++
        opBranch))))))).extractLsb' 0 7 = opBranch := by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_lo]
  have hf3e : (imm13.extractLsb' 12 1 ++ (imm13.extractLsb' 5 6 ++ (rs2 ++ (rs1 ++ (f3 ++
      (imm13.extractLsb' 1 4 ++ (imm13.extractLsb' 11 1 ++ opBranch))))))).extractLsb' 12 3 = f3 :=
        by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]
  rw [hop, hf3e]
  rcases hf3 with rfl | rfl <;> simp

private theorem legal_encR_opReg (f7 : BitVec 7) (rs2 rs1 rd : BitVec 5) (f3 : BitVec 3)
    (h : f7 = 0#7 ∨ (f7 = 0b0100000#7 ∧ f3 = 0#3)) :
    Rv32IsaLegal (encR f7 rs2 rs1 f3 rd opReg) = true := by
  unfold Rv32IsaLegal encR
  have hop : (f7 ++ (rs2 ++ (rs1 ++ (f3 ++ (rd ++ opReg))))).extractLsb' 0 7 = opReg := by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_lo]
  have hf3e : (f7 ++ (rs2 ++ (rs1 ++ (f3 ++ (rd ++ opReg))))).extractLsb' 12 3 = f3 := by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_hi]
  have hf7e : (f7 ++ (rs2 ++ (rs1 ++ (f3 ++ (rd ++ opReg))))).extractLsb' 25 7 = f7 := by
    rw [extract_append_hi]
  rw [hop, hf3e, hf7e]
  rcases h with rfl | ⟨rfl, rfl⟩ <;> simp

theorem rv32ExpandSpec_legal (c : BitVec 16) (hLeg : rvcLegal c = true) :
    Rv32IsaLegal (rv32ExpandSpec c) = true := by
    unfold rv32ExpandSpec
    rcases bv_cases2 (c.extractLsb' 0 2) with hop | hop | hop | hop
    · rcases bv_cases3 (c.extractLsb' 13 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
      all_goals try (simp [rvcLegal, hop, hf3] at hLeg; done)
      · simp only [hop, hf3, beq_self_eq_true, ↓reduceIte]
        exact legal_encI_opImm _ _ _ 0#3 (Or.inl rfl)
      · simp only [hop, hf3, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        show (2#3 == 0#3) = false by rfl]
        exact legal_encI_opLoad _ _ _
      · simp only [hop, hf3, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        show (6#3 == 0#3) = false by rfl,
          show (6#3 == 2#3) = false by rfl]
        exact legal_encS_opStore _ _ _
    · rcases bv_cases3 (c.extractLsb' 13 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
      · simp only [hop, hf3, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        show (1#2 == 0#2) = false by rfl]
        exact legal_encI_opImm _ _ _ 0#3 (Or.inl rfl)
      · simp only [hop, hf3, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        show (1#2 == 0#2) = false by rfl,
          show (1#3 == 0#3) = false by rfl]
        exact legal_encJ _ _
      · simp only [hop, hf3, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        show (1#2 == 0#2) = false by rfl,
          show (2#3 == 0#3) = false by rfl, show (2#3 == 1#3) = false by rfl]
        exact legal_encI_opImm _ _ _ 0#3 (Or.inl rfl)
      · simp only [hop, hf3, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        show (1#2 == 0#2) = false by rfl,
          show (3#3 == 0#3) = false by rfl, show (3#3 == 1#3) = false by rfl,
            show (3#3 == 2#3) = false by rfl]
        split
        · exact legal_encI_opImm _ _ _ 0#3 (Or.inl rfl)
        · exact legal_encU_opLui _ _
      · simp only [hop, hf3, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        show (1#2 == 0#2) = false by rfl,
          show (4#3 == 0#3) = false by rfl, show (4#3 == 1#3) = false by rfl,
          show (4#3 == 2#3) = false by rfl, show (4#3 == 3#3) = false by rfl]
        rcases bv_cases2 (c.extractLsb' 10 2) with hsub | hsub | hsub | hsub
        · simp only [hsub, beq_self_eq_true, ↓reduceIte]
          exact legal_encI_opImm _ _ _ 5#3 (Or.inr <| Or.inr <| Or.inr ⟨rfl,
            Or.inl (extract_append_hi _ _)⟩)
        · simp only [hsub, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          show (1#2 == 0#2) = false by rfl]
          exact legal_encI_opImm _ _ _ 5#3 (Or.inr <| Or.inr <| Or.inr ⟨rfl,
            Or.inr (extract_append_hi _ _)⟩)
        · simp only [hsub, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          show (2#2 == 0#2) = false by rfl,
            show (2#2 == 1#2) = false by rfl]
          exact legal_encI_opImm _ _ _ 7#3 (Or.inr <| Or.inl rfl)
        · simp only [hsub, show (3#2 == 0#2) = false by rfl, show (3#2 == 1#2) = false by rfl,
            show (3#2 == 2#2) = false by rfl, Bool.false_eq_true, ↓reduceIte]
          rcases bv_cases2 (c.extractLsb' 5 2) with hc65 | hc65 | hc65 | hc65
          · simp only [hc65, beq_self_eq_true, ↓reduceIte]
            exact legal_encR_opReg _ _ _ _ _ (Or.inr ⟨rfl, rfl⟩)
          · simp only [hc65, show (1#2 == 0#2) = false by rfl, beq_self_eq_true,
            Bool.false_eq_true, ↓reduceIte]
            exact legal_encR_opReg _ _ _ _ _ (Or.inl rfl)
          · simp only [hc65, show (2#2 == 0#2) = false by rfl, show (2#2 == 1#2) = false by rfl,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            exact legal_encR_opReg _ _ _ _ _ (Or.inl rfl)
          · simp only [hc65, show (3#2 == 0#2) = false by rfl, show (3#2 == 1#2) = false by rfl,
              show (3#2 == 2#2) = false by rfl, Bool.false_eq_true, ↓reduceIte]
            exact legal_encR_opReg _ _ _ _ _ (Or.inl rfl)
      · simp only [hop, hf3, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        show (1#2 == 0#2) = false by rfl,
          show (5#3 == 0#3) = false by rfl, show (5#3 == 1#3) = false by rfl,
          show (5#3 == 2#3) = false by rfl, show (5#3 == 3#3) = false by rfl,
            show (5#3 == 4#3) = false by rfl]
        exact legal_encJ _ _
      · simp only [hop, hf3, show (1#2 == 0#2) = false by rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte,
          show (6#3 == 0#3) = false by rfl, show (6#3 == 1#3) = false by rfl,
          show (6#3 == 2#3) = false by rfl, show (6#3 == 3#3) = false by rfl,
          show (6#3 == 4#3) = false by rfl, show (6#3 == 5#3) = false by rfl]
        exact legal_encB_eq_ne _ _ _ _ (Or.inl rfl)
      · simp only [hop, hf3, show (1#2 == 0#2) = false by rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte,
          show (7#3 == 0#3) = false by rfl, show (7#3 == 1#3) = false by rfl,
          show (7#3 == 2#3) = false by rfl, show (7#3 == 3#3) = false by rfl,
          show (7#3 == 4#3) = false by rfl, show (7#3 == 5#3) = false by rfl]
        exact legal_encB_eq_ne _ _ _ _ (Or.inr rfl)
    · rcases bv_cases3 (c.extractLsb' 13 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
      all_goals try (simp [rvcLegal, hop, hf3] at hLeg; done)
      · simp only [hop, hf3, show (2#2 == 0#2) = false by rfl, show (2#2 == 1#2) = false by rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact legal_encI_opImm _ _ _ 1#3 (Or.inr <| Or.inr <| Or.inl ⟨rfl, extract_append_hi _ _⟩)
      · simp only [hop, hf3, show (2#2 == 0#2) = false by rfl, show (2#2 == 1#2) = false by rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, show (2#3 == 0#3) = false by rfl]
        exact legal_encI_opLoad _ _ _
      · simp only [hop, hf3, show (2#2 == 0#2) = false by rfl, show (2#2 == 1#2) = false by rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, show (4#3 == 0#3) = false by rfl,
            show (4#3 == 2#3) = false by rfl]
        split
        · split
          · split
            · exact legal_encI_opJalr _ _ _
            · decide
          · exact legal_encI_opJalr _ _ _
        · exact legal_encR_opReg _ _ _ _ _ (Or.inl rfl)
      · simp only [hop, hf3, show (2#2 == 0#2) = false by rfl, show (2#2 == 1#2) = false by rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, show (6#3 == 0#3) = false by rfl,
          show (6#3 == 2#3) = false by rfl, show (6#3 == 4#3) = false by rfl]
        exact legal_encS_opStore _ _ _
    · simp [rvcLegal, hop] at hLeg

/-! ## 3. Clean `Rv32Class`, `rv32Classify`, `ctrlOfClass` & Decode Invariants -/

/-- Canonical RV32 major opcode classification. -/
inductive Rv32Opcode where
  | load | miscMem | opImm | auipc | store | amo | opReg | lui | branch | jalr | jal | system
  deriving DecidableEq, Repr

/-- Fine-grained instruction class emitted by `rv32Classify`. -/
inductive Rv32Class where
  | lui | auipc | jal | jalr | branch | load | store
  | opImm | opReg | mul | div | aes | lr | sc | amo
  | csr | sfenceVma | fence | fenceI | dcacheMgmt | priv
  deriving DecidableEq, Repr

/-- Source-1 mux control values matching `LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Types`. -/
inductive Src1Sel where
  | rs1 | immU | pcInc | urs1
  deriving DecidableEq, Repr

/-- Plain-Lean decoded control bundle for architectural invariant verification. -/
structure Rv32CtrlSpec where
  rfWe          : Bool
  isAluCompare  : Bool
  srcUseSubLess : Bool
  src2ForceZero : Bool
  isCsr         : Bool
  src1Ctrl      : Src1Sel
  memEn         : Bool
  memWr         : Bool
  memLrsc       : Bool
  memAmo        : Bool
  deriving DecidableEq, Repr

/-- Classify any legal RV32IMAC + Zknd/Zkne + Zicsr + Sv32 + DCache-mgmt instruction. -/
def rv32Classify (ins : BitVec 32) : Option Rv32Class :=
  let op  := ins.extractLsb' 0 7
  let rd  := ins.extractLsb' 7 5
  let f3  := ins.extractLsb' 12 3
  let rs2 := ins.extractLsb' 20 5
  let f7  := ins.extractLsb' 25 7
  let f5  := ins.extractLsb' 27 5
  let f7Z   := f7 == 0#7
  let f7Alt := f7 == 0b0100000#7
  if op == opLui then some .lui
  else if op == opAuipc then some .auipc
  else if op == opJal then some .jal
  else if op == opJalr && f3 == 0#3 then some .jalr
  else if op == opBranch && !(f3 == 2#3 || f3 == 3#3) then some .branch
  else if op == opLoad && (f3 == 0#3 || f3 == 1#3 || f3 == 2#3 || f3 == 4#3 ||
    f3 == 5#3) then some .load
  else if op == opStore && (f3 == 0#3 || f3 == 1#3 || f3 == 2#3) then some .store
  else if op == opImm &&
      (f3 == 0#3 || f3 == 2#3 || f3 == 3#3 || f3 == 4#3 || f3 == 6#3 || f3 == 7#3 ||
       (f3 == 1#3 && f7Z) || (f3 == 5#3 && (f7Z || f7Alt))) then some .opImm
  else if op == opReg then
    if f7 == 1#7 then some (if f3.getLsbD 2 then .div else .mul)
    else if f3 == 0#3 && ins.extractLsb' 28 2 == 2#2 && ins.getLsbD 25 then some .aes
    else if f7Z || (f7Alt && (f3 == 0#3 || f3 == 5#3)) then some .opReg
    else none
  else if op == opAmo && f3 == 2#3 then
    if f5 == 2#5 && rs2 == 0#5 then some .lr
    else if f5 == 3#5 then some .sc
    else if f5 == 0#5 || f5 == 1#5 || f5 == 4#5 || f5 == 8#5 ||
            f5 == 12#5 || f5 == 16#5 || f5 == 20#5 || f5 == 24#5 || f5 == 28#5 then some .amo
    else none
  else if op == opSystem then
    if !(f3 == 0#3 || f3 == 4#3) then some .csr
    else if f3 == 0#3 && f7 == 9#7 && rd == 0#5 then some .sfenceVma
    else if ins == 0x00000073#32 || ins == 0x00100073#32 ||
            ins == 0x30200073#32 || ins == 0x10200073#32 || ins == 0x10500073#32 then some .priv
    else none
  else if isFence ins then some .fence
  else if isFenceI ins then some .fenceI
  else if isDcacheMgmt ins then some .dcacheMgmt
  else none

/-- Clean control-word mapping from classified instruction `(cls, ins)` to `Rv32CtrlSpec`. -/
def ctrlOfClass (cls : Rv32Class) (ins : BitVec 32) : Rv32CtrlSpec :=
  let rd  := ins.extractLsb' 7 5
  let f3  := ins.extractLsb' 12 3
  let f7  := ins.extractLsb' 25 7
  let rdNz := rd != 0#5
  let writesRf := match cls with
    | .lui | .auipc | .jal | .jalr | .load | .opImm | .opReg
    | .mul | .div | .aes | .lr | .sc | .amo | .csr => true
    | _ => false
  let isCmp := match cls with
    | .opImm | .opReg => f3 == 2#3 || f3 == 3#3
    | _ => false
  let isSub := cls == .opReg && f3 == 0#3 && f7 == 0b0100000#7
  let useSubLess := isCmp || isSub || cls == .branch
  { rfWe          := writesRf && rdNz
  , isAluCompare  := isCmp
  , srcUseSubLess := useSubLess
  , src2ForceZero := cls == .lui && !useSubLess
  , isCsr         := cls == .csr
  , src1Ctrl      := match cls with
      | .lui | .auipc => .immU
      | .jal | .jalr  => .pcInc
      | .csr          => if f3.getLsbD 2 then .urs1 else .rs1
      | _             => .rs1
  , memEn         := match cls with | .load | .store | .lr | .sc | .amo => true | _ => false
  , memWr         := match cls with | .store | .sc | .amo => true | _ => false
  , memLrsc       := match cls with | .lr | .sc => true | _ => false
  , memAmo        := cls == .amo }

/-- **Decode Invariants Theorem (`<= std3`):**
For every classified instruction `ctrl := ctrlOfClass cls ins`:
1. `rfWe = true → rd ≠ 0#5`,
2. `isAluCompare = true → srcUseSubLess = true ∧ src2ForceZero = false` (discharging `SrcOut.less`),
3. `isCsr = true → src1Ctrl = .rs1 ∨ src1Ctrl = .urs1`,
4. `memEn = true → ¬(memLrsc = true ∧ memAmo = true) ∧ (memAmo = true → memWr = true)`. -/
theorem rv32Decode_invariants (cls : Rv32Class) (ins : BitVec 32) :
    let c := ctrlOfClass cls ins
    (c.rfWe = true → ins.extractLsb' 7 5 ≠ 0#5) ∧
    (c.isAluCompare = true → c.srcUseSubLess = true ∧ c.src2ForceZero = false) ∧
    (c.isCsr = true → c.src1Ctrl = .rs1 ∨ c.src1Ctrl = .urs1) ∧
    (c.memEn = true → ¬(c.memLrsc = true ∧ c.memAmo = true) ∧ (c.memAmo = true →
      c.memWr = true)) := by
  dsimp only [ctrlOfClass]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    exact h.2
  · intro h
    simp only [h, Bool.true_or, Bool.not_true, Bool.and_false]
    exact ⟨trivial, trivial⟩
  · intro h
    rw [beq_iff_eq.mp h]; dsimp only
    cases (ins.extractLsb' 12 3).getLsbD 2
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro h
    cases cls <;> revert h <;> decide

/-- Soundness of `rv32Classify`: every classified word satisfies `Rv32IsaLegal ∨ isDcacheMgmt`. -/
theorem ite_eq_some_or {α : Type} {c : Bool} {a b : Option α} {x : α}
    (h : (if c = true then a else b) = some x) :
    (c = true ∧ a = some x) ∨ (c = false ∧ b = some x) := by
  cases c
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, h⟩

theorem rv32Classify_sound_legal (ins : BitVec 32) (cls : Rv32Class)
    (h : rv32Classify ins = some cls) :
    Rv32IsaLegal ins = true ∨ isDcacheMgmt ins = true := by
  unfold rv32Classify at h
  dsimp only at h
  unfold Rv32IsaLegal
  dsimp only
  rcases ite_eq_some_or h with ⟨hc, _⟩ | ⟨_, h⟩; · left; simp only [hc, Bool.true_or, Bool.or_true]
  rcases ite_eq_some_or h with ⟨hc, _⟩ | ⟨_, h⟩; · left; simp only [hc, Bool.true_or, Bool.or_true]
  rcases ite_eq_some_or h with ⟨hc, _⟩ | ⟨_, h⟩; · left; simp only [hc, Bool.true_or, Bool.or_true]
  rcases ite_eq_some_or h with ⟨hc, _⟩ | ⟨_, h⟩; · left; simp only [hc, Bool.true_or, Bool.or_true]
  rcases ite_eq_some_or h with ⟨hc, _⟩ | ⟨_, h⟩; · left; simp only [hc, Bool.true_or, Bool.or_true]
  rcases ite_eq_some_or h with ⟨hc, _⟩ | ⟨_, h⟩; · left; simp only [hc, Bool.true_or]
  rcases ite_eq_some_or h with ⟨hc, _⟩ | ⟨_, h⟩; · left; simp only [hc, Bool.true_or, Bool.or_true]
  rcases ite_eq_some_or h with ⟨hc, _⟩ | ⟨_, h⟩; · left; simp only [hc, Bool.true_or, Bool.or_true]
  rcases ite_eq_some_or h with ⟨hOp, h⟩ | ⟨_, h⟩
  · rcases ite_eq_some_or h with ⟨hc, _⟩ | ⟨_, h⟩
    · left; simp only [Bool.and_assoc, hOp, hc, Bool.true_and, Bool.true_or, Bool.or_true]
    rcases ite_eq_some_or h with ⟨hc, _⟩ | ⟨_, h⟩
    · left; simp only [Bool.and_assoc, hOp, hc, Bool.true_and, Bool.true_or, Bool.or_true]
    rcases ite_eq_some_or h with ⟨hc, _⟩ | ⟨_, h⟩
    · left; simp only [Bool.and_assoc, hOp, hc, Bool.true_and, Bool.true_or, Bool.or_true]
    contradiction
  rcases ite_eq_some_or h with ⟨hOp, h⟩ | ⟨_, h⟩
  · rcases ite_eq_some_or h with ⟨hc, _⟩ | ⟨_, h⟩
    · left; simp only [Bool.and_assoc, hOp, hc, Bool.true_and, Bool.true_or, Bool.or_true]
    rcases ite_eq_some_or h with ⟨hc, _⟩ | ⟨_, h⟩
    · left; simp only [Bool.and_assoc, hOp, hc, Bool.true_and, Bool.true_or, Bool.or_true]
    rcases ite_eq_some_or h with ⟨hc, _⟩ | ⟨_, h⟩
    · left; simp only [Bool.and_assoc, hOp, hc, Bool.true_and, Bool.true_or, Bool.or_true]
    contradiction
  rcases ite_eq_some_or h with ⟨hOp, h⟩ | ⟨_, h⟩
  · rcases ite_eq_some_or h with ⟨hc, _⟩ | ⟨_, h⟩
    · left; simp only [Bool.and_assoc, hOp, hc, Bool.true_and, Bool.true_or, Bool.or_true]
    rcases ite_eq_some_or h with ⟨hc, _⟩ | ⟨_, h⟩
    · left; simp only [Bool.and_assoc, hOp, hc, Bool.true_and, Bool.true_or, Bool.or_true]
    rcases ite_eq_some_or h with ⟨hc, _⟩ | ⟨_, h⟩
    · left; simp only [hc, Bool.true_or, Bool.or_true]
    contradiction
  rcases ite_eq_some_or h with ⟨hc, _⟩ | ⟨_, h⟩; · left; simp only [hc, Bool.true_or, Bool.or_true]
  rcases ite_eq_some_or h with ⟨hc, _⟩ | ⟨_, h⟩; · left; simp only [hc, Bool.or_true]
  rcases ite_eq_some_or h with ⟨hc, _⟩ | ⟨_, h⟩; · right; exact hc
  contradiction

private theorem siliconFenceI_bits (ins : BitVec 32) :
    siliconIsFenceI ins = true ↔
      (ins.getLsbD 3 = true ∧ ins.getLsbD 4 = false ∧ ins.getLsbD 5 = false ∧
       ins.getLsbD 12 = true ∧ ins.getLsbD 14 = false) := by
  unfold siliconIsFenceI
  rw [beq_iff_eq]
  constructor
  · intro h
    have g := fun k => congrArg (fun v => v.getLsbD k) h
    have g3  := g 3;  have g4  := g 4;  have g5  := g 5
    have g12 := g 12; have g14 := g 14
    simp only [BitVec.getLsbD_and] at g3 g4 g5 g12 g14
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · revert g3;  cases ins.getLsbD 3  <;> decide
    · revert g4;  cases ins.getLsbD 4  <;> decide
    · revert g5;  cases ins.getLsbD 5  <;> decide
    · revert g12; cases ins.getLsbD 12 <;> decide
    · revert g14; cases ins.getLsbD 14 <;> decide
  · rintro ⟨h3, h4, h5, h12, h14⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and]
    have hcases : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 12 ∨ i = 14 ∨
        (0x00005038#32 : BitVec 32).getLsbD i = false := by
      have : i < 32 := hi
      match i with
      | 3 => exact Or.inl rfl
      | 4 => exact Or.inr (Or.inl rfl)
      | 5 => exact Or.inr (Or.inr (Or.inl rfl))
      | 12 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | 14 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | 0 | 1 | 2 | 6 | 7 | 8 | 9 | 10 | 11 | 13 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23
      | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      | _ + 32 => omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | hzero
    · rw [h3]; rfl
    · rw [h4]; rfl
    · rw [h5]; rfl
    · rw [h12]; rfl
    · rw [h14]; rfl
    · rw [hzero, Bool.and_false]
      have : i < 32 := hi
      match i with
      | 0 | 1 | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20
      | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
      | 3 => simp at hzero
      | 12 => simp at hzero
      | _ + 32 => omega

private theorem op_bit_contradiction (ins : BitVec 32) (op : BitVec 7)
    (hOp : ins.extractLsb' 0 7 = op)
    (hBits : ins.getLsbD 3 = true ∧ ins.getLsbD 4 = false ∧ ins.getLsbD 5 = false)
    (hNot : op.getLsbD 3 = false ∨ op.getLsbD 4 = true ∨ op.getLsbD 5 = true) : False := by
  have g3 : op.getLsbD 3 = true := by
    rw [← hOp, BitVec.getLsbD_extractLsb']; simp only [show decide (3 < 7) = true by rfl,
      Nat.zero_add, Bool.true_and, hBits.1]
  have g4 : op.getLsbD 4 = false := by
    rw [← hOp, BitVec.getLsbD_extractLsb']; simp only [show decide (4 < 7) = true by rfl,
      Nat.zero_add, Bool.true_and, hBits.2.1]
  have g5 : op.getLsbD 5 = false := by
    rw [← hOp, BitVec.getLsbD_extractLsb']; simp only [show decide (5 < 7) = true by rfl,
      Nat.zero_add, Bool.true_and, hBits.2.2]
  rcases hNot with h | h | h
  · exact Bool.noConfusion (h.symm.trans g3)
  · exact Bool.noConfusion (g4.symm.trans h)
  · exact Bool.noConfusion (g5.symm.trans h)

/-- **`isFenceI_spec` (`<= std3`):**
On every legal instruction (`Rv32IsaLegal ins ∨ isDcacheMgmt ins`), silicon's loose 5-bit
`siliconIsFenceI` matcher agrees identically with canonical `isFenceI`. -/
theorem isFenceI_spec (ins : BitVec 32)
    (hLeg : Rv32IsaLegal ins = true ∨ isDcacheMgmt ins = true) :
    siliconIsFenceI ins = true ↔ isFenceI ins = true := by
  rw [siliconFenceI_bits]
  constructor
  · intro ⟨h3, h4, h5, h12, h14⟩
    have hBits : ins.getLsbD 3 = true ∧ ins.getLsbD 4 = false ∧ ins.getLsbD 5 = false := ⟨h3, h4,
      h5⟩
    rcases hLeg with hIsa | hMgmt
    · dsimp only [Rv32IsaLegal] at hIsa
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hIsa
      rcases hIsa with (((((((((((((((hLoad | hStore) | hOpi) | hOpr) | hM) | hAes) | hLr) | hSc)
        | hAmo) | hCsr) | hSf) | hU) | hJ) | hBr) | hPriv) | hF) | hFI
      · exact False.elim (op_bit_contradiction ins opLoad hLoad.1 hBits (Or.inl rfl))
      · exact False.elim (op_bit_contradiction ins opStore hStore.1 hBits (Or.inl rfl))
      · exact False.elim (op_bit_contradiction ins opImm hOpi.1 hBits (Or.inl rfl))
      · exact False.elim (op_bit_contradiction ins opReg hOpr.1 hBits (Or.inl rfl))
      · exact False.elim (op_bit_contradiction ins opReg hM.1 hBits (Or.inl rfl))
      · exact False.elim (op_bit_contradiction ins opReg hAes.1.1.1 hBits (Or.inl rfl))
      · exact False.elim (op_bit_contradiction ins opAmo hLr.1.1.1 hBits (Or.inr (Or.inr rfl)))
      · exact False.elim (op_bit_contradiction ins opAmo hSc.1.1 hBits (Or.inr (Or.inr rfl)))
      · exact False.elim (op_bit_contradiction ins opAmo hAmo.1.1 hBits (Or.inr (Or.inr rfl)))
      · exact False.elim (op_bit_contradiction ins opSystem hCsr.1 hBits (Or.inl rfl))
      · exact False.elim (op_bit_contradiction ins opSystem hSf.1.1.1 hBits (Or.inl rfl))
      · rcases hU with hLui | hAuipc
        · exact False.elim (op_bit_contradiction ins opLui hLui hBits (Or.inl rfl))
        · exact False.elim (op_bit_contradiction ins opAuipc hAuipc hBits (Or.inl rfl))
      · rcases hJ with hJal | hJalr
        · exact False.elim (op_bit_contradiction ins opJal hJal hBits (Or.inr (Or.inr rfl)))
        · exact False.elim (op_bit_contradiction ins opJalr hJalr.1 hBits (Or.inl rfl))
      · exact False.elim (op_bit_contradiction ins opBranch hBr.1 hBits (Or.inl rfl))
      · rcases hPriv with (((rfl | rfl) | rfl) | rfl) | rfl <;> simp at h3
      · unfold isFence at hF
        simp only [Bool.and_eq_true, beq_iff_eq] at hF
        have : (ins.extractLsb' 12 3).getLsbD 0 = false := by rw [hF.2]; rfl
        rw [BitVec.getLsbD_extractLsb'] at this
        simp only [show decide (0 < 3) = true by rfl, Nat.add_zero, Bool.true_and, h12] at this
        contradiction
      · exact hFI
    · unfold isDcacheMgmt at hMgmt
      simp only [Bool.and_eq_true, beq_iff_eq] at hMgmt
      have : (ins.extractLsb' 12 3).getLsbD 2 = true := by rw [hMgmt.1.2]; rfl
      rw [BitVec.getLsbD_extractLsb'] at this
      simp only [show decide (2 < 3) = true by rfl, show 12 + 2 = 14 by rfl, Bool.true_and,
        h14] at this
      contradiction
  · intro hFI
    unfold isFenceI at hFI
    simp only [Bool.and_eq_true, beq_iff_eq] at hFI
    have hOp := hFI.1
    have hF3 := hFI.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h := congrArg (fun v => v.getLsbD 3) hOp
      rw [BitVec.getLsbD_extractLsb'] at h; exact h
    · have h := congrArg (fun v => v.getLsbD 4) hOp
      rw [BitVec.getLsbD_extractLsb'] at h; exact h
    · have h := congrArg (fun v => v.getLsbD 5) hOp
      rw [BitVec.getLsbD_extractLsb'] at h; exact h
    · have h := congrArg (fun v => v.getLsbD 0) hF3
      rw [BitVec.getLsbD_extractLsb'] at h; exact h
    · have h := congrArg (fun v => v.getLsbD 2) hF3
      rw [BitVec.getLsbD_extractLsb'] at h; exact h


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.Rv32DecodeRef

end
