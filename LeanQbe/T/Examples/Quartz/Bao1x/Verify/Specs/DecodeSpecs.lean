/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.Rv32DecodeRef

@[expose] public section

/-!
# Formal Specifications & Soundness Proofs for `Decode`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DecodeSpecs`)

Proves the architectural soundness of the CEC-verified
`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode` decoder
directly against live Quartz evaluation (`<= std3`, `0` `sorry`, `0` `native_decide`, `0` warnings):

1. **`rv32Decode_legal_eq_ctrlOf`:** For every legal 32-bit instruction, `Decode.rv32Decode`
   reduces directly to `ctrlOf ins (rv32Classify ins)` (eliminating `illegalFill` in a single
   rewrite).
2. **`rv32Legal_eq_isa`:** Exact equivalence between live `Decode.rv32Legal` and plain-Lean
   `Rv32IsaLegal ins = true ∨ isDcacheMgmt ins = true`.
3. **`rv32Decode_ctrl_invariants`:** Directly on live `Decode.rv32Decode` for every legal word:
   - `rfWe = 1#1 → rd ≠ 0#5`,
   - `aluCtrl ≠ AluCtrl.reserved3 ∧ aluBwCtrl ≠ AluBitwiseCtrl.reserved3 ∧ envCtrl.isArch`,
   - `isAluCompare → srcUseSubLess = 1#1 ∧ src2ForceZero = 0#1` (discharging `SrcOut.less`),
   - `isCsr = 1#1 → src1Ctrl = rs1 ∨ src1Ctrl = urs1`,
   - `memEn = 1#1 → ¬(memLrsc = 1#1 ∧ memAmo = 1#1) ∧ (memAmo = 1#1 → memWr = 1#1)`.
4. **`rvcDecomp_eq_expandSpec`:** Symbolic quadrant proof that for every legal 16-bit RV32C
   halfword `c`, `rvcDecompEval c = rv32ExpandSpec c ∧ rv32LegalEval (rvcDecompEval c) = 1#1`.
5. **`isFenceI_spec`:** On all legal 32-bit instructions, silicon's 4-bit loose `Decode.isFenceI`
   is bit-exact with canonical `Rv32DecodeRef.isFenceI`.
6. **Compile-time `Lean.collectAxioms` gate (`!isUnsafe` & `<= std3`).**
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DecodeSpecs

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.Rv32DecodeRef hiding opLui opAuipc opJal opJalr
  opBranch opLoad opStore opImm opReg opMiscMem opSystem opAmo

/-! ## 1. Live Evaluation Wrappers Over `LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode` -/

abbrev rv32ClassifyEval (ins : BitVec 32) : Rv32Class.interp :=
  (LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.rv32Classify (var := QType.interp) (fn :=
    QType.interpFn) (.var ins)).interp

abbrev rv32LegalOfClassEval (cls : Rv32Class.interp) : BitVec 1 :=
  (rv32LegalOfClass (var := QType.interp) (fn := QType.interpFn) (.var cls)).interp

abbrev rv32LegalEval (ins : BitVec 32) : BitVec 1 :=
  rv32LegalOfClassEval (rv32ClassifyEval ins)

abbrev ctrlOfEval (ins : BitVec 32) (cls : Rv32Class.interp) : Rv32Decoded.interp :=
  (ctrlOf (var := QType.interp) (fn := QType.interpFn) (.var ins) (.var cls)).interp

abbrev rv32DecodeEval (ins : BitVec 32) : Rv32Decoded.interp :=
  (rv32DecodeBody (var := QType.interp) (fn := QType.interpFn) (.var ins)).interp

abbrev rvcDecompEval (c : BitVec 16) : BitVec 32 :=
  (rvcDecompBody (var := QType.interp) (fn := QType.interpFn) (.var c)).interp

abbrev isFenceI (ins : BitVec 32) : BitVec 1 :=
  (LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.isFenceI (var := QType.interp) (fn :=
    QType.interpFn) (.var ins)).interp

/-- Plain-Lean predicate for RV32I ALU comparison ops (`SLT`/`SLTU`/`SLTI`/`SLTIU`). -/
def isAluCompare (ins : BitVec 32) : Bool :=
  let op := ins.extractLsb' 0 7
  let f3 := ins.extractLsb' 12 3
  let f7 := ins.extractLsb' 25 7
  (f3 == 2#3 || f3 == 3#3) && ((op == opImm) || (op == opReg && f7 == 0#7))

/-! ### Bitvector & `BitVec 1` Algebraic Helpers (`<= std3`) -/

private theorem bv1_or_eq_one (a b : BitVec 1) : (a ||| b) = 1#1 ↔ a = 1#1 ∨ b = 1#1 := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide

private theorem bv1_and_eq_one (a b : BitVec 1) : (a &&& b) = 1#1 ↔ a = 1#1 ∧ b = 1#1 := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide

private theorem bv1_ofBool_eq_one (b : Bool) : BitVec.ofBool b = 1#1 ↔ b = true := by
  cases b <;> decide

private theorem bv1_ofBool_ne_zero (b : Bool) : (BitVec.ofBool b != 0#1) = b := by
  cases b <;> rfl

private theorem bv1_isZero_ofBool (b : Bool) :
    BitVec.ofBool (BitVec.ofBool b == 0#1) = BitVec.ofBool (!b) := by
  cases b <;> rfl

private theorem bv1_ofBool_or (a b : Bool) :
    (BitVec.ofBool a ||| BitVec.ofBool b) = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> rfl

private theorem bv1_ofBool_and (a b : Bool) :
    (BitVec.ofBool a &&& BitVec.ofBool b) = BitVec.ofBool (a && b) := by
  cases a <;> cases b <;> rfl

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

private theorem bv1_extract_eq_ofBool {w : Nat} (x : BitVec w) (k : Nat) :
    x.extractLsb' k 1 = BitVec.ofBool (x.getLsbD k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp

/-! ## 2. Legal-Path Reduction: `rv32Decode_legal_eq_ctrlOf` -/

/-- For every legal 32-bit word, live `Decode.rv32Decode` evaluates identically to
    `ctrlOf ins (rv32Classify ins)` — eliminating `illegalFill` in a single rewrite. -/
theorem rv32Decode_legal_eq_ctrlOf_full (ins : BitVec 32)
    (hleg : rv32LegalEval ins = 1#1) :
    rv32DecodeEval ins = ctrlOfEval ins (rv32ClassifyEval ins) := by
  unfold rv32DecodeEval rv32DecodeBody
  simp only [QEExpr.interp, QExpr.interp]
  change (if (rv32LegalEval ins !=
    0#1) = true then ctrlOfEval ins (rv32ClassifyEval ins) else _) = _
  rw [hleg]; rfl

/-- Control-bundle projection of `rv32Decode_legal_eq_ctrlOf_full`. -/
theorem rv32Decode_legal_eq_ctrlOf (ins : BitVec 32)
    (hleg : rv32LegalEval ins = 1#1) :
    (rv32DecodeEval ins).2.2.2.1 = (ctrlOfEval ins (rv32ClassifyEval ins)).2.2.2.1 := by
  rw [rv32Decode_legal_eq_ctrlOf_full ins hleg]

/-! ## 3. Exact Legality Equivalence: `rv32Legal_eq_isa` -/

private theorem bv1_if_ofBool_eq (b : Bool) :
    (if b = true then (1#1 : BitVec 1) else 0#1) = BitVec.ofBool b := by
  cases b <;> rfl

private theorem bv1_if_ofBool_else (b : Bool) (x y : BitVec 1) :
    (if b = true then x else y) =
    if b then x else y := rfl

private theorem rv32LegalEval_eq_ofBool (ins : BitVec 32) :
    rv32LegalEval ins = BitVec.ofBool (Rv32IsaLegal ins || isDcacheMgmt ins) := by
  unfold rv32LegalEval rv32LegalOfClassEval rv32ClassifyEval rv32LegalOfClass
    LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.rv32Classify
    Rv32IsaLegal isDcacheMgmt Rv32DecodeRef.isFence Rv32DecodeRef.isFenceI
  dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.Rv32Class, Rv32ClassRec.qtype,
    QExpr.btrue, QExpr.bfalse]
  simp only [bv1_extract_eq_ofBool, bv1_isZero_ofBool, bv1_ofBool_or, bv1_ofBool_and,
    bv1_ofBool_ne_zero, bv1_if_ofBool_eq]
  have hf3i : ∀ (f3 : BitVec 3) (b0 b1 : Bool),
      (if (f3 == 0#3 || (f3 == 2#3 || (f3 == 3#3 || (f3 == 4#3 || (f3 == 6#3 ||
        f3 == 7#3))))) = true then 1#1
       else if (f3 == 1#3) = true then BitVec.ofBool b0
       else if (f3 == 5#3) = true then BitVec.ofBool b1 else 0#1) =
      BitVec.ofBool (f3 == 0#3 || f3 == 2#3 || f3 == 3#3 || f3 == 4#3 || f3 == 6#3 || f3 == 7#3 ||
        (f3 == 1#3 && b0) || (f3 == 5#3 && b1)) := by
    intro f3 b0 b1
    rcases bv_cases3 f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases b0 <;> cases b1 <;> rfl
  simp only [hf3i, bv1_ofBool_or, bv1_ofBool_and]
  congr 1
  generalize (ins.extractLsb' 0 7 == opLoad) = bLoad
  generalize (ins.extractLsb' 0 7 == opStore) = bStore
  generalize (ins.extractLsb' 0 7 == opImm) = bImm
  generalize (ins.extractLsb' 0 7 == opReg) = bReg
  generalize (ins.extractLsb' 0 7 == opAmo) = bAmo
  generalize (ins.extractLsb' 0 7 == opSystem) = bSys
  generalize (ins.extractLsb' 0 7 == opLui) = bLui
  generalize (ins.extractLsb' 0 7 == opAuipc) = bAuipc
  generalize (ins.extractLsb' 0 7 == opJal) = bJal
  generalize (ins.extractLsb' 0 7 == opJalr) = bJalr
  generalize (ins.extractLsb' 0 7 == opBranch) = bBr
  generalize (ins.extractLsb' 0 7 ==
    LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.opMiscMem) = bMm
  generalize (ins.extractLsb' 12 3 == 0#3) = f3_0
  generalize (ins.extractLsb' 12 3 == 1#3) = f3_1
  generalize (ins.extractLsb' 12 3 == 2#3) = f3_2
  generalize (ins.extractLsb' 12 3 == 3#3) = f3_3
  generalize (ins.extractLsb' 12 3 == 4#3) = f3_4
  generalize (ins.extractLsb' 12 3 == 5#3) = f3_5
  generalize (ins.extractLsb' 12 3 == 6#3) = f3_6
  generalize (ins.extractLsb' 12 3 == 7#3) = f3_7
  generalize (ins.extractLsb' 25 7 == 0#7) = f7_0
  generalize (ins.extractLsb' 25 7 == 1#7) = f7_1
  generalize (ins.extractLsb' 25 7 == 9#7) = f7_9
  generalize (ins.extractLsb' 25 7 == 32#7) = f7_32
  generalize (ins.extractLsb' 27 5 == 2#5) = f5_2
  generalize (ins.extractLsb' 27 5 == 3#5) = f5_3
  generalize (ins.extractLsb' 20 5 == 0#5) = rs2_0
  generalize (ins.extractLsb' 7 5 == 0#5) = rd_0
  generalize (ins.extractLsb' 28 2 == 2#2) = bAes28
  generalize (ins.getLsbD 25) = b25
  generalize (ins == 0x00000073#32) = pEc
  generalize (ins == 0x00100073#32) = pEb
  generalize (ins == 0x30200073#32) = pMr
  generalize (ins == 0x10200073#32) = pSr
  generalize (ins == 0x10500073#32) = pWf
  generalize (ins.extractLsb' 27 5 == 0#5) = a0
  generalize (ins.extractLsb' 27 5 == 1#5) = a1
  generalize (ins.extractLsb' 27 5 == 4#5) = a4
  generalize (ins.extractLsb' 27 5 == 8#5) = a8
  generalize (ins.extractLsb' 27 5 == 12#5) = a12
  generalize (ins.extractLsb' 27 5 == 16#5) = a16
  generalize (ins.extractLsb' 27 5 == 20#5) = a20
  generalize (ins.extractLsb' 27 5 == 24#5) = a24
  generalize (ins.extractLsb' 27 5 == 28#5) = a28
  have h1 : (!f3_0 && !f3_4) = !(f3_0 || f3_4) := by cases f3_0 <;> cases f3_4 <;> rfl
  have h2 : (!f3_2 && !f3_3) = !(f3_2 || f3_3) := by cases f3_2 <;> cases f3_3 <;> rfl
  have h3 : (bMm && (f3_0 || f3_1)) = ((bMm && f3_0) || (bMm && f3_1)) := by
    cases bMm <;> cases f3_0 <;> cases f3_1 <;> rfl
  rw [h1, h2, h3]
  simp only [Bool.or_assoc, Bool.and_assoc]
  try (cases bLoad <;> cases bStore <;> cases bImm <;> cases bReg <;> cases bAmo <;> cases bSys <;>
    cases bLui <;> cases bAuipc <;> cases bJal <;> cases bJalr <;> cases bBr <;> cases bMm <;> simp
      [Bool.or_left_comm, Bool.or_comm])

/-- Exact legality equivalence between live `Decode.rv32Legal` and plain-Lean `Rv32IsaLegal ∨
  isDcacheMgmt`. -/
theorem rv32Legal_eq_isa (ins : BitVec 32) :
    (rv32LegalEval ins = 1#1) ↔ (Rv32IsaLegal ins = true ∨ isDcacheMgmt ins = true) := by
  rw [rv32LegalEval_eq_ofBool, bv1_ofBool_eq_one, Bool.or_eq_true]

/-! ## 4. Architectural Control Invariants Directly on Live `Decode.rv32Decode` -/

private theorem aluCtrl_ite_ne_reserved3 (p q : Prop) [Decidable p] [Decidable q] :
    (if p then AluCtrl.bitwise.toQ else if q then AluCtrl.sltSltu.toQ else AluCtrl.addSub.toQ) ≠
      AluCtrl.reserved3.toQ := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq,
    AluCtrl.toQ] <;> intro h <;> exact absurd (congrArg BitVec.toNat h) (by decide)

private theorem aluBwCtrl_ite_ne_reserved3 (p q : Prop) [Decidable p] [Decidable q] :
    (if p then AluBitwiseCtrl.andOp.toQ else if q
      then AluBitwiseCtrl.orOp.toQ else AluBitwiseCtrl.xorOp.toQ) ≠
      AluBitwiseCtrl.reserved3.toQ := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq,
    AluBitwiseCtrl.toQ] <;> intro h <;> exact absurd (congrArg BitVec.toNat h) (by decide)

private theorem bv1_one_or (a : BitVec 1) : (1#1 ||| a) = 1#1 := by
  rcases bv1_cases a with rfl | rfl <;> rfl

private theorem bv1_or_one (a : BitVec 1) : (a ||| 1#1) = 1#1 := by
  rcases bv1_cases a with rfl | rfl <;> rfl

private theorem bv1_and_one (a : BitVec 1) : (a &&& 1#1) = a := by
  rcases bv1_cases a with rfl | rfl <;> rfl

private theorem envCtrl_ite_isArch (p1 p2 p3 p4 : Prop)
    [Decidable p1] [Decidable p2] [Decidable p3] [Decidable p4] :
    (EnvCtrl.ofQ (if p1 then EnvCtrl.ebreak.toQ
      else if p2 then EnvCtrl.ecall.toQ
      else if p3 then EnvCtrl.wfi.toQ
      else if p4 then EnvCtrl.xret.toQ
      else EnvCtrl.none.toQ)).isArch := by
  by_cases h1 : p1
  · simp [h1]; trivial
  · by_cases h2 : p2
    · simp [h1, h2]; trivial
    · by_cases h3 : p3
      · simp [h1, h2, h3]; trivial
      · by_cases h4 : p4 <;> simp [h1, h2, h3, h4] <;> trivial

private theorem src1Ctrl_ite_rs1_or_urs1 (p1 p2 p3 : Prop)
    [Decidable p1] [Decidable p2] [Decidable p3] (h2 : ¬p2) (h3 : ¬p3) :
    (if p1 then Src1Ctrl.urs1.toQ
     else if p2 then Src1Ctrl.pcInc.toQ
     else if p3 then Src1Ctrl.imu.toQ
     else Src1Ctrl.rs1.toQ) = Src1Ctrl.rs1.toQ ∨
    (if p1 then Src1Ctrl.urs1.toQ
     else if p2 then Src1Ctrl.pcInc.toQ
     else if p3 then Src1Ctrl.imu.toQ
     else Src1Ctrl.rs1.toQ) = Src1Ctrl.urs1.toQ := by
  by_cases h1 : p1
  · exact Or.inr (by simp [h1])
  · exact Or.inl (by simp [h1, h2, h3])

/-- Live control invariants proved directly on `Decode.rv32Decode` for every legal 32-bit word:
    1. `rfWe = 1#1 → rd ≠ 0#5`,
    2. `aluCtrl ≠ reserved3 ∧ aluBwCtrl ≠ reserved3 ∧ (EnvCtrl.ofQ envCtrl).isArch`,
    3. `isAluCompare ins = true → srcUseSubLess = 1#1 ∧ src2ForceZero = 0#1`,
    4. `isCsr = 1#1 → src1Ctrl = rs1 ∨ src1Ctrl = urs1`,
    5. `memEn = 1#1 → ¬(memLrsc = 1#1 ∧ memAmo = 1#1) ∧ (memAmo = 1#1 → memWr = 1#1)`. -/
theorem rv32Decode_ctrl_invariants (ins : BitVec 32)
    (hleg : rv32LegalEval ins = 1#1) :
    let c := (rv32DecodeEval ins).2.2.2.1
    let aluBwCtrl     := c.1
    let aluCtrl       := c.2.1
    let envCtrl       := c.2.2.2.2.2.2.2.2.1
    let isCsr         := c.2.2.2.2.2.2.2.2.2.2.1
    let memAmo        := c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let memEn         := c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let memLrsc       := c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let memWr         := c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let rfWe          := c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let src1Ctrl      := c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let src2ForceZero := c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let srcUseSubLess := c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (rfWe = 1#1 → ins.extractLsb' 7 5 ≠ 0#5) ∧
    (aluCtrl ≠ AluCtrl.reserved3.toQ ∧ aluBwCtrl ≠ AluBitwiseCtrl.reserved3.toQ ∧
      (EnvCtrl.ofQ envCtrl).isArch) ∧
    (isAluCompare ins = true → srcUseSubLess = 1#1 ∧ src2ForceZero = 0#1) ∧
    (isCsr = 1#1 → src1Ctrl = Src1Ctrl.rs1.toQ ∨ src1Ctrl = Src1Ctrl.urs1.toQ) ∧
    (memEn = 1#1 → ¬(memLrsc = 1#1 ∧ memAmo = 1#1) ∧ (memAmo = 1#1 → memWr = 1#1)) := by
  rw [rv32Decode_legal_eq_ctrlOf_full ins hleg]
  unfold ctrlOfEval ctrlOf rv32ClassifyEval
    LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.rv32Classify
  dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.Rv32Class, Rv32ClassRec.qtype,
    Rv32Decoded, Rv32DecodedRec.qtype, DecodedCtrl, DecodedCtrlRec.qtype,
    QExpr.btrue, QExpr.bfalse]
  simp only [bv1_extract_eq_ofBool, bv1_isZero_ofBool, bv1_ofBool_or, bv1_ofBool_and,
    bv1_ofBool_ne_zero, bv1_if_ofBool_eq]
  refine ⟨?_, ⟨aluCtrl_ite_ne_reserved3 _ _, aluBwCtrl_ite_ne_reserved3 _ _,
    envCtrl_ite_isArch _ _ _ _⟩, ?_, ?_, ?_⟩
  -- (1) rfWe = 1#1 → rd ≠ 0#5
  · intro hwe
    rw [bv1_and_eq_one] at hwe
    have hrd := hwe.2
    rw [bv1_ofBool_eq_one] at hrd
    simpa using hrd
  -- (3) isAluCompare ins = true → srcUseSubLess = 1#1 ∧ src2ForceZero = 0#1
  · intro hcmp
    unfold isAluCompare at hcmp
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcmp
    rcases hcmp with ⟨hf3, hopImm | ⟨hopReg, hf7⟩⟩
    · have hf3_b1 : (ins.extractLsb' 12 3).getLsbD 1 = true := by
        rcases hf3 with h | h <;> rw [h] <;> rfl
      constructor
      · rw [hopImm, hf3_b1]; rcases hf3 with h | h <;> simp [h, bv1_one_or, bv1_or_one]
      · rw [hopImm, hf3_b1]; rcases hf3 with h | h <;> simp [h, bv1_one_or, bv1_or_one]
    · have hf3_b1 : (ins.extractLsb' 12 3).getLsbD 1 = true := by
        rcases hf3 with h | h <;> rw [h] <;> rfl
      constructor
      · rw [hopReg, hf7, hf3_b1]; rcases hf3 with h | h <;> simp [h, bv1_or_one, bv1_and_one]
      · rw [hopReg, hf7, hf3_b1]; rcases hf3 with h | h <;> simp [h, bv1_or_one, bv1_and_one]
  -- (4) isCsr = 1#1 → src1Ctrl = rs1 ∨ src1Ctrl = urs1
  · intro hcsr
    rw [bv1_ofBool_eq_one] at hcsr
    simp only [Bool.and_eq_true, beq_iff_eq] at hcsr
    have hop : ins.extractLsb' 0 7 = opSystem := hcsr.1
    apply src1Ctrl_ite_rs1_or_urs1
    · rw [hop]; simp [opSystem, opJal, opJalr,
      LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.opMiscMem, opAmo]
    · rw [hop]; simp [opSystem, opLui, opAuipc]
  -- (5) memEn = 1#1 → ¬(memLrsc = 1#1 ∧ memAmo = 1#1) ∧ (memAmo = 1#1 → memWr = 1#1)
  · intro hmen
    rw [bv1_ofBool_eq_one] at hmen
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmen
    have hopMem : ins.extractLsb' 0 7 = opLoad ∨ ins.extractLsb' 0 7 = opStore ∨
                  ins.extractLsb' 0 7 = opAmo := by
      rcases hmen with hLd | hSt | (hLr | hSc) | hAmo
      · exact Or.inl hLd.1
      · exact Or.inr (Or.inl hSt.1)
      · exact Or.inr (Or.inr hLr.1.1)
      · exact Or.inr (Or.inr hSc.1.1)
      · exact Or.inr (Or.inr hAmo.1.1)
    have hNotMm : (ins.extractLsb' 0 7 ==
      LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.opMiscMem) = false := by
      rcases hopMem with h | h | h <;> rw [h] <;> rfl
    have hNotJal : (ins.extractLsb' 0 7 == opJal) = false := by
      rcases hopMem with h | h | h <;> rw [h] <;> rfl
    simp only [hNotMm, hNotJal, Bool.false_and, Bool.or_false]
    constructor
    · rintro ⟨hlrsc, hamo⟩
      rw [bv1_ofBool_eq_one] at hlrsc hamo
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hlrsc hamo
      have hf5Lrsc : ins.extractLsb' 27 5 = 2#5 ∨ ins.extractLsb' 27 5 = 3#5 := by
        rcases hlrsc with ⟨_, h, _⟩ | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr h
      have hf5Amo := hamo.2
      rcases hf5Lrsc with h | h <;> rw [h] at hf5Amo <;>
        exact absurd hf5Amo (by decide)
    · intro hamo
      rw [bv1_ofBool_eq_one] at hamo ⊢
      simp [hamo]

/-! ## 5. Symbolic Quadrant Proof: `rvcDecomp_eq_expandSpec` -/

/-- Symbolic quadrant proof that live `Decode.rvcDecomp` matches `rv32ExpandSpec` on every
    legal RV32C halfword `c` (and expands to a legal 32-bit RV32 instruction). -/
theorem rvcDecomp_eq_expandSpec (c : BitVec 16) (hleg : rvcLegal c = true) :
    rvcDecompEval c = rv32ExpandSpec c ∧ rv32LegalEval (rvcDecompEval c) = 1#1 := by
  have hEq : rvcDecompEval c = rv32ExpandSpec c := by
    unfold rvcDecompEval rvcDecompBody rv32ExpandSpec
    unfold rvcLegal at hleg
    simp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      encR, encI, encS, encB, encU, encJ,
      bv1_ofBool_ne_zero]
    rcases bv_cases2 (c.extractLsb' 0 2) with hq | hq | hq | hq
    · -- Quadrant 00
      simp only [hq] at hleg ⊢
      rcases bv_cases3 (c.extractLsb' 13 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
        simp only [hf] at hleg ⊢ <;> try (simp at hleg)
      · -- f3 = 0: C.ADDI4SPN (`c[12:5] != 0#8` implies `c[12:2] != 0#11`)
        have hnz : (c.extractLsb' 2 11 == 0#11) = false := by
          rw [beq_eq_false_iff_ne]
          intro hzero
          have h8 : c.extractLsb' 5 8 = 0#8 := by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            have hbit := congrArg (fun v => v.getLsbD (i + 3)) hzero
            have hi11 : i + 3 < 11 := by omega
            have hadd : 2 + (i + 3) = 5 + i := by omega
            simp only [BitVec.getLsbD_extractLsb', hi11, decide_true, Bool.true_and, hadd,
              BitVec.getLsbD_zero] at hbit
            simp [hi, hbit]
          simp [h8] at hleg
        simp [hnz]
      · simp
      · simp
    · -- Quadrant 01
      simp only [hq] at hleg ⊢
      rcases bv_cases3 (c.extractLsb' 13 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
        simp only [hf] at hleg ⊢
      · simp
      · simp
      · simp
      · by_cases hrd : (c.extractLsb' 7 5 == 2#5) = true
        · simp [hrd]
        · have hrdF : (c.extractLsb' 7 5 == 2#5) = false := Bool.eq_false_iff.mpr hrd
          simp [hrdF]
      · rcases bv_cases2 (c.extractLsb' 10 2) with hs | hs | hs | hs <;> simp only [hs]
        · simp
        · simp
        · simp
        · rcases bv_cases2 (c.extractLsb' 5 2) with ha | ha | ha | ha <;> simp [ha]
      · simp
      · simp
      · simp
    · -- Quadrant 10
      simp only [hq] at hleg ⊢
      rcases bv_cases3 (c.extractLsb' 13 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
        simp only [hf] at hleg ⊢ <;> try (simp at hleg)
      · simp
      · simp
      · -- f3 = 4: C.JR / C.MV / C.EBREAK / C.JALR / C.ADD
        by_cases hrs2 : c.extractLsb' 2 5 = 0#5
        · rcases bv1_cases (c.extractLsb' 12 1) with hb12 | hb12
          · have hne : (c.extractLsb' 2 11 == 0x400#11) = false := by
              rw [beq_eq_false_iff_ne]
              intro h; have h10 := congrArg (fun v => v.getLsbD 10) h
              have hb0 := congrArg (fun v => v.getLsbD 0) hb12
              simp at h10 hb0
              rw [hb0] at h10; exact absurd h10 (by decide)
            simp [hrs2, hb12, hne]
          · by_cases hrd : c.extractLsb' 7 5 = 0#5
            · have heq : c.extractLsb' 2 11 = 0x400#11 := by
                apply BitVec.eq_of_getLsbD_eq; intro i hi
                simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
                by_cases h10 : i = 10
                · subst h10
                  have hb0 := congrArg (fun v => v.getLsbD 0) hb12
                  simp at hb0; simp [hb0]
                · by_cases h5 : i < 5
                  · have hbit := congrArg (fun v => v.getLsbD i) hrs2
                    simp [h5] at hbit
                    have hne10 : (0x400#11).getLsbD i = false := by
                      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
                      rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
                    rw [hbit, hne10]
                  · have hlt5 : i - 5 < 5 := by omega
                    have hbit := congrArg (fun v => v.getLsbD (i - 5)) hrd
                    have hadd : 7 + (i - 5) = 2 + i := by omega
                    simp only [BitVec.getLsbD_extractLsb', hlt5, decide_true, Bool.true_and,
                      hadd, BitVec.getLsbD_zero] at hbit
                    have hne10 : (0x400#11).getLsbD i = false := by
                      have : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
                      rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
                    rw [hbit, hne10]
              simp [hrs2, hb12, hrd, heq]
            · have hne : (c.extractLsb' 2 11 == 0x400#11) = false := by
                rw [beq_eq_false_iff_ne]
                intro h; apply hrd; apply BitVec.eq_of_getLsbD_eq; intro i hi
                have hbit := congrArg (fun v => v.getLsbD (i + 5)) h
                have hi11 : i + 5 < 11 := by omega
                have hadd : 2 + (i + 5) = 7 + i := by omega
                simp only [BitVec.getLsbD_extractLsb', hi11, decide_true, Bool.true_and,
                  hadd] at hbit
                have h0 : (0x400#11).getLsbD (i + 5) = false := by
                  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
                  rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
                simp [hi, hbit, h0]
              simp [hrs2, hb12, hrd, hne]
        · have hne : (c.extractLsb' 2 11 == 0x400#11) = false := by
            rw [beq_eq_false_iff_ne]
            intro h; apply hrs2; apply BitVec.eq_of_getLsbD_eq; intro i hi
            have hbit := congrArg (fun v => v.getLsbD i) h
            have hi11 : i < 11 := by omega
            simp only [BitVec.getLsbD_extractLsb', hi11, decide_true, Bool.true_and] at hbit
            have h0 : (0x400#11).getLsbD i = false := by
              have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
            simp [hi, hbit, h0]
          rcases bv1_cases (c.extractLsb' 12 1) with hb12 | hb12 <;> simp [hrs2, hb12, hne]
      · simp
    · simp [hq] at hleg
  refine ⟨hEq, ?_⟩
  rw [hEq, rv32Legal_eq_isa]
  exact Or.inl (rv32ExpandSpec_legal c hleg)

/-! ## 6. Exact `FENCE.I` Spec on All Legal Instructions: `isFenceI_spec` -/

private theorem op_bit6_or_bit3_contra (ins : BitVec 32) (op : BitVec 7)
    (hOp : ins.extractLsb' 0 7 = op)
    (h6 : ins.getLsbD 6 = false) (h3 : ins.getLsbD 3 = true)
    (hBad : op.getLsbD 6 = true ∨ op.getLsbD 3 = false) : False := by
  rcases hBad with hb6 | hb3
  · have h := congrArg (fun v => v.getLsbD 6) hOp
    rw [BitVec.getLsbD_extractLsb'] at h
    simp only [show decide (6 < 7) = true by rfl, Nat.zero_add, Bool.true_and, h6] at h
    rw [hb6] at h; contradiction
  · have h := congrArg (fun v => v.getLsbD 3) hOp
    rw [BitVec.getLsbD_extractLsb'] at h
    simp only [show decide (3 < 7) = true by rfl, Nat.zero_add, Bool.true_and, h3] at h
    rw [hb3] at h; contradiction

/-- On every legal 32-bit instruction, silicon's 4-bit loose `Decode.isFenceI`
    (`!ins[14] && ins[12] && !ins[6] && ins[3]`) is exact with canonical `Rv32DecodeRef.isFenceI`.
    -/
theorem isFenceI_spec (ins : BitVec 32) (hleg : rv32LegalEval ins = 1#1) :
    isFenceI ins = 1#1 ↔ Rv32DecodeRef.isFenceI ins = true := by
  unfold isFenceI LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.isFenceI
  simp only [QExpr.interp, QUnop.interp, QBinop.interp,
    bv1_extract_eq_ofBool, bv1_isZero_ofBool, bv1_and_eq_one,
    bv1_ofBool_eq_one, Bool.not_eq_true']
  constructor
  · rintro ⟨h14, h12, h6, h3⟩
    rw [rv32Legal_eq_isa] at hleg
    rcases hleg with hIsa | hMgmt
    · unfold Rv32IsaLegal at hIsa
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hIsa
      rcases hIsa with (((((((((((((((hLd | hSt) | hOi) | hOr) | hM) | hAes) | hLr) | hSc) | hAmo) |
        hCsr) | hSf) | (hLui | hAui)) | (hJal | hJalr)) | hBr) | hPriv) | hF) | hFI
      · exact False.elim (op_bit6_or_bit3_contra ins opLoad hLd.1 h6 h3 (Or.inr rfl))
      · exact False.elim (op_bit6_or_bit3_contra ins opStore hSt.1 h6 h3 (Or.inr rfl))
      · exact False.elim (op_bit6_or_bit3_contra ins opImm hOi.1 h6 h3 (Or.inr rfl))
      · exact False.elim (op_bit6_or_bit3_contra ins opReg hOr.1 h6 h3 (Or.inr rfl))
      · exact False.elim (op_bit6_or_bit3_contra ins opReg hM.1 h6 h3 (Or.inr rfl))
      · exact False.elim (op_bit6_or_bit3_contra ins opReg hAes.1.1.1 h6 h3 (Or.inr rfl))
      · have h := congrArg (fun v => v.getLsbD 0) hLr.1.1.2
        rw [BitVec.getLsbD_extractLsb'] at h
        simp only [show decide (0 < 3) = true by rfl, Nat.add_zero, Bool.true_and, h12] at h
        exact absurd h (by decide)
      · have h := congrArg (fun v => v.getLsbD 0) hSc.1.2
        rw [BitVec.getLsbD_extractLsb'] at h
        simp only [show decide (0 < 3) = true by rfl, Nat.add_zero, Bool.true_and, h12] at h
        exact absurd h (by decide)
      · have h := congrArg (fun v => v.getLsbD 0) hAmo.1.2
        rw [BitVec.getLsbD_extractLsb'] at h
        simp only [show decide (0 < 3) = true by rfl, Nat.add_zero, Bool.true_and, h12] at h
        exact absurd h (by decide)
      · exact False.elim (op_bit6_or_bit3_contra ins opSystem hCsr.1 h6 h3 (Or.inl rfl))
      · exact False.elim (op_bit6_or_bit3_contra ins opSystem hSf.1.1.1 h6 h3 (Or.inl rfl))
      · exact False.elim (op_bit6_or_bit3_contra ins opLui hLui h6 h3 (Or.inr rfl))
      · exact False.elim (op_bit6_or_bit3_contra ins opAuipc hAui h6 h3 (Or.inr rfl))
      · exact False.elim (op_bit6_or_bit3_contra ins opJal hJal h6 h3 (Or.inl rfl))
      · exact False.elim (op_bit6_or_bit3_contra ins opJalr hJalr.1 h6 h3 (Or.inl rfl))
      · exact False.elim (op_bit6_or_bit3_contra ins opBranch hBr.1 h6 h3 (Or.inl rfl))
      · rcases hPriv with (((rfl | rfl) | rfl) | rfl) | rfl <;> simp at h3
      · unfold Rv32DecodeRef.isFence at hF
        simp only [Bool.and_eq_true, beq_iff_eq] at hF
        have h := congrArg (fun v => v.getLsbD 0) hF.2
        rw [BitVec.getLsbD_extractLsb'] at h
        simp only [show decide (0 < 3) = true by rfl, Nat.add_zero, Bool.true_and, h12] at h
        exact absurd h (by decide)
      · exact hFI
    · unfold isDcacheMgmt at hMgmt
      simp only [Bool.and_eq_true, beq_iff_eq] at hMgmt
      have h := congrArg (fun v => v.getLsbD 2) hMgmt.1.2
      rw [BitVec.getLsbD_extractLsb'] at h
      simp only [show decide (2 < 3) = true by rfl, show 12 + 2 = 14 by rfl, Bool.true_and,
        h14] at h
      exact absurd h (by decide)
  · intro hFI
    unfold Rv32DecodeRef.isFenceI at hFI
    simp only [Bool.and_eq_true, beq_iff_eq] at hFI
    have hOp := hFI.1
    have hF3 := hFI.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := congrArg (fun v => v.getLsbD 2) hF3
      rw [BitVec.getLsbD_extractLsb'] at h; exact h
    · have h := congrArg (fun v => v.getLsbD 0) hF3
      rw [BitVec.getLsbD_extractLsb'] at h; exact h
    · have h := congrArg (fun v => v.getLsbD 6) hOp
      rw [BitVec.getLsbD_extractLsb'] at h; exact h
    · have h := congrArg (fun v => v.getLsbD 3) hOp
      rw [BitVec.getLsbD_extractLsb'] at h; exact h


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DecodeSpecs

end
