module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec

/-!
# RV32I ALU, Branch Comparator, and Decoder in Quartz

Combinational Quartz circuits (`QFns`) for the RV32I 10-operation ALU (using shared 5-stage
barrel shifters), 6-operation branch comparator (sharing `==`, `<s`, `<u` primitives), and
32-bit instruction decoder, together with well-formedness (`QFns.Wf`) and `<= std3`
denotational equivalence proofs (`QFns.interp`) against `Rv32iSpec`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec

/-! ## 1. Quartz Types and Structural Paths -/

/-- ALU combinational input struct `(op[3:0], a[31:0], b[31:0])`. -/
def rv32iAluInTy : QType :=
  .struct "Rv32iAluIn" [("op", .bits 4), ("a", .bits 32), ("b", .bits 32)]

/-- Branch comparator combinational input struct `(op[2:0], a[31:0], b[31:0])`. -/
def rv32iBranchInTy : QType :=
  .struct "Rv32iBrIn" [("op", .bits 3), ("a", .bits 32), ("b", .bits 32)]

/-- Decoded RV32I instruction bundle produced by the Quartz decoder. -/
def rv32iDecOutTy : QType :=
  .struct "Rv32iDec"
    [ ("aluOp", .bits 4)
    , ("branchOp", .bits 3)
    , ("useImm", .bool)
    , ("isBranch", .bool)
    , ("isLui", .bool)
    , ("isAuipc", .bool)
    , ("isJal", .bool)
    , ("isJalr", .bool)
    , ("regWe", .bool)
    , ("rd", .bits 5)
    , ("rs1", .bits 5)
    , ("rs2", .bits 5)
    , ("imm", .bits 32)
    ]

/-- Pack `(op, a, b)` into `rv32iAluInTy.interp`. -/
@[reducible] def mkAluIn (op : BitVec 4) (a b : BitVec 32) : rv32iAluInTy.interp :=
  (op, a, b, ())

/-- Pack `(op, a, b)` into `rv32iBranchInTy.interp`. -/
@[reducible] def mkBranchIn (op : BitVec 3) (a b : BitVec 32) : rv32iBranchInTy.interp :=
  (op, a, b, ())

/-- Convert Quartz decoded struct value into pure `Rv32iSpec.DecodedInstr`. -/
def rv32iDecToSpec (v : rv32iDecOutTy.interp) : DecodedInstr :=
  let (aluOp, branchOp, useImm, isBranch, isLui, isAuipc, isJal, isJalr,
       regWe, rd, rs1, rs2, imm, _) := v
  { aluOp := AluOp.ofBv aluOp
    branchOp := BranchOp.ofBv branchOp
    useImm := useImm != 0#1
    isBranch := isBranch != 0#1
    isLui := isLui != 0#1
    isAuipc := isAuipc != 0#1
    isJal := isJal != 0#1
    isJalr := isJalr != 0#1
    regWe := regWe != 0#1
    rd := rd
    rs1 := rs1
    rs2 := rs2
    imm := imm }

/-- Convert pure `Rv32iSpec.DecodedInstr` into Quartz `rv32iDecOutTy.interp`. -/
def specToRv32iDec (d : DecodedInstr) : rv32iDecOutTy.interp :=
  ( d.aluOp.toBv
  , d.branchOp.toBv
  , BitVec.ofBool d.useImm
  , BitVec.ofBool d.isBranch
  , BitVec.ofBool d.isLui
  , BitVec.ofBool d.isAuipc
  , BitVec.ofBool d.isJal
  , BitVec.ofBool d.isJalr
  , BitVec.ofBool d.regWe
  , d.rd
  , d.rs1
  , d.rs2
  , d.imm
  , () )

/-! ## 2. Quartz Expression Combinators -/

/-- Equality check against a bitvector literal. -/
@[reducible] def qEqConst {var fn} {n : Nat}
    (e : QExpr var fn (.bits n)) (k : BitVec n) : QExpr var fn .bool :=
  .binop .eqBits e (.const k)

/-- Bit slice `[start + len - 1 : start]`. -/
@[reducible] def qSlice {var fn} (start len : Nat) {n : Nat}
    (e : QExpr var fn (.bits n)) : QExpr var fn (.bits len) :=
  .unop (.slice start len) e

/-- Single-bit extract `e[i]`. -/
@[reducible] def qBit {var fn} (i : Nat) {n : Nat}
    (e : QExpr var fn (.bits n)) : QExpr var fn .bool :=
  qSlice i 1 e

/-- Boolean AND on 1-bit signals. -/
@[reducible] def qAnd {var fn}
    (a b : QExpr var fn .bool) : QExpr var fn .bool :=
  .binop .and a b

/-- Boolean OR on 1-bit signals. -/
@[reducible] def qOr {var fn}
    (a b : QExpr var fn .bool) : QExpr var fn .bool :=
  .binop .or a b

/-- Boolean NOT on 1-bit signals. -/
@[reducible] def qNot {var fn}
    (a : QExpr var fn .bool) : QExpr var fn .bool :=
  .unop .not a

/-- Concatenation placing `hi` in MSB positions and `lo` in LSB positions. -/
@[reducible] def qCat {var fn} {n m : Nat}
    (hi : QExpr var fn (.bits m)) (lo : QExpr var fn (.bits n)) :
    QExpr var fn (.bits (n + m)) :=
  .binop .app lo hi

/-- Zero-extend 1-bit boolean to 32-bit `0#32` or `1#32`. -/
@[reducible] def qBoolToWord {var fn}
    (b : QExpr var fn .bool) : QExpr var fn (.bits 32) :=
  .unop (.resize false) b

/-- Project a struct field by prefix/field/suffix names. -/
@[reducible] def qStructField {var fn} (sn : String) (pre : QStruct) (name : String)
    (post : QStruct) {t : QType}
    (e : QExpr var fn (.struct sn (pre ++ (name, t) :: post))) : QExpr var fn t :=
  .get (.struct sn pre name .hole post) e QExpr.tt

/-- Update one struct field inside a `QEExpr` binder chain. -/
@[reducible] def qBindSetField {var fn} (sn : String) (pre : QStruct) (name : String)
    (post : QStruct) {ft t : QType}
    (s : QExpr var fn (.struct sn (pre ++ (name, ft) :: post)))
    (v : QExpr var fn ft)
    (k : var (.struct sn (pre ++ (name, ft) :: post)) →
         QEExpr var fn t) : QEExpr var fn t :=
  .bind ("set_" ++ name) (.upd (.struct sn pre name .hole post) QExpr.tt s v) k

/-! ## 3. Shared 5-Stage RV32I Barrel Shifter and ALU Circuit -/

/-- One mux stage of the 5-stage RV32I left barrel shifter (shifts by `k` if `bit = 1`). -/
def sllStageExpr {var fn} (k rest : Nat)
    (bit : QExpr var fn .bool) (cur : QExpr var fn (.bits (k + rest))) :
    QExpr var fn (.bits (k + rest)) :=
  let shifted := qCat (qSlice 0 rest cur) (.const 0#k)
  .ite bit shifted cur

/-- One mux stage of the 5-stage RV32I right barrel shifter (shifts by `k`, filling `fillBit`). -/
def shrStageExpr {var fn} (k rest : Nat)
    (fillBit shBit : QExpr var fn .bool) (cur : QExpr var fn (.bits (rest + k))) :
    QExpr var fn (.bits (rest + k)) :=
  let fillWord := QExpr.ite fillBit (.const (BitVec.allOnes k)) (.const 0#k)
  let shifted := qCat fillWord (qSlice k rest cur)
  .ite shBit shifted cur

/-- Helper executing a 5-stage left barrel shift (`a <<< sh[4:0]`) inside a `QEExpr` telescope. -/
def mkSll5 {var fn} {t : QType} (a sh : QExpr var fn (.bits 32))
    (k : QExpr var fn (.bits 32) → QEExpr var fn t) : QEExpr var fn t :=
  .letE "sll0" (sllStageExpr 1 31 (qBit 0 sh) a) fun s0 =>
  .letE "sll1" (sllStageExpr 2 30 (qBit 1 sh) (.var s0)) fun s1 =>
  .letE "sll2" (sllStageExpr 4 28 (qBit 2 sh) (.var s1)) fun s2 =>
  .letE "sll3" (sllStageExpr 8 24 (qBit 3 sh) (.var s2)) fun s3 =>
  .letE "sll4" (sllStageExpr 16 16 (qBit 4 sh) (.var s3)) fun s4 =>
    k (.var s4)

/-- Helper executing a shared 5-stage logical/arithmetic right barrel shift. -/
def mkShr5 {var fn} {t : QType} (isArith : QExpr var fn .bool) (a sh : QExpr var fn (.bits 32))
    (k : QExpr var fn (.bits 32) → QEExpr var fn t) : QEExpr var fn t :=
  .letE "fill" (qAnd isArith (qBit 31 a)) fun fill =>
  .letE "shr0" (shrStageExpr 1 31 (.var fill) (qBit 0 sh) a) fun s0 =>
  .letE "shr1" (shrStageExpr 2 30 (.var fill) (qBit 1 sh) (.var s0)) fun s1 =>
  .letE "shr2" (shrStageExpr 4 28 (.var fill) (qBit 2 sh) (.var s1)) fun s2 =>
  .letE "shr3" (shrStageExpr 8 24 (.var fill) (qBit 3 sh) (.var s2)) fun s3 =>
  .letE "shr4" (shrStageExpr 16 16 (.var fill) (qBit 4 sh) (.var s3)) fun s4 =>
    k (.var s4)

/-- Pure combinational Quartz body implementing all 10 RV32I ALU operations. -/
def rv32iAluBody {var fn} (op : QExpr var fn (.bits 4)) (a b : QExpr var fn (.bits 32)) :
    QEExpr var fn (.bits 32) :=
  let isSub := qEqConst op 0x8#4
  let isSll := qEqConst op 0x1#4
  let isSlt := qEqConst op 0x2#4
  let isSltu := qEqConst op 0x3#4
  let isXor := qEqConst op 0x4#4
  let isSrl := qEqConst op 0x5#4
  let isSra := qEqConst op 0xD#4
  let isOr := qEqConst op 0x6#4
  let isAnd := qEqConst op 0x7#4
  .letE "addRes" (.binop .add a b) fun addR =>
  .letE "subRes" (.binop .sub a b) fun subR =>
  .letE "sltRes" (qBoolToWord (.binop (.compare true .lt) a b)) fun sltR =>
  .letE "sltuRes" (qBoolToWord (.binop (.compare false .lt) a b)) fun sltuR =>
  .letE "xorRes" (.binop .xor a b) fun xorR =>
  .letE "orRes" (.binop .or a b) fun orR =>
  .letE "andRes" (.binop .and a b) fun andR =>
  mkSll5 a b fun sllR =>
  mkShr5 isSra a b fun shrR =>
    .ret
      (.ite isSub (.var subR)
        (.ite isSll sllR
          (.ite isSlt (.var sltR)
            (.ite isSltu (.var sltuR)
              (.ite isXor (.var xorR)
                (.ite (qOr isSrl isSra) shrR
                  (.ite isOr (.var orR)
                    (.ite isAnd (.var andR) (.var addR)))))))))

/-- Packable `QFns` package for the Quartz RV32I ALU. -/
def rv32iAluFns {var fn} : QFns var fn rv32iAluInTy (.bits 32) :=
  .retFn "rv32iAlu" "aluIn" fun inp =>
    let op := qStructField "Rv32iAluIn" [] "op" [("a", .bits 32), ("b", .bits 32)] (.var inp)
    let a := qStructField "Rv32iAluIn" [("op", .bits 4)] "a" [("b", .bits 32)] (.var inp)
    let b := qStructField "Rv32iAluIn" [("op", .bits 4), ("a", .bits 32)] "b" [] (.var inp)
    rv32iAluBody op a b

/-! ## 4. Quartz RV32I Branch Unit Circuit -/

/-- Shared-comparator RV32I branch unit body matching `BranchOp.eval (BranchOp.ofBv op) a b`. -/
def rv32iBranchBody {var fn} (op : QExpr var fn (.bits 3)) (a b : QExpr var fn (.bits 32)) :
    QEExpr var fn .bool :=
  .letE "brEq" (.binop .eqBits a b) fun eqW =>
  .letE "brSlt" (.binop (.compare true .lt) a b) fun sltW =>
  .letE "brUlt" (.binop (.compare false .lt) a b) fun ultW =>
    .letE "brLtRaw" (.ite (qBit 1 op) (.var ultW) (.var sltW)) fun ltRaw =>
    .letE "brLtPol" (.ite (qBit 0 op) (qNot (.var ltRaw)) (.var ltRaw)) fun ltPol =>
    .letE "brEqPol" (.ite (qEqConst op 1#3) (qNot (.var eqW)) (.var eqW)) fun eqPol =>
      .ret (.ite (qBit 2 op) (.var ltPol) (.var eqPol))

/-- Packable `QFns` package for the Quartz RV32I branch comparator. -/
def rv32iBranchFns {var fn} : QFns var fn rv32iBranchInTy .bool :=
  .retFn "rv32iBranch" "brIn" fun inp =>
    let op := qStructField "Rv32iBrIn" [] "op" [("a", .bits 32), ("b", .bits 32)] (.var inp)
    let a := qStructField "Rv32iBrIn" [("op", .bits 3)] "a" [("b", .bits 32)] (.var inp)
    let b := qStructField "Rv32iBrIn" [("op", .bits 3), ("a", .bits 32)] "b" [] (.var inp)
    rv32iBranchBody op a b

/-! ## 5. Quartz RV32I Instruction Decoder Circuit -/

/-- Quartz combinational decoder producing RV32I control & immediate fields. -/
def rv32iDecodeBody {var fn} (instr : QExpr var fn (.bits 32)) :
    QEExpr var fn rv32iDecOutTy :=
  .letE "opc" (qSlice 0 7 instr) fun opc =>
  .letE "rdF" (qSlice 7 5 instr) fun rdF =>
  .letE "f3F" (qSlice 12 3 instr) fun f3F =>
  .letE "rs1F" (qSlice 15 5 instr) fun rs1F =>
  .letE "rs2F" (qSlice 20 5 instr) fun rs2F =>
  .letE "f7Bit5" (qBit 30 instr) fun f7Bit5 =>
  .letE "isOp" (qEqConst (.var opc) opcOp) fun isOp =>
  .letE "isOpImm" (qEqConst (.var opc) opcOpImm) fun isOpImm =>
  .letE "isBr" (qEqConst (.var opc) opcBranch) fun isBr =>
  .letE "isLui" (qEqConst (.var opc) opcLui) fun isLui =>
  .letE "isAuipc" (qEqConst (.var opc) opcAuipc) fun isAuipc =>
  .letE "isJal" (qEqConst (.var opc) opcJal) fun isJal =>
  .letE "isJalr" (qEqConst (.var opc) opcJalr) fun isJalr =>
  let f3Eq0 := qEqConst (.var f3F) 0#3
  let f3Eq5 := qEqConst (.var f3F) 5#3
  let isOpOrImm := qOr (.var isOp) (.var isOpImm)
  let useAlt := qAnd (qOr (qAnd (.var isOp) f3Eq0) (qAnd isOpOrImm f3Eq5)) (.var f7Bit5)
  let rawAluCode := qCat useAlt (.var f3F)
  let aluOpVal := .ite isOpOrImm rawAluCode (.const 0x0#4)
  let brOpVal := .ite (.var isBr) (.var f3F) (.const 0#3)
  let regWeVal := qAnd
    (qOr isOpOrImm (qOr (.var isLui) (qOr (.var isAuipc) (qOr (.var isJal) (.var isJalr)))))
    (qNot (qEqConst (.var rdF) 0#5))
  let immIExpr := .unop (.resize true) (qSlice 20 12 instr)
  let immBPacked :=
    qCat
      (qCat
        (qCat
          (qCat (qBit 31 instr) (qBit 7 instr))
          (qSlice 25 6 instr))
        (qSlice 8 4 instr))
      (.const 0#1)
  let immBExpr := .unop (.resize true) immBPacked
  let immUExpr := qCat (qSlice 12 20 instr) (.const 0#12)
  let immJPacked :=
    qCat
      (qCat
        (qCat
          (qCat (qBit 31 instr) (qSlice 12 8 instr))
          (qBit 20 instr))
        (qSlice 21 10 instr))
      (.const 0#1)
  let immJExpr := .unop (.resize true) immJPacked
  let immExpr :=
    .ite (qOr (.var isLui) (.var isAuipc)) immUExpr
      (.ite (.var isJal) immJExpr
        (.ite (.var isBr) immBExpr immIExpr))
  .letE "immDec" immExpr fun immDec =>
  qBindSetField "Rv32iDec" [] "aluOp"
    [ ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
      ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool),
      ("regWe", .bool), ("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5),
      ("imm", .bits 32) ]
    (.const rv32iDecOutTy.default) aluOpVal fun s0 =>
  qBindSetField "Rv32iDec" [("aluOp", .bits 4)] "branchOp"
    [ ("useImm", .bool), ("isBranch", .bool), ("isLui", .bool), ("isAuipc", .bool),
      ("isJal", .bool), ("isJalr", .bool), ("regWe", .bool), ("rd", .bits 5),
      ("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32) ]
    (.var s0) brOpVal fun s1 =>
  qBindSetField "Rv32iDec" [("aluOp", .bits 4), ("branchOp", .bits 3)] "useImm"
    [ ("isBranch", .bool), ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool),
      ("isJalr", .bool), ("regWe", .bool), ("rd", .bits 5), ("rs1", .bits 5),
      ("rs2", .bits 5), ("imm", .bits 32) ]
    (.var s1) (.var isOpImm) fun s2 =>
  qBindSetField "Rv32iDec"
    [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool)] "isBranch"
    [ ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool),
      ("regWe", .bool), ("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5),
      ("imm", .bits 32) ]
    (.var s2) (.var isBr) fun s3 =>
  qBindSetField "Rv32iDec"
    [("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool)]
    "isLui"
    [ ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool), ("regWe", .bool),
      ("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32) ]
    (.var s3) (.var isLui) fun s4 =>
  qBindSetField "Rv32iDec"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
      ("isLui", .bool) ]
    "isAuipc"
    [ ("isJal", .bool), ("isJalr", .bool), ("regWe", .bool), ("rd", .bits 5),
      ("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32) ]
    (.var s4) (.var isAuipc) fun s5 =>
  qBindSetField "Rv32iDec"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
      ("isLui", .bool), ("isAuipc", .bool) ]
    "isJal"
    [ ("isJalr", .bool), ("regWe", .bool), ("rd", .bits 5), ("rs1", .bits 5),
      ("rs2", .bits 5), ("imm", .bits 32) ]
    (.var s5) (.var isJal) fun s6 =>
  qBindSetField "Rv32iDec"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
      ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool) ]
    "isJalr"
    [("regWe", .bool), ("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
    (.var s6) (.var isJalr) fun s7 =>
  qBindSetField "Rv32iDec"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
      ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool) ]
    "regWe"
    [("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
    (.var s7) regWeVal fun s8 =>
  qBindSetField "Rv32iDec"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
      ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool),
      ("regWe", .bool) ]
    "rd"
    [("rs1", .bits 5), ("rs2", .bits 5), ("imm", .bits 32)]
    (.var s8) (.var rdF) fun s9 =>
  qBindSetField "Rv32iDec"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
      ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool),
      ("regWe", .bool), ("rd", .bits 5) ]
    "rs1"
    [("rs2", .bits 5), ("imm", .bits 32)]
    (.var s9) (.var rs1F) fun s10 =>
  qBindSetField "Rv32iDec"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
      ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool),
      ("regWe", .bool), ("rd", .bits 5), ("rs1", .bits 5) ]
    "rs2"
    [("imm", .bits 32)]
    (.var s10) (.var rs2F) fun s11 =>
  qBindSetField "Rv32iDec"
    [ ("aluOp", .bits 4), ("branchOp", .bits 3), ("useImm", .bool), ("isBranch", .bool),
      ("isLui", .bool), ("isAuipc", .bool), ("isJal", .bool), ("isJalr", .bool),
      ("regWe", .bool), ("rd", .bits 5), ("rs1", .bits 5), ("rs2", .bits 5) ]
    "imm"
    []
    (.var s11) (.var immDec) fun s12 => .ret (.var s12)

/-- Packable `QFns` package for the Quartz RV32I instruction decoder. -/
def rv32iDecodeFns {var fn} : QFns var fn (.bits 32) rv32iDecOutTy :=
  .retFn "rv32iDecode" "instr" fun instr => rv32iDecodeBody (.var instr)

end LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu

public section

namespace LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec

/-! ## 6. Well-Formedness Theorems (`quartz_wf`) -/

theorem rv32iAluInTy_wf : rv32iAluInTy.wf = true := rfl
theorem rv32iBranchInTy_wf : rv32iBranchInTy.wf = true := rfl
theorem rv32iDecOutTy_wf : rv32iDecOutTy.wf = true := rfl

theorem rv32iAluFns_wf : QFns.Wf (fun _ _ => rv32iAluFns) := by
  quartz_wf

theorem rv32iBranchFns_wf : QFns.Wf (fun _ _ => rv32iBranchFns) := by
  quartz_wf

theorem rv32iDecodeFns_wf : QFns.Wf (fun _ _ => rv32iDecodeFns) := by
  quartz_wf

/-! ## 7. Barrel Shifter and Denotational Equivalence Proofs (`<= std3`) -/

private theorem forall_bv_of_all {w : Nat} (P : BitVec w → Bool)
    (h : (List.finRange (2 ^ w)).all (fun f => P (BitVec.ofFin f)) = true) :
    ∀ x : BitVec w, P x = true := by
  intro x
  cases x with
  | ofFin f => exact List.all_eq_true.mp h f (List.mem_finRange f)

private theorem bv1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have hall := forall_bv_of_all (fun v : BitVec 1 => (v == 0#1) || (v == 1#1)) (by decide) b
  simpa [Bool.or_eq_true, beq_iff_eq] using hall

private theorem shiftLeft_add_bv (a : BitVec 32) (m n : Nat) :
    (a <<< m) <<< n = a <<< (m + n) := by
  ext i hi
  simp only [BitVec.getElem_shiftLeft]
  by_cases h1 : i < n
  · have h2 : i < m + n := by omega
    simp [h1, h2]
  · simp only [h1]
    by_cases h2 : i - n < m
    · have h3 : i < m + n := by omega
      simp [h2, h3]
    · have h3 : ¬(i < m + n) := by omega
      simp [h2, h3, show i - n - m = i - (m + n) by omega]

private theorem shiftRight_add_bv (a : BitVec 32) (m n : Nat) :
    (a >>> m) >>> n = a >>> (m + n) :=
  BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_ushiftRight, Nat.shiftRight_add])

private theorem sshiftRight_msb (a : BitVec 32) (m : Nat) :
    (a.sshiftRight m).msb = a.msb := by
  cases m with
  | zero => simp
  | succ m' =>
      simp only [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_sshiftRight]
      simp [show 32 ≤ (m' + 1) + 31 by omega]

private theorem sshiftRight_add_bv (a : BitVec 32) (m n : Nat) :
    (a.sshiftRight m).sshiftRight n = a.sshiftRight (m + n) := by
  ext i hi
  simp only [BitVec.getElem_sshiftRight]
  by_cases hn : n + i < 32
  · have h1 : m + (n + i) = (m + n) + i := by omega
    rw [h1]
    by_cases hm : (m + n) + i < 32
    · simp [hn, hm]
    · simp [hn, hm]
  · have hm' : ¬((m + n) + i < 32) := by omega
    simp [hn, hm']

private def bitToShift (k : Nat) (b : BitVec 1) : Nat :=
  if b != 0#1 then k else 0

private theorem sllStageExpr_interp (k rest : Nat)
    (bit : QExpr QType.interp QType.interpFn .bool)
    (cur : QExpr QType.interp QType.interpFn (.bits (k + rest))) :
    (sllStageExpr k rest bit cur).interp =
      cur.interp <<< bitToShift k bit.interp := by
  simp only [sllStageExpr, bitToShift, qCat, qSlice, QExpr.interp, QUnop.interp, QBinop.interp]
  by_cases h : (bit.interp != 0#1) = true <;> simp [h]
  ext i hi
  simp only [BitVec.getElem_cast, BitVec.getElem_append, BitVec.getElem_extractLsb',
    BitVec.getElem_shiftLeft]
  by_cases hik : i < k
  · simp [hik]
  · simp [hik, BitVec.getLsbD_eq_getElem (by omega : i - k < k + rest)]

private theorem getLsbD_ge_width {w : Nat} (x : BitVec w) {j : Nat} (hj : w ≤ j) :
    x.getLsbD j = false :=
  Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hj))

private theorem shrStageExpr_interp_srl_gen (k rest : Nat)
    (fillBit shBit : QExpr QType.interp QType.interpFn .bool)
    (cur : QExpr QType.interp QType.interpFn (.bits (rest + k)))
    (hzero : fillBit.interp = 0#1) :
    (shrStageExpr k rest fillBit shBit cur).interp =
      cur.interp >>> bitToShift k shBit.interp := by
  simp only [shrStageExpr, bitToShift, qCat, qSlice, QExpr.interp, QUnop.interp, QBinop.interp,
    hzero]
  by_cases h : (shBit.interp != 0#1) = true <;> simp [h]
  ext i hi
  simp only [BitVec.getElem_cast, BitVec.getElem_append, BitVec.getElem_extractLsb',
    BitVec.getElem_ushiftRight]
  by_cases hirest : i < rest
  · simp [hirest, BitVec.getLsbD_eq_getElem (by omega : k + i < rest + k)]
  · simp [hirest, getLsbD_ge_width cur.interp (by omega : rest + k ≤ k + i)]

private theorem shrStageExpr_interp_sra (k rest : Nat) (hpos : 0 < rest + k)
    (msbBit shBit : QExpr QType.interp QType.interpFn .bool)
    (cur : QExpr QType.interp QType.interpFn (.bits (rest + k)))
    (hmsb : msbBit.interp = cur.interp.extractLsb' (rest + k - 1) 1) :
    (shrStageExpr k rest msbBit shBit cur).interp =
      cur.interp.sshiftRight (bitToShift k shBit.interp) := by
  have _ := hpos
  simp only [shrStageExpr, bitToShift, qCat, qSlice, QExpr.interp, QUnop.interp, QBinop.interp]
  by_cases h : (shBit.interp != 0#1) = true <;> simp [h]
  have hbitEq : cur.interp.extractLsb' (rest + k - 1) 1 =
      if cur.interp.msb then 1#1 else 0#1 := by
    ext j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [BitVec.getElem_extractLsb', Nat.add_zero, BitVec.msb_eq_getLsbD_last]
    by_cases hm : cur.interp.getLsbD (rest + k - 1) = true <;> simp [hm]
  have hmsbEq : msbBit.interp = if cur.interp.msb then 1#1 else 0#1 :=
    hmsb.trans hbitEq
  by_cases hcur : cur.interp.msb = true
  · have h1 : msbBit.interp = 1#1 := by simpa [hcur] using hmsbEq
    simp only [h1]
    ext i hi
    simp only [BitVec.getElem_cast, BitVec.getElem_append, BitVec.getElem_extractLsb',
      BitVec.getElem_sshiftRight]
    by_cases hirest : i < rest
    · have hklt : k + i < rest + k := by omega
      simp [hirest, hklt]
    · have hn : ¬(k + i < rest + k) := by omega
      simp [hirest, hn, hcur]
  · have h0 : msbBit.interp = 0#1 := by simpa [hcur] using hmsbEq
    have hcurF : cur.interp.msb = false := Bool.eq_false_iff.mpr hcur
    simp only [h0]
    ext i hi
    simp only [BitVec.getElem_cast, BitVec.getElem_append, BitVec.getElem_extractLsb',
      BitVec.getElem_sshiftRight]
    by_cases hirest : i < rest
    · have hklt : k + i < rest + k := by omega
      simp [hirest, hklt]
    · have hn : ¬(k + i < rest + k) := by omega
      simp [hirest, hn, hcurF]

private theorem bv32_mask31_all :
    (List.finRange 5).all (fun f : Fin 5 => (31#32 : BitVec 32)[f.val]) = true := by
  decide

private theorem bv32_mask31_getElem (i : Nat) (hi : i < 5) :
    (31#32 : BitVec 32)[i] = true :=
  List.all_eq_true.mp bv32_mask31_all ⟨i, hi⟩ (List.mem_finRange ⟨i, hi⟩)

private theorem bv32_mask31_ge (i : Nat) (hi5 : ¬(i < 5)) (hi : i < 32) :
    (31#32 : BitVec 32)[i] = false := by
  rw [← BitVec.getLsbD_eq_getElem hi]
  have hpow : (31#32 : BitVec 32).toNat < 2 ^ i := by
    have h2 : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi5)
    change 31 < 2 ^ i
    omega
  exact Nat.testBit_lt_two_pow hpow

private theorem shamt_mask_decomp (b : BitVec 32) :
    (b &&& 31#32).toNat =
      bitToShift 1 (b.extractLsb' 0 1) +
      bitToShift 2 (b.extractLsb' 1 1) +
      bitToShift 4 (b.extractLsb' 2 1) +
      bitToShift 8 (b.extractLsb' 3 1) +
      bitToShift 16 (b.extractLsb' 4 1) := by
  unfold bitToShift
  have h1 : (b &&& 31#32) = (b.extractLsb' 0 5).setWidth 32 := by
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_setWidth, BitVec.getLsbD_extractLsb']
    by_cases hi5 : i < 5
    · simp [hi5, bv32_mask31_getElem i hi5, BitVec.getLsbD_eq_getElem hi]
    · simp [hi5, bv32_mask31_ge i hi5 hi]
  have hb : (b &&& 31#32).toNat = (b.extractLsb' 0 5).toNat := by
    rw [h1]
    simp only [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (b.extractLsb' 0 5).isLt (by decide))
  rw [hb]
  have heq (k : Nat) :
      (b.extractLsb' k 1 != 0#1) = b.getLsbD k := by
    cases h : b.getLsbD k
    · have : b.extractLsb' k 1 = 0#1 := by
        ext j hj
        have hj0 : j = 0 := by omega
        simp [hj0, h]
      simp [this]
    · have : b.extractLsb' k 1 = 1#1 := by
        ext j hj
        have hj0 : j = 0 := by omega
        simp [hj0, h]
      simp [this]
  rw [heq 0, heq 1, heq 2, heq 3, heq 4]
  generalize hx : b.extractLsb' 0 5 = x
  have hbit (k : Nat) (hk : k < 5) : b.getLsbD k = x.getLsbD k := by
    rw [← hx]; simp [hk]
  rw [hbit 0 (by decide), hbit 1 (by decide), hbit 2 (by decide),
      hbit 3 (by decide), hbit 4 (by decide)]
  have hall := forall_bv_of_all
    (fun v : BitVec 5 =>
      decide (v.toNat =
        (if v.getLsbD 0 then 1 else 0) + (if v.getLsbD 1 then 2 else 0) +
        (if v.getLsbD 2 then 4 else 0) + (if v.getLsbD 3 then 8 else 0) +
        (if v.getLsbD 4 then 16 else 0)))
    (by decide) x
  exact of_decide_eq_true hall

private theorem mkSll5_eval_congr {t : QType}
    (ae be : QExpr QType.interp QType.interpFn (.bits 32))
    (cont : QExpr QType.interp QType.interpFn (.bits 32) → QEExpr QType.interp QType.interpFn t)
    (hcont : ∀ x y : QExpr QType.interp QType.interpFn (.bits 32),
      x.interp = y.interp → (cont x).interp = (cont y).interp) :
    (mkSll5 ae be cont).interp =
      (cont (.const (ae.interp <<< (be.interp &&& 31#32).toNat))).interp := by
  dsimp only [mkSll5, QEExpr.interp]
  apply hcont
  simp only [QExpr.interp]
  have hb0 : (qBit (var := QType.interp) (fn := QType.interpFn) 0 be).interp =
      be.interp.extractLsb' 0 1 := rfl
  have hb1 : (qBit (var := QType.interp) (fn := QType.interpFn) 1 be).interp =
      be.interp.extractLsb' 1 1 := rfl
  have hb2 : (qBit (var := QType.interp) (fn := QType.interpFn) 2 be).interp =
      be.interp.extractLsb' 2 1 := rfl
  have hb3 : (qBit (var := QType.interp) (fn := QType.interpFn) 3 be).interp =
      be.interp.extractLsb' 3 1 := rfl
  have hb4 : (qBit (var := QType.interp) (fn := QType.interpFn) 4 be).interp =
      be.interp.extractLsb' 4 1 := rfl
  rw [sllStageExpr_interp, sllStageExpr_interp, sllStageExpr_interp,
      sllStageExpr_interp, sllStageExpr_interp, hb0, hb1, hb2, hb3, hb4]
  dsimp only [QExpr.interp]
  repeat rw [shiftLeft_add_bv]
  simp only [← Nat.add_assoc]
  rw [← shamt_mask_decomp]

private theorem mkShr5_eval_srl {t : QType}
    (isArith : QExpr QType.interp QType.interpFn .bool) (hz : isArith.interp = 0#1)
    (ae be : QExpr QType.interp QType.interpFn (.bits 32))
    (cont : QExpr QType.interp QType.interpFn (.bits 32) → QEExpr QType.interp QType.interpFn t)
    (hcont : ∀ x y : QExpr QType.interp QType.interpFn (.bits 32),
      x.interp = y.interp → (cont x).interp = (cont y).interp) :
    (mkShr5 isArith ae be cont).interp =
      (cont (.const (ae.interp >>> (be.interp &&& 31#32).toNat))).interp := by
  dsimp only [mkShr5, QEExpr.interp]
  have hfillVal : (qAnd isArith (qBit 31 ae)).interp = 0#1 := by
    simp only [QExpr.interp, QBinop.interp, hz, BitVec.zero_and]
  rw [hfillVal]
  have hfb :
      (@QExpr.var QType.interp QType.interpFn .bool (0#1 : BitVec 1)).interp = 0#1 := rfl
  have hb0 : (qBit (var := QType.interp) (fn := QType.interpFn) 0 be).interp =
      be.interp.extractLsb' 0 1 := rfl
  have hb1 : (qBit (var := QType.interp) (fn := QType.interpFn) 1 be).interp =
      be.interp.extractLsb' 1 1 := rfl
  have hb2 : (qBit (var := QType.interp) (fn := QType.interpFn) 2 be).interp =
      be.interp.extractLsb' 2 1 := rfl
  have hb3 : (qBit (var := QType.interp) (fn := QType.interpFn) 3 be).interp =
      be.interp.extractLsb' 3 1 := rfl
  have hb4 : (qBit (var := QType.interp) (fn := QType.interpFn) 4 be).interp =
      be.interp.extractLsb' 4 1 := rfl
  apply hcont
  simp only [QExpr.interp]
  rw [shrStageExpr_interp_srl_gen 1 31 _ _ ae hfb, hb0]
  rw [shrStageExpr_interp_srl_gen 2 30 _ _ _ hfb, hb1]
  rw [shrStageExpr_interp_srl_gen 4 28 _ _ _ hfb, hb2]
  rw [shrStageExpr_interp_srl_gen 8 24 _ _ _ hfb, hb3]
  rw [shrStageExpr_interp_srl_gen 16 16 _ _ _ hfb, hb4]
  dsimp only [QExpr.interp]
  repeat rw [shiftRight_add_bv]
  simp only [← Nat.add_assoc]
  rw [← shamt_mask_decomp]

private theorem mkShr5_eval_sra {t : QType}
    (isArith : QExpr QType.interp QType.interpFn .bool) (ho : isArith.interp = 1#1)
    (ae be : QExpr QType.interp QType.interpFn (.bits 32))
    (cont : QExpr QType.interp QType.interpFn (.bits 32) → QEExpr QType.interp QType.interpFn t)
    (hcont : ∀ x y : QExpr QType.interp QType.interpFn (.bits 32),
      x.interp = y.interp → (cont x).interp = (cont y).interp) :
    (mkShr5 isArith ae be cont).interp =
      (cont (.const (ae.interp.sshiftRight (be.interp &&& 31#32).toNat))).interp := by
  dsimp only [mkShr5, QEExpr.interp]
  have hfillVal : (qAnd isArith (qBit 31 ae)).interp = ae.interp.extractLsb' 31 1 := by
    simp only [QExpr.interp, QUnop.interp, QBinop.interp, ho]
    ext j hj; have hj0 : j = 0 := by omega
    simp [hj0]
  rw [hfillVal]
  have hmsb0 :
      (@QExpr.var QType.interp QType.interpFn .bool (ae.interp.extractLsb' 31 1)).interp =
        ae.interp.extractLsb' (31 + 1 - 1) 1 := rfl
  have hmsbN (n : Nat) :
      (@QExpr.var QType.interp QType.interpFn .bool (ae.interp.extractLsb' 31 1)).interp =
        (ae.interp.sshiftRight n).extractLsb' 31 1 := by
    rw [QExpr.interp]
    ext j hj; have hj0 : j = 0 := by omega
    simp only [hj0, BitVec.getElem_extractLsb', BitVec.getLsbD_sshiftRight, Nat.add_zero]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp [BitVec.msb_eq_getLsbD_last, show 32 ≤ n + 31 by omega]
  let fill := ae.interp.extractLsb' 31 1
  let n0 : Nat := bitToShift 1 (be.interp.extractLsb' 0 1)
  let n1 : Nat := bitToShift 2 (be.interp.extractLsb' 1 1)
  let n2 : Nat := bitToShift 4 (be.interp.extractLsb' 2 1)
  let n3 : Nat := bitToShift 8 (be.interp.extractLsb' 3 1)
  have hb0 : (qBit (var := QType.interp) (fn := QType.interpFn) 0 be).interp =
      be.interp.extractLsb' 0 1 := rfl
  have hb1 : (qBit (var := QType.interp) (fn := QType.interpFn) 1 be).interp =
      be.interp.extractLsb' 1 1 := rfl
  have hb2 : (qBit (var := QType.interp) (fn := QType.interpFn) 2 be).interp =
      be.interp.extractLsb' 2 1 := rfl
  have hb3 : (qBit (var := QType.interp) (fn := QType.interpFn) 3 be).interp =
      be.interp.extractLsb' 3 1 := rfl
  have hb4 : (qBit (var := QType.interp) (fn := QType.interpFn) 4 be).interp =
      be.interp.extractLsb' 4 1 := rfl
  have hst0 :
      (shrStageExpr (var := QType.interp) (fn := QType.interpFn) 1 31
        (@QExpr.var QType.interp QType.interpFn .bool fill) (qBit 0 be) ae).interp =
        ae.interp.sshiftRight n0 :=
    (shrStageExpr_interp_sra 1 31 (by decide)
      (@QExpr.var QType.interp QType.interpFn .bool fill) (qBit 0 be) ae hmsb0).trans
      (by rw [hb0])
  have hst1 :
      (shrStageExpr (var := QType.interp) (fn := QType.interpFn) 2 30
        (@QExpr.var QType.interp QType.interpFn .bool fill) (qBit 1 be)
        (@QExpr.var QType.interp QType.interpFn (.bits (30 + 2))
          (ae.interp.sshiftRight n0))).interp =
        ae.interp.sshiftRight (n0 + n1) :=
    (shrStageExpr_interp_sra 2 30 (by decide)
      (@QExpr.var QType.interp QType.interpFn .bool fill) (qBit 1 be)
      (@QExpr.var QType.interp QType.interpFn (.bits (30 + 2)) (ae.interp.sshiftRight n0))
      (hmsbN n0)).trans (by rw [hb1]; dsimp only [QExpr.interp]; rw [sshiftRight_add_bv])
  have hst2 :
      (shrStageExpr (var := QType.interp) (fn := QType.interpFn) 4 28
        (@QExpr.var QType.interp QType.interpFn .bool fill) (qBit 2 be)
        (@QExpr.var QType.interp QType.interpFn (.bits (28 + 4))
          (ae.interp.sshiftRight (n0 + n1)))).interp =
        ae.interp.sshiftRight (n0 + n1 + n2) :=
    (shrStageExpr_interp_sra 4 28 (by decide)
      (@QExpr.var QType.interp QType.interpFn .bool fill) (qBit 2 be)
      (@QExpr.var QType.interp QType.interpFn (.bits (28 + 4)) (ae.interp.sshiftRight (n0 + n1)))
      (hmsbN (n0 + n1))).trans (by rw [hb2]; dsimp only [QExpr.interp]; rw [sshiftRight_add_bv])
  have hst3 :
      (shrStageExpr (var := QType.interp) (fn := QType.interpFn) 8 24
        (@QExpr.var QType.interp QType.interpFn .bool fill) (qBit 3 be)
        (@QExpr.var QType.interp QType.interpFn (.bits (24 + 8))
          (ae.interp.sshiftRight (n0 + n1 + n2)))).interp =
        ae.interp.sshiftRight (n0 + n1 + n2 + n3) :=
    (shrStageExpr_interp_sra 8 24 (by decide)
      (@QExpr.var QType.interp QType.interpFn .bool fill) (qBit 3 be)
      (@QExpr.var QType.interp QType.interpFn (.bits (24 + 8))
        (ae.interp.sshiftRight (n0 + n1 + n2)))
      (hmsbN (n0 + n1 + n2))).trans
        (by rw [hb3]; dsimp only [QExpr.interp]; rw [sshiftRight_add_bv])
  have hst4 :
      (shrStageExpr (var := QType.interp) (fn := QType.interpFn) 16 16
        (@QExpr.var QType.interp QType.interpFn .bool fill) (qBit 4 be)
        (@QExpr.var QType.interp QType.interpFn (.bits (16 + 16))
          (ae.interp.sshiftRight (n0 + n1 + n2 + n3)))).interp =
        ae.interp.sshiftRight
          (n0 + n1 + n2 + n3 + bitToShift 16 (be.interp.extractLsb' 4 1)) :=
    (shrStageExpr_interp_sra 16 16 (by decide)
      (@QExpr.var QType.interp QType.interpFn .bool fill) (qBit 4 be)
      (@QExpr.var QType.interp QType.interpFn (.bits (16 + 16))
        (ae.interp.sshiftRight (n0 + n1 + n2 + n3)))
      (hmsbN (n0 + n1 + n2 + n3))).trans
        (by rw [hb4]; dsimp only [QExpr.interp]; rw [sshiftRight_add_bv])
  apply hcont
  simp only [QExpr.interp]
  rw [hst0, hst1, hst2, hst3, hst4]
  dsimp only [n0, n1, n2, n3]
  rw [← shamt_mask_decomp]

private theorem resize_false_bool_eq (b : Bool) :
    (BitVec.ofBool b).setWidth 32 = if b then 1#32 else 0#32 := by
  cases b <;> decide

private theorem bv4_cases (P : BitVec 4 → Prop)
    (h0 : P 0x0#4) (h1 : P 0x1#4) (h2 : P 0x2#4) (h3 : P 0x3#4)
    (h4 : P 0x4#4) (h5 : P 0x5#4) (h6 : P 0x6#4) (h7 : P 0x7#4)
    (h8 : P 0x8#4) (h9 : P 0x9#4) (ha : P 0xA#4) (hb : P 0xB#4)
    (hc : P 0xC#4) (hd : P 0xD#4) (he : P 0xE#4) (hf : P 0xF#4)
    (x : BitVec 4) : P x := by
  have hx : x = BitVec.ofNat 4 x.toNat := BitVec.eq_of_toNat_eq (by simp)
  rw [hx]
  match hm : x.toNat with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | 8 => exact h8 | 9 => exact h9 | 10 => exact ha | 11 => exact hb
  | 12 => exact hc | 13 => exact hd | 14 => exact he | 15 => exact hf
  | _ + 16 => have := x.isLt; omega

private theorem bv3_cases (P : BitVec 3 → Prop)
    (h0 : P 0#3) (h1 : P 1#3) (h2 : P 2#3) (h3 : P 3#3)
    (h4 : P 4#3) (h5 : P 5#3) (h6 : P 6#3) (h7 : P 7#3)
    (x : BitVec 3) : P x := by
  have hx : x = BitVec.ofNat 3 x.toNat := BitVec.eq_of_toNat_eq (by simp)
  rw [hx]
  match hm : x.toNat with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | _ + 8 => have := x.isLt; omega

private theorem rv32iAluBody_equiv
    (ope : QExpr QType.interp QType.interpFn (.bits 4))
    (ae be : QExpr QType.interp QType.interpFn (.bits 32)) :
    (rv32iAluBody ope ae be).interp = AluOp.eval (AluOp.ofBv ope.interp) ae.interp be.interp := by
  dsimp [rv32iAluBody, QEExpr.interp]
  rw [mkSll5_eval_congr ae be _ (fun x y h => by
    by_cases hs : (ope.interp == 0xD#4) = true
    · have ho : (qEqConst ope 0xD#4).interp = 1#1 := by
        simp [QExpr.interp, QBinop.interp, hs]
      rw [mkShr5_eval_sra _ ho ae be _ (fun z w hz => by simp [QEExpr.interp, QExpr.interp, h, hz])]
      rw [mkShr5_eval_sra _ ho ae be _ (fun z w hz => by simp [QEExpr.interp, QExpr.interp, hz])]
      simp [QEExpr.interp, QExpr.interp, h]
    · have hsF : (ope.interp == 0xD#4) = false := Bool.eq_false_iff.mpr hs
      have ho : (qEqConst ope 0xD#4).interp = 0#1 := by
        simp [QExpr.interp, QBinop.interp, hsF]
      rw [mkShr5_eval_srl _ ho ae be _ (fun z w hz => by simp [QEExpr.interp, QExpr.interp, h, hz])]
      rw [mkShr5_eval_srl _ ho ae be _ (fun z w hz => by simp [QEExpr.interp, QExpr.interp, hz])]
      simp [QEExpr.interp, QExpr.interp, h])]
  generalize hc : ope.interp = code
  generalize ha : ae.interp = a
  generalize hb : be.interp = b
  by_cases hsra : code = 0xD#4
  · subst hsra
    have ho : (qEqConst ope 0xD#4).interp = 1#1 := by
      simp [QExpr.interp, QBinop.interp, hc]
    rw [mkShr5_eval_sra _ ho ae be _ (fun x y h => by simp [QEExpr.interp, QExpr.interp, h])]
    simp [QEExpr.interp, QExpr.interp, QBinop.interp, hc, ha, hb, AluOp.ofBv, AluOp.eval]
  · have hneq : (qEqConst ope 0xD#4).interp = 0#1 := by
      simp [QExpr.interp, QBinop.interp, hc, beq_false_of_ne hsra]
    rw [mkShr5_eval_srl _ hneq ae be _ (fun x y h => by simp [QEExpr.interp, QExpr.interp, h])]
    simp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, hc, ha, hb]
    refine bv4_cases (fun c =>
      c ≠ 0xD#4 →
        (if (BitVec.ofBool (c == 0x8#4) != 0#1) = true then a - b
         else if (BitVec.ofBool (c == 0x1#4) != 0#1) = true then a <<< (b &&& 31#32).toNat
         else if (BitVec.ofBool (c == 0x2#4) != 0#1) = true then
           (BitVec.ofBool (a.slt b)).setWidth 32
         else if (BitVec.ofBool (c == 0x3#4) != 0#1) = true then
           (BitVec.ofBool (a.ult b)).setWidth 32
         else if (BitVec.ofBool (c == 0x4#4) != 0#1) = true then a ^^^ b
         else if (BitVec.ofBool (c == 0x5#4) ||| BitVec.ofBool (c == 0xD#4) != 0#1) = true
           then a >>> (b &&& 31#32).toNat
         else if (BitVec.ofBool (c == 0x6#4) != 0#1) = true then a ||| b
         else if (BitVec.ofBool (c == 0x7#4) != 0#1) = true then a &&& b
         else a + b) = AluOp.eval (AluOp.ofBv c) a b)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ code hsra
    all_goals
      intro hcNe
      first
      | exact absurd rfl hcNe
      | (simp [AluOp.ofBv, AluOp.eval, resize_false_bool_eq]; done)

/-- Equivalence for arbitrary 4-bit opcode encoding via `AluOp.ofBv`. -/
theorem rv32iAluFns_equiv_ofBv (code : BitVec 4) (a b : BitVec 32) :
    (rv32iAluFns (var := QType.interp) (fn := QType.interpFn)).interp (mkAluIn code a b) =
      AluOp.eval (AluOp.ofBv code) a b := by
  dsimp [rv32iAluFns, QFns.interp]
  exact rv32iAluBody_equiv _ _ _

/-- Exact `Quartz.Sem` equivalence between `rv32iAluFns` and `Rv32iSpec.AluOp.eval` (`<= std3`). -/
theorem rv32iAluFns_equiv_spec (op : AluOp) (a b : BitVec 32) :
    (rv32iAluFns (var := QType.interp) (fn := QType.interpFn)).interp (mkAluIn op.toBv a b) =
      AluOp.eval op a b := by
  simpa [aluOp_ofBv_toBv op] using rv32iAluFns_equiv_ofBv op.toBv a b

private theorem ofBool_bne_zero (c : Bool) : (BitVec.ofBool c != 0#1) = c := by
  cases c <;> rfl

private theorem ofBool_or (p q : Bool) :
    (BitVec.ofBool p ||| BitVec.ofBool q) = BitVec.ofBool (p || q) := by
  cases p <;> cases q <;> rfl

private theorem ofBool_and (p q : Bool) :
    (BitVec.ofBool p &&& BitVec.ofBool q) = BitVec.ofBool (p && q) := by
  cases p <;> cases q <;> rfl

private theorem ofBool_not (p : Bool) :
    (~~~BitVec.ofBool p) = BitVec.ofBool (!p) := by
  cases p <;> rfl

/-- Arbitrary 3-bit `funct3` branch comparator equivalence via `BranchOp.ofBv`. -/
theorem rv32iBranchFns_equiv_ofBv (f3 : BitVec 3) (a b : BitVec 32) :
    ((rv32iBranchFns (var := QType.interp) (fn := QType.interpFn)).interp
      (mkBranchIn f3 a b) != 0#1) = BranchOp.eval (BranchOp.ofBv f3) a b := by
  refine bv3_cases (fun k =>
    ((rv32iBranchFns (var := QType.interp) (fn := QType.interpFn)).interp
      (mkBranchIn k a b) != 0#1) = BranchOp.eval (BranchOp.ofBv k) a b)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ f3
  all_goals
    simp only [rv32iBranchFns, QFns.interp, qStructField, QPath.get, QType.structGetAt,
      QExpr.interp, rv32iBranchBody, QEExpr.interp, qBit, qSlice, qEqConst, qNot,
      QUnop.interp, QBinop.interp, BranchOp.ofBv, BranchOp.eval]
  · simp [ofBool_bne_zero]
  · simp; simp only [bne]; cases (a == b) <;> rfl
  · simp [ofBool_bne_zero]
  · simp [ofBool_bne_zero]
  · simp [ofBool_bne_zero]
  · have h := (branchOp_eval_bge a b).symm
    dsimp [BranchOp.eval] at h
    simp [ofBool_bne_zero, h]
  · simp [ofBool_bne_zero]
  · have h := (branchOp_eval_bgeu a b).symm
    dsimp [BranchOp.eval] at h
    simp [ofBool_bne_zero, h]

/-- Exact `Quartz.Sem` equivalence between `rv32iBranchFns` and `Rv32iSpec.BranchOp.eval`. -/
theorem rv32iBranchFns_equiv_spec (op : BranchOp) (a b : BitVec 32) :
    ((rv32iBranchFns (var := QType.interp) (fn := QType.interpFn)).interp
      (mkBranchIn op.toBv a b) != 0#1) = BranchOp.eval op a b := by
  simpa [branchOp_ofBv_toBv op] using rv32iBranchFns_equiv_ofBv op.toBv a b

private theorem bv_cast_rfl {n : Nat} {h : n = n} (x : BitVec n) : x.cast h = x := rfl

private theorem f7_bit5_eq (instr : BitVec 32) :
    ((instr.extractLsb' 25 7).extractLsb' 5 1 == 1#1) =
      (instr.extractLsb' 30 1 == 1#1) := by
  congr 1
  ext i hi
  have hi0 : i = 0 := by omega
  simp [hi0]

private theorem branchOp_ofBv_ite (c : Bool) (x : BitVec 3) :
    BranchOp.ofBv (if c then x else 0#3) = if c then BranchOp.ofBv x else .beq := by
  cases c <;> rfl

private theorem aluOp_ofBv_ite (c : Bool) (x : BitVec 4) :
    AluOp.ofBv (if c then x else 0#4) = if c then AluOp.ofBv x else .add := by
  cases c <;> rfl

private theorem and_bv1_slice30 (p : Bool) (instr : BitVec 32) :
    (BitVec.ofBool p &&& instr.extractLsb' 30 1) =
      BitVec.ofBool (p && (instr.extractLsb' 30 1 == 1#1)) := by
  have hb := bv1_cases (instr.extractLsb' 30 1)
  cases p <;> rcases hb with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl
  · rw [h0]; rfl
  · rw [h1]; rfl

private theorem neg_beq_eq_bne {n : Nat} (a b : BitVec n) : (!(a == b)) = (a != b) :=
  rfl

/-- Exact `Quartz.Sem` equivalence between `rv32iDecodeFns` and `Rv32iSpec.decodeInstr`. -/
theorem rv32iDecodeFns_equiv_spec (instr : BitVec 32) :
    rv32iDecToSpec
      ((rv32iDecodeFns (var := QType.interp) (fn := QType.interpFn)).interp instr) =
      decodeInstr instr := by
  simp only [rv32iDecodeFns, QFns.interp, rv32iDecodeBody, qBindSetField, QEExpr.interp,
    QPath.upd, QType.structUpdAt, QExpr.interp, qSlice, qBit, qEqConst, qAnd, qOr, qNot,
    qCat, QUnop.interp, QBinop.interp, rv32iDecToSpec, decodeInstr, instrOpcode, instrRd,
    instrFunct3, instrRs1, instrRs2, instrFunct7, immI, immB, immU, immJ,
    rv32iDecOutTy, QType.default, QType.defaultStruct, bv_cast_rfl,
    ofBool_or, ofBool_and, ofBool_not, ofBool_bne_zero,
    f7_bit5_eq, branchOp_ofBv_ite, aluOp_ofBv_ite, and_bv1_slice30,
    Bool.or_assoc, neg_beq_eq_bne]
  rfl

end LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
