/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
public import LeanQbe.T.Examples.Quartz.Rv32im.Isa

/-!
# RV32M Multiply/Divide Hardware Unit in Quartz (`Rv32im.MulDiv`)

Synthesizable combinational Quartz circuits (`QFns`) implementing all 8 RISC-V RV32M
multiply/divide operations:
- **Shared 64-bit Multiplier (`rv32imMulBody`, `rv32imMulFns`)**: one 64×64→64 multiplier
  (`QBinop.mul`) with per-operand sign/zero-extension control serving `MUL`, `MULH`, `MULHSU`,
  and `MULHU`, plus standalone `rv32imMulU64Fns` (`32×32→64`) for direct `Arisca` algebraic
  multiplier verification.
- **32-Stage Restoring Binary Divider (`mkUdiv32`, `rv32imDivBody`, `rv32imDivFns`)**: linear-DAG
  32-stage combinational unsigned restoring long divider wrapped with sign-magnitude conversion
  and explicit RISC-V §7.2 Table 7.1 div-by-zero & `INT_MIN / -1` overflow muxes serving `DIV`,
  `DIVU`, `REM`, and `REMU`.
- **Unified RV32M Execution Unit (`rv32imMulDivBody`, `rv32imMulDivFns`)**: dispatches on
  `funct3[2]` with constant-time mux selection.

All well-formedness (`QFns.Wf`) and denotational equivalence proofs against `Rv32im.Isa.MulDivOp`
are `<= std3` (`0` unsafe axioms).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Quartz.Rv32im.MulDiv

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
open LeanQbe.T.Examples.Quartz.Rv32im.Isa

/-! ## 1. Quartz Types and Helpers -/

/-- RV32M combinational input struct `(op[2:0], a[31:0], b[31:0])`. -/
def rv32imMulDivInTy : QType :=
  .struct "Rv32imMulDivIn" [("op", .bits 3), ("a", .bits 32), ("b", .bits 32)]

/-- Pack `(op, a, b)` into `rv32imMulDivInTy.interp`. -/
@[reducible] def mkMulDivIn (op : BitVec 3) (a b : BitVec 32) : rv32imMulDivInTy.interp :=
  (op, a, b, ())

/-- Pure one-step restoring binary division helper matching hardware `mkUdiv32Loop`. -/
def udiv32StepPure (den33 : BitVec 33) (num : BitVec 32) (bitIdx : Nat)
    (rem : BitVec 33) (q : BitVec 32) : BitVec 33 × BitVec 32 :=
  let rsh : BitVec 33 :=
    ((rem.extractLsb' 0 32) ++ (num.extractLsb' bitIdx 1)).cast (by decide)
  let ge : Bool := den33.ule rsh
  let rem' := if ge then rsh - den33 else rsh
  let q' : BitVec 32 := ((q.extractLsb' 0 31) ++ BitVec.ofBool ge).cast (by decide)
  (rem', q')

/-- Pure `n`-step restoring binary division recurrence (processes bits `n-1 .. 0`). -/
def udiv32LoopPure (den33 : BitVec 33) (num : BitVec 32) :
    Nat → BitVec 33 → BitVec 32 → BitVec 33 × BitVec 32
  | 0, rem, q => (rem, q)
  | n + 1, rem, q =>
      let (r', q') := udiv32StepPure den33 num n rem q
      udiv32LoopPure den33 num n r' q'

/-! ## 2. Shared 64-Bit Multiplier (`MUL/MULH/MULHSU/MULHU`) -/

/-- Pure 32×32→64 unsigned multiplier `QFns` for direct `Arisca` (`spec = 0`) verification. -/
def rv32imMulU64Fns {var fn} :
    QFns var fn (.pair (.bits 32) (.bits 32)) (.bits 64) :=
  .retFn "rv32imMulU64" "ab" fun ab =>
    .ret (.binop (.mul (n := 32) (m := 32) (z := 64))
      (.get (.pairL .hole (.bits 32)) (.var ab) .tt)
      (.get (.pairR (.bits 32) .hole) (.var ab) .tt))

/-- Shared 64-bit multiplier body serving `MUL`, `MULH`, `MULHSU`, and `MULHU`. -/
def rv32imMulBody {var fn} (op : QExpr var fn (.bits 3))
    (a b : QExpr var fn (.bits 32)) : QEExpr var fn (.bits 32) :=
  .letE "mul_isMul" (qEqConst op 0#3) fun isMul =>
  .letE "mul_isMulh" (qEqConst op 1#3) fun isMulh =>
  .letE "mul_isMulhsu" (qEqConst op 2#3) fun isMulhsu =>
  .letE "mul_aSigned" (qOr (.var isMulh) (.var isMulhsu)) fun aSigned =>
  .letE "mul_aExt64"
    (.ite (.var aSigned) (.unop (.resize true) a) (.unop (.resize false) a)) fun aExt =>
  .letE "mul_bExt64"
    (.ite (.var isMulh) (.unop (.resize true) b) (.unop (.resize false) b)) fun bExt =>
  .letE "mul_prod64"
    (.binop (.mul (n := 64) (m := 64) (z := 64)) (.var aExt) (.var bExt)) fun prod =>
  .ret (.ite (.var isMul) (qSlice 0 32 (.var prod)) (qSlice 32 32 (.var prod)))

/-- Packable `QFns` package for the shared 64-bit RV32M multiplier subunit. -/
def rv32imMulFns {var fn} : QFns var fn rv32imMulDivInTy (.bits 32) :=
  .retFn "rv32imMul" "mulIn" fun inp =>
    let op := qStructField "Rv32imMulDivIn" [] "op" [("a", .bits 32), ("b", .bits 32)] (.var inp)
    let a := qStructField "Rv32imMulDivIn" [("op", .bits 3)] "a" [("b", .bits 32)] (.var inp)
    let b := qStructField "Rv32imMulDivIn" [("op", .bits 3), ("a", .bits 32)] "b" [] (.var inp)
    rv32imMulBody op a b

/-! ## 3. 32-Stage Restoring Binary Divider (`DIV/DIVU/REM/REMU`) -/

/-- Recursive `remSteps`-stage restoring binary unsigned long divider in Quartz `QEExpr`. -/
def mkUdiv32Loop {var fn} {t : QType} :
    (remSteps : Nat) →
    var (.bits 33) → var (.bits 32) → var (.bits 33) → var (.bits 32) →
    (QExpr var fn (.bits 32) → QExpr var fn (.bits 32) → QEExpr var fn t) →
    QEExpr var fn t
  | 0, _, _, rem, q, k => k (.var q) (qSlice 0 32 (.var rem))
  | n + 1, den33, num, rem, q, k =>
      .letE (s!"div_rsh_{n}") (qCat (qSlice 0 32 (.var rem)) (qBit n (.var num))) fun rsh =>
      .letE (s!"div_ge_{n}") (.binop (.compare false .ge) (.var rsh) (.var den33)) fun ge =>
      .letE (s!"div_rem_{n}")
        (.ite (.var ge) (.binop .sub (.var rsh) (.var den33)) (.var rsh)) fun remNext =>
      .letE (s!"div_q_{n}") (qCat (qSlice 0 31 (.var q)) (.var ge)) fun qNext =>
        mkUdiv32Loop n den33 num remNext qNext k

/-- 32-bit combinational unsigned restoring divider (`num / den`, `num % den`). -/
def mkUdiv32 {var fn} {t : QType}
    (num den : QExpr var fn (.bits 32))
    (k : QExpr var fn (.bits 32) → QExpr var fn (.bits 32) → QEExpr var fn t) :
    QEExpr var fn t :=
  .letE "div_num" num fun numV =>
  .letE "div_den33" (.unop (.resize false) den) fun den33 =>
  .letE "div_rem_init" (.const 0#33) fun rem0 =>
  .letE "div_q_init" (.const 0#32) fun q0 =>
    mkUdiv32Loop 32 den33 numV rem0 q0 k

/-- Sign-magnitude RV32M divider body serving `DIV`, `DIVU`, `REM`, and `REMU`
per RISC-V Unprivileged Spec §7.2 Table 7.1. -/
def rv32imDivBody {var fn} (op : QExpr var fn (.bits 3))
    (a b : QExpr var fn (.bits 32)) : QEExpr var fn (.bits 32) :=
  .letE "div_isSigned" (qNot (qBit 0 op)) fun isSigned =>
  .letE "div_isRem" (qBit 1 op) fun isRem =>
  .letE "div_aNeg" (qAnd (.var isSigned) (qBit 31 a)) fun aNeg =>
  .letE "div_bNeg" (qAnd (.var isSigned) (qBit 31 b)) fun bNeg =>
  .letE "div_aMag" (.ite (.var aNeg) (.unop .opp a) a) fun aMag =>
  .letE "div_bMag" (.ite (.var bNeg) (.unop .opp b) b) fun bMag =>
  mkUdiv32 (.var aMag) (.var bMag) fun qMag rMag =>
  .letE "div_qSignNeg" (.binop .xor (.var aNeg) (.var bNeg)) fun qSignNeg =>
  .letE "div_qSigned" (.ite (.var qSignNeg) (.unop .opp qMag) qMag) fun qSigned =>
  .letE "div_rSigned" (.ite (.var aNeg) (.unop .opp rMag) rMag) fun rSigned =>
  .letE "div_isZero" (qEqConst b 0#32) fun isZero =>
  .letE "div_isOvf"
    (qAnd (.var isSigned) (qAnd (qEqConst a 0x80000000#32) (qEqConst b 0xFFFFFFFF#32)))
    fun isOvf =>
  .letE "div_qOut"
    (.ite (.var isZero) (.const 0xFFFFFFFF#32)
      (.ite (.var isOvf) (.const 0x80000000#32) (.var qSigned))) fun qOut =>
  .letE "div_rOut"
    (.ite (.var isZero) a
      (.ite (.var isOvf) (.const 0#32) (.var rSigned))) fun rOut =>
  .ret (.ite (.var isRem) (.var rOut) (.var qOut))

/-- Packable `QFns` package for the 32-bit RV32M divider subunit. -/
def rv32imDivFns {var fn} : QFns var fn rv32imMulDivInTy (.bits 32) :=
  .retFn "rv32imDiv" "divIn" fun inp =>
    let op := qStructField "Rv32imMulDivIn" [] "op" [("a", .bits 32), ("b", .bits 32)] (.var inp)
    let a := qStructField "Rv32imMulDivIn" [("op", .bits 3)] "a" [("b", .bits 32)] (.var inp)
    let b := qStructField "Rv32imMulDivIn" [("op", .bits 3), ("a", .bits 32)] "b" [] (.var inp)
    rv32imDivBody op a b

/-! ## 4. Unified 8-Operation RV32M Unit -/

/-- Unified combinational Quartz body implementing all 8 RV32M instructions. -/
def rv32imMulDivBody {var fn} (op : QExpr var fn (.bits 3))
    (a b : QExpr var fn (.bits 32)) : QEExpr var fn (.bits 32) :=
  .letE "md_op" op fun opV =>
  .letE "md_a" a fun aV =>
  .letE "md_b" b fun bV =>
  .bind "md_mul" (rv32imMulBody (.var opV) (.var aV) (.var bV)) fun mulR =>
  .bind "md_div" (rv32imDivBody (.var opV) (.var aV) (.var bV)) fun divR =>
  .ret (.ite (qBit 2 (.var opV)) (.var divR) (.var mulR))

/-- Packable `QFns` package for the complete 8-operation RV32M multiply/divide unit. -/
def rv32imMulDivFns {var fn} : QFns var fn rv32imMulDivInTy (.bits 32) :=
  .retFn "rv32imMulDiv" "mdIn" fun inp =>
    let op := qStructField "Rv32imMulDivIn" [] "op" [("a", .bits 32), ("b", .bits 32)] (.var inp)
    let a := qStructField "Rv32imMulDivIn" [("op", .bits 3)] "a" [("b", .bits 32)] (.var inp)
    let b := qStructField "Rv32imMulDivIn" [("op", .bits 3), ("a", .bits 32)] "b" [] (.var inp)
    rv32imMulDivBody op a b

end LeanQbe.T.Examples.Quartz.Rv32im.MulDiv

public section

namespace LeanQbe.T.Examples.Quartz.Rv32im.MulDiv

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
open LeanQbe.T.Examples.Quartz.Rv32im.Isa

/-! ## 5. Modular PHOAS Parametricity & Well-Formedness (`<= std3`) -/

theorem rv32imMulDivInTy_wf : rv32imMulDivInTy.wf = true := rfl

theorem rv32imMulU64Fns_wf : QFns.Wf (fun _ _ => rv32imMulU64Fns) := by
  quartz_wf

theorem rv32imMulBody_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {op1 : QExpr var1 fn1 (.bits 3)} {op2 : QExpr var2 fn2 (.bits 3)}
    {a1 : QExpr var1 fn1 (.bits 32)} {a2 : QExpr var2 fn2 (.bits 32)}
    {b1 : QExpr var1 fn1 (.bits 32)} {b2 : QExpr var2 fn2 (.bits 32)}
    (hop : QExprRel Γv Γf op1 op2) (ha : QExprRel Γv Γf a1 a2) (hb : QExprRel Γv Γf b1 b2) :
    QEExprRel Γv Γf (rv32imMulBody op1 a1 b1) (rv32imMulBody op2 a2 b2) := by
  have mono {Γv' : QVarCtx var1 var2} {t} {e1 : QExpr var1 fn1 t} {e2 : QExpr var2 fn2 t}
      (he : QExprRel Γv Γf e1 e2) (hsub : ∀ {p : Σ s, var1 s × var2 s}, p ∈ Γv → p ∈ Γv') :
      QExprRel Γv' Γf e1 e2 :=
    he.mono (fun _ h => hsub h) (fun _ h => h)
  dsimp only [rv32imMulBody]
  refine .letE _ (.binop .eqBits hop (.const _)) fun _ _ =>
    .letE _ (.binop .eqBits (mono hop fun h => .tail _ h) (.const _)) fun _ _ =>
    .letE _ (.binop .eqBits (mono hop fun h => .tail _ (.tail _ h)) (.const _)) fun _ _ =>
    .letE _ (.binop .or (.var (.tail _ (.head _))) (.var (.head _))) fun _ _ =>
    .letE _ (.ite (.var (.head _))
      (.unop (.resize true) (mono ha fun h => .tail _ (.tail _ (.tail _ (.tail _ h)))))
      (.unop (.resize false) (mono ha fun h => .tail _ (.tail _ (.tail _ (.tail _ h))))))
      fun _ _ =>
    .letE _ (.ite (.var (.tail _ (.tail _ (.tail _ (.head _)))))
      (.unop (.resize true)
        (mono hb fun h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))))
      (.unop (.resize false)
        (mono hb fun h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))))) fun _ _ =>
    .letE _ (.binop .mul (.var (.tail _ (.head _))) (.var (.head _))) fun _ _ =>
    .ret (.ite (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
      (.unop (.slice 0 32) (.var (.head _)))
      (.unop (.slice 32 32) (.var (.head _))))

theorem mkUdiv32Loop_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type} {t : QType} :
    ∀ (n : Nat) {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
      {den1 : var1 (.bits 33)} {den2 : var2 (.bits 33)}
      {num1 : var1 (.bits 32)} {num2 : var2 (.bits 32)}
      {rem1 : var1 (.bits 33)} {rem2 : var2 (.bits 33)}
      {q1 : var1 (.bits 32)} {q2 : var2 (.bits 32)}
      {k1 : QExpr var1 fn1 (.bits 32) → QExpr var1 fn1 (.bits 32) → QEExpr var1 fn1 t}
      {k2 : QExpr var2 fn2 (.bits 32) → QExpr var2 fn2 (.bits 32) → QEExpr var2 fn2 t},
      ⟨.bits 33, (den1, den2)⟩ ∈ Γv → ⟨.bits 32, (num1, num2)⟩ ∈ Γv →
      ⟨.bits 33, (rem1, rem2)⟩ ∈ Γv → ⟨.bits 32, (q1, q2)⟩ ∈ Γv →
      (∀ {Γv' : QVarCtx var1 var2} {qv1 r1 : QExpr var1 fn1 (.bits 32)}
         {qv2 r2 : QExpr var2 fn2 (.bits 32)},
        (∀ {p : Σ s, var1 s × var2 s}, p ∈ Γv → p ∈ Γv') →
        QExprRel Γv' Γf qv1 qv2 → QExprRel Γv' Γf r1 r2 →
        QEExprRel Γv' Γf (k1 qv1 r1) (k2 qv2 r2)) →
      QEExprRel Γv Γf
        (mkUdiv32Loop n den1 num1 rem1 q1 k1)
        (mkUdiv32Loop n den2 num2 rem2 q2 k2)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrem, hq, hk =>
      hk (fun h => h) (.var hq) (.unop (.slice 0 32) (.var hrem))
  | n + 1, _, _, _, _, _, _, _, _, _, _, _, _, hden, hnum, hrem, hq, hk => by
      dsimp only [mkUdiv32Loop]
      refine .letE _
        (.binop .app (.unop (.slice n 1) (.var hnum)) (.unop (.slice 0 32) (.var hrem)))
        fun _ _ =>
      .letE _ (.binop (.compare false .ge) (.var (.head _)) (.var (.tail _ hden))) fun _ _ =>
      .letE _ (.ite (.var (.head _))
        (.binop .sub (.var (.tail _ (.head _))) (.var (.tail _ (.tail _ hden))))
        (.var (.tail _ (.head _)))) fun _ _ =>
      .letE _
        (.binop .app (.var (.tail _ (.head _)))
          (.unop (.slice 0 31) (.var (.tail _ (.tail _ (.tail _ hq))))))
        fun _ _ =>
      mkUdiv32Loop_rel n
        (.tail _ (.tail _ (.tail _ (.tail _ hden))))
        (.tail _ (.tail _ (.tail _ (.tail _ hnum))))
        (.tail _ (.head _))
        (.head _)
        (fun hsub hqr hrr => hk (fun h => hsub (.tail _ (.tail _ (.tail _ (.tail _ h))))) hqr hrr)

theorem rv32imDivBody_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {op1 : QExpr var1 fn1 (.bits 3)} {op2 : QExpr var2 fn2 (.bits 3)}
    {a1 : QExpr var1 fn1 (.bits 32)} {a2 : QExpr var2 fn2 (.bits 32)}
    {b1 : QExpr var1 fn1 (.bits 32)} {b2 : QExpr var2 fn2 (.bits 32)}
    (hop : QExprRel Γv Γf op1 op2) (ha : QExprRel Γv Γf a1 a2) (hb : QExprRel Γv Γf b1 b2) :
    QEExprRel Γv Γf (rv32imDivBody op1 a1 b1) (rv32imDivBody op2 a2 b2) := by
  have mono {Γv' : QVarCtx var1 var2} {t} {e1 : QExpr var1 fn1 t} {e2 : QExpr var2 fn2 t}
      (he : QExprRel Γv Γf e1 e2) (hsub : ∀ {p : Σ s, var1 s × var2 s}, p ∈ Γv → p ∈ Γv') :
      QExprRel Γv' Γf e1 e2 :=
    he.mono (fun _ h => hsub h) (fun _ h => h)
  dsimp only [rv32imDivBody, mkUdiv32]
  refine .letE _ (.unop .not (.unop (.slice 0 1) hop)) fun _ _ =>
    .letE _ (.unop (.slice 1 1) (mono hop fun h => .tail _ h)) fun _ _ =>
    .letE _ (.binop .and (.var (.tail _ (.head _)))
      (.unop (.slice 31 1) (mono ha fun h => .tail _ (.tail _ h)))) fun _ _ =>
    .letE _ (.binop .and (.var (.tail _ (.tail _ (.head _))))
      (.unop (.slice 31 1) (mono hb fun h => .tail _ (.tail _ (.tail _ h))))) fun _ _ =>
    .letE _ (.ite (.var (.tail _ (.head _)))
      (.unop .opp (mono ha fun h => .tail _ (.tail _ (.tail _ (.tail _ h)))))
      (mono ha fun h => .tail _ (.tail _ (.tail _ (.tail _ h))))) fun _ _ =>
    .letE _ (.ite (.var (.tail _ (.head _)))
      (.unop .opp (mono hb fun h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))))
      (mono hb fun h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))) fun _ _ =>
    .letE _ (.var (.tail _ (.head _))) fun _ _ =>
    .letE _ (.unop (.resize false) (.var (.tail _ (.head _)))) fun _ _ =>
    .letE _ (.const (t := .bits 33) 0#33) fun _ _ =>
    .letE _ (.const (t := .bits 32) 0#32) fun _ _ =>
    mkUdiv32Loop_rel 32
      (.tail _ (.tail _ (.head _)))
      (.tail _ (.tail _ (.tail _ (.head _))))
      (.tail _ (.head _))
      (.head _)
      (fun hsub hq hr =>
        have hSub1 : ∀ {p : Σ s, var1 s × var2 s}, p ∈ Γv → p ∈ _ := fun h =>
          hsub (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ (.tail _ (.tail _ (.tail _ h))))))))))
        have hIsSigned := hsub (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
        have hIsRem := hsub (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.head _)))))))))
        have hANeg := hsub (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.head _))))))))
        have hBNeg := hsub (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.head _)))))))
        .letE _ (.binop .xor (.var hANeg) (.var hBNeg)) fun _ _ =>
        .letE _ (.ite (.var (.head _))
          (.unop .opp (hq.mono (fun _ h => .tail _ h) (fun _ h => h)))
          (hq.mono (fun _ h => .tail _ h) (fun _ h => h))) fun _ _ =>
        .letE _ (.ite (.var (.tail _ (.tail _ hANeg)))
          (.unop .opp (hr.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)))
          (hr.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h))) fun _ _ =>
        .letE _ (.binop .eqBits
          (mono hb fun h => .tail _ (.tail _ (.tail _ (hSub1 h))))
          (.const (t := .bits 32) 0#32)) fun _ _ =>
        .letE _ (.binop .and (.var (.tail _ (.tail _ (.tail _ (.tail _ hIsSigned)))))
          (.binop .and
            (.binop .eqBits
              (mono ha fun h => .tail _ (.tail _ (.tail _ (.tail _ (hSub1 h)))))
              (.const (t := .bits 32) 0x80000000#32))
            (.binop .eqBits
              (mono hb fun h => .tail _ (.tail _ (.tail _ (.tail _ (hSub1 h)))))
              (.const (t := .bits 32) 0xFFFFFFFF#32)))) fun _ _ =>
        .letE _ (.ite (.var (.tail _ (.head _))) (.const (t := .bits 32) 0xFFFFFFFF#32)
          (.ite (.var (.head _)) (.const (t := .bits 32) 0x80000000#32)
            (.var (.tail _ (.tail _ (.tail _ (.head _))))))) fun _ _ =>
        .letE _ (.ite (.var (.tail _ (.tail _ (.head _))))
          (mono ha fun h =>
            .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (hSub1 h)))))))
          (.ite (.var (.tail _ (.head _))) (.const (t := .bits 32) 0#32)
            (.var (.tail _ (.tail _ (.tail _ (.head _))))))) fun _ _ =>
        .ret (.ite
          (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hIsRem))))))))
          (.var (.head _)) (.var (.tail _ (.head _)))))

theorem rv32imMulDivBody_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {op1 : QExpr var1 fn1 (.bits 3)} {op2 : QExpr var2 fn2 (.bits 3)}
    {a1 : QExpr var1 fn1 (.bits 32)} {a2 : QExpr var2 fn2 (.bits 32)}
    {b1 : QExpr var1 fn1 (.bits 32)} {b2 : QExpr var2 fn2 (.bits 32)}
    (hop : QExprRel Γv Γf op1 op2) (ha : QExprRel Γv Γf a1 a2) (hb : QExprRel Γv Γf b1 b2) :
    QEExprRel Γv Γf (rv32imMulDivBody op1 a1 b1) (rv32imMulDivBody op2 a2 b2) := by
  dsimp only [rv32imMulDivBody]
  refine .letE _ hop fun _ _ =>
    .letE _ (ha.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (hb.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ =>
    .bind _
      (rv32imMulBody_rel (.var (.tail _ (.tail _ (.head _))))
        (.var (.tail _ (.head _))) (.var (.head _)))
      fun _ _ =>
    .bind _
      (rv32imDivBody_rel (.var (.tail _ (.tail _ (.tail _ (.head _)))))
        (.var (.tail _ (.tail _ (.head _)))) (.var (.tail _ (.head _))))
      fun _ _ =>
    .ret (.ite (.unop (.slice 2 1) (.var (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
      (.var (.head _)) (.var (.tail _ (.head _))))

theorem rv32imMulFns_wf : QFns.Wf (fun _ _ => rv32imMulFns) := by
  intro var1 var2 fn1 fn2
  refine .retFn _ _ fun _ _ => rv32imMulBody_rel
    (.get _ (.var (.head _)) (.const _))
    (.get _ (.var (.head _)) (.const _))
    (.get _ (.var (.head _)) (.const _))

theorem rv32imDivFns_wf : QFns.Wf (fun _ _ => rv32imDivFns) := by
  intro var1 var2 fn1 fn2
  refine .retFn _ _ fun _ _ => rv32imDivBody_rel
    (.get _ (.var (.head _)) (.const _))
    (.get _ (.var (.head _)) (.const _))
    (.get _ (.var (.head _)) (.const _))

theorem rv32imMulDivFns_wf : QFns.Wf (fun _ _ => rv32imMulDivFns) := by
  intro var1 var2 fn1 fn2
  refine .retFn _ _ fun _ _ => rv32imMulDivBody_rel
    (.get _ (.var (.head _)) (.const _))
    (.get _ (.var (.head _)) (.const _))
    (.get _ (.var (.head _)) (.const _))

/-! ## 6. Multiplier Denotational Equivalence (`<= std3`) -/

theorem rv32imMulU64Fns_equiv_spec (a b : BitVec 32) :
    (@rv32imMulU64Fns QType.interp QType.interpFn).interp (a, b) =
      BitVec.ofNat 64 (a.toNat * b.toNat) := rfl

private theorem qBinop_mul64_eq (x y : BitVec 64) :
    QBinop.interp (.mul (n := 64) (m := 64) (z := 64)) x y = x * y := by
  apply BitVec.eq_of_toNat_eq
  simp [QBinop.interp]

theorem rv32imMulBody_equiv_spec (op : MulDivOp) (h : op.isMul = true) (a b : BitVec 32) :
    (rv32imMulBody (var := QType.interp) (fn := QType.interpFn)
      (.var op.toBv) (.var a) (.var b)).interp = op.eval a b := by
  cases op with
  | mul =>
      dsimp only [rv32imMulBody, MulDivOp.toBv, QEExpr.interp, QExpr.interp,
        qEqConst, qOr, qSlice, QBinop.interp, QUnop.interp]
      change (QBinop.interp (.mul (n := 64) (m := 64) (z := 64))
        (a.setWidth 64) (b.setWidth 64)).extractLsb' 0 32 = MulDivOp.eval .mul a b
      rw [qBinop_mul64_eq, mul_eq_low32_mul64_unsigned]
  | mulh =>
      dsimp only [rv32imMulBody, MulDivOp.toBv, QEExpr.interp, QExpr.interp,
        qEqConst, qOr, qSlice, QBinop.interp, QUnop.interp]
      change (QBinop.interp (.mul (n := 64) (m := 64) (z := 64))
        (a.signExtend 64) (b.signExtend 64)).extractLsb' 32 32 = MulDivOp.eval .mulh a b
      rw [qBinop_mul64_eq]; rfl
  | mulhsu =>
      dsimp only [rv32imMulBody, MulDivOp.toBv, QEExpr.interp, QExpr.interp,
        qEqConst, qOr, qSlice, QBinop.interp, QUnop.interp]
      change (QBinop.interp (.mul (n := 64) (m := 64) (z := 64))
        (a.signExtend 64) (b.setWidth 64)).extractLsb' 32 32 = MulDivOp.eval .mulhsu a b
      rw [qBinop_mul64_eq]; rfl
  | mulhu =>
      dsimp only [rv32imMulBody, MulDivOp.toBv, QEExpr.interp, QExpr.interp,
        qEqConst, qOr, qSlice, QBinop.interp, QUnop.interp]
      change (QBinop.interp (.mul (n := 64) (m := 64) (z := 64))
        (a.setWidth 64) (b.setWidth 64)).extractLsb' 32 32 = MulDivOp.eval .mulhu a b
      rw [qBinop_mul64_eq]; rfl
  | div | divu | rem | remu => cases h

private theorem rv32imMulBody_var_eq
    (op : QExpr QType.interp QType.interpFn (.bits 3))
    (a b : QExpr QType.interp QType.interpFn (.bits 32)) :
    (rv32imMulBody op a b).interp =
      (rv32imMulBody (var := QType.interp) (fn := QType.interpFn)
        (.var op.interp) (.var a.interp) (.var b.interp)).interp := by
  dsimp only [rv32imMulBody, qEqConst, qOr, qSlice, QEExpr.interp, QExpr.interp]
  rfl

theorem rv32imMulFns_equiv_spec (op : MulDivOp) (h : op.isMul = true) (a b : BitVec 32) :
    (@rv32imMulFns QType.interp QType.interpFn).interp (mkMulDivIn op.toBv a b) = op.eval a b := by
  dsimp only [rv32imMulFns, QFns.interp, mkMulDivIn]
  rw [rv32imMulBody_var_eq]
  exact rv32imMulBody_equiv_spec op h a b

/-! ## 7. 32-Stage Restoring Divider Correctness (`<= std3`) -/

private theorem bv_append_bit1_toNat {w : Nat} (x : BitVec w) (b : BitVec 1) :
    (x ++ b).toNat = 2 * x.toNat + b.toNat := by
  have hor (n : Nat) : n * 2 ||| 1 = n * 2 + 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ k =>
        have h1 : (1 : Nat).testBit (k + 1) = false := by
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have : 1 < 2 ^ (k + 1) := Nat.lt_of_lt_of_le (by decide)
            (Nat.pow_le_pow_right (by decide) (Nat.succ_pos k))
          rw [Nat.div_eq_of_lt this]
        have h2 : (n * 2 + 1).testBit (k + 1) = (n * 2).testBit (k + 1) := by
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ]
          have hdiv1 : (n * 2 + 1) / (2 ^ k * 2) = ((n * 2 + 1) / 2) / 2 ^ k := by
            rw [Nat.mul_comm (2 ^ k) 2, Nat.div_div_eq_div_mul]
          have hdiv2 : (n * 2) / (2 ^ k * 2) = ((n * 2) / 2) / 2 ^ k := by
            rw [Nat.mul_comm (2 ^ k) 2, Nat.div_div_eq_div_mul]
          rw [hdiv1, hdiv2]
          have h3 : (n * 2 + 1) / 2 = n := by omega
          have h4 : (n * 2) / 2 = n := by omega
          rw [h3, h4]
        simp [Nat.testBit_or, h1, h2]
  simp only [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.pow_one]
  rcases QType.bool_cases b with rfl | rfl
  · simp; omega
  · have h1 : (1#1 : BitVec 1).toNat = 1 := rfl
    rw [h1, hor]; omega

private theorem mkUdiv32Loop_interp {t : QType} :
    ∀ (n : Nat) (den33 : BitVec 33) (num : BitVec 32) (rem : BitVec 33) (q : BitVec 32)
      (k : QExpr QType.interp QType.interpFn (.bits 32) →
           QExpr QType.interp QType.interpFn (.bits 32) →
           QEExpr QType.interp QType.interpFn t),
      (mkUdiv32Loop n den33 num rem q k).interp =
        let (rF, qF) := udiv32LoopPure den33 num n rem q
        (k (.var qF) (qSlice 0 32 (.var rF))).interp
  | 0, _, _, _, _, _ => rfl
  | n + 1, den33, num, rem, q, k => by
      dsimp only [mkUdiv32Loop, udiv32LoopPure, udiv32StepPure, QEExpr.interp, QExpr.interp,
        qCat, qSlice, qBit, QBinop.interp, QUnop.interp]
      cases hge : den33.ule
          ((rem.extractLsb' 0 32 ++ num.extractLsb' n 1).cast (by decide)) <;>
        exact mkUdiv32Loop_interp n den33 num _ _ k

private theorem udiv32StepPure_inv (den : BitVec 32) (num : BitVec 32) (n : Nat)
    (hden : 0 < den.toNat) (_hn : n < 32) (rem : BitVec 33) (q : BitVec 32)
    (hrem : rem.toNat = (num.toNat / 2 ^ (n + 1)) % den.toNat)
    (hq : q.toNat = (num.toNat / 2 ^ (n + 1)) / den.toNat) :
    let (r', q') := udiv32StepPure (den.setWidth 33) num n rem q
    r'.toNat = (num.toNat / 2 ^ n) % den.toNat ∧
    q'.toNat = (num.toNat / 2 ^ n) / den.toNat := by
  dsimp only [udiv32StepPure]
  have hden33 : (den.setWidth 33).toNat = den.toNat := by
    simp only [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans den.isLt (by decide))
  have hremLt : rem.toNat < 2 ^ 32 := by
    have h1 : rem.toNat < den.toNat := hrem ▸ Nat.mod_lt _ hden
    exact Nat.lt_trans h1 den.isLt
  have hremExt : (rem.extractLsb' 0 32).toNat = rem.toNat := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    exact Nat.mod_eq_of_lt hremLt
  have hbit : (num.extractLsb' n 1).toNat = (num.toNat / 2 ^ n) % 2 := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hpref : num.toNat / 2 ^ n = 2 * (num.toNat / 2 ^ (n + 1)) + (num.toNat / 2 ^ n) % 2 := by
    have h1 : num.toNat / 2 ^ (n + 1) = (num.toNat / 2 ^ n) / 2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [h1]
    exact (Nat.div_add_mod (num.toNat / 2 ^ n) 2).symm
  have hrshToNat :
      (((rem.extractLsb' 0 32) ++ (num.extractLsb' n 1)).cast (by decide) : BitVec 33).toNat =
        2 * rem.toNat + (num.toNat / 2 ^ n) % 2 := by
    rw [BitVec.toNat_cast, bv_append_bit1_toNat, hremExt, hbit]
  have hqBound : q.toNat < 2 ^ 31 := by
    have hnumPow : num.toNat / 2 ^ (n + 1) < 2 ^ 31 := by
      have hpow : 2 ≤ 2 ^ (n + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos n)
      have hdiv : num.toNat / 2 ^ (n + 1) ≤ num.toNat / 2 :=
        Nat.div_le_div_left hpow (by decide)
      have hlt := num.isLt
      omega
    exact Nat.lt_of_le_of_lt (hq ▸ Nat.div_le_self _ _) hnumPow
  have hqExt : (q.extractLsb' 0 31).toNat = q.toNat := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    exact Nat.mod_eq_of_lt hqBound
  have hqCatToNat (b : Bool) :
      (((q.extractLsb' 0 31) ++ BitVec.ofBool b).cast (by decide) : BitVec 32).toNat =
        2 * q.toNat + (if b then 1 else 0) := by
    rw [BitVec.toNat_cast, bv_append_bit1_toNat, hqExt]
    cases b <;> rfl
  have hdecomp :
      num.toNat / 2 ^ n =
        den.toNat * (2 * q.toNat) + (2 * rem.toNat + (num.toNat / 2 ^ n) % 2) := by
    have hda := Nat.div_add_mod (num.toNat / 2 ^ (n + 1)) den.toNat
    rw [← hq, ← hrem] at hda
    have hmul2 : den.toNat * (2 * q.toNat) = 2 * (den.toNat * q.toNat) := by
      rw [Nat.mul_left_comm]
    omega
  have hremBound : rem.toNat < den.toNat := hrem ▸ Nat.mod_lt _ hden
  have hrshLt2d : 2 * rem.toNat + (num.toNat / 2 ^ n) % 2 < 2 * den.toNat := by
    have : (num.toNat / 2 ^ n) % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  generalize hrshDef :
      (((rem.extractLsb' 0 32) ++ (num.extractLsb' n 1)).cast (by decide) : BitVec 33) = rsh
  rw [hrshDef] at hrshToNat
  have hule : (den.setWidth 33).ule rsh = decide (den.toNat ≤ rsh.toNat) := by
    simp [BitVec.ule, hden33]
  rw [hule]
  by_cases hge : den.toNat ≤ rsh.toNat
  · simp only [hge, decide_true, ↓reduceIte, hqCatToNat]
    have hsub : (rsh - den.setWidth 33).toNat = rsh.toNat - den.toNat := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, hden33, hge]), hden33]
    rw [hsub]
    have hEq : num.toNat / 2 ^ n = den.toNat * (2 * q.toNat + 1) + (rsh.toNat - den.toNat) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hRemLt : rsh.toNat - den.toNat < den.toNat := by omega
    refine ⟨?_, ?_⟩
    · rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hRemLt]
    · rw [hEq, Nat.mul_add_div hden, Nat.div_eq_of_lt hRemLt, Nat.add_zero]
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, hqCatToNat, Nat.add_zero]
    have hRemLt : rsh.toNat < den.toNat := by omega
    have hEq : num.toNat / 2 ^ n = den.toNat * (2 * q.toNat) + rsh.toNat := by omega
    refine ⟨?_, ?_⟩
    · rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hRemLt]
    · rw [hEq, Nat.mul_add_div hden, Nat.div_eq_of_lt hRemLt, Nat.add_zero]

private theorem udiv32LoopPure_inv (den num : BitVec 32) (hden : 0 < den.toNat) :
    ∀ (n : Nat), n ≤ 32 → ∀ (rem : BitVec 33) (q : BitVec 32),
      rem.toNat = (num.toNat / 2 ^ n) % den.toNat →
      q.toNat = (num.toNat / 2 ^ n) / den.toNat →
      let (rF, qF) := udiv32LoopPure (den.setWidth 33) num n rem q
      rF.toNat = num.toNat % den.toNat ∧ qF.toNat = num.toNat / den.toNat
  | 0, _, rem, q, hrem, hq => by
      simpa [udiv32LoopPure] using And.intro hrem hq
  | n + 1, hn, rem, q, hrem, hq => by
      have hstep := udiv32StepPure_inv den num n hden (by omega) rem q hrem hq
      dsimp only [udiv32LoopPure]
      exact udiv32LoopPure_inv den num hden n (by omega) _ _ hstep.1 hstep.2

theorem udiv32LoopPure_32_spec (num den : BitVec 32) (hden : den ≠ 0#32) :
    let (rF, qF) := udiv32LoopPure (den.setWidth 33) num 32 0#33 0#32
    qF = BitVec.ofNat 32 (num.toNat / den.toNat) ∧
    rF.extractLsb' 0 32 = BitVec.ofNat 32 (num.toNat % den.toNat) := by
  have hpos : 0 < den.toNat :=
    Nat.pos_of_ne_zero fun h => hden (BitVec.eq_of_toNat_eq (by simpa using h))
  have hdiv0 : num.toNat / 2 ^ 32 = 0 := Nat.div_eq_of_lt num.isLt
  have hinv := udiv32LoopPure_inv den num hpos 32 (Nat.le_refl 32) 0#33 0#32
    (by simp [hdiv0]) (by simp [hdiv0])
  rcases hloop : udiv32LoopPure (den.setWidth 33) num 32 0#33 0#32 with ⟨rF, qF⟩
  rw [hloop] at hinv
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    have hqLt : num.toNat / den.toNat < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) num.isLt
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqLt, hinv.2]
  · apply BitVec.eq_of_toNat_eq
    have hrLt : num.toNat % den.toNat < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ hpos) den.isLt
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat,
      hinv.1, Nat.mod_eq_of_lt hrLt]

/-! ## 8. Sign-Magnitude Signed Division & Unified RV32M Equivalence (`<= std3`) -/

private theorem bit31_eq_msb (x : BitVec 32) : (x.extractLsb' 31 1 != 0#1) = x.msb := by
  have h1 : (x.extractLsb' 31 1 != 0#1) = (x.extractLsb' 31 1).getLsbD 0 := by
    cases h : (x.extractLsb' 31 1).getLsbD 0
    · have : x.extractLsb' 31 1 = 0#1 := by
        ext i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simpa [BitVec.getLsbD_eq_getElem] using h
      simp [this]
    · have : x.extractLsb' 31 1 = 1#1 := by
        ext i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simpa [BitVec.getLsbD_eq_getElem] using h
      simp [this]
  rw [h1]
  simp [BitVec.msb_eq_getLsbD_last]

private theorem msb_true_toInt_lt (x : BitVec 32) (h : x.msb = true) : x.toInt < 0 := by
  simp only [BitVec.toInt_eq_msb_cond, h, ↓reduceIte]
  have := x.isLt
  omega

private theorem msb_false_toInt_nonneg (x : BitVec 32) (h : x.msb = false) : 0 ≤ x.toInt := by
  simp only [BitVec.toInt_eq_msb_cond, h, Bool.false_eq_true, ↓reduceIte]
  omega

private theorem abs_bv32_toNat (x : BitVec 32) :
    (if x.msb then -x else x).toNat = x.toInt.natAbs := by
  cases hmsb : x.msb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.toInt_eq_msb_cond, hmsb]
    simp
  · simp only [↓reduceIte]
    have hlt := msb_true_toInt_lt x hmsb
    have htoInt : x.toInt = (x.toNat : Int) - (2 ^ 32 : Int) := by
      rw [BitVec.toInt_eq_msb_cond, hmsb]; simp
    have hpos : 0 < x.toNat := by
      have : x.toNat ≥ 2 ^ 31 := by
        have := BitVec.msb_eq_decide (x := x)
        rw [hmsb] at this
        simpa using this.symm
      omega
    have hnegToNat : (-x).toNat = 2 ^ 32 - x.toNat := by
      simp only [BitVec.toNat_neg]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hnegToNat, htoInt]
    omega

private theorem neg_eq_ofInt_neg (n : Nat) :
    -(BitVec.ofNat 32 n) = BitVec.ofInt 32 (-(n : Int)) := by
  have h : BitVec.ofNat 32 n = BitVec.ofInt 32 (n : Int) := rfl
  rw [h, ← BitVec.ofInt_neg]

private theorem signed_tdiv_sign_mag (a b : BitVec 32) :
    let aMag := if a.msb then -a else a
    let bMag := if b.msb then -b else b
    let qMag := BitVec.ofNat 32 (aMag.toNat / bMag.toNat)
    (if (a.msb ^^ b.msb) then -qMag else qMag) = BitVec.ofInt 32 (Int.tdiv a.toInt b.toInt) := by
  dsimp only
  rw [abs_bv32_toNat a, abs_bv32_toNat b]
  have hIntAbs : (a.toInt.tdiv b.toInt).natAbs = a.toInt.natAbs / b.toInt.natAbs :=
    Int.natAbs_tdiv a.toInt b.toInt
  cases hma : a.msb <;> cases hmb : b.msb
  · have ha0 : 0 ≤ a.toInt := msb_false_toInt_nonneg a hma
    have hb0 : 0 ≤ b.toInt := msb_false_toInt_nonneg b hmb
    have hq0 : 0 ≤ a.toInt.tdiv b.toInt := Int.tdiv_nonneg ha0 hb0
    simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
    have : ((a.toInt.natAbs / b.toInt.natAbs : Nat) : Int) = a.toInt.tdiv b.toInt := by
      rw [← hIntAbs, Int.natAbs_of_nonneg hq0]
    rw [← this]; rfl
  · have ha0 : 0 ≤ a.toInt := msb_false_toInt_nonneg a hma
    have hbNeg : b.toInt < 0 := msb_true_toInt_lt b hmb
    have hqLe : a.toInt.tdiv b.toInt ≤ 0 := Int.tdiv_nonpos_of_nonneg_of_nonpos ha0 (by omega)
    simp only [Bool.xor_true, Bool.not_false, ↓reduceIte, neg_eq_ofInt_neg]
    congr 1
    rw [← hIntAbs]
    omega
  · have haNeg : a.toInt < 0 := msb_true_toInt_lt a hma
    have hb0 : 0 ≤ b.toInt := msb_false_toInt_nonneg b hmb
    have hqLe : a.toInt.tdiv b.toInt ≤ 0 := by
      have hpos : 0 ≤ (-a.toInt).tdiv b.toInt := Int.tdiv_nonneg (by omega) hb0
      rw [Int.neg_tdiv] at hpos
      omega
    simp only [Bool.xor_false, ↓reduceIte, neg_eq_ofInt_neg]
    congr 1
    rw [← hIntAbs]
    omega
  · have haNeg : a.toInt < 0 := msb_true_toInt_lt a hma
    have hbNeg : b.toInt < 0 := msb_true_toInt_lt b hmb
    have hq0 : 0 ≤ a.toInt.tdiv b.toInt := by
      have hpos : 0 ≤ (-a.toInt).tdiv (-b.toInt) := Int.tdiv_nonneg (by omega) (by omega)
      rw [Int.neg_tdiv, Int.tdiv_neg, Int.neg_neg] at hpos
      exact hpos
    simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
    have : ((a.toInt.natAbs / b.toInt.natAbs : Nat) : Int) = a.toInt.tdiv b.toInt := by
      rw [← hIntAbs, Int.natAbs_of_nonneg hq0]
    rw [← this]; rfl

private theorem signed_tmod_sign_mag (a b : BitVec 32) :
    let aMag := if a.msb then -a else a
    let bMag := if b.msb then -b else b
    let rMag := BitVec.ofNat 32 (aMag.toNat % bMag.toNat)
    (if a.msb then -rMag else rMag) = BitVec.ofInt 32 (Int.tmod a.toInt b.toInt) := by
  dsimp only
  rw [abs_bv32_toNat a, abs_bv32_toNat b]
  have hIntAbs : (a.toInt.tmod b.toInt).natAbs = a.toInt.natAbs % b.toInt.natAbs :=
    Int.natAbs_tmod a.toInt b.toInt
  cases hma : a.msb
  · have ha0 : 0 ≤ a.toInt := msb_false_toInt_nonneg a hma
    have hr0 : 0 ≤ a.toInt.tmod b.toInt := Int.tmod_nonneg b.toInt ha0
    simp only [Bool.false_eq_true, ↓reduceIte]
    have : ((a.toInt.natAbs % b.toInt.natAbs : Nat) : Int) = a.toInt.tmod b.toInt := by
      rw [← hIntAbs, Int.natAbs_of_nonneg hr0]
    rw [← this]; rfl
  · have haNeg : a.toInt < 0 := msb_true_toInt_lt a hma
    have hrLe : a.toInt.tmod b.toInt ≤ 0 := by
      have hpos : 0 ≤ (-a.toInt).tmod b.toInt := Int.tmod_nonneg b.toInt (by omega)
      rw [Int.neg_tmod] at hpos
      omega
    simp only [↓reduceIte, neg_eq_ofInt_neg]
    congr 1
    rw [← hIntAbs]
    omega

private theorem bMag_ne_zero (b : BitVec 32) (hb : b ≠ 0#32) :
    (if b.msb then -b else b) ≠ 0#32 := by
  intro h
  have hnat := congrArg BitVec.toNat h
  rw [abs_bv32_toNat] at hnat
  have hbi : b.toInt = 0 := Int.natAbs_eq_zero.mp (by simpa using hnat)
  exact hb (BitVec.eq_of_toInt_eq (by simpa using hbi))

private theorem rv32imDivBody_eval_parts (isSigned isRem : Bool) (a b : BitVec 32) :
    let op : BitVec 3 :=
      if isRem then (if isSigned then 6#3 else 7#3)
      else (if isSigned then 4#3 else 5#3)
    (rv32imDivBody (var := QType.interp) (fn := QType.interpFn)
      (.var op) (.var a) (.var b)).interp =
      let aNeg := isSigned && a.msb
      let bNeg := isSigned && b.msb
      let aMag := if aNeg then -a else a
      let bMag := if bNeg then -b else b
      let (rF, qF) := udiv32LoopPure (bMag.setWidth 33) aMag 32 0#33 0#32
      let qS := if (aNeg ^^ bNeg) then -qF else qF
      let rS := if aNeg then -(rF.extractLsb' 0 32) else rF.extractLsb' 0 32
      let qOut :=
        if b == 0#32 then 0xFFFFFFFF#32
        else if isSigned && (a == 0x80000000#32) && (b == 0xFFFFFFFF#32) then 0x80000000#32
        else qS
      let rOut :=
        if b == 0#32 then a
        else if isSigned && (a == 0x80000000#32) && (b == 0xFFFFFFFF#32) then 0#32
        else rS
      if isRem then rOut else qOut := by
  have hAndOfBool (x y : Bool) :
      BitVec.ofBool x &&& BitVec.ofBool y = BitVec.ofBool (x && y) := by
    cases x <;> cases y <;> rfl
  have hXorOfBool (x y : Bool) :
      BitVec.ofBool x ^^^ BitVec.ofBool y = BitVec.ofBool (x ^^ y) := by
    cases x <;> cases y <;> rfl
  have hOfBoolBne (x : Bool) : (BitVec.ofBool x != 0#1) = x := by
    cases x <;> rfl
  have hBit31 (x : BitVec 32) : x.extractLsb' 31 1 = BitVec.ofBool x.msb := by
    have hb := bit31_eq_msb x
    rcases QType.bool_cases (x.extractLsb' 31 1) with h0 | h1
    · rw [h0] at hb ⊢; rw [← hb]; rfl
    · rw [h1] at hb ⊢; rw [← hb]; rfl
  have hc40 : ~~~((4#3 : BitVec 3).extractLsb' 0 1) = BitVec.ofBool true := by decide
  have hc41 : (4#3 : BitVec 3).extractLsb' 1 1 = BitVec.ofBool false := by decide
  have hc50 : ~~~((5#3 : BitVec 3).extractLsb' 0 1) = BitVec.ofBool false := by decide
  have hc51 : (5#3 : BitVec 3).extractLsb' 1 1 = BitVec.ofBool false := by decide
  have hc60 : ~~~((6#3 : BitVec 3).extractLsb' 0 1) = BitVec.ofBool true := by decide
  have hc61 : (6#3 : BitVec 3).extractLsb' 1 1 = BitVec.ofBool true := by decide
  have hc70 : ~~~((7#3 : BitVec 3).extractLsb' 0 1) = BitVec.ofBool false := by decide
  have hc71 : (7#3 : BitVec 3).extractLsb' 1 1 = BitVec.ofBool true := by decide
  cases isRem <;> cases isSigned <;> (
    dsimp only [rv32imDivBody, mkUdiv32, QEExpr.interp, QExpr.interp,
      qNot, qBit, qSlice, qAnd, qEqConst, QUnop.interp, QBinop.interp]
    rw [mkUdiv32Loop_interp]
    dsimp only [QEExpr.interp, QExpr.interp, qSlice, qAnd, qEqConst, QUnop.interp, QBinop.interp]
    simp only [hc40, hc41, hc50, hc51, hc60, hc61, hc70, hc71,
      hBit31, hAndOfBool, hXorOfBool, hOfBoolBne, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Bool.xor_false])

theorem rv32imDivBody_equiv_spec (op : MulDivOp) (h : op.isDivRem = true) (a b : BitVec 32) :
    (rv32imDivBody (var := QType.interp) (fn := QType.interpFn)
      (.var op.toBv) (.var a) (.var b)).interp = op.eval a b := by
  cases op with
  | mul | mulh | mulhsu | mulhu => cases h
  | div =>
      have hp := rv32imDivBody_eval_parts true false a b
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hp
      change (rv32imDivBody (var := QType.interp) (fn := QType.interpFn)
        (.var 4#3) (.var a) (.var b)).interp = MulDivOp.eval .div a b
      rw [hp]
      simp only [MulDivOp.eval]
      by_cases hb0 : b = 0#32
      · subst hb0; rfl
      · have hbeq0 : (b == 0#32) = false := beq_false_of_ne hb0
        simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
        by_cases hov : a == 0x80000000#32 && b == 0xFFFFFFFF#32
        · simp only [hov, ↓reduceIte]
        · simp only [hov, Bool.false_eq_true, ↓reduceIte]
          have hloop := udiv32LoopPure_32_spec (if a.msb then -a else a)
            (if b.msb then -b else b) (bMag_ne_zero b hb0)
          rcases hl : udiv32LoopPure ((if b.msb then -b else b).setWidth 33)
            (if a.msb then -a else a) 32 0#33 0#32 with ⟨rF, qF⟩
          rw [hl] at hloop
          dsimp only
          rw [hloop.1]
          exact signed_tdiv_sign_mag a b
  | divu =>
      have hp := rv32imDivBody_eval_parts false false a b
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.xor_self] at hp
      change (rv32imDivBody (var := QType.interp) (fn := QType.interpFn)
        (.var 5#3) (.var a) (.var b)).interp = MulDivOp.eval .divu a b
      rw [hp]
      simp only [MulDivOp.eval]
      by_cases hb0 : b = 0#32
      · subst hb0; rfl
      · have hbeq0 : (b == 0#32) = false := beq_false_of_ne hb0
        simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
        have hloop := udiv32LoopPure_32_spec a b hb0
        rcases hl : udiv32LoopPure (b.setWidth 33) a 32 0#33 0#32 with ⟨rF, qF⟩
        rw [hl] at hloop
        exact hloop.1
  | rem =>
      have hp := rv32imDivBody_eval_parts true true a b
      simp only [↓reduceIte, Bool.true_and] at hp
      change (rv32imDivBody (var := QType.interp) (fn := QType.interpFn)
        (.var 6#3) (.var a) (.var b)).interp = MulDivOp.eval .rem a b
      rw [hp]
      simp only [MulDivOp.eval]
      by_cases hb0 : b = 0#32
      · subst hb0; rfl
      · have hbeq0 : (b == 0#32) = false := beq_false_of_ne hb0
        simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
        by_cases hov : a == 0x80000000#32 && b == 0xFFFFFFFF#32
        · simp only [hov, ↓reduceIte]
        · simp only [hov, Bool.false_eq_true, ↓reduceIte]
          have hloop := udiv32LoopPure_32_spec (if a.msb then -a else a)
            (if b.msb then -b else b) (bMag_ne_zero b hb0)
          rcases hl : udiv32LoopPure ((if b.msb then -b else b).setWidth 33)
            (if a.msb then -a else a) 32 0#33 0#32 with ⟨rF, qF⟩
          rw [hl] at hloop
          dsimp only
          rw [hloop.2]
          exact signed_tmod_sign_mag a b
  | remu =>
      have hp := rv32imDivBody_eval_parts false true a b
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hp
      change (rv32imDivBody (var := QType.interp) (fn := QType.interpFn)
        (.var 7#3) (.var a) (.var b)).interp = MulDivOp.eval .remu a b
      rw [hp]
      simp only [MulDivOp.eval]
      by_cases hb0 : b = 0#32
      · subst hb0; rfl
      · have hbeq0 : (b == 0#32) = false := beq_false_of_ne hb0
        simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
        have hloop := udiv32LoopPure_32_spec a b hb0
        rcases hl : udiv32LoopPure (b.setWidth 33) a 32 0#33 0#32 with ⟨rF, qF⟩
        rw [hl] at hloop
        exact hloop.2

private theorem rv32imDivBody_var_eq
    (op : QExpr QType.interp QType.interpFn (.bits 3))
    (a b : QExpr QType.interp QType.interpFn (.bits 32)) :
    (rv32imDivBody op a b).interp =
      (rv32imDivBody (var := QType.interp) (fn := QType.interpFn)
        (.var op.interp) (.var a.interp) (.var b.interp)).interp := by
  dsimp only [rv32imDivBody, mkUdiv32, qNot, qBit, qSlice, qAnd, qEqConst,
    QEExpr.interp, QExpr.interp]
  rw [mkUdiv32Loop_interp, mkUdiv32Loop_interp]
  rfl

theorem rv32imDivFns_equiv_spec (op : MulDivOp) (h : op.isDivRem = true) (a b : BitVec 32) :
    (@rv32imDivFns QType.interp QType.interpFn).interp (mkMulDivIn op.toBv a b) = op.eval a b := by
  dsimp only [rv32imDivFns, QFns.interp, mkMulDivIn]
  rw [rv32imDivBody_var_eq]
  exact rv32imDivBody_equiv_spec op h a b

theorem rv32imMulDivBody_equiv_spec (op : MulDivOp) (a b : BitVec 32) :
    (rv32imMulDivBody (var := QType.interp) (fn := QType.interpFn)
      (.var op.toBv) (.var a) (.var b)).interp = op.eval a b := by
  dsimp only [rv32imMulDivBody, QEExpr.interp, QExpr.interp, qBit, qSlice, QUnop.interp]
  cases op with
  | mul | mulh | mulhsu | mulhu =>
      exact rv32imMulBody_equiv_spec _ rfl a b
  | div | divu | rem | remu =>
      exact rv32imDivBody_equiv_spec _ rfl a b

theorem rv32imMulDivBody_equiv_ofBv (f3 : BitVec 3) (a b : BitVec 32) :
    (rv32imMulDivBody (var := QType.interp) (fn := QType.interpFn)
      (.var f3) (.var a) (.var b)).interp = (MulDivOp.ofBv f3).eval a b := by
  have h := rv32imMulDivBody_equiv_spec (MulDivOp.ofBv f3) a b
  rwa [mulDivOp_toBv_ofBv] at h

theorem rv32imMulDivBody_var_eq
    (op : QExpr QType.interp QType.interpFn (.bits 3))
    (a b : QExpr QType.interp QType.interpFn (.bits 32)) :
    (rv32imMulDivBody op a b).interp =
      (rv32imMulDivBody (var := QType.interp) (fn := QType.interpFn)
        (.var op.interp) (.var a.interp) (.var b.interp)).interp := by
  dsimp only [rv32imMulDivBody, QEExpr.interp, QExpr.interp]
  rfl

theorem rv32imMulDivFns_equiv_spec (op : MulDivOp) (a b : BitVec 32) :
    (@rv32imMulDivFns QType.interp QType.interpFn).interp (mkMulDivIn op.toBv a b) =
      op.eval a b := by
  dsimp only [rv32imMulDivFns, QFns.interp, mkMulDivIn]
  rw [rv32imMulDivBody_var_eq]
  exact rv32imMulDivBody_equiv_spec op a b

theorem rv32imMulDivFns_equiv_ofBv (f3 : BitVec 3) (a b : BitVec 32) :
    (@rv32imMulDivFns QType.interp QType.interpFn).interp (mkMulDivIn f3 a b) =
      (MulDivOp.ofBv f3).eval a b := by
  have h := rv32imMulDivFns_equiv_spec (MulDivOp.ofBv f3) a b
  rwa [mulDivOp_toBv_ofBv] at h

end LeanQbe.T.Examples.Quartz.Rv32im.MulDiv
