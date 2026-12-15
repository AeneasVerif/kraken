/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
public import LeanQbe.T.Examples.Quartz.Rv32im.Isa
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab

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
    (quartz| mul(64, ab.1, ab.2))

/-- Shared 64-bit multiplier body serving `MUL`, `MULH`, `MULHSU`, and `MULHU`. -/
def rv32imMulBody {var fn} (op : QExpr var fn (.bits 3))
    (a b : QExpr var fn (.bits 32)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let isMul := ($op == 0#3)
    let isMulh := ($op == 1#3)
    let isMulhsu := ($op == 2#3)
    let aSigned := isMulh || isMulhsu
    let aExt := if aSigned then sext(64, $a) else zext(64, $a)
    let bExt := if isMulh then sext(64, $b) else zext(64, $b)
    let prod := aExt * bExt
    if isMul then prod[31:0] else prod[63:32])

/-- Packable `QFns` package for the shared 64-bit RV32M multiplier subunit. -/
def rv32imMulFns {var fn} : QFns var fn rv32imMulDivInTy (.bits 32) :=
  .retFn "rv32imMul" "mulIn" fun inp =>
    rv32imMulBody (quartz| inp.op) (quartz| inp.a) (quartz| inp.b)

/-! ## 3. 32-Stage Restoring Binary Divider (`DIV/DIVU/REM/REMU`) -/

/-- Recursive `remSteps`-stage restoring binary unsigned long divider in Quartz `QEExpr`. -/
def mkUdiv32Loop {var fn} {t : QType} :
    (remSteps : Nat) →
    var (.bits 33) → var (.bits 32) → var (.bits 33) → var (.bits 32) →
    (QExpr var fn (.bits 32) → QExpr var fn (.bits 32) → QEExpr var fn t) →
    QEExpr var fn t
  | 0, _, _, rem, q, k => k (quartz| q) (quartz| rem[31:0])
  | n + 1, den33, num, rem, q, k =>
      (quartz|
        let rsh := rem[31:0] ++ num[$n]
        let ge := rsh >= den33
        let remNext := if ge then rsh - den33 else rsh
        let qNext := q[30:0] ++ ge
        $(mkUdiv32Loop n den33 num remNext qNext k))

/-- 32-bit combinational unsigned restoring divider (`num / den`, `num % den`). -/
def mkUdiv32 {var fn} {t : QType}
    (num den : QExpr var fn (.bits 32))
    (k : QExpr var fn (.bits 32) → QExpr var fn (.bits 32) → QEExpr var fn t) :
    QEExpr var fn t :=
  (quartz|
    let numV := $num
    let den33 := zext(33, $den)
    let rem0 := 0#33
    let q0 := 0#32
    $(mkUdiv32Loop 32 den33 numV rem0 q0 k))

/-- Sign-magnitude RV32M divider body serving `DIV`, `DIVU`, `REM`, and `REMU`
per RISC-V Unprivileged Spec §7.2 Table 7.1. -/
def rv32imDivBody {var fn} (op : QExpr var fn (.bits 3))
    (a b : QExpr var fn (.bits 32)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let isSigned := ~~~($op[0])
    let isRem := $op[1]
    let aNeg := isSigned && $a[31]
    let bNeg := isSigned && $b[31]
    let aMag := if aNeg then -$a else $a
    let bMag := if bNeg then -$b else $b
    $(mkUdiv32 (quartz| aMag) (quartz| bMag) fun qMag rMag =>
      (quartz|
        let qSignNeg := aNeg ^^^ bNeg
        let qSigned := if qSignNeg then -$qMag else $qMag
        let rSigned := if aNeg then -$rMag else $rMag
        let isZero := ($b == 0#32)
        let isOvf := isSigned && (($a == 0x80000000#32) && ($b == 0xFFFFFFFF#32))
        let qOut :=
          if isZero then 0xFFFFFFFF#32 else if isOvf then 0x80000000#32 else qSigned
        let rOut := if isZero then $a else if isOvf then 0#32 else rSigned
        if isRem then rOut else qOut)))

/-- Packable `QFns` package for the 32-bit RV32M divider subunit. -/
def rv32imDivFns {var fn} : QFns var fn rv32imMulDivInTy (.bits 32) :=
  .retFn "rv32imDiv" "divIn" fun inp =>
    rv32imDivBody (quartz| inp.op) (quartz| inp.a) (quartz| inp.b)

/-! ## 4. Unified 8-Operation RV32M Unit -/

/-- Unified combinational Quartz body implementing all 8 RV32M instructions. -/
def rv32imMulDivBody {var fn} (op : QExpr var fn (.bits 3))
    (a b : QExpr var fn (.bits 32)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let opV := $op
    let aV := $a
    let bV := $b
    let mulR := $(rv32imMulBody (quartz| opV) (quartz| aV) (quartz| bV))
    let divR := $(rv32imDivBody (quartz| opV) (quartz| aV) (quartz| bV))
    if opV[2] then divR else mulR)

/-- Packable `QFns` package for the complete 8-operation RV32M multiply/divide unit. -/
def rv32imMulDivFns {var fn} : QFns var fn rv32imMulDivInTy (.bits 32) :=
  .retFn "rv32imMulDiv" "mdIn" fun inp =>
    rv32imMulDivBody (quartz| inp.op) (quartz| inp.a) (quartz| inp.b)

end LeanQbe.T.Examples.Quartz.Rv32im.MulDiv

public section

namespace LeanQbe.T.Examples.Quartz.Rv32im.MulDiv

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
open LeanQbe.T.Examples.Quartz.Rv32im.Isa

/-! ## 5. Modular PHOAS Parametricity & Well-Formedness (`<= std3`) -/

theorem rv32imMulDivInTy_wf : rv32imMulDivInTy.wf = true := rfl

theorem rv32imMulU64Fns_wf : QFns.Wf (fun _ _ => rv32imMulU64Fns) :=
  QFns.wf_of_roundtrip _ fun _ _ => rfl

private theorem qer_w1 {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2} {x : Σ t, var1 t × var2 t} {t : QType}
    {e1 : QExpr var1 fn1 t} {e2 : QExpr var2 fn2 t} (h : QExprRel Γv Γf e1 e2) :
    QExprRel (x :: Γv) Γf e1 e2 :=
  h.mono (fun _ => .tail _) (fun _ h => h)

private theorem qer_w2 {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2} {x y : Σ t, var1 t × var2 t} {t : QType}
    {e1 : QExpr var1 fn1 t} {e2 : QExpr var2 fn2 t} (h : QExprRel Γv Γf e1 e2) :
    QExprRel (x :: y :: Γv) Γf e1 e2 :=
  qer_w1 (qer_w1 h)

theorem rv32imMulBody_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {op1 : QExpr var1 fn1 (.bits 3)} {op2 : QExpr var2 fn2 (.bits 3)}
    {a1 : QExpr var1 fn1 (.bits 32)} {a2 : QExpr var2 fn2 (.bits 32)}
    {b1 : QExpr var1 fn1 (.bits 32)} {b2 : QExpr var2 fn2 (.bits 32)}
    (hop : QExprRel Γv Γf op1 op2) (ha : QExprRel Γv Γf a1 a2) (hb : QExprRel Γv Γf b1 b2) :
    QEExprRel Γv Γf (rv32imMulBody op1 a1 b1) (rv32imMulBody op2 a2 b2) := by
  dsimp only [rv32imMulBody]
  refine .letE _ (.binop .eqBits hop (.const _)) fun _ _ =>
    .letE _ (.binop .eqBits (qer_w1 hop) (.const _)) fun _ _ =>
    .letE _ (.binop .eqBits (qer_w2 hop) (.const _)) fun _ _ =>
    .letE _ (.binop .or (.var (.tail _ (.head _))) (.var (.head _))) fun _ _ =>
    have ha4 := qer_w2 (qer_w2 ha)
    .bind _ (.ite (.var (.head _)) (.ret (.unop (.resize true) ha4))
      (.ret (.unop (.resize false) ha4))) fun _ _ =>
    have hb5 := qer_w1 (qer_w2 (qer_w2 hb))
    .bind _ (.ite (.var (.tail _ (.tail _ (.tail _ (.head _)))))
      (.ret (.unop (.resize true) hb5)) (.ret (.unop (.resize false) hb5))) fun _ _ =>
    .letE _ (.binop .mul (.var (.tail _ (.head _))) (.var (.head _))) fun _ _ =>
    .ite (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
      (.ret (.unop (.slice 0 32) (.var (.head _))))
      (.ret (.unop (.slice 32 32) (.var (.head _))))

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
        (mkUdiv32Loop n den2 num2 rem2 q2 k2) := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrem hq hk
    exact hk (fun h => h) (.var hq) (.unop (.slice 0 32) (.var hrem))
  | succ n ih =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hden hnum hrem hq hk
    dsimp only [mkUdiv32Loop]
    refine .letE _
      (.binop .app (.unop (.slice n 1) (.var hnum)) (.unop (.slice 0 32) (.var hrem)))
      fun _ _ =>
    .letE _ (.binop (.compare false .ge) (.var (.head _)) (.var (.tail _ hden))) fun _ _ =>
    .letE _ (.ite (.var (.head _))
      (.binop .sub (.var (.tail _ (.head _))) (.var (.tail _ (.tail _ hden))))
      (.var (.tail _ (.head _)))) fun _ _ =>
    .letE _ (.binop .app (.var (.tail _ (.head _)))
      (.unop (.slice 0 31) (.var (.tail _ (.tail _ (.tail _ hq)))))) fun _ _ =>
    ih (.tail _ (.tail _ (.tail _ (.tail _ hden))))
      (.tail _ (.tail _ (.tail _ (.tail _ hnum)))) (.tail _ (.head _)) (.head _)
      (fun hsub => hk (fun h => hsub (.tail _ (.tail _ (.tail _ (.tail _ h))))))

theorem rv32imDivBody_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {op1 : QExpr var1 fn1 (.bits 3)} {op2 : QExpr var2 fn2 (.bits 3)}
    {a1 : QExpr var1 fn1 (.bits 32)} {a2 : QExpr var2 fn2 (.bits 32)}
    {b1 : QExpr var1 fn1 (.bits 32)} {b2 : QExpr var2 fn2 (.bits 32)}
    (hop : QExprRel Γv Γf op1 op2) (ha : QExprRel Γv Γf a1 a2) (hb : QExprRel Γv Γf b1 b2) :
    QEExprRel Γv Γf (rv32imDivBody op1 a1 b1) (rv32imDivBody op2 a2 b2) := by
  dsimp only [rv32imDivBody, mkUdiv32]
  refine .letE _ (.unop .not (.unop (.slice 0 1) hop)) fun _ _ =>
    .letE _ (.unop (.slice 1 1) (qer_w1 hop)) fun _ _ =>
    have ha2 := qer_w2 ha
    .letE _ (.binop .and (.var (.tail _ (.head _))) (.unop (.slice 31 1) ha2)) fun _ _ =>
    have hb3 := qer_w1 (qer_w2 hb)
    .letE _ (.binop .and (.var (.tail _ (.tail _ (.head _)))) (.unop (.slice 31 1) hb3))
      fun _ _ =>
    have ha4 := qer_w2 ha2
    .bind _ (.ite (.var (.tail _ (.head _))) (.ret (.unop .opp ha4)) (.ret ha4)) fun _ _ =>
    have hb5 := qer_w2 hb3
    .bind _ (.ite (.var (.tail _ (.head _))) (.ret (.unop .opp hb5)) (.ret hb5)) fun _ _ =>
    .letE _ (.var (.tail _ (.head _))) fun _ _ =>
    .letE _ (.unop (.resize false) (.var (.tail _ (.head _)))) fun _ _ =>
    .letE _ (.const (t := .bits 33) 0#33) fun _ _ =>
    .letE _ (.const (t := .bits 32) 0#32) fun _ _ =>
    mkUdiv32Loop_rel 32
      (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _))))
      (.tail _ (.head _)) (.head _)
      (fun hsub hq hr =>
        have hSub : ∀ p, p ∈ Γv → p ∈ _ := fun _ h =>
          hsub (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ (.tail _ (.tail _ (.tail _ h))))))))))
        have hIsS := hsub (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
        have hIsR := hsub (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.head _)))))))))
        have hAN := hsub (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.head _))))))))
        have hBN := hsub (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
        .letE _ (.binop .xor (.var hAN) (.var hBN)) fun _ _ =>
        have hq1 := qer_w1 hq
        .bind _ (.ite (.var (.head _)) (.ret (.unop .opp hq1)) (.ret hq1)) fun _ _ =>
        have hr2 := qer_w2 hr
        .bind _ (.ite (.var (.tail _ (.tail _ hAN))) (.ret (.unop .opp hr2)) (.ret hr2))
          fun _ _ =>
        have hb3' := qer_w1 (qer_w2 (hb.mono hSub fun _ h => h))
        .letE _ (.binop .eqBits hb3' (.const _)) fun _ _ =>
        have ha4' := qer_w2 (qer_w2 (ha.mono hSub fun _ h => h))
        .letE _ (.binop .and (.var (.tail _ (.tail _ (.tail _ (.tail _ hIsS)))))
          (.binop .and (.binop .eqBits ha4' (.const _)) (.binop .eqBits (qer_w1 hb3') (.const _))))
          fun _ _ =>
        .letE _ (.ite (.var (.tail _ (.head _))) (.const _)
          (.ite (.var (.head _)) (.const _) (.var (.tail _ (.tail _ (.tail _ (.head _)))))))
          fun _ _ =>
        .bind _ (.ite (.var (.tail _ (.tail _ (.head _)))) (.ret (qer_w2 ha4'))
          (.ite (.var (.tail _ (.head _))) (.ret (.const _))
            (.ret (.var (.tail _ (.tail _ (.tail _ (.head _)))))))) fun _ _ =>
        .ite (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hIsR))))))))
          (.ret (.var (.head _))) (.ret (.var (.tail _ (.head _)))))

theorem rv32imMulDivBody_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {op1 : QExpr var1 fn1 (.bits 3)} {op2 : QExpr var2 fn2 (.bits 3)}
    {a1 : QExpr var1 fn1 (.bits 32)} {a2 : QExpr var2 fn2 (.bits 32)}
    {b1 : QExpr var1 fn1 (.bits 32)} {b2 : QExpr var2 fn2 (.bits 32)}
    (hop : QExprRel Γv Γf op1 op2) (ha : QExprRel Γv Γf a1 a2) (hb : QExprRel Γv Γf b1 b2) :
    QEExprRel Γv Γf (rv32imMulDivBody op1 a1 b1) (rv32imMulDivBody op2 a2 b2) := by
  dsimp only [rv32imMulDivBody]
  refine .letE _ hop fun _ _ =>
    .letE _ (qer_w1 ha) fun _ _ =>
    .letE _ (qer_w2 hb) fun _ _ =>
    .bind _ (rv32imMulBody_rel (.var (.tail _ (.tail _ (.head _))))
      (.var (.tail _ (.head _))) (.var (.head _))) fun _ _ =>
    .bind _ (rv32imDivBody_rel (.var (.tail _ (.tail _ (.tail _ (.head _)))))
      (.var (.tail _ (.tail _ (.head _)))) (.var (.tail _ (.head _)))) fun _ _ =>
    .ite (.unop (.slice 2 1) (.var (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
      (.ret (.var (.head _))) (.ret (.var (.tail _ (.head _))))

theorem rv32imMulFns_wf : QFns.Wf (fun _ _ => rv32imMulFns) :=
  QFns.wf_of_roundtrip _ fun _ _ => rfl

theorem rv32imDivFns_wf : QFns.Wf (fun _ _ => rv32imDivFns) := fun _ _ _ _ =>
  .retFn _ _ fun _ _ => rv32imDivBody_rel
    (.get _ (.var (.head _)) (.const _))
    (.get _ (.var (.head _)) (.const _))
    (.get _ (.var (.head _)) (.const _))

theorem rv32imMulDivFns_wf : QFns.Wf (fun _ _ => rv32imMulDivFns) := fun _ _ _ _ =>
  .retFn _ _ fun _ _ => rv32imMulDivBody_rel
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
  dsimp only [QBinop.interp]
  simp [BitVec.toNat_mul]

theorem rv32imMulBody_equiv_spec (op : MulDivOp) (h : op.isMul = true) (a b : BitVec 32) :
    (rv32imMulBody (var := QType.interp) (fn := QType.interpFn)
      (.var op.toBv) (.var a) (.var b)).interp = op.eval a b := by
  cases op with
  | mul =>
      dsimp only [rv32imMulBody, MulDivOp.toBv, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp]
      change (QBinop.interp (.mul (n := 64) (m := 64) (z := 64))
        (a.setWidth 64) (b.setWidth 64)).extractLsb' 0 32 = MulDivOp.eval .mul a b
      rw [qBinop_mul64_eq, mul_eq_low32_mul64_unsigned]
  | mulh =>
      dsimp only [rv32imMulBody, MulDivOp.toBv, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp]
      change (QBinop.interp (.mul (n := 64) (m := 64) (z := 64))
        (a.signExtend 64) (b.signExtend 64)).extractLsb' 32 32 = MulDivOp.eval .mulh a b
      rw [qBinop_mul64_eq]; rfl
  | mulhsu =>
      dsimp only [rv32imMulBody, MulDivOp.toBv, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp]
      change (QBinop.interp (.mul (n := 64) (m := 64) (z := 64))
        (a.signExtend 64) (b.setWidth 64)).extractLsb' 32 32 = MulDivOp.eval .mulhsu a b
      rw [qBinop_mul64_eq]; rfl
  | mulhu =>
      dsimp only [rv32imMulBody, MulDivOp.toBv, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp]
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
  dsimp only [rv32imMulBody, QEExpr.interp, QExpr.interp]
  rfl

theorem rv32imMulFns_equiv_spec (op : MulDivOp) (h : op.isMul = true) (a b : BitVec 32) :
    (@rv32imMulFns QType.interp QType.interpFn).interp (mkMulDivIn op.toBv a b) = op.eval a b := by
  dsimp only [rv32imMulFns, QFns.interp, mkMulDivIn]
  rw [rv32imMulBody_var_eq]
  exact rv32imMulBody_equiv_spec op h a b

/-! ## 7. 32-Stage Restoring Divider Correctness (`<= std3`) -/

private theorem bv_append_bit1_toNat {w : Nat} (x : BitVec w) (b : BitVec 1) :
    (x ++ b).toNat = 2 * x.toNat + b.toNat := by
  simp only [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.pow_one]
  rw [Nat.mul_comm x.toNat 2]
  rcases QType.bool_cases b with rfl | rfl
  · change (2 * x.toNat ||| 0) = 2 * x.toNat + 0; rw [Nat.or_zero, Nat.add_zero]
  · change (2 * x.toNat ||| 1) = 2 * x.toNat + 1
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      have h1 : (1 : Nat).testBit (k + 1) = false := by simp [Nat.testBit_succ]
      rw [Nat.testBit_or, h1, Bool.or_false]
      simp only [Nat.testBit_succ]
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2),
        Nat.mul_add_div (by decide : 0 < 2), Nat.add_zero]

private theorem mkUdiv32Loop_interp {t : QType} :
    ∀ (n : Nat) (den33 : BitVec 33) (num : BitVec 32) (rem : BitVec 33) (q : BitVec 32)
      (k : QExpr QType.interp QType.interpFn (.bits 32) →
           QExpr QType.interp QType.interpFn (.bits 32) →
           QEExpr QType.interp QType.interpFn t),
      (mkUdiv32Loop n den33 num rem q k).interp =
        let (rF, qF) := udiv32LoopPure den33 num n rem q
        (k (.var qF) (qSlice 0 32 (.var rF))).interp := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; rfl
  | succ n ih =>
    intro den33 num rem q k
    dsimp only [mkUdiv32Loop, udiv32LoopPure, udiv32StepPure, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp]
    cases den33.ule ((rem.extractLsb' 0 32 ++ num.extractLsb' n 1).cast (by decide)) <;>
      exact ih den33 num _ _ k

private theorem udiv32StepPure_inv (den : BitVec 32) (num : BitVec 32) (n : Nat)
    (hden : 0 < den.toNat) (rem : BitVec 33) (q : BitVec 32)
    (hrem : rem.toNat = (num.toNat / 2 ^ (n + 1)) % den.toNat)
    (hq : q.toNat = (num.toNat / 2 ^ (n + 1)) / den.toNat) :
    let (r', q') := udiv32StepPure (den.setWidth 33) num n rem q
    r'.toNat = (num.toNat / 2 ^ n) % den.toNat ∧
    q'.toNat = (num.toNat / 2 ^ n) / den.toNat := by
  dsimp only [udiv32StepPure]
  have hden33 : (den.setWidth 33).toNat = den.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans den.isLt (by decide))]
  have hremBound : rem.toNat < den.toNat := hrem ▸ Nat.mod_lt _ hden
  have hremExt : (rem.extractLsb' 0 32).toNat = rem.toNat := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
      Nat.mod_eq_of_lt (Nat.lt_trans hremBound den.isLt)]
  have hbit : (num.extractLsb' n 1).toNat = (num.toNat / 2 ^ n) % 2 := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hpref : num.toNat / 2 ^ n = 2 * (num.toNat / 2 ^ (n + 1)) + (num.toNat / 2 ^ n) % 2 := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod _ 2).symm
  have hrshToNat :
      (((rem.extractLsb' 0 32) ++ (num.extractLsb' n 1)).cast (by decide) : BitVec 33).toNat =
        2 * rem.toNat + (num.toNat / 2 ^ n) % 2 := by
    rw [BitVec.toNat_cast, bv_append_bit1_toNat, hremExt, hbit]
  have hqBound : q.toNat < 2 ^ 31 := by
    have hpow : 2 ≤ 2 ^ (n + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos n)
    have hdiv := Nat.div_le_div_left (a := num.toNat) hpow (by decide)
    exact Nat.lt_of_le_of_lt (hq ▸ Nat.div_le_self _ _)
      (Nat.lt_of_le_of_lt hdiv (Nat.div_lt_of_lt_mul num.isLt))
  have hqCatToNat (b : Bool) :
      (((q.extractLsb' 0 31) ++ BitVec.ofBool b).cast (by decide) : BitVec 32).toNat =
        2 * q.toNat + (if b then 1 else 0) := by
    rw [BitVec.toNat_cast, bv_append_bit1_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
      Nat.mod_eq_of_lt hqBound]
    cases b <;> rfl
  have hdecomp :
      num.toNat / 2 ^ n =
        den.toNat * (2 * q.toNat) + (2 * rem.toNat + (num.toNat / 2 ^ n) % 2) := by
    have hda := Nat.div_add_mod (num.toNat / 2 ^ (n + 1)) den.toNat
    rw [← hq, ← hrem] at hda
    exact hpref.trans (by rw [← hda, Nat.mul_add, Nat.mul_left_comm, Nat.add_assoc])
  have hrshLt2d : 2 * rem.toNat + (num.toNat / 2 ^ n) % 2 < 2 * den.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0 < 2)) _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 2 hremBound)
  generalize hrshDef :
      (((rem.extractLsb' 0 32) ++ (num.extractLsb' n 1)).cast (by decide) : BitVec 33) = rsh
  rw [hrshDef] at hrshToNat
  rw [show (den.setWidth 33).ule rsh = decide (den.toNat ≤ rsh.toNat) by
    simp [BitVec.ule, hden33]]
  by_cases hge : den.toNat ≤ rsh.toNat
  · simp only [hge, decide_true, ↓reduceIte, hqCatToNat]
    have hsub : (rsh - den.setWidth 33).toNat = rsh.toNat - den.toNat := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, hden33, hge]), hden33]
    have hEq : num.toNat / 2 ^ n = den.toNat * (2 * q.toNat + 1) + (rsh.toNat - den.toNat) := by
      rw [hdecomp, ← hrshToNat, Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_sub_cancel' hge]
    have hRemLt : rsh.toNat - den.toNat < den.toNat :=
      Nat.sub_lt_left_of_lt_add hge (by rw [← Nat.two_mul]; exact hrshToNat ▸ hrshLt2d)
    rw [hsub]
    exact ⟨by rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hRemLt],
           by rw [hEq, Nat.mul_add_div hden, Nat.div_eq_of_lt hRemLt, Nat.add_zero]⟩
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, hqCatToNat, Nat.add_zero]
    have hRemLt : rsh.toNat < den.toNat := Nat.lt_of_not_le hge
    have hEq : num.toNat / 2 ^ n = den.toNat * (2 * q.toNat) + rsh.toNat := hrshToNat ▸ hdecomp
    exact ⟨by rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hRemLt],
           by rw [hEq, Nat.mul_add_div hden, Nat.div_eq_of_lt hRemLt, Nat.add_zero]⟩

private theorem udiv32LoopPure_inv (den num : BitVec 32) (hden : 0 < den.toNat) :
    ∀ (n : Nat) (rem : BitVec 33) (q : BitVec 32),
      rem.toNat = (num.toNat / 2 ^ n) % den.toNat →
      q.toNat = (num.toNat / 2 ^ n) / den.toNat →
      let (rF, qF) := udiv32LoopPure (den.setWidth 33) num n rem q
      rF.toNat = num.toNat % den.toNat ∧ qF.toNat = num.toNat / den.toNat := by
  intro n
  induction n with
  | zero =>
    intro rem q hrem hq
    simp only [udiv32LoopPure, Nat.pow_zero, Nat.div_one] at hrem hq ⊢
    exact ⟨hrem, hq⟩
  | succ n ih =>
    intro rem q hrem hq
    have hstep := udiv32StepPure_inv den num n hden rem q hrem hq
    exact ih _ _ hstep.1 hstep.2

theorem udiv32LoopPure_32_spec (num den : BitVec 32) (hden : den ≠ 0#32) :
    let (rF, qF) := udiv32LoopPure (den.setWidth 33) num 32 0#33 0#32
    qF = BitVec.ofNat 32 (num.toNat / den.toNat) ∧
    rF.extractLsb' 0 32 = BitVec.ofNat 32 (num.toNat % den.toNat) := by
  have hpos : 0 < den.toNat :=
    Nat.pos_of_ne_zero fun h => hden (BitVec.eq_of_toNat_eq (by simpa using h))
  have hdiv0 : num.toNat / 2 ^ 32 = 0 := Nat.div_eq_of_lt num.isLt
  have hinv := udiv32LoopPure_inv den num hpos 32 0#33 0#32
    (by simp [hdiv0]) (by simp [hdiv0])
  rcases hloop : udiv32LoopPure (den.setWidth 33) num 32 0#33 0#32 with ⟨rF, qF⟩
  rw [hloop] at hinv
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
  · have hqLt : num.toNat / den.toNat < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) num.isLt
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqLt, hinv.2]
  · have hrLt : num.toNat % den.toNat < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ hpos) den.isLt
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat,
      hinv.1, Nat.mod_eq_of_lt hrLt]

/-! ## 8. Sign-Magnitude Signed Division & Unified RV32M Equivalence (`<= std3`) -/

private theorem bit31_eq_msb (x : BitVec 32) : (x.extractLsb' 31 1 != 0#1) = x.msb := by
  rw [BitVec.msb_eq_getLsbD_last]
  have hget : (x.extractLsb' 31 1).getLsbD 0 = x.getLsbD 31 := by simp
  rw [← hget]
  rcases QType.bool_cases (x.extractLsb' 31 1) with h | h <;> rw [h] <;> rfl

private theorem msb_true_toInt_lt (x : BitVec 32) (h : x.msb = true) : x.toInt < 0 := by
  simp only [BitVec.toInt_eq_msb_cond, h, ↓reduceIte]
  have hlt := Int.sub_lt_sub_right (Int.ofNat_lt.mpr x.isLt) ((2 ^ 32 : Nat) : Int)
  rwa [Int.sub_self] at hlt

private theorem msb_false_toInt_nonneg (x : BitVec 32) (h : x.msb = false) : 0 ≤ x.toInt := by
  simp only [BitVec.toInt_eq_msb_cond, h, Bool.false_eq_true, ↓reduceIte]
  exact Int.natCast_nonneg _

private theorem abs_bv32_toNat (x : BitVec 32) :
    (if x.msb then -x else x).toNat = x.toInt.natAbs := by
  cases hmsb : x.msb
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toInt_eq_msb_cond, hmsb, Int.natAbs_natCast]
  · simp only [↓reduceIte, BitVec.toInt_eq_msb_cond, hmsb]
    have hge : 2 ^ 31 ≤ x.toNat := of_decide_eq_true (by simpa [BitVec.msb_eq_decide] using hmsb)
    have hpos : 0 < x.toNat := Nat.lt_of_lt_of_le (by decide) hge
    rw [BitVec.toNat_neg, Nat.mod_eq_of_lt (Nat.sub_lt (by decide) hpos),
      ← Int.natAbs_neg, Int.neg_sub]
    change 2 ^ 32 - x.toNat = ((2 ^ 32 : Nat) - (x.toNat : Int)).natAbs
    rw [← Int.ofNat_sub (Nat.le_of_lt x.isLt), Int.natAbs_natCast]

private theorem neg_eq_ofInt_neg (n : Nat) :
    -(BitVec.ofNat 32 n) = BitVec.ofInt 32 (-(n : Int)) := by
  have h : BitVec.ofNat 32 n = BitVec.ofInt 32 (n : Int) := rfl
  rw [h, ← BitVec.ofInt_neg]

private theorem neg_natAbs_of_nonpos {z : Int} (h : z ≤ 0) : -(z.natAbs : Int) = z := by
  rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (Int.neg_nonneg.mpr h), Int.neg_neg]

private theorem bv_ofInt_sign_mag {z : Int} {n : Nat} (habs : z.natAbs = n) :
    (0 ≤ z → BitVec.ofNat 32 n = BitVec.ofInt 32 z) ∧
    (z ≤ 0 → -(BitVec.ofNat 32 n) = BitVec.ofInt 32 z) := by
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · have : (n : Int) = z := habs ▸ Int.natAbs_of_nonneg hz
    rw [← this]; rfl
  · rw [neg_eq_ofInt_neg, ← habs, neg_natAbs_of_nonpos hz]

private theorem signed_tdiv_sign_mag (a b : BitVec 32) :
    let aMag := if a.msb then -a else a
    let bMag := if b.msb then -b else b
    let qMag := BitVec.ofNat 32 (aMag.toNat / bMag.toNat)
    (if (a.msb ^^ b.msb) then -qMag else qMag) = BitVec.ofInt 32 (Int.tdiv a.toInt b.toInt) := by
  dsimp only
  rw [abs_bv32_toNat a, abs_bv32_toNat b]
  have hSM := bv_ofInt_sign_mag (Int.natAbs_tdiv a.toInt b.toInt)
  cases hma : a.msb <;> cases hmb : b.msb
  · exact hSM.1 (Int.tdiv_nonneg (msb_false_toInt_nonneg a hma) (msb_false_toInt_nonneg b hmb))
  · exact hSM.2 (Int.tdiv_nonpos_of_nonneg_of_nonpos (msb_false_toInt_nonneg a hma)
      (Int.le_of_lt (msb_true_toInt_lt b hmb)))
  · have hpos := Int.tdiv_nonneg (Int.neg_nonneg.mpr (Int.le_of_lt (msb_true_toInt_lt a hma)))
      (msb_false_toInt_nonneg b hmb)
    rw [Int.neg_tdiv] at hpos
    exact hSM.2 (Int.neg_nonneg.mp hpos)
  · have hpos := Int.tdiv_nonneg (Int.neg_nonneg.mpr (Int.le_of_lt (msb_true_toInt_lt a hma)))
      (Int.neg_nonneg.mpr (Int.le_of_lt (msb_true_toInt_lt b hmb)))
    rw [Int.neg_tdiv, Int.tdiv_neg, Int.neg_neg] at hpos
    exact hSM.1 hpos

private theorem signed_tmod_sign_mag (a b : BitVec 32) :
    let aMag := if a.msb then -a else a
    let bMag := if b.msb then -b else b
    let rMag := BitVec.ofNat 32 (aMag.toNat % bMag.toNat)
    (if a.msb then -rMag else rMag) = BitVec.ofInt 32 (Int.tmod a.toInt b.toInt) := by
  dsimp only
  rw [abs_bv32_toNat a, abs_bv32_toNat b]
  have hSM := bv_ofInt_sign_mag (Int.natAbs_tmod a.toInt b.toInt)
  cases hma : a.msb
  · exact hSM.1 (Int.tmod_nonneg b.toInt (msb_false_toInt_nonneg a hma))
  · have hpos := Int.tmod_nonneg b.toInt
      (Int.neg_nonneg.mpr (Int.le_of_lt (msb_true_toInt_lt a hma)))
    rw [Int.neg_tmod] at hpos
    exact hSM.2 (Int.neg_nonneg.mp hpos)

private theorem bMag_ne_zero (b : BitVec 32) (hb : b ≠ 0#32) :
    (if b.msb then -b else b) ≠ 0#32 := by
  intro h
  have hnat := congrArg BitVec.toNat h
  rw [abs_bv32_toNat] at hnat
  have hbi : b.toInt = 0 := Int.natAbs_eq_zero.mp (by simpa using hnat)
  exact hb (BitVec.eq_of_toInt_eq (by simpa using hbi))

private theorem rv32imDivBody_eval_parts (op : BitVec 3) (a b : BitVec 32) :
    let isSigned := !(op.extractLsb' 0 1 != 0#1)
    let isRem := op.extractLsb' 1 1 != 0#1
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
        else if isSigned && ((a == 0x80000000#32) && (b == 0xFFFFFFFF#32)) then 0x80000000#32
        else qS
      let rOut :=
        if b == 0#32 then a
        else if isSigned && ((a == 0x80000000#32) && (b == 0xFFFFFFFF#32)) then 0#32
        else rS
      if isRem then rOut else qOut := by
  have hAnd (x y : Bool) : BitVec.ofBool x &&& BitVec.ofBool y = BitVec.ofBool (x && y) := by
    cases x <;> cases y <;> rfl
  have hXor (x y : Bool) : BitVec.ofBool x ^^^ BitVec.ofBool y = BitVec.ofBool (x ^^ y) := by
    cases x <;> cases y <;> rfl
  have hNot (x : Bool) : ~~~BitVec.ofBool x = BitVec.ofBool (!x) := by cases x <;> rfl
  have hOfB (x : Bool) : (BitVec.ofBool x != 0#1) = x := by cases x <;> rfl
  have hBv1 (x : BitVec 1) : x = BitVec.ofBool (x != 0#1) := by
    rcases QType.bool_cases x with rfl | rfl <;> rfl
  have hBit31 (x : BitVec 32) : x.extractLsb' 31 1 = BitVec.ofBool x.msb := by
    rw [hBv1 (x.extractLsb' 31 1), bit31_eq_msb]
  dsimp only [rv32imDivBody, mkUdiv32, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
  rw [mkUdiv32Loop_interp]
  dsimp only [QEExpr.interp, QExpr.interp, qSlice, QUnop.interp, QBinop.interp]
  rw [hBv1 (op.extractLsb' 0 1), hBv1 (op.extractLsb' 1 1)]
  simp only [hBit31, hNot, hAnd, hXor, hOfB]

private theorem div_signed_equiv (opBv : BitVec 3) (isRem : Bool)
    (hS : (!(opBv.extractLsb' 0 1 != 0#1)) = true) (hR : (opBv.extractLsb' 1 1 != 0#1) = isRem)
    (a b : BitVec 32) :
    (rv32imDivBody (var := QType.interp) (fn := QType.interpFn)
      (.var opBv) (.var a) (.var b)).interp =
      (if isRem then MulDivOp.rem else MulDivOp.div).eval a b := by
  have hp := rv32imDivBody_eval_parts opBv a b
  dsimp only at hp; rw [hS, hR] at hp; rw [hp]
  by_cases hb0 : b = 0#32
  · subst hb0; cases isRem <;> rfl
  · have hbeq0 : (b == 0#32) = false := beq_false_of_ne hb0
    simp only [hbeq0, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    by_cases hov : (a == 0x80000000#32 && b == 0xFFFFFFFF#32) = true
    · cases isRem <;> simp [MulDivOp.eval, hbeq0, hov]
    · have hovf : (a == 0x80000000#32 && b == 0xFFFFFFFF#32) = false := Bool.eq_false_iff.mpr hov
      have hloop := udiv32LoopPure_32_spec (if a.msb then -a else a)
        (if b.msb then -b else b) (bMag_ne_zero b hb0)
      rcases hl : udiv32LoopPure ((if b.msb then -b else b).setWidth 33)
        (if a.msb then -a else a) 32 0#33 0#32 with ⟨rF, qF⟩
      rw [hl] at hloop
      cases isRem
      · simp only [MulDivOp.eval, hbeq0, hovf, Bool.false_eq_true, ↓reduceIte, hloop.1]
        exact signed_tdiv_sign_mag a b
      · simp only [MulDivOp.eval, hbeq0, hovf, Bool.false_eq_true, ↓reduceIte, hloop.2]
        exact signed_tmod_sign_mag a b

private theorem div_unsigned_equiv (opBv : BitVec 3) (isRem : Bool)
    (hS : (!(opBv.extractLsb' 0 1 != 0#1)) = false) (hR : (opBv.extractLsb' 1 1 != 0#1) = isRem)
    (a b : BitVec 32) :
    (rv32imDivBody (var := QType.interp) (fn := QType.interpFn)
      (.var opBv) (.var a) (.var b)).interp =
      (if isRem then MulDivOp.remu else MulDivOp.divu).eval a b := by
  have hp := rv32imDivBody_eval_parts opBv a b
  dsimp only at hp; rw [hS, hR] at hp; rw [hp]
  by_cases hb0 : b = 0#32
  · subst hb0; cases isRem <;> rfl
  · have hbeq0 : (b == 0#32) = false := beq_false_of_ne hb0
    have hloop := udiv32LoopPure_32_spec a b hb0
    rcases hl : udiv32LoopPure (b.setWidth 33) a 32 0#33 0#32 with ⟨rF, qF⟩
    rw [hl] at hloop
    cases isRem
    · simp only [MulDivOp.eval, hbeq0, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
        Bool.xor_self, hl]
      exact hloop.1
    · simp only [MulDivOp.eval, hbeq0, Bool.false_eq_true, ↓reduceIte, Bool.false_and, hl]
      exact hloop.2

theorem rv32imDivBody_equiv_spec (op : MulDivOp) (h : op.isDivRem = true) (a b : BitVec 32) :
    (rv32imDivBody (var := QType.interp) (fn := QType.interpFn)
      (.var op.toBv) (.var a) (.var b)).interp = op.eval a b := by
  cases op with
  | mul | mulh | mulhsu | mulhu => cases h
  | div => exact div_signed_equiv 4#3 false rfl rfl a b
  | divu => exact div_unsigned_equiv 5#3 false rfl rfl a b
  | rem => exact div_signed_equiv 6#3 true rfl rfl a b
  | remu => exact div_unsigned_equiv 7#3 true rfl rfl a b

private theorem rv32imDivBody_var_eq
    (op : QExpr QType.interp QType.interpFn (.bits 3))
    (a b : QExpr QType.interp QType.interpFn (.bits 32)) :
    (rv32imDivBody op a b).interp =
      (rv32imDivBody (var := QType.interp) (fn := QType.interpFn)
        (.var op.interp) (.var a.interp) (.var b.interp)).interp := by
  dsimp only [rv32imDivBody, mkUdiv32, QEExpr.interp, QExpr.interp]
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
  dsimp only [rv32imMulDivBody, QEExpr.interp, QExpr.interp, QUnop.interp]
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
