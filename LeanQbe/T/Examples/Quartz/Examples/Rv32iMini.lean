/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.Bitblast
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Backend.CecBridge
public import LeanQbe.T.Examples.Quartz.Backend.PdrBridge
public import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
public import LeanQbe.T.Examples.Cec.BvFraigVerify
public import LeanQbe.T.Examples.Cec.IndInv.Model
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Cec.Seq.SelfComp

/-!
# Synthesizable Mini-RV32I Core (`Quartz.Examples.Rv32iMini`)

Proves `<= std3` (`0` behavioral Verilog/SV semantics, `0` unsafe axioms) for the synthesizable
Mini-RV32I core (`rv32iMiniCore` : `QSeqModule`): 32-bit RV32I decoding, EX/WB forwarding bypass,
4×8 register file (`x0 == 0`), 10-op ALU, and 6-op branch execution, verified end-to-end against a
structural `DFF_ARST` + standard-cell netlist (`rv32iMiniCore_traceEquiv_netlist`), unbounded
`x0 == 0` safety (`rv32iMiniCore_x0_safe`), and writeback control noninterference
(`rv32iMiniCore_nonInterference`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Examples.Rv32iCore

open LeanQbe.T.Examples
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg (u32Bound)
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.IndInv
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open FraigDSL
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu

section MiniCoreVerification

@[expose] public section

@[reducible] def mqfst {var fn} {a b : QType} (e : QExpr var fn (.pair a b)) :
    QExpr var fn a :=
  (quartz| $e.1)

@[reducible] def mqsnd {var fn} {a b : QType} (e : QExpr var fn (.pair a b)) :
    QExpr var fn b :=
  (quartz| $e.2)

def mF (y : Nat) : CombNetDriver := ⟨y, .const false⟩
def mT (y : Nat) : CombNetDriver := ⟨y, .const true⟩
def mB (y a : Nat) : CombNetDriver := ⟨y, .net a⟩
def mN (y a : Nat) : CombNetDriver := ⟨y, .not (.net a)⟩
def mA (y a b : Nat) : CombNetDriver := ⟨y, .and (.net a) (.net b)⟩
def mO (y a b : Nat) : CombNetDriver := ⟨y, .or (.net a) (.net b)⟩
def mX (y a b : Nat) : CombNetDriver := ⟨y, .xor (.net a) (.net b)⟩
def mI (y s t f : Nat) : CombNetDriver := ⟨y, .ite (.net s) (.net t) (.net f)⟩

end

public section

private def mFs (y n : Nat) : List CombNetDriver :=
  (List.range n).map fun i => mF (y + i)
private def mNs (y a n : Nat) : List CombNetDriver :=
  (List.range n).map fun i => mN (y + i) (a + i)
private def mBs (y a n : Nat) : List CombNetDriver :=
  (List.range n).map fun i => mB (y + i) (a + i)
private def mBin (op : Nat → Nat → Nat → CombNetDriver) (y a b n : Nat) : List CombNetDriver :=
  (List.range n).map fun i => op (y + i) (a + i) (b + i)
private def mMux (y s t dt f df n : Nat) : List CombNetDriver :=
  (List.range n).map fun i => mI (y + i) s (t + dt * i) (f + df * i)
private def mAdd (y a b cin n : Nat) : List CombNetDriver :=
  (List.range n).flatMap fun i =>
    let yi := y + 5 * i; let ci := if i == 0 then cin else yi - 1
    [mX yi (a + i) (b + i), mX (yi + 1) yi ci, mA (yi + 2) (a + i) (b + i),
     mA (yi + 3) ci yi, mO (yi + 4) (yi + 2) (yi + 3)]

def miniDrvs0 : List CombNetDriver :=
  [mN 161 4, mN 162 5, mN 163 8, mA 164 2 3, mA 165 164 161, mA 166 165 162]
  ++ [mA 167 166 6, mA 168 167 7, mA 169 168 163, mN 170 4, mN 171 5, mN 172 7, mN 173 8]
  ++ [mA 174 2 3, mA 175 174 170, mA 176 175 171, mA 177 176 6, mA 178 177 172]
  ++ [mA 179 178 173] ++ mNs 180 4 3 ++ [mA 183 2 3] ++ mBin mA 184 183 180 3
  ++ [mA 187 186 7, mA 188 187 8, mN 189 5, mN 190 8, mA 191 2 3, mA 192 191 4]
  ++ [mA 193 192 189, mA 194 193 6, mA 195 194 7, mA 196 195 190, mN 197 5, mN 198 7]
  ++ [mN 199 8, mA 200 2 3, mA 201 200 4, mA 202 201 197, mA 203 202 6, mA 204 203 198]
  ++ [mA 205 204 199, mN 206 6, mA 207 2 3, mA 208 207 4, mA 209 208 5, mA 210 209 206]
  ++ [mA 211 210 7, mA 212 211 8, mN 213 5, mN 214 6, mA 215 2 3, mA 216 215 4]
  ++ [mA 217 216 213, mA 218 217 214, mA 219 218 7, mA 220 219 8, mO 221 169 179]
  ++ mNs 222 14 3 ++ [mA 225 222 223, mA 226 225 224, mN 227 15, mA 228 14 227, mA 229 228 16]
  ++ [mA 230 169 226, mA 231 221 229, mO 232 230 231, mA 233 232 32] ++ mFs 234 15
  ++ mMux 249 221 14 1 237 1 3 ++ [mI 252 221 233 240] ++ mMux 253 188 14 1 234 1 3
  ++ [mO 256 196 205, mO 257 212 220, mO 258 221 256, mO 259 258 257, mN 260 9]
  ++ [mN 261 10, mA 262 260 261, mN 263 262, mA 264 259 263, mF 265, mF 266]
  ++ [mI 267 188 265 22] ++ mMux 268 188 10 1 23 1 4 ++ mMux 272 188 27 1 27 1 3
  ++ [mI 275 212 266 267] ++ mMux 276 212 23 1 268 1 7 ++ mMux 283 256 241 1 275 1 8
  ++ [mN 291 35, mN 292 36, mA 293 291 292, mN 294 293, mA 295 34 294, mN 296 18]
  ++ [mA 297 17 296, mN 298 17, mA 299 298 18] ++ mMux 300 299 61 1 53 1 8

def miniDrvs1 : List CombNetDriver :=
  mMux 308 297 69 1 300 1 8
  ++ [mX 316 17 35, mX 317 18 36, mO 318 316 317, mN 319 318, mA 320 295 319]
  ++ mMux 321 320 37 1 308 1 8 ++ [mN 329 17, mN 330 18, mA 331 329 330]
  ++ mMux 332 331 241 1 321 1 8 ++ [mN 340 23, mA 341 22 340, mN 342 22, mA 343 342 23]
  ++ mMux 344 343 61 1 53 1 8 ++ mMux 352 341 69 1 344 1 8
  ++ [mX 360 22 35, mX 361 23 36, mO 362 360 361, mN 363 362, mA 364 295 363]
  ++ mMux 365 364 37 1 352 1 8 ++ [mN 373 22, mN 374 23, mA 375 373 374]
  ++ mMux 376 375 241 1 365 1 8 ++ mMux 384 179 283 1 376 1 8 ++ [mF 392]
  ++ mAdd 393 332 384 392 5 ++ [mX 418 337 389, mX 419 418 417, mA 420 337 389, mA 421 417 418]

def miniDrvs2 : List CombNetDriver :=
  [mO 422 420 421] ++ mAdd 423 338 390 422 2 ++ mNs 433 384 8 ++ [mT 441]
  ++ mAdd 442 332 433 441 8 ++ [mN 482 481, mN 483 339, mN 484 391] ++ mNs 485 384 7
  ++ [mN 492 484, mT 493] ++ mAdd 494 332 485 493 7
  ++ [mX 529 483 492, mX 530 529 528, mA 531 483 492, mA 532 528 529, mO 533 531 532]
  ++ [mN 534 533] ++ mFs 535 14 ++ mBin mX 549 332 384 8 ++ [mO 557 332 384]

def miniDrvs3 : List CombNetDriver :=
  mBin mO 558 333 385 7 ++ mBin mA 565 332 384 8 ++ mFs 573 8 ++ [mI 581 384 573 332]
  ++ mMux 582 384 332 1 333 1 7 ++ [mI 589 385 573 581, mI 590 385 574 582]
  ++ mMux 591 385 581 1 583 1 6 ++ mMux 597 386 573 1 589 1 4 ++ mMux 601 386 589 1 593 1 4
  ++ mNs 605 249 3 ++ [mA 608 605 606, mA 609 608 607, mA 610 609 252] ++ mNs 611 250 3
  ++ [mA 614 249 611, mA 615 614 612, mA 616 615 613, mN 617 249, mN 618 251, mN 619 252]
  ++ [mA 620 617 250, mA 621 620 618, mA 622 621 619, mN 623 251, mN 624 252]
  ++ [mA 625 249 250, mA 626 625 623, mA 627 626 624, mN 628 249, mN 629 250, mN 630 252]
  ++ [mA 631 628 629, mA 632 631 251, mA 633 632 630, mN 634 250, mN 635 252]
  ++ [mA 636 249 634, mA 637 636 251, mA 638 637 635, mN 639 250, mA 640 249 639]
  ++ [mA 641 640 251, mA 642 641 252, mN 643 249, mN 644 252, mA 645 643 250]
  ++ [mA 646 645 251, mA 647 646 644, mN 648 252, mA 649 249 250, mA 650 649 251]
  ++ [mA 651 650 648, mA 652 642 339] ++ mMux 653 384 333 1 332 1 7 ++ [mI 660 384 652 339]
  ++ mMux 661 385 655 1 653 1 6 ++ [mI 667 385 652 659, mI 668 385 652 660]
  ++ mMux 669 386 665 1 661 1 4 ++ mMux 673 386 652 0 665 1 4 ++ [mI 677 651 565 394]

def miniDrvs4 : List CombNetDriver :=
  mMux 678 651 566 1 399 5 7 ++ mMux 685 647 557 1 677 1 8 ++ [mO 693 638 642]
  ++ mMux 694 693 669 1 685 1 8 ++ mMux 702 633 549 1 694 1 8 ++ [mI 710 627 482 702]
  ++ mMux 711 627 542 1 703 1 7 ++ mMux 718 622 534 1 710 1 8 ++ mMux 726 616 597 1 718 1 8
  ++ mMux 734 610 443 5 726 1 8 ++ mBin mX 742 332 376 8 ++ [mO 750 742 743]
  ++ mBin mO 751 750 744 6 ++ [mN 757 756] ++ mNs 758 376 8 ++ [mT 766]
  ++ mAdd 767 332 758 766 3 ++ [mX 782 335 761, mX 783 782 781, mA 784 335 761, mA 785 781 782]

def miniDrvs5 : List CombNetDriver :=
  [mO 786 784 785] ++ mAdd 787 336 762 786 4 ++ [mN 807 806, mN 808 339, mN 809 383]
  ++ mNs 810 376 7 ++ [mN 817 809, mT 818] ++ mAdd 819 332 810 818 7
  ++ [mX 854 808 817, mX 855 854 853, mA 856 808 817, mA 857 853 854, mO 858 856 857]
  ++ [mN 859 858, mI 860 254 807 859, mN 861 860, mI 862 253 861 860, mN 863 254]
  ++ [mN 864 255, mA 865 253 863, mA 866 865 864, mN 867 757, mI 868 866 867 757]
  ++ [mI 869 255 862 868, mA 870 188 869, mF 871, mF 872, mT 873] ++ mFs 874 6
  ++ mAdd 880 45 871 879 8 ++ [mF 920, mX 921 45 283, mX 922 921 920]

def miniDrvs6 : List CombNetDriver :=
  [mA 923 45 283, mA 924 920 921, mO 925 923 924] ++ mAdd 926 46 284 925 7 ++ [mF 961]
  ++ mAdd 962 332 283 961 8 ++ [mF 1002] ++ mMux 1003 870 922 5 881 5 8
  ++ [mI 1011 220 1002 1003] ++ mMux 1012 220 968 5 1004 1 7 ++ mMux 1019 212 922 5 1011 1 8
  ++ mMux 1027 257 881 5 734 1 8 ++ mMux 1035 205 922 5 1027 1 6

def miniDrvs7 : List CombNetDriver :=
  [mI 1041 205 952 1033, mI 1042 205 957 1034] ++ mMux 1043 196 283 1 1035 1 8
  ++ [mN 1051 10, mA 1052 9 1051, mA 1053 264 1052] ++ mMux 1054 1053 1043 1 69 1 8
  ++ [mN 1062 9, mA 1063 1062 10, mA 1064 264 1063] ++ mMux 1065 1064 1043 1 61 1 8
  ++ [mA 1073 9 10, mA 1074 264 1073] ++ mMux 1075 1074 1043 1 53 1 8 ++ mBs 85 1019 8
  ++ mBs 93 1075 8 ++ mBs 101 1065 8 ++ mBs 109 1054 8 ++ mBs 117 77 8
  ++ [mB 125 264, mB 126 9, mB 127 10, mB 128 870] ++ mBs 129 45 8 ++ mBs 137 1019 8
  ++ mBs 145 1043 8 ++ mBs 153 734 8

def miniDrvs : List CombNetDriver :=
  ((miniDrvs0 ++ miniDrvs1) ++ (miniDrvs2 ++ miniDrvs3)) ++
  ((miniDrvs4 ++ miniDrvs5) ++ (miniDrvs6 ++ miniDrvs7))

end

@[expose] public section

/-- Structural standard-cell & `DFF_ARST` `ElabNetlist` (`998` gate drivers, `40` async-reset
flip-flops) for the mini-RV32I core `rv32iMiniCore`. -/
def rv32iMiniCoreElab : ElabNetlist :=
  { numNets := 1083, piIds := (List.range 45).toArray
  , poSigs := ((List.range 36).map fun j => NetSig.net (125 + j)).toArray
  , flops := ((List.range 40).map fun i => {
      instName := "u_st", laneIdx := i, qId := 45 + i, dSig := .net (85 + i)
      enConds := []
      rst := { kind := .async, sig? := some (.net 1), active := true, resetVal := false }
      rootClock := .net 0, clkPol := .posedge
    }).toArray
  , drivers := miniDrvs }


def miniLowT : Aig × Array UInt32 × Array UInt32 :=
  match fastLowerElabToAig rv32iMiniCoreElab with
  | .ok t => t
  | .error _ => ({ A := 0, nodes := #[] }, #[], #[])

def rv32iMiniInTy : QType :=
  .struct "MiniIn"
    [ ("fwdData", .bits 8), ("fwdRd", .bits 2), ("fwdWe", .bool)
    , ("instr", .bits 32), ("rst", .bool), ("clk", .bool) ]

def rv32iMiniStateTy : QType :=
  .struct "MiniState"
    [ ("x0", .bits 8), ("x1", .bits 8), ("x2", .bits 8), ("x3", .bits 8), ("pc", .bits 8) ]

def rv32iMiniOutTy : QType :=
  .struct "MiniOut"
    [ ("aluOut", .bits 8), ("wbData", .bits 8), ("nextPc", .bits 8), ("pc", .bits 8)
    , ("branchTaken", .bool), ("wbRd", .bits 2), ("wbWe", .bool) ]

def pMInData : QPath := .struct "MiniIn" [] "fwdData" .hole
  [("fwdRd", .bits 2), ("fwdWe", .bool), ("instr", .bits 32), ("rst", .bool), ("clk", .bool)]
def pMInRd : QPath := .struct "MiniIn" [("fwdData", .bits 8)] "fwdRd" .hole
  [("fwdWe", .bool), ("instr", .bits 32), ("rst", .bool), ("clk", .bool)]
def pMInWe : QPath := .struct "MiniIn" [("fwdData", .bits 8), ("fwdRd", .bits 2)] "fwdWe"
  .hole [("instr", .bits 32), ("rst", .bool), ("clk", .bool)]
def pMInInstr : QPath := .struct "MiniIn"
  [("fwdData", .bits 8), ("fwdRd", .bits 2), ("fwdWe", .bool)] "instr" .hole
  [("rst", .bool), ("clk", .bool)]
def pMInRst : QPath := .struct "MiniIn"
  [("fwdData", .bits 8), ("fwdRd", .bits 2), ("fwdWe", .bool), ("instr", .bits 32)] "rst" .hole
  [("clk", .bool)]
def pMStX0 : QPath := .struct "MiniState" [] "x0" .hole
  [("x1", .bits 8), ("x2", .bits 8), ("x3", .bits 8), ("pc", .bits 8)]
def pMStX1 : QPath := .struct "MiniState" [("x0", .bits 8)] "x1" .hole
  [("x2", .bits 8), ("x3", .bits 8), ("pc", .bits 8)]
def pMStX2 : QPath := .struct "MiniState" [("x0", .bits 8), ("x1", .bits 8)] "x2" .hole
  [("x3", .bits 8), ("pc", .bits 8)]
def pMStX3 : QPath := .struct "MiniState"
  [("x0", .bits 8), ("x1", .bits 8), ("x2", .bits 8)] "x3" .hole [("pc", .bits 8)]
def pMStPc : QPath := .struct "MiniState"
  [("x0", .bits 8), ("x1", .bits 8), ("x2", .bits 8), ("x3", .bits 8)] "pc" .hole []

def miniAlu8 {var fn} (op : QExpr var fn (.bits 4)) (a b : QExpr var fn (.bits 8)) :
    QEExpr var fn (.bits 8) :=
  let isSub := (quartz| $op == 0x8#4)
  let isSll := (quartz| $op == 0x1#4)
  let isSlt := (quartz| $op == 0x2#4)
  let isSltu := (quartz| $op == 0x3#4)
  let isXor := (quartz| $op == 0x4#4)
  let isSrl := (quartz| $op == 0x5#4)
  let isSra := (quartz| $op == 0xD#4)
  let isOr := (quartz| $op == 0x6#4)
  let isAnd := (quartz| $op == 0x7#4)
  (quartz|
    let addR := $a + $b
    let subR := $a - $b
    let sltR := zext(8, $a .< $b)
    let sltuR := zext(8, $a < $b)
    let xorR := $a ^^^ $b
    let orR := $a ||| $b
    let andR := $a &&& $b
    let sll0 := $(sllStageExpr 1 7 (quartz| $b[0]) a)
    let sll1 := $(sllStageExpr 2 6 (quartz| $b[1]) (quartz| sll0))
    let sll2 := $(sllStageExpr 4 4 (quartz| $b[2]) (quartz| sll1))
    let fill := $isSra && $a[7]
    let shr0 := $(shrStageExpr 1 7 (quartz| fill) (quartz| $b[0]) a)
    let shr1 := $(shrStageExpr 2 6 (quartz| fill) (quartz| $b[1]) (quartz| shr0))
    let shr2 := $(shrStageExpr 4 4 (quartz| fill) (quartz| $b[2]) (quartz| shr1))
    if $isSub then subR
    else if $isSll then sll2
    else if $isSlt then sltR
    else if $isSltu then sltuR
    else if $isXor then xorR
    else if ($isSrl || $isSra) then shr2
    else if $isOr then orR
    else if $isAnd then andR
    else addR)

def miniBranch8 {var fn} (op : QExpr var fn (.bits 3)) (a b : QExpr var fn (.bits 8)) :
    QEExpr var fn .bool :=
  (quartz|
    let eqW := ($a == $b)
    let sltW := ($a .< $b)
    let ultW := ($a < $b)
    let ltRaw := if $op[1] then ultW else sltW
    let ltPol := if $op[0] then ~~~ltRaw else ltRaw
    let eqPol := if ($op == 1#3) then ~~~eqW else eqW
    if $op[2] then ltPol else eqPol)

def qReadReg4x8 {var fn} (x1 x2 x3 : var (.bits 8)) (idx : var (.bits 2))
    (fwdValid : QExpr var fn .bool) (fwdRd : QExpr var fn (.bits 2))
    (fwdData : QExpr var fn (.bits 8)) : QExpr var fn (.bits 8) :=
  let raw := (quartz| if idx == 1#2 then x1 else if idx == 2#2 then x2 else x3)
  (quartz|
    if idx == 0#2 then 0#8
    else if $fwdValid && (idx == $fwdRd) then $fwdData else $raw)

def miniCoreStep (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32iMiniStateTy rv32iMiniInTy) (.pair rv32iMiniStateTy rv32iMiniOutTy) :=
  .retFn "mini_core_step" "si" fun si =>
    (quartz|
      let st := si.1
      let inp := si.2
      let x0 := st.x0
      let x1 := st.x1
      let x2 := st.x2
      let x3 := st.x3
      let pc := st.pc
      let rst := inp.rst
      let instr := inp.instr
      let fwdWe := inp.fwdWe
      let fwdRd := inp.fwdRd
      let fwdData := inp.fwdData
      let opc := instr[6:0]
      let rd := instr[8:7]
      let f3 := instr[14:12]
      let rs1 := instr[16:15]
      let rs2 := instr[21:20]
      let f7b5 := instr[30]
      let isOp := (opc == const(opcOp))
      let isOpImm := (opc == const(opcOpImm))
      let isBr := (opc == const(opcBranch))
      let isLui := (opc == const(opcLui))
      let isAuipc := (opc == const(opcAuipc))
      let isJal := (opc == const(opcJal))
      let isJalr := (opc == const(opcJalr))
      $(let isOpOrImm := (quartz| isOp || isOpImm)
        let useAlt := (quartz| ((isOp && (f3 == 0#3)) || ($isOpOrImm && (f3 == 5#3))) && f7b5)
        let immI8 := (quartz| instr[27:20])
        let immB8 := (quartz| (instr[27:25] ++ instr[11:8]) ++ 0#1)
        let immJ8 := (quartz| instr[27:21] ++ 0#1)
        (quartz|
          let aluOp := if $isOpOrImm then ($useAlt ++ f3) else 0#4
          let brOp := if isBr then f3 else 0#3
          let regWe :=
            ($isOpOrImm || isLui || isAuipc || isJal || isJalr) && ~~~(rd == 0#2)
          let imm :=
            if (isLui || isAuipc) then 0#8
            else if isJal then $immJ8
            else if isBr then $immB8
            else $immI8
          let fwdValid := fwdWe && ~~~(fwdRd == 0#2)
          let rv1 := $(qReadReg4x8 x1 x2 x3 rs1 (quartz| fwdValid) (quartz| fwdRd)
            (quartz| fwdData))
          let rv2 := $(qReadReg4x8 x1 x2 x3 rs2 (quartz| fwdValid) (quartz| fwdRd)
            (quartz| fwdData))
          let opB := if isOpImm then imm else rv2
          let aluOut := $(miniAlu8 (quartz| aluOp) (quartz| rv1) (quartz| opB))
          let brCond := $(miniBranch8 (quartz| brOp) (quartz| rv1) (quartz| rv2))
          let brTaken := isBr && brCond
          let pc4 := pc + 4#8
          let pcImm := pc + imm
          let jalrTgt := (rv1 + imm) &&& 0xFE#8
          let nextPc :=
            if isJal then pcImm else if isJalr then jalrTgt else if brTaken then pcImm else pc4
          let wbData :=
            if isLui then imm else if isAuipc then pcImm
            else if (isJal || isJalr) then pc4 else aluOut
          let nx0 := if rst then 0#8 else x0
          let nx1 := if rst then 0#8 else if regWe && (rd == 1#2) then wbData else x1
          let nx2 := if rst then 0#8 else if regWe && (rd == 2#2) then wbData else x2
          let nx3 := if rst then 0#8 else if regWe && (rd == 3#2) then wbData else x3
          let npc := if rst then 0#8 else nextPc
          let s5 : rv32iMiniStateTy :=
            { x0 := nx0, x1 := nx1, x2 := nx2, x3 := nx3, pc := npc }
          let o7 : rv32iMiniOutTy :=
            { aluOut := aluOut, wbData := wbData, nextPc := nextPc, pc := pc,
              branchTaken := brTaken, wbRd := rd, wbWe := regWe }
          (s5, o7))))

def miniBadX0 (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32iMiniStateTy rv32iMiniInTy) .bool :=
  .retFn "mini_bad_x0" "si" fun si =>
    (quartz|
      let st := si.1
      let x0 := st.x0
      ~~~(x0 == 0#8))

def miniReset : QResetTree rv32iMiniStateTy :=
  .struct "MiniState"
    (.cons (.det (t := .bits 8) 0#8) (.cons (.det (t := .bits 8) 0#8)
      (.cons (.det (t := .bits 8) 0#8) (.cons (.det (t := .bits 8) 0#8)
        (.cons (.det (t := .bits 8) 0#8) .nil)))))

/-- Sequential Quartz mini-RV32I core (`QSeqModule`, full 32-bit RV32I decoding, 4 registers
with `x0 == 0` invariant, forwarding bypass, ALU/branch/LUI/AUIPC/JAL/JALR execution). -/
def rv32iMiniCore : QSeqModule rv32iMiniInTy rv32iMiniStateTy rv32iMiniOutTy where
  name := "Rv32iMiniCore"
  initState := miniReset
  step := miniCoreStep
  bads := [miniBadX0]

def rv32iMiniInv : IndInv where
  prop := 0
  clauses := (List.range 8).map fun j => [UInt32.ofNat (2 * (32 + j) + 1)]

def rv32iMiniQp : QSecPartition rv32iMiniInTy rv32iMiniStateTy rv32iMiniOutTy :=
  { pubPI := fun i => !(i.val ≥ 37), obsPO := fun j => j.val < 3, pubReg := fun k => 32 ≤ k.val }

end

public section

theorem rv32iMiniCore_wf : rv32iMiniCore.Wf :=
  ⟨QFns.wf_of_roundtrip _ fun _ _ => rfl,
    QSeqModule.wf_bads_cons (QFns.wf_of_roundtrip _ fun _ _ => rfl) QSeqModule.wf_bads_nil⟩

private noncomputable def miniCecSteps0 : List FraigStep := [
  fsS 105 (
    z 6 ++ r 86 89 ++ [0,0,86,87,88] ++ z 3 ++ [86] ++ z 5 ++ [86,97,98,99,0,0,86,97] ++ z 4
    ++ [86,97,98] ++ z 7 ++ [111] ++ z 12 ++ [111] ++ z 45)
  , fsE 190 298 [106,107,147,148,149,169,170,171], fsS 3 (z 3)
  , fsE 193 304 [106,107,150,151,152,172,173,174], fsS 3 (z 3)
  , fsE 196 310 [106,107,153,154,155,175,176,177]
  , fsS 286 (
    z 219 ++ [394] ++ z 6 ++ [397,400] ++ z 7 ++ [404,407] ++ z 7 ++ [411,414] ++ z 7
    ++ [418,421] ++ z 7 ++ [425,428] ++ z 7 ++ [432,435] ++ z 7 ++ [439,442] ++ z 4)
  , fsE 482 793 [394,395,396,446,447,448], fsS 2 [446,0], fsE 484 894 [394,395,396,446,447,449]
  , fsS 3 (z 3), fsE 487 799 [397,398,399,450,451,452], fsS 9 (z 3 ++ [450,453] ++ z 4)
  , fsE 496 813 [404,405,406,457,458,459], fsS 9 (z 3 ++ [457,460] ++ z 4)
  , fsE 505 827 [411,412,413,464,465,466], fsS 9 (z 3 ++ [464,467] ++ z 4)
  , fsE 514 841 [418,419,420,471,472,473], fsS 9 (z 3 ++ [471,474] ++ z 4)
  , fsE 523 855 [425,426,427,478,479,480], fsS 9 (z 3 ++ [478,481] ++ z 4)
  , fsE 532 869 [432,433,434,485,486,487], fsS 9 (z 3 ++ [485,488] ++ z 4)
  , fsE 541 883 [439,440,441,492,493,494], fsS 9 (z 3 ++ [492,495,0,446,447,0])
  , fsE 550 793 [394,395,396,446,447,499], fsS 2 [446,0], fsE 552 894 [394,395,396,446,447,500]
  , fsS 3 [450,451,0], fsE 555 799 [397,398,399,450,451,501]
  , fsS 9 [453,454,455,450,453,456,457,458,0], fsE 564 813 [404,405,406,457,458,502]
  , fsS 9 [460,461,462,457,460,463,464,465,0], fsE 573 827 [411,412,413,464,465,503]
  , fsS 9 [467,468,469,464,467,470,471,472,0], fsE 582 841 [418,419,420,471,472,504]
  , fsS 9 [474,475,476,471,474,477,478,479,0], fsE 591 855 [425,426,427,478,479,505]
  , fsS 9 [481,482,483,478,481,484,485,486,0], fsE 600 869 [432,433,434,485,486,506]
  , fsS 9 [488,489,490,485,488,491,493,492,0], fsE 609 883 [439,440,441,492,493,507]
  , fsS 9 [495,496,497,493,495,0,446,447,0], fsE 618 793 [394,395,396,446,447,509]
  , fsS 2 [446,0], fsE 620 894 [394,395,396,446,447,510], fsS 3 [450,451,0]
  , fsE 623 799 [397,398,399,450,451,511], fsS 9 [453,454,455,450,453,456,457,458,0]
  , fsE 632 813 [404,405,406,457,458,512], fsS 9 [460,461,462,457,460,463,464,465,0]
  , fsE 641 827 [411,412,413,464,465,513], fsS 9 [467,468,469,464,467,470,471,472,0]
  , fsE 650 841 [418,419,420,471,472,514], fsS 9 [474,475,476,471,474,477,478,479,0]
  , fsE 659 855 [425,426,427,478,479,515], fsS 9 [481,482,483,478,481,484,485,486,0]
  , fsE 668 869 [432,433,434,485,486,516], fsS 9 [488,489,490,485,488,491,492,493,0]
  , fsE 677 883 [439,440,441,492,493,517]
  , fsS 106 (
    [495,496,497,492,495,498] ++ r 394 399
    ++ [404,405,406,411,412,413,418,419,420,425,426,427,432,433,434,439,440,441]
    ++ [395,398,405,412,419,426,433,440,394,397,404,411,418,425,432,439,446,394] ++ z 58)
  , fsE 783 234 [115,116,117,120,121,122,574,575]
  , fsS 91 (
    [0,0,520,446,0,523,518,0,526,521,0,529,524,0,532,527,0,535,530,0,0,533,0,0] ++ [536] ++ z 22
    ++ [606] ++ z 17 ++ [623,0,0,623,0,0,623] ++ z 5 ++ [574] ++ z 8 ++ [632,0,0,574,0])
  , fsE 874 234 [115,116,117,120,121,122,574,645], fsS 3 [0,574,0]
  , fsE 877 234 [115,116,117,120,121,122,574,647], fsS 2 [576,0]
  , fsE 879 235 [117,119,123,576,646,648], fsS 204 ([637,0,0,640] ++ z 200)
  , fsE 1083 1639 [817,818,819,848,849,850], fsS 2 [848,0]
  , fsE 1085 1698 [817,818,819,848,849,851], fsS 3 (z 3)
  , fsE 1088 1645 [820,821,822,852,853,854], fsS 9 (z 3 ++ [852,855] ++ z 4)
  , fsE 1097 1653 [824,825,826,859,860,861], fsS 9 (z 3 ++ [859,862] ++ z 4)
  , fsE 1106 1661 [828,829,830,866,867,868], fsS 9 (z 3 ++ [866,869] ++ z 4)
  , fsE 1115 1669 [832,833,834,873,874,875], fsS 9 (z 3 ++ [873,876] ++ z 4)
  , fsE 1124 1677 [836,837,838,880,881,882], fsS 9 (z 3 ++ [880,883] ++ z 4)
  , fsE 1133 1685 [840,841,842,887,888,889], fsS 9 (z 3 ++ [887,890] ++ z 4)
  , fsE 1142 1693 [844,845,846,894,895,896], fsS 9 (z 3 ++ [894,897,0,848,849,0])
  , fsE 1151 1639 [817,818,819,848,849,901], fsS 2 [848,0]
  , fsE 1153 1698 [817,818,819,848,849,902], fsS 3 [852,853,0]
  , fsE 1156 1645 [820,821,822,852,853,903], fsS 9 [855,856,857,852,855,858,859,860,0]
  , fsE 1165 1653 [824,825,826,859,860,904], fsS 9 [862,863,864,859,862,865,866,867,0]
  , fsE 1174 1661 [828,829,830,866,867,905], fsS 9 [869,870,871,866,869,872,873,874,0]
  , fsE 1183 1669 [832,833,834,873,874,906], fsS 9 [876,877,878,873,876,879,880,881,0]
  , fsE 1192 1677 [836,837,838,880,881,907], fsS 9 [883,884,885,880,883,886,887,888,0]
  , fsE 1201 1685 [840,841,842,887,888,908], fsS 9 [890,891,892,887,890,893,895,894,0]
  , fsE 1210 1693 [844,845,846,894,895,909]
  , fsS 295 (
    [897,898,899,895,897] ++ z 19 ++ [926] ++ z 3 ++ [929] ++ z 3 ++ [932] ++ z 3 ++ [935]
    ++ z 3 ++ [938] ++ z 3 ++ [941] ++ z 6 ++ [944,947] ++ z 7 ++ [951,954] ++ z 7 ++ [958,961]
    ++ z 7 ++ [965,968] ++ z 7 ++ [972,975] ++ z 7 ++ [979,982] ++ z 7 ++ [986,989] ++ z 4
    ++ [993] ++ z 6 ++ [996,999] ++ z 7 ++ [1003,1006] ++ z 7 ++ [1010,1013] ++ z 7
    ++ [1017,1020] ++ z 7 ++ [1024,1027] ++ z 7 ++ [1031,1034] ++ z 7 ++ [1038,1041] ++ z 71
    ++ [127] ++ z 49)
  , fsE 1505 0 [99,100,101,103,107,133,134,156,178,1163], fsS 3 (z 3)
  , fsE 1508 0 [99,100,101,103,133,157,158,159,179,1165], fsS 3 (z 3)
  , fsE 1511 0 [99,100,101,103,133,160,161,162,180,1167], fsS 3 (z 3)
  , fsE 1514 0 [99,100,101,103,133,163,164,165,181,1169], fsS 3 (z 3)
  , fsE 1517 0 [99,100,101,103,133,166,167,168,182,1171], fsS 3 (z 3)
  , fsE 1520 0 [99,100,101,103,133,147,148,149,183,1173], fsS 3 (z 3)
  , fsE 1523 0 [99,100,101,103,133,150,151,152,184,1175], fsS 3 (z 3)
  , fsE 1526 0 [99,100,101,103,133,153,154,155,185,1177]
]

private noncomputable def miniCecSteps1 : List FraigStep := [
  fsS 189 (
    z 127 ++ r 86 91 ++ r 86 89 ++ [92,93,86,87,88,94,95,96,86] ++ r 97 101
    ++ [86,97,98,99,102,103,86,97] ++ r 104 107 ++ [86,97,98] ++ r 108 113 ++ [115,116,114]
    ++ r 117 126 ++ [133,127,0,0])
  , fsE 1715 260 [128,129,130,133,1304,1305], fsS 40 ([131,132] ++ r 134 170 ++ [0])
  , fsE 1755 298 [106,107,147,148,149,169,170,1306], fsS 3 [172,173,0]
  , fsE 1758 304 [106,107,150,151,152,172,173,1307], fsS 3 [175,176,0]
  , fsE 1761 310 [106,107,153,154,155,175,176,1308]
  , fsS 286 (
    r 178 187 ++ r 197 246 ++ r 189 196 ++ r 247 270 ++ [188] ++ r 271 278 ++ r 288 337
    ++ r 280 287 ++ r 338 361 ++ [279] ++ r 362 396 ++ [394] ++ r 397 402 ++ [397,400]
    ++ r 403 409 ++ [404,407] ++ r 410 416 ++ [411,414] ++ r 417 423 ++ [418,421] ++ r 424 430
    ++ [425,428] ++ r 431 437 ++ [432,435] ++ r 438 444 ++ [439,442,445,446,447,0])
  , fsE 2047 793 [394,395,396,446,447,1309], fsS 2 [446,0]
  , fsE 2049 894 [394,395,396,446,447,1310], fsS 3 [450,451,0]
  , fsE 2052 799 [397,398,399,450,451,1311], fsS 9 [453,454,455,450,453,456,457,458,0]
  , fsE 2061 813 [404,405,406,457,458,1312], fsS 9 [460,461,462,457,460,463,464,465,0]
  , fsE 2070 827 [411,412,413,464,465,1313], fsS 9 [467,468,469,464,467,470,471,472,0]
  , fsE 2079 841 [418,419,420,471,472,1314], fsS 9 [474,475,476,471,474,477,478,479,0]
  , fsE 2088 855 [425,426,427,478,479,1315], fsS 9 [481,482,483,478,481,484,485,486,0]
  , fsE 2097 869 [432,433,434,485,486,1316], fsS 9 [488,489,490,485,488,491,492,493,0]
  , fsE 2106 883 [439,440,441,492,493,1317], fsS 9 [495,496,497,492,495,498,446,447,0]
  , fsE 2115 793 [394,395,396,446,447,1318], fsS 2 [446,0]
  , fsE 2117 894 [394,395,396,446,447,1319], fsS 3 [450,451,0]
  , fsE 2120 799 [397,398,399,450,451,1320], fsS 9 [453,454,455,450,453,456,457,458,0]
  , fsE 2129 813 [404,405,406,457,458,1321], fsS 9 [460,461,462,457,460,463,464,465,0]
  , fsE 2138 827 [411,412,413,464,465,1322], fsS 9 [467,468,469,464,467,470,471,472,0]
  , fsE 2147 841 [418,419,420,471,472,1323], fsS 9 [474,475,476,471,474,477,478,479,0]
  , fsE 2156 855 [425,426,427,478,479,1324], fsS 9 [481,482,483,478,481,484,485,486,0]
  , fsE 2165 869 [432,433,434,485,486,1325], fsS 9 [488,489,490,485,488,491,493,492,0]
  , fsE 2174 883 [439,440,441,492,493,1326]
  , fsS 121 (
    [495,496,497,493,495,508] ++ r 394 399
    ++ [404,405,406,411,412,413,418,419,420,425,426,427,432,433,434,439,440,441]
    ++ [395,398,405,412,419,426,433,440,394,397,404,411,418,425,432,439,446,394] ++ r 518 573
    ++ [632,633,634,574] ++ r 635 642 ++ [632,643,644,574,0])
  , fsE 2295 234 [115,116,117,120,121,122,574,1327], fsS 3 [646,574,0]
  , fsE 2298 234 [115,116,117,120,121,122,574,1328]
  , fsS 129 (
    [576,637,649,650,640,651,652,577,520,446,578,523,518,579,526,521,580,529]
    ++ [524,581,532,527,582,535,530,583,584,533,585,586,536] ++ r 587 608 ++ [606] ++ r 609 625
    ++ [623,626,627,623,628,629,623,630,631] ++ r 653 700 ++ [0])
  , fsE 2427 235 [117,119,123,576,646,1329]
]

private noncomputable def miniCecSteps2 : List FraigStep := [
  fsS 150 (
    r 701 822 ++ [824,825,826,828,829,830,832,833,834,836,837,838,840,841,842,844,845,846]
    ++ [823,827,831,835,839,843,847,848,849,0])
  , fsE 2577 1639 [817,818,819,848,849,1330], fsS 2 [848,0]
  , fsE 2579 1698 [817,818,819,848,849,1331], fsS 3 [852,853,0]
  , fsE 2582 1645 [820,821,822,852,853,1332], fsS 9 [855,856,857,852,855,858,859,860,0]
  , fsE 2591 1653 [824,825,826,859,860,1333], fsS 9 [862,863,864,859,862,865,866,867,0]
  , fsE 2600 1661 [828,829,830,866,867,1334], fsS 9 [869,870,871,866,869,872,873,874,0]
  , fsE 2609 1669 [832,833,834,873,874,1335], fsS 9 [876,877,878,873,876,879,880,881,0]
  , fsE 2618 1677 [836,837,838,880,881,1336], fsS 9 [883,884,885,880,883,886,887,888,0]
  , fsE 2627 1685 [840,841,842,887,888,1337], fsS 9 [890,891,892,887,890,893,895,894,0]
  , fsE 2636 1693 [844,845,846,894,895,1338], fsS 9 [897,898,899,895,897,910,848,849,0]
  , fsE 2645 1639 [817,818,819,848,849,1339], fsS 2 [848,0]
  , fsE 2647 1698 [817,818,819,848,849,1340], fsS 3 [852,853,0]
  , fsE 2650 1645 [820,821,822,852,853,1341], fsS 9 [855,856,857,852,855,858,859,860,0]
  , fsE 2659 1653 [824,825,826,859,860,1342], fsS 9 [862,863,864,859,862,865,866,867,0]
  , fsE 2668 1661 [828,829,830,866,867,1343], fsS 9 [869,870,871,866,869,872,873,874,0]
  , fsE 2677 1669 [832,833,834,873,874,1344], fsS 9 [876,877,878,873,876,879,880,881,0]
  , fsE 2686 1677 [836,837,838,880,881,1345], fsS 9 [883,884,885,880,883,886,887,888,0]
  , fsE 2695 1685 [840,841,842,887,888,1346], fsS 9 [890,891,892,887,890,893,894,895,0]
  , fsE 2704 1693 [844,845,846,894,895,1347]
  , fsS 294 (
    [897,898,899,894,897,900] ++ r 911 928
    ++ [926,929,930,931,929,932,933,934,932,935,936,937,935,938,939,940,938,941]
    ++ [942,943,941] ++ r 944 949 ++ [944,947] ++ r 950 956 ++ [951,954] ++ r 957 963
    ++ [958,961] ++ r 964 970 ++ [965,968] ++ r 971 977 ++ [972,975] ++ r 978 984 ++ [979,982]
    ++ r 985 991 ++ [986,989] ++ r 992 995 ++ [993] ++ r 996 1001 ++ [996,999] ++ r 1002 1008
    ++ [1003,1006] ++ r 1009 1015 ++ [1010,1013] ++ r 1016 1022 ++ [1017,1020] ++ r 1023 1029
    ++ [1024,1027] ++ r 1030 1036 ++ [1031,1034] ++ r 1037 1043 ++ [1038,1041] ++ r 1044 1162
    ++ [0])
  , fsE 2998 0 [99,100,101,103,107,133,134,156,178,1348], fsS 3 [1164,0,0]
  , fsE 3001 0 [99,100,101,103,133,157,158,159,179,1349], fsS 3 [1166,0,0]
  , fsE 3004 0 [99,100,101,103,133,160,161,162,180,1350], fsS 3 [1168,0,0]
  , fsE 3007 0 [99,100,101,103,133,163,164,165,181,1351], fsS 3 [1170,0,0]
  , fsE 3010 0 [99,100,101,103,133,166,167,168,182,1352], fsS 3 [1172,0,0]
  , fsE 3013 0 [99,100,101,103,133,147,148,149,183,1353], fsS 3 [1174,0,0]
  , fsE 3016 0 [99,100,101,103,133,150,151,152,184,1354], fsS 3 [1176,0,0]
  , fsE 3019 0 [99,100,101,103,133,153,154,155,185,1355]
  , fsS 120 (
    [1178,0] ++ r 1187 1212 ++ r 1221 1246 ++ r 1255 1280 ++ r 1289 1296 ++ r 1281 1288
    ++ r 1247 1254 ++ r 1213 1220 ++ r 1179 1186)
  , fsO []
]

private noncomputable def miniCecSteps : List FraigStep :=
  miniCecSteps0 ++ miniCecSteps1 ++ miniCecSteps2

private noncomputable def miniInvHints0 : List Nat :=
  z 6 ++ r 86 89 ++ [0,0,86,87,88] ++ z 3 ++ [86] ++ z 5 ++ [86,97,98,99,0,0,86,97] ++ z 4
  ++ [86,97,98] ++ z 7 ++ [111] ++ z 12 ++ [111] ++ z 270 ++ [394] ++ z 6 ++ [397,400] ++ z 7
  ++ [404,407] ++ z 7 ++ [411,414] ++ z 7 ++ [418,421] ++ z 7 ++ [425,428] ++ z 7 ++ [432,435]
  ++ z 7 ++ [439,442] ++ z 4 ++ [446] ++ z 7 ++ [450,453] ++ z 7 ++ [457,460] ++ z 7
  ++ [464,467] ++ z 7 ++ [471,474] ++ z 7 ++ [478,481] ++ z 7 ++ [485,488] ++ z 7
  ++ [492,495,0,446,447,448,446] ++ r 449 455 ++ [450,453] ++ r 456 462 ++ [457,460]
  ++ r 463 469 ++ [464,467] ++ r 470 476 ++ [471,474] ++ r 477 483 ++ [478,481] ++ r 484 490
  ++ [485,488,491,493,492] ++ r 494 497 ++ [493,495,0,446,447,448,446] ++ r 449 455 ++ [450,453]
  ++ r 456 462 ++ [457,460] ++ r 463 469 ++ [464,467] ++ r 470 476 ++ [471,474] ++ r 477 483
  ++ [478,481] ++ r 484 490 ++ [485,488] ++ r 491 497 ++ [492,495,498] ++ r 394 399
  ++ [404,405,406,411,412,413,418,419,420,425,426,427,432,433,434,439,440,441]
  ++ [395,398,405,412,419,426,433,440,394,397,404,411,418,425,432,439,446,394] ++ z 60

private noncomputable def miniInvHints1 : List Nat :=
  [502,446,0,505,500,0,508,503,0,511,506,0,514,509,0,517,512,0,0,515,0,0,518] ++ z 22 ++ [588]
  ++ z 17 ++ [605,0,0,605,0,0,605] ++ z 5 ++ [556] ++ z 8
  ++ [614,0,0,556,557,0,556,557,558,0,619,0,0,622] ++ z 200 ++ [828] ++ z 7 ++ [832,835] ++ z 7
  ++ [839,842] ++ z 7 ++ [846,849] ++ z 7 ++ [853,856] ++ z 7 ++ [860,863] ++ z 7 ++ [867,870]
  ++ z 7 ++ [874,877,0,828,829,830,828] ++ r 831 837 ++ [832,835] ++ r 838 844 ++ [839,842]
  ++ r 845 851 ++ [846,849] ++ r 852 858 ++ [853,856] ++ r 859 865 ++ [860,863] ++ r 866 872
  ++ [867,870,873,875,874] ++ r 876 879 ++ [875,877] ++ z 19 ++ [897] ++ z 3 ++ [900] ++ z 3
  ++ [903] ++ z 3 ++ [906] ++ z 3 ++ [909] ++ z 3 ++ [912] ++ z 6 ++ [915,918] ++ z 7
  ++ [922,925] ++ z 7 ++ [929,932] ++ z 7 ++ [936,939] ++ z 7 ++ [943,946] ++ z 7 ++ [950,953]
  ++ z 7 ++ [957,960] ++ z 4 ++ [964] ++ z 6 ++ [967,970] ++ z 7 ++ [974,977] ++ z 7
  ++ [981,984] ++ z 7 ++ [988,991] ++ z 7 ++ [995,998] ++ z 7 ++ [1002,1005] ++ z 7
  ++ [1009,1012] ++ z 71 ++ [127] ++ z 200 ++ [1276,0,1277,0,1278,0,1279,0,1280,0,1281,0,1282]
  ++ z 9

private noncomputable def miniInvSteps : List FraigStep := [
  fsS 1593 (miniInvHints0 ++ miniInvHints1)
  , fsO (r 1158 1165 ++ r 1276 1297)
]


private theorem mini_elab_wf : fastCheckElabWf rv32iMiniCoreElab = true := by decide +kernel
private theorem mini_cec_ok :
    runSeqCec (fastCompileQSeqToAigSeq rv32iMiniCore)
      (fastLowerElabToAig rv32iMiniCoreElab)
      rv32iMiniCoreElab.poSigs.size rv32iMiniCoreElab.flops.size
      32 miniCecSteps = true := by decide +kernel

theorem mini_in_sz : rv32iMiniCoreElab.piIds.size = rv32iMiniInTy.size := rfl
theorem mini_reg_sz : rv32iMiniCoreElab.flops.size = rv32iMiniStateTy.size := rfl
theorem mini_out_sz : rv32iMiniCoreElab.poSigs.size = rv32iMiniOutTy.size := rfl

/-- End-to-end `<= std3` cycle-accurate sequential equivalence (`QuartzCec`) between
`rv32iMiniCore : QSeqModule` and the structural `DFF_ARST` netlist `rv32iMiniCoreElab`. -/
theorem rv32iMiniCore_traceEquiv_netlist :
    let circ := mkElabSeqCircuit rv32iMiniCoreElab miniLowT.1 miniLowT.2.1 miniLowT.2.2
    (∀ (st : rv32iMiniStateTy.interp) (inp : rv32iMiniInTy.interp),
      qtypeOfBits rv32iMiniStateTy (Bits.cast mini_reg_sz (evalNetlistNext true rv32iMiniCoreElab
        (Bits.cast mini_in_sz.symm (qtypeToBits rv32iMiniInTy inp))
        (Bits.cast mini_reg_sz.symm (qtypeToBits rv32iMiniStateTy st)))) =
        (rv32iMiniCore.stepFn st inp).1 ∧
      qtypeOfBits rv32iMiniOutTy (Bits.cast mini_out_sz (evalNetlistOut rv32iMiniCoreElab
        (Bits.cast mini_in_sz.symm (qtypeToBits rv32iMiniInTy inp))
        (Bits.cast mini_reg_sz.symm (qtypeToBits rv32iMiniStateTy st)))) =
        (rv32iMiniCore.stepFn st inp).2) ∧
    TraceEquiv ((flattenQSeq rv32iMiniCore).toSeqCircuit []) circ
      (mini_in_sz.trans (sum_singleton rv32iMiniInTy.size).symm)
      (mini_out_sz.trans (sum_singleton rv32iMiniOutTy.size).symm)
      (fun sG sI => Bits.cast (mini_reg_sz.trans (sum_singleton
        rv32iMiniStateTy.size).symm) sI = sG) ∧
    (∀ (s0 : rv32iMiniStateTy.interp) (inputs : Nat → rv32iMiniInTy.interp) (k : Nat),
      qtypeOfBits rv32iMiniStateTy (Bits.cast mini_reg_sz (Cec.Seq.stateAt circ
        (Bits.cast mini_reg_sz.symm (qtypeToBits rv32iMiniStateTy s0))
        (fun t => Bits.cast mini_in_sz.symm (qtypeToBits rv32iMiniInTy (inputs t))) k)) =
        rv32iMiniCore.stateAt s0 inputs k ∧
      qtypeOfBits rv32iMiniOutTy (Bits.cast mini_out_sz (Cec.Seq.runTrace circ
        (Bits.cast mini_reg_sz.symm (qtypeToBits rv32iMiniStateTy s0))
        (fun t => Bits.cast mini_in_sz.symm (qtypeToBits rv32iMiniInTy (inputs t))) k).2) =
        rv32iMiniCore.outAt s0 inputs k) := by
  obtain ⟨_, aig, nx, outs, hgold, hlow, hOutSz, hNxSz, hchk, hver⟩ := runSeqCec_sound mini_cec_ok
  have hlowEq : miniLowT = (aig, nx, outs) := by unfold miniLowT; rw [hlow]
  rw [hlowEq]
  exact quartzSeq_traceEquiv_netlist rv32iMiniCore rv32iMiniCore_wf
    (fastCompileQSeqToAigSeq_eq _ hgold)
    (fastCheckElabWf_sound mini_elab_wf)
    (fastLowerElabToAig_eq (by decide) hlow)
    mini_in_sz mini_reg_sz mini_out_sz hOutSz hNxSz hchk 32 miniCecSteps hver

private theorem mini_inv_ok :
    runIndInvCec (fastCompileQSeqToAig19 rv32iMiniCore)
      checkIndInvWf indInvProb rv32iMiniInv 64 miniInvSteps = true := by
  decide +kernel

/-- Unbounded `<= std3` inductive safety (`PdrBridge`) for `rv32iMiniCore`: `x0 == 0` holds at
all reachable cycles along all input traces from any valid reset state. -/
theorem rv32iMiniCore_x0_safe :
    (flattenQSeq rv32iMiniCore).Safe 0 ∧
    (∀ (k : Nat) (s0 : rv32iMiniStateTy.interp) (inputs : Nat → rv32iMiniInTy.interp),
      rv32iMiniCore.initState.matchesState s0 → rv32iMiniCore.badAt s0 inputs k = false) := by
  obtain ⟨g19, p, hg, hwf, hp, hver⟩ := runIndInvCec_sound mini_inv_ok
  exact quartzSeq_safe_of_indInv rv32iMiniCore rv32iMiniCore_wf rfl
    (fastCompileQSeqToAig19_eq _ hg) rfl hwf hp 64 miniInvSteps hver

private theorem bv_getLsbD_append_lo {n m : Nat} (a : BitVec n) (b : BitVec m) {k : Nat}
    (hk : k < m) : (a ++ b).getLsbD k = b.getLsbD k := by
  simp only [BitVec.getLsbD_append, hk, ↓reduceIte]

private theorem bv_getLsbD_append_hi {n m : Nat} (a : BitVec n) (b : BitVec m) {k : Nat}
    (hk : ¬ k < m) : (a ++ b).getLsbD k = a.getLsbD (k - m) := by
  simp only [BitVec.getLsbD_append, hk, ↓reduceIte]

private theorem mini_pubPI_instr (a b : rv32iMiniInTy.interp)
    (h : AgreeOn rv32iMiniQp.pubPI (qtypeToBits rv32iMiniInTy a) (qtypeToBits rv32iMiniInTy b)) :
    a.2.2.2.1 = b.2.2.2.1 := by
  rcases a with ⟨da, rda, wea, ia, ra, ca, u⟩
  rcases b with ⟨db, rdb, web, ib, rb, cb, v⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlt34 : 2 + i < 34 := Nat.add_lt_add_left hi 2
  have hlt35 : 2 + i < 35 := Nat.lt_succ_of_lt hlt34
  have hlt37 : 2 + i < 37 := Nat.lt_trans hlt35 (by decide)
  have hlt45 : 2 + i < 45 := Nat.lt_trans hlt37 (by decide)
  have hge2 : ¬ 2 + i < 2 := Nat.not_lt.mpr (Nat.le_add_right 2 i)
  have hp := h ⟨2 + i, hlt45⟩ (by
    change !(decide (37 ≤ 2 + i)) = true
    rw [decide_eq_false (Nat.not_le.mpr hlt37)]; rfl)
  have hsz : ∀ (v : BitVec 8) (v2 : BitVec 2) (v3 : BitVec 1) (v4 : BitVec 32)
      (v5 v6 : BitVec 1) (w : Unit),
      qtypeToBits rv32iMiniInTy (v, v2, v3, v4, v5, v6, w) ⟨2 + i, hlt45⟩ = v4.getLsbD i := by
    intro v v2 v3 v4 v5 v6 w
    change (v ++ (v2 ++ (v3 ++ (v4 ++ (v5 ++ (v6 ++ 0#0)))))).getLsbD (2 + i) = v4.getLsbD i
    rw [bv_getLsbD_append_lo _ _ hlt37, bv_getLsbD_append_lo _ _ hlt35,
      bv_getLsbD_append_lo _ _ hlt34, bv_getLsbD_append_hi _ _ hge2, Nat.add_sub_cancel_left]
  rw [hsz da rda wea ia ra ca u, hsz db rdb web ib rb cb v] at hp; exact hp

private noncomputable def miniWbOfInstr (instr : BitVec 32) : BitVec 2 × BitVec 1 × Unit :=
  let opc := instr.extractLsb' 0 7; let rd := instr.extractLsb' 7 2
  let isOp := QBinop.interp .eqBits opc opcOp; let isOpImm := QBinop.interp .eqBits opc opcOpImm
  let isLui := QBinop.interp .eqBits opc opcLui; let isAuipc := QBinop.interp .eqBits opc opcAuipc
  let isJal := QBinop.interp .eqBits opc opcJal; let isJalr := QBinop.interp .eqBits opc opcJalr
  let regWe := QBinop.interp .and (QBinop.interp .or (QBinop.interp .or isOp isOpImm)
    (QBinop.interp .or isLui (QBinop.interp .or isAuipc (QBinop.interp .or isJal isJalr))))
    (QUnop.interp .not (QBinop.interp .eqBits rd 0#2))
  (rd, regWe, ())

private theorem miniCoreStep_wb_eq_fn (st : rv32iMiniStateTy.interp) (inp : rv32iMiniInTy.interp) :
    ((miniCoreStep QType.interp QType.interpFn).interp (st, inp)).2.2.2.2.2.2 =
      miniWbOfInstr inp.2.2.2.1 := by
  rcases st with ⟨a0, a1, a2, a3, apc, u0⟩
  rcases inp with ⟨d0, r0, w0, i0, rs0, c0, v0⟩
  rfl

/-- Unbounded `<= std3` noninterference for `rv32iMiniCore`: secret `fwdData` inputs and
private GPRs (`x1..x3`) never influence observable writeback control (`wbWe`, `wbRd`). -/
theorem rv32iMiniCore_nonInterference :
    QuartzNonInterference rv32iMiniCore rv32iMiniQp := by
  intro s0 s1 _ _ _ tr0 tr1 htr k j hj
  have hwb :
      ((miniCoreStep QType.interp QType.interpFn).interp
        (rv32iMiniCore.stateAt s0 tr0 k, tr0 k)).2.2.2.2.2.2 =
      ((miniCoreStep QType.interp QType.interpFn).interp
        (rv32iMiniCore.stateAt s1 tr1 k, tr1 k)).2.2.2.2.2.2 := by
    rw [miniCoreStep_wb_eq_fn, miniCoreStep_wb_eq_fn]
    exact congrArg miniWbOfInstr (mini_pubPI_instr (tr0 k) (tr1 k) (htr k))
  have hout :
      (rv32iMiniCore.outAt s0 tr0 k).2.2.2.2.2 = (rv32iMiniCore.outAt s1 tr1 k).2.2.2.2.2 := hwb
  rcases o0 : rv32iMiniCore.outAt s0 tr0 k with ⟨au0, wd0, np0, pc0, bt0, rd0, we0, u0⟩
  rcases o1 : rv32iMiniCore.outAt s1 tr1 k with ⟨au1, wd1, np1, pc1, bt1, rd1, we1, u1⟩
  rw [o0, o1] at hout
  have hrd : rd0 = rd1 := congrArg Prod.fst hout
  have hwe : we0 = we1 := congrArg (fun p => p.2.1) hout
  subst hrd; subst hwe
  have hjlt : j.val < 3 := of_decide_eq_true hj
  have hlt4 : j.val < 4 := Nat.lt_succ_of_lt hjlt
  have hlt12 : j.val < 12 := Nat.lt_trans hlt4 (by decide)
  have hlt20 : j.val < 20 := Nat.lt_trans hlt12 (by decide)
  have hlt28 : j.val < 28 := Nat.lt_trans hlt20 (by decide)
  have hobs : ∀ (au wb npc pc : BitVec 8) (bt : BitVec 1) (rd : BitVec 2) (we : BitVec 1)
      (u : Unit),
      qtypeToBits rv32iMiniOutTy (au, wb, npc, pc, bt, rd, we, u) j =
        if j.val < 1 then we.getLsbD j.val else rd.getLsbD (j.val - 1) := by
    intro au wb npc pc bt rd we u
    change (au ++ (wb ++ (npc ++ (pc ++ (bt ++ (rd ++ (we ++ 0#0))))))).getLsbD j.val = _
    rw [bv_getLsbD_append_lo _ _ hlt28, bv_getLsbD_append_lo _ _ hlt20,
      bv_getLsbD_append_lo _ _ hlt12, bv_getLsbD_append_lo _ _ hlt4,
      bv_getLsbD_append_lo _ _ hjlt, BitVec.getLsbD_append]
    split
    · rw [bv_getLsbD_append_hi _ _ (Nat.not_lt_zero _), Nat.sub_zero]
    · rfl
  rw [hobs au0 wd0 np0 pc0 bt0 rd0 we0 u0, hobs au1 wd1 np1 pc1 bt1 rd0 we0 u1]


end

end MiniCoreVerification

end LeanQbe.T.Examples.Quartz.Examples.Rv32iCore
