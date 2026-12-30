/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.KahnSegCheck
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.RodataCert

/-!
# Certified 4-Core Kahn Plan Segment Shapes & Loop Gluing (`P256.Verify4Bio.KahnPlanSegs`)

Defines the fixed-shape `SPlan` templates for all 3 execution paths of `p256_verify_mega`,
certifies every chunked segment via `segBundle_of_checkChunks` (pure `rfl`, zero `maxRecDepth`),
and proves compositional gluing across arbitrary-length Phase-1 atom traces via a finite closed
set of `SegSummary` frontiers.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ## 1. Computable `Vec4` / `SegSummary` Equality & Chunked Segment Checker -/

def v4NatEq (a b : Vec4 Nat) : Bool :=
  a.e0 == b.e0 && a.e1 == b.e1 && a.e2 == b.e2 && a.e3 == b.e3

def v4BoolEq (a b : Vec4 Bool) : Bool :=
  a.e0 == b.e0 && a.e1 == b.e1 && a.e2 == b.e2 && a.e3 == b.e3

def m4BoolEq (a b : Vec4 (Vec4 Bool)) : Bool :=
  v4BoolEq a.e0 b.e0 && v4BoolEq a.e1 b.e1 && v4BoolEq a.e2 b.e2 && v4BoolEq a.e3 b.e3

def optV4BoolEq (a b : Option (Vec4 Bool)) : Bool :=
  match a, b with
  | none, none => true
  | some x, some y => v4BoolEq x y
  | _, _ => false

def v4OptEq (a b : Vec4 (Option (Vec4 Bool))) : Bool :=
  optV4BoolEq a.e0 b.e0 && optV4BoolEq a.e1 b.e1 &&
  optV4BoolEq a.e2 b.e2 && optV4BoolEq a.e3 b.e3

def listOptV4Eq : List (Option (Vec4 Bool)) → List (Option (Vec4 Bool)) → Bool
  | [], [] => true
  | x :: xs, y :: ys => optV4BoolEq x y && listOptV4Eq xs ys
  | _, _ => false

def segSummaryEq (a b : SegSummary) : Bool :=
  v4NatEq a.initN b.initN && (a.initEv == b.initEv) &&
  v4NatEq a.finN b.finN && (a.finEv == b.finEv) &&
  (a.noPushAny == b.noPushAny) && m4BoolEq a.coreReach b.coreReach &&
  v4OptEq a.pushTail b.pushTail && v4OptEq a.pushHead b.pushHead &&
  v4OptEq a.popTail b.popTail && v4OptEq a.popHead b.popHead &&
  listOptV4Eq a.clrTail b.clrTail && listOptV4Eq a.setHead b.setHead &&
  optV4BoolEq a.any3Head b.any3Head

def checkGlueBool (s₁ s₂ : SegSummary) : Bool :=
  s₁.noPushAny && v4NatEq s₁.finN s₂.initN && (s₁.finEv == s₂.initEv) &&
  optGlue s₁.pushTail.e0 s₂.pushHead.e0 && optGlue s₁.pushTail.e1 s₂.pushHead.e1 &&
  optGlue s₁.pushTail.e2 s₂.pushHead.e2 && optGlue s₁.pushTail.e3 s₂.pushHead.e3 &&
  optGlue s₁.popTail.e0 s₂.popHead.e0 && optGlue s₁.popTail.e1 s₂.popHead.e1 &&
  optGlue s₁.popTail.e2 s₂.popHead.e2 && optGlue s₁.popTail.e3 s₂.popHead.e3 &&
  optGlue s₁.popTail.e3 s₂.any3Head &&
  ((List.range 10).all fun b => optGlue (s₁.clrTail.getD b none) (s₂.setHead.getD b none))

def segMemBool (x : SegSummary) : List SegSummary → Bool
  | [] => false
  | y :: ys => segSummaryEq x y || segMemBool x ys

def megaInitN : Vec4 Nat := ⟨24, 16, 0, 0⟩
def megaInitEv : List Nat := List.replicate 10 0
def p3InitEv : List Nat := [0, 1, 1, 0, 0, 0, 0, 0, 0, 0]

def checkSegChunksAux (acc : SegSummary) : List SPlan → Option SegSummary
  | [] => some acc
  | c :: cs =>
    match checkSegOk acc.finN acc.finEv c with
    | none => none
    | some sumC =>
      if checkGlueBool acc sumC then checkSegChunksAux (mergeSummary acc sumC) cs
      else none

def checkSegChunksEv (initN : Vec4 Nat) (initEv : List Nat)
    (chunks : List SPlan) : Option SegSummary :=
  checkSegChunksAux (emptySummary initN initEv) chunks

def checkSegChunks (initN : Vec4 Nat) (chunks : List SPlan) : Option SegSummary :=
  checkSegChunksEv initN megaInitEv chunks

def checkSegChunksIs (initN : Vec4 Nat) (initEv : List Nat) (chunks : List SPlan)
    (lit : SegSummary) : Bool :=
  match checkSegChunksEv initN initEv chunks with
  | some s => segSummaryEq s lit
  | none => false

/-! ## 2. Fixed-Shape `SPlan` Combinators & Chunk Lists (`<= 70` ops/chunk) -/

def sSend (src dst : CoreId) (fid : FifoId) (n : Nat) : SPlan :=
  (List.replicate n ()).flatMap fun _ => [(src, .push fid), (dst, .pop fid)]

def sPushOnly (src : CoreId) (fid : FifoId) (n : Nat) : SPlan :=
  List.replicate n (src, .push fid)

def sPopOnly (dst : CoreId) (fid : FifoId) (n : Nat) : SPlan :=
  List.replicate n (dst, .pop fid)

def sEvClr (b : Nat) : SPlan :=
  [(evSetter b, .evSet b), (evWaiter b, .evWait b), (evWaiter b, .evClr b)]

def sEvNoClr (b : Nat) : SPlan :=
  [(evSetter b, .evSet b), (evWaiter b, .evWait b)]

def sMul01 : SPlan :=
  sSend 0 1 0 5 ++ sSend 0 1 0 8 ++ sEvClr 7 ++ sSend 1 0 0 13 ++ sEvClr 6

def sP0Mul01 : SPlan :=
  sSend 0 1 0 1 ++ sMul01

def sFetch01 : SPlan :=
  sSend 0 1 0 2 ++ sEvClr 7 ++ sSend 1 0 0 8 ++ sEvClr 6

def sStXq01 : SPlan :=
  sSend 0 1 0 2 ++ sSend 0 1 0 8

def sStOvl01 : SPlan :=
  sSend 0 1 0 2 ++ sSend 0 1 0 8

def sMul23 : SPlan :=
  sSend 2 3 1 5 ++ sSend 2 3 1 8 ++ sEvClr 9 ++ sSend 3 2 1 13 ++ sEvClr 8

def sMulNodisp23 : SPlan :=
  sEvClr 9 ++ sSend 3 2 1 13 ++ sEvClr 8

def sBc01Chunks : List (BitVec 16) → List SPlan
  | [] => []
  | hw :: rest =>
    let op := (hw.toNat / 4096) % 16
    if op = 15 then []
    else if op = 0 ∨ op = 1 then sP0Mul01 :: sBc01Chunks rest
    else sBc01Chunks rest

def sBc01 (prog : List (BitVec 16)) : SPlan := (sBc01Chunks prog).flatten

def sEpi : SPlan :=
  [(1, .evSet 3), (0, .evWait 3),
   (2, .evSet 4), (0, .evWait 4),
   (3, .evSet 5), (0, .evWait 5),
   (0, .push 2), (0, .pushAny 3),
   (0, .halt), (1, .halt), (2, .halt), (3, .halt)]

def cHdr : List SPlan :=
  [sPopOnly 0 0 24 ++ sPopOnly 2 1 16 ++ sEvNoClr 1 ++ sEvNoClr 2 ++
   sSend 0 2 2 1 ++ sSend 2 0 3 1 ++ sSend 2 3 1 1 ++ sSend 0 1 0 1]

def cP0AB : List SPlan :=
  [sSend 0 2 2 8 ++ sSend 2 3 1 8 ++ sSend 0 2 2 8 ++ sSend 0 2 2 8,
   sSend 2 0 3 8 ++ sSend 2 0 3 8 ++ sSend 2 3 1 8 ++ sSend 2 3 1 8,
   sEvClr 9 ++ sSend 3 2 1 8 ++ sSend 3 2 1 8 ++ sEvClr 8,
   sFetch01, sP0Mul01, sP0Mul01, sFetch01] ++
  sBc01Chunks c0BcOncurve ++
  [sSend 0 2 2 1 ++ sSend 2 3 1 1]

def cP0C : List SPlan :=
  [sStXq01 ++ sSend 0 2 2 8 ++ sFetch01] ++
  sBc01Chunks c0BcDblu ++
  sBc01Chunks c0BcZaddu ++ [sStOvl01 ++ sStOvl01] ++
  sBc01Chunks c0BcZaddu ++ [sStOvl01 ++ sStOvl01 ++ sStOvl01] ++
  sBc01Chunks c0BcZaddu ++ [sStOvl01 ++ sStOvl01 ++ sStOvl01] ++
  [sSend 0 2 2 8 ++ sSend 2 3 1 8 ++ sEvClr 9 ++ sSend 3 2 1 8 ++ sEvClr 8,
   sSend 2 0 3 8 ++ sFetch01, sP0Mul01, sFetch01 ++ sFetch01] ++
  sBc01Chunks c0BcBwdNorm ++
  [sStXq01 ++ sSend 0 2 2 8 ++ sFetch01, sP0Mul01, sFetch01 ++ sFetch01] ++
  sBc01Chunks c0BcBwdNorm ++
  [sStXq01 ++ sSend 0 2 2 8 ++ sFetch01, sP0Mul01, sFetch01 ++ sFetch01] ++
  sBc01Chunks c0BcBwdNorm ++
  [sStXq01 ++ sSend 0 2 2 8,
   sSend 2 0 3 8 ++ sSend 2 0 3 8 ++ sSend 0 1 0 2 ++ sSend 0 1 0 8 ++ sSend 0 1 0 8 ++ sEvClr 7]

def cPath1 : List SPlan := cHdr ++ [sEpi]
def cPath2 : List SPlan := cHdr ++ cP0AB ++ [sSend 0 1 0 2 ++ sEpi]
def cP3Pre : List SPlan := cHdr ++ cP0AB ++ cP0C

def cAtomLoad : List SPlan :=
  [sSend 1 0 0 1 ++ sSend 0 2 2 1 ++ sSend 1 0 0 8 ++ sSend 0 2 2 8 ++
   sSend 2 0 3 8 ++ sSend 2 0 3 8]

def cDblBody : List SPlan :=
  [sMul01,
   sSend 0 1 0 8 ++ sEvClr 7 ++ sSend 0 1 0 8 ++ sEvClr 7 ++
     sSend 1 0 0 3 ++ sSend 1 0 0 13 ++ sEvClr 6,
   sSend 2 3 1 8 ++ sMulNodisp23,
   sMul23,
   sSend 2 0 3 8 ++ sSend 0 1 0 8 ++ sEvClr 7 ++ sSend 1 0 0 13 ++ sSend 2 1 3 8,
   sEvClr 6 ++ sSend 0 1 0 8,
   sMul23,
   sPushOnly 2 3 8 ++ sSend 2 3 1 5 ++ sMulNodisp23,
   sSend 0 2 2 8 ++ sEvClr 7 ++ sSend 1 0 0 3 ++ sSend 1 0 0 13,
   sPopOnly 1 3 8 ++ sSend 1 0 0 8 ++ sEvClr 6 ++
     sSend 0 1 0 8 ++ sSend 2 0 3 8 ++ sSend 0 2 2 8 ++ sEvClr 7]

def cAtomDbl : List SPlan :=
  [sSend 1 0 0 1 ++ sSend 0 2 2 1 ++ sSend 2 3 1 1 ++ sEvClr 6] ++ cDblBody

def cMaddPre : List SPlan :=
  [sSend 1 0 0 1 ++ sSend 0 2 2 1 ++ sSend 2 3 1 1 ++ sEvClr 6,
   sMul01,
   sSend 0 2 2 8 ++ sSend 0 1 0 8 ++ sEvClr 7,
   sSend 1 0 0 3 ++ sSend 1 0 0 13 ++ sEvClr 6,
   sMul23, sMul01, sMul23, sSend 2 0 3 8]

def cAtomMaddCont : List SPlan :=
  cMaddPre ++
  [sSend 0 1 0 1 ++ sSend 0 2 2 1 ++ sSend 2 3 1 1 ++ sSend 0 2 2 8 ++ sSend 0 2 2 8,
   sMul01, sMul23,
   sSend 0 1 0 5 ++ sSend 0 1 0 8 ++ sEvClr 7 ++ sSend 1 0 0 13,
   sSend 2 1 3 8 ++ sSend 1 0 0 8 ++ sEvClr 6,
   sMul23,
   sPushOnly 2 3 8,
   sMul23,
   sSend 0 2 2 8 ++ sSend 0 1 0 5 ++ sSend 0 1 0 8 ++ sEvClr 7 ++ sSend 1 0 0 13,
   sPopOnly 1 3 8 ++ sSend 1 0 0 8 ++ sEvClr 6 ++
     sSend 0 1 0 8 ++ sSend 2 0 3 8 ++ sSend 0 2 2 8 ++ sEvClr 7]

def cAtomMaddDbl : List SPlan :=
  cMaddPre ++ [sSend 0 1 0 1 ++ sSend 0 2 2 1 ++ sSend 2 3 1 1] ++ cDblBody

def cAtomMaddInf : List SPlan :=
  cMaddPre ++ [sSend 0 1 0 1 ++ sSend 0 2 2 1 ++ sSend 2 3 1 1 ++ sEvClr 7]

def cP3PostOf (mid : List SPlan) : List SPlan :=
  [sSend 1 0 0 1 ++ sSend 0 2 2 1 ++ sSend 2 3 1 1 ++ sEvClr 6] ++
  mid ++ [sSend 0 1 0 1 ++ sEpi]

def cP3Post0 : List SPlan := cP3PostOf []
def cP3Post1 : List SPlan := cP3PostOf [sP0Mul01, sFetch01, sP0Mul01, sP0Mul01]
def cP3Post2 : List SPlan := cP3PostOf [sP0Mul01, sFetch01, sP0Mul01, sP0Mul01, sFetch01]
def cP3Post3 : List SPlan :=
  cP3PostOf [sP0Mul01, sFetch01, sP0Mul01, sP0Mul01, sFetch01, sP0Mul01, sP0Mul01]

def sPath1 : SPlan := cPath1.flatten
def sPath2 : SPlan := cPath2.flatten
def sP3Pre : SPlan := cP3Pre.flatten
def sAtomLoad : SPlan := cAtomLoad.flatten
def sAtomDbl : SPlan := cAtomDbl.flatten
def sAtomMaddCont : SPlan := cAtomMaddCont.flatten
def sAtomMaddDbl : SPlan := cAtomMaddDbl.flatten
def sAtomMaddInf : SPlan := cAtomMaddInf.flatten
def sP3Post0 : SPlan := cP3Post0.flatten
def sP3Post1 : SPlan := cP3Post1.flatten
def sP3Post2 : SPlan := cP3Post2.flatten
def sP3Post3 : SPlan := cP3Post3.flatten

inductive AtomKind where
  | load | dbl | maddCont | maddDbl | maddInf
  deriving DecidableEq, Repr

def sPlanOfAtomKind : AtomKind → SPlan
  | .load => sAtomLoad
  | .dbl => sAtomDbl
  | .maddCont => sAtomMaddCont
  | .maddDbl => sAtomMaddDbl
  | .maddInf => sAtomMaddInf

def sPlanOfAtomKinds : List AtomKind → SPlan
  | [] => []
  | k :: rest => sPlanOfAtomKind k ++ sPlanOfAtomKinds rest

private abbrev b0000 : Vec4 Bool := ⟨false, false, false, false⟩
private abbrev b1000 : Vec4 Bool := ⟨true, false, false, false⟩
private abbrev b0100 : Vec4 Bool := ⟨false, true, false, false⟩
private abbrev b0010 : Vec4 Bool := ⟨false, false, true, false⟩
private abbrev b0001 : Vec4 Bool := ⟨false, false, false, true⟩
private abbrev b1100 : Vec4 Bool := ⟨true, true, false, false⟩
private abbrev b1010 : Vec4 Bool := ⟨true, false, true, false⟩
private abbrev b1001 : Vec4 Bool := ⟨true, false, false, true⟩
private abbrev b0011 : Vec4 Bool := ⟨false, false, true, true⟩
private abbrev b1110 : Vec4 Bool := ⟨true, true, true, false⟩
private abbrev b1011 : Vec4 Bool := ⟨true, false, true, true⟩
private abbrev b1111 : Vec4 Bool := ⟨true, true, true, true⟩
private abbrev mAll : Vec4 (Vec4 Bool) := ⟨b1111, b1111, b1111, b1111⟩
private abbrev evZero : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def litP3Pre : SegSummary :=
  { initN := megaInitN, initEv := evZero, finN := v4Zero,
    finEv := p3InitEv, noPushAny := true, coreReach := mAll,
    pushTail := ⟨some b1100, some b1111, some b1110, some b1110⟩,
    pushHead := ⟨some b1010, some b1010, some b1000, some b1010⟩,
    popTail := ⟨some b1100, some b1111, some b1110, some b1100⟩,
    popHead := ⟨some b1000, some b0010, some b0010, some b1000⟩,
    clrTail := [none, none, none, none, none, none,
      some b1100, some b1000, some b0001, some b1111],
    setHead := [none, some b1000, some b0010, none, none, none,
      some b1110, some b1110, some b1011, some b1011],
    any3Head := none }

private def litAtomLoad : SegSummary :=
  { initN := v4Zero, initEv := p3InitEv, finN := v4Zero, finEv := p3InitEv,
    noPushAny := true, coreReach := ⟨b1010, b1110, b1010, b0000⟩,
    pushTail := ⟨some b1110, none, some b1010, some b1010⟩,
    pushHead := ⟨some b0100, none, some b1100, some b1110⟩,
    popTail := ⟨some b1010, none, some b1010, some b1000⟩,
    popHead := ⟨some b1000, none, some b0010, some b1100⟩,
    clrTail := List.replicate 10 none, setHead := List.replicate 10 none,
    any3Head := none }

private def litAtomDbl : SegSummary :=
  { initN := v4Zero, initEv := p3InitEv, finN := v4Zero, finEv := p3InitEv,
    noPushAny := true, coreReach := mAll,
    pushTail := ⟨some b1110, some b1011, some b1010, some b1010⟩,
    pushHead := ⟨some b0100, some b1110, some b1100, some b1111⟩,
    popTail := ⟨some b1100, some b1011, some b0010, some b1010⟩,
    popHead := ⟨some b1000, some b0001, some b0010, some b1100⟩,
    clrTail := [none, none, none, none, none, none,
      some b1100, some b1000, some b0001, some b1011],
    setHead := [none, none, none, none, none, none,
      some b1100, some b1100, some b1111, some b1111],
    any3Head := none }

private def litAtomMaddInf : SegSummary :=
  { initN := v4Zero, initEv := p3InitEv, finN := v4Zero, finEv := p3InitEv,
    noPushAny := true, coreReach := mAll,
    pushTail := ⟨some b1111, some b0011, some b1011, some b1111⟩,
    pushHead := ⟨some b0100, some b1110, some b1100, some b1111⟩,
    popTail := ⟨some b1100, some b0001, some b0011, some b1111⟩,
    popHead := ⟨some b1000, some b0001, some b0010, some b1100⟩,
    clrTail := [none, none, none, none, none, none,
      some b1100, some b1000, some b0001, some b1111],
    setHead := [none, none, none, none, none, none,
      some b1100, some b1100, some b1111, some b1111],
    any3Head := none }

private def litP3Post0 : SegSummary :=
  { initN := v4Zero, initEv := p3InitEv, finN := ⟨0, 0, 1, 1⟩,
    finEv := [0, 1, 1, 1, 1, 1, 0, 0, 0, 0], noPushAny := false,
    coreReach := ⟨b1111, b1111, b1011, b1001⟩,
    pushTail := ⟨some b1100, some b1011, some b1000, some b1000⟩,
    pushHead := ⟨some b0100, some b1110, some b1100, some b1111⟩,
    popTail := ⟨some b1100, some b1001, some b1011, none⟩,
    popHead := ⟨some b1000, some b0001, some b0010, none⟩,
    clrTail := [none, none, none, none, none, none, some b1100, none, none, none],
    setHead := [none, none, none, some b1100, some b1110, some b1111,
      some b1100, none, none, none],
    any3Head := some b1111 }

private def litP3Post1 : SegSummary :=
  { litP3Post0 with
    clrTail := [none, none, none, none, none, none, some b1100, some b1100, none, none],
    setHead := [none, none, none, some b1100, some b1110, some b1111,
      some b1100, some b1100, none, none] }

private def litOfAtomKind : AtomKind → SegSummary
  | .load => litAtomLoad
  | .dbl | .maddCont | .maddDbl => litAtomDbl
  | .maddInf => litAtomMaddInf

private def litAtomSums : List SegSummary :=
  [litAtomLoad, litAtomDbl, litAtomMaddInf]

private def litPostSums : List SegSummary :=
  [litP3Post0, litP3Post1]

private def reachStep (cur : List SegSummary) : List SegSummary :=
  cur.foldl (fun acc s =>
    litAtomSums.foldl (fun acc2 a =>
      let m := mergeSummary s a
      if segMemBool m acc2 then acc2 else acc2 ++ [m]) acc) cur

private def p3ReachStates : List SegSummary :=
  reachStep (reachStep (reachStep [litP3Pre]))

end

/-! ## 3. Soundness of Computable Checkers & `SPlanOk` Theorems -/

private theorem v4NatEq_eq {a b : Vec4 Nat} (h : v4NatEq a b = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  simp only [v4NatEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  rfl

private theorem v4BoolEq_eq {a b : Vec4 Bool} (h : v4BoolEq a b = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  simp only [v4BoolEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  rfl

private theorem m4BoolEq_eq {a b : Vec4 (Vec4 Bool)} (h : m4BoolEq a b = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  simp only [m4BoolEq, Bool.and_eq_true] at h
  rw [v4BoolEq_eq h.1.1.1, v4BoolEq_eq h.1.1.2, v4BoolEq_eq h.1.2, v4BoolEq_eq h.2]

private theorem optV4BoolEq_eq {a b : Option (Vec4 Bool)} (h : optV4BoolEq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [optV4BoolEq, Bool.false_eq_true] at h
  · rfl
  · exact congrArg some (v4BoolEq_eq h)

private theorem v4OptEq_eq {a b : Vec4 (Option (Vec4 Bool))} (h : v4OptEq a b = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  simp only [v4OptEq, Bool.and_eq_true] at h
  rw [optV4BoolEq_eq h.1.1.1, optV4BoolEq_eq h.1.1.2,
    optV4BoolEq_eq h.1.2, optV4BoolEq_eq h.2]

private theorem listOptV4Eq_eq {a b : List (Option (Vec4 Bool))}
    (h : listOptV4Eq a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [listOptV4Eq] at h ⊢
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      simp only [listOptV4Eq, Bool.and_eq_true] at h
      rw [optV4BoolEq_eq h.1, ih h.2]

private theorem segSummaryEq_eq {a b : SegSummary} (h : segSummaryEq a b = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩
  simp only [segSummaryEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
  rw [v4NatEq_eq h1, h2, v4NatEq_eq h3, h4, h5, m4BoolEq_eq h6, v4OptEq_eq h7, v4OptEq_eq h8,
    v4OptEq_eq h9, v4OptEq_eq h10, listOptV4Eq_eq h11, listOptV4Eq_eq h12, optV4BoolEq_eq h13]

private theorem segMemBool_mem {x : SegSummary} {l : List SegSummary}
    (h : segMemBool x l = true) : x ∈ l := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    simp only [segMemBool, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · rw [segSummaryEq_eq h1]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h2)

private theorem checkGlue_of_bool {s₁ s₂ : SegSummary} (h : checkGlueBool s₁ s₂ = true) :
    checkGlue s₁ s₂ = true := by
  unfold checkGlueBool at h
  unfold checkGlue
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1.1.1.1.1,
    decide_eq_true (v4NatEq_eq h.1.1.1.1.1.1.1.1.1.1.1.2)⟩,
    h.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.2⟩,
    h.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩,
    h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

private theorem checkSegChunksAux_init {acc sum : SegSummary} {chunks : List SPlan}
    (hchk : checkSegChunksAux acc chunks = some sum) :
    sum.initN = acc.initN ∧ sum.initEv = acc.initEv := by
  induction chunks generalizing acc with
  | nil =>
    simp only [checkSegChunksAux, Option.some.injEq] at hchk
    subst hchk
    exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    simp only [checkSegChunksAux] at hchk
    cases hc : checkSegOk acc.finN acc.finEv c with
    | none =>
      rw [hc] at hchk
      cases hchk
    | some sumC =>
      rw [hc] at hchk
      dsimp only at hchk
      cases hg : checkGlueBool acc sumC with
      | false =>
        rw [hg] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        cases hchk
      | true =>
        rw [hg] at hchk
        simp only [↓reduceIte] at hchk
        exact ih (acc := mergeSummary acc sumC) hchk

private theorem segBundle_of_checkChunksAux {pre : SPlan} {acc sum : SegSummary}
    {chunks : List SPlan} (hb : SegBundle pre acc)
    (hchk : checkSegChunksAux acc chunks = some sum) :
    SegBundle (pre ++ chunks.flatten) sum := by
  induction chunks generalizing pre acc with
  | nil =>
    simp only [checkSegChunksAux, Option.some.injEq] at hchk
    subst hchk
    simpa using hb
  | cons c cs ih =>
    simp only [checkSegChunksAux] at hchk
    cases hc : checkSegOk acc.finN acc.finEv c with
    | none =>
      rw [hc] at hchk
      cases hchk
    | some sumC =>
      rw [hc] at hchk
      dsimp only at hchk
      cases hg : checkGlueBool acc sumC with
      | false =>
        rw [hg] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        cases hchk
      | true =>
        rw [hg] at hchk
        simp only [↓reduceIte] at hchk
        have hstep := SegBundle.append (checkGlue_of_bool hg) hb (segBundle_of_check hc)
        simpa [List.flatten_cons, List.append_assoc] using ih hstep hchk

private theorem sPlanOk_of_checkChunks_isSome {initN : Vec4 Nat} {chunks : List SPlan}
    (h : (checkSegChunks initN chunks).isSome = true) :
    SPlanOk initN (evAt megaInitEv) chunks.flatten := by
  cases hc : checkSegChunks initN chunks with
  | none =>
    rw [hc] at h
    cases h
  | some sum =>
    have h0 := SegBundle.empty initN megaInitEv (by decide)
    have hb : SegBundle chunks.flatten sum := by
      simpa using segBundle_of_checkChunksAux h0 hc
    have hinit := checkSegChunksAux_init hc
    have hok := hb.toSPlanOk
    rw [hinit.1, hinit.2] at hok
    exact hok

private theorem segBundle_of_checkChunksIs {initN : Vec4 Nat} {initEv : List Nat}
    {chunks : List SPlan} {lit : SegSummary} (hlen : initEv.length = 10)
    (h : checkSegChunksIs initN initEv chunks lit = true) :
    SegBundle chunks.flatten lit := by
  unfold checkSegChunksIs at h
  cases hc : checkSegChunksEv initN initEv chunks with
  | none =>
    rw [hc] at h
    cases h
  | some sum =>
    rw [hc] at h
    dsimp only at h
    rw [← segSummaryEq_eq h]
    have h0 := SegBundle.empty initN initEv hlen
    simpa using segBundle_of_checkChunksAux h0 hc

private theorem evAt_megaInitEv : evAt megaInitEv = fun _ => 0 := by
  funext b
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _ + 10 => rfl

private theorem check_path1 : (checkSegChunks megaInitN cPath1).isSome = true := rfl
private theorem check_path2 : (checkSegChunks megaInitN cPath2).isSome = true := rfl
private theorem check_p3Pre :
    checkSegChunksIs megaInitN megaInitEv cP3Pre litP3Pre = true := rfl
private theorem check_atomLoad :
    checkSegChunksIs v4Zero p3InitEv cAtomLoad litAtomLoad = true := rfl
private theorem check_atomDbl :
    checkSegChunksIs v4Zero p3InitEv cAtomDbl litAtomDbl = true := rfl
private theorem check_atomMaddCont :
    checkSegChunksIs v4Zero p3InitEv cAtomMaddCont litAtomDbl = true := rfl
private theorem check_atomMaddDbl :
    checkSegChunksIs v4Zero p3InitEv cAtomMaddDbl litAtomDbl = true := rfl
private theorem check_atomMaddInf :
    checkSegChunksIs v4Zero p3InitEv cAtomMaddInf litAtomMaddInf = true := rfl
private theorem check_p3Post0 :
    checkSegChunksIs v4Zero p3InitEv cP3Post0 litP3Post0 = true := rfl
private theorem check_p3Post1 :
    checkSegChunksIs v4Zero p3InitEv cP3Post1 litP3Post1 = true := rfl
private theorem check_p3Post2 :
    checkSegChunksIs v4Zero p3InitEv cP3Post2 litP3Post1 = true := rfl
private theorem check_p3Post3 :
    checkSegChunksIs v4Zero p3InitEv cP3Post3 litP3Post1 = true := rfl

private theorem p3Reach_closed_init : segMemBool litP3Pre p3ReachStates = true := rfl
private theorem p3Reach_closed_step :
    (p3ReachStates.all fun s =>
      litAtomSums.all fun a =>
        checkGlueBool s a && segMemBool (mergeSummary s a) p3ReachStates) = true := rfl
private theorem p3Reach_closed_post :
    (p3ReachStates.all fun s =>
      litPostSums.all fun p => checkGlueBool s p) = true := rfl

public section

theorem sPlanOk_path1 : SPlanOk megaInitN (fun _ => 0) sPath1 := by
  have hok := sPlanOk_of_checkChunks_isSome check_path1
  rwa [evAt_megaInitEv] at hok

theorem sPlanOk_path2 : SPlanOk megaInitN (fun _ => 0) sPath2 := by
  have hok := sPlanOk_of_checkChunks_isSome check_path2
  rwa [evAt_megaInitEv] at hok

private theorem segBundle_atomKind (k : AtomKind) :
    SegBundle (sPlanOfAtomKind k) (litOfAtomKind k) := by
  cases k with
  | load => exact segBundle_of_checkChunksIs (by decide) check_atomLoad
  | dbl => exact segBundle_of_checkChunksIs (by decide) check_atomDbl
  | maddCont => exact segBundle_of_checkChunksIs (by decide) check_atomMaddCont
  | maddDbl => exact segBundle_of_checkChunksIs (by decide) check_atomMaddDbl
  | maddInf => exact segBundle_of_checkChunksIs (by decide) check_atomMaddInf

private theorem atomKind_mem_all (k : AtomKind) : litOfAtomKind k ∈ litAtomSums := by
  cases k with
  | load => exact List.mem_cons_self
  | dbl | maddCont | maddDbl => exact List.mem_cons_of_mem _ List.mem_cons_self
  | maddInf => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem segBundle_p3_prefix_atoms (ks : List AtomKind) :
    ∃ sum ∈ p3ReachStates,
      sum.initN = megaInitN ∧ sum.initEv = megaInitEv ∧
      SegBundle (sP3Pre ++ sPlanOfAtomKinds ks) sum := by
  have hstep : ∀ (pre : SPlan) (s : SegSummary), s ∈ p3ReachStates →
      s.initN = megaInitN → s.initEv = megaInitEv → SegBundle pre s →
      ∀ (rest : List AtomKind),
        ∃ sum ∈ p3ReachStates,
          sum.initN = megaInitN ∧ sum.initEv = megaInitEv ∧
          SegBundle (pre ++ sPlanOfAtomKinds rest) sum := by
    intro pre s hs hN hE hb rest
    induction rest generalizing pre s with
    | nil =>
      exact ⟨s, hs, hN, hE, by simpa [sPlanOfAtomKinds] using hb⟩
    | cons k tl ih =>
      have hall := List.all_eq_true.mp p3Reach_closed_step s hs
      have hpair := List.all_eq_true.mp hall (litOfAtomKind k) (atomKind_mem_all k)
      simp only [Bool.and_eq_true] at hpair
      have hnext := SegBundle.append (checkGlue_of_bool hpair.1) hb (segBundle_atomKind k)
      have hres := ih (pre ++ sPlanOfAtomKind k) (mergeSummary s (litOfAtomKind k))
        (segMemBool_mem hpair.2) hN hE hnext
      simpa [sPlanOfAtomKinds, List.append_assoc] using hres
  exact hstep sP3Pre litP3Pre (segMemBool_mem p3Reach_closed_init)
    rfl rfl (segBundle_of_checkChunksIs (by decide) check_p3Pre) ks

theorem sPlanOk_p3_full (ks : List AtomKind) (postIdx : Fin 4) :
    let post := match postIdx.val with
      | 0 => sP3Post0 | 1 => sP3Post1 | 2 => sP3Post2 | _ => sP3Post3
    SPlanOk megaInitN (fun _ => 0) (sP3Pre ++ sPlanOfAtomKinds ks ++ post) := by
  obtain ⟨sum, hmem, hN, hE, hpre⟩ := segBundle_p3_prefix_atoms ks
  have hpostB : ∀ i : Fin 4,
      let post := match i.val with
        | 0 => sP3Post0 | 1 => sP3Post1 | 2 => sP3Post2 | _ => sP3Post3
      let psum := match i.val with
        | 0 => litP3Post0 | _ => litP3Post1
      psum ∈ litPostSums ∧ SegBundle post psum := by
    intro ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact ⟨List.mem_cons_self, segBundle_of_checkChunksIs (by decide) check_p3Post0⟩
    | 1, _ => exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,
        segBundle_of_checkChunksIs (by decide) check_p3Post1⟩
    | 2, _ => exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,
        segBundle_of_checkChunksIs (by decide) check_p3Post2⟩
    | 3, _ => exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,
        segBundle_of_checkChunksIs (by decide) check_p3Post3⟩
  have ⟨hpmem, hpb⟩ := hpostB postIdx
  have hglue := List.all_eq_true.mp (List.all_eq_true.mp p3Reach_closed_post sum hmem) _ hpmem
  have hfull := SegBundle.append (checkGlue_of_bool hglue) hpre hpb
  have hok := hfull.toSPlanOk
  change SPlanOk sum.initN (evAt sum.initEv) _ at hok
  rw [hN, hE, evAt_megaInitEv] at hok
  exact hok

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
