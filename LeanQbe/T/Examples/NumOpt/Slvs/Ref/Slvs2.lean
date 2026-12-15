/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Tier0

/-!
# `NumOpt.Slvs.Ref.Slvs2`: Pure Reference Model for 13-Op `SLVS2` Transcendental DAGs & Wire ABI

Pure `[P-Ref]` module (`0` theorems, `0` proofs, `0` `meta import`, `0` `Src`/`Spec`/`Proof`/
`Kraken`/`T.Logic` imports) defining:
1. Constructive `CReal` inverse trig (`cAsin`, `cAcos`) and exact 2-point trig slopes
   (`slopeSin`, `slopeCos`, `slopeAsin`, `slopeAcos`).
2. 13-opcode flat topological DAG (`Slvs2Op`, `Slvs2Node`, `Slvs2Dag`, `Slvs2DagValid`), exact
   `CReal` evaluation (`evalSlvs2Dag`), domain validity (`Slvs2DagDomainOk` /
   `Slvs2DagStrictDomainOk`), forward-mode partial derivatives (`derivSlvs2Dag`,
   `fullDerivSlvs2Dag`),
   and exact 2-point slopes (`slopeSlvs2Dag`).
3. `SLVS2` wire ABI constants (`SLVS2_MAGIC = 0x3253564C`, `SLVS2_VERSION = 2`, 100% backward
   compatible with `SLVS1` v1 opcodes `0..8`), scratch layout (`512` B temp scratch = `32` balls),
   and pure wire validator & decoder (`decodeSlvs2Words`, `decodeSlvs2Bytes`, `Slvs2Problem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Ref

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref

@[expose] public section

/-! ## 1. `CReal` Inverse Trig (`cAsin`, `cAcos`) & Exact 2-Point Trig Slopes -/

/-- Exact principal arcsine `asin(x) = atan(x / sqrt(1 - x^2))` on `(-1, 1)` over `CReal`. -/
noncomputable def cAsin (x : CReal) : CReal :=
  cAtan (x / cSqrt (1 - x * x))

/-- Exact principal arccosine `acos(x) = pi/2 - asin(x)` on `(-1, 1)` over `CReal`. -/
noncomputable def cAcos (x : CReal) : CReal :=
  CReal.ofRat (1 / 2) * cPi - cAsin x

/-- Exact 2-point slope of `cSin`: `(cSin b - cSin a) / (b - a)` (or `cCos a` on diagonal). -/
noncomputable def slopeSin (a b : CReal) : CReal :=
  open Classical in if a = b then cCos a else (cSin b - cSin a) / (b - a)

/-- Exact 2-point slope of `cCos`: `(cCos b - cCos a) / (b - a)` (or `-cSin a` on diagonal). -/
noncomputable def slopeCos (a b : CReal) : CReal :=
  open Classical in if a = b then -cSin a else (cCos b - cCos a) / (b - a)

/-- Exact 2-point slope of `cAsin`: `(cAsin b - cAsin a) / (b - a)` (or `1 / sqrt(1 - a^2)`). -/
noncomputable def slopeAsin (a b : CReal) : CReal :=
  open Classical in
    if a = b then 1 / cSqrt (1 - a * a) else (cAsin b - cAsin a) / (b - a)

/-- Exact 2-point slope of `cAcos`: `(cAcos b - cAcos a) / (b - a)` (or `-1 / sqrt(1 - a^2)`). -/
noncomputable def slopeAcos (a b : CReal) : CReal :=
  open Classical in
    if a = b then -(1 / cSqrt (1 - a * a)) else (cAcos b - cAcos a) / (b - a)

/-! ## 2. 13-Op Flat Topological `Slvs2Dag`, Evaluation, Derivatives, & Exact 2-Point Slopes -/

/-- 13-op flat DAG opcode extending `SLVS1` (`0..8`) with `sin`/`cos`/`asin`/`acos` (`9..12`). -/
inductive Slvs2Op : Type
  | const   -- 0: consts[a]
  | param   -- 1: x[a]
  | add     -- 2: node[a] + node[b]
  | sub     -- 3: node[a] - node[b]
  | mul     -- 4: node[a] * node[b]
  | div     -- 5: node[a] / node[b]
  | neg     -- 6: -node[a]
  | sqrt    -- 7: sqrt(node[a])
  | square  -- 8: node[a]^2
  | sin     -- 9: sin(node[a])
  | cos     -- 10: cos(node[a])
  | asin    -- 11: asin(node[a]), strict domain |node[a]| < 1
  | acos    -- 12: acos(node[a]), strict domain |node[a]| < 1
  deriving DecidableEq, Repr, Inhabited

def Slvs2Op.toNat : Slvs2Op → Nat
  | .const  => 0
  | .param  => 1
  | .add    => 2
  | .sub    => 3
  | .mul    => 4
  | .div    => 5
  | .neg    => 6
  | .sqrt   => 7
  | .square => 8
  | .sin    => 9
  | .cos    => 10
  | .asin   => 11
  | .acos   => 12

def Slvs2Op.ofNat? : Nat → Option Slvs2Op
  | 0  => some .const
  | 1  => some .param
  | 2  => some .add
  | 3  => some .sub
  | 4  => some .mul
  | 5  => some .div
  | 6  => some .neg
  | 7  => some .sqrt
  | 8  => some .square
  | 9  => some .sin
  | 10 => some .cos
  | 11 => some .asin
  | 12 => some .acos
  | _  => none

/-- Single flat DAG node matching `Slvs1Node` (`op`, `a`, `b`). -/
structure Slvs2Node where
  op : Slvs2Op
  a  : Nat
  b  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Flat topological 13-op transcendental + algebraic DAG. -/
structure Slvs2Dag where
  nVars   : Nat
  nNodes  : Nat
  nConsts : Nat
  nodes   : Fin nNodes → Slvs2Node
  consts  : Fin nConsts → Rat

/-- Strict topological & bounds validity of a 13-op `Slvs2Dag`. -/
def Slvs2DagValid (dag : Slvs2Dag) : Prop :=
  ∀ i : Fin dag.nNodes,
    let nd := dag.nodes i
    match nd.op with
    | .const => nd.a < dag.nConsts
    | .param => nd.a < dag.nVars
    | .add | .sub | .mul | .div => nd.a < i.val ∧ nd.b < i.val
    | .neg | .sqrt | .square | .sin | .cos | .asin | .acos => nd.a < i.val

/-- Exact `CReal` evaluation of node `i : Nat` by well-founded recursion on `i`. -/
noncomputable def evalSlvs2DagNat (dag : Slvs2Dag) (x : Fin dag.nVars → CReal) (i : Nat) : CReal :=
  if hi : i < dag.nNodes then
    let nd := dag.nodes ⟨i, hi⟩
    match nd.op with
    | .const  => if ha : nd.a < dag.nConsts then CReal.ofRat (dag.consts ⟨nd.a, ha⟩) else 0
    | .param  => if ha : nd.a < dag.nVars then x ⟨nd.a, ha⟩ else 0
    | .add    => (if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0) +
                 (if _ : nd.b < i then evalSlvs2DagNat dag x nd.b else 0)
    | .sub    => (if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0) -
                 (if _ : nd.b < i then evalSlvs2DagNat dag x nd.b else 0)
    | .mul    => (if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0) *
                 (if _ : nd.b < i then evalSlvs2DagNat dag x nd.b else 0)
    | .div    => (if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0) /
                 (if _ : nd.b < i then evalSlvs2DagNat dag x nd.b else 0)
    | .neg    => -(if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0)
    | .sqrt   => cSqrt (if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0)
    | .square =>
      let v := if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0
      v * v
    | .sin    => cSin (if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0)
    | .cos    => cCos (if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0)
    | .asin   => cAsin (if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0)
    | .acos   => cAcos (if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0)
  else 0
termination_by i

/-- Exact `CReal` evaluation of node `i : Fin dag.nNodes` at `x`. -/
noncomputable def evalSlvs2Dag (dag : Slvs2Dag) (x : Fin dag.nVars → CReal)
    (i : Fin dag.nNodes) : CReal :=
  evalSlvs2DagNat dag x i.val

/-- Non-strict domain validity for residual eval (`div ≠ 0`, `sqrt ≥ 0`, `|asin/acos| < 1`). -/
def Slvs2DagDomainOk (dag : Slvs2Dag) (x : Fin dag.nVars → CReal) : Prop :=
  ∀ i : Fin dag.nNodes,
    let nd := dag.nodes i
    match nd.op with
    | .div  => ∀ hb : nd.b < dag.nNodes, evalSlvs2Dag dag x ⟨nd.b, hb⟩ ≠ 0
    | .sqrt => ∀ ha : nd.a < dag.nNodes, (0 : CReal) ≤ evalSlvs2Dag dag x ⟨nd.a, ha⟩
    | .asin | .acos => ∀ ha : nd.a < dag.nNodes,
        -(1 : CReal) < evalSlvs2Dag dag x ⟨nd.a, ha⟩ ∧
        evalSlvs2Dag dag x ⟨nd.a, ha⟩ < 1
    | _     => True

/-- Strict domain validity for slopes/derivatives (`div ≠ 0`, `sqrt > 0`, `|asin/acos| < 1`). -/
def Slvs2DagStrictDomainOk (dag : Slvs2Dag) (x : Fin dag.nVars → CReal) : Prop :=
  ∀ i : Fin dag.nNodes,
    let nd := dag.nodes i
    match nd.op with
    | .div  => ∀ hb : nd.b < dag.nNodes, evalSlvs2Dag dag x ⟨nd.b, hb⟩ ≠ 0
    | .sqrt => ∀ ha : nd.a < dag.nNodes, (0 : CReal) < evalSlvs2Dag dag x ⟨nd.a, ha⟩
    | .asin | .acos => ∀ ha : nd.a < dag.nNodes,
        -(1 : CReal) < evalSlvs2Dag dag x ⟨nd.a, ha⟩ ∧
        evalSlvs2Dag dag x ⟨nd.a, ha⟩ < 1
    | _     => True

/-- Exact forward-mode partial derivative `∂ node[i] / ∂ (x[selIdx c])` at `x`. -/
noncomputable def derivSlvs2DagNat (dag : Slvs2Dag) {m : Nat} (selIdx : Fin m → Fin dag.nVars)
    (x : Fin dag.nVars → CReal) (i : Nat) (c : Fin m) : CReal :=
  if hi : i < dag.nNodes then
    let nd := dag.nodes ⟨i, hi⟩
    match nd.op with
    | .const  => 0
    | .param  => if ha : nd.a < dag.nVars then (if selIdx c = ⟨nd.a, ha⟩ then 1 else 0) else 0
    | .add    => (if _ : nd.a < i then derivSlvs2DagNat dag selIdx x nd.a c else 0) +
                 (if _ : nd.b < i then derivSlvs2DagNat dag selIdx x nd.b c else 0)
    | .sub    => (if _ : nd.a < i then derivSlvs2DagNat dag selIdx x nd.a c else 0) -
                 (if _ : nd.b < i then derivSlvs2DagNat dag selIdx x nd.b c else 0)
    | .mul    =>
      let u := if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0
      let v := if _ : nd.b < i then evalSlvs2DagNat dag x nd.b else 0
      let du := if _ : nd.a < i then derivSlvs2DagNat dag selIdx x nd.a c else 0
      let dv := if _ : nd.b < i then derivSlvs2DagNat dag selIdx x nd.b c else 0
      v * du + u * dv
    | .div    =>
      let u := if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0
      let v := if _ : nd.b < i then evalSlvs2DagNat dag x nd.b else 0
      let du := if _ : nd.a < i then derivSlvs2DagNat dag selIdx x nd.a c else 0
      let dv := if _ : nd.b < i then derivSlvs2DagNat dag selIdx x nd.b c else 0
      (v * du - u * dv) / (v * v)
    | .neg    => -(if _ : nd.a < i then derivSlvs2DagNat dag selIdx x nd.a c else 0)
    | .sqrt   =>
      let u := if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0
      let du := if _ : nd.a < i then derivSlvs2DagNat dag selIdx x nd.a c else 0
      du / (cSqrt u + cSqrt u)
    | .square =>
      let u := if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0
      let du := if _ : nd.a < i then derivSlvs2DagNat dag selIdx x nd.a c else 0
      (u + u) * du
    | .sin    =>
      let u := if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0
      let du := if _ : nd.a < i then derivSlvs2DagNat dag selIdx x nd.a c else 0
      cCos u * du
    | .cos    =>
      let u := if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0
      let du := if _ : nd.a < i then derivSlvs2DagNat dag selIdx x nd.a c else 0
      (-cSin u) * du
    | .asin   =>
      let u := if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0
      let du := if _ : nd.a < i then derivSlvs2DagNat dag selIdx x nd.a c else 0
      (1 / cSqrt (1 - u * u)) * du
    | .acos   =>
      let u := if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0
      let du := if _ : nd.a < i then derivSlvs2DagNat dag selIdx x nd.a c else 0
      (-(1 / cSqrt (1 - u * u))) * du
  else 0
termination_by i

/-- Exact partial derivative `∂ node[i] / ∂ (x[selIdx c])` at `x`. -/
noncomputable def derivSlvs2Dag (dag : Slvs2Dag) {m : Nat} (selIdx : Fin m → Fin dag.nVars)
    (x : Fin dag.nVars → CReal) (i : Fin dag.nNodes) (c : Fin m) : CReal :=
  derivSlvs2DagNat dag selIdx x i.val c

/-- Full partial derivative `∂ node[i] / ∂ x_k` with respect to any variable `k`. -/
noncomputable def fullDerivSlvs2Dag (dag : Slvs2Dag) (x : Fin dag.nVars → CReal)
    (i : Fin dag.nNodes) (k : Fin dag.nVars) : CReal :=
  derivSlvs2Dag dag id x i k

/-- Exact 2-point algebraic + transcendental slope `S_c(i; x, y)` on 13-op `Slvs2Dag`. -/
noncomputable def slopeSlvs2DagNat (dag : Slvs2Dag) {m : Nat} (selIdx : Fin m → Fin dag.nVars)
    (x y : Fin dag.nVars → CReal) (i : Nat) (c : Fin m) : CReal :=
  if hi : i < dag.nNodes then
    let nd := dag.nodes ⟨i, hi⟩
    match nd.op with
    | .const  => 0
    | .param  => if ha : nd.a < dag.nVars then (if selIdx c = ⟨nd.a, ha⟩ then 1 else 0) else 0
    | .add    => (if _ : nd.a < i then slopeSlvs2DagNat dag selIdx x y nd.a c else 0) +
                 (if _ : nd.b < i then slopeSlvs2DagNat dag selIdx x y nd.b c else 0)
    | .sub    => (if _ : nd.a < i then slopeSlvs2DagNat dag selIdx x y nd.a c else 0) -
                 (if _ : nd.b < i then slopeSlvs2DagNat dag selIdx x y nd.b c else 0)
    | .mul    =>
      let u := if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0
      let v' := if _ : nd.b < i then evalSlvs2DagNat dag y nd.b else 0
      let su := if _ : nd.a < i then slopeSlvs2DagNat dag selIdx x y nd.a c else 0
      let sv := if _ : nd.b < i then slopeSlvs2DagNat dag selIdx x y nd.b c else 0
      v' * su + u * sv
    | .div    =>
      let u := if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0
      let v := if _ : nd.b < i then evalSlvs2DagNat dag x nd.b else 0
      let v' := if _ : nd.b < i then evalSlvs2DagNat dag y nd.b else 0
      let su := if _ : nd.a < i then slopeSlvs2DagNat dag selIdx x y nd.a c else 0
      let sv := if _ : nd.b < i then slopeSlvs2DagNat dag selIdx x y nd.b c else 0
      (v * su - u * sv) / (v * v')
    | .neg    => -(if _ : nd.a < i then slopeSlvs2DagNat dag selIdx x y nd.a c else 0)
    | .sqrt   =>
      let u := if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0
      let u' := if _ : nd.a < i then evalSlvs2DagNat dag y nd.a else 0
      let su := if _ : nd.a < i then slopeSlvs2DagNat dag selIdx x y nd.a c else 0
      su / (cSqrt u' + cSqrt u)
    | .square =>
      let u := if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0
      let u' := if _ : nd.a < i then evalSlvs2DagNat dag y nd.a else 0
      let su := if _ : nd.a < i then slopeSlvs2DagNat dag selIdx x y nd.a c else 0
      (u' + u) * su
    | .sin    =>
      let u := if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0
      let u' := if _ : nd.a < i then evalSlvs2DagNat dag y nd.a else 0
      let su := if _ : nd.a < i then slopeSlvs2DagNat dag selIdx x y nd.a c else 0
      slopeSin u u' * su
    | .cos    =>
      let u := if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0
      let u' := if _ : nd.a < i then evalSlvs2DagNat dag y nd.a else 0
      let su := if _ : nd.a < i then slopeSlvs2DagNat dag selIdx x y nd.a c else 0
      slopeCos u u' * su
    | .asin   =>
      let u := if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0
      let u' := if _ : nd.a < i then evalSlvs2DagNat dag y nd.a else 0
      let su := if _ : nd.a < i then slopeSlvs2DagNat dag selIdx x y nd.a c else 0
      slopeAsin u u' * su
    | .acos   =>
      let u := if _ : nd.a < i then evalSlvs2DagNat dag x nd.a else 0
      let u' := if _ : nd.a < i then evalSlvs2DagNat dag y nd.a else 0
      let su := if _ : nd.a < i then slopeSlvs2DagNat dag selIdx x y nd.a c else 0
      slopeAcos u u' * su
  else 0
termination_by i

/-- Exact 2-point slope `S_c(i; x, y)` on `Fin dag.nNodes`. -/
noncomputable def slopeSlvs2Dag (dag : Slvs2Dag) {m : Nat} (selIdx : Fin m → Fin dag.nVars)
    (x y : Fin dag.nVars → CReal) (i : Fin dag.nNodes) (c : Fin m) : CReal :=
  slopeSlvs2DagNat dag selIdx x y i.val c

/-! ## 3. `SLVS2` Wire Constants, Scratch Layout, & Pure Wire Decoder -/

abbrev slvs2MagicV1 : Nat := 0x3153564C
abbrev slvs2VersionV1 : Nat := 1
abbrev slvs2Magic : Nat := 0x3253564C
abbrev slvs2Version : Nat := 2
abbrev slvs2MaxVars : Nat := 2048
abbrev slvs2MaxEqs : Nat := 2048
abbrev slvs2MaxNodes : Nat := 65536
abbrev slvs2MaxConsts : Nat := 65536
abbrev slvs2MaxGuards : Nat := 2048

abbrev slvs2HdrBytes : Nat := 64
abbrev slvs2OutBytes : Nat := 48
abbrev slvs2TmpBalls : Nat := 32
abbrev slvs2TmpBytes : Nat := 512

/-- Round `x` up to the next multiple of `8`. -/
def slvs2Align8 (x : Nat) : Nat := ((x + 7) / 8) * 8

/-- Valid header dimensions & flags check matching `slvs2_expected_bytes`. -/
def slvs2ValidDims (flags nVars mEqs nNodes nConsts nGuards : Nat) : Bool :=
  let boxGdt := (flags / 2) % 2 == 1
  !(flags ≥ 4 ||
     nVars == 0 || nVars > slvs2MaxVars ||
     mEqs == 0 || mEqs > slvs2MaxEqs || mEqs > nVars ||
     nNodes == 0 || nNodes > slvs2MaxNodes ||
     nConsts > slvs2MaxConsts ||
     (if boxGdt then nGuards > slvs2MaxGuards else nGuards != 0))

/-- Raw payload size formula for validated `(flags, nVars, mEqs, nNodes, nConsts, nGuards)`. -/
def slvs2PayloadBytesRaw (flags nVars mEqs nNodes nConsts nGuards : Nat) : Nat :=
  let resOnly := flags % 2 == 1
  let boxGdt := (flags / 2) % 2 == 1
  let base := slvs2HdrBytes +
    16 * nNodes +
    8 * nConsts +
    slvs2Align8 (4 * mEqs) +
    slvs2Align8 (4 * mEqs) +
    8 * nVars +
    8 * mEqs +
    (if resOnly then 0 else 8 * mEqs * mEqs)
  if boxGdt then
    base + 8 * nVars + (if nGuards > 0 then slvs2Align8 (4 * nGuards) else 0)
  else
    base

/-- Exact `SLVS2` (and `SLVS1`) wire payload byte length (`0` on invalid dimensions/flags). -/
def slvs2ExpectedBytes (flags nVars mEqs nNodes nConsts nGuards : Nat) : Nat :=
  if slvs2ValidDims flags nVars mEqs nNodes nConsts nGuards then
    slvs2PayloadBytesRaw flags nVars mEqs nNodes nConsts nGuards
  else
    0

/-- Exact `SLVS2` scratch byte requirement (`512` B temp + aligned tables). -/
def slvs2ScratchBytes (flags nVars mEqs nNodes : Nat) : Nat :=
  let resOnly := flags % 2 == 1
  let base := slvs2TmpBytes + slvs2Align8 (4 * nVars) + 16 * nNodes + 16 * mEqs
  if resOnly then base else base + 16 * nNodes + 16 * mEqs * mEqs

/-- Offset of `val[0]` in `scr_buf` (`512 + align8(4 * nVars)`). -/
def slvs2OffVal (nVars : Nat) : Nat :=
  slvs2TmpBytes + slvs2Align8 (4 * nVars)

/-- Offset of `res[0]` in `scr_buf`. -/
def slvs2OffRes (nVars nNodes : Nat) : Nat :=
  slvs2OffVal nVars + 16 * nNodes

/-- Offset of `d[0]` in `scr_buf`. -/
def slvs2OffD (nVars mEqs nNodes : Nat) : Nat :=
  slvs2OffRes nVars nNodes + 16 * mEqs

/-- Offset of `J[0]` in `scr_buf`. -/
def slvs2OffJ (nVars mEqs nNodes : Nat) : Nat :=
  slvs2OffD nVars mEqs nNodes + 16 * nNodes

/-- Little-endian 8-byte chunk to `BitVec 64`. -/
def slvs2LeBytes8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  BitVec.ofNat 64 (
    b0.toNat +
    b1.toNat * 2 ^ 8 +
    b2.toNat * 2 ^ 16 +
    b3.toNat * 2 ^ 24 +
    b4.toNat * 2 ^ 32 +
    b5.toNat * 2 ^ 40 +
    b6.toNat * 2 ^ 48 +
    b7.toNat * 2 ^ 56)

/-- Parse a little-endian byte list into 64-bit words (`none` if length is not a multiple of 8). -/
def slvs2BytesToWords64 (bs : List UInt8) : Option (List (BitVec 64)) :=
  if bs.length % 8 != 0 then none
  else
    some ((List.range (bs.length / 8)).map fun i =>
      slvs2LeBytes8
        (bs.getD (8 * i) 0) (bs.getD (8 * i + 1) 0)
        (bs.getD (8 * i + 2) 0) (bs.getD (8 * i + 3) 0)
        (bs.getD (8 * i + 4) 0) (bs.getD (8 * i + 5) 0)
        (bs.getD (8 * i + 6) 0) (bs.getD (8 * i + 7) 0))

/-- Extract a little-endian `u32` at 32-bit index `idx` starting from 64-bit word offset `w0`. -/
def slvs2GetU32 (ws : List (BitVec 64)) (w0 idx : Nat) : Nat :=
  let w := ws.getD (w0 + idx / 2) 0#64
  if idx % 2 == 0 then w.toNat % 2 ^ 32 else w.toNat / 2 ^ 32

def slvs2F64IsNonneg (u : BitVec 64) : Bool :=
  f64BitsIsFinite u && (((u &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) || ((u >>> 63) == 0#64))

def slvs2F64IsPos (u : BitVec 64) : Bool :=
  f64BitsIsFinite u && ((u >>> 63) == 0#64) && (u != 0#64)

def slvs2F64IsZero (u : BitVec 64) : Bool :=
  (u &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64

def slvs2F64LtOne (u : BitVec 64) : Bool :=
  slvs2F64IsNonneg u && (slvs2F64IsZero u || decide (u < 0x3FF0000000000000#64))

/-- Strict topological & unused-operand invariant for wire node `i` under version `isV2`. -/
def Slvs2Node.ValidWireAt (isV2 : Bool) (nVars nConsts i : Nat) (nd : Slvs2Node) : Prop :=
  (isV2 = false → nd.op.toNat ≤ 8) ∧
  match nd.op with
  | .const => nd.a < nConsts ∧ nd.b = 0
  | .param => nd.a < nVars ∧ nd.b = 0
  | .add | .sub | .mul | .div => nd.a < i ∧ nd.b < i
  | .neg | .sqrt | .square | .sin | .cos | .asin | .acos => nd.a < i ∧ nd.b = 0

/-- Wire node validator matching `slvs2_validate_dag` for `maxOp = if isV2 then 12 else 8`. -/
def slvs2CheckNodeWord (ws : List (BitVec 64)) (maxOp nVars nConsts i : Nat) : Bool :=
  let op := slvs2GetU32 ws 8 (4 * i)
  let a := slvs2GetU32 ws 8 (4 * i + 1)
  let b := slvs2GetU32 ws 8 (4 * i + 2)
  let pad := slvs2GetU32 ws 8 (4 * i + 3)
  if pad != 0 || op > maxOp then false
  else if op == 0 then decide (a < nConsts ∧ b = 0)
  else if op == 1 then decide (a < nVars ∧ b = 0)
  else if op ≥ 6 then decide (a < i ∧ b = 0)
  else decide (a < i ∧ b < i)

def slvs2ExtractNode (ws : List (BitVec 64)) (i : Nat) : Slvs2Node :=
  let opN := slvs2GetU32 ws 8 (4 * i)
  let a := slvs2GetU32 ws 8 (4 * i + 1)
  let b := slvs2GetU32 ws 8 (4 * i + 2)
  { op := (Slvs2Op.ofNat? opN).getD .const, a := a, b := b }

/-- Validate DAG nodes, constants, `eq_roots`, `free_idx` bounds & distinctness. -/
def slvs2CheckPayloadCore (ws : List (BitVec 64)) (maxOp nVars mEqs nNodes nConsts : Nat) : Bool :=
  let wConsts := 8 + 2 * nNodes
  let wEq := wConsts + nConsts
  let wFree := wEq + slvs2Align8 (4 * mEqs) / 8
  (List.finRange nNodes).all (fun i => slvs2CheckNodeWord ws maxOp nVars nConsts i.val) &&
  (List.finRange nConsts).all (fun k => f64BitsIsFinite (ws.getD (wConsts + k.val) 0#64)) &&
  (List.finRange mEqs).all (fun r => decide (slvs2GetU32 ws wEq r.val < nNodes)) &&
  (List.finRange mEqs).all (fun c => decide (slvs2GetU32 ws wFree c.val < nVars)) &&
  (List.finRange mEqs).all (fun c1 =>
    (List.finRange mEqs).all (fun c2 =>
      decide (slvs2GetU32 ws wFree c1.val = slvs2GetU32 ws wFree c2.val → c1 = c2)))

/-- Validate `x_star`, `box_rad`, and optional `R_mat`. -/
def slvs2CheckPayloadBaseVecs (ws : List (BitVec 64))
    (resOnly : Bool) (nVars mEqs wXStar : Nat) : Bool :=
  let wBRad := wXStar + nVars
  let wRMat := wBRad + mEqs
  (List.finRange nVars).all (fun v => f64BitsIsFinite (ws.getD (wXStar + v.val) 0#64)) &&
  (List.finRange mEqs).all (fun c =>
    let rb := ws.getD (wBRad + c.val) 0#64
    if resOnly then slvs2F64IsNonneg rb else slvs2F64IsPos rb) &&
  (if resOnly then true
   else (List.finRange (mEqs * mEqs)).all
     (fun p => f64BitsIsFinite (ws.getD (wRMat + p.val) 0#64)))

/-- Validate optional `x_rad` and `guard_roots` in `CHECK_BOX_GDT` mode. -/
def slvs2CheckPayloadGdtVecs (ws : List (BitVec 64))
    (nVars mEqs nNodes nGuards wFree wXRad : Nat) : Bool :=
  let wGuard := wXRad + nVars
  (List.finRange nVars).all (fun k => slvs2F64IsNonneg (ws.getD (wXRad + k.val) 0#64)) &&
  (List.finRange mEqs).all (fun c =>
    slvs2F64IsZero (ws.getD (wXRad + slvs2GetU32 ws wFree c.val) 0#64)) &&
  (List.finRange nGuards).all (fun g => decide (slvs2GetU32 ws wGuard g.val < nNodes))

/-- Computable validator for the payload body of a header-checked `SLVS2`/`SLVS1` word stream. -/
def slvs2CheckPayload (ws : List (BitVec 64))
    (maxOp flags nVars mEqs nNodes nConsts nGuards : Nat) : Bool :=
  let resOnly := flags % 2 == 1
  let boxGdt := (flags / 2) % 2 == 1
  let mU32Words := slvs2Align8 (4 * mEqs) / 8
  let wFree := 8 + 2 * nNodes + nConsts + mU32Words
  let wXStar := wFree + mU32Words
  let wXRad := wXStar + nVars + mEqs + (if resOnly then 0 else mEqs * mEqs)
  slvs2CheckPayloadCore ws maxOp nVars mEqs nNodes nConsts &&
  slvs2CheckPayloadBaseVecs ws resOnly nVars mEqs wXStar &&
  (if boxGdt then slvs2CheckPayloadGdtVecs ws nVars mEqs nNodes nGuards wFree wXRad else true)

/-- Pure boolean header validator accepting both `(SLVS1_MAGIC, 1)` and `(SLVS2_MAGIC, 2)`. -/
def slvs2CheckHeader (ws : List (BitVec 64)) : Bool :=
  if ws.length < 8 then false
  else
    let magic := slvs2GetU32 ws 0 0
    let ver := slvs2GetU32 ws 0 1
    let flags := slvs2GetU32 ws 0 2
    let nVars := slvs2GetU32 ws 0 3
    let mEqs := slvs2GetU32 ws 0 4
    let nNodes := slvs2GetU32 ws 0 5
    let nConsts := slvs2GetU32 ws 0 6
    let nGuards := slvs2GetU32 ws 0 7
    let epsBits := ws.getD 4 0#64
    let kmaxBits := ws.getD 5 0#64
    let totalBytes := (ws.getD 6 0#64).toNat
    let reserved := ws.getD 7 0#64
    let resOnly := flags % 2 == 1
    let boxGdt := (flags / 2) % 2 == 1
    let expected := slvs2ExpectedBytes flags nVars mEqs nNodes nConsts nGuards
    let magVerOk :=
      (decide (magic = slvs2MagicV1) && decide (ver = slvs2VersionV1)) ||
      (decide (magic = slvs2Magic) && decide (ver = slvs2Version))
    magVerOk &&
    (reserved == 0#64) &&
    decide (flags < 4) &&
    decide (1 ≤ nVars ∧ nVars ≤ slvs2MaxVars) &&
    decide (1 ≤ mEqs ∧ mEqs ≤ slvs2MaxEqs ∧ mEqs ≤ nVars) &&
    decide (1 ≤ nNodes ∧ nNodes ≤ slvs2MaxNodes) &&
    decide (nConsts ≤ slvs2MaxConsts) &&
    (if boxGdt then decide (nGuards ≤ slvs2MaxGuards) else decide (nGuards = 0)) &&
    decide (expected ≠ 0 ∧ totalBytes = expected ∧ ws.length * 8 = expected) &&
    slvs2F64IsNonneg epsBits &&
    (if resOnly then true else slvs2F64IsPos kmaxBits) &&
    slvs2F64LtOne kmaxBits

/-- Maximum allowed opcode for a header-checked word stream (`12` for v2, `8` for v1). -/
def slvs2MaxOpOfWords (ws : List (BitVec 64)) : Nat :=
  if slvs2GetU32 ws 0 0 == slvs2Magic then 12 else 8

/-- Decoded `SLVS2` (or backward-compatible `SLVS1` v1) constraint-certification instance. -/
structure Slvs2Problem where
  isV2 : Bool
  flags : Nat
  resOnly : Bool
  boxGdt : Bool
  nVars : Nat
  mEqs : Nat
  nNodes : Nat
  nConsts : Nat
  nGuards : Nat
  epsRes : Rat
  kappaMax : Rat
  nodes : Fin nNodes → Slvs2Node
  consts : Fin nConsts → Rat
  eqRoots : Fin mEqs → Fin nNodes
  freeIdx : Fin mEqs → Fin nVars
  xStar : Fin nVars → Rat
  boxRad : Fin mEqs → Rat
  rMat : Fin mEqs → Fin mEqs → Rat
  xRad : Fin nVars → Rat
  guardRoots : Fin nGuards → Fin nNodes

/-- Full structural & numerical validity invariant for a decoded `Slvs2Problem`. -/
structure Slvs2Problem.Valid (P : Slvs2Problem) : Prop where
  hflags : P.flags < 4 ∧
    P.resOnly = (P.flags % 2 == 1) ∧
    P.boxGdt = ((P.flags / 2) % 2 == 1)
  hnVars : 1 ≤ P.nVars ∧ P.nVars ≤ slvs2MaxVars
  hmEqs : 1 ≤ P.mEqs ∧ P.mEqs ≤ slvs2MaxEqs ∧ P.mEqs ≤ P.nVars
  hnNodes : 1 ≤ P.nNodes ∧ P.nNodes ≤ slvs2MaxNodes
  hnConsts : P.nConsts ≤ slvs2MaxConsts
  hnGuards : (P.boxGdt = true → P.nGuards ≤ slvs2MaxGuards) ∧
    (P.boxGdt = false → P.nGuards = 0)
  hepsRes : 0 ≤ P.epsRes
  hkappaMax : (P.resOnly = false → 0 < P.kappaMax) ∧ 0 ≤ P.kappaMax ∧ P.kappaMax < 1
  hnodes : ∀ i : Fin P.nNodes, (P.nodes i).ValidWireAt P.isV2 P.nVars P.nConsts i.val
  hfreeInj : Function.Injective P.freeIdx
  hboxRad : ∀ c : Fin P.mEqs, (P.resOnly = false → 0 < P.boxRad c) ∧ 0 ≤ P.boxRad c
  hxRad : (∀ k : Fin P.nVars, 0 ≤ P.xRad k) ∧
    (P.boxGdt = false → ∀ k : Fin P.nVars, P.xRad k = 0) ∧
    (∀ c : Fin P.mEqs, P.xRad (P.freeIdx c) = 0)

/-- Canonical 13-op `Slvs2Dag` projection of a decoded `Slvs2Problem`. -/
def Slvs2Problem.toSlvs2Dag (P : Slvs2Problem) : Slvs2Dag where
  nVars := P.nVars
  nNodes := P.nNodes
  nConsts := P.nConsts
  nodes := P.nodes
  consts := P.consts

/-- Computable inverse lookup for active variable index `k`. -/
def Slvs2Problem.findFree? (P : Slvs2Problem) (k : Fin P.nVars) : Option (Fin P.mEqs) :=
  (List.finRange P.mEqs).find? (fun c => P.freeIdx c == k)

/-- Decode and validate a flat little-endian 64-bit word list into a `Slvs2Problem`. -/
noncomputable def decodeSlvs2Words (ws : List (BitVec 64)) : Option Slvs2Problem :=
  if slvs2CheckHeader ws then
    let isV2 := slvs2GetU32 ws 0 0 == slvs2Magic
    let maxOp := if isV2 then 12 else 8
    let flags := slvs2GetU32 ws 0 2
    let nVars := slvs2GetU32 ws 0 3
    let mEqs := slvs2GetU32 ws 0 4
    let nNodes := slvs2GetU32 ws 0 5
    let nConsts := slvs2GetU32 ws 0 6
    let nGuards := slvs2GetU32 ws 0 7
    let epsBits := ws.getD 4 0#64
    let kmaxBits := ws.getD 5 0#64
    let resOnly := flags % 2 == 1
    let boxGdt := (flags / 2) % 2 == 1
    if hnn : 0 < nNodes then
      if hnv : 0 < nVars then
        if slvs2CheckPayload ws maxOp flags nVars mEqs nNodes nConsts nGuards then
          let wConsts := 8 + 2 * nNodes
          let wEq := wConsts + nConsts
          let mU32Words := slvs2Align8 (4 * mEqs) / 8
          let wFree := wEq + mU32Words
          let wXStar := wFree + mU32Words
          let wBRad := wXStar + nVars
          let wRMat := wBRad + mEqs
          let wXRad := wRMat + (if resOnly then 0 else mEqs * mEqs)
          let wGuard := wXRad + (if boxGdt then nVars else 0)
          some {
            isV2 := isV2
            flags := flags
            resOnly := resOnly
            boxGdt := boxGdt
            nVars := nVars
            mEqs := mEqs
            nNodes := nNodes
            nConsts := nConsts
            nGuards := nGuards
            epsRes := f64BitsToRat epsBits
            kappaMax := f64BitsToRat kmaxBits
            nodes := fun i => slvs2ExtractNode ws i.val
            consts := fun k => f64BitsToRat (ws.getD (wConsts + k.val) 0#64)
            eqRoots := fun r =>
              let idx := slvs2GetU32 ws wEq r.val
              if h : idx < nNodes then ⟨idx, h⟩ else ⟨0, hnn⟩
            freeIdx := fun c =>
              let idx := slvs2GetU32 ws wFree c.val
              if h : idx < nVars then ⟨idx, h⟩ else ⟨0, hnv⟩
            xStar := fun v => f64BitsToRat (ws.getD (wXStar + v.val) 0#64)
            boxRad := fun c => f64BitsToRat (ws.getD (wBRad + c.val) 0#64)
            rMat := fun r c =>
              if resOnly then 0
              else f64BitsToRat (ws.getD (wRMat + (r.val * mEqs + c.val)) 0#64)
            xRad := fun k =>
              if boxGdt then f64BitsToRat (ws.getD (wXRad + k.val) 0#64) else 0
            guardRoots := fun g =>
              if boxGdt then
                let idx := slvs2GetU32 ws wGuard g.val
                if h : idx < nNodes then ⟨idx, h⟩ else ⟨0, hnn⟩
              else ⟨0, hnn⟩
          }
        else none
      else none
    else none
  else none

/-- Decode a flat little-endian byte buffer into a validated `Slvs2Problem`. -/
noncomputable def decodeSlvs2Bytes (bs : List UInt8) : Option Slvs2Problem :=
  match slvs2BytesToWords64 bs with
  | some ws => decodeSlvs2Words ws
  | none => none

end

end LeanQbe.T.Examples.NumOpt.Slvs.Ref
