/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.ProjectElab
public meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# `NumOpt.Src.HeaderElab`: Dual-Compiled C0++ Header Registration & Elaboration

Registers on-disk dual-compiled C0++/C++17 headers (`Interval/iv64.h`, verified Stage-2 headers
under `Src/c0/`, and untrusted Stage-1 headers under `Src/Stage1Untrusted/c0/`) into `c0HeaderExt`
(leaving host-shim `c0.h` unregistered so C0 uses its built-in types and `f64` intrinsics) and
elaborates:
- Verified Stage-2 translation units via `numopt_c0_file!` (`elabProjectC0` with
  `pruneInline := true`, `postlude := true`, `exits := []`).
- Untrusted Stage-1 proposal kernels via `numopt_c0_untrusted_header_file!` (transient per-module
  header table, `0` `.olean` bytes) and `numopt_c0_untrusted_file!` into a private compact
  ASCII-64 `TFlat` blob list decoded at runtime by `numoptDecodeFns` (zero PHOAS lambda
  elaboration, zero `<fn>_wf`/`fns_wf` proofs, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src

open LeanQbe.T LeanQbe.T.Frontend.C0

/-! ## Compact Runtime `TFlat` Decoder for Untrusted Stage-1 Proposal Modules -/

section UntrustedCodec

private def readVarNatAux (bs : ByteArray) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, pos, acc, _ => (acc, pos)
  | k + 1, pos, acc, mult =>
    if h : pos < bs.size then
      let b := bs[pos].toNat - 48
      let acc' := acc + (b % 32) * mult
      if b < 32 then (acc', pos + 1)
      else readVarNatAux bs k (pos + 1) acc' (mult * 32)
    else (acc, pos)

@[noinline] private def readNat (bs : ByteArray) (pos : Nat) : Nat × Nat :=
  readVarNatAux bs 60 pos 0 1

@[noinline] private def readSym (bs : ByteArray) (pos : Nat) : String × Nat :=
  have p1 := readNat bs pos
  have stop := p1.2 + p1.1
  have s := match String.fromUTF8? (bs.extract p1.2 stop) with
    | some v => v
    | none => ""
  (s, stop)

private def readSymListAux (bs : ByteArray) : Nat → Nat → List String → List String × Nat
  | 0, pos, acc => (acc.reverse, pos)
  | k + 1, pos, acc =>
    have p1 := readSym bs pos
    readSymListAux bs k p1.2 (p1.1 :: acc)

@[noinline] private def readSymList (bs : ByteArray) (pos : Nat) : List String × Nat :=
  have p1 := readNat bs pos
  readSymListAux bs p1.1 p1.2 []

@[noinline] private def readFmt (bs : ByteArray) (pos : Nat) : Fmt × Nat :=
  have p1 := readNat bs pos
  have tag := p1.1
  have f := if tag == 0 then .h else if tag == 1 then .s else if tag == 2 then .d else .q
  (f, p1.2)

private def readTyAux (bs : ByteArray) : Nat → Nat → Ty × Nat
  | 0, pos => (.bool, pos)
  | fuel + 1, pos =>
    have p1 := readNat bs pos
    have tag := p1.1
    have pos1 := p1.2
    if tag < 5 then
      if tag == 0 then (.bool, pos1)
      else if tag == 1 then (i8, pos1)
      else if tag == 2 then (i16, pos1)
      else if tag == 3 then (i32, pos1)
      else (i64, pos1)
    else if tag < 10 then
      if tag == 5 then (f64, pos1)
      else if tag == 6 then (f32, pos1)
      else if tag == 7 then (v2f64, pos1)
      else if tag == 8 then (v4f64, pos1)
      else (v4f32, pos1)
    else if tag == 10 then have p2 := readNat bs pos1; (.bits p2.1, p2.2)
    else if tag == 11 then have p2 := readFmt bs pos1; (.float p2.1, p2.2)
    else
      have p2 := readTyAux bs fuel pos1
      have p3 := readTyAux bs fuel p2.2
      (.pair p2.1 p3.1, p3.2)

@[noinline] private def readTy (bs : ByteArray) (pos : Nat) : Ty × Nat :=
  readTyAux bs 32 pos

private def readTyListAux (bs : ByteArray) : Nat → Nat → List Ty → List Ty × Nat
  | 0, pos, acc => (acc.reverse, pos)
  | k + 1, pos, acc =>
    have p1 := readTy bs pos
    readTyListAux bs k p1.2 (p1.1 :: acc)

@[noinline] private def readTyList (bs : ByteArray) (pos : Nat) : List Ty × Nat :=
  have p1 := readNat bs pos
  readTyListAux bs p1.1 p1.2 []

private def readGroupSigAux (bs : ByteArray) :
    Nat → Nat → List (List Ty) → List (List Ty) × Nat
  | 0, pos, acc => (acc.reverse, pos)
  | k + 1, pos, acc =>
    have p1 := readTyList bs pos
    readGroupSigAux bs k p1.2 (p1.1 :: acc)

@[noinline] private def readGroupSig (bs : ByteArray) (pos : Nat) : List (List Ty) × Nat :=
  have p1 := readNat bs pos
  readGroupSigAux bs p1.1 p1.2 []

private def readVal (bs : ByteArray) : (t : Ty) → Nat → Val t × Nat
  | .bool, pos => have p1 := readNat bs pos; (p1.1 != 0, p1.2)
  | .bits w, pos => have p1 := readNat bs pos; (BitVec.ofNat w p1.1, p1.2)
  | .float f, pos => have p1 := readNat bs pos; (BitVec.ofNat f.width p1.1, p1.2)
  | .pair a b, pos =>
    have p1 := readVal bs a pos
    have p2 := readVal bs b p1.2
    ((p1.1, p2.1), p2.2)

@[noinline] private def readArg (bs : ByteArray) (t : Ty) (pos : Nat) : Arg K t × Nat :=
  have p1 := readNat bs pos
  if p1.1 % 2 == 0 then
    (.var (p1.1 / 2), p1.2)
  else
    have p2 := readVal bs t p1.2
    (.imm p2.1, p2.2)

@[noinline] private def readArgs (bs : ByteArray) :
    (ts : List Ty) → Nat → Tup (Arg K) ts × Nat
  | [], pos => ((), pos)
  | t :: ts, pos =>
    have p1 := readArg bs t pos
    have p2 := readArgs bs ts p1.2
    ((p1.1, p2.1), p2.2)

@[noinline] private def decodeCmpOp (tag : Nat) : CmpOp :=
  if tag < 5 then
    if tag < 2 then if tag == 0 then .eq else .ne
    else if tag == 2 then .ult else if tag == 3 then .ule else .ugt
  else if tag < 8 then
    if tag == 5 then .uge else if tag == 6 then .slt else .sle
  else if tag == 8 then .sgt else .sge

@[noinline] private def decodeFCmpOp (tag : Nat) : FCmpOp :=
  if tag < 4 then
    if tag < 2 then if tag == 0 then .eq else .ne
    else if tag == 2 then .lt else .le
  else if tag < 6 then
    if tag == 4 then .gt else .ge
  else if tag == 6 then .ord else .uno

@[noinline] private def readTy1Op (bs : ByteArray) (mk : ∀ t, OpCode [t] [t]) (pos : Nat) :
    ((ts : List Ty) × Op K ts) × Nat :=
  have p1 := readTy bs pos
  have p2 := readArgs bs [p1.1] p1.2
  (⟨[p1.1], ⟨mk p1.1, p2.1⟩⟩, p2.2)

@[noinline] private def readTy2Op (bs : ByteArray) (mk : ∀ t, OpCode [t, t] [t]) (pos : Nat) :
    ((ts : List Ty) × Op K ts) × Nat :=
  have p1 := readTy bs pos
  have p2 := readArgs bs [p1.1, p1.1] p1.2
  (⟨[p1.1], ⟨mk p1.1, p2.1⟩⟩, p2.2)

@[noinline] private def readNat1Op (bs : ByteArray)
    (mk : ∀ n, OpCode [.bits n] [.bits n]) (pos : Nat) :
    ((ts : List Ty) × Op K ts) × Nat :=
  have p1 := readNat bs pos
  have p2 := readArgs bs [.bits p1.1] p1.2
  (⟨[.bits p1.1], ⟨mk p1.1, p2.1⟩⟩, p2.2)

@[noinline] private def readNatBinOp (bs : ByteArray)
    (mk : ∀ n, OpCode [.bits n, .bits n] [.bits n]) (pos : Nat) :
    ((ts : List Ty) × Op K ts) × Nat :=
  have p1 := readNat bs pos
  have p2 := readArgs bs [.bits p1.1, .bits p1.1] p1.2
  (⟨[.bits p1.1], ⟨mk p1.1, p2.1⟩⟩, p2.2)

@[noinline] private def readNat2Op (bs : ByteArray)
    (mk : ∀ m n, OpCode [.bits m] [.bits n]) (pos : Nat) :
    ((ts : List Ty) × Op K ts) × Nat :=
  have p1 := readNat bs pos
  have p2 := readNat bs p1.2
  have p3 := readArgs bs [.bits p1.1] p2.2
  (⟨[.bits p2.1], ⟨mk p1.1 p2.1, p3.1⟩⟩, p3.2)

@[noinline] private def decodeTy1Ctor (tag : Nat) : ∀ t, OpCode [t] [t] :=
  if tag == 0 then .copy else if tag == 4 then .neg
  else if tag == 8 then .not else if tag == 18 then .fneg
  else if tag == 41 then .fabs else if tag == 42 then .fsqrt
  else if tag == 49 then .bswap else .declassify

@[noinline] private def decodeTy2Ctor (tag : Nat) : ∀ t, OpCode [t, t] [t] :=
  if tag < 10 then
    if tag < 5 then if tag == 1 then .add else if tag == 2 then .sub else .mul
    else if tag < 7 then if tag == 5 then .and else .or
    else if tag == 7 then .xor else .shl
  else if tag < 14 then
    if tag < 12 then if tag == 10 then .lshr else .ashr
    else if tag == 12 then .rotl else .rotr
  else if tag < 16 then if tag == 14 then .fadd else .fsub
  else if tag == 16 then .fmul else .fdiv

@[noinline] private def decodeOpMid (bs : ByteArray) (tag pos1 : Nat) :
    ((ts : List Ty) × Op K ts) × Nat :=
  if tag < 22 then
    readNat1Op bs (if tag == 19 then .clz else if tag == 20 then .ctz else .popcnt) pos1
  else if tag < 26 then
    have p2 := readNat bs pos1
    have n := p2.1
    if tag == 22 then
      have p3 := readArgs bs [.bool] p2.2
      (⟨[.bits n], ⟨.ofBool n, p3.1⟩⟩, p3.2)
    else if tag < 25 then
      have p3 := readArgs bs [.bits n, .bits n, .bool] p2.2
      (⟨[.bits n, .bool], ⟨if tag == 23 then .addc n else .subb n, p3.1⟩⟩, p3.2)
    else
      have p3 := readArgs bs [.bits n, .bits n] p2.2
      (⟨[.bits n, .bits n], ⟨.umulw n, p3.1⟩⟩, p3.2)
  else if tag < 30 then
    readNatBinOp bs
      (if tag < 28 then if tag == 26 then .udiv else .sdiv
       else if tag == 28 then .urem else .srem) pos1
  else
    readNat2Op bs (if tag == 30 then .zext else if tag == 31 then .sext else .trunc) pos1

@[noinline] private def decodeOpExt (bs : ByteArray) (tag pos1 : Nat) :
    ((ts : List Ty) × Op K ts) × Nat :=
  if tag == 41 || tag == 42 || tag == 49 || tag == 51 then
    readTy1Op bs (decodeTy1Ctor tag) pos1
  else if tag == 43 then
    have p2 := readTy bs pos1
    have t := p2.1
    have p3 := readArgs bs [t, t, t] p2.2
    (⟨[t], ⟨.ffma t, p3.1⟩⟩, p3.2)
  else if tag == 44 then
    have p2 := readTy bs pos1
    have t := p2.1
    have p3 := readArgs bs [.bool, t, t] p2.2
    (⟨[t], ⟨.select t, p3.1⟩⟩, p3.2)
  else if tag == 45 then
    have p2 := readTy bs pos1
    have p3 := readTy bs p2.2
    have p4 := readArgs bs [p2.1, p3.1] p3.2
    (⟨[.pair p2.1 p3.1], ⟨.mkpair p2.1 p3.1, p4.1⟩⟩, p4.2)
  else if tag == 46 then
    have p2 := readTy bs pos1
    have p3 := readTy bs p2.2
    have p4 := readArgs bs [.pair p2.1 p3.1] p3.2
    (⟨[p2.1, p3.1], ⟨.unpair p2.1 p3.1, p4.1⟩⟩, p4.2)
  else if tag == 47 then
    have p2 := readTy bs pos1
    have p3 := readTy bs p2.2
    have p4 := readArgs bs [p2.1] p3.2
    (⟨[p3.1], ⟨.vfcvt p2.1 p3.1, p4.1⟩⟩, p4.2)
  else if tag == 48 then
    have p2 := readFmt bs pos1
    have p3 := readFmt bs p2.2
    have p4 := readArgs bs [.float p2.1] p3.2
    (⟨[.float p3.1], ⟨.fcvt p2.1 p3.1, p4.1⟩⟩, p4.2)
  else
    have p2 := readNat bs pos1
    have n := p2.1
    have p3 := readArgs bs [.bits n, .bits n] p2.2
    (⟨[.bits n, .bits n], ⟨.smulw n, p3.1⟩⟩, p3.2)

@[noinline] private def decodeOpHi (bs : ByteArray) (tag pos1 : Nat) :
    ((ts : List Ty) × Op K ts) × Nat :=
  if tag < 35 then
    have p2 := readNat bs pos1
    have p3 := readTy bs p2.2
    have t := p3.1
    have p4 := readArgs bs [t, t] p3.2
    if tag == 33 then
      (⟨[t.mask], ⟨.cmp (decodeCmpOp p2.1) t t.mask rfl, p4.1⟩⟩, p4.2)
    else
      (⟨[t.mask], ⟨.fcmp (decodeFCmpOp p2.1) t t.mask rfl, p4.1⟩⟩, p4.2)
  else if tag == 35 then
    have p2 := readTy bs pos1
    have t := p2.1
    have p3 := readTy bs p2.2
    have u := p3.1
    have p4 := readArgs bs [t] p3.2
    if h : t.size = u.size then
      (⟨[u], ⟨.bitcast t u h, p4.1⟩⟩, p4.2)
    else
      (⟨[], ⟨.prefetch .t0, (.imm 0#64, ())⟩⟩, p4.2)
  else if tag < 38 then
    have p2 := readFmt bs pos1
    have p3 := readNat bs p2.2
    have p4 := readArgs bs [.float p2.1] p3.2
    (⟨[.bits p3.1], ⟨if tag == 36 then .fptoui p2.1 p3.1 else .fptosi p2.1 p3.1, p4.1⟩⟩, p4.2)
  else if tag < 40 then
    have p2 := readNat bs pos1
    have p3 := readFmt bs p2.2
    have p4 := readArgs bs [.bits p2.1] p3.2
    (⟨[.float p3.1], ⟨if tag == 38 then .uitofp p2.1 p3.1 else .sitofp p2.1 p3.1, p4.1⟩⟩, p4.2)
  else if tag == 40 then
    have p2 := readNat bs pos1
    have p3 := readArgs bs [i64] p2.2
    (⟨[], ⟨.prefetch (if p2.1 == 0 then .t0 else .t1), p3.1⟩⟩, p3.2)
  else
    decodeOpExt bs tag pos1

@[noinline] private def decodeOp (bs : ByteArray) (pos : Nat) :
    ((ts : List Ty) × Op K ts) × Nat :=
  have p1 := readNat bs pos
  have tag := p1.1
  if tag < 19 then
    if tag == 0 || tag == 4 || tag == 8 || tag == 18 then
      readTy1Op bs (decodeTy1Ctor tag) p1.2
    else
      readTy2Op bs (decodeTy2Ctor tag) p1.2
  else if tag < 33 then
    decodeOpMid bs tag p1.2
  else
    decodeOpHi bs tag p1.2

private inductive FlatStep : Type
  | let_ {ts : List Ty} (op : Op K ts)
  | load (t : Ty) (a : Arg K i64)
  | store (t : Ty) (v : Arg K t) (a : Arg K i64)
  | call (f : Sym) (as bs : List Ty) (args : Tup (Arg K) as)
  | callTable (tbl : CallTable) (as bs : List Ty) (idx : Arg K i32) (args : Tup (Arg K) as)
  | roAddr (sym : Sym)
  | fnAddr (sym : Sym)
  | callInd (fn : Arg K i64) (as bs : List Ty) (args : Tup (Arg K) as)

private def FlatStep.apply {rs : List Ty} (k : TFlat rs) (st : FlatStep) : TFlat rs :=
  FlatStep.casesOn st
    (fun op => .let_ op k)
    (fun t a => .load t a k)
    (fun _ v a => .store v a k)
    (fun f _ bs args => .call f bs args k)
    (fun tbl _ bs idx args => .callTable tbl bs idx args k)
    (fun sym => .roAddr sym k)
    (fun sym => .fnAddr sym k)
    (fun fn _ bs args => .callInd fn bs args k)

@[noinline] private def decodeStep (bs : ByteArray) (pos : Nat) : FlatStep × Nat :=
  have p1 := readNat bs pos
  have tag := p1.1
  have pos1 := p1.2
  if tag < 4 then
    if tag < 2 then
      if tag == 0 then
        have p2 := decodeOp bs pos1
        (.let_ p2.1.2, p2.2)
      else
        have p2 := readTy bs pos1
        have p3 := readArg bs i64 p2.2
        (.load p2.1 p3.1, p3.2)
    else if tag == 2 then
      have p2 := readTy bs pos1
      have p3 := readArg bs p2.1 p2.2
      have p4 := readArg bs i64 p3.2
      (.store p2.1 p3.1 p4.1, p4.2)
    else
      have p2 := readSym bs pos1
      have p3 := readTyList bs p2.2
      have p4 := readTyList bs p3.2
      have p5 := readArgs bs p3.1 p4.2
      (.call p2.1 p3.1 p4.1 p5.1, p5.2)
  else if tag < 6 then
    if tag == 4 then
      have p2 := readSym bs pos1
      have p3 := readSymList bs p2.2
      have p4 := readTyList bs p3.2
      have p5 := readTyList bs p4.2
      have p6 := readArg bs i32 p5.2
      have p7 := readArgs bs p4.1 p6.2
      (.callTable ⟨p2.1, p3.1⟩ p4.1 p5.1 p6.1 p7.1, p7.2)
    else
      have p2 := readSym bs pos1
      (.roAddr p2.1, p2.2)
  else if tag == 6 then
    have p2 := readSym bs pos1
    (.fnAddr p2.1, p2.2)
  else
    have p2 := readTyList bs pos1
    have p3 := readTyList bs p2.2
    have p4 := readArg bs i64 p3.2
    have p5 := readArgs bs p2.1 p4.2
    (.callInd p4.1 p2.1 p3.1 p5.1, p5.2)

private def decodeSteps (bs : ByteArray) :
    Nat → List FlatStep → Nat → List FlatStep × Nat
  | 0, acc, pos => (acc, pos)
  | k + 1, acc, pos =>
    have p1 := decodeStep bs pos
    decodeSteps bs k (p1.1 :: acc) p1.2

private def decodeBlocks {rs : List Ty} (dec : Nat → TFlat rs × Nat) :
    (s : List (List Ty)) → Nat → TBlocks rs s × Nat
  | [], pos => (.nil, pos)
  | ts :: rest, pos =>
    have p1 := dec pos
    have p2 := decodeBlocks dec rest p1.2
    (.cons (ts := ts) p1.1 p2.1, p2.2)

private def decodeTFlat (bs : ByteArray) : Nat → (rs : List Ty) → Nat → TFlat rs × Nat
  | 0, _, pos => (.hlt, pos)
  | fuel + 1, rs, pos =>
    have p1 := readNat bs pos
    have p2 := decodeSteps bs p1.1 [] p1.2
    have p3 := readNat bs p2.2
    have termTag := p3.1
    have pos3 := p3.2
    have res : TFlat rs × Nat :=
      if termTag < 3 then
        if termTag == 0 then
          have p4 := readArgs bs rs pos3
          (.ret p4.1, p4.2)
        else if termTag == 1 then
          have p4 := readTyList bs pos3
          have p5 := readNat bs p4.2
          have p6 := readArgs bs p4.1 p5.2
          (.jump (ts := p4.1) p5.1 p6.1, p6.2)
        else
          have p4 := readSym bs pos3
          have p5 := readTyList bs p4.2
          have p6 := readArgs bs p5.1 p5.2
          (.exit p4.1 (as := p5.1) p6.1, p6.2)
      else if termTag == 3 then (.hlt, pos3)
      else if termTag == 4 then
        have p4 := readArg bs .bool pos3
        have p5 := decodeTFlat bs fuel rs p4.2
        have p6 := decodeTFlat bs fuel rs p5.2
        (.jnz p4.1 p5.1 p6.1, p6.2)
      else if termTag == 5 then
        have p4 := readGroupSig bs pos3
        have p5 := decodeBlocks (decodeTFlat bs fuel rs) p4.1 p4.2
        have p6 := decodeTFlat bs fuel rs p5.2
        (.group (sig := p4.1) p5.1 p6.1, p6.2)
      else
        have pSize := readNat bs pos3
        have pAlign := readNat bs pSize.2
        have pTs := readTyList bs pAlign.2
        have pBody := decodeTFlat bs fuel rs pTs.2
        have pK := decodeTFlat bs fuel rs pBody.2
        (.stackalloc pSize.1 pAlign.1 pTs.1 pBody.1 pK.1, pK.2)
    (p2.1.foldl FlatStep.apply res.1, res.2)

private def decodeOneFn (blob : String) : Fn :=
  have bs := blob.toUTF8
  have pName := readSym bs 0
  have pAs := readTyList bs pName.2
  have pRs := readTyList bs pAs.2
  have pFuel := readNat bs pRs.2
  have tf := (decodeTFlat bs pFuel.1 pRs.1 pFuel.2).1
  ⟨pName.1, pAs.1, pRs.1, denoteFunc tf⟩

private def decodeFnsLoop : List String → List Fn → List Fn
  | [], acc => acc.reverse
  | blob :: rest, acc => decodeFnsLoop rest (decodeOneFn blob :: acc)

end UntrustedCodec

/-! ## Private Meta ASCII-64 Encoder for Untrusted Stage-1 `LFn` Blobs -/

meta section UntrustedEnc
open Lean

/-- Transient per-module header map for untrusted Stage-1 modules (`0` `.olean` bytes). -/
private initialize numoptUntrustedHdrExt : EnvExtension (Std.HashMap String String) ←
  registerEnvExtension (pure {})

private structure UntrustedEncCtx where
  vdepth : Nat := 0
  ldepth : Nat := 0
  vars : Std.HashMap Nat (Nat × Ty) := {}
  lbls : Std.HashMap Nat (Nat × List Ty) := {}

private def UntrustedEncCtx.pushVar (c : UntrustedEncCtx) (lv : LVar) : UntrustedEncCtx :=
  { c with vdepth := c.vdepth + 1, vars := c.vars.insert lv.id (c.vdepth, lv.ty) }

private def UntrustedEncCtx.pushVars (c : UntrustedEncCtx) (lvs : List LVar) : UntrustedEncCtx :=
  lvs.foldl UntrustedEncCtx.pushVar c

private def UntrustedEncCtx.pushLbl (c : UntrustedEncCtx) (lid : Nat) (ts : List Ty) :
    UntrustedEncCtx :=
  { c with ldepth := c.ldepth + 1, lbls := c.lbls.insert lid (c.ldepth, ts) }

private def UntrustedEncCtx.pushBlockLbls (c : UntrustedEncCtx)
    (blocks : List (Nat × List LVar × LExpr)) : UntrustedEncCtx :=
  blocks.foldl (fun acc (lid, ps, _) => acc.pushLbl lid (ps.map (·.ty))) c

private def pushNatGo (buf : String) (n : Nat) : Nat → String
  | 0 => buf.push (Char.ofNat (48 + n % 32))
  | r + 1 =>
    let lo := n % 32
    let hi := n / 32
    if hi == 0 then buf.push (Char.ofNat (48 + lo))
    else pushNatGo (buf.push (Char.ofNat (48 + 32 + lo))) hi r

private def pushNat (buf : String) (n : Nat) : String :=
  pushNatGo buf n 60

private def pushSym (buf : String) (s : String) : String :=
  pushNat buf s.utf8ByteSize ++ s

private def pushSymList (buf : String) (ss : List String) : String :=
  ss.foldl pushSym (pushNat buf ss.length)

private def pushFmt (buf : String) : Fmt → String
  | .h => pushNat buf 0 | .s => pushNat buf 1 | .d => pushNat buf 2 | .q => pushNat buf 3

private def pushTy (buf : String) : Ty → String
  | .bool => pushNat buf 0
  | .bits 8 => pushNat buf 1
  | .bits 16 => pushNat buf 2
  | .bits 32 => pushNat buf 3
  | .bits 64 => pushNat buf 4
  | .float .d => pushNat buf 5
  | .float .s => pushNat buf 6
  | .pair (.float .d) (.float .d) => pushNat buf 7
  | .pair (.pair (.float .d) (.float .d)) (.pair (.float .d) (.float .d)) => pushNat buf 8
  | .pair (.pair (.float .s) (.float .s)) (.pair (.float .s) (.float .s)) => pushNat buf 9
  | .bits w => pushNat (pushNat buf 10) w
  | .float f => pushFmt (pushNat buf 11) f
  | .pair a b => pushTy (pushTy (pushNat buf 12) a) b

private def pushTyList (buf : String) (ts : List Ty) : String :=
  ts.foldl pushTy (pushNat buf ts.length)

private def pushVal (buf : String) : (t : Ty) → Val t → String
  | .bool, b => pushNat buf (if b then 1 else 0)
  | .bits _, v => pushNat buf v.toNat
  | .float _, v => pushNat buf v.toNat
  | .pair a b, (va, vb) => pushVal (pushVal buf a va) b vb

private def pushArg (c : UntrustedEncCtx) (buf : String) (t : Ty) :
    LArg → Except String String
  | .var id t' => do
    if t' != t then throw s!"numoptUntrustedEnc: var {id} type mismatch"
    let some (lvl, tv) := c.vars.get? id | throw s!"numoptUntrustedEnc: unbound var {id}"
    if tv != t then throw s!"numoptUntrustedEnc: var {id} scope type mismatch"
    pure (pushNat buf ((c.vdepth - 1 - lvl) * 2))
  | .imm t' v =>
    if h : t' = t then
      pure (pushVal (pushNat buf 1) t (h ▸ v))
    else throw "numoptUntrustedEnc: imm type mismatch"

private def pushArgs (c : UntrustedEncCtx) (buf : String) (ts : List Ty)
    (args : List LArg) : Except String String := do
  if ts.length != args.length then throw "numoptUntrustedEnc: arity mismatch"
  let rec go : List Ty → List LArg → String → Except String String
    | t :: ts', a :: as', b => do go ts' as' (← pushArg c b t a)
    | _, _, b => pure b
  go ts args buf

private def encCmpOpIdx : CmpOp → Nat
  | .eq => 0 | .ne => 1 | .ult => 2 | .ule => 3 | .ugt => 4
  | .uge => 5 | .slt => 6 | .sle => 7 | .sgt => 8 | .sge => 9

private def encFCmpOpIdx : FCmpOp → Nat
  | .eq => 0 | .ne => 1 | .lt => 2 | .le => 3
  | .gt => 4 | .ge => 5 | .ord => 6 | .uno => 7

private def pushOpCode {sig rs : List Ty} (buf : String) (c : OpCode sig rs) :
    Except String String :=
  let bad : Except String String := throw "numoptUntrustedEnc: unsupported OpCode"
  let t1 (tag : Nat) (t : Ty) : Except String String := pure (pushTy (pushNat buf tag) t)
  let t2 (tag : Nat) (a b : Ty) : Except String String :=
    pure (pushTy (pushTy (pushNat buf tag) a) b)
  let n1 (tag n : Nat) : Except String String := pure (pushNat (pushNat buf tag) n)
  let n2 (tag m n : Nat) : Except String String :=
    pure (pushNat (pushNat (pushNat buf tag) m) n)
  OpCode.casesOn (motive := fun _ _ _ => Except String String) c
    (t1 0) (t1 1) (t1 2) (t1 3) (t1 4) (t1 5) (t1 6) (t1 7) (t1 8) (fun _ _ => bad)
    (t1 9) (t1 10) (t1 11) (t1 12) (t1 13) (fun _ => bad) (fun _ => bad) (t1 49)
    (n1 19) (fun _ => bad) (fun _ => bad) (n1 20) (n1 21)
    (fun o t m _ =>
      if m == t.mask then pure (pushTy (pushNat (pushNat buf 33) (encCmpOpIdx o)) t)
      else throw "numoptUntrustedEnc: non-canonical cmp mask")
    (t1 44) (fun _ _ _ => bad)
    (n2 30) (n2 31) (n2 32) (n1 22) (n1 23) (n1 24) (n1 25) (n1 50)
    (n1 26) (n1 27) (n1 28) (n1 29)
    (fun _ => bad) (fun _ => bad) (fun _ => bad) (fun _ => bad)
    (t2 45) (t2 46) (fun t u _ => t2 35 t u)
    (fun _ _ => bad) (fun _ => bad) (fun _ _ => bad) (fun _ _ => bad)
    bad bad bad (fun _ _ => bad) (fun _ => bad) (fun _ _ => bad)
    (fun _ _ _ => bad) (fun _ _ _ => bad) (fun _ _ => bad) (fun _ _ => bad)
    (t1 14) (t1 15) (t1 16) (t1 17) (t1 43) (t1 42) (t1 18) (t1 41)
    (fun o t m _ =>
      if m == t.mask then pure (pushTy (pushNat (pushNat buf 34) (encFCmpOpIdx o)) t)
      else throw "numoptUntrustedEnc: non-canonical fcmp mask")
    (fun f n => pure (pushNat (pushFmt (pushNat buf 36) f) n))
    (fun f n => pure (pushNat (pushFmt (pushNat buf 37) f) n))
    (fun n f => pure (pushFmt (pushNat (pushNat buf 38) n) f))
    (fun n f => pure (pushFmt (pushNat (pushNat buf 39) n) f))
    (fun f g => pure (pushFmt (pushFmt (pushNat buf 48) f) g))
    (t2 47)
    (fun h => match h with | .t0 => n1 40 0 | .t1 => n1 40 1)
    (t1 51)

private def countLinearSteps (acc : Nat) : LExpr → Nat
  | .let_ _ _ k | .load _ _ _ k | .store _ _ _ k | .call _ _ _ _ _ k
  | .callTable _ _ _ _ _ _ k | .roAddr _ _ k | .fnAddr _ _ k | .callInd _ _ _ _ _ k =>
    countLinearSteps (acc + 1) k
  | _ => acc

private def encodeLinearSteps (c : UntrustedEncCtx) (buf : String) :
    LExpr → Except String (UntrustedEncCtx × String × LExpr)
  | .let_ op binders k => do
    let b1 ← pushOpCode (pushNat buf 0) op.code
    let b2 ← pushArgs c b1 op.sig op.args
    encodeLinearSteps (c.pushVars binders) b2 k
  | .load t addr binder k => do
    let b1 ← pushArg c (pushTy (pushNat buf 1) t) i64 addr
    encodeLinearSteps (c.pushVar binder) b1 k
  | .store t val addr k => do
    let b1 ← pushArg c (pushTy (pushNat buf 2) t) t val
    let b2 ← pushArg c b1 i64 addr
    encodeLinearSteps c b2 k
  | .call f as bs args binders k => do
    let b1 := pushTyList (pushTyList (pushSym (pushNat buf 3) f) as) bs
    let b2 ← pushArgs c b1 as args
    encodeLinearSteps (c.pushVars binders) b2 k
  | .callTable tbl as bs idx args binders k => do
    let b0 := pushSymList (pushSym (pushNat buf 4) tbl.name) tbl.targets
    let b1 := pushTyList (pushTyList b0 as) bs
    let b2 ← pushArg c b1 i32 idx
    let b3 ← pushArgs c b2 as args
    encodeLinearSteps (c.pushVars binders) b3 k
  | .roAddr sym binder k => do
    if binder.ty != i64 then
      throw s!"numoptUntrustedEnc: roAddr binder {binder.id} must be i64"
    encodeLinearSteps (c.pushVar binder) (pushSym (pushNat buf 5) sym) k
  | .fnAddr sym binder k => do
    if binder.ty != i64 then
      throw s!"numoptUntrustedEnc: fnAddr binder {binder.id} must be i64"
    encodeLinearSteps (c.pushVar binder) (pushSym (pushNat buf 6) sym) k
  | .callInd as bs fp args binders k => do
    let b1 := pushTyList (pushTyList (pushNat buf 7) as) bs
    let b2 ← pushArg c b1 i64 fp
    let b3 ← pushArgs c b2 as args
    encodeLinearSteps (c.pushVars binders) b3 k
  | term => pure (c, buf, term)

mutual
private def lExprDepth : LExpr → Nat
  | .let_ _ _ k | .load _ _ _ k | .store _ _ _ k | .call _ _ _ _ _ k
  | .callTable _ _ _ _ _ _ k | .roAddr _ _ k | .fnAddr _ _ k | .callInd _ _ _ _ _ k =>
    lExprDepth k
  | .jnz _ t e => Nat.max (lExprDepth t) (lExprDepth e) + 1
  | .group bs k => Nat.max (lBlocksDepth bs) (lExprDepth k) + 1
  | .stackalloc _ _ _ _ _ b k => Nat.max (lExprDepth b) (lExprDepth k) + 1
  | _ => 1

private def lBlocksDepth : List (Nat × List LVar × LExpr) → Nat
  | [] => 0
  | (_, _, b) :: rest => Nat.max (lExprDepth b) (lBlocksDepth rest)
end

private def encodeBlocksGo (c' : UntrustedEncCtx) (rs : List Ty)
    (enc : UntrustedEncCtx → List Ty → String → LExpr → Except String (Nat × String))
    (curBuf : String) (maxSub : Nat) :
    List (Nat × List LVar × LExpr) → Except String (Nat × String)
  | [] => pure (maxSub, curBuf)
  | (_, ps, body) :: rest => do
    let (fb, bNext) ← enc (c'.pushVars ps) rs curBuf body
    encodeBlocksGo c' rs enc bNext (Nat.max maxSub fb) rest

private def encodeBlockGo (c : UntrustedEncCtx) (rs : List Ty) (buf : String) (e : LExpr) :
    Nat → Except String (Nat × String)
  | 0 => throw "numoptUntrustedEnc: depth limit exceeded"
  | fuel + 1 => do
    let nSteps := countLinearSteps 0 e
    let (cTerm, buf1, term) ← encodeLinearSteps c (pushNat buf nSteps) e
    match term with
    | .ret rs' args =>
      if rs' != rs then throw "numoptUntrustedEnc: return sig mismatch"
      let buf2 ← pushArgs cTerm (pushNat buf1 0) rs args
      pure (1, buf2)
    | .jump lid ts args =>
      let some (lvl, ts') := cTerm.lbls.get? lid
        | throw s!"numoptUntrustedEnc: unbound label {lid}"
      if ts' != ts then throw s!"numoptUntrustedEnc: label {lid} sig mismatch"
      let b2 := pushNat (pushTyList (pushNat buf1 1) ts) (cTerm.ldepth - 1 - lvl)
      let b3 ← pushArgs cTerm b2 ts args
      pure (1, b3)
    | .exit f as args =>
      let b2 := pushTyList (pushSym (pushNat buf1 2) f) as
      let b3 ← pushArgs cTerm b2 as args
      pure (1, b3)
    | .hlt => pure (1, pushNat buf1 3)
    | .jnz cond tBranch eBranch =>
      let b2 ← pushArg cTerm (pushNat buf1 4) .bool cond
      let (ft, b3) ← encodeBlockGo cTerm rs b2 tBranch fuel
      let (fe, b4) ← encodeBlockGo cTerm rs b3 eBranch fuel
      pure (Nat.max ft fe + 1, b4)
    | .group blocks k =>
      let c' := cTerm.pushBlockLbls blocks
      let b2 := blocks.foldl
        (fun acc (_, ps, _) => pushTyList acc (ps.map (·.ty)))
        (pushNat (pushNat buf1 5) blocks.length)
      let (maxSub, curBuf) ← encodeBlocksGo c' rs
        (fun c0 rs0 b0 e0 => encodeBlockGo c0 rs0 b0 e0 fuel) b2 0 blocks
      let (fk, bEnd) ← encodeBlockGo c' rs curBuf k fuel
      pure (Nat.max maxSub fk + 1, bEnd)
    | .stackalloc size align ptr doneLbl outs body k =>
      if ptr.ty != i64 then
        throw s!"numoptUntrustedEnc: stackalloc ptr {ptr.id} must be i64"
      let ts := outs.map (·.ty)
      let b2 := pushTyList (pushNat (pushNat (pushNat buf1 6) size) align) ts
      let cBody := ({ (cTerm.pushVar ptr) with ldepth := 0, lbls := {} }).pushLbl doneLbl ts
      let (fb, b3) ← encodeBlockGo cBody rs b2 body fuel
      let (fk, b4) ← encodeBlockGo (cTerm.pushVars outs) rs b3 k fuel
      pure (Nat.max fb fk + 1, b4)
    | _ => throw "numoptUntrustedEnc: unexpected non-terminator"

private def encodeUntrustedLFn (lfn : LFn) : Except String String := do
  let c0 := ({} : UntrustedEncCtx).pushVars lfn.params
  let (fuel, bodyBuf) ← encodeBlockGo c0 lfn.rs "" lfn.body (lExprDepth lfn.body + 1)
  let asTys := lfn.params.map (·.ty)
  let hdr := pushNat (pushTyList (pushTyList (pushSym "" lfn.name) asTys) lfn.rs) fuel
  pure (hdr ++ bodyBuf)

private def encodeUntrustedFns : List LFn → List Lean.Expr → Except String (List Lean.Expr)
  | [], accRev => pure accRev.reverse
  | lfn :: rest, accRev => do
    let blob ← encodeUntrustedLFn lfn
    encodeUntrustedFns rest (mkStrLit blob :: accRev)

end UntrustedEnc

public section

/-- Decode a list of compact ASCII-64 untrusted Stage-1 function blobs into `List Fn` (`<= std3`).
Not `@[expose]` so callers keep zero decoder terms in their public `.olean`. -/
def numoptDecodeFns (blobs : List String) : List Fn :=
  decodeFnsLoop blobs []

theorem numopt_wf_of_reify {as rs : List Ty} {f : Func as rs}
    (h : f = fun V L xs => denote V L (toTFlat (f K KL (Tup.levels as 0)) as.length 0)
      (pushTup xs []) []) : Func.Wf f :=
  c0_wf_of_reify h

meta section
open Lean Elab Command

/-- Canonical include search directories for dual-compiled NumOpt C0++/C++17 headers. -/
def numoptIncludeDirs : List System.FilePath :=
  [ "LeanQbe/T/Examples/NumOpt/Interval"
  , "LeanQbe/T/Examples/NumOpt/Src/c0"
  , "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0"
  ]

/-- Resolve a direct path or search `numoptIncludeDirs` for a NumOpt C0 header file. -/
def resolveNumoptHeaderPath (spec : String) : IO System.FilePath := do
  for root in ([".", "..", "../.."] : List System.FilePath) do
    let direct := if root == "." then (spec : System.FilePath) else root / spec
    if ← direct.pathExists then
      return direct
    for dir in numoptIncludeDirs do
      let cand := if root == "." then dir / spec else root / dir / spec
      if ← cand.pathExists then
        return cand
  throw <| IO.userError s!"NumOpt.Src.HeaderElab: header not found: {spec}"

/-- Register an on-disk C0 header file under `hdrName` in `c0HeaderExt`. -/
scoped elab "numopt_c0_header_file! " hdrName:str path:str : command => do
  let resolved ← resolveNumoptHeaderPath path.getString
  let content ← IO.FS.readFile resolved
  modifyEnv fun env => c0HeaderExt.addEntry env (hdrName.getString, content)

/-- Register an on-disk C0 header file in the transient per-module untrusted header map
(`0` `.olean` bytes persisted; consumed by `numopt_c0_untrusted_file!`). -/
scoped elab "numopt_c0_untrusted_header_file! " hdrName:str path:str : command => do
  let resolved ← resolveNumoptHeaderPath path.getString
  let content ← IO.FS.readFile resolved
  modifyEnv fun env =>
    numoptUntrustedHdrExt.modifyState env (·.insert hdrName.getString content)

/-- Elaborate an on-disk C0 translation unit into `@[expose] public` functions, `fns`,
`<fn>_wf`, and `fns_wf` (`pruneInline := true`, `postlude := true`). -/
scoped elab "numopt_c0_file! " pfx:ident path:str : command => do
  let resolved ← resolveNumoptHeaderPath path.getString
  let content ← IO.FS.readFile resolved
  elabProjectC0 pfx.getId content (postlude := true) (tag := "numopt_src_postlude!")
    (wfOfReifyName := ``numopt_wf_of_reify) (pruneInline := true)

/-- Elaborate an on-disk untrusted Stage-1 C0 translation unit into a compact private
`fns : List Fn` decoded at runtime from ASCII-64 `TFlat` blobs (no PHOAS lambda terms,
no `<fn>_wf`/`fns_wf` proofs, `pruneInline := true`, `<= std3`). -/
scoped elab "numopt_c0_untrusted_file! " path:str : command => do
  let resolved ← resolveNumoptHeaderPath path.getString
  let content ← IO.FS.readFile resolved
  let env ← getEnv
  let hdrs0 := getC0Headers env
  let hdrs := (numoptUntrustedHdrExt.getState env).fold (fun m k v => m.insert k v) hdrs0
  let tu ← match parseC0 content hdrs with
    | .ok tu => pure tu
    | .error err => throwError "numopt_c0_untrusted_file!: {err}"
  let lmod ← elabC0LModPrelude tu (exits := []) (forceExpose := false)
    (pruneInline := true) (flattenElseIf := false) (balancedSwitch := true)
    (cyclic := false) (rodataTables := false)
  if !lmod.rodata.isEmpty then
    throwError "numopt_c0_untrusted_file!: expected rodata-free module"
  let blobExprs ← match encodeUntrustedFns lmod.fns [] with
    | .ok es => pure es
    | .error err => throwError "numopt_c0_untrusted_file!: {err}"
  let strTy := Lean.mkConst ``String
  let listBlobE := blobExprs.foldr
    (fun s acc => mkApp3 (Lean.mkConst ``List.cons [.zero]) strTy s acc)
    (mkApp (Lean.mkConst ``List.nil [.zero]) strTy)
  let fnType := Lean.mkConst ``LeanQbe.T.Fn
  let fnsTy := mkApp (Lean.mkConst ``List [.one]) fnType
  let fnsVal := mkApp (Lean.mkConst ``numoptDecodeFns) listBlobE
  let ns ← getCurrNamespace
  let fnsName := mkPrivateName (← getEnv) (ns ++ `fns)
  liftCoreM <| addExposedDecl fnsName fnsTy fnsVal (forceExpose := false)
    (pruneLcnf := some true)

end

end

end LeanQbe.T.Examples.NumOpt.Src
