/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.StepImport

/-!
# Arch-Free `Spec.XFree` Contracts for ISO 10303-21 STEP Importer (`BRep/Spec/StepImport.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `35` pure-GPR dual-arch
(`Amd64` + `Arm64`) functions in `BRep/Src/StepImport.lean`:
* Strict memory safety: read-only input buffer `StepImpBufAt bufPtr raw`, mutable `u32` entity
  table `array (t := i32) entsPtr ws` (`ws.length = 4 * capEnts`), read-only index handle
  `StepImpIdxRoAt`, and caller-supplied mutable scene buffers `StepImpSceneOutAt` with explicit
  capacities (`BREP_OK = 1`, `BREP_ERR_CAPACITY = 5`, `STEPIMP_ERR_SYNTAX = 6`).
* 100% Tier-1 full functional contracts binding every function's return value and memory writes
  directly to the pure mathematical models in `BRep/Ref/StepImport.lean`.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Low-Level Cell & Struct Heap Predicates -/

/-- Single 32-bit cell at `p` holding `v`. -/
@[expose] public def stepImpCell32 (p : BitVec 64) (v : BitVec 32) (m : Mem 64) : Prop :=
  cell (t := i32) p v m

/-- Uninitialized 64-bit cell at `p`. -/
@[expose] public def stepImpSlot64 (p : BitVec 64) (m : Mem 64) : Prop :=
  ∃ v : BitVec 64, cell64 p v m

/-- Uninitialized `n`-byte region starting at `p`. -/
@[expose] public def stepImpRawRegion (p : BitVec 64) (n : Nat) (m : Mem 64) : Prop :=
  region p n m

/-- Read-only byte buffer `buf[0..raw.length)` matching `loadVal m i8`. -/
@[expose] public def StepImpBufAt (bufPtr : BitVec 64) (raw : List UInt8) (m : Mem 64) : Prop :=
  raw.length ≤ stepImpMaxLen ∧
  ∀ (i : Nat) (hi : i < raw.length),
    loadVal m i8 (bufPtr + BitVec.ofNat 64 i) = some (raw[i]'hi).toBitVec

/-- Read-only entity table `ents[0..ents.length)` (16 B per `BrepStepImpEnt`, 4 `u32` fields). -/
@[expose] public def StepImpEntsRoAt (entsPtr : BitVec 64) (ents : List StepImpEntModel)
    (m : Mem 64) : Prop :=
  ents.length ≤ stepImpMaxEnts ∧
  ∀ (i : Nat) (hi : i < ents.length),
    let e := ents[i]'hi
    let base := entsPtr + BitVec.ofNat 64 (16 * i)
    e.entityId < 2 ^ 32 ∧ e.kind < 2 ^ 32 ∧ e.payloadOff < 2 ^ 32 ∧ e.payloadLen < 2 ^ 32 ∧
    loadVal m i32 base = some (BitVec.ofNat 32 e.entityId) ∧
    loadVal m i32 (base + 4#64) = some (BitVec.ofNat 32 e.kind) ∧
    loadVal m i32 (base + 8#64) = some (BitVec.ofNat 32 e.payloadOff) ∧
    loadVal m i32 (base + 12#64) = some (BitVec.ofNat 32 e.payloadLen)

/-- Read-only 32-byte `BrepStepImpIdx` handle + backing `buf` and `ents`. -/
@[expose] public def StepImpIdxRoAt (idxPtr bufPtr entsPtr : BitVec 64)
    (raw : List UInt8) (ents : List StepImpEntModel) (m : Mem 64) : Prop :=
  idxPtr ≠ 0#64 ∧ bufPtr ≠ 0#64 ∧ entsPtr ≠ 0#64 ∧
  raw.length ≤ stepImpMaxLen ∧ ents.length ≤ stepImpMaxEnts ∧
  loadVal m i64 idxPtr = some bufPtr ∧
  loadVal m i64 (idxPtr + 8#64) = some (BitVec.ofNat 64 raw.length) ∧
  loadVal m i64 (idxPtr + 16#64) = some entsPtr ∧
  loadVal m i64 (idxPtr + 24#64) = some (BitVec.ofNat 64 ents.length) ∧
  StepImpBufAt bufPtr raw m ∧ StepImpEntsRoAt entsPtr ents m ∧
  (∀ (i : Nat) (hi : i < ents.length),
    (ents[i]'hi).payloadOff + (ents[i]'hi).payloadLen ≤ raw.length)

/-- Decode `n` `StepImpEntModel` records from a flat `4 * cap` `BitVec 32` array. -/
@[expose] public def stepImpEntsOfWords (ws : List (BitVec 32)) (n : Nat) :
    List StepImpEntModel :=
  (List.range n).map fun i =>
    { entityId := (ws.getD (4 * i) 0#32).toNat,
      kind := (ws.getD (4 * i + 1) 0#32).toNat,
      payloadOff := (ws.getD (4 * i + 2) 0#32).toNat,
      payloadLen := (ws.getD (4 * i + 3) 0#32).toNat }

/-- Mutable 24-byte `BrepStepImpVec3` at `p`. -/
@[expose] public def StepImpVec3At (p : BitVec 64) (v : StepImpVec3Model) (m : Mem 64) : Prop :=
  (cell64 p (BitVec.ofInt 64 v.xS6) ⋆
   cell64 (p + 8#64) (BitVec.ofInt 64 v.yS6) ⋆
   cell64 (p + 16#64) (BitVec.ofInt 64 v.zS6)) m

/-- Mutable 72-byte `BrepStepImpAx2` at `p`. -/
@[expose] public def StepImpAx2At (p : BitVec 64) (ax : StepImpAx2Model) (m : Mem 64) : Prop :=
  (StepImpVec3At p ax.orig ⋆
   StepImpVec3At (p + 24#64) ax.ax ⋆
   StepImpVec3At (p + 48#64) ax.refDir) m

/-- Mutable 104-byte `BrepStepImpSurf` at `p`. -/
@[expose] public def StepImpSurfAt (p : BitVec 64) (s : StepImpSurfModel) (m : Mem 64) : Prop :=
  (stepImpCell32 p (BitVec.ofNat 32 s.kind) ⋆
   stepImpCell32 (p + 4#64) (BitVec.ofNat 32 s.auxU) ⋆
   stepImpCell32 (p + 8#64) (BitVec.ofNat 32 s.auxV) ⋆
   stepImpCell32 (p + 12#64) 0#32 ⋆
   StepImpAx2At (p + 16#64) s.ax2 ⋆
   cell64 (p + 88#64) (BitVec.ofInt 64 s.r1S6) ⋆
   cell64 (p + 96#64) (BitVec.ofInt 64 s.r2S6)) m

/-- Mutable 160-byte `BrepStepImpEdge` at `p`. -/
@[expose] public def StepImpEdgeAt (p : BitVec 64) (ed : StepImpEdgeModel) (m : Mem 64) : Prop :=
  (stepImpCell32 p (BitVec.ofNat 32 ed.entityId) ⋆
   stepImpCell32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
   stepImpCell32 (p + 8#64) (BitVec.ofNat 32 ed.sameSense) ⋆
   stepImpCell32 (p + 12#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
   StepImpVec3At (p + 16#64) ed.v0 ⋆
   StepImpVec3At (p + 40#64) ed.v1 ⋆
   StepImpAx2At (p + 64#64) ed.ax2 ⋆
   cell64 (p + 136#64) (BitVec.ofInt 64 ed.r1S6) ⋆
   cell64 (p + 144#64) (BitVec.ofInt 64 ed.r2S6) ⋆
   stepImpCell32 (p + 152#64) (BitVec.ofNat 32 ed.v0Id) ⋆
   stepImpCell32 (p + 156#64) (BitVec.ofNat 32 ed.v1Id)) m

/-- Mutable 32-byte `BrepStepImpVert` at `p`. -/
@[expose] public def StepImpVertAt (p : BitVec 64) (v : StepImpVertModel) (m : Mem 64) : Prop :=
  (stepImpCell32 p (BitVec.ofNat 32 v.entityId) ⋆
   stepImpCell32 (p + 4#64) (BitVec.ofNat 32 v.cpId) ⋆
   StepImpVec3At (p + 8#64) v.pt) m

/-- Mutable 128-byte `BrepStepImpFace` at `p`. -/
@[expose] public def StepImpFaceAt (p : BitVec 64) (f : StepImpFaceModel) (m : Mem 64) : Prop :=
  (stepImpCell32 p (BitVec.ofNat 32 f.entityId) ⋆
   stepImpCell32 (p + 4#64) (BitVec.ofNat 32 f.shellIdx) ⋆
   stepImpCell32 (p + 8#64) (BitVec.ofNat 32 f.sameSense) ⋆
   stepImpCell32 (p + 12#64) (BitVec.ofNat 32 f.nBounds) ⋆
   stepImpCell32 (p + 16#64) (BitVec.ofNat 32 f.nEdges) ⋆
   stepImpCell32 (p + 20#64) (BitVec.ofNat 32 f.edgeStart) ⋆
   StepImpSurfAt (p + 24#64) f.surf) m

/-- Mutable 24-byte `BrepStepImpShell` at `p`. -/
@[expose] public def StepImpShellAt (p : BitVec 64) (sh : StepImpShellModel) (m : Mem 64) : Prop :=
  (stepImpCell32 p (BitVec.ofNat 32 sh.entityId) ⋆
   stepImpCell32 (p + 4#64) (BitVec.ofNat 32 sh.solidIdx) ⋆
   stepImpCell32 (p + 8#64) (BitVec.ofNat 32 sh.isVoid) ⋆
   stepImpCell32 (p + 12#64) (BitVec.ofNat 32 sh.orient) ⋆
   stepImpCell32 (p + 16#64) (BitVec.ofNat 32 sh.faceStart) ⋆
   stepImpCell32 (p + 20#64) (BitVec.ofNat 32 sh.faceCnt)) m

/-- Mutable 16-byte `BrepStepImpSolid` at `p`. -/
@[expose] public def StepImpSolidAt (p : BitVec 64) (sol : StepImpSolidModel)
    (m : Mem 64) : Prop :=
  (stepImpCell32 p (BitVec.ofNat 32 sol.entityId) ⋆
   stepImpCell32 (p + 4#64) (BitVec.ofNat 32 sol.isVoids) ⋆
   stepImpCell32 (p + 8#64) (BitVec.ofNat 32 sol.shellStart) ⋆
   stepImpCell32 (p + 12#64) (BitVec.ofNat 32 sol.shellCnt)) m

/-- Mutable 160-byte `BrepStepImpXform` at `p`. -/
@[expose] public def StepImpXformAt (p : BitVec 64) (xf : StepImpXformModel) (m : Mem 64) : Prop :=
  (stepImpCell32 p (BitVec.ofNat 32 xf.entityId) ⋆
   stepImpCell32 (p + 4#64) (BitVec.ofNat 32 xf.fromId) ⋆
   stepImpCell32 (p + 8#64) (BitVec.ofNat 32 xf.toId) ⋆
   stepImpCell32 (p + 12#64) 0#32 ⋆
   StepImpAx2At (p + 16#64) xf.fromAx2 ⋆
   StepImpAx2At (p + 88#64) xf.toAx2) m

/-- Contiguous list of `xs` elements laid out with stride `stride` starting at `base`. -/
@[expose] public def StepImpRecList {α : Type} (stride : Nat)
    (P : BitVec 64 → α → Mem 64 → Prop) (base : BitVec 64) : List α → Mem 64 → Prop
  | [], m => emp m
  | x :: xs, m => (P base x ⋆ StepImpRecList stride P (base + BitVec.ofNat 64 stride) xs) m

/-- Caller-supplied buffer of `cap` `stride`-byte slots with `xs.length ≤ cap` populated prefix
and `(cap - xs.length) * stride` writable tail bytes. -/
@[expose] public def StepImpRecArray {α : Type} (stride : Nat)
    (P : BitVec 64 → α → Mem 64 → Prop) (base : BitVec 64) (xs : List α) (cap : Nat)
    (m : Mem 64) : Prop :=
  xs.length ≤ cap ∧ cap ≤ stepImpMaxOut ∧ (cap > 0 → base ≠ 0#64) ∧
  base.toNat + cap * stride < 2 ^ 64 ∧
  (StepImpRecList stride P base xs ⋆
   region (base + BitVec.ofNat 64 (xs.length * stride)) ((cap - xs.length) * stride)) m

/-- Output array base pointers for `BrepStepImpSceneOut`. -/
public structure StepImpScenePtrs where
  vertsPtr : BitVec 64
  edgesPtr : BitVec 64
  facesPtr : BitVec 64
  shellsPtr : BitVec 64
  solidsPtr : BitVec 64
  xformsPtr : BitVec 64
  deriving Inhabited

/-- Mutable 144-byte `BrepStepImpSceneOut` descriptor + all 6 caller output buffers. -/
@[expose] public def StepImpSceneOutAt (outPtr : BitVec 64) (ptrs : StepImpScenePtrs)
    (caps : StepImpSceneCaps) (st : StepImpSceneOutModel) (m : Mem 64) : Prop :=
  outPtr ≠ 0#64 ∧
  (cell64 outPtr ptrs.vertsPtr ⋆
   cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
   cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
   cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
   cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
   cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
   cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
   cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
   cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
   cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
   cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
   cell64 (outPtr + 88#64) (BitVec.ofNat 64 st.shells.length) ⋆
   cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
   cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
   cell64 (outPtr + 112#64) (BitVec.ofNat 64 st.solids.length) ⋆
   cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
   cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
   cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
   StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr st.verts caps.capVerts ⋆
   StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st.edges caps.capEdges ⋆
   StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr st.faces caps.capFaces ⋆
   StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr st.shells caps.capShells ⋆
   StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr st.solids caps.capSolids ⋆
   StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st.xforms caps.capXforms) m

/-- Raw 144-byte `BrepStepImpSceneOut` descriptor + raw regions (before `extract_scene` zeros
counts or on partial error return). -/
@[expose] public def StepImpSceneOutRaw (outPtr : BitVec 64) (ptrs : StepImpScenePtrs)
    (caps : StepImpSceneCaps) (m : Mem 64) : Prop :=
  outPtr ≠ 0#64 ∧ stepImpCapsValid caps ∧
  (caps.capVerts > 0 → ptrs.vertsPtr ≠ 0#64) ∧
  (caps.capEdges > 0 → ptrs.edgesPtr ≠ 0#64) ∧
  (caps.capFaces > 0 → ptrs.facesPtr ≠ 0#64) ∧
  (caps.capShells > 0 → ptrs.shellsPtr ≠ 0#64) ∧
  (caps.capSolids > 0 → ptrs.solidsPtr ≠ 0#64) ∧
  (caps.capXforms > 0 → ptrs.xformsPtr ≠ 0#64) ∧
  ptrs.vertsPtr.toNat + caps.capVerts * 32 < 2 ^ 64 ∧
  ptrs.edgesPtr.toNat + caps.capEdges * 160 < 2 ^ 64 ∧
  ptrs.facesPtr.toNat + caps.capFaces * 128 < 2 ^ 64 ∧
  ptrs.shellsPtr.toNat + caps.capShells * 24 < 2 ^ 64 ∧
  ptrs.solidsPtr.toNat + caps.capSolids * 16 < 2 ^ 64 ∧
  ptrs.xformsPtr.toNat + caps.capXforms * 160 < 2 ^ 64 ∧
  (cell64 outPtr ptrs.vertsPtr ⋆
   cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
   stepImpSlot64 (outPtr + 16#64) ⋆
   cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
   cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
   stepImpSlot64 (outPtr + 40#64) ⋆
   cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
   cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
   stepImpSlot64 (outPtr + 64#64) ⋆
   cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
   cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
   stepImpSlot64 (outPtr + 88#64) ⋆
   cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
   cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
   stepImpSlot64 (outPtr + 112#64) ⋆
   cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
   cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
   stepImpSlot64 (outPtr + 136#64) ⋆
   region ptrs.vertsPtr (caps.capVerts * 32) ⋆
   region ptrs.edgesPtr (caps.capEdges * 160) ⋆
   region ptrs.facesPtr (caps.capFaces * 128) ⋆
   region ptrs.shellsPtr (caps.capShells * 24) ⋆
   region ptrs.solidsPtr (caps.capSolids * 16) ⋆
   region ptrs.xformsPtr (caps.capXforms * 160)) m

/-- Encode `Option Nat` offset result into `BitVec 64` (`none → stepImpErr`). -/
@[expose] public def stepImpOptOffBv : Option Nat → BitVec 64
  | none => stepImpErr
  | some p => BitVec.ofNat 64 p

/-- Encode `Option (Nat × Nat)` `(id, endPos)` into packed `(endPos << 32) | id`, or `0#64`. -/
@[expose] public def stepImpOptRefBv : Option (Nat × Nat) → BitVec 64
  | none => 0#64
  | some (id, en) => (BitVec.ofNat 64 en <<< (32 : Nat)) ||| BitVec.ofNat 64 id

/-- Encode `Option (Nat × Nat)` `(b, endPos)` into `(endPos << 2) | (if b=1 then 3 else 1)`. -/
@[expose] public def stepImpOptBoolBv : Option (Nat × Nat) → BitVec 64
  | none => 0#64
  | some (b, en) =>
    (BitVec.ofNat 64 en <<< (2 : Nat)) ||| (if b = 1 then 3#64 else 1#64)

/-! ## 2. Tier A Contracts (1..10) -/

/-- 1. `brep_stepimp_skip_ws(buf, len, pos)` -/
@[expose] public def brepStepimpSkipWsSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, ()) m Q _ =>
    ∃ (raw : List UInt8),
      lenBv.toNat = raw.length ∧ StepImpBufAt bufPtr raw m ∧
      (posBv = stepImpErr ∨ posBv.toNat ≤ raw.length) ∧
      Q (if posBv = stepImpErr then stepImpErr else stepImpOptOffBv (stepImpSkipWs raw posBv.toNat),
         ()) m

/-- 2. `brep_stepimp_skip_str(buf, len, pos)` -/
@[expose] public def brepStepimpSkipStrSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, ()) m Q _ =>
    ∃ (raw : List UInt8),
      lenBv.toNat = raw.length ∧ StepImpBufAt bufPtr raw m ∧
      Q (stepImpOptOffBv (stepImpSkipStr raw posBv.toNat), ()) m

/-- 3. `brep_stepimp_skip_parens(buf, len, pos)` -/
@[expose] public def brepStepimpSkipParensSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, ()) m Q _ =>
    ∃ (raw : List UInt8),
      lenBv.toNat = raw.length ∧ StepImpBufAt bufPtr raw m ∧
      Q (stepImpOptOffBv (stepImpSkipParens raw posBv.toNat), ()) m

/-- 4. `brep_stepimp_match_chunk(buf, len, pos, packed, n)` -/
@[expose] public def brepStepimpMatchChunkSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, packedBv, nBv, ()) m Q _ =>
    ∃ (raw : List UInt8),
      lenBv.toNat = raw.length ∧ StepImpBufAt bufPtr raw m ∧
      Q (if posBv = stepImpErr then stepImpErr
         else stepImpOptOffBv (stepImpMatchChunk raw posBv.toNat packedBv.toNat nBv.toNat),
         ()) m

/-- 5. `brep_stepimp_u64_end(buf, len, pos)` -/
@[expose] public def brepStepimpU64EndSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, ()) m Q _ =>
    ∃ (raw : List UInt8),
      lenBv.toNat = raw.length ∧ StepImpBufAt bufPtr raw m ∧
      Q (stepImpOptOffBv (stepImpU64End raw posBv.toNat), ()) m

/-- 6. `brep_stepimp_u64_val(buf, st, en)` -/
@[expose] public def brepStepimpU64ValSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, stBv, enBv, ()) m Q _ =>
    ∃ (raw : List UInt8),
      StepImpBufAt bufPtr raw m ∧ stBv.toNat ≤ enBv.toNat ∧ enBv.toNat ≤ raw.length ∧
      enBv.toNat - stBv.toNat ≤ 18 ∧
      (∀ j, stBv.toNat ≤ j → j < enBv.toNat → 48 ≤ stepImpByteAt raw j) ∧
      Q (BitVec.ofNat 64 (stepImpU64Val raw stBv.toNat enBv.toNat), ()) m

/-- Pure helper matching `brep_stepimp_scan_exp`. -/
@[expose] public def stepImpScanExpPure (raw : List UInt8) (pos : Nat) :
    Option (Nat × Int × Bool × Bool) :=
  if pos < raw.length && (stepImpByteAt raw pos == 69 || stepImpByteAt raw pos == 101) then
    let pe0 := pos + 1
    let (eneg, pe1) :=
      if pe0 < raw.length && stepImpByteAt raw pe0 == 45 then (true, pe0 + 1)
      else if pe0 < raw.length && stepImpByteAt raw pe0 == 43 then (false, pe0 + 1)
      else (false, pe0)
    let (pe2, ed, ev, huge) := stepImpScanExpFuel raw (raw.length - pe1) pe1 0 0 0 false
    if ed == 0 then none
    else some (pe2, if eneg then -(ev : Int) else (ev : Int), eneg, huge)
  else some (pos, 0, false, false)

/-- Pure helper matching `brep_stepimp_scale_s6`. -/
@[expose] public def stepImpScaleS6Pure (sig sigLen roundDg : Nat) (shift : Int) : Option Nat :=
  if shift > 0 then
    if sigLen == 18 || shift > 18 then none
    else stepImpMulPow10Checked sig shift.toNat
  else if shift == 0 then
    if roundDg ≥ 5 then
      if sig ≥ stepImpMaxS6 then none else some (sig + 1)
    else some sig
  else
    let k := (-shift).toNat
    if k ≥ 19 then some 0
    else
      let s := stepImpDivPow10 sig (k - 1)
      let q := s / 10
      let rem := s % 10
      some (if rem ≥ 5 then q + 1 else q)

/-- 7a. `brep_stepimp_scan_exp(buf, len, pos, out_eval)` -/
@[expose] public def brepStepimpScanExpSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, outPtr, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      lenBv.toNat = raw.length ∧ posBv.toNat ≤ raw.length ∧
      (stepImpSlot64 outPtr ⋆ R) m ∧
      (∀ mR, R mR → StepImpBufAt bufPtr raw mR) ∧
      match stepImpScanExpPure raw posBv.toNat with
      | none =>
        ∀ m', (stepImpSlot64 outPtr ⋆ R) m' → Q (stepImpErr, ()) m'
      | some (posEnd, eVal, eneg, huge) =>
        let packed : BitVec 64 :=
          (BitVec.ofNat 64 posEnd <<< (2 : Nat)) |||
          (if huge then 2#64 else 0#64) ||| (if eneg then 1#64 else 0#64)
        ∀ m', (cell64 outPtr (BitVec.ofInt 64 eVal) ⋆ R) m' → Q (packed, ()) m'

/-- 7b. `brep_stepimp_scale_s6(sig, sig_len, round_dg, shift)` -/
@[expose] public def brepStepimpScaleS6Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (sigBv, sigLenBv, rdgBv, shiftBv, ()) m Q _ =>
    sigLenBv.toNat ≤ 18 ∧ sigBv.toNat < 10 ^ sigLenBv.toNat ∧ rdgBv.toNat ≤ 9 ∧
    -(2 ^ 62 : Int) ≤ shiftBv.toInt ∧ shiftBv.toInt < 2 ^ 62 ∧
    Q (stepImpOptOffBv (stepImpScaleS6Pure sigBv.toNat sigLenBv.toNat rdgBv.toNat shiftBv.toInt),
       ()) m

/-- 7. `brep_stepimp_parse_fixed_s6_into(buf, len, pos, out_val)` -/
@[expose] public def brepStepimpParseFixedS6IntoSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, outPtr, ()) m Q _ =>
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      lenBv.toNat = raw.length ∧
      (stepImpSlot64 outPtr ⋆ R) m ∧
      (∀ mR, R mR → StepImpBufAt bufPtr raw mR) ∧
      match stepImpParseFixedS6Core raw posBv.toNat with
      | none =>
        ∀ m', (stepImpSlot64 outPtr ⋆ R) m' → Q (stepImpErr, ()) m'
      | some (v, en) =>
        ∀ m', (cell64 outPtr (BitVec.ofInt 64 v) ⋆ R) m' → Q (BitVec.ofNat 64 en, ()) m'

/-- 8. [EXPORT 1] `brep_stepimp_parse_fixed_s6(buf, len, pos, out_val, out_end)` -/
@[expose] public def brepStepimpParseFixedS6Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, outValPtr, outEndPtr, ()) m Q _ =>
    (bufPtr = 0#64 ∨ outValPtr = 0#64 ∨ outEndPtr = 0#64 ∨
      lenBv.toNat > stepImpMaxLen ∨ posBv.toNat ≥ lenBv.toNat) ∧
      Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m
    ∨
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      bufPtr ≠ 0#64 ∧ outValPtr ≠ 0#64 ∧ outEndPtr ≠ 0#64 ∧
      lenBv.toNat = raw.length ∧ raw.length ≤ stepImpMaxLen ∧ posBv.toNat < raw.length ∧
      (stepImpSlot64 outValPtr ⋆ stepImpSlot64 outEndPtr ⋆ R) m ∧
      (∀ mR, R mR → StepImpBufAt bufPtr raw mR) ∧
      match stepImpParseFixedS6Core raw posBv.toNat with
      | none =>
        ∀ m', (cell64 outValPtr 0#64 ⋆ cell64 outEndPtr posBv ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'
      | some (v, en) =>
        ∀ m', (cell64 outValPtr (BitVec.ofInt 64 v) ⋆
               cell64 outEndPtr (BitVec.ofNat 64 en) ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m'

/-- 9. `brep_stepimp_pack_kw(buf, st, kl, widx)` -/
@[expose] public def brepStepimpPackKwSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, stBv, klBv, widxBv, ()) m Q _ =>
    ∃ (raw : List UInt8),
      StepImpBufAt bufPtr raw m ∧ stBv.toNat + klBv.toNat ≤ raw.length ∧ widxBv.toNat ≤ 8 ∧
      Q (BitVec.ofNat 64 (stepImpPackKw raw stBv.toNat klBv.toNat widxBv.toNat), ()) m

/-- 10. `brep_stepimp_kw_end(buf, len, pos)` -/
@[expose] public def brepStepimpKwEndSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, ()) m Q _ =>
    ∃ (raw : List UInt8),
      lenBv.toNat = raw.length ∧ StepImpBufAt bufPtr raw m ∧
      Q (stepImpOptOffBv (stepImpKwEnd raw posBv.toNat), ()) m

/-! ## 3. Tier B Contracts (11..16) -/

/-- 11. `brep_stepimp_classify_geom_kw(buf, st, kl)` -/
@[expose] public def brepStepimpClassifyGeomKwSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, stBv, klBv, ()) m Q _ =>
    ∃ (raw : List UInt8),
      StepImpBufAt bufPtr raw m ∧ stBv.toNat + klBv.toNat ≤ raw.length ∧
      Q (BitVec.ofNat 64 (stepImpClassifyGeomKw raw stBv.toNat klBv.toNat), ()) m

/-- 12. `brep_stepimp_classify_kw(buf, st, kl)` -/
@[expose] public def brepStepimpClassifyKwSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, stBv, klBv, ()) m Q _ =>
    ∃ (raw : List UInt8),
      StepImpBufAt bufPtr raw m ∧ stBv.toNat + klBv.toNat ≤ raw.length ∧
      Q (BitVec.ofNat 64 (stepImpClassifyKw raw stBv.toNat klBv.toNat), ()) m

/-- 13. `brep_stepimp_classify_complex(buf, len, st, en)` -/
@[expose] public def brepStepimpClassifyComplexSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, stBv, enBv, ()) m Q _ =>
    ∃ (raw : List UInt8),
      lenBv.toNat = raw.length ∧ StepImpBufAt bufPtr raw m ∧
      stBv.toNat + 2 ≤ enBv.toNat ∧ enBv.toNat ≤ raw.length ∧
      Q (BitVec.ofNat 64 (stepImpClassifyComplex raw stBv.toNat enBv.toNat), ()) m

/-- 14. `brep_stepimp_check_framing(buf, len)` -/
@[expose] public def brepStepimpCheckFramingSpec : Spec [i64, i64] [i64] :=
  fun (bufPtr, lenBv, ()) m Q _ =>
    ∃ (raw : List UInt8),
      lenBv.toNat = raw.length ∧ StepImpBufAt bufPtr raw m ∧
      Q (stepImpOptOffBv (stepImpCheckFraming raw), ()) m

/-- 15. `brep_stepimp_find_entity(ents, n_ents, entity_id)` -/
@[expose] public def brepStepimpFindEntitySpec : Spec [i64, i64, i64] [i64] :=
  fun (entsPtr, nBv, eidBv, ()) m Q _ =>
    ∃ (ents : List StepImpEntModel),
      nBv.toNat = ents.length ∧ StepImpEntsRoAt entsPtr ents m ∧
      Q (stepImpOptOffBv (stepImpFindEntity ents eidBv.toNat), ()) m

/-- 16a. `brep_stepimp_insert_ent(ents, count, eid, kind, off_len)` -/
@[expose] public def brepStepimpInsertEntSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (entsPtr, cntBv, eidBv, kindBv, offLenBv, ()) m Q _ =>
    ∃ (ws : List (BitVec 32)) (cap : Nat) (R : Mem 64 → Prop),
      ws.length = 4 * cap ∧ cntBv.toNat < cap ∧ cap ≤ stepImpMaxEnts ∧
      eidBv.toNat < 2 ^ 32 ∧ kindBv.toNat < 2 ^ 32 ∧
      StepImpEntSorted (stepImpEntsOfWords ws cntBv.toNat) ∧
      (array (t := i32) entsPtr ws ⋆ R) m ∧
      let ent : StepImpEntModel :=
        { entityId := eidBv.toNat, kind := kindBv.toNat,
          payloadOff := (offLenBv &&& 0xFFFFFFFF#64).toNat,
          payloadLen := (offLenBv >>> 32#64).toNat }
      match stepImpInsertSorted (stepImpEntsOfWords ws cntBv.toNat) ent with
      | none =>
        ∀ ws' m', ws'.length = 4 * cap → (array (t := i32) entsPtr ws' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'
      | some acc' =>
        ∀ ws' m', ws'.length = 4 * cap → stepImpEntsOfWords ws' (cntBv.toNat + 1) = acc' →
          (array (t := i32) entsPtr ws' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m'

/-- 16. [EXPORT 2] `brep_stepimp_index_entities(buf, len, ents, cap_ents, out_count)` -/
@[expose] public def brepStepimpIndexEntitiesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, entsPtr, capBv, outCntPtr, ()) m Q _ =>
    (outCntPtr = 0#64 ∧ Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m)
    ∨
    (outCntPtr ≠ 0#64 ∧
      (bufPtr = 0#64 ∨ lenBv.toNat > stepImpMaxLen ∨ capBv.toNat > stepImpMaxEnts ∨
        (capBv.toNat > 0 ∧ entsPtr = 0#64)) ∧
      ∃ R, (stepImpSlot64 outCntPtr ⋆ R) m ∧
        ∀ m', (cell64 outCntPtr 0#64 ⋆ R) m' → Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m')
    ∨
    ∃ (raw : List UInt8) (ws : List (BitVec 32)) (R : Mem 64 → Prop),
      bufPtr ≠ 0#64 ∧ outCntPtr ≠ 0#64 ∧
      lenBv.toNat = raw.length ∧ raw.length ≤ stepImpMaxLen ∧
      capBv.toNat ≤ stepImpMaxEnts ∧ (capBv.toNat > 0 → entsPtr ≠ 0#64) ∧
      ws.length = 4 * capBv.toNat ∧
      (stepImpSlot64 outCntPtr ⋆ array (t := i32) entsPtr ws ⋆ R) m ∧
      (∀ mR, R mR → StepImpBufAt bufPtr raw mR) ∧
      match stepImpIndexEntitiesPure raw capBv.toNat with
      | .ok ents =>
        ∀ ws' m',
          ws'.length = 4 * capBv.toNat →
          stepImpEntsOfWords ws' ents.length = ents →
          (cell64 outCntPtr (BitVec.ofNat 64 ents.length) ⋆
           array (t := i32) entsPtr ws' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m'
      | .errCap =>
        ∀ ws' m',
          ws'.length = 4 * capBv.toNat →
          (cell64 outCntPtr 0#64 ⋆ array (t := i32) entsPtr ws' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrCapRc, ()) m'
      | .errSyntax =>
        ∀ ws' m',
          ws'.length = 4 * capBv.toNat →
          (cell64 outCntPtr 0#64 ⋆ array (t := i32) entsPtr ws' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'

/-! ## 4. Tier C Contracts (17..24) -/

/-- 17. `brep_stepimp_skip_open_name(buf, len, pos)` -/
@[expose] public def brepStepimpSkipOpenNameSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, ()) m Q _ =>
    ∃ (raw : List UInt8),
      lenBv.toNat = raw.length ∧ StepImpBufAt bufPtr raw m ∧
      (posBv = stepImpErr ∨ posBv.toNat ≤ raw.length) ∧
      Q (if posBv = stepImpErr then stepImpErr
         else stepImpOptOffBv (stepImpSkipOpenName raw posBv.toNat), ()) m

/-- 18. `brep_stepimp_parse_ref(buf, len, pos)` -/
@[expose] public def brepStepimpParseRefSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, ()) m Q _ =>
    ∃ (raw : List UInt8),
      lenBv.toNat = raw.length ∧ StepImpBufAt bufPtr raw m ∧
      (posBv = stepImpErr ∨ posBv.toNat ≤ raw.length) ∧
      Q (if posBv = stepImpErr then 0#64
         else stepImpOptRefBv (stepImpParseRef raw posBv.toNat), ()) m

/-- 19. `brep_stepimp_parse_bool(buf, len, pos)` -/
@[expose] public def brepStepimpParseBoolSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, posBv, ()) m Q _ =>
    ∃ (raw : List UInt8),
      lenBv.toNat = raw.length ∧ StepImpBufAt bufPtr raw m ∧
      (posBv = stepImpErr ∨ posBv.toNat ≤ raw.length) ∧
      Q (if posBv = stepImpErr then 0#64
         else stepImpOptBoolBv (stepImpParseBool raw posBv.toNat), ()) m

/-- 20. `brep_stepimp_find_complex_bspline(buf, len, st, en, is_surf)` -/
@[expose] public def brepStepimpFindComplexBSplineSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, stBv, enBv, isSurfBv, ()) m Q _ =>
    ∃ (raw : List UInt8),
      lenBv.toNat = raw.length ∧ StepImpBufAt bufPtr raw m ∧
      stBv.toNat + 2 ≤ enBv.toNat ∧ enBv.toNat ≤ raw.length ∧
      Q (stepImpOptOffBv (stepImpFindComplexBSpline raw stBv.toNat enBv.toNat (isSurfBv ≠ 0#64)),
         ()) m

/-- 21. [EXPORT 3] `brep_stepimp_parse_point3(buf, len, off, out)` -/
@[expose] public def brepStepimpParsePoint3Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, lenBv, offBv, outPtr, ()) m Q _ =>
    (bufPtr = 0#64 ∨ outPtr = 0#64 ∨ lenBv.toNat > stepImpMaxLen ∨ offBv.toNat ≥ lenBv.toNat) ∧
      Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m
    ∨
    ∃ (raw : List UInt8) (R : Mem 64 → Prop),
      bufPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      lenBv.toNat = raw.length ∧ raw.length ≤ stepImpMaxLen ∧ offBv.toNat < raw.length ∧
      (region outPtr 24 ⋆ R) m ∧
      (∀ mR, R mR → StepImpBufAt bufPtr raw mR) ∧
      match stepImpParsePoint3Pure raw offBv.toNat with
      | none =>
        ∀ m', (region outPtr 24 ⋆ R) m' → Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'
      | some v =>
        ∀ m', (StepImpVec3At outPtr v ⋆ R) m' → Q (BitVec.ofNat 64 stepImpOkRc, ()) m'

/-- 22. [EXPORT 4] `brep_stepimp_parse_ax2(idx, entity_id, out)` -/
@[expose] public def brepStepimpParseAx2Spec : Spec [i64, i64, i64] [i64] :=
  fun (idxPtr, eidBv, outPtr, ()) m Q _ =>
    ((idxPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m)
    ∨
    ∃ (bufPtr entsPtr : BitVec 64) (raw : List UInt8) (ents : List StepImpEntModel)
      (R : Mem 64 → Prop),
      outPtr ≠ 0#64 ∧ outPtr.toNat + 72 < 2 ^ 64 ∧
      (region outPtr 72 ⋆ R) m ∧
      (∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR) ∧
      match stepImpParseAx2Pure raw ents eidBv.toNat with
      | none =>
        ∀ m', (region outPtr 72 ⋆ R) m' → Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'
      | some ax =>
        ∀ m', (StepImpAx2At outPtr ax ⋆ R) m' → Q (BitVec.ofNat 64 stepImpOkRc, ()) m'

/-- 23. [EXPORT 5] `brep_stepimp_parse_surface(idx, entity_id, out)` -/
@[expose] public def brepStepimpParseSurfaceSpec : Spec [i64, i64, i64] [i64] :=
  fun (idxPtr, eidBv, outPtr, ()) m Q _ =>
    ((idxPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m)
    ∨
    ∃ (bufPtr entsPtr : BitVec 64) (raw : List UInt8) (ents : List StepImpEntModel)
      (R : Mem 64 → Prop),
      outPtr ≠ 0#64 ∧ outPtr.toNat + 104 < 2 ^ 64 ∧
      (region outPtr 104 ⋆ R) m ∧
      (∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR) ∧
      match stepImpParseSurfPure raw ents eidBv.toNat with
      | none =>
        ∀ m', (region outPtr 104 ⋆ R) m' → Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'
      | some surf =>
        ∀ m', (StepImpSurfAt outPtr surf ⋆ R) m' → Q (BitVec.ofNat 64 stepImpOkRc, ()) m'

/-- Pure helper matching `brep_stepimp_parse_edge_geom`. -/
@[expose] public def stepImpParseEdgeGeomPure (raw : List UInt8) (ents : List StepImpEntModel)
    (gEnt : StepImpEntModel) (ed0 : StepImpEdgeModel) : Option StepImpEdgeModel :=
  let gk := gEnt.kind
  if gk == stepImpKLine then do
    let lp0 ← stepImpSkipOpenName raw gEnt.payloadOff
    let (ptId, lp1) ← stepImpParseRef raw lp0
    let lp2 ← stepImpSkipWs raw lp1
    let lp3 ← stepImpMatchChunk raw lp2 44 1
    let (vecId, _) ← stepImpParseRef raw lp3
    let ptI ← stepImpFindEntity ents ptId
    let vecI ← stepImpFindEntity ents vecId
    let ptE := ents.getD ptI default
    let vecE := ents.getD vecI default
    if ptE.kind != stepImpKCartesianPoint || vecE.kind != stepImpKVector then none
    let orig ← stepImpParsePoint3Pure raw ptE.payloadOff
    let vp0 ← stepImpSkipOpenName raw vecE.payloadOff
    let (dirId, vp1) ← stepImpParseRef raw vp0
    let dirI ← stepImpFindEntity ents dirId
    let dirE := ents.getD dirI default
    if dirE.kind != stepImpKDirection then none
    let ax ← stepImpParsePoint3Pure raw dirE.payloadOff
    let vp2 ← stepImpSkipWs raw vp1
    let vp3 ← stepImpMatchChunk raw vp2 44 1
    let vp4 ← stepImpSkipWs raw vp3
    let (mag, _) ← stepImpParseFixedS6Core raw vp4
    some { ed0 with
           curveKind := gk,
           ax2 := { orig := orig, ax := ax, refDir := { xS6 := 0, yS6 := 0, zS6 := 0 } },
           r1S6 := mag }
  else if gk == stepImpKCircle || gk == stepImpKEllipse then do
    let cp0 ← stepImpSkipOpenName raw gEnt.payloadOff
    let (axId, cp1) ← stepImpParseRef raw cp0
    let ax2 ← stepImpParseAx2Pure raw ents axId
    let cp2 ← stepImpSkipWs raw cp1
    let cp3 ← stepImpMatchChunk raw cp2 44 1
    let cp4 ← stepImpSkipWs raw cp3
    let (r1, cp5) ← stepImpParseFixedS6Core raw cp4
    let cp6 ← stepImpSkipWs raw cp5
    if gk == stepImpKEllipse then
      let cp7 ← stepImpMatchChunk raw cp6 44 1
      let cp8 ← stepImpSkipWs raw cp7
      let (r2, cp9) ← stepImpParseFixedS6Core raw cp8
      let cp10 ← stepImpSkipWs raw cp9
      let _ ← stepImpMatchChunk raw cp10 41 1
      some { ed0 with curveKind := gk, ax2 := ax2, r1S6 := r1, r2S6 := r2 }
    else
      let _ ← stepImpMatchChunk raw cp6 41 1
      some { ed0 with curveKind := gk, ax2 := ax2, r1S6 := r1 }
  else if gk == stepImpKBSplineCurve then do
    let bp0 ←
      match stepImpSkipOpenName raw gEnt.payloadOff with
      | some p => some p
      | none =>
        if gEnt.payloadOff + gEnt.payloadLen ≤ raw.length && gEnt.payloadLen ≥ 2 then
          stepImpFindComplexBSpline raw gEnt.payloadOff (gEnt.payloadOff + gEnt.payloadLen) false
        else none
    let bp1 ← stepImpSkipWs raw bp0
    let dEn ← stepImpU64End raw bp1
    let deg := stepImpU64Val raw bp1 dEn
    some { ed0 with curveKind := gk, bsDeg := deg % 2 ^ 32 }
  else none

/-- 24a. `brep_stepimp_parse_edge_geom(idx, gi, out)` -/
@[expose] public def brepStepimpParseEdgeGeomSpec : Spec [i64, i64, i64] [i64] :=
  fun (idxPtr, giBv, outPtr, ()) m Q _ =>
    ∃ (bufPtr entsPtr : BitVec 64) (raw : List UInt8) (ents : List StepImpEntModel)
      (ed0 : StepImpEdgeModel) (R : Mem 64 → Prop),
      giBv.toNat < ents.length ∧ outPtr ≠ 0#64 ∧ outPtr.toNat + 160 < 2 ^ 64 ∧
      ed0.ax2 = stepImpZeroAx2 ∧ ed0.r1S6 = 0 ∧ ed0.r2S6 = 0 ∧ ed0.bsDeg = 0 ∧
      (StepImpEdgeAt outPtr ed0 ⋆ R) m ∧
      (∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR) ∧
      match stepImpParseEdgeGeomPure raw ents (ents.getD giBv.toNat default) ed0 with
      | none =>
        ∀ m', (region outPtr 160 ⋆ R) m' → Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'
      | some ed' =>
        ∀ m', (StepImpEdgeAt outPtr ed' ⋆ R) m' → Q (BitVec.ofNat 64 stepImpOkRc, ()) m'

/-- 24. [EXPORT 6] `brep_stepimp_parse_edge_curve(idx, entity_id, out)` -/
@[expose] public def brepStepimpParseEdgeCurveSpec : Spec [i64, i64, i64] [i64] :=
  fun (idxPtr, eidBv, outPtr, ()) m Q _ =>
    ((idxPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m)
    ∨
    ∃ (bufPtr entsPtr : BitVec 64) (raw : List UInt8) (ents : List StepImpEntModel)
      (R : Mem 64 → Prop),
      outPtr ≠ 0#64 ∧ outPtr.toNat + 160 < 2 ^ 64 ∧
      (region outPtr 160 ⋆ R) m ∧
      (∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR) ∧
      match stepImpParseEdgeCurvePure raw ents eidBv.toNat with
      | none =>
        ∀ m', (region outPtr 160 ⋆ R) m' → Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'
      | some ed =>
        ∀ m', (StepImpEdgeAt outPtr ed ⋆ R) m' → Q (BitVec.ofNat 64 stepImpOkRc, ()) m'

/-! ## 5. Tier D Contracts (25..27) -/

/-- Pure helper matching `brep_stepimp_extract_loop_edges`. -/
@[expose] public def stepImpExtractLoopEdgesPure (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) (lpE : StepImpEntModel) (st : StepImpSceneOutModel) :
    StepImpRes StepImpSceneOutModel :=
  match (stepImpSkipOpenName raw lpE.payloadOff >>= fun p => stepImpMatchChunk raw p 40 1) with
  | none => .errSyntax
  | some elP => stepImpExtractLoopEdgesFuel raw ents caps (raw.length - elP + 1) elP st

/-- 25a. `brep_stepimp_extract_loop_edges(idx, lp_i, out)` -/
@[expose] public def brepStepimpExtractLoopEdgesSpec : Spec [i64, i64, i64] [i64] :=
  fun (idxPtr, lpBv, outPtr, ()) m Q _ =>
    ∃ (bufPtr entsPtr edgesPtr : BitVec 64) (raw : List UInt8) (ents : List StepImpEntModel)
      (caps : StepImpSceneCaps) (st : StepImpSceneOutModel) (R : Mem 64 → Prop),
      lpBv.toNat < ents.length ∧
      (cell64 (outPtr + 24#64) edgesPtr ⋆
       cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
       cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
       StepImpRecArray 160 StepImpEdgeAt edgesPtr st.edges caps.capEdges ⋆ R) m ∧
      (∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR) ∧
      match stepImpExtractLoopEdgesPure raw ents caps (ents.getD lpBv.toNat default) st with
      | .ok st' =>
        ∀ m', (cell64 (outPtr + 24#64) edgesPtr ⋆
               cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
               cell64 (outPtr + 40#64) (BitVec.ofNat 64 st'.edges.length) ⋆
               StepImpRecArray 160 StepImpEdgeAt edgesPtr st'.edges caps.capEdges ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m'
      | .errCap =>
        ∀ m', (cell64 (outPtr + 24#64) edgesPtr ⋆
               cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
               stepImpSlot64 (outPtr + 40#64) ⋆
               region edgesPtr (caps.capEdges * 160) ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrCapRc, ()) m'
      | .errSyntax =>
        ∀ m', (cell64 (outPtr + 24#64) edgesPtr ⋆
               cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
               stepImpSlot64 (outPtr + 40#64) ⋆
               region edgesPtr (caps.capEdges * 160) ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'

/-- 25. `brep_stepimp_extract_face(idx, af_id, shell_idx, out)` -/
@[expose] public def brepStepimpExtractFaceSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (idxPtr, afBv, shBv, outPtr, ()) m Q _ =>
    ∃ (bufPtr entsPtr : BitVec 64) (raw : List UInt8) (ents : List StepImpEntModel)
      (ptrs : StepImpScenePtrs) (caps : StepImpSceneCaps) (st : StepImpSceneOutModel)
      (R : Mem 64 → Prop),
      (StepImpSceneOutAt outPtr ptrs caps st ⋆ R) m ∧
      (∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR) ∧
      match stepImpExtractFacePure raw ents caps afBv.toNat shBv.toNat st with
      | .ok st' =>
        ∀ m', (StepImpSceneOutAt outPtr ptrs caps st' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m'
      | .errCap =>
        ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrCapRc, ()) m'
      | .errSyntax =>
        ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'

/-- 26. `brep_stepimp_extract_shell(idx, cs_id, solid_idx, flags_vo, out)` -/
@[expose] public def brepStepimpExtractShellSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (idxPtr, csBv, solBv, fvoBv, outPtr, ()) m Q _ =>
    ∃ (bufPtr entsPtr : BitVec 64) (raw : List UInt8) (ents : List StepImpEntModel)
      (ptrs : StepImpScenePtrs) (caps : StepImpSceneCaps) (st : StepImpSceneOutModel)
      (R : Mem 64 → Prop),
      (StepImpSceneOutAt outPtr ptrs caps st ⋆ R) m ∧
      (∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR) ∧
      match stepImpExtractShellPure raw ents caps csBv.toNat solBv.toNat fvoBv.toNat st with
      | .ok st' =>
        ∀ m', (StepImpSceneOutAt outPtr ptrs caps st' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m'
      | .errCap =>
        ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrCapRc, ()) m'
      | .errSyntax =>
        ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'

/-- Pure helper matching `brep_stepimp_extract_vert`. -/
@[expose] public def stepImpExtractVertPure (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) (eid poff : Nat) (st : StepImpSceneOutModel) :
    StepImpRes StepImpSceneOutModel :=
  if st.verts.length ≥ caps.capVerts then .errCap
  else
    match (do
      let (cpId, _) ← stepImpSkipOpenName raw poff >>= stepImpParseRef raw
      let cpI ← stepImpFindEntity ents cpId
      let cpE := ents.getD cpI default
      if cpE.kind != stepImpKCartesianPoint then none
      let pt ← stepImpParsePoint3Pure raw cpE.payloadOff
      some ({ entityId := eid, cpId := cpId, pt := pt } : StepImpVertModel)) with
    | none => .errSyntax
    | some v => .ok { st with verts := st.verts ++ [v] }

/-- Pure helper matching `brep_stepimp_extract_solid`. -/
@[expose] public def stepImpExtractSolidPure (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) (eid k poff : Nat) (st : StepImpSceneOutModel) :
    StepImpRes StepImpSceneOutModel :=
  if st.solids.length ≥ caps.capSolids then .errCap
  else
    let nsol := st.solids.length
    let shStart := st.shells.length
    match (stepImpSkipOpenName raw poff >>= stepImpParseRef raw) with
    | none => .errSyntax
    | some (outerId, pAfterOuter) =>
      match stepImpExtractShellPure raw ents caps outerId nsol 1 st with
      | .errCap => .errCap
      | .errSyntax => .errSyntax
      | .ok st1 =>
        let st2Res : StepImpRes StepImpSceneOutModel :=
          if k == stepImpKBrepWithVoids then
            match (do
              let sp0 ← stepImpSkipWs raw pAfterOuter
              let sp1 ← stepImpMatchChunk raw sp0 44 1
              let sp2 ← stepImpSkipWs raw sp1
              stepImpMatchChunk raw sp2 40 1) with
            | none => .errSyntax
            | some sp3 => stepImpExtractVoidsFuel raw ents caps nsol (raw.length - sp3 + 1) sp3 st1
          else .ok st1
        match st2Res with
        | .errCap => .errCap
        | .errSyntax => .errSyntax
        | .ok st2 =>
          let sol : StepImpSolidModel :=
            { entityId := eid, isVoids := if k == stepImpKBrepWithVoids then 1 else 0,
              shellStart := shStart, shellCnt := st2.shells.length - shStart }
          .ok { st2 with solids := st2.solids ++ [sol] }

/-- Pure helper matching `brep_stepimp_extract_xform`. -/
@[expose] public def stepImpExtractXformPure (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) (eid poff : Nat) (st : StepImpSceneOutModel) :
    StepImpRes StepImpSceneOutModel :=
  if st.xforms.length ≥ caps.capXforms then .errCap
  else
    match (do
      let xp0 ← stepImpSkipOpenName raw poff
      let xp1 ← stepImpSkipStr raw xp0
      let xp2 ← stepImpSkipWs raw xp1
      let xp3 ← stepImpMatchChunk raw xp2 44 1
      let (fromId, xp4) ← stepImpParseRef raw xp3
      let xp5 ← stepImpSkipWs raw xp4
      let xp6 ← stepImpMatchChunk raw xp5 44 1
      let (toId, _) ← stepImpParseRef raw xp6
      let fromAx ← stepImpParseAx2Pure raw ents fromId
      let toAx ← stepImpParseAx2Pure raw ents toId
      some ({ entityId := eid, fromId := fromId, toId := toId,
              fromAx2 := fromAx, toAx2 := toAx } : StepImpXformModel)) with
    | none => .errSyntax
    | some xf => .ok { st with xforms := st.xforms ++ [xf] }

/-- 27a. `brep_stepimp_extract_vert(idx, eid, poff, out)` -/
@[expose] public def brepStepimpExtractVertSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (idxPtr, eidBv, poffBv, outPtr, ()) m Q _ =>
    ∃ (bufPtr entsPtr : BitVec 64) (raw : List UInt8) (ents : List StepImpEntModel)
      (ptrs : StepImpScenePtrs) (caps : StepImpSceneCaps) (st : StepImpSceneOutModel)
      (R : Mem 64 → Prop),
      poffBv.toNat ≤ raw.length ∧
      (StepImpSceneOutAt outPtr ptrs caps st ⋆ R) m ∧
      (∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR) ∧
      match stepImpExtractVertPure raw ents caps eidBv.toNat poffBv.toNat st with
      | .ok st' =>
        ∀ m', (StepImpSceneOutAt outPtr ptrs caps st' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m'
      | .errCap =>
        ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrCapRc, ()) m'
      | .errSyntax =>
        ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'

/-- 27b. `brep_stepimp_extract_solid(idx, eid, k, poff, out)` -/
@[expose] public def brepStepimpExtractSolidSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (idxPtr, eidBv, kBv, poffBv, outPtr, ()) m Q _ =>
    ∃ (bufPtr entsPtr : BitVec 64) (raw : List UInt8) (ents : List StepImpEntModel)
      (ptrs : StepImpScenePtrs) (caps : StepImpSceneCaps) (st : StepImpSceneOutModel)
      (R : Mem 64 → Prop),
      poffBv.toNat ≤ raw.length ∧
      (StepImpSceneOutAt outPtr ptrs caps st ⋆ R) m ∧
      (∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR) ∧
      match stepImpExtractSolidPure raw ents caps eidBv.toNat kBv.toNat poffBv.toNat st with
      | .ok st' =>
        ∀ m', (StepImpSceneOutAt outPtr ptrs caps st' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m'
      | .errCap =>
        ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrCapRc, ()) m'
      | .errSyntax =>
        ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'

/-- 27c. `brep_stepimp_extract_xform(idx, eid, poff, out)` -/
@[expose] public def brepStepimpExtractXformSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (idxPtr, eidBv, poffBv, outPtr, ()) m Q _ =>
    ∃ (bufPtr entsPtr : BitVec 64) (raw : List UInt8) (ents : List StepImpEntModel)
      (ptrs : StepImpScenePtrs) (caps : StepImpSceneCaps) (st : StepImpSceneOutModel)
      (R : Mem 64 → Prop),
      poffBv.toNat ≤ raw.length ∧
      (StepImpSceneOutAt outPtr ptrs caps st ⋆ R) m ∧
      (∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR) ∧
      match stepImpExtractXformPure raw ents caps eidBv.toNat poffBv.toNat st with
      | .ok st' =>
        ∀ m', (StepImpSceneOutAt outPtr ptrs caps st' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m'
      | .errCap =>
        ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrCapRc, ()) m'
      | .errSyntax =>
        ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'

/-- 27. [EXPORT 7] `brep_stepimp_extract_scene(idx, out)` -/
@[expose] public def brepStepimpExtractSceneSpec : Spec [i64, i64] [i64] :=
  fun (idxPtr, outPtr, ()) m Q _ =>
    ((idxPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m)
    ∨
    ∃ (bufPtr entsPtr : BitVec 64) (raw : List UInt8) (ents : List StepImpEntModel)
      (ptrs : StepImpScenePtrs) (caps : StepImpSceneCaps) (R : Mem 64 → Prop),
      (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m ∧
      (∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR) ∧
      match stepImpExtractScenePure raw ents caps with
      | .ok st' =>
        ∀ m', (StepImpSceneOutAt outPtr ptrs caps st' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m'
      | .errCap =>
        ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrCapRc, ()) m'
      | .errSyntax =>
        ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'

/-! ## 6. Canonical Spec Table Matching `brepStepImport_fns` (`35` Functions) -/

@[expose] public def brepStepImportSpecs : List SpecEntry :=
  [ ⟨"brep_stepimp_skip_ws", [i64, i64, i64], [i64], brepStepimpSkipWsSpec, false⟩,
    ⟨"brep_stepimp_skip_str", [i64, i64, i64], [i64], brepStepimpSkipStrSpec, false⟩,
    ⟨"brep_stepimp_skip_parens", [i64, i64, i64], [i64], brepStepimpSkipParensSpec, false⟩,
    ⟨"brep_stepimp_match_chunk", [i64, i64, i64, i64, i64], [i64],
      brepStepimpMatchChunkSpec, false⟩,
    ⟨"brep_stepimp_u64_end", [i64, i64, i64], [i64], brepStepimpU64EndSpec, false⟩,
    ⟨"brep_stepimp_u64_val", [i64, i64, i64], [i64], brepStepimpU64ValSpec, false⟩,
    ⟨"brep_stepimp_scan_exp", [i64, i64, i64, i64], [i64], brepStepimpScanExpSpec, false⟩,
    ⟨"brep_stepimp_scale_s6", [i64, i64, i64, i64], [i64], brepStepimpScaleS6Spec, false⟩,
    ⟨"brep_stepimp_parse_fixed_s6_into", [i64, i64, i64, i64], [i64],
      brepStepimpParseFixedS6IntoSpec, false⟩,
    ⟨"brep_stepimp_parse_fixed_s6", [i64, i64, i64, i64, i64], [i64],
      brepStepimpParseFixedS6Spec, false⟩,
    ⟨"brep_stepimp_pack_kw", [i64, i64, i64, i64], [i64], brepStepimpPackKwSpec, false⟩,
    ⟨"brep_stepimp_kw_end", [i64, i64, i64], [i64], brepStepimpKwEndSpec, false⟩,
    ⟨"brep_stepimp_classify_geom_kw", [i64, i64, i64], [i64],
      brepStepimpClassifyGeomKwSpec, false⟩,
    ⟨"brep_stepimp_classify_kw", [i64, i64, i64], [i64], brepStepimpClassifyKwSpec, false⟩,
    ⟨"brep_stepimp_classify_complex", [i64, i64, i64, i64], [i64],
      brepStepimpClassifyComplexSpec, false⟩,
    ⟨"brep_stepimp_check_framing", [i64, i64], [i64], brepStepimpCheckFramingSpec, false⟩,
    ⟨"brep_stepimp_find_entity", [i64, i64, i64], [i64], brepStepimpFindEntitySpec, false⟩,
    ⟨"brep_stepimp_insert_ent", [i64, i64, i64, i64, i64], [i64],
      brepStepimpInsertEntSpec, false⟩,
    ⟨"brep_stepimp_index_entities", [i64, i64, i64, i64, i64], [i64],
      brepStepimpIndexEntitiesSpec, false⟩,
    ⟨"brep_stepimp_skip_open_name", [i64, i64, i64], [i64], brepStepimpSkipOpenNameSpec, false⟩,
    ⟨"brep_stepimp_parse_ref", [i64, i64, i64], [i64], brepStepimpParseRefSpec, false⟩,
    ⟨"brep_stepimp_parse_bool", [i64, i64, i64], [i64], brepStepimpParseBoolSpec, false⟩,
    ⟨"brep_stepimp_find_complex_bspline", [i64, i64, i64, i64, i64], [i64],
      brepStepimpFindComplexBSplineSpec, false⟩,
    ⟨"brep_stepimp_parse_point3", [i64, i64, i64, i64], [i64],
      brepStepimpParsePoint3Spec, false⟩,
    ⟨"brep_stepimp_parse_ax2", [i64, i64, i64], [i64], brepStepimpParseAx2Spec, false⟩,
    ⟨"brep_stepimp_parse_surface", [i64, i64, i64], [i64], brepStepimpParseSurfaceSpec, false⟩,
    ⟨"brep_stepimp_parse_edge_geom", [i64, i64, i64], [i64],
      brepStepimpParseEdgeGeomSpec, false⟩,
    ⟨"brep_stepimp_parse_edge_curve", [i64, i64, i64], [i64],
      brepStepimpParseEdgeCurveSpec, false⟩,
    ⟨"brep_stepimp_extract_loop_edges", [i64, i64, i64], [i64],
      brepStepimpExtractLoopEdgesSpec, false⟩,
    ⟨"brep_stepimp_extract_face", [i64, i64, i64, i64], [i64],
      brepStepimpExtractFaceSpec, false⟩,
    ⟨"brep_stepimp_extract_shell", [i64, i64, i64, i64, i64], [i64],
      brepStepimpExtractShellSpec, false⟩,
    ⟨"brep_stepimp_extract_vert", [i64, i64, i64, i64], [i64],
      brepStepimpExtractVertSpec, false⟩,
    ⟨"brep_stepimp_extract_solid", [i64, i64, i64, i64, i64], [i64],
      brepStepimpExtractSolidSpec, false⟩,
    ⟨"brep_stepimp_extract_xform", [i64, i64, i64, i64], [i64],
      brepStepimpExtractXformSpec, false⟩,
    ⟨"brep_stepimp_extract_scene", [i64, i64], [i64], brepStepimpExtractSceneSpec, false⟩ ]

end LeanQbe.T.Examples.BRep.Spec
