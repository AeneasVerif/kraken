/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.VKernelCurvedBool

/-!
# 100% Tier-1 Full Functional `Spec.XFree` Contracts for Stage P3a `NativeBRepVKernelCurvedBool`
  (`BRep/Spec/VKernelCurvedBool.lean`)

Exit-insensitive (`Spec.XFree`), **100% Tier-1 full functional** separation-logic contracts for
ALL `16` pure-GPR dual-arch (`Amd64` + `Arm64`) functions (`9` exported + `7` internal helpers)
in `BRep/Src/VKernelCurvedBool.lean` (**ZERO** Tier-2 shortcuts, **ZERO** unconstrained `∃ R'`
frame drops, exact total-correctness biconditionals matching `Ref/VKernelCurvedBool.lean`
word-for-word):
* Core 128-bit & Surface Validation (`1`–`5`)
* Layer 1 — Exact Plane-Quadric Conic Classification & Certification (`6`)
* Layer 2 — Exact Rational 5-Surface Evaluator & 25-Pair Curve Verifier (`7`–`10`)
* Layer 3 — UV Cell Lifting/CSG Classification, Boolean Face Selection, & Curved Stitch (`11`–`16`)

Strictly `[P-Spec]`-clean (`0` theorems/proofs, `0` `Proof.*` or cross-`Spec` imports, `0` blanket
`public section`, `100%` `@[expose]`, strict `vkcb*` / `Vkcb*` public prefix for `[M7]`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Reusable Word-Slot & Struct/Array Layout Predicates (`Vkcb*`) -/

/-- Writable uninitialized `n`-word `u64` array slot at `base`. -/
@[expose] public def VkcbWord64Slots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => (fun m => ∃ w : BitVec 64, cell64 base w m) ⋆
              VkcbWord64Slots (base + 8#64) n

/-- Writable contiguous `u64` array at `base`. -/
@[expose] public def VkcbWord64ArrayAt (base : BitVec 64) : List Nat → Mem 64 → Prop
  | [] => emp
  | x :: rest => (fun m => x < 2 ^ 64 ∧ cell64 base (BitVec.ofNat 64 x) m) ⋆
                  VkcbWord64ArrayAt (base + 8#64) rest

/-- Writable contiguous signed `i64` array at `base`. -/
@[expose] public def VkcbI64ArrayAt (base : BitVec 64) : List Int → Mem 64 → Prop
  | [] => emp
  | x :: rest => (fun m => vkcbInI64 x ∧ cell64 base (BitVec.ofInt 64 x) m) ⋆
                  VkcbI64ArrayAt (base + 8#64) rest

/-- Owned 16-byte `BrepVkabI128` at `p`. -/
@[expose] public def VkcbI128At (p : BitVec 64) (v : VkabI128Model) (m : Mem 64) : Prop :=
  v.lo < 2 ^ 64 ∧ vkcbInI64 v.hi ∧
  (cell64 p (BitVec.ofNat 64 v.lo) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 v.hi)) m

/-- Writable uninitialized 16-byte `BrepVkabI128` slot at `p`. -/
@[expose] public def VkcbI128Slot (p : BitVec 64) (m : Mem 64) : Prop :=
  VkcbWord64Slots p 2 m

/-- Field-range invariant for 128-byte `BrepVkabSurf`. -/
@[expose] public def VkcbSurfInRange (s : VkabSurfModel) : Prop :=
  s.surfId < 2 ^ 32 ∧ s.kind < 2 ^ 32 ∧ s.frameScale < 2 ^ 64 ∧
  vkcbInI64 s.cx ∧ vkcbInI64 s.cy ∧ vkcbInI64 s.cz ∧
  vkcbInI64 s.ux ∧ vkcbInI64 s.uy ∧ vkcbInI64 s.uz ∧
  vkcbInI64 s.vx ∧ vkcbInI64 s.vy ∧ vkcbInI64 s.vz ∧
  vkcbInI64 s.wx ∧ vkcbInI64 s.wy ∧ vkcbInI64 s.wz ∧
  vkcbInI64 s.r1 ∧ vkcbInI64 s.r2

/-- Read-only 128-byte `BrepVkabSurf` at `p`. -/
@[expose] public def VkcbSurfRoAt (p : BitVec 64) (s : VkabSurfModel) (m : Mem 64) : Prop :=
  VkcbSurfInRange s ∧
  loadVal m i32 p = some (BitVec.ofNat 32 s.surfId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 s.kind) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 s.frameScale) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 s.cx) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 s.cy) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 s.cz) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 s.ux) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 s.uy) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 s.uz) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 s.vx) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 s.vy) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 s.vz) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 s.wx) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 s.wy) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 s.wz) ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofInt 64 s.r1) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofInt 64 s.r2)

/-- Owned 128-byte `BrepVkcbConic2D` at `p`. -/
@[expose] public def VkcbConic2DAt (p : BitVec 64) (c : VkcbConic2DModel) (m : Mem 64) : Prop :=
  c.kind < 2 ^ 64 ∧ vkcbInI64 c.discSgn ∧ vkcbInI64 c.apexDist ∧ c.flags < 2 ^ 64 ∧
  (VkcbI128At p c.a ⋆ VkcbI128At (p + 16#64) c.b ⋆
   VkcbI128At (p + 32#64) c.c ⋆ VkcbI128At (p + 48#64) c.d ⋆
   VkcbI128At (p + 64#64) c.e ⋆ VkcbI128At (p + 80#64) c.f ⋆
   cell64 (p + 96#64) (BitVec.ofNat 64 c.kind) ⋆
   cell64 (p + 104#64) (BitVec.ofInt 64 c.discSgn) ⋆
   cell64 (p + 112#64) (BitVec.ofInt 64 c.apexDist) ⋆
   cell64 (p + 120#64) (BitVec.ofNat 64 c.flags)) m

/-- Writable uninitialized 128-byte `BrepVkcbConic2D` slot at `p`. -/
@[expose] public def VkcbConic2DSlot (p : BitVec 64) (m : Mem 64) : Prop :=
  VkcbWord64Slots p 16 m

/-- Owned 32-byte `BrepVkcbEvalOut` at `p`. -/
@[expose] public def VkcbEvalOutAt (p : BitVec 64) (ev : VkcbEvalOutModel) (m : Mem 64) : Prop :=
  vkcbInI64 ev.sign ∧ ev.qScale < 2 ^ 64 ∧
  (VkcbI128At p ev.val ⋆ cell64 (p + 16#64) (BitVec.ofInt 64 ev.sign) ⋆
   cell64 (p + 24#64) (BitVec.ofNat 64 ev.qScale)) m

/-- Writable uninitialized 32-byte `BrepVkcbEvalOut` slot at `p`. -/
@[expose] public def VkcbEvalOutSlot (p : BitVec 64) (m : Mem 64) : Prop :=
  VkcbWord64Slots p 4 m

/-- Read-only 32-byte `BrepVkcbCurveSample` at `p`. -/
@[expose] public def VkcbCurveSampleRoAt (p : BitVec 64) (pt : VkcbCurveSampleModel)
    (m : Mem 64) : Prop :=
  vkcbInI64 pt.xQ ∧ vkcbInI64 pt.yQ ∧ vkcbInI64 pt.zQ ∧ pt.q < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 pt.xQ) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 pt.yQ) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 pt.zQ) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 pt.q)

/-- Read-only 64-byte `BrepVkabCsgNode` at `p`. -/
@[expose] public def VkcbCsgNodeRoAt (p : BitVec 64) (nd : VkabCsgNodeModel)
    (m : Mem 64) : Prop :=
  nd.op < 2 ^ 64 ∧ nd.leftIdx < 2 ^ 64 ∧ nd.rightIdx < 2 ^ 64 ∧ nd.hasSlab < 2 ^ 64 ∧
  vkcbInI64 nd.zLo ∧ vkcbInI64 nd.zHi ∧
  loadVal m i64 p = some (BitVec.ofNat 64 nd.op) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 nd.leftIdx) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 nd.rightIdx) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 nd.hasSlab) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 nd.zLo) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 nd.zHi)

/-- Read-only 32-byte `BrepVkabSolidDesc` + backing arrays at `p`. -/
@[expose] public def VkcbSolidDescRoAt (p : BitVec 64) (sol : VkabSolidDescModel)
    (m : Mem 64) : Prop :=
  ∃ sPtr nPtr : BitVec 64,
    sPtr ≠ 0#64 ∧ nPtr ≠ 0#64 ∧
    sol.surfs.length < 2 ^ 56 ∧ sol.nodes.length < 2 ^ 57 ∧
    loadVal m i64 p = some sPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 sol.surfs.length) ∧
    loadVal m i64 (p + 16#64) = some nPtr ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 sol.nodes.length) ∧
    (∀ (i : Nat) (hi : i < sol.surfs.length),
      sPtr + BitVec.ofNat 64 (128 * i) ≠ 0#64 ∧
      VkcbSurfRoAt (sPtr + BitVec.ofNat 64 (128 * i)) (sol.surfs[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sol.nodes.length),
      VkcbCsgNodeRoAt (nPtr + BitVec.ofNat 64 (64 * i)) (sol.nodes[i]'hi) m)

/-- Read-only 16-byte `BrepVkcbCsgScratch` header at `p` (pointing to writable `buf`). -/
@[expose] public def VkcbCsgScratchHdrRoAt (p bufPtr : BitVec 64) (cap : Nat)
    (m : Mem 64) : Prop :=
  cap < 2 ^ 60 ∧
  loadVal m i64 p = some bufPtr ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 cap)

/-- Read-only 32-byte `BrepVkcbUvCell` at `p`. -/
@[expose] public def VkcbUvCellRoAt (p : BitVec 64) (c : VkcbUvCellModel) (m : Mem 64) : Prop :=
  vkcbInI64 c.uNum ∧ vkcbInI64 c.vNum ∧ c.qUv < 2 ^ 64 ∧ c.cellId < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 c.uNum) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 c.vNum) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 c.qUv) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 c.cellId)

/-- Read-only 16-byte `BrepVkcbCellClass` at `p`. -/
@[expose] public def VkcbCellClassRoAt (p : BitVec 64) (c : VkcbCellClassModel)
    (m : Mem 64) : Prop :=
  c.cellId < 2 ^ 64 ∧ c.cls < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 c.cellId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 c.cls)

/-- Read-only 32-byte `BrepVkcbSideBuf` header + read-only `cells[]` at `p`. -/
@[expose] public def VkcbSideBufRoAt (p outPtr : BitVec 64) (cells : List VkcbCellClassModel)
    (m : Mem 64) : Prop :=
  ∃ cPtr : BitVec 64,
    cells.length < 2 ^ 59 ∧
    (0 < cells.length → cPtr ≠ 0#64 ∧ outPtr ≠ 0#64) ∧
    loadVal m i64 p = some cPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 cells.length) ∧
    loadVal m i64 (p + 16#64) = some outPtr ∧
    ∀ (i : Nat) (hi : i < cells.length),
      VkcbCellClassRoAt (cPtr + BitVec.ofNat 64 (16 * i)) (cells[i]'hi) m

/-- Read-only 48-byte `BrepVkcbStitchHdr` at `p`. -/
@[expose] public def VkcbStitchHdrRoAt (p : BitVec 64) (hdr : VkcbStitchHdrModel)
    (m : Mem 64) : Prop :=
  hdr.nVerts < 2 ^ 64 ∧ hdr.nEdges < 2 ^ 64 ∧ hdr.nHes < 2 ^ 64 ∧
  hdr.nFaces < 2 ^ 64 ∧ hdr.queueCap < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 hdr.nVerts) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 hdr.nEdges) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 hdr.nHes) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 hdr.nFaces) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 hdr.queueCap)

/-- Read-only 64-byte `BrepVkcbStitchHe` at `p`. -/
@[expose] public def VkcbStitchHeRoAt (p : BitVec 64) (he : VkcbStitchHeModel)
    (m : Mem 64) : Prop :=
  he.v0 < 2 ^ 64 ∧ he.v1 < 2 ^ 64 ∧ he.edgeId < 2 ^ 64 ∧ he.faceId < 2 ^ 64 ∧
  he.twin < 2 ^ 64 ∧ he.next < 2 ^ 64 ∧ he.prev < 2 ^ 64 ∧ he.sense < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 he.v0) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 he.v1) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 he.edgeId) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 he.faceId) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 he.twin) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 he.next) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 he.prev) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 he.sense)

/-! ## 2. Core 128-Bit & Surface Validation Specs (Fns 1–5) -/

/-- 1. `brep_vkcb_umul64_hi`: exact unsigned 64x64 high word. -/
@[expose] public def vkcbUmul64HiSpec : Spec [i64, i64] [i64] :=
  fun (ua, ub, ()) m Q _ =>
    Q (BitVec.ofNat 64 (vkcbUmul64Hi ua.toNat ub.toNat), ()) m

/-- 2. `brep_vkcb_mul128_hi`: exact signed 64x64 high word. -/
@[expose] public def vkcbMul128HiSpec : Spec [i64, i64] [i64] :=
  fun (a, b, ()) m Q _ =>
    Q (BitVec.ofInt 64 (vkcbMul128Hi a.toInt b.toInt), ()) m

/-- 3. `brep_vkcb_cmp_mul128`: exact signed 128-bit `sign(a*b - c*d) ∈ {-1, 0, +1}`. -/
@[expose] public def vkcbCmpMul128Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (a, b, c, d, ()) m Q _ =>
    Q (BitVec.ofInt 64 (vkcbCmpMul128 a.toInt b.toInt c.toInt d.toInt), ()) m

/-- 4. `brep_vkcb_store_sub_mul128`: exact signed 128-bit difference `a*b - c*d` into `*out`. -/
@[expose] public def vkcbStoreSubMul128Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (outPtr, a, b, c, d, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      -(2 ^ 127 : Int) ≤ a.toInt * b.toInt - c.toInt * d.toInt ∧
      a.toInt * b.toInt - c.toInt * d.toInt < 2 ^ 127 ∧
      (VkcbI128Slot outPtr ⋆ R) m ∧
      ∀ m', (VkcbI128At outPtr (vkabI128OfInt (a.toInt * b.toInt - c.toInt * d.toInt)) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 5. `brep_vkcb_check_surf`: exact fail-closed validator `rc = 1#64 ↔ VkabSurfValid s`. -/
@[expose] public def vkcbCheckSurfSpec : Spec [i64] [i64] :=
  fun (sPtr, ()) m Q _ =>
    (sPtr = 0#64 ∧ Q (BitVec.ofNat 64 vkcbErrDegenerate, ()) m) ∨
    (sPtr ≠ 0#64 ∧
      ∃ s : VkabSurfModel,
        VkcbSurfRoAt sPtr s m ∧
        ∀ rc : BitVec 64,
          (rc = 1#64 ∨ rc = BitVec.ofNat 64 vkcbErrDegenerate) →
          (rc = 1#64 ↔ VkabSurfValid s) →
          Q (rc, ()) m)

/-! ## 3. Layer 1 Spec: Exact Plane-Quadric Conic Classification (Fn 6) -/

/-- 6. `brep_vkcb_plane_quadric_conic`: exact biconditional total-correctness spec. -/
@[expose] public def vkcbPlaneQuadricConicSpec : Spec [i64, i64, i64] [i64] :=
  fun (plPtr, qPtr, outPtr, ()) m Q _ =>
    ((plPtr = 0#64 ∨ qPtr = 0#64 ∨ outPtr = 0#64) ∧
      Q (BitVec.ofNat 64 vkcbErrDegenerate, ()) m) ∨
    (plPtr ≠ 0#64 ∧ qPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      ∃ (pl q : VkabSurfModel) (R : Mem 64 → Prop) (mR : Mem 64),
        R mR ∧ VkcbSurfRoAt plPtr pl mR ∧ VkcbSurfRoAt qPtr q mR ∧
        (VkcbConic2DSlot outPtr ⋆ Eq mR) m ∧
        ∀ rc m',
          (rc = 1#64 ∨ rc = BitVec.ofNat 64 vkcbErrDegenerate) →
          (rc = 1#64 ↔ VkcbPlaneQuadricValid pl q) →
          (if rc = 1#64 then
              (VkcbConic2DAt outPtr (vkcbPlaneQuadricConic pl q) ⋆ R) m'
            else m' = m) →
          Q (rc, ()) m')

/-! ## 4. Layer 2 Specs: Exact 5-Surface Rational Evaluator & 25-Pair Curve Verifier (Fns 7–10) -/

/-- 7. `brep_vkcb_eval_surf_val_q`: exact signed 128-bit rational implicit value & sign. -/
@[expose] public def vkcbEvalSurfValQSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (sPtr, px, py, pz, qBv, outPtr, ()) m Q _ =>
    ((sPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (BitVec.ofNat 64 vkcbErrDegenerate, ()) m) ∨
    (sPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      ∃ (s : VkabSurfModel) (R : Mem 64 → Prop) (mR : Mem 64),
        R mR ∧ VkcbSurfRoAt sPtr s mR ∧
        (VkcbEvalOutSlot outPtr ⋆ Eq mR) m ∧
        ∀ rc m',
          (rc = 1#64 ∨ rc = BitVec.ofNat 64 vkcbErrDegenerate) →
          (rc = 1#64 ↔ VkcbSurfEvalQValid s px.toInt py.toInt pz.toInt qBv.toNat) →
          (if rc = 1#64 then
              (VkcbEvalOutAt outPtr (vkcbSurfEvalOutQ s px.toInt py.toInt pz.toInt qBv.toNat) ⋆ R)
                m'
            else m' = m) →
          Q (rc, ()) m')

/-- 8. `brep_vkcb_eval_surf_sign_q`: exact sign `{-1, 0, +1}` with inward flip (`0/1`). -/
@[expose] public def vkcbEvalSurfSignQSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (sPtr, px, py, pz, qBv, inwBv, ()) m Q _ =>
    (sPtr = 0#64 ∧ Q (BitVec.ofInt 64 vkcbEvalErr, ()) m) ∨
    (sPtr ≠ 0#64 ∧
      ∃ s : VkabSurfModel,
        VkcbSurfRoAt sPtr s m ∧
        ∀ rc : BitVec 64,
          (VkcbSurfEvalQValid s px.toInt py.toInt pz.toInt qBv.toNat ∧ inwBv.toNat ≤ 1 →
            rc = BitVec.ofInt 64
              (vkcbSurfEvalSignQ s px.toInt py.toInt pz.toInt qBv.toNat inwBv.toNat)) →
          (¬ (VkcbSurfEvalQValid s px.toInt py.toInt pz.toInt qBv.toNat ∧ inwBv.toNat ≤ 1) →
            rc = BitVec.ofInt 64 vkcbEvalErr) →
          Q (rc, ()) m)

/-- 9. `brep_vkcb_surf_tol_ok_q`: exact integer tolerance check `|F_s(pt)| ≤ tol`. -/
@[expose] public def vkcbSurfTolOkQSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (sPtr, ptPtr, tolNumBv, tolDenBv, ()) m Q _ =>
    ∃ (s : VkabSurfModel) (pt : VkcbCurveSampleModel),
      VkcbSurfRoAt sPtr s m ∧ VkcbCurveSampleRoAt ptPtr pt m ∧
      VkabSurfValid s ∧
      tolNumBv.toNat ≤ vkcbMaxTol ∧ 1 ≤ tolDenBv.toNat ∧ tolDenBv.toNat ≤ vkcbMaxTol ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 ∨ rc = 0#64) →
        (rc = 1#64 ↔ VkcbSurfTolOkQ s pt tolNumBv.toNat tolDenBv.toNat) →
        Q (rc, ()) m

/-- 10. `brep_vkcb_certify_curve_on_pair`: exact biconditional 25-pair curve certifier. -/
@[expose] public def vkcbCertifyCurveOnPairSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (saPtr, sbPtr, ptsPtr, nPtsBv, tolNumBv, tolDenBv, ()) m Q _ =>
    ((saPtr = 0#64 ∨ sbPtr = 0#64 ∨ ptsPtr = 0#64) ∧
      Q (BitVec.ofNat 64 vkcbErrCertFail, ()) m) ∨
    (saPtr ≠ 0#64 ∧ sbPtr ≠ 0#64 ∧ ptsPtr ≠ 0#64 ∧
      ∃ (sa sb : VkabSurfModel) (pts : List VkcbCurveSampleModel),
        VkcbSurfRoAt saPtr sa m ∧ VkcbSurfRoAt sbPtr sb m ∧
        nPtsBv.toNat = pts.length ∧ pts.length < 2 ^ 58 ∧
        (∀ (k : Nat) (hk : k < pts.length),
          VkcbCurveSampleRoAt (ptsPtr + BitVec.ofNat 64 (32 * k)) (pts[k]'hk) m) ∧
        ∀ rc : BitVec 64,
          (rc = 1#64 ∨ rc = BitVec.ofNat 64 vkcbErrCertFail) →
          (rc = 1#64 ↔ VkcbCurveOnPairCertOk sa sb pts tolNumBv.toNat tolDenBv.toNat) →
          Q (rc, ()) m)

/-! ## 5. Layer 3 Specs: UV Cell Lift/Classify, Boolean Selection, & Curved Stitch (Fns 11–16) -/

/-- 11. `brep_vkcb_classify_csg_q`: bottom-up CSG DAG rational point classification. -/
@[expose] public def vkcbClassifyCsgQSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (solPtr, px, py, pz, qBv, scrPtr, ()) m Q _ =>
    ((solPtr = 0#64 ∨ scrPtr = 0#64) ∧ Q (BitVec.ofInt 64 vkcbEvalErr, ()) m) ∨
    (solPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
      ∃ (sol : VkabSolidDescModel) (bufPtr : BitVec 64) (cap : Nat)
        (R : Mem 64 → Prop) (mR : Mem 64),
        bufPtr ≠ 0#64 ∧ R mR ∧
        VkcbSolidDescRoAt solPtr sol mR ∧
        VkcbCsgScratchHdrRoAt scrPtr bufPtr cap mR ∧
        (VkcbWord64Slots bufPtr cap ⋆ Eq mR) m ∧
        ∀ rc m',
          (VkcbWord64Slots bufPtr cap ⋆ R) m' ∧
          (let validBase :=
             1 ≤ qBv.toNat ∧ qBv.toNat ≤ vkcbMaxQ ∧
             vkcbInScaledQ qBv.toNat px.toInt ∧
             vkcbInScaledQ qBv.toNat py.toInt ∧
             vkcbInScaledQ qBv.toNat pz.toInt ∧
             VkcbSolidDescValidForQ sol qBv.toNat
           (validBase ∧ sol.nodes.length ≤ cap →
              rc = BitVec.ofInt 64 (vkcbClassifyCsgQ sol px.toInt py.toInt pz.toInt qBv.toNat)) ∧
           (0 < sol.surfs.length ∧ sol.surfs.length ≤ vkabMaxCount ∧
            0 < sol.nodes.length ∧ sol.nodes.length ≤ vkabMaxNodes ∧ cap < sol.nodes.length →
              rc = BitVec.ofInt 64 vkcbCapErr) ∧
           (¬ validBase ∧ ¬ (0 < sol.surfs.length ∧ sol.surfs.length ≤ vkabMaxCount ∧
            0 < sol.nodes.length ∧ sol.nodes.length ≤ vkabMaxNodes ∧ cap < sol.nodes.length) →
              rc = BitVec.ofInt 64 vkcbEvalErr)) →
          Q (rc, ()) m')

/-- 12. `brep_vkcb_lift_uv_and_classify_cells`: exact 5-surface Weierstrass lift & CSG classify. -/
@[expose] public def vkcbLiftUvAndClassifyCellsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (fsPtr, solPtr, cellsPtr, nCellsBv, outPtr, scrPtr, ()) m Q _ =>
    ((fsPtr = 0#64 ∨ solPtr = 0#64 ∨ cellsPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64) ∧
      Q (BitVec.ofNat 64 vkcbErrDegenerate, ()) m) ∨
    (fsPtr ≠ 0#64 ∧ solPtr ≠ 0#64 ∧ cellsPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
      ∃ (faceSurf : VkabSurfModel) (otherSol : VkabSolidDescModel)
        (cells : List VkcbUvCellModel) (bufPtr : BitVec 64) (cap : Nat)
        (R : Mem 64 → Prop) (mR : Mem 64),
        bufPtr ≠ 0#64 ∧ R mR ∧
        nCellsBv.toNat = cells.length ∧ cells.length < 2 ^ 58 ∧
        VkcbSurfRoAt fsPtr faceSurf mR ∧
        VkcbSolidDescRoAt solPtr otherSol mR ∧
        VkcbCsgScratchHdrRoAt scrPtr bufPtr cap mR ∧
        (∀ (k : Nat) (hk : k < cells.length),
          VkcbUvCellRoAt (cellsPtr + BitVec.ofNat 64 (32 * k)) (cells[k]'hk) mR) ∧
        (VkcbWord64Slots outPtr cells.length ⋆ VkcbWord64Slots bufPtr cap ⋆ Eq mR) m ∧
        ∀ rc m',
          (rc = 1#64 ∨ rc = BitVec.ofNat 64 vkcbErrDegenerate ∨
            rc = BitVec.ofNat 64 vkcbErrCapacity) →
          (rc = 1#64 ↔
            VkcbLiftClassifyValid faceSurf otherSol cells ∧ otherSol.nodes.length ≤ cap) →
          (if rc = 1#64 then
              (VkcbI64ArrayAt outPtr (vkcbLiftAndClassifyAll faceSurf otherSol cells) ⋆
                VkcbWord64Slots bufPtr cap ⋆ R) m'
            else
              (VkcbWord64Slots outPtr cells.length ⋆ VkcbWord64Slots bufPtr cap ⋆ R) m') →
          Q (rc, ()) m')

/-- 13. `brep_vkcb_select_bool_faces`: exact Requicha Boolean face survival & flip flags. -/
@[expose] public def vkcbSelectBoolFacesSpec : Spec [i64, i64, i64] [i64] :=
  fun (opBv, sideAPtr, sideBPtr, ()) m Q _ =>
    ((sideAPtr = 0#64 ∨ sideBPtr = 0#64) ∧ Q (BitVec.ofNat 64 vkcbErrDegenerate, ()) m) ∨
    (sideAPtr ≠ 0#64 ∧ sideBPtr ≠ 0#64 ∧
      ∃ (outAPtr outBPtr : BitVec 64)
        (cellsA cellsB : List VkcbCellClassModel)
        (R : Mem 64 → Prop) (mR : Mem 64),
        R mR ∧
        VkcbSideBufRoAt sideAPtr outAPtr cellsA mR ∧
        VkcbSideBufRoAt sideBPtr outBPtr cellsB mR ∧
        (VkcbWord64Slots outAPtr cellsA.length ⋆
          VkcbWord64Slots outBPtr cellsB.length ⋆ Eq mR) m ∧
        ∀ rc m',
          (rc = 1#64 ∨ rc = BitVec.ofNat 64 vkcbErrDegenerate) →
          (rc = 1#64 ↔
            opBv.toNat ≤ 2 ∧ VkcbSelectSideValid cellsA ∧ VkcbSelectSideValid cellsB) →
          (if rc = 1#64 then
              (VkcbWord64ArrayAt outAPtr (vkcbSelectSideFlags opBv.toNat 0 cellsA) ⋆
                VkcbWord64ArrayAt outBPtr (vkcbSelectSideFlags opBv.toNat 1 cellsB) ⋆ R) m'
            else m' = m) →
          Q (rc, ()) m')

/-- 14. `brep_vkcb_check_stitch_hes`: exact curved stitch topology validator. -/
@[expose] public def vkcbCheckStitchHesSpec : Spec [i64, i64] [i64] :=
  fun (hdrPtr, hesPtr, ()) m Q _ =>
    ((hdrPtr = 0#64 ∨ hesPtr = 0#64) ∧ Q (BitVec.ofNat 64 vkcbErrCertFail, ()) m) ∨
    (hdrPtr ≠ 0#64 ∧ hesPtr ≠ 0#64 ∧
      ∃ (hdr : VkcbStitchHdrModel) (hes : List VkcbStitchHeModel),
        VkcbStitchHdrRoAt hdrPtr hdr m ∧
        hes.length = hdr.nHes ∧ hes.length < 2 ^ 57 ∧
        (∀ (h : Nat) (hh : h < hes.length),
          VkcbStitchHeRoAt (hesPtr + BitVec.ofNat 64 (64 * h)) (hes[h]'hh) m) ∧
        ∀ rc : BitVec 64,
          (rc = 1#64 ∨ rc = BitVec.ofNat 64 vkcbErrCertFail) →
          (rc = 1#64 ↔ VkcbStitchValid hdr hes) →
          Q (rc, ()) m)

/-- 15. `brep_vkcb_bfs_expand_shell`: exact single-component BFS shell expansion. -/
@[expose] public def vkcbBfsExpandShellSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (hesPtr, nHesBv, nFacesBv, shellIdBv, outShellPtr, qPtr, ()) m Q _ =>
    ∃ (hes : List VkcbStitchHeModel) (shells0 : List Nat) (seed qTailCap : Nat)
      (R : Mem 64 → Prop) (mR : Mem 64),
      R mR ∧
      nHesBv.toNat = hes.length ∧ hes.length < 2 ^ 57 ∧
      nFacesBv.toNat = shells0.length ∧ 0 < shells0.length ∧ shells0.length ≤ vkcbMaxStitch ∧
      shells0.length ≤ qTailCap ∧
      shellIdBv.toNat < shells0.length ∧ seed < shells0.length ∧
      shells0.getD seed 0 = shellIdBv.toNat ∧
      (∀ (h : Nat) (hh : h < hes.length),
        let he := hes[h]'hh
        he.faceId < shells0.length ∧ he.twin < hes.length ∧
        VkcbStitchHeRoAt (hesPtr + BitVec.ofNat 64 (64 * h)) he mR) ∧
      (VkcbWord64ArrayAt outShellPtr shells0 ⋆
        cell64 qPtr (BitVec.ofNat 64 seed) ⋆
        VkcbWord64Slots (qPtr + 8#64) (qTailCap - 1) ⋆ Eq mR) m ∧
      ∀ rc m',
        let (shellsFin, qFin) :=
          vkcbBfsExpandFuel hes shells0.length shellIdBv.toNat shells0.length 0 shells0 [seed]
        rc = BitVec.ofNat 64 qFin.length →
        (VkcbWord64ArrayAt outShellPtr shellsFin ⋆
          VkcbWord64Slots qPtr qTailCap ⋆ R) m' →
        Q (rc, ()) m'

/-- 16. `brep_vkcb_verify_curved_stitch`: exact watertight stitch verifier & shell BFS. -/
@[expose] public def vkcbVerifyCurvedStitchSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (hdrPtr, hesPtr, outShellPtr, qPtr, outNPtr, ()) m Q _ =>
    ((hdrPtr = 0#64 ∨ hesPtr = 0#64 ∨ outShellPtr = 0#64 ∨ qPtr = 0#64 ∨ outNPtr = 0#64) ∧
      Q (BitVec.ofNat 64 vkcbErrCertFail, ()) m) ∨
    (hdrPtr ≠ 0#64 ∧ hesPtr ≠ 0#64 ∧ outShellPtr ≠ 0#64 ∧ qPtr ≠ 0#64 ∧ outNPtr ≠ 0#64 ∧
      ∃ (hdr : VkcbStitchHdrModel) (hes : List VkcbStitchHeModel)
        (R : Mem 64 → Prop) (mR : Mem 64),
        R mR ∧
        VkcbStitchHdrRoAt hdrPtr hdr mR ∧
        hes.length = hdr.nHes ∧ hes.length < 2 ^ 57 ∧
        (∀ (h : Nat) (hh : h < hes.length),
          VkcbStitchHeRoAt (hesPtr + BitVec.ofNat 64 (64 * h)) (hes[h]'hh) mR) ∧
        (VkcbWord64Slots outShellPtr hdr.nFaces ⋆
          VkcbWord64Slots qPtr hdr.queueCap ⋆
          (fun m0 => ∃ w : BitVec 64, cell64 outNPtr w m0) ⋆ Eq mR) m ∧
        ∀ rc m',
          (rc = 1#64 ∨ rc = BitVec.ofNat 64 vkcbErrCapacity ∨
            rc = BitVec.ofNat 64 vkcbErrCertFail) →
          (rc = 1#64 ↔ VkcbStitchValid hdr hes ∧ hdr.nFaces ≤ hdr.queueCap) →
          (if rc = 1#64 then
              let (shells, nShells) := vkcbBfsDecomposeShells hes hdr.nFaces
              (VkcbWord64ArrayAt outShellPtr shells ⋆
                VkcbWord64Slots qPtr hdr.queueCap ⋆
                cell64 outNPtr (BitVec.ofNat 64 nShells) ⋆ R) m'
            else m' = m) →
          Q (rc, ()) m')

/-! ## 6. Canonical 16-Entry Spec Table (Matching `brepVKernelCurvedBoolMod.fns` Order) -/

/-- Exact canonical `SpecEntry` table for all `16` pure-GPR functions in
`brepVKernelCurvedBoolMod` (`9` public exports + `7` internal helpers). -/
@[expose] public def vkcbSpecs : List SpecEntry :=
  [ ⟨"brep_vkcb_umul64_hi", [i64, i64], [i64], vkcbUmul64HiSpec, false⟩
  , ⟨"brep_vkcb_mul128_hi", [i64, i64], [i64], vkcbMul128HiSpec, false⟩
  , ⟨"brep_vkcb_cmp_mul128", [i64, i64, i64, i64], [i64], vkcbCmpMul128Spec, false⟩
  , ⟨"brep_vkcb_store_sub_mul128", [i64, i64, i64, i64, i64], [i64],
      vkcbStoreSubMul128Spec, false⟩
  , ⟨"brep_vkcb_check_surf", [i64], [i64], vkcbCheckSurfSpec, false⟩
  , ⟨"brep_vkcb_plane_quadric_conic", [i64, i64, i64], [i64],
      vkcbPlaneQuadricConicSpec, false⟩
  , ⟨"brep_vkcb_eval_surf_val_q", [i64, i64, i64, i64, i64, i64], [i64],
      vkcbEvalSurfValQSpec, false⟩
  , ⟨"brep_vkcb_eval_surf_sign_q", [i64, i64, i64, i64, i64, i64], [i64],
      vkcbEvalSurfSignQSpec, false⟩
  , ⟨"brep_vkcb_surf_tol_ok_q", [i64, i64, i64, i64], [i64],
      vkcbSurfTolOkQSpec, false⟩
  , ⟨"brep_vkcb_certify_curve_on_pair", [i64, i64, i64, i64, i64, i64], [i64],
      vkcbCertifyCurveOnPairSpec, false⟩
  , ⟨"brep_vkcb_classify_csg_q", [i64, i64, i64, i64, i64, i64], [i64],
      vkcbClassifyCsgQSpec, false⟩
  , ⟨"brep_vkcb_lift_uv_and_classify_cells", [i64, i64, i64, i64, i64, i64], [i64],
      vkcbLiftUvAndClassifyCellsSpec, false⟩
  , ⟨"brep_vkcb_select_bool_faces", [i64, i64, i64], [i64],
      vkcbSelectBoolFacesSpec, false⟩
  , ⟨"brep_vkcb_check_stitch_hes", [i64, i64], [i64],
      vkcbCheckStitchHesSpec, false⟩
  , ⟨"brep_vkcb_bfs_expand_shell", [i64, i64, i64, i64, i64, i64], [i64],
      vkcbBfsExpandShellSpec, false⟩
  , ⟨"brep_vkcb_verify_curved_stitch", [i64, i64, i64, i64, i64], [i64],
      vkcbVerifyCurvedStitchSpec, false⟩ ]

end LeanQbe.T.Examples.BRep.Spec
