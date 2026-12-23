/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.Dcel2D
public import LeanQbe.T.Examples.BRep.Ref.VKernelAlg
public import LeanQbe.T.Examples.BRep.Ref.VKernelCurvedSsi

/-!
# Arch-Free `Spec.XFree` Separation-Logic Contracts for Stage V3 `NativeBRepVKernelCurvedSsi`
  (`BRep/Spec/VKernelCurvedSsi.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `30` (`8` exported + `22`
internal) pure-GPR dual-arch (`Amd64` + `Arm64`) functions in `BRep/Src/VKernelCurvedSsi.lean`:
- Layer 1 (`VkBigInt` & `VkPoly2` micro-kernel, `8` internal fns): `bi_from_i64`, `bi_cmp_mag`,
  `bi_add_sub`, `bi_mul`, `poly2_zero`, `poly2_trim`, `poly2_add_scale`, `poly2_mul`.
- Layer 2 (Analytic Surface SSI Implicit UV Projection & Derivative Jet, `8` fns: `3` exported +
  `5` internal): `check_surf`, `build_local_chart`, `build_chart_polys`, `eval_local_lin`,
  `eval_implicit_poly`, `project_pair_to_chart`, `eval_deriv_hom`, `eval_poly2_jet`.
- Layer 3 (Critical-Slab Monotone UV Arc Decomposition, `3` fns: `1` exported + `2` internal):
  `rat_lt_i64`, `emit_one_arc`, `decompose_monotone_arcs`.
- Layer 4 (Exact 2D Algebraic DCEL Arrangement Producer, `11` fns: `4` exported + `7` internal):
  `angle_lt`, `right_angle_lt`, `uf_find`, `dcel_init_twins`, `dcel_build_twins_stars`,
  `dcel_sort_wire_stars`, `dcel_cycle_is_ccw`, `dcel_extract_cycles`, `dcel_ray_climb_cw`,
  `dcel_bind_holes`, `arrange_uv_dcel`.

## 100% Tier-1 End-to-End `byteSem` Full Functional Verification Architecture (`30 / 30` Fns)
Every single one of the `30` (`8` exported + `22` internal) pure-GPR functions carries a full
functional & mathematical `byteSem` contract (zero Tier-2 memory/bounds-only specs remaining):
- **Layer 1 (`VkBigInt` & `VkPoly2`, `8` fns)**: exact `vkAlgNumVal` sign/add/sub/mul, canonical
  trimmed `VkSsiPoly2Trimmed`, exact `vkAlgEvalPoly2Real` linear-combination and product identities.
- **Layer 2 (Analytic SSI Projection & Curvature Jet, `8` fns)**: exact `VkSsiSurfValid`, exact
  `vkSsiLocalChartHom` / `vkSsiChartHomReal` / `vkSsiEvalLocalLinReal` /
  `vkSsiEvalImplicitOfHomReal` / `vkSsiProjectEvalReal` (`eval = 0 ↔ vkSsiImplicitReal = 0` across
  all `25` analytic pairs!), exact `vkSsiEvalDerivHomInt` & `CReal` scaled partial derivative
  identity, and exact `vkSsiEvalPoly2JetRef` with `Fu * tanX + Fv * tanY = 0` & GCD coprimality.
- **Layer 3 (Critical-Slab Monotone UV Arc Decomposition, `3` fns)**: exact `vkSsiRatLt`,
  exact `VkSsiSampleValid` / `vkSsiSampleToArc`, and exact `VkSsiDecompInValid` /
  `vkSsiDecomposeMonotoneArcs`.
- **Layer 4 (Exact 2D Algebraic DCEL Arrangement Producer, `11` fns)**: exact `vkSsiAngleLt`
  (`↔ dcel2dAngleLt`), exact `vkSsiRightAngleLt`, exact union-find `vkSsiUfRoot` / `VkSsiUfForest`,
  exact Stage-1 twin half-edge & vertex-star bijection (`VkSsiStage1TwinsOk`, `VkSsiPreStarsOk`),
  exact Stage-2 strict `vkSsiAngleLt` star sorting & `next`/`prev` bijection
  (`VkSsiStarWiredTwinsOk`, `VkSsiStarPartitionFrom`), exact Stage-3 extreme-vertex orientation
  `vkSsiCycleIsCcwRef` & ascending-`repHe` cycle extraction (`VkSsiStage3CyclesOk`), exact Stage-4
  vertical-ray hole enclosure `vkSsiRayClimbCwRef` & Euler-Poincaré finalization, and end-to-end
  `Dcel2DAllOk` + `planarEulerHolds` + `planarCycleCountHolds` from `brep_vkssi_arrange_uv_dcel`.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports, `0` cross-subsystem `Spec`
imports, `0` blanket `public section`, `100%` explicit `@[expose] public def`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Separation-Logic Heap Predicates & Struct Encodings -/

/-- Valid fail-closed return status code for Stage V3 ops (`1=OK, 3=DEGEN, 5=CAP, 6=CERT`). -/
@[expose] public def vkSsiStatusOk (rc : BitVec 64) : Prop :=
  rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64

/-- Committed-in-arena validity of a `VkAlgNumModel` inside `st`. -/
@[expose] public def VkSsiNumInArena (st : VkAlgArenaState) (n : VkAlgNumModel) : Prop :=
  n.off + n.len ≤ st.len ∧ VkAlgNumWf st.limbs n

/-- Flat writable `u64` word buffer of length `nWords` starting at `base`. -/
@[expose] public def VkSsiWordSlots (base : BitVec 64) (nWords : Nat) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = nWords ∧ array64 base ws m

/-- Flat writable `u32` word buffer of length `nU32s` starting at `base`. -/
@[expose] public def VkSsiU32Slots (base : BitVec 64) (nU32s : Nat) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 32), ws.length = nU32s ∧ array (t := i32) base ws m

/-- Read-only contiguous `u64` array starting at `base` (stride `8`). -/
@[expose] public def VkSsiU64RoArrayAt (base : BitVec 64) (xs : List Nat) (m : Mem 64) : Prop :=
  xs.length < 2 ^ 60 ∧
  ∀ (i : Nat) (hi : i < xs.length),
    xs[i]'hi < 2 ^ 64 ∧
    loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some (BitVec.ofNat 64 (xs[i]'hi))

/-- Owned contiguous `u64` array starting at `base` (stride `8`). -/
@[expose] public def VkSsiU64ArrayAt (base : BitVec 64) (xs : List Nat) : Mem 64 → Prop :=
  fun m =>
    (∀ x ∈ xs, x < 2 ^ 64) ∧
    array64 base (xs.map (BitVec.ofNat 64)) m

/-- Encode a 32-byte `VkAlgNumModel` into `4` `u64` words. -/
@[expose] public def vkSsiNumWords (n : VkAlgNumModel) : List (BitVec 64) :=
  [BitVec.ofNat 64 n.off, BitVec.ofNat 64 n.len, BitVec.ofNat 64 n.neg, BitVec.ofNat 64 n.pad]

/-- Read-only 32-byte `BrepVkAlgNum` at `p`. -/
@[expose] public def VkSsiNumRoAt (p : BitVec 64) (n : VkAlgNumModel) (m : Mem 64) : Prop :=
  n.off < 2 ^ 64 ∧ n.len < 2 ^ 64 ∧ n.neg < 2 ^ 64 ∧ n.pad < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 n.off) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 n.len) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 n.neg) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 n.pad)

/-- Owned 32-byte `BrepVkAlgNum` at `p`. -/
@[expose] public def VkSsiNumAt (p : BitVec 64) (n : VkAlgNumModel) : Mem 64 → Prop :=
  fun m =>
    n.off < 2 ^ 64 ∧ n.len < 2 ^ 64 ∧ n.neg < 2 ^ 64 ∧ n.pad < 2 ^ 64 ∧
    array64 p (vkSsiNumWords n) m

/-- Owned writable 32-byte `BrepVkAlgNum` slot at `p`. -/
@[expose] public def VkSsiNumSlot (p : BitVec 64) : Mem 64 → Prop :=
  VkSsiWordSlots p 4

/-- Owned `BrepVkAlgArena` header + limb buffer (excluding `tmp[0..15]`). -/
@[expose] public def VkSsiArenaLimbsAt (arenaPtr limbsPtr tmpPtr : BitVec 64)
    (st : VkAlgArenaState) : Mem 64 → Prop :=
  fun m =>
    st.Wf ∧
    (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
     VkSsiU64ArrayAt limbsPtr st.limbs) m

/-- Owned full `BrepVkAlgArena` header + limbs + 16-slot `tmp` array (`64` `u64` words). -/
@[expose] public def VkSsiArenaAt (arenaPtr limbsPtr tmpPtr : BitVec 64)
    (st : VkAlgArenaState) : Mem 64 → Prop :=
  VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiWordSlots tmpPtr 64

/-- Owned `BrepVkAlgPoly2` header (`32 B`) + full `13 × strideU` normalized grid of
`VkSsiNumInArena st` entries representing exact bivariate polynomial `poly : VkAlgPoly2` with
dimensions `(lenU, lenV)` (`lenU ≤ strideU ≤ 13`, `lenV ≤ 13`) and zero backing outside
`(lenU, lenV)`. -/
@[expose] public def VkSsiPoly2BufAt (p cPtr : BitVec 64) (strideU : Nat)
    (st : VkAlgArenaState) (lenU lenV : Nat) (poly : VkAlgPoly2) : Mem 64 → Prop :=
  fun m =>
    ∃ grid : List VkAlgNumModel,
      lenU ≤ strideU ∧ strideU ≤ vkAlgMaxBivLen ∧ lenV ≤ vkAlgMaxBivLen ∧
      grid.length = vkAlgMaxBivLen * strideU ∧
      (∀ n ∈ grid, VkSsiNumInArena st n) ∧
      (∀ j, j < vkAlgMaxBivLen → ∀ i, i < strideU →
        (lenV ≤ j ∨ lenU ≤ i) → (grid.getD (j * strideU + i) default).len = 0) ∧
      poly = vkSsiGridToPoly2 st.limbs lenU lenV strideU grid ∧
      (array64 p [cPtr, BitVec.ofNat 64 lenU, BitVec.ofNat 64 lenV, BitVec.ofNat 64 strideU] ⋆
       array64 cPtr (grid.flatMap vkSsiNumWords)) m

/-- Owned writable `BrepVkAlgPoly2` header + uninitialized `13 × strideU` backing grid. -/
@[expose] public def VkSsiPoly2BufSlot (p cPtr : BitVec 64) (strideU : Nat) : Mem 64 → Prop :=
  fun m =>
    ∃ (oldLu oldLv : BitVec 64),
      strideU ≤ vkAlgMaxBivLen ∧
      (array64 p [cPtr, oldLu, oldLv, BitVec.ofNat 64 strideU] ⋆
       VkSsiWordSlots cPtr (4 * (vkAlgMaxBivLen * strideU))) m

/-- Read-only `BrepVkAlgPoly2` header + `13 × strideU` committed coefficients in `st`
representing exact bivariate polynomial `poly : VkAlgPoly2` of dimensions `(lenU, lenV)`. -/
@[expose] public def VkSsiPoly2RoAt (p : BitVec 64) (st : VkAlgArenaState)
    (lenU lenV : Nat) (poly : VkAlgPoly2) (m : Mem 64) : Prop :=
  ∃ (cPtr : BitVec 64) (strideU : Nat) (grid : List VkAlgNumModel),
    lenU ≤ strideU ∧ strideU ≤ vkAlgMaxBivLen ∧ lenV ≤ vkAlgMaxBivLen ∧
    grid.length = vkAlgMaxBivLen * strideU ∧
    (∀ j, j < vkAlgMaxBivLen → ∀ i, i < strideU →
      (lenV ≤ j ∨ lenU ≤ i) → (grid.getD (j * strideU + i) default).len = 0) ∧
    poly = vkSsiGridToPoly2 st.limbs lenU lenV strideU grid ∧
    loadVal m i64 p = some cPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 lenU) ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 lenV) ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 strideU) ∧
    ∀ (idx : Nat) (hidx : idx < grid.length),
      VkSsiNumInArena st (grid[idx]'hidx) ∧
      VkSsiNumRoAt (cPtr + BitVec.ofNat 64 (32 * idx)) (grid[idx]'hidx) m

/-- Owned `BrepVkSsiProjScratch` (`32 B` header + `nums[numsCap]` + `polys[polysCap]`). -/
@[expose] public def VkSsiProjScrAt (scrPtr : BitVec 64) : Mem 64 → Prop :=
  fun m =>
    ∃ (numsPtr polysPtr : BitVec 64) (nCap pCap : Nat),
      2048 ≤ nCap ∧ nCap ≤ vkAlgMaxCount ∧
      12 ≤ pCap ∧ pCap ≤ vkAlgMaxCount ∧
      (array64 scrPtr
        [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       VkSsiWordSlots numsPtr (4 * nCap) ⋆
       VkSsiWordSlots polysPtr (4 * pCap)) m

/-- Owned `BrepVkSsiProjScratch` with `polys[0..11]` wired to `nums[k*169 ..]` and carrying
exact `Option (lenU × lenV × VkAlgPoly2)` polynomial models per slot (`none` = uninitialized
slot, `some (lu, lv, poly)` = committed `VkSsiPoly2BufAt`). -/
@[expose] public def VkSsiProjScrSlotsAt (scrPtr : BitVec 64) (st : VkAlgArenaState)
    (slots : Nat → Option (Nat × Nat × VkAlgPoly2)) : Mem 64 → Prop :=
  fun m =>
    ∃ (numsPtr polysPtr : BitVec 64) (nCap pCap : Nat),
      2048 ≤ nCap ∧ nCap ≤ vkAlgMaxCount ∧
      12 ≤ pCap ∧ pCap ≤ vkAlgMaxCount ∧
      (array64 scrPtr
        [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun k acc =>
         let pK := polysPtr + BitVec.ofNat 64 (32 * k)
         let cK := numsPtr + BitVec.ofNat 64 (32 * (169 * k))
         (match slots k with
          | some (lu, lv, poly) => VkSsiPoly2BufAt pK cK 13 st lu lv poly
          | none => VkSsiPoly2BufSlot pK cK 13) ⋆ acc)
         emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12))) m

/-- Encode a 32-byte `BrepVkSsiProjResult` into `4` `u64` words. -/
@[expose] public def vkSsiProjResultWords (r : VkSsiProjResultModel) : List (BitVec 64) :=
  [BitVec.ofNat 64 r.curveClass, BitVec.ofNat 64 r.degU,
   BitVec.ofNat 64 r.degV, BitVec.ofNat 64 r.flags]

/-- Owned 32-byte `BrepVkSsiProjResult` at `p`. -/
@[expose] public def VkSsiProjResultAt (p : BitVec 64) (r : VkSsiProjResultModel) :
    Mem 64 → Prop :=
  array64 p (vkSsiProjResultWords r)

/-- Encode a 64-byte `BrepVkSsiJetOut` into `8` `u64` words. -/
@[expose] public def vkSsiJetOutWords (j : VkSsiJetOutModel) : List (BitVec 64) :=
  [BitVec.ofInt 64 j.fSgn, BitVec.ofInt 64 j.fuSgn, BitVec.ofInt 64 j.fvSgn,
   BitVec.ofInt 64 j.monoSgn, BitVec.ofInt 64 j.tanX, BitVec.ofInt 64 j.tanY,
   BitVec.ofInt 64 j.curvSgn, BitVec.ofNat 64 j.flags]

/-- Owned 64-byte `BrepVkSsiJetOut` at `p`. -/
@[expose] public def VkSsiJetOutAt (p : BitVec 64) (j : VkSsiJetOutModel) : Mem 64 → Prop :=
  array64 p (vkSsiJetOutWords j)

/-- Exact signed 64-bit representability (`[-2^63, 2^63 - 1]`). -/
@[expose] public def vkSsiInI64 (v : Int) : Prop :=
  -2 ^ 63 ≤ v ∧ v < 2 ^ 63

/-- Read-only 128-byte `BrepVkSsiSurf` at `p`. -/
@[expose] public def VkSsiSurfRoAt (p : BitVec 64) (s : VkSsiSurfModel) (m : Mem 64) : Prop :=
  s.surfId < 2 ^ 32 ∧ s.kind < 2 ^ 32 ∧ s.frameScale < 2 ^ 64 ∧
  vkSsiInI64 s.cx ∧ vkSsiInI64 s.cy ∧ vkSsiInI64 s.cz ∧
  vkSsiInI64 s.ux ∧ vkSsiInI64 s.uy ∧ vkSsiInI64 s.uz ∧
  vkSsiInI64 s.vx ∧ vkSsiInI64 s.vy ∧ vkSsiInI64 s.vz ∧
  vkSsiInI64 s.wx ∧ vkSsiInI64 s.wy ∧ vkSsiInI64 s.wz ∧
  vkSsiInI64 s.r1 ∧ vkSsiInI64 s.r2 ∧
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

/-- Read-only 32-byte `BrepVkSsiPt2Rat` at `p`. -/
@[expose] public def VkSsiPt2RatRoAt (p : BitVec 64) (pt : VkSsiPt2RatModel)
    (m : Mem 64) : Prop :=
  vkSsiInI64 pt.uNum ∧ pt.uDen < 2 ^ 64 ∧ vkSsiInI64 pt.vNum ∧ pt.vDen < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 pt.uNum) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 pt.uDen) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 pt.vNum) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 pt.vDen)

/-- Read-only flat array of `n` `k`-word (`8*k`-byte) records starting at `base`. -/
@[expose] public def VkSsiRoWordsAt (base : BitVec 64) (nWords : Nat) (m : Mem 64) : Prop :=
  nWords < 2 ^ 60 ∧
  ∀ i : Nat, i < nWords → ∃ v : BitVec 64, loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some v

/-- Read-only 32-byte `BrepVkSsiCritEvent` at `p`. -/
@[expose] public def VkSsiCritEventRoAt (p : BitVec 64) (e : VkSsiCritEventModel)
    (m : Mem 64) : Prop :=
  e.eventIdx < 2 ^ 64 ∧ vkSsiInI64 e.uNum ∧ e.uDen < 2 ^ 64 ∧ e.critKind < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 e.eventIdx) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 e.uNum) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 e.uDen) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 e.critKind)

/-- Read-only 64-byte `BrepVkSsiCritSlab` at `p`. -/
@[expose] public def VkSsiCritSlabRoAt (p : BitVec 64) (s : VkSsiCritSlabModel)
    (m : Mem 64) : Prop :=
  s.slabId < 2 ^ 64 ∧ s.uLoIdx < 2 ^ 64 ∧ s.uHiIdx < 2 ^ 64 ∧
  s.branchFirst < 2 ^ 64 ∧ s.branchCnt < 2 ^ 64 ∧
  vkSsiInI64 s.lcVSgn ∧ vkSsiInI64 s.discVSgn ∧ s.flags < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 s.slabId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 s.uLoIdx) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 s.uHiIdx) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 s.branchFirst) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 s.branchCnt) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 s.lcVSgn) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 s.discVSgn) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 s.flags)

/-- Read-only 128-byte `BrepVkSsiBranchSample` at `p`. -/
@[expose] public def VkSsiBranchSampleRoAt (p : BitVec 64) (b : VkSsiBranchSampleModel)
    (m : Mem 64) : Prop :=
  b.curveId < 2 ^ 64 ∧ b.slabId < 2 ^ 64 ∧ b.branchRank < 2 ^ 64 ∧
  b.vLoId < 2 ^ 64 ∧ b.vHiId < 2 ^ 64 ∧ vkSsiInI64 b.vMidNum ∧ b.vMidDen < 2 ^ 64 ∧
  vkSsiInI64 b.dfDu ∧ vkSsiInI64 b.dfDv ∧
  vkSsiInI64 b.tanLoX ∧ vkSsiInI64 b.tanLoY ∧ vkSsiInI64 b.curvLo ∧
  vkSsiInI64 b.tanHiX ∧ vkSsiInI64 b.tanHiY ∧ vkSsiInI64 b.curvHi ∧ b.flags < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 b.curveId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 b.slabId) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 b.branchRank) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 b.vLoId) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 b.vHiId) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 b.vMidNum) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 b.vMidDen) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 b.dfDu) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 b.dfDv) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 b.tanLoX) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 b.tanLoY) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 b.curvLo) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 b.tanHiX) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 b.tanHiY) ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofInt 64 b.curvHi) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofNat 64 b.flags)

/-- Encode a 128-byte `BrepVkSsiArc` into `16` `u64` words. -/
@[expose] public def vkSsiArcWords (a : VkSsiArcModel) : List (BitVec 64) :=
  [ BitVec.ofNat 64 a.curveId, BitVec.ofNat 64 a.uLoIdx, BitVec.ofNat 64 a.uHiIdx
  , BitVec.ofNat 64 a.branchRank, BitVec.ofNat 64 a.vLoId, BitVec.ofNat 64 a.vHiId
  , BitVec.ofInt 64 a.orient, BitVec.ofInt 64 a.tanX, BitVec.ofInt 64 a.tanY
  , BitVec.ofInt 64 a.curvK, BitVec.ofInt 64 a.tanHiX, BitVec.ofInt 64 a.tanHiY
  , BitVec.ofInt 64 a.curvHiK, BitVec.ofInt 64 a.vMidNum, BitVec.ofNat 64 a.vMidDen
  , BitVec.ofNat 64 a.flags ]

/-- Owned 128-byte `BrepVkSsiArc` at `p`. -/
@[expose] public def VkSsiArcAt (p : BitVec 64) (a : VkSsiArcModel) : Mem 64 → Prop :=
  array64 p (vkSsiArcWords a)

/-- Read-only typed `BrepVkSsiDecompIn` header + backing event/slab/sample arrays. -/
@[expose] public def VkSsiDecompInRoAt (inpPtr : BitVec 64)
    (evs : List VkSsiCritEventModel) (sls : List VkSsiCritSlabModel)
    (smps : List VkSsiBranchSampleModel) (nv fl : Nat) (m : Mem 64) : Prop :=
  ∃ (evsPtr slsPtr smpPtr : BitVec 64),
    evs.length < 2 ^ 64 ∧ sls.length < 2 ^ 64 ∧ smps.length < 2 ^ 64 ∧
    nv < 2 ^ 64 ∧ fl < 2 ^ 64 ∧
    loadVal m i64 inpPtr = some evsPtr ∧
    loadVal m i64 (inpPtr + 8#64) = some (BitVec.ofNat 64 evs.length) ∧
    loadVal m i64 (inpPtr + 16#64) = some slsPtr ∧
    loadVal m i64 (inpPtr + 24#64) = some (BitVec.ofNat 64 sls.length) ∧
    loadVal m i64 (inpPtr + 32#64) = some smpPtr ∧
    loadVal m i64 (inpPtr + 40#64) = some (BitVec.ofNat 64 smps.length) ∧
    loadVal m i64 (inpPtr + 48#64) = some (BitVec.ofNat 64 nv) ∧
    loadVal m i64 (inpPtr + 56#64) = some (BitVec.ofNat 64 fl) ∧
    (evsPtr ≠ 0#64 → evs.length ≤ vkSsiMaxEvents →
      ∀ (i : Nat) (hi : i < evs.length),
        VkSsiCritEventRoAt (evsPtr + BitVec.ofNat 64 (32 * i)) (evs[i]'hi) m) ∧
    (slsPtr ≠ 0#64 → sls.length ≤ vkSsiMaxEvents →
      ∀ (i : Nat) (hi : i < sls.length),
        VkSsiCritSlabRoAt (slsPtr + BitVec.ofNat 64 (64 * i)) (sls[i]'hi) m) ∧
    (smpPtr ≠ 0#64 → smps.length ≤ vkSsiMaxArcs →
      ∀ (i : Nat) (hi : i < smps.length),
        VkSsiBranchSampleRoAt (smpPtr + BitVec.ofNat 64 (128 * i)) (smps[i]'hi) m)

/-- Owned `BrepVkSsiArrangeScr` exposing backing pointers (used by Stage 2 `sort_wire_stars`). -/
@[expose] public def VkSsiArrangeScrPtrsAt (scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv :
    BitVec 64) (vCap hCap : Nat) : Mem 64 → Prop :=
  fun m =>
    vCap ≤ vkAlgMaxCount ∧ hCap ≤ vkAlgMaxCount ∧
    (array64 scrPtr
      [ degPtr, offPtr, hcPtr, ufPtr, cmPtr
      , BitVec.ofNat 64 vCap, BitVec.ofNat 64 hCap, surfBv ] ⋆
     VkSsiWordSlots degPtr vCap ⋆
     VkSsiWordSlots offPtr vCap ⋆
     VkSsiWordSlots hcPtr hCap ⋆
     VkSsiWordSlots ufPtr vCap ⋆
     VkSsiWordSlots cmPtr vCap) m

/-- Read-only 64-byte `BrepVkSsiVert2` at `p`. -/
@[expose] public def VkSsiVert2RoAt (p : BitVec 64) (v : VkSsiVert2Model) (m : Mem 64) : Prop :=
  v.vertId < 2 ^ 64 ∧ v.uEventIdx < 2 ^ 64 ∧ vkSsiInI64 v.uNum ∧ v.uDen < 2 ^ 64 ∧
  vkSsiInI64 v.vNum ∧ v.vDen < 2 ^ 64 ∧ v.flags < 2 ^ 64 ∧ v.pad < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 v.vertId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 v.uEventIdx) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 v.uNum) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 v.uDen) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 v.vNum) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 v.vDen) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 v.flags) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 v.pad)

/-- Contiguous read-only `BrepVkSsiVert2[]` array starting at `base` (stride `64`). -/
@[expose] public def VkSsiVert2RoArrayAt (base : BitVec 64) (verts : List VkSsiVert2Model)
    (m : Mem 64) : Prop :=
  verts.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < verts.length),
    VkSsiVert2RoAt (base + BitVec.ofNat 64 (64 * i)) (verts[i]'hi) m

/-- Read-only 128-byte `BrepVkSsiArc` at `p`. -/
@[expose] public def VkSsiArcRoAt (p : BitVec 64) (a : VkSsiArcModel) (m : Mem 64) : Prop :=
  a.curveId < 2 ^ 64 ∧ a.uLoIdx < 2 ^ 64 ∧ a.uHiIdx < 2 ^ 64 ∧ a.branchRank < 2 ^ 64 ∧
  a.vLoId < 2 ^ 64 ∧ a.vHiId < 2 ^ 64 ∧ vkSsiInI64 a.orient ∧
  vkSsiInI64 a.tanX ∧ vkSsiInI64 a.tanY ∧ vkSsiInI64 a.curvK ∧
  vkSsiInI64 a.tanHiX ∧ vkSsiInI64 a.tanHiY ∧ vkSsiInI64 a.curvHiK ∧
  vkSsiInI64 a.vMidNum ∧ a.vMidDen < 2 ^ 64 ∧ a.flags < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 a.curveId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 a.uLoIdx) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 a.uHiIdx) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 a.branchRank) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 a.vLoId) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 a.vHiId) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 a.orient) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 a.tanX) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 a.tanY) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 a.curvK) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 a.tanHiX) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 a.tanHiY) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 a.curvHiK) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 a.vMidNum) ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofNat 64 a.vMidDen) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofNat 64 a.flags)

/-- Contiguous read-only `BrepVkSsiArc[]` array starting at `base` (stride `128`). -/
@[expose] public def VkSsiArcRoArrayAt (base : BitVec 64) (arcs : List VkSsiArcModel)
    (m : Mem 64) : Prop :=
  arcs.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < arcs.length),
    VkSsiArcRoAt (base + BitVec.ofNat 64 (128 * i)) (arcs[i]'hi) m

/-- Owned `u64[]` array of length `xs.length ≤ cap` plus trailing writable capacity slots. -/
@[expose] public def VkSsiU64CapArrayAt (base : BitVec 64) (xs : List Nat) (cap : Nat) :
    Mem 64 → Prop :=
  fun m =>
    xs.length ≤ cap ∧ cap ≤ vkAlgMaxCount ∧
    (VkSsiU64ArrayAt base xs ⋆
     VkSsiWordSlots (base + BitVec.ofNat 64 (8 * xs.length)) (cap - xs.length)) m

/-- Encode a 32-byte `BrepDcel2DHe` into `8` `u32` words. -/
@[expose] public def vkSsiDcelHeU32s (h : Dcel2DHeModel) : List (BitVec 32) :=
  [ BitVec.ofNat 32 h.vFrom, BitVec.ofNat 32 h.vTo, BitVec.ofNat 32 h.twin
  , BitVec.ofNat 32 h.next, BitVec.ofNat 32 h.prev, BitVec.ofNat 32 h.faceId
  , BitVec.ofNat 32 h.curveId, h.flags ]

/-- Exact `u32` field-range predicate for `Dcel2DHeModel`. -/
@[expose] public def vkSsiDcelHeInU32 (h : Dcel2DHeModel) : Prop :=
  h.vFrom < 2 ^ 32 ∧ h.vTo < 2 ^ 32 ∧ h.twin < 2 ^ 32 ∧ h.next < 2 ^ 32 ∧
  h.prev < 2 ^ 32 ∧ h.faceId < 2 ^ 32 ∧ h.curveId < 2 ^ 32

/-- Owned `BrepDcel2DHe[hes.length]` + trailing writable `heCap - hes.length` slots. -/
@[expose] public def VkSsiDcelHeArrayAt (base : BitVec 64) (hes : List Dcel2DHeModel)
    (heCap : Nat) : Mem 64 → Prop :=
  fun m =>
    hes.length ≤ heCap ∧ heCap ≤ vkAlgMaxCount ∧
    (∀ h ∈ hes, vkSsiDcelHeInU32 h) ∧
    (array (t := i32) base (hes.flatMap vkSsiDcelHeU32s) ⋆
     VkSsiU32Slots (base + BitVec.ofNat 64 (32 * hes.length)) (8 * (heCap - hes.length))) m

/-- Encode a 32-byte `BrepDcel2DCycle` into `8` `u32` words. -/
@[expose] public def vkSsiDcelCycU32s (c : Dcel2DCycleModel) : List (BitVec 32) :=
  [ BitVec.ofNat 32 c.faceId, BitVec.ofNat 32 c.repHe, BitVec.ofNat 32 c.cycleLen
  , BitVec.ofNat 32 c.orient, BitVec.ofNat 32 c.enclosedFace, c.flags
  , BitVec.ofNat 32 c.heOffset, BitVec.ofNat 32 c.compId ]

/-- Exact `u32` field-range predicate for `Dcel2DCycleModel`. -/
@[expose] public def vkSsiDcelCycInU32 (c : Dcel2DCycleModel) : Prop :=
  c.faceId < 2 ^ 32 ∧ c.repHe < 2 ^ 32 ∧ c.cycleLen < 2 ^ 32 ∧ c.orient < 2 ^ 32 ∧
  c.enclosedFace < 2 ^ 32 ∧ c.heOffset < 2 ^ 32 ∧ c.compId < 2 ^ 32

/-- Owned `BrepDcel2DCycle[cycles.length]` + trailing writable `cycCap - cycles.length` slots. -/
@[expose] public def VkSsiDcelCycArrayAt (base : BitVec 64) (cycles : List Dcel2DCycleModel)
    (cycCap : Nat) : Mem 64 → Prop :=
  fun m =>
    cycles.length ≤ cycCap ∧ cycCap ≤ vkAlgMaxCount ∧
    (∀ c ∈ cycles, vkSsiDcelCycInU32 c) ∧
    (array (t := i32) base (cycles.flatMap vkSsiDcelCycU32s) ⋆
     VkSsiU32Slots (base + BitVec.ofNat 64 (32 * cycles.length)) (8 * (cycCap - cycles.length))) m

/-- Encode a 64-byte `BrepDcel2DStarEntry` into `8` `u64` words. -/
@[expose] public def vkSsiDcelStarWords (s : Dcel2DStarEntryModel) : List (BitVec 64) :=
  [ BitVec.ofNat 64 s.vertId, BitVec.ofNat 64 s.heId, BitVec.ofNat 64 s.starFirst
  , BitVec.ofNat 64 s.starDeg, BitVec.ofInt 64 s.tx, BitVec.ofInt 64 s.ty
  , BitVec.ofInt 64 s.kappa, BitVec.ofNat 64 s.pad ]

/-- Exact 64-bit field-range predicate for `Dcel2DStarEntryModel`. -/
@[expose] public def vkSsiDcelStarInI64 (s : Dcel2DStarEntryModel) : Prop :=
  s.vertId < 2 ^ 64 ∧ s.heId < 2 ^ 64 ∧ s.starFirst < 2 ^ 64 ∧ s.starDeg < 2 ^ 64 ∧
  vkSsiInI64 s.tx ∧ vkSsiInI64 s.ty ∧ vkSsiInI64 s.kappa ∧ s.pad < 2 ^ 64

/-- Owned `BrepDcel2DStarEntry[stars.length]` + trailing writable `heCap - stars.length` slots. -/
@[expose] public def VkSsiDcelStarArrayAt (base : BitVec 64) (stars : List Dcel2DStarEntryModel)
    (heCap : Nat) : Mem 64 → Prop :=
  fun m =>
    stars.length ≤ heCap ∧ heCap ≤ vkAlgMaxCount ∧
    (∀ s ∈ stars, vkSsiDcelStarInI64 s) ∧
    (array64 base (stars.flatMap vkSsiDcelStarWords) ⋆
     VkSsiWordSlots (base + BitVec.ofNat 64 (64 * stars.length)) (8 * (heCap - stars.length))) m

/-- Encode a 32-byte `BrepDcel2DMergeEntry` into `8` `u32` words. -/
@[expose] public def vkSsiDcelFaceU32s (f : Dcel2DMergeEntryModel) : List (BitVec 32) :=
  [ BitVec.ofNat 32 f.faceId, BitVec.ofNat 32 f.inA, BitVec.ofNat 32 f.inB
  , BitVec.ofNat 32 f.kept, BitVec.ofNat 32 f.mergedFaceId, BitVec.ofNat 32 f.isUnbounded
  , BitVec.ofNat 32 f.surfId, BitVec.ofNat 32 f.orientBit ]

/-- Exact `u32` field-range predicate for `Dcel2DMergeEntryModel`. -/
@[expose] public def vkSsiDcelFaceInU32 (f : Dcel2DMergeEntryModel) : Prop :=
  f.faceId < 2 ^ 32 ∧ f.inA < 2 ^ 32 ∧ f.inB < 2 ^ 32 ∧ f.kept < 2 ^ 32 ∧
  f.mergedFaceId < 2 ^ 32 ∧ f.isUnbounded < 2 ^ 32 ∧ f.surfId < 2 ^ 32 ∧ f.orientBit < 2 ^ 32

/-- Owned `BrepDcel2DMergeEntry[faces.length]` + trailing `faceCap - faces.length` slots. -/
@[expose] public def VkSsiDcelFaceArrayAt (base : BitVec 64) (faces : List Dcel2DMergeEntryModel)
    (faceCap : Nat) : Mem 64 → Prop :=
  fun m =>
    faces.length ≤ faceCap ∧ faceCap ≤ vkAlgMaxCount ∧
    (∀ f ∈ faces, vkSsiDcelFaceInU32 f) ∧
    (array (t := i32) base (faces.flatMap vkSsiDcelFaceU32s) ⋆
     VkSsiU32Slots (base + BitVec.ofNat 64 (32 * faces.length)) (8 * (faceCap - faces.length))) m

/-- Encode a 64-byte `BrepDcel2DEuler` into `8` `u64` words. -/
@[expose] public def vkSsiDcelEulerWords (eu : Dcel2DEulerModel) : List (BitVec 64) :=
  [ BitVec.ofNat 64 eu.nVerts, BitVec.ofNat 64 eu.nHe, BitVec.ofNat 64 eu.nFaces
  , BitVec.ofNat 64 eu.nCycles, BitVec.ofNat 64 eu.nComponents
  , BitVec.ofNat 64 eu.pad0, BitVec.ofNat 64 eu.pad1, BitVec.ofNat 64 eu.pad2 ]

/-- Exact `u64` field-range predicate for `Dcel2DEulerModel`. -/
@[expose] public def vkSsiDcelEulerInU64 (eu : Dcel2DEulerModel) : Prop :=
  eu.nVerts < 2 ^ 64 ∧ eu.nHe < 2 ^ 64 ∧ eu.nFaces < 2 ^ 64 ∧ eu.nCycles < 2 ^ 64 ∧
  eu.nComponents < 2 ^ 64 ∧ eu.pad0 < 2 ^ 64 ∧ eu.pad1 < 2 ^ 64 ∧ eu.pad2 < 2 ^ 64

/-- Owned 64-byte `BrepDcel2DEuler` at `p`. -/
@[expose] public def VkSsiDcelEulerAt (p : BitVec 64) (eu : Dcel2DEulerModel) : Mem 64 → Prop :=
  fun m => vkSsiDcelEulerInU64 eu ∧ array64 p (vkSsiDcelEulerWords eu) m

/-- Owned `BrepVkSsiArrangeOut` 64-byte header only (buffers framed separately per stage). -/
@[expose] public def VkSsiArrangeOutHdrAt (outPtr euPtr hesPtr cycPtr starsPtr facPtr : BitVec 64)
    (heCap cycCap faceCap : Nat) : Mem 64 → Prop :=
  fun m =>
    heCap ≤ vkAlgMaxCount ∧ cycCap ≤ vkAlgMaxCount ∧ faceCap ≤ vkAlgMaxCount ∧
    array64 outPtr
      [ euPtr, hesPtr, cycPtr, starsPtr, facPtr
      , BitVec.ofNat 64 heCap, BitVec.ofNat 64 cycCap, BitVec.ofNat 64 faceCap ] m

/-- Owned `BrepVkSsiArrangeScr` 64-byte header only (scratch buffers framed per stage). -/
@[expose] public def VkSsiArrangeScrHdrAt (scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv :
    BitVec 64) (vCap hCap : Nat) : Mem 64 → Prop :=
  fun m =>
    vCap ≤ vkAlgMaxCount ∧ hCap ≤ vkAlgMaxCount ∧
    array64 scrPtr
      [ degPtr, offPtr, hcPtr, ufPtr, cmPtr
      , BitVec.ofNat 64 vCap, BitVec.ofNat 64 hCap, surfBv ] m

/-! ## 2. Layer 1 Specs (`VkBigInt` & `VkPoly2` Micro-Kernel, `8` Internal Fns) -/

/-- 1. [Tier 1] `brep_vkssi_bi_from_i64(arena, val, out) -> {1, 5}` exact signed `i64` encode. -/
@[expose] public def brepVkSsiBiFromI64Spec : Spec [i64, i64, i64] [i64] :=
  fun (arenaPtr, valBv, outPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (R : Mem 64 → Prop),
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiNumSlot outPtr ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ res : VkAlgNumModel,
          VkSsiNumInArena st' res ∧
          vkAlgNumVal st'.limbs res = valBv.toInt ∧
          (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiNumAt outPtr res ⋆ R) m') →
        (rc = 5#64 → st' = st ∧ m' = m) →
        Q (rc, ()) m'

/-- 2. [Tier 1] `brep_vkssi_bi_cmp_mag(limbs, off_a, len_a, off_b, len_b) -> {-1, 0, +1}`. -/
@[expose] public def brepVkSsiBiCmpMagSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (limbsPtr, offABv, lenABv, offBBv, lenBBv, ()) m Q _ =>
    ∃ (limbs : List Nat),
      VkSsiU64RoArrayAt limbsPtr limbs m ∧
      let na : VkAlgNumModel := ⟨offABv.toNat, lenABv.toNat, 0, 0⟩
      let nb : VkAlgNumModel := ⟨offBBv.toNat, lenBBv.toNat, 0, 0⟩
      VkAlgNumWf limbs na ∧ VkAlgNumWf limbs nb ∧
      let va := vkAlgLimbsVal (vkAlgNumSlice limbs na)
      let vb := vkAlgLimbsVal (vkAlgNumSlice limbs nb)
      Q (BitVec.ofInt 64 (vkAlgIntSign ((va : Int) - (vb : Int))), ()) m

/-- 3. [Tier 1] `brep_vkssi_bi_add_sub(arena, a, b, flip_b, out) -> {1, 5}` (allows aliasing):
exact integer sum/difference `vkAlgNumVal st'.limbs res = va ± vb`. -/
@[expose] public def brepVkSsiBiAddSubSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, flipBv, outPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (a b : VkAlgNumModel)
      (R : Mem 64 → Prop),
      VkSsiNumInArena st a ∧ VkSsiNumInArena st b ∧
      VkSsiNumRoAt aPtr a m ∧ VkSsiNumRoAt bPtr b m ∧
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiNumSlot outPtr ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ res : VkAlgNumModel,
          VkSsiNumInArena st' res ∧
          vkAlgNumVal st'.limbs res =
            (if flipBv = 0#64 then vkAlgNumVal st.limbs a + vkAlgNumVal st.limbs b
             else vkAlgNumVal st.limbs a - vkAlgNumVal st.limbs b) ∧
          (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiNumAt outPtr res ⋆ R) m') →
        (rc = 5#64 → st' = st ∧ m' = m) →
        Q (rc, ()) m'

/-- 4. [Tier 1] `brep_vkssi_bi_mul(arena, a, b, out) -> {1, 5}` (allows aliasing `out == a/b`):
exact integer product `vkAlgNumVal st'.limbs res = va * vb`. -/
@[expose] public def brepVkSsiBiMulSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, outPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (a b : VkAlgNumModel)
      (R : Mem 64 → Prop),
      VkSsiNumInArena st a ∧ VkSsiNumInArena st b ∧
      VkSsiNumRoAt aPtr a m ∧ VkSsiNumRoAt bPtr b m ∧
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiNumSlot outPtr ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ res : VkAlgNumModel,
          VkSsiNumInArena st' res ∧
          vkAlgNumVal st'.limbs res = vkAlgNumVal st.limbs a * vkAlgNumVal st.limbs b ∧
          (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiNumAt outPtr res ⋆ R) m') →
        (rc = 5#64 → st' = st ∧ m' = m) →
        Q (rc, ()) m'

/-- 5. [Tier 1] `brep_vkssi_poly2_zero(p, stride_u) -> BREP_OK`: exact zero polynomial
`lenU = 0 ∧ lenV = 0 ∧ poly = []` (`eval = 0`). -/
@[expose] public def brepVkSsiPoly2ZeroSpec : Spec [i64, i64] [i64] :=
  fun (pPtr, suBv, ()) m Q _ =>
    ∃ (cPtr : BitVec 64) (st : VkAlgArenaState) (R : Mem 64 → Prop),
      suBv.toNat ≤ vkAlgMaxBivLen ∧ st.Wf ∧
      (VkSsiPoly2BufSlot pPtr cPtr suBv.toNat ⋆ R) m ∧
      ∀ m', (VkSsiPoly2BufAt pPtr cPtr suBv.toNat st 0 0 [] ⋆ R) m' →
        (∀ u v : CReal, vkAlgEvalPoly2Real [] u v = (0 : CReal)) →
        Q (1#64, ()) m'

/-- 6. [Tier 1] `brep_vkssi_poly2_trim(p) -> BREP_OK`: canonical trimmed `(lenU', lenV')`
preserving exact coefficients & `vkAlgEvalPoly2Real` while removing zero high rows/cols. -/
@[expose] public def brepVkSsiPoly2TrimSpec : Spec [i64] [i64] :=
  fun (pPtr, ()) m Q _ =>
    ∃ (cPtr : BitVec 64) (strideU lenU lenV : Nat) (poly : VkAlgPoly2)
      (st : VkAlgArenaState) (R : Mem 64 → Prop),
      st.Wf ∧
      (VkSsiPoly2BufAt pPtr cPtr strideU st lenU lenV poly ⋆ R) m ∧
      ∀ (lenU' lenV' : Nat) (poly' : VkAlgPoly2) (m' : Mem 64),
        VkSsiPoly2Trimmed lenU' lenV' poly' →
        (∀ j i, vkSsiPoly2Coeff poly' j i = vkSsiPoly2Coeff poly j i) →
        (∀ u v : CReal, vkAlgEvalPoly2Real poly' u v = vkAlgEvalPoly2Real poly u v) →
        (VkSsiPoly2BufAt pPtr cPtr strideU st lenU' lenV' poly' ⋆ R) m' →
        Q (1#64, ()) m'

/-- 7. [Tier 1] `brep_vkssi_poly2_add_scale(arena, dst, src, scale_i64, flip) -> {1, 5}`:
exact bivariate linear combination `eval(dst') = eval(dst) ± scale * eval(src)`. -/
@[expose] public def brepVkSsiPoly2AddScaleSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, dstPtr, srcPtr, scaleBv, flipBv, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr dstCPtr : BitVec 64) (dstSu dLu dLv sLu sLv : Nat)
      (polyDst polySrc : VkAlgPoly2) (st : VkAlgArenaState) (R : Mem 64 → Prop),
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
       VkSsiPoly2BufAt dstPtr dstCPtr dstSu st dLu dLv polyDst ⋆ R) m ∧
      (∀ mR, R mR → VkSsiPoly2RoAt srcPtr st sLu sLv polySrc mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ (dLu' dLv' : Nat) (polyDst' : VkAlgPoly2),
          let sInt : Int := if flipBv = 0#64 then scaleBv.toInt else -scaleBv.toInt
          (∀ j i, vkSsiPoly2Coeff polyDst' j i =
            vkSsiPoly2Coeff polyDst j i + sInt * vkSsiPoly2Coeff polySrc j i) ∧
          (∀ u v : CReal, vkAlgEvalPoly2Real polyDst' u v =
            vkAlgEvalPoly2Real polyDst u v +
              CReal.ofRat (sInt : Rat) * vkAlgEvalPoly2Real polySrc u v) ∧
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
           VkSsiPoly2BufAt dstPtr dstCPtr dstSu st' dLu' dLv' polyDst' ⋆ R) m') →
        (rc = 5#64 →
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
           VkSsiPoly2BufSlot dstPtr dstCPtr dstSu ⋆ R) m') →
        Q (rc, ()) m'

/-- 8. [Tier 1] `brep_vkssi_poly2_mul(arena, a, b, out) -> {1, 5}` (allows `a == b`):
exact trimmed bivariate product `eval(out) = eval(a) * eval(b)`. -/
@[expose] public def brepVkSsiPoly2MulSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, outPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr outCPtr : BitVec 64) (outSu aLu aLv bLu bLv : Nat)
      (polyA polyB : VkAlgPoly2) (st : VkAlgArenaState) (R : Mem 64 → Prop),
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
       VkSsiPoly2BufSlot outPtr outCPtr outSu ⋆ R) m ∧
      (∀ mR, R mR →
        VkSsiPoly2RoAt aPtr st aLu aLv polyA mR ∧
        VkSsiPoly2RoAt bPtr st bLu bLv polyB mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ (oLu oLv : Nat) (polyOut : VkAlgPoly2),
          VkSsiPoly2Trimmed oLu oLv polyOut ∧
          (∀ u v : CReal, vkAlgEvalPoly2Real polyOut u v =
            vkAlgEvalPoly2Real polyA u v * vkAlgEvalPoly2Real polyB u v) ∧
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
           VkSsiPoly2BufAt outPtr outCPtr outSu st' oLu oLv polyOut ⋆ R) m') →
        (rc = 5#64 →
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
           VkSsiPoly2BufSlot outPtr outCPtr outSu ⋆ R) m') →
        Q (rc, ()) m'

/-! ## 3. Layer 2 Specs (Analytic SSI Projection & Derivative Jet, `8` Fns) -/

/-- 9. [Tier 1, EXPORT] `brep_vkssi_check_surf(s) -> 1 iff VkSsiSurfValid s, else 3`. -/
@[expose] public def brepVkSsiCheckSurfSpec : Spec [i64] [i64] :=
  fun (sPtr, ()) m Q _ =>
    (sPtr = 0#64 ∧ Q (3#64, ()) m) ∨
    (sPtr ≠ 0#64 ∧ ∃ s : VkSsiSurfModel,
      VkSsiSurfRoAt sPtr s m ∧
      ∀ rc : BitVec 64,
        ((rc = 1#64 ∧ VkSsiSurfValid s) ∨ (rc = 3#64 ∧ ¬ VkSsiSurfValid s)) →
        Q (rc, ()) m)

/-- 10a. [Tier 1] `brep_vkssi_build_local_chart(arena, sa, scr) -> {1, 5}`:
builds `polys[4..7]` evaluating identically to `vkSsiLocalChartHom sa u v`. -/
@[expose] public def brepVkSsiBuildLocalChartSpec : Spec [i64, i64, i64] [i64] :=
  fun (arenaPtr, saPtr, scrPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (sa : VkSsiSurfModel)
      (R : Mem 64 → Prop),
      VkSsiSurfValid sa ∧
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
       VkSsiProjScrSlotsAt scrPtr st (fun _ => none) ⋆ R) m ∧
      (∀ mR, R mR → VkSsiSurfRoAt saPtr sa mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 →
          ∃ (lu4 lv4 lu5 lv5 lu6 lv6 lu7 lv7 : Nat) (p4 p5 p6 p7 : VkAlgPoly2),
            (∀ u v : CReal,
              (vkAlgEvalPoly2Real p4 u v, vkAlgEvalPoly2Real p5 u v,
               vkAlgEvalPoly2Real p6 u v, vkAlgEvalPoly2Real p7 u v) =
              vkSsiLocalChartHom sa u v) ∧
            (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
             VkSsiProjScrSlotsAt scrPtr st' (fun k =>
               if k = 4 then some (lu4, lv4, p4)
               else if k = 5 then some (lu5, lv5, p5)
               else if k = 6 then some (lu6, lv6, p6)
               else if k = 7 then some (lu7, lv7, p7)
               else none) ⋆ R) m') →
        (rc = 5#64 →
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiProjScrAt scrPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 10b. [Tier 1] `brep_vkssi_build_chart_polys(arena, sa, scr) -> {1, 5}`:
builds `polys[0..3]` evaluating identically to `vkSsiChartHomReal sa u v`. -/
@[expose] public def brepVkSsiBuildChartPolysSpec : Spec [i64, i64, i64] [i64] :=
  fun (arenaPtr, saPtr, scrPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (sa : VkSsiSurfModel)
      (R : Mem 64 → Prop),
      VkSsiSurfValid sa ∧
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
       VkSsiProjScrSlotsAt scrPtr st (fun _ => none) ⋆ R) m ∧
      (∀ mR, R mR → VkSsiSurfRoAt saPtr sa mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 →
          ∃ (lu0 lv0 lu1 lv1 lu2 lv2 lu3 lv3 : Nat) (p0 p1 p2 p3 : VkAlgPoly2),
            (∀ u v : CReal,
              (vkAlgEvalPoly2Real p0 u v, vkAlgEvalPoly2Real p1 u v,
               vkAlgEvalPoly2Real p2 u v, vkAlgEvalPoly2Real p3 u v) =
              vkSsiChartHomReal sa u v) ∧
            (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
             VkSsiProjScrSlotsAt scrPtr st' (fun k =>
               if k = 0 then some (lu0, lv0, p0)
               else if k = 1 then some (lu1, lv1, p1)
               else if k = 2 then some (lu2, lv2, p2)
               else if k = 3 then some (lu3, lv3, p3)
               else none) ⋆ R) m') →
        (rc = 5#64 →
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiProjScrAt scrPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 11a. [Tier 1] `brep_vkssi_eval_local_lin(arena, sb, scr) -> {1, 5}`:
builds `polys[7..9]` evaluating identically to `vkSsiEvalLocalLinReal sb` on `polys[0..3]`. -/
@[expose] public def brepVkSsiEvalLocalLinSpec : Spec [i64, i64, i64] [i64] :=
  fun (arenaPtr, sbPtr, scrPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (sb : VkSsiSurfModel)
      (lu0 lv0 lu1 lv1 lu2 lv2 lu3 lv3 : Nat) (p0 p1 p2 p3 : VkAlgPoly2) (R : Mem 64 → Prop),
      VkSsiSurfValid sb ∧
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
       VkSsiProjScrSlotsAt scrPtr st (fun k =>
         if k = 0 then some (lu0, lv0, p0)
         else if k = 1 then some (lu1, lv1, p1)
         else if k = 2 then some (lu2, lv2, p2)
         else if k = 3 then some (lu3, lv3, p3)
         else none) ⋆ R) m ∧
      (∀ mR, R mR → VkSsiSurfRoAt sbPtr sb mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 →
          ∃ (lu7 lv7 lu8 lv8 lu9 lv9 : Nat) (p7 p8 p9 : VkAlgPoly2),
            (∀ u v : CReal,
              (vkAlgEvalPoly2Real p7 u v, vkAlgEvalPoly2Real p8 u v,
               vkAlgEvalPoly2Real p9 u v) =
              vkSsiEvalLocalLinReal sb (vkAlgEvalPoly2Real p0 u v) (vkAlgEvalPoly2Real p1 u v)
                (vkAlgEvalPoly2Real p2 u v) (vkAlgEvalPoly2Real p3 u v)) ∧
            (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
             VkSsiProjScrSlotsAt scrPtr st' (fun k =>
               if k = 0 then some (lu0, lv0, p0)
               else if k = 1 then some (lu1, lv1, p1)
               else if k = 2 then some (lu2, lv2, p2)
               else if k = 3 then some (lu3, lv3, p3)
               else if k = 7 then some (lu7, lv7, p7)
               else if k = 8 then some (lu8, lv8, p8)
               else if k = 9 then some (lu9, lv9, p9)
               else none) ⋆ R) m') →
        (rc = 5#64 →
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiProjScrAt scrPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 11b. [Tier 1] `brep_vkssi_eval_implicit_poly(arena, sb, scr, out_poly) -> {1, 5}`:
emits exact trimmed `out_poly` evaluating identically to `vkSsiEvalImplicitOfHomReal sb` on
`polys[0..3]`. -/
@[expose] public def brepVkSsiEvalImplicitPolySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, sbPtr, scrPtr, outPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr outCPtr : BitVec 64) (st : VkAlgArenaState) (sb : VkSsiSurfModel)
      (lu0 lv0 lu1 lv1 lu2 lv2 lu3 lv3 : Nat) (p0 p1 p2 p3 : VkAlgPoly2) (R : Mem 64 → Prop),
      VkSsiSurfValid sb ∧
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
       VkSsiProjScrSlotsAt scrPtr st (fun k =>
         if k = 0 then some (lu0, lv0, p0)
         else if k = 1 then some (lu1, lv1, p1)
         else if k = 2 then some (lu2, lv2, p2)
         else if k = 3 then some (lu3, lv3, p3)
         else none) ⋆
       VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆ R) m ∧
      (∀ mR, R mR → VkSsiSurfRoAt sbPtr sb mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 →
          ∃ (oLu oLv : Nat) (polyOut : VkAlgPoly2),
            VkSsiPoly2Trimmed oLu oLv polyOut ∧
            (∀ u v : CReal, vkAlgEvalPoly2Real polyOut u v =
              vkSsiEvalImplicitOfHomReal sb (vkAlgEvalPoly2Real p0 u v)
                (vkAlgEvalPoly2Real p1 u v) (vkAlgEvalPoly2Real p2 u v)
                (vkAlgEvalPoly2Real p3 u v)) ∧
            (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
             VkSsiProjScrAt scrPtr ⋆
             VkSsiPoly2BufAt outPtr outCPtr 13 st' oLu oLv polyOut ⋆ R) m') →
        (rc = 5#64 →
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
           VkSsiProjScrAt scrPtr ⋆
           VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆ R) m') →
        Q (rc, ()) m'

/-- 12. [Tier 1, EXPORT] `brep_vkssi_project_pair_to_chart`: exact 25-pair UV curve projection
directly bridging `byteSem` memory output to `vkSsiProjectEvalReal` & `vkSsi_implicit_curve_exact`
(`eval(out_poly, u, v) = 0 ↔ vkSsiImplicitReal sb (vkSsiChartPtReal sa u v) = 0`) and exact
`out_info` metadata `vkSsiProjResultOfDims`. -/
@[expose] public def brepVkSsiProjectPairToChartSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, saPtr, sbPtr, outPtr, infoPtr, scrPtr, ()) m Q _ =>
    ((arenaPtr = 0#64 ∨ saPtr = 0#64 ∨ sbPtr = 0#64 ∨
      outPtr = 0#64 ∨ infoPtr = 0#64 ∨ scrPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (arenaPtr ≠ 0#64 ∧ saPtr ≠ 0#64 ∧ sbPtr ≠ 0#64 ∧
     outPtr ≠ 0#64 ∧ infoPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
     ∃ (limbsPtr tmpPtr outCPtr : BitVec 64) (outSu : Nat)
       (st : VkAlgArenaState) (sa sb : VkSsiSurfModel) (R : Mem 64 → Prop),
       limbsPtr ≠ 0#64 ∧ tmpPtr ≠ 0#64 ∧ outCPtr ≠ 0#64 ∧
       (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
        VkSsiPoly2BufSlot outPtr outCPtr outSu ⋆
        VkSsiWordSlots infoPtr 4 ⋆
        VkSsiProjScrAt scrPtr ⋆ R) m ∧
       (∀ mR, R mR → VkSsiSurfRoAt saPtr sa mR ∧ VkSsiSurfRoAt sbPtr sb mR) ∧
       ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
         vkSsiStatusOk rc → st'.Wf → st.Extends st' →
         (rc = 1#64 →
           VkSsiSurfValid sa ∧ VkSsiSurfValid sb ∧ outSu = 13 ∧
           ∃ (oLu oLv : Nat) (polyOut : VkAlgPoly2),
             VkSsiPoly2Trimmed oLu oLv polyOut ∧
             (∀ u v : CReal, vkAlgEvalPoly2Real polyOut u v = vkSsiProjectEvalReal sa sb u v) ∧
             (∀ u v : CReal, vkAlgEvalPoly2Real polyOut u v = (0 : CReal) ↔
               vkSsiImplicitReal sb (vkSsiChartPtReal sa u v) = (0 : CReal)) ∧
             (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
              VkSsiPoly2BufAt outPtr outCPtr 13 st' oLu oLv polyOut ⋆
              VkSsiProjResultAt infoPtr (vkSsiProjResultOfDims oLu oLv) ⋆
              VkSsiProjScrAt scrPtr ⋆ R) m') →
         (rc ≠ 1#64 →
           (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
            VkSsiPoly2BufSlot outPtr outCPtr outSu ⋆
            VkSsiWordSlots infoPtr 4 ⋆
            VkSsiProjScrAt scrPtr ⋆ R) m') →
         Q (rc, ()) m')

/-- 13. [Tier 1] `brep_vkssi_eval_deriv_hom(arena, f, pt, ord_u, ord_v, out) -> {1, 5}`:
exact scaled homogeneous partial derivative value `vkSsiEvalDerivHomInt` and exact `CReal`
scaled derivative identity `u_d^{du} * v_d^{dv} * (∂^{ou+ov} F / ∂u^{ou} ∂v^{ov})(u, v)`. -/
@[expose] public def brepVkSsiEvalDerivHomSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, fPtr, ptPtr, ordUBv, ordVBv, outPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (lenU lenV : Nat) (poly : VkAlgPoly2)
      (pt : VkSsiPt2RatModel) (st : VkAlgArenaState) (R : Mem 64 → Prop),
      ordUBv.toNat ≤ 2 ∧ ordVBv.toNat ≤ 2 ∧
      0 < pt.uDen ∧ pt.uDen < 2 ^ 63 ∧ 0 < pt.vDen ∧ pt.vDen < 2 ^ 63 ∧
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
       VkSsiNumSlot outPtr ⋆
       VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ R) m ∧
      (∀ mR, R mR → VkSsiPoly2RoAt fPtr st lenU lenV poly mR ∧ VkSsiPt2RatRoAt ptPtr pt mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ res : VkAlgNumModel,
          VkSsiNumInArena st' res ∧
          vkAlgNumVal st'.limbs res =
            vkSsiEvalDerivHomInt poly lenU lenV pt.uNum (pt.uDen : Int) pt.vNum (pt.vDen : Int)
              ordUBv.toNat ordVBv.toNat ∧
          CReal.ofRat (vkAlgNumVal st'.limbs res : Rat) =
            vkAlgRealPow (CReal.ofRat ((pt.uDen : Int) : Rat)) (lenU - 1) *
            vkAlgRealPow (CReal.ofRat ((pt.vDen : Int) : Rat)) (lenV - 1) *
            vkAlgEvalPoly2Real (vkSsiPoly2Partial poly ordUBv.toNat ordVBv.toNat)
              (CReal.ofRat (pt.uNum : Rat) / CReal.ofRat ((pt.uDen : Int) : Rat))
              (CReal.ofRat (pt.vNum : Rat) / CReal.ofRat ((pt.vDen : Int) : Rat)) ∧
          (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
           VkSsiNumAt outPtr res ⋆
           VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ R) m') →
        (rc = 5#64 →
          (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
           VkSsiNumSlot outPtr ⋆
           VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ R) m') →
        Q (rc, ()) m'

/-- 14. [Tier 1, EXPORT] `brep_vkssi_eval_poly2_jet(arena, f, pt, out_jet) -> {1, 3, 5, 6}`:
exact signs, GCD-reduced tangent satisfying `Fu * tan_x + Fv * tan_y = 0`, and curvature sign
matching `vkSsiEvalPoly2JetRef`. -/
@[expose] public def brepVkSsiEvalPoly2JetSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, fPtr, ptPtr, jetPtr, ()) m Q _ =>
    ((arenaPtr = 0#64 ∨ fPtr = 0#64 ∨ ptPtr = 0#64 ∨ jetPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (arenaPtr ≠ 0#64 ∧ fPtr ≠ 0#64 ∧ ptPtr ≠ 0#64 ∧ jetPtr ≠ 0#64 ∧
     ∃ (limbsPtr tmpPtr : BitVec 64) (lenU lenV : Nat) (poly : VkAlgPoly2)
       (pt : VkSsiPt2RatModel) (st : VkAlgArenaState) (R : Mem 64 → Prop),
       limbsPtr ≠ 0#64 ∧ tmpPtr ≠ 0#64 ∧
       (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiWordSlots jetPtr 8 ⋆ R) m ∧
       (∀ mR, R mR → VkSsiPoly2RoAt fPtr st lenU lenV poly mR ∧ VkSsiPt2RatRoAt ptPtr pt mR) ∧
       ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
         vkSsiStatusOk rc → st'.Wf → st.Extends st' →
         (rc = 1#64 →
           let jet := vkSsiEvalPoly2JetRef poly lenU lenV pt
           let fu := vkSsiEvalDerivHomInt poly lenU lenV pt.uNum (pt.uDen : Int)
                       pt.vNum (pt.vDen : Int) 1 0
           let fv := vkSsiEvalDerivHomInt poly lenU lenV pt.uNum (pt.uDen : Int)
                       pt.vNum (pt.vDen : Int) 0 1
           1 ≤ pt.uDen ∧ pt.uDen ≤ vkSsiMaxCoordNat ∧
           1 ≤ pt.vDen ∧ pt.vDen ≤ vkSsiMaxCoordNat ∧
           vkSsiCoordOk pt.uNum ∧ vkSsiCoordOk pt.vNum ∧
           fu * jet.tanX + fv * jet.tanY = 0 ∧
           (fv ≠ 0 → 1 ≤ jet.tanX ∧ jet.tanX ≤ vkSsiMaxTan ∧ vkSsiTanOk jet.tanY ∧
             Nat.gcd jet.tanX.natAbs jet.tanY.natAbs = 1) ∧
           (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiJetOutAt jetPtr jet ⋆ R) m') →
         (rc ≠ 1#64 →
           (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiWordSlots jetPtr 8 ⋆ R) m') →
         Q (rc, ()) m')

/-! ## 4. Layer 3 Specs (Critical-Slab Monotone Arc Decomposition, `3` Fns) -/

/-- 15. [Tier 1] `brep_vkssi_rat_lt_i64(n1, d1, n2, d2) -> 1 iff n1/d1 < n2/d2` (`|n|,d ≤ 2^20`). -/
@[expose] public def brepVkSsiRatLtI64Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (n1Bv, d1Bv, n2Bv, d2Bv, ()) m Q _ =>
    let lhs := n1Bv * d2Bv
    let rhs := n2Bv * d1Bv
    let ret : BitVec 64 := if lhs.slt rhs then 1#64 else 0#64
    ((vkSsiTanOk n1Bv.toInt ∧ d1Bv.toNat ≤ 1048576 ∧
      vkSsiTanOk n2Bv.toInt ∧ d2Bv.toNat ≤ 1048576) →
     (ret = 1#64 ↔ vkSsiRatLt n1Bv.toInt d1Bv.toNat n2Bv.toInt d2Bv.toNat)) →
    Q (ret, ()) m

/-- 16a. [Tier 1] `brep_vkssi_emit_one_arc(cur, prev, s, b, nv, out_arc) -> {1, 3}`:
exact iff `rc = 1 ↔ VkSsiSampleValid cur prev s b nv`, emitting exact `vkSsiSampleToArc`. -/
@[expose] public def brepVkSsiEmitOneArcSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (curPtr, prevPtr, sBv, bBv, nvBv, outArcPtr, ()) m Q _ =>
    ∃ (cur prev : VkSsiBranchSampleModel) (R : Mem 64 → Prop),
      sBv.toNat + 1 < 2 ^ 64 ∧
      (0 < bBv.toNat → vkSsiCoordOk prev.vMidNum ∧ prev.vMidDen ≤ vkSsiMaxCoordNat) ∧
      (VkSsiWordSlots outArcPtr 16 ⋆ R) m ∧
      (∀ mR, R mR → VkSsiBranchSampleRoAt curPtr cur mR ∧ VkSsiBranchSampleRoAt prevPtr prev mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64) →
        (rc = 1#64 →
          VkSsiSampleValid cur prev sBv.toNat bBv.toNat nvBv.toNat ∧
          (VkSsiArcAt outArcPtr (vkSsiSampleToArc cur sBv.toNat (sBv.toNat + 1)) ⋆ R) m') →
        (rc = 3#64 →
          ¬ VkSsiSampleValid cur prev sBv.toNat bBv.toNat nvBv.toNat ∧ m' = m) →
        Q (rc, ()) m'

/-- 16b. [Tier 1, EXPORT] `brep_vkssi_decompose_monotone_arcs(inp, out_arcs, arcs_cap, out_n)`:
validates all critical events, slabs, and branch samples and emits exact
`vkSsiDecomposeMonotoneArcs smps` into `out_arcs[0..n-1]`. -/
@[expose] public def brepVkSsiDecomposeMonotoneArcsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (inpPtr, arcsPtr, arcsCapBv, outNPtr, ()) m Q _ =>
    ((inpPtr = 0#64 ∨ arcsPtr = 0#64 ∨ outNPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (inpPtr ≠ 0#64 ∧ arcsPtr ≠ 0#64 ∧ outNPtr ≠ 0#64 ∧
     ∃ (evs : List VkSsiCritEventModel) (sls : List VkSsiCritSlabModel)
       (smps : List VkSsiBranchSampleModel) (nv fl : Nat) (R : Mem 64 → Prop),
       arcsCapBv.toNat ≤ vkAlgMaxCount ∧
       (VkSsiWordSlots arcsPtr (16 * arcsCapBv.toNat) ⋆ VkSsiWordSlots outNPtr 1 ⋆ R) m ∧
       (∀ mR, R mR → VkSsiDecompInRoAt inpPtr evs sls smps nv fl mR) ∧
       ∀ (rc : BitVec 64) (m' : Mem 64),
         vkSsiStatusOk rc →
         (rc = 1#64 →
           VkSsiDecompInValid evs sls smps nv ∧ smps.length ≤ arcsCapBv.toNat ∧
           (array64 arcsPtr ((vkSsiDecomposeMonotoneArcs smps).flatMap vkSsiArcWords) ⋆
            VkSsiWordSlots (arcsPtr + BitVec.ofNat 64 (128 * smps.length))
              (16 * (arcsCapBv.toNat - smps.length)) ⋆
            cell64 outNPtr (BitVec.ofNat 64 smps.length) ⋆ R) m') →
         (rc ≠ 1#64 →
           (VkSsiWordSlots arcsPtr (16 * arcsCapBv.toNat) ⋆ VkSsiWordSlots outNPtr 1 ⋆ R) m') →
         Q (rc, ()) m')

/-! ## 5. Layer 4 Specs (Exact 2D Algebraic DCEL Arrangement Producer, `11` Fns) -/

/-- 17. [Tier 1, EXPORT] `brep_vkssi_angle_lt(tx1, ty1, k1, tx2, ty2, k2) -> 1 iff vkSsiAngleLt`. -/
@[expose] public def brepVkSsiAngleLtSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (tx1, ty1, k1, tx2, ty2, k2, ()) m Q _ =>
    ∀ ret : BitVec 64,
      (ret = 0#64 ∨ ret = 1#64) →
      (vkSsiTanOk tx1.toInt ∧ vkSsiTanOk ty1.toInt ∧ vkSsiTanOk k1.toInt ∧
       vkSsiTanOk tx2.toInt ∧ vkSsiTanOk ty2.toInt ∧ vkSsiTanOk k2.toInt →
       ((ret = 1#64 ∧ vkSsiAngleLt tx1.toInt ty1.toInt k1.toInt tx2.toInt ty2.toInt k2.toInt) ∨
        (ret = 0#64 ∧ ¬ vkSsiAngleLt tx1.toInt ty1.toInt k1.toInt tx2.toInt ty2.toInt k2.toInt))) →
      Q (ret, ()) m

/-- 18. [Tier 1, EXPORT] `brep_vkssi_right_angle_lt(tx1, ty1, k1, tx2, ty2, k2)`. -/
@[expose] public def brepVkSsiRightAngleLtSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (tx1, ty1, k1, tx2, ty2, k2, ()) m Q _ =>
    ∀ ret : BitVec 64,
      (ret = 0#64 ∨ ret = 1#64) →
      (vkSsiTanOk tx1.toInt ∧ vkSsiTanOk ty1.toInt ∧ vkSsiTanOk k1.toInt ∧
       vkSsiTanOk tx2.toInt ∧ vkSsiTanOk ty2.toInt ∧ vkSsiTanOk k2.toInt →
       ((ret = 1#64 ∧
           vkSsiRightAngleLt tx1.toInt ty1.toInt k1.toInt tx2.toInt ty2.toInt k2.toInt) ∨
        (ret = 0#64 ∧
           ¬ vkSsiRightAngleLt tx1.toInt ty1.toInt k1.toInt tx2.toInt ty2.toInt k2.toInt))) →
      Q (ret, ()) m

/-- 19. [Tier 1] `brep_vkssi_uf_find(parent, x, n_verts) -> vkSsiUfRoot parent n_verts x`:
exact union-find root equivalence (`parent'[r] = r` and `ufRoot parent' r = r` under
`VkSsiUfForest`, with `parent' = parent`). -/
@[expose] public def brepVkSsiUfFindSpec : Spec [i64, i64, i64] [i64] :=
  fun (parPtr, xBv, nvBv, ()) m Q _ =>
    ∃ (parent : List Nat) (R : Mem 64 → Prop),
      0 < nvBv.toNat ∧ nvBv.toNat ≤ vkSsiMaxVerts ∧ nvBv.toNat ≤ parent.length ∧
      (VkSsiU64ArrayAt parPtr parent ⋆ R) m ∧
      let r := vkSsiUfRoot parent nvBv.toNat xBv.toNat
      (r < nvBv.toNat ∧
       (VkSsiUfForest parent nvBv.toNat → xBv.toNat < nvBv.toNat →
         parent.getD r nvBv.toNat = r ∧ vkSsiUfRoot parent nvBv.toNat r = r)) →
      Q (BitVec.ofNat 64 r, ()) m

/-- 20a. [Tier 1] `brep_vkssi_dcel_init_twins(verts, nv, arcs, na, out, scr) -> {1, 3}`:
validates every vertex & arc and emits exact initial twins `vkSsiInitHes arcs`, vertex degrees
`vkSsiVertDegOfArcs arcs`, min-root UF forest `VkSsiUfForest`, and sentinel `comp_map`. -/
@[expose] public def brepVkSsiDcelInitTwinsSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (vPtr, nvBv, aPtr, naBv, outPtr, scrPtr, ()) m Q _ =>
    ∃ (euPtr hesPtr cycPtr starsPtr facPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64)
      (heCap cycCap faceCap vCap hCap : Nat)
      (verts : List VkSsiVert2Model) (arcs : List VkSsiArcModel) (R : Mem 64 → Prop),
      nvBv = BitVec.ofNat 64 verts.length ∧ naBv = BitVec.ofNat 64 arcs.length ∧
      2 ≤ verts.length ∧ verts.length ≤ vkSsiMaxVerts ∧
      2 ≤ arcs.length ∧ arcs.length ≤ vkSsiMaxArcs ∧
      2 * arcs.length ≤ heCap ∧ verts.length ≤ vCap ∧
      (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
       VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
       VkSsiU32Slots hesPtr (8 * heCap) ⋆
       VkSsiWordSlots degPtr vCap ⋆
       VkSsiWordSlots ufPtr vCap ⋆
       VkSsiWordSlots cmPtr vCap ⋆ R) m ∧
      (∀ mR, R mR → VkSsiVert2RoArrayAt vPtr verts mR ∧ VkSsiArcRoArrayAt aPtr arcs mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64) →
        (rc = 1#64 → ∃ (deg uf compMap : List Nat),
          VkSsiStage1TwinsOk verts arcs (vkSsiInitHes arcs) deg uf compMap ∧
          (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
           VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
           VkSsiDcelHeArrayAt hesPtr (vkSsiInitHes arcs) heCap ⋆
           VkSsiU64CapArrayAt degPtr deg vCap ⋆
           VkSsiU64CapArrayAt ufPtr uf vCap ⋆
           VkSsiU64CapArrayAt cmPtr compMap vCap ⋆ R) m') →
        (rc = 3#64 →
          (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
           VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
           VkSsiU32Slots hesPtr (8 * heCap) ⋆
           VkSsiWordSlots degPtr vCap ⋆
           VkSsiWordSlots ufPtr vCap ⋆
           VkSsiWordSlots cmPtr vCap ⋆ R) m') →
        Q (rc, ()) m'

/-- 20b. [Tier 1] `brep_vkssi_dcel_build_twins_stars(verts, nv, arcs, na, out, scr)`:
emits exact Stage-1 twins `vkSsiInitHes arcs`, dense component map `comp_map[v] < n_components`,
exact prefix-summed vertex stars `VkSsiPreStarsOk` (bijection on `[0, 2*na)`), and `eu`. -/
@[expose] public def brepVkSsiDcelBuildTwinsStarsSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (vPtr, nvBv, aPtr, naBv, outPtr, scrPtr, ()) m Q _ =>
    ∃ (euPtr hesPtr cycPtr starsPtr facPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64)
      (heCap cycCap faceCap vCap hCap : Nat)
      (verts : List VkSsiVert2Model) (arcs : List VkSsiArcModel) (R : Mem 64 → Prop),
      nvBv = BitVec.ofNat 64 verts.length ∧ naBv = BitVec.ofNat 64 arcs.length ∧
      2 ≤ verts.length ∧ verts.length ≤ vkSsiMaxVerts ∧
      2 ≤ arcs.length ∧ arcs.length ≤ vkSsiMaxArcs ∧
      2 * arcs.length ≤ heCap ∧ verts.length ≤ vCap ∧
      (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
       VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
       VkSsiWordSlots euPtr 8 ⋆
       VkSsiU32Slots hesPtr (8 * heCap) ⋆
       VkSsiWordSlots starsPtr (8 * heCap) ⋆
       VkSsiWordSlots degPtr vCap ⋆
       VkSsiWordSlots offPtr vCap ⋆
       VkSsiWordSlots ufPtr vCap ⋆
       VkSsiWordSlots cmPtr vCap ⋆ R) m ∧
      (∀ mR, R mR → VkSsiVert2RoArrayAt vPtr verts mR ∧ VkSsiArcRoArrayAt aPtr arcs mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        vkSsiStatusOk rc →
        (rc = 1#64 →
          ∃ (eu : Dcel2DEulerModel) (stars : List Dcel2DStarEntryModel)
            (deg off compMap : List Nat),
            (∀ (v : Nat) (hv : v < verts.length), VkSsiVert2Valid (verts[v]'hv) v) ∧
            (∀ (a : Nat) (ha : a < arcs.length), VkSsiArcGeomValid verts (arcs[a]'ha)) ∧
            eu.nVerts = verts.length ∧ eu.nHe = 2 * arcs.length ∧
            1 ≤ eu.nComponents ∧ eu.nComponents ≤ verts.length ∧
            eu.pad0 = 0 ∧ eu.pad1 = 0 ∧ eu.pad2 = 0 ∧
            VkSsiUnwiredTwinsOk (vkSsiInitHes arcs) verts.length ∧
            VkSsiPreStarsOk (vkSsiInitHes arcs) stars off deg verts.length ∧
            VkSsiStarsMatchArcJets arcs stars ∧
            compMap.length = verts.length ∧
            (∀ v, v < verts.length → compMap.getD v 0 < eu.nComponents) ∧
            compMap = (vkSsiCompMapOfArcs verts.length arcs).1 ∧
            eu.nComponents = (vkSsiCompMapOfArcs verts.length arcs).2 ∧
            (∀ u v, u < verts.length → v < verts.length →
              (compMap.getD u 0 = compMap.getD v 0 ↔
                vkSsiUfRoot (vkSsiUfOfArcs verts.length arcs) verts.length u =
                  vkSsiUfRoot (vkSsiUfOfArcs verts.length arcs) verts.length v)) ∧
            (∀ (a : Nat) (ha : a < arcs.length),
              compMap.getD (arcs[a]'ha).vLoId 0 = compMap.getD (arcs[a]'ha).vHiId 0) ∧
            (∀ c, c < eu.nComponents → ∃ v, v < verts.length ∧ compMap.getD v 0 = c) ∧
            (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
             VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
             VkSsiDcelEulerAt euPtr eu ⋆
             VkSsiDcelHeArrayAt hesPtr (vkSsiInitHes arcs) heCap ⋆
             VkSsiDcelStarArrayAt starsPtr stars heCap ⋆
             VkSsiU64CapArrayAt degPtr deg vCap ⋆
             VkSsiU64CapArrayAt offPtr off vCap ⋆
             VkSsiWordSlots ufPtr vCap ⋆
             VkSsiU64CapArrayAt cmPtr compMap vCap ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
           VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
           VkSsiWordSlots euPtr 8 ⋆
           VkSsiU32Slots hesPtr (8 * heCap) ⋆
           VkSsiWordSlots starsPtr (8 * heCap) ⋆
           VkSsiWordSlots degPtr vCap ⋆
           VkSsiWordSlots offPtr vCap ⋆
           VkSsiWordSlots ufPtr vCap ⋆
           VkSsiWordSlots cmPtr vCap ⋆ R) m') →
        Q (rc, ()) m'

/-- 21. [Tier 1] `brep_vkssi_dcel_sort_wire_stars(nv, n_he, hes, stars, vert_off, vert_deg)`:
sorts each vertex star strictly by `vkSsiAngleLt` and wires mutual `prev`/`next` bijection
producing `VkSsiStarWiredTwinsOk` and `VkSsiStarPartitionFrom`. -/
@[expose] public def brepVkSsiDcelSortWireStarsSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (nvBv, nheBv, hesPtr, starsPtr, offPtr, degPtr, ()) m Q _ =>
    ∃ (hes : List Dcel2DHeModel) (stars : List Dcel2DStarEntryModel)
      (off deg : List Nat) (heCap vCap : Nat) (R : Mem 64 → Prop),
      nvBv = BitVec.ofNat 64 off.length ∧ nheBv = BitVec.ofNat 64 hes.length ∧
      VkSsiUnwiredTwinsOk hes off.length ∧
      VkSsiPreStarsOk hes stars off deg off.length ∧
      (VkSsiDcelHeArrayAt hesPtr hes heCap ⋆
       VkSsiDcelStarArrayAt starsPtr stars heCap ⋆
       VkSsiU64CapArrayAt offPtr off vCap ⋆
       VkSsiU64CapArrayAt degPtr deg vCap ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        vkSsiStatusOk rc →
        (rc = 1#64 → ∃ (hes' : List Dcel2DHeModel) (stars' : List Dcel2DStarEntryModel),
          hes'.length = hes.length ∧ stars'.length = hes.length ∧
          (∀ (e : Nat) (he : e < hes.length) (he' : e < hes'.length),
            let h := hes[e]'he
            let h' := hes'[e]'he'
            h'.vFrom = h.vFrom ∧ h'.vTo = h.vTo ∧ h'.twin = h.twin ∧
            h'.curveId = h.curveId ∧ h'.flags = h.flags) ∧
          (∀ (i : Nat) (hi : i < stars'.length),
            ∃ (j : Nat) (hj : j < stars.length), stars'[i]'hi = stars[j]'hj) ∧
          VkSsiStarWiredTwinsOk hes' off.length 1 ∧
          (∀ (e : Nat) (he : e < hes'.length), ((hes'[e]'he).flags &&& 12#32) = 0#32) ∧
          VkSsiStarPartitionFrom hes' stars' off.length hes'.length 0 0 ∧
          (VkSsiDcelHeArrayAt hesPtr hes' heCap ⋆
           VkSsiDcelStarArrayAt starsPtr stars' heCap ⋆
           VkSsiU64CapArrayAt offPtr off vCap ⋆
           VkSsiU64CapArrayAt degPtr deg vCap ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkSsiU32Slots hesPtr (8 * heCap) ⋆
           VkSsiWordSlots starsPtr (8 * heCap) ⋆
           VkSsiU64CapArrayAt offPtr off vCap ⋆
           VkSsiU64CapArrayAt degPtr deg vCap ⋆ R) m') →
        Q (rc, ()) m'

/-- 22a. [Tier 1] `brep_vkssi_dcel_cycle_is_ccw(hes, arcs, start, clen, v_min, n_he)`:
returns exact `vkSsiCycleIsCcwRef hes arcs start clen v_min n_he ∈ {0, 1, 2}`. -/
@[expose] public def brepVkSsiDcelCycleIsCcwSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (hesPtr, aPtr, startBv, clenBv, vminBv, nheBv, ()) m Q _ =>
    ∃ (hes : List Dcel2DHeModel) (arcs : List VkSsiArcModel) (heCap : Nat)
      (R : Mem 64 → Prop),
      2 ≤ arcs.length ∧ arcs.length ≤ vkSsiMaxArcs ∧
      hes.length = 2 * arcs.length ∧ nheBv = BitVec.ofNat 64 hes.length ∧
      (∀ (a : Nat) (ha : a < arcs.length),
        dcel2dTangentBounded (arcs[a]'ha).tanX (arcs[a]'ha).tanY (arcs[a]'ha).curvK ∧
        dcel2dTangentBounded (arcs[a]'ha).tanHiX (arcs[a]'ha).tanHiY (arcs[a]'ha).curvHiK) ∧
      (VkSsiDcelHeArrayAt hesPtr hes heCap ⋆ R) m ∧
      (∀ mR, R mR → VkSsiArcRoArrayAt aPtr arcs mR) ∧
      let r := vkSsiCycleIsCcwRef hes arcs startBv.toNat clenBv.toNat vminBv.toNat hes.length
      Q (BitVec.ofNat 64 r, ()) m

/-- 22b. [Tier 1] `brep_vkssi_dcel_extract_cycles(verts, arcs, n_he, out, scr, out_n_ccw)`:
extracts exact canonical ascending-`repHe` cycle partition (`VkSsiStage3CyclesOk`) with
extreme-vertex `vkSsiCycleIsCcwRef` orientation and paints all CCW outer cycles. -/
@[expose] public def brepVkSsiDcelExtractCyclesSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (vPtr, aPtr, nheBv, outPtr, scrPtr, nccwPtr, ()) m Q _ =>
    ∃ (euPtr hesPtr cycPtr starsPtr facPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64)
      (heCap cycCap faceCap vCap hCap : Nat)
      (eu : Dcel2DEulerModel) (hes : List Dcel2DHeModel)
      (verts : List VkSsiVert2Model) (arcs : List VkSsiArcModel) (compMap : List Nat)
      (R : Mem 64 → Prop),
      nccwPtr = euPtr + 40#64 ∧
      2 ≤ verts.length ∧ verts.length ≤ vkSsiMaxVerts ∧
      2 ≤ arcs.length ∧ arcs.length ≤ vkSsiMaxArcs ∧
      hes.length = 2 * arcs.length ∧ nheBv = BitVec.ofNat 64 hes.length ∧
      hes.length ≤ hCap ∧
      eu.nVerts = verts.length ∧ eu.nHe = hes.length ∧
      1 ≤ eu.nComponents ∧ eu.nComponents ≤ verts.length ∧
      (∀ (v : Nat) (hv : v < verts.length), VkSsiVert2Valid (verts[v]'hv) v) ∧
      (∀ (a : Nat) (ha : a < arcs.length), VkSsiArcGeomValid verts (arcs[a]'ha)) ∧
      VkSsiStarWiredTwinsOk hes verts.length 1 ∧
      (∀ (e : Nat) (he : e < hes.length), ((hes[e]'he).flags &&& 12#32) = 0#32) ∧
      compMap.length = verts.length ∧
      (∀ v, v < verts.length → compMap.getD v 0 < eu.nComponents) ∧
      (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
       VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
       VkSsiDcelEulerAt euPtr eu ⋆
       VkSsiDcelHeArrayAt hesPtr hes heCap ⋆
       VkSsiU32Slots cycPtr (8 * cycCap) ⋆
       VkSsiWordSlots hcPtr hCap ⋆
       VkSsiU64CapArrayAt cmPtr compMap vCap ⋆ R) m ∧
      (∀ mR, R mR → VkSsiVert2RoArrayAt vPtr verts mR ∧ VkSsiArcRoArrayAt aPtr arcs mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        vkSsiStatusOk rc →
        (rc = 1#64 →
          ∃ (hes' : List Dcel2DHeModel) (cycles : List Dcel2DCycleModel)
            (heCyc : List Nat) (nCcw : Nat),
            hes'.length = hes.length ∧
            (∀ (e : Nat) (he : e < hes.length) (he' : e < hes'.length),
              let h := hes[e]'he
              let h' := hes'[e]'he'
              h'.vFrom = h.vFrom ∧ h'.vTo = h.vTo ∧ h'.twin = h.twin ∧
              h'.next = h.next ∧ h'.prev = h.prev ∧ h'.curveId = h.curveId ∧
              (h'.flags &&& 3#32) = (h.flags &&& 3#32)) ∧
            VkSsiStage3CyclesOk hes' cycles heCyc verts.length nCcw eu.nComponents ∧
            (∀ (c : Nat) (hc : c < cycles.length),
              let cyc := cycles[c]'hc
              ∃ vMin, vMin < verts.length ∧
                (∃ s < cyc.cycleLen,
                  (hes'.getD (dcel2dNextIter hes' s cyc.repHe) default).vFrom = vMin) ∧
                cyc.compId = compMap.getD vMin 0 ∧
                cyc.orient = vkSsiCycleIsCcwRef hes' arcs cyc.repHe cyc.cycleLen vMin hes'.length ∧
                ∀ s, s < cyc.cycleLen →
                  let vc := (hes'.getD (dcel2dNextIter hes' s cyc.repHe) default).vFrom
                  vc < verts.length ∧
                  (vc ≠ vMin →
                    ¬ vkSsiVertLexLt (verts.getD vc default) (verts.getD vMin default))) ∧
            let eu' := { eu with nCycles := cycles.length, pad0 := nCcw }
            (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
             VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
             VkSsiDcelEulerAt euPtr eu' ⋆
             VkSsiDcelHeArrayAt hesPtr hes' heCap ⋆
             VkSsiDcelCycArrayAt cycPtr cycles cycCap ⋆
             VkSsiU64CapArrayAt hcPtr heCyc hCap ⋆
             VkSsiU64CapArrayAt cmPtr compMap vCap ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
           VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
           VkSsiWordSlots euPtr 8 ⋆
           VkSsiU32Slots hesPtr (8 * heCap) ⋆
           VkSsiU32Slots cycPtr (8 * cycCap) ⋆
           VkSsiWordSlots hcPtr hCap ⋆
           VkSsiU64CapArrayAt cmPtr compMap vCap ⋆ R) m') →
        Q (rc, ()) m'

/-- 23a. [Tier 1] `brep_vkssi_dcel_ray_climb_cw`: returns exact vertical-ray hole enclosure
`vkSsiRayClimbCwRef arcs c cycles heCyc` (`0xFFFFFFFFFFFFFFFF` on `none`, else `fid`). -/
@[expose] public def brepVkSsiDcelRayClimbCwSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aPtr, naBv, cBv, ncycBv, cycPtr, hcPtr, ()) m Q _ =>
    ∃ (arcs : List VkSsiArcModel) (cycles : List Dcel2DCycleModel) (heCyc : List Nat)
      (cycCap hCap : Nat) (R : Mem 64 → Prop),
      1 ≤ arcs.length ∧ arcs.length ≤ vkSsiMaxArcs ∧
      naBv = BitVec.ofNat 64 arcs.length ∧ ncycBv = BitVec.ofNat 64 cycles.length ∧
      heCyc.length = 2 * arcs.length ∧
      (∀ (a : Nat) (ha : a < arcs.length),
        (arcs[a]'ha).uLoIdx < (arcs[a]'ha).uHiIdx →
        1 ≤ (arcs[a]'ha).vMidDen ∧ (arcs[a]'ha).vMidDen ≤ vkSsiMaxCoordNat ∧
        vkSsiCoordOk (arcs[a]'ha).vMidNum) ∧
      (VkSsiDcelCycArrayAt cycPtr cycles cycCap ⋆
       VkSsiU64CapArrayAt hcPtr heCyc hCap ⋆ R) m ∧
      (∀ mR, R mR → VkSsiArcRoArrayAt aPtr arcs mR) ∧
      let ret : BitVec 64 := match vkSsiRayClimbCwRef arcs cBv.toNat cycles heCyc with
        | none => 0xFFFFFFFFFFFFFFFF#64
        | some fid => BitVec.ofNat 64 fid
      Q (ret, ()) m

/-- 23b. [Tier 1, EXPORT] `brep_vkssi_dcel_bind_holes(arcs, na, n_he, n_ccw, out, scr)`:
binds every CW cycle via `vkSsiRayClimbCwRef`, verifies exact Euler-Poincaré & cycle counts,
emits exact `vkSsiArrangeFaces`, and certifies `Dcel2D` twins/cycles/Euler/merge/face-cycles. -/
@[expose] public def brepVkSsiDcelBindHolesSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aPtr, naBv, nheBv, nccwBv, outPtr, scrPtr, ()) m Q _ =>
    ((aPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (aPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
     ∃ (euPtr hesPtr cycPtr starsPtr facPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64)
       (heCap cycCap faceCap vCap hCap : Nat)
       (eu : Dcel2DEulerModel) (arcs : List VkSsiArcModel)
       (hes : List Dcel2DHeModel) (cycles : List Dcel2DCycleModel) (heCyc : List Nat)
       (R : Mem 64 → Prop),
       euPtr ≠ 0#64 ∧ hesPtr ≠ 0#64 ∧ cycPtr ≠ 0#64 ∧ facPtr ≠ 0#64 ∧ hcPtr ≠ 0#64 ∧
       (1 ≤ naBv.toNat ∧ naBv.toNat ≤ vkSsiMaxArcs ∧ nheBv.toNat = 2 * naBv.toNat ∧
        nheBv.toNat ≤ heCap ∧ nheBv.toNat ≤ hCap ∧ eu.nCycles ≤ cycCap ∧
        nccwBv.toNat < faceCap →
        arcs.length = naBv.toNat ∧ hes.length = nheBv.toNat ∧ eu.nHe = nheBv.toNat ∧
        cycles.length = eu.nCycles ∧ heCyc.length = nheBv.toNat ∧
        (∀ (a : Nat) (ha : a < arcs.length),
          (arcs[a]'ha).uLoIdx < (arcs[a]'ha).uHiIdx →
          1 ≤ (arcs[a]'ha).vMidDen ∧ (arcs[a]'ha).vMidDen ≤ vkSsiMaxCoordNat ∧
          vkSsiCoordOk (arcs[a]'ha).vMidNum) ∧
        VkSsiStage3CyclesOk hes cycles heCyc eu.nVerts nccwBv.toNat eu.nComponents) ∧
       (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
        VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
        VkSsiDcelEulerAt euPtr eu ⋆
        VkSsiDcelHeArrayAt hesPtr hes heCap ⋆
        VkSsiDcelCycArrayAt cycPtr cycles cycCap ⋆
        VkSsiU32Slots facPtr (8 * faceCap) ⋆
        VkSsiU64CapArrayAt hcPtr heCyc hCap ⋆ R) m ∧
       (∀ mR, R mR → naBv.toNat ≤ vkSsiMaxArcs → arcs.length = naBv.toNat →
         VkSsiArcRoArrayAt aPtr arcs mR) ∧
       ∀ (rc : BitVec 64) (m' : Mem 64),
         vkSsiStatusOk rc →
         (rc = 1#64 →
           ∃ (hes' : List Dcel2DHeModel) (cycles' : List Dcel2DCycleModel),
             let nFaces := nccwBv.toNat + 1
             let eu' := { eu with nFaces := nFaces }
             let faces := vkSsiArrangeFaces (surfBv.toNat % 2 ^ 32) nFaces
             hes'.length = hes.length ∧ cycles'.length = cycles.length ∧
             (∀ (e : Nat) (he : e < hes.length) (he' : e < hes'.length),
               let h := hes[e]'he
               let h' := hes'[e]'he'
               h'.vFrom = h.vFrom ∧ h'.vTo = h.vTo ∧ h'.twin = h.twin ∧
               h'.next = h.next ∧ h'.prev = h.prev ∧ h'.curveId = h.curveId ∧
               h'.flags = h.flags) ∧
             (∀ (c : Nat) (hc : c < cycles.length) (hc' : c < cycles'.length),
               let cyc := cycles[c]'hc
               let cyc' := cycles'[c]'hc'
               cyc'.repHe = cyc.repHe ∧ cyc'.cycleLen = cyc.cycleLen ∧
               cyc'.orient = cyc.orient ∧ cyc'.compId = cyc.compId) ∧
             VkSsiStarWiredTwinsOk hes' eu'.nVerts eu'.nFaces ∧
             Dcel2DCyclesOk hes' cycles' eu'.nFaces eu'.nComponents ∧
             Dcel2DEulerOk eu' cycles' ∧
             Dcel2DCoplanarMergeOk faces hes' 0 ∧
             Dcel2DFaceCyclesOk cycles' faces ∧
             (∀ (c : Nat) (hc : c < cycles'.length),
               (cycles'[c]'hc).orient = 0 →
               vkSsiRayClimbCwRef arcs c cycles heCyc = some (cycles'[c]'hc).faceId ∧
               vkSsiRayClimbCwRef arcs c cycles' heCyc = some (cycles'[c]'hc).faceId) ∧
             (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
              VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
              VkSsiDcelEulerAt euPtr eu' ⋆
              VkSsiDcelHeArrayAt hesPtr hes' heCap ⋆
              VkSsiDcelCycArrayAt cycPtr cycles' cycCap ⋆
              VkSsiDcelFaceArrayAt facPtr faces faceCap ⋆
              VkSsiU64CapArrayAt hcPtr heCyc hCap ⋆ R) m') →
         (rc ≠ 1#64 →
           (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
            VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
            VkSsiWordSlots euPtr 8 ⋆
            VkSsiU32Slots hesPtr (8 * heCap) ⋆
            VkSsiU32Slots cycPtr (8 * cycCap) ⋆
            VkSsiU32Slots facPtr (8 * faceCap) ⋆
            VkSsiWordSlots hcPtr hCap ⋆ R) m') →
         Q (rc, ()) m')

/-- 24. [Tier 1, EXPORT] `brep_vkssi_arrange_uv_dcel(verts, nv, arcs, na, out, scr)`:
end-to-end 2D algebraic DCEL arrangement producer certifying full `Dcel2DAllOk`, planar
Euler-Poincaré `V - E + F = 1 + C`, exact vertical-ray hole binding, and exact `faces[]`. -/
@[expose] public def brepVkSsiArrangeUvDcelSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (vPtr, nvBv, aPtr, naBv, outPtr, scrPtr, ()) m Q _ =>
    ((vPtr = 0#64 ∨ aPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (vPtr ≠ 0#64 ∧ aPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
     ∃ (euPtr hesPtr cycPtr starsPtr facPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64)
       (heCap cycCap faceCap vCap hCap : Nat)
       (verts : List VkSsiVert2Model) (arcs : List VkSsiArcModel) (R : Mem 64 → Prop),
       euPtr ≠ 0#64 ∧ hesPtr ≠ 0#64 ∧ cycPtr ≠ 0#64 ∧ starsPtr ≠ 0#64 ∧ facPtr ≠ 0#64 ∧
       degPtr ≠ 0#64 ∧ offPtr ≠ 0#64 ∧ hcPtr ≠ 0#64 ∧ ufPtr ≠ 0#64 ∧ cmPtr ≠ 0#64 ∧
       (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
        VkSsiWordSlots euPtr 8 ⋆
        VkSsiU32Slots hesPtr (8 * heCap) ⋆
        VkSsiU32Slots cycPtr (8 * cycCap) ⋆
        VkSsiWordSlots starsPtr (8 * heCap) ⋆
        VkSsiU32Slots facPtr (8 * faceCap) ⋆
        VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ R) m ∧
       (∀ mR, R mR →
         (nvBv.toNat ≤ vkSsiMaxVerts →
           verts.length = nvBv.toNat ∧ VkSsiVert2RoArrayAt vPtr verts mR) ∧
         (naBv.toNat ≤ vkSsiMaxArcs →
           arcs.length = naBv.toNat ∧ VkSsiArcRoArrayAt aPtr arcs mR)) ∧
       ∀ (rc : BitVec 64) (m' : Mem 64),
         vkSsiStatusOk rc →
         (rc = 1#64 →
           ∃ (eu' : Dcel2DEulerModel) (hes' : List Dcel2DHeModel)
             (cycles' : List Dcel2DCycleModel) (stars' : List Dcel2DStarEntryModel),
             2 ≤ verts.length ∧ verts.length ≤ vkSsiMaxVerts ∧
             2 ≤ arcs.length ∧ arcs.length ≤ vkSsiMaxArcs ∧
             (∀ (v : Nat) (hv : v < verts.length), VkSsiVert2Valid (verts[v]'hv) v) ∧
             (∀ (a : Nat) (ha : a < arcs.length), VkSsiArcGeomValid verts (arcs[a]'ha)) ∧
             let faces' := vkSsiArrangeFaces (surfBv.toNat % 2 ^ 32) eu'.nFaces
             eu'.nVerts = verts.length ∧ eu'.nHe = 2 * arcs.length ∧
             eu'.nComponents = (vkSsiCompMapOfArcs verts.length arcs).2 ∧
             (∀ (e : Nat) (he : e < (vkSsiInitHes arcs).length) (he' : e < hes'.length),
               let h0 := (vkSsiInitHes arcs)[e]'he
               let h' := hes'[e]'he'
               h'.vFrom = h0.vFrom ∧ h'.vTo = h0.vTo ∧ h'.twin = h0.twin ∧
               h'.curveId = h0.curveId ∧ (h'.flags &&& 3#32) = (h0.flags &&& 3#32)) ∧
             VkSsiStarsMatchArcJets arcs stars' ∧
             Dcel2DAllOk eu' hes' cycles' stars' faces' 0 ∧
             planarEulerHolds eu'.nVerts (eu'.nHe / 2) eu'.nFaces eu'.nComponents ∧
             planarCycleCountHolds eu'.nCycles eu'.nFaces eu'.nComponents ∧
             (∀ (c : Nat) (hc : c < cycles'.length),
               let cyc := cycles'[c]'hc
               ∃ vMin, vMin < verts.length ∧
                 (∃ s < cyc.cycleLen,
                   (hes'.getD (dcel2dNextIter hes' s cyc.repHe) default).vFrom = vMin) ∧
                 cyc.compId = (vkSsiCompMapOfArcs verts.length arcs).1.getD vMin 0 ∧
                 cyc.orient = vkSsiCycleIsCcwRef hes' arcs cyc.repHe cyc.cycleLen vMin hes'.length ∧
                 ∀ s, s < cyc.cycleLen →
                   let vc := (hes'.getD (dcel2dNextIter hes' s cyc.repHe) default).vFrom
                   vc < verts.length ∧
                   (vc ≠ vMin →
                     ¬ vkSsiVertLexLt (verts.getD vc default) (verts.getD vMin default))) ∧
             (∃ heCyc : List Nat,
               heCyc.length = hes'.length ∧
               (∀ (c' : Nat) (hc' : c' < cycles'.length), ∀ s < (cycles'[c']'hc').cycleLen,
                 heCyc.getD (dcel2dNextIter hes' s (cycles'[c']'hc').repHe) cycles'.length = c') ∧
               (∀ (c : Nat) (hc : c < cycles'.length), (cycles'[c]'hc).orient = 0 →
                 vkSsiRayClimbCwRef arcs c cycles' heCyc = some (cycles'[c]'hc).faceId)) ∧
             (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
              VkSsiDcelEulerAt euPtr eu' ⋆
              VkSsiDcelHeArrayAt hesPtr hes' heCap ⋆
              VkSsiDcelCycArrayAt cycPtr cycles' cycCap ⋆
              VkSsiDcelStarArrayAt starsPtr stars' heCap ⋆
              VkSsiDcelFaceArrayAt facPtr faces' faceCap ⋆
              VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ R)
               m') →
         (rc ≠ 1#64 →
           (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr heCap cycCap faceCap ⋆
            VkSsiWordSlots euPtr 8 ⋆
            VkSsiU32Slots hesPtr (8 * heCap) ⋆
            VkSsiU32Slots cycPtr (8 * cycCap) ⋆
            VkSsiWordSlots starsPtr (8 * heCap) ⋆
            VkSsiU32Slots facPtr (8 * faceCap) ⋆
            VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ R)
             m') →
         Q (rc, ()) m')

/-! ## 6. Closed 30-Function Specification Table (`brepVKernelCurvedSsiSpecs`) -/

@[expose] public def brepVKernelCurvedSsiSpecs : List SpecEntry :=
  [ ⟨"brep_vkssi_bi_from_i64", [i64, i64, i64], [i64], brepVkSsiBiFromI64Spec, false⟩
  , ⟨"brep_vkssi_bi_cmp_mag", [i64, i64, i64, i64, i64], [i64], brepVkSsiBiCmpMagSpec, false⟩
  , ⟨"brep_vkssi_bi_add_sub", [i64, i64, i64, i64, i64], [i64], brepVkSsiBiAddSubSpec, false⟩
  , ⟨"brep_vkssi_bi_mul", [i64, i64, i64, i64], [i64], brepVkSsiBiMulSpec, false⟩
  , ⟨"brep_vkssi_poly2_zero", [i64, i64], [i64], brepVkSsiPoly2ZeroSpec, false⟩
  , ⟨"brep_vkssi_poly2_trim", [i64], [i64], brepVkSsiPoly2TrimSpec, false⟩
  , ⟨"brep_vkssi_poly2_add_scale", [i64, i64, i64, i64, i64], [i64],
      brepVkSsiPoly2AddScaleSpec, false⟩
  , ⟨"brep_vkssi_poly2_mul", [i64, i64, i64, i64], [i64], brepVkSsiPoly2MulSpec, false⟩
  , ⟨"brep_vkssi_check_surf", [i64], [i64], brepVkSsiCheckSurfSpec, false⟩
  , ⟨"brep_vkssi_build_local_chart", [i64, i64, i64], [i64], brepVkSsiBuildLocalChartSpec, false⟩
  , ⟨"brep_vkssi_build_chart_polys", [i64, i64, i64], [i64], brepVkSsiBuildChartPolysSpec, false⟩
  , ⟨"brep_vkssi_eval_local_lin", [i64, i64, i64], [i64], brepVkSsiEvalLocalLinSpec, false⟩
  , ⟨"brep_vkssi_eval_implicit_poly", [i64, i64, i64, i64], [i64],
      brepVkSsiEvalImplicitPolySpec, false⟩
  , ⟨"brep_vkssi_project_pair_to_chart", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiProjectPairToChartSpec, false⟩
  , ⟨"brep_vkssi_eval_deriv_hom", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiEvalDerivHomSpec, false⟩
  , ⟨"brep_vkssi_eval_poly2_jet", [i64, i64, i64, i64], [i64], brepVkSsiEvalPoly2JetSpec, false⟩
  , ⟨"brep_vkssi_rat_lt_i64", [i64, i64, i64, i64], [i64], brepVkSsiRatLtI64Spec, false⟩
  , ⟨"brep_vkssi_emit_one_arc", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiEmitOneArcSpec, false⟩
  , ⟨"brep_vkssi_decompose_monotone_arcs", [i64, i64, i64, i64], [i64],
      brepVkSsiDecomposeMonotoneArcsSpec, false⟩
  , ⟨"brep_vkssi_angle_lt", [i64, i64, i64, i64, i64, i64], [i64], brepVkSsiAngleLtSpec, false⟩
  , ⟨"brep_vkssi_right_angle_lt", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiRightAngleLtSpec, false⟩
  , ⟨"brep_vkssi_uf_find", [i64, i64, i64], [i64], brepVkSsiUfFindSpec, false⟩
  , ⟨"brep_vkssi_dcel_init_twins", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiDcelInitTwinsSpec, false⟩
  , ⟨"brep_vkssi_dcel_build_twins_stars", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiDcelBuildTwinsStarsSpec, false⟩
  , ⟨"brep_vkssi_dcel_sort_wire_stars", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiDcelSortWireStarsSpec, false⟩
  , ⟨"brep_vkssi_dcel_cycle_is_ccw", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiDcelCycleIsCcwSpec, false⟩
  , ⟨"brep_vkssi_dcel_extract_cycles", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiDcelExtractCyclesSpec, false⟩
  , ⟨"brep_vkssi_dcel_ray_climb_cw", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiDcelRayClimbCwSpec, false⟩
  , ⟨"brep_vkssi_dcel_bind_holes", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiDcelBindHolesSpec, false⟩
  , ⟨"brep_vkssi_arrange_uv_dcel", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiArrangeUvDcelSpec, false⟩
  ]

end LeanQbe.T.Examples.BRep.Spec
