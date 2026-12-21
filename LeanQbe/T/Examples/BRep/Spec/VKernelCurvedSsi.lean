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

## Honest Two-Tier Verification Architecture (Trust Boundary)
1. **Tier 1 — End-to-End `byteSem` Full Functional & Mathematical Value Contracts (`6` fns =
   `3` exported + `3` internal)**:
   - `brep_vkssi_bi_from_i64`: exact `vkAlgNumVal st'.limbs res = val.toInt`, canonical
     `VkSsiNumInArena`, monotonic `st.Extends st'`.
   - `brep_vkssi_bi_cmp_mag`: exact unsigned limb magnitude comparison `vkAlgIntSign (va - vb)`.
   - `brep_vkssi_check_surf` [EXPORT]: exact iff `rc = 1#64 ↔ VkSsiSurfValid s` (and fail-closed
     `3#64` on NULL).
   - `brep_vkssi_rat_lt_i64`: exact iff `ret = 1#64 ↔ vkSsiRatLt n1 d1 n2 d2` under `|n|, d ≤ 2^20`.
   - `brep_vkssi_angle_lt` [EXPORT]: exact iff `ret = 1#64 ↔ vkSsiAngleLt ...` (proven equivalent
     to `Dcel2D.dcel2dAngleLt`) under `|tx|, |ty|, |k| ≤ 2^20`.
   - `brep_vkssi_right_angle_lt` [EXPORT]: exact iff `ret = 1#64 ↔ vkSsiRightAngleLt ...` under
     `|tx|, |ty|, |k| ≤ 2^20`.
2. **Tier 2 — `byteSem` Crash-Free Fail-Closed Memory-Safety, Monotonic Arena Extension,
   Normalized Output Structure, & Capacity/NULL/Bounds Contracts Paired with Pure `Ref`-Level
   `CReal³`/DCEL Soundness Theorems (`24` fns = `5` exported + `19` internal)**:
   - `bi_add_sub`, `bi_mul`, `poly2_{zero,trim,add_scale,mul}`, `build_chart_polys`,
     `eval_implicit_poly`, `project_pair_to_chart` [EXPORT], `eval_deriv_hom`,
     `eval_poly2_jet` [EXPORT], `decompose_monotone_arcs` [EXPORT], `uf_find`,
     `dcel_{build_twins_stars,sort_wire_stars,extract_cycles,bind_holes}` [EXPORT],
     `arrange_uv_dcel` [EXPORT] prove total fail-closed `byteSem` execution, exact heap/buffer
     ownership preservation, monotonic arena extension, `VkSsiNumInArena` normalization, bounded
     output metadata/degrees/counts, and NULL/capacity/collision/Euler rejection, paired with
     machine-checked `CReal³` & DCEL theorems (`vkSsi_chart_on_surface`,
     `vkSsi_implicit_curve_exact`, `vkSsi_monotone_arcs_smooth_and_disjoint`,
     `vkSsi_arrange_uv_dcel_all_ok`, `vkSsi_vertical_ray_hole_nesting_exact`) in
     `Proofs/VKernelCurvedSsiMath.lean`.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports, `0` cross-subsystem `Spec`
imports, `0` blanket `public section`, `100%` explicit `@[expose] public def`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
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
`VkSsiNumInArena st` entries (`lenU ≤ strideU ≤ 13`, `lenV ≤ 13`). -/
@[expose] public def VkSsiPoly2BufAt (p cPtr : BitVec 64) (strideU : Nat)
    (st : VkAlgArenaState) : Mem 64 → Prop :=
  fun m =>
    ∃ (lenU lenV : Nat) (grid : List VkAlgNumModel),
      lenU ≤ strideU ∧ strideU ≤ vkAlgMaxBivLen ∧ lenV ≤ vkAlgMaxBivLen ∧
      grid.length = vkAlgMaxBivLen * strideU ∧
      (∀ n ∈ grid, VkSsiNumInArena st n) ∧
      (array64 p [cPtr, BitVec.ofNat 64 lenU, BitVec.ofNat 64 lenV, BitVec.ofNat 64 strideU] ⋆
       array64 cPtr (grid.flatMap vkSsiNumWords)) m

/-- Owned writable `BrepVkAlgPoly2` header + uninitialized `13 × strideU` backing grid. -/
@[expose] public def VkSsiPoly2BufSlot (p cPtr : BitVec 64) (strideU : Nat) : Mem 64 → Prop :=
  fun m =>
    ∃ (oldLu oldLv : BitVec 64),
      strideU ≤ vkAlgMaxBivLen ∧
      (array64 p [cPtr, oldLu, oldLv, BitVec.ofNat 64 strideU] ⋆
       VkSsiWordSlots cPtr (4 * (vkAlgMaxBivLen * strideU))) m

/-- Read-only `BrepVkAlgPoly2` header + `lenV × strideU` committed coefficients in `st`. -/
@[expose] public def VkSsiPoly2RoAt (p : BitVec 64) (st : VkAlgArenaState) (m : Mem 64) : Prop :=
  ∃ (cPtr : BitVec 64) (lenU lenV strideU : Nat) (grid : List VkAlgNumModel),
    lenU ≤ strideU ∧ strideU ≤ vkAlgMaxBivLen ∧ lenV ≤ vkAlgMaxBivLen ∧
    grid.length = vkAlgMaxBivLen * strideU ∧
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

/-- Owned `BrepVkSsiProjScratch` with `polys[0..11]` wired to `nums[k*169 ..]` and holding
normalized `VkSsiPoly2BufAt` coefficients in `st` for any subset `initMask : Nat → Bool`. -/
@[expose] public def VkSsiProjScrMaskAt (scrPtr : BitVec 64) (st : VkAlgArenaState)
    (initMask : Nat → Bool) : Mem 64 → Prop :=
  fun m =>
    ∃ (numsPtr polysPtr : BitVec 64) (nCap pCap : Nat),
      2048 ≤ nCap ∧ nCap ≤ vkAlgMaxCount ∧
      12 ≤ pCap ∧ pCap ≤ vkAlgMaxCount ∧
      (array64 scrPtr
        [numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap] ⋆
       (List.range 12).foldr (fun k acc =>
         let pK := polysPtr + BitVec.ofNat 64 (32 * k)
         let cK := numsPtr + BitVec.ofNat 64 (32 * (169 * k))
         (if initMask k then VkSsiPoly2BufAt pK cK 13 st else VkSsiPoly2BufSlot pK cK 13) ⋆ acc)
         emp ⋆
       VkSsiWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2028)) (4 * (nCap - 2028)) ⋆
       VkSsiWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * (pCap - 12))) m

/-- Owned `BrepVkSsiProjScratch` with `polys[0..11]` wired to `nums[k*169 ..]` and holding
normalized `VkSsiPoly2BufAt` coefficients in `st` for `polys[0..nInit-1]`. -/
@[expose] public def VkSsiProjScrWiredAt (scrPtr : BitVec 64) (st : VkAlgArenaState)
    (nInit : Nat) : Mem 64 → Prop :=
  VkSsiProjScrMaskAt scrPtr st (fun k => k < nInit)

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
@[expose] public def VkSsiPt2RatRoAt (p : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (un vn : BitVec 64) (ud vd : BitVec 64),
    loadVal m i64 p = some un ∧
    loadVal m i64 (p + 8#64) = some ud ∧
    loadVal m i64 (p + 16#64) = some vn ∧
    loadVal m i64 (p + 24#64) = some vd

/-- Read-only flat array of `n` `k`-word (`8*k`-byte) records starting at `base`. -/
@[expose] public def VkSsiRoWordsAt (base : BitVec 64) (nWords : Nat) (m : Mem 64) : Prop :=
  nWords < 2 ^ 60 ∧
  ∀ i : Nat, i < nWords → ∃ v : BitVec 64, loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some v

/-- Read-only `BrepVkSsiDecompIn` header + backing event/slab/sample arrays. -/
@[expose] public def VkSsiDecompInRoAt (inpPtr : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (evsPtr slsPtr smpPtr : BitVec 64) (nev nsl nsa nv fl : Nat),
    nev < 2 ^ 64 ∧ nsl < 2 ^ 64 ∧ nsa < 2 ^ 64 ∧ nv < 2 ^ 64 ∧ fl < 2 ^ 64 ∧
    loadVal m i64 inpPtr = some evsPtr ∧
    loadVal m i64 (inpPtr + 8#64) = some (BitVec.ofNat 64 nev) ∧
    loadVal m i64 (inpPtr + 16#64) = some slsPtr ∧
    loadVal m i64 (inpPtr + 24#64) = some (BitVec.ofNat 64 nsl) ∧
    loadVal m i64 (inpPtr + 32#64) = some smpPtr ∧
    loadVal m i64 (inpPtr + 40#64) = some (BitVec.ofNat 64 nsa) ∧
    loadVal m i64 (inpPtr + 48#64) = some (BitVec.ofNat 64 nv) ∧
    loadVal m i64 (inpPtr + 56#64) = some (BitVec.ofNat 64 fl) ∧
    (evsPtr ≠ 0#64 → nev ≤ vkSsiMaxEvents → VkSsiRoWordsAt evsPtr (4 * nev) m) ∧
    (slsPtr ≠ 0#64 → nsl ≤ vkSsiMaxEvents → VkSsiRoWordsAt slsPtr (8 * nsl) m) ∧
    (smpPtr ≠ 0#64 → nsa ≤ vkSsiMaxArcs → VkSsiRoWordsAt smpPtr (16 * nsa) m)

/-- Owned `BrepVkSsiArrangeOut` header + all `5` writable `BrepDcel2D*` output buffers. -/
@[expose] public def VkSsiArrangeOutAt (outPtr : BitVec 64) (heCap cycCap faceCap : Nat) :
    Mem 64 → Prop :=
  fun m =>
    ∃ (euPtr hesPtr cycPtr starsPtr facPtr : BitVec 64),
      heCap ≤ vkAlgMaxCount ∧ cycCap ≤ vkAlgMaxCount ∧ faceCap ≤ vkAlgMaxCount ∧
      (array64 outPtr
        [ euPtr, hesPtr, cycPtr, starsPtr, facPtr
        , BitVec.ofNat 64 heCap, BitVec.ofNat 64 cycCap, BitVec.ofNat 64 faceCap ] ⋆
       VkSsiWordSlots euPtr 8 ⋆
       VkSsiU32Slots hesPtr (8 * heCap) ⋆
       VkSsiU32Slots cycPtr (8 * cycCap) ⋆
       VkSsiWordSlots starsPtr (8 * heCap) ⋆
       VkSsiU32Slots facPtr (8 * faceCap)) m

/-- Owned `BrepVkSsiArrangeOut` with explicit `euPtr` & `nVerts`/`nHe`/`nCyc`/`nComp` values
tracked (used between Stages 1–4 of `arrange_uv_dcel`). -/
@[expose] public def VkSsiArrangeOutEUAt (outPtr euPtr hesPtr cycPtr starsPtr facPtr : BitVec 64)
    (heCap cycCap faceCap : Nat) (euWords : List (BitVec 64)) : Mem 64 → Prop :=
  fun m =>
    heCap ≤ vkAlgMaxCount ∧ cycCap ≤ vkAlgMaxCount ∧ faceCap ≤ vkAlgMaxCount ∧
    euWords.length = 8 ∧
    (array64 outPtr
      [ euPtr, hesPtr, cycPtr, starsPtr, facPtr
      , BitVec.ofNat 64 heCap, BitVec.ofNat 64 cycCap, BitVec.ofNat 64 faceCap ] ⋆
     array64 euPtr euWords ⋆
     VkSsiU32Slots hesPtr (8 * heCap) ⋆
     VkSsiU32Slots cycPtr (8 * cycCap) ⋆
     VkSsiWordSlots starsPtr (8 * heCap) ⋆
     VkSsiU32Slots facPtr (8 * faceCap)) m

/-- Owned `BrepVkSsiArrangeScr` header + all `5` writable scratch `u64[]` arrays. -/
@[expose] public def VkSsiArrangeScrAt (scrPtr : BitVec 64) (vCap hCap : Nat) :
    Mem 64 → Prop :=
  fun m =>
    ∃ (degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64),
      vCap ≤ vkAlgMaxCount ∧ hCap ≤ vkAlgMaxCount ∧
      (array64 scrPtr
        [ degPtr, offPtr, hcPtr, ufPtr, cmPtr
        , BitVec.ofNat 64 vCap, BitVec.ofNat 64 hCap, surfBv ] ⋆
       VkSsiWordSlots degPtr vCap ⋆
       VkSsiWordSlots offPtr vCap ⋆
       VkSsiWordSlots hcPtr hCap ⋆
       VkSsiWordSlots ufPtr vCap ⋆
       VkSsiWordSlots cmPtr vCap) m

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

/-- 3. [Tier 2] `brep_vkssi_bi_add_sub(arena, a, b, flip_b, out) -> {1, 5}` (allows aliasing). -/
@[expose] public def brepVkSsiBiAddSubSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, _flipBv, outPtr, ()) m Q _ =>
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
          (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiNumAt outPtr res ⋆ R) m') →
        (rc = 5#64 → st' = st ∧ m' = m) →
        Q (rc, ()) m'

/-- 4. [Tier 2] `brep_vkssi_bi_mul(arena, a, b, out) -> {1, 5}` (allows aliasing `out == a/b`). -/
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
          (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiNumAt outPtr res ⋆ R) m') →
        (rc = 5#64 → st' = st ∧ m' = m) →
        Q (rc, ()) m'

/-- 5. [Tier 2] `brep_vkssi_poly2_zero(p, stride_u) -> BREP_OK`. -/
@[expose] public def brepVkSsiPoly2ZeroSpec : Spec [i64, i64] [i64] :=
  fun (pPtr, suBv, ()) m Q _ =>
    ∃ (cPtr : BitVec 64) (st : VkAlgArenaState) (R : Mem 64 → Prop),
      suBv.toNat ≤ vkAlgMaxBivLen ∧ st.Wf ∧
      (VkSsiPoly2BufSlot pPtr cPtr suBv.toNat ⋆ R) m ∧
      ∀ m', (VkSsiPoly2BufAt pPtr cPtr suBv.toNat st ⋆ R) m' → Q (1#64, ()) m'

/-- 6. [Tier 2] `brep_vkssi_poly2_trim(p) -> BREP_OK`. -/
@[expose] public def brepVkSsiPoly2TrimSpec : Spec [i64] [i64] :=
  fun (pPtr, ()) m Q _ =>
    ∃ (cPtr : BitVec 64) (strideU : Nat) (st : VkAlgArenaState) (R : Mem 64 → Prop),
      (VkSsiPoly2BufAt pPtr cPtr strideU st ⋆ R) m ∧
      ∀ m', (VkSsiPoly2BufAt pPtr cPtr strideU st ⋆ R) m' → Q (1#64, ()) m'

/-- 7. [Tier 2] `brep_vkssi_poly2_add_scale(arena, dst, src, scale_i64, flip) -> {1, 5}`. -/
@[expose] public def brepVkSsiPoly2AddScaleSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, dstPtr, srcPtr, _scaleBv, _flipBv, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr dstCPtr : BitVec 64) (dstSu : Nat)
      (st : VkAlgArenaState) (R : Mem 64 → Prop),
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
       VkSsiPoly2BufAt dstPtr dstCPtr dstSu st ⋆ R) m ∧
      (∀ mR, R mR → VkSsiPoly2RoAt srcPtr st mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
         VkSsiPoly2BufAt dstPtr dstCPtr dstSu st' ⋆ R) m' →
        Q (rc, ()) m'

/-- 8. [Tier 2] `brep_vkssi_poly2_mul(arena, a, b, out) -> {1, 5}` (allows `a == b`). -/
@[expose] public def brepVkSsiPoly2MulSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, outPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr outCPtr : BitVec 64) (outSu : Nat)
      (st : VkAlgArenaState) (R : Mem 64 → Prop),
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
       VkSsiPoly2BufSlot outPtr outCPtr outSu ⋆ R) m ∧
      (∀ mR, R mR → VkSsiPoly2RoAt aPtr st mR ∧ VkSsiPoly2RoAt bPtr st mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
           VkSsiPoly2BufAt outPtr outCPtr outSu st' ⋆ R) m') →
        (rc = 5#64 →
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
           VkSsiPoly2BufSlot outPtr outCPtr outSu ⋆ R) m') →
        Q (rc, ()) m'

/-! ## 3. Layer 2 Specs (Analytic SSI Projection & Derivative Jet, `6` Fns) -/

/-- 9. [Tier 1, EXPORT] `brep_vkssi_check_surf(s) -> 1 iff VkSsiSurfValid s, else 3`. -/
@[expose] public def brepVkSsiCheckSurfSpec : Spec [i64] [i64] :=
  fun (sPtr, ()) m Q _ =>
    (sPtr = 0#64 ∧ Q (3#64, ()) m) ∨
    (sPtr ≠ 0#64 ∧ ∃ s : VkSsiSurfModel,
      VkSsiSurfRoAt sPtr s m ∧
      ∀ rc : BitVec 64,
        ((rc = 1#64 ∧ VkSsiSurfValid s) ∨ (rc = 3#64 ∧ ¬ VkSsiSurfValid s)) →
        Q (rc, ()) m)

/-- 10a. [Tier 2] `brep_vkssi_build_local_chart(arena, sa, scr) -> {1, 5}` builds `polys[4..7]`. -/
@[expose] public def brepVkSsiBuildLocalChartSpec : Spec [i64, i64, i64] [i64] :=
  fun (arenaPtr, saPtr, scrPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (sa : VkSsiSurfModel)
      (R : Mem 64 → Prop),
      VkSsiSurfValid sa ∧
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiProjScrWiredAt scrPtr st 0 ⋆ R) m ∧
      (∀ mR, R mR → VkSsiSurfRoAt saPtr sa mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
           VkSsiProjScrMaskAt scrPtr st' (fun k => 4 ≤ k && k < 8) ⋆ R) m') →
        (rc = 5#64 →
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiProjScrAt scrPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 10b. [Tier 2] `brep_vkssi_build_chart_polys(arena, sa, scr) -> {1, 5}`. -/
@[expose] public def brepVkSsiBuildChartPolysSpec : Spec [i64, i64, i64] [i64] :=
  fun (arenaPtr, saPtr, scrPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (sa : VkSsiSurfModel)
      (R : Mem 64 → Prop),
      VkSsiSurfValid sa ∧
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiProjScrWiredAt scrPtr st 0 ⋆ R) m ∧
      (∀ mR, R mR → VkSsiSurfRoAt saPtr sa mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiProjScrWiredAt scrPtr st' 4 ⋆ R) m') →
        (rc = 5#64 →
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiProjScrAt scrPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 11a. [Tier 2] `brep_vkssi_eval_local_lin(arena, sb, scr) -> {1, 5}` (`L1..L3 = polys[7..9]`). -/
@[expose] public def brepVkSsiEvalLocalLinSpec : Spec [i64, i64, i64] [i64] :=
  fun (arenaPtr, sbPtr, scrPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (sb : VkSsiSurfModel)
      (R : Mem 64 → Prop),
      VkSsiSurfValid sb ∧
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiProjScrWiredAt scrPtr st 4 ⋆ R) m ∧
      (∀ mR, R mR → VkSsiSurfRoAt sbPtr sb mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
           VkSsiProjScrMaskAt scrPtr st' (fun k => k < 4 || (7 ≤ k && k < 10)) ⋆ R) m') →
        (rc = 5#64 →
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiProjScrAt scrPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 11b. [Tier 2] `brep_vkssi_eval_implicit_poly(arena, sb, scr, out_poly) -> {1, 5}`. -/
@[expose] public def brepVkSsiEvalImplicitPolySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, sbPtr, scrPtr, outPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr outCPtr : BitVec 64) (st : VkAlgArenaState) (sb : VkSsiSurfModel)
      (R : Mem 64 → Prop),
      VkSsiSurfValid sb ∧
      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
       VkSsiProjScrWiredAt scrPtr st 4 ⋆
       VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆ R) m ∧
      (∀ mR, R mR → VkSsiSurfRoAt sbPtr sb mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
           VkSsiProjScrAt scrPtr ⋆
           VkSsiPoly2BufAt outPtr outCPtr 13 st' ⋆ R) m') →
        (rc = 5#64 →
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
           VkSsiProjScrAt scrPtr ⋆
           VkSsiPoly2BufSlot outPtr outCPtr 13 ⋆ R) m') →
        Q (rc, ()) m'

/-- 12. [Tier 2, EXPORT] `brep_vkssi_project_pair_to_chart`: exact UV curve projection. -/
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
           (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
            VkSsiPoly2BufAt outPtr outCPtr 13 st' ⋆
            VkSsiWordSlots infoPtr 4 ⋆
            VkSsiProjScrAt scrPtr ⋆ R) m') →
         (rc ≠ 1#64 →
           (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆
            VkSsiPoly2BufSlot outPtr outCPtr outSu ⋆
            VkSsiWordSlots infoPtr 4 ⋆
            VkSsiProjScrAt scrPtr ⋆ R) m') →
         Q (rc, ()) m')

/-- 13. [Tier 2] `brep_vkssi_eval_deriv_hom(arena, f, pt, ord_u, ord_v, out) -> {1, 5}`. -/
@[expose] public def brepVkSsiEvalDerivHomSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, fPtr, ptPtr, ordUBv, ordVBv, outPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (R : Mem 64 → Prop),
      ordUBv.toNat ≤ 2 ∧ ordVBv.toNat ≤ 2 ∧
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
       VkSsiNumSlot outPtr ⋆
       VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ R) m ∧
      (∀ mR, R mR → VkSsiPoly2RoAt fPtr st mR ∧ VkSsiPt2RatRoAt ptPtr mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ res : VkAlgNumModel,
          VkSsiNumInArena st' res ∧
          (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
           VkSsiNumAt outPtr res ⋆
           VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ R) m') →
        (rc = 5#64 →
          (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
           VkSsiNumSlot outPtr ⋆
           VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ R) m') →
        Q (rc, ()) m'

/-- 14. [Tier 2, EXPORT] `brep_vkssi_eval_poly2_jet(arena, f, pt, out_jet) -> {1, 3, 5, 6}`. -/
@[expose] public def brepVkSsiEvalPoly2JetSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, fPtr, ptPtr, jetPtr, ()) m Q _ =>
    ((arenaPtr = 0#64 ∨ fPtr = 0#64 ∨ ptPtr = 0#64 ∨ jetPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (arenaPtr ≠ 0#64 ∧ fPtr ≠ 0#64 ∧ ptPtr ≠ 0#64 ∧ jetPtr ≠ 0#64 ∧
     ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (R : Mem 64 → Prop),
       limbsPtr ≠ 0#64 ∧ tmpPtr ≠ 0#64 ∧
       (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiWordSlots jetPtr 8 ⋆ R) m ∧
       (∀ mR, R mR → VkSsiPoly2RoAt fPtr st mR ∧ VkSsiPt2RatRoAt ptPtr mR) ∧
       ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
         vkSsiStatusOk rc → st'.Wf → st.Extends st' →
         (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiWordSlots jetPtr 8 ⋆ R) m' →
         Q (rc, ()) m')

/-! ## 4. Layer 3 Specs (Critical-Slab Monotone Arc Decomposition, `2` Fns) -/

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

/-- 16a. [Tier 2] `brep_vkssi_emit_one_arc(cur, prev, s, b, nv, out_arc) -> {1, 3}`. -/
@[expose] public def brepVkSsiEmitOneArcSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (curPtr, prevPtr, _sBv, _bBv, _nvBv, outArcPtr, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (VkSsiWordSlots outArcPtr 16 ⋆ R) m ∧
      (∀ mR, R mR → VkSsiRoWordsAt curPtr 16 mR ∧ VkSsiRoWordsAt prevPtr 16 mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64) →
        (VkSsiWordSlots outArcPtr 16 ⋆ R) m' →
        Q (rc, ()) m'

/-- 16b. [Tier 2, EXPORT] `brep_vkssi_decompose_monotone_arcs(inp, out_arcs, arcs_cap, out_n)`. -/
@[expose] public def brepVkSsiDecomposeMonotoneArcsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (inpPtr, arcsPtr, arcsCapBv, outNPtr, ()) m Q _ =>
    ((inpPtr = 0#64 ∨ arcsPtr = 0#64 ∨ outNPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (inpPtr ≠ 0#64 ∧ arcsPtr ≠ 0#64 ∧ outNPtr ≠ 0#64 ∧
     ∃ (R : Mem 64 → Prop),
       arcsCapBv.toNat ≤ vkAlgMaxCount ∧
       (VkSsiWordSlots arcsPtr (16 * arcsCapBv.toNat) ⋆ VkSsiWordSlots outNPtr 1 ⋆ R) m ∧
       (∀ mR, R mR → VkSsiDecompInRoAt inpPtr mR) ∧
       ∀ (rc : BitVec 64) (m' : Mem 64),
         vkSsiStatusOk rc →
         (VkSsiWordSlots arcsPtr (16 * arcsCapBv.toNat) ⋆ VkSsiWordSlots outNPtr 1 ⋆ R) m' →
         Q (rc, ()) m')

/-! ## 5. Layer 4 Specs (Exact 2D Algebraic DCEL Arrangement Producer, `8` Fns) -/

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

/-- 19. [Tier 2] `brep_vkssi_uf_find(parent, x, n_verts) -> root < n_verts`. -/
@[expose] public def brepVkSsiUfFindSpec : Spec [i64, i64, i64] [i64] :=
  fun (parPtr, _xBv, nvBv, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      0 < nvBv.toNat ∧ nvBv.toNat ≤ vkSsiMaxVerts ∧
      (VkSsiWordSlots parPtr nvBv.toNat ⋆ R) m ∧
      ∀ (r : BitVec 64), r.toNat < nvBv.toNat → Q (r, ()) m

/-- 20a. [Tier 2] `brep_vkssi_dcel_init_twins(verts, nv, arcs, na, out, scr) -> {1, 3}`. -/
@[expose] public def brepVkSsiDcelInitTwinsSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (vPtr, nvBv, aPtr, naBv, outPtr, scrPtr, ()) m Q _ =>
    ∃ (euPtr hesPtr cycPtr starsPtr facPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64)
      (heCap cycCap faceCap vCap hCap : Nat) (euWs : List (BitVec 64)) (R : Mem 64 → Prop),
      2 ≤ nvBv.toNat ∧ nvBv.toNat ≤ vkSsiMaxVerts ∧
      2 ≤ naBv.toNat ∧ naBv.toNat ≤ vkSsiMaxArcs ∧
      2 * naBv.toNat ≤ heCap ∧ 2 * naBv.toNat ≤ hCap ∧ nvBv.toNat ≤ vCap ∧
      (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
         heCap cycCap faceCap euWs ⋆
       VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ R) m ∧
      (∀ mR, R mR → VkSsiRoWordsAt vPtr (8 * nvBv.toNat) mR ∧
                    VkSsiRoWordsAt aPtr (16 * naBv.toNat) mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64) →
        (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
           heCap cycCap faceCap euWs ⋆
         VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ R) m' →
        Q (rc, ()) m'

/-- 20b. [Tier 2] `brep_vkssi_dcel_build_twins_stars(verts, nv, arcs, na, out, scr)`. -/
@[expose] public def brepVkSsiDcelBuildTwinsStarsSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (vPtr, nvBv, aPtr, naBv, outPtr, scrPtr, ()) m Q _ =>
    ∃ (euPtr hesPtr cycPtr starsPtr facPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64)
      (heCap cycCap faceCap vCap hCap : Nat) (euWs : List (BitVec 64)) (R : Mem 64 → Prop),
      2 ≤ nvBv.toNat ∧ nvBv.toNat ≤ vkSsiMaxVerts ∧
      2 ≤ naBv.toNat ∧ naBv.toNat ≤ vkSsiMaxArcs ∧
      2 * naBv.toNat ≤ heCap ∧ 2 * naBv.toNat ≤ hCap ∧ nvBv.toNat ≤ vCap ∧
      (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
         heCap cycCap faceCap euWs ⋆
       VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ R) m ∧
      (∀ mR, R mR → VkSsiRoWordsAt vPtr (8 * nvBv.toNat) mR ∧
                    VkSsiRoWordsAt aPtr (16 * naBv.toNat) mR) ∧
      ∀ (rc : BitVec 64) (euWs' : List (BitVec 64)) (m' : Mem 64),
        vkSsiStatusOk rc →
        (rc = 1#64 → euWs'.getD 0 0#64 = nvBv ∧
          euWs'.getD 1 0#64 = BitVec.ofNat 64 (2 * naBv.toNat)) →
        (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
           heCap cycCap faceCap euWs' ⋆
         VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ R) m' →
        Q (rc, ()) m'

/-- 21. [Tier 2] `brep_vkssi_dcel_sort_wire_stars(nv, n_he, hes, stars, vert_off, vert_deg)`. -/
@[expose] public def brepVkSsiDcelSortWireStarsSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (nvBv, nheBv, hesPtr, starsPtr, offPtr, degPtr, ()) m Q _ =>
    ∃ (heCap vCap : Nat) (R : Mem 64 → Prop),
      2 ≤ nvBv.toNat ∧ nvBv.toNat ≤ vCap ∧ vCap ≤ vkAlgMaxCount ∧
      4 ≤ nheBv.toNat ∧ nheBv.toNat ≤ heCap ∧ heCap ≤ vkAlgMaxCount ∧
      (VkSsiU32Slots hesPtr (8 * heCap) ⋆
       VkSsiWordSlots starsPtr (8 * heCap) ⋆
       VkSsiWordSlots offPtr vCap ⋆
       VkSsiWordSlots degPtr vCap ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        vkSsiStatusOk rc →
        (VkSsiU32Slots hesPtr (8 * heCap) ⋆
         VkSsiWordSlots starsPtr (8 * heCap) ⋆
         VkSsiWordSlots offPtr vCap ⋆
         VkSsiWordSlots degPtr vCap ⋆ R) m' →
        Q (rc, ()) m'

/-- 22a. [Tier 2] `brep_vkssi_dcel_cycle_is_ccw(hes, arcs, start, clen, v_min, n_he) -> {0,1,2}`. -/
@[expose] public def brepVkSsiDcelCycleIsCcwSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (hesPtr, aPtr, _startBv, _clenBv, _vminBv, nheBv, ()) m Q _ =>
    ∃ (na heCap : Nat) (R : Mem 64 → Prop),
      2 ≤ na ∧ na ≤ vkSsiMaxArcs ∧ nheBv.toNat = 2 * na ∧ 2 * na ≤ heCap ∧
      heCap ≤ vkAlgMaxCount ∧
      (VkSsiU32Slots hesPtr (8 * heCap) ⋆ R) m ∧
      (∀ mR, R mR → VkSsiRoWordsAt aPtr (16 * na) mR) ∧
      ∀ (ret : BitVec 64), (ret = 0#64 ∨ ret = 1#64 ∨ ret = 2#64) → Q (ret, ()) m

/-- 22b. [Tier 2] `brep_vkssi_dcel_extract_cycles(verts, arcs, n_he, out, scr, out_n_ccw)`. -/
@[expose] public def brepVkSsiDcelExtractCyclesSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (vPtr, aPtr, nheBv, outPtr, scrPtr, nccwPtr, ()) m Q _ =>
    ∃ (euPtr hesPtr cycPtr starsPtr facPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64)
      (nv na heCap cycCap faceCap vCap hCap : Nat) (euWs : List (BitVec 64))
      (R : Mem 64 → Prop),
      nccwPtr = euPtr + 40#64 ∧
      2 ≤ nv ∧ nv ≤ vCap ∧ nv ≤ vkSsiMaxVerts ∧
      2 ≤ na ∧ na ≤ vkSsiMaxArcs ∧ nheBv.toNat = 2 * na ∧
      2 * na ≤ heCap ∧ 2 * na ≤ hCap ∧
      euWs.getD 0 0#64 = BitVec.ofNat 64 nv ∧
      (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
         heCap cycCap faceCap euWs ⋆
       VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ R) m ∧
      (∀ mR, R mR → VkSsiRoWordsAt vPtr (8 * nv) mR ∧ VkSsiRoWordsAt aPtr (16 * na) mR) ∧
      ∀ (rc : BitVec 64) (euWs' : List (BitVec 64)) (m' : Mem 64),
        vkSsiStatusOk rc →
        (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
           heCap cycCap faceCap euWs' ⋆
         VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ R) m' →
        Q (rc, ()) m'

/-- 23a. [Tier 2] `brep_vkssi_dcel_ray_climb_cw`: vertical-ray climb for CW hole cycle. -/
@[expose] public def brepVkSsiDcelRayClimbCwSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aPtr, naBv, _cBv, ncycBv, cycPtr, hcPtr, ()) m Q _ =>
    ∃ (cycCap hCap : Nat) (R : Mem 64 → Prop),
      1 ≤ naBv.toNat ∧ naBv.toNat ≤ vkSsiMaxArcs ∧
      ncycBv.toNat ≤ cycCap ∧ cycCap ≤ vkAlgMaxCount ∧
      2 * naBv.toNat ≤ hCap ∧ hCap ≤ vkAlgMaxCount ∧
      (VkSsiU32Slots cycPtr (8 * cycCap) ⋆ VkSsiWordSlots hcPtr hCap ⋆ R) m ∧
      (∀ mR, R mR → VkSsiRoWordsAt aPtr (16 * naBv.toNat) mR) ∧
      ∀ (ret : BitVec 64), Q (ret, ()) m

/-- 23b. [Tier 2, EXPORT] `brep_vkssi_dcel_bind_holes(arcs, na, n_he, n_ccw, out, scr)`. -/
@[expose] public def brepVkSsiDcelBindHolesSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aPtr, naBv, _nheBv, _nccwBv, outPtr, scrPtr, ()) m Q _ =>
    ((aPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (aPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
     ∃ (euPtr hesPtr cycPtr starsPtr facPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64)
       (heCap cycCap faceCap vCap hCap : Nat) (euWs : List (BitVec 64)) (R : Mem 64 → Prop),
       euPtr ≠ 0#64 ∧ hesPtr ≠ 0#64 ∧ cycPtr ≠ 0#64 ∧ facPtr ≠ 0#64 ∧ hcPtr ≠ 0#64 ∧
       (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
          heCap cycCap faceCap euWs ⋆
        VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ R) m ∧
       (∀ mR, R mR → naBv.toNat ≤ vkSsiMaxArcs → VkSsiRoWordsAt aPtr (16 * naBv.toNat) mR) ∧
       ∀ (rc : BitVec 64) (euWs' : List (BitVec 64)) (m' : Mem 64),
         vkSsiStatusOk rc →
         (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
            heCap cycCap faceCap euWs' ⋆
          VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ R) m' →
         Q (rc, ()) m')

/-- 24. [Tier 2, EXPORT] `brep_vkssi_arrange_uv_dcel(verts, nv, arcs, na, out, scr)`. -/
@[expose] public def brepVkSsiArrangeUvDcelSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (vPtr, nvBv, aPtr, naBv, outPtr, scrPtr, ()) m Q _ =>
    ((vPtr = 0#64 ∨ aPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (vPtr ≠ 0#64 ∧ aPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
     ∃ (euPtr hesPtr cycPtr starsPtr facPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64)
       (heCap cycCap faceCap vCap hCap : Nat) (euWs : List (BitVec 64)) (R : Mem 64 → Prop),
       euPtr ≠ 0#64 ∧ hesPtr ≠ 0#64 ∧ cycPtr ≠ 0#64 ∧ starsPtr ≠ 0#64 ∧ facPtr ≠ 0#64 ∧
       degPtr ≠ 0#64 ∧ offPtr ≠ 0#64 ∧ hcPtr ≠ 0#64 ∧ ufPtr ≠ 0#64 ∧ cmPtr ≠ 0#64 ∧
       (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
          heCap cycCap faceCap euWs ⋆
        VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ R) m ∧
       (∀ mR, R mR →
         (nvBv.toNat ≤ vkSsiMaxVerts → VkSsiRoWordsAt vPtr (8 * nvBv.toNat) mR) ∧
         (naBv.toNat ≤ vkSsiMaxArcs → VkSsiRoWordsAt aPtr (16 * naBv.toNat) mR)) ∧
       ∀ (rc : BitVec 64) (euWs' : List (BitVec 64)) (m' : Mem 64),
         vkSsiStatusOk rc →
         (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
            heCap cycCap faceCap euWs' ⋆
          VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ R) m' →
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
