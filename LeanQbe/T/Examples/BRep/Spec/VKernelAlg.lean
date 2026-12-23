/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.VKernelAlg

/-!
# Arch-Free `Spec.XFree` Separation-Logic Contracts for Stage V2 `NativeBRepVKernelAlg`
  (`BRep/Spec/VKernelAlg.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `51` (`24` exported + `27`
internal) pure-GPR dual-arch (`Amd64` + `Arm64`) functions in `BRep/Src/VKernelAlg.lean`:
- Layer 1 (`VkBigInt` & `VkDyadicBall`, `19` fns: `8` exported + `11` internal): `copy_num`,
  `copy_rat`, `bi_cmp_mag`, `bi_cmp`, `mag_add`, `mag_sub`, `bi_add_sub`, `bi_mul`, `bi_gcd_u64`,
  `divrem_shl1`, `divrem_sub_trim`, `divrem_core_loop`, `bi_divrem_mag`, `bi_div_exact`, `bi_gcd`,
  `ball_norm_k`, `ball_add_m`, `ball_add_r`, `ball_add_e`, `ball_eval_poly1`.
- Layer 2 (`VkPoly1`, Sturm, & `VkAlgReal`, `12` fns: `8` exported + `4` internal): `rat_cmp`,
  `poly1_eval_rat_sgn`, `poly1_deriv`, `poly1_prim_part`, `poly1_pseudo_rem`, `poly1_div_exact`,
  `poly1_gcd_prs`, `poly1_squarefree`, `poly1_sturm_count`, `bisect_rat_step`, `algreal_refine`,
  `algreal_cmp`.
- Layer 3 (`VkPoly2`, Bareiss Sylvester Resultant, & Curve Certification, `15` fns: `7` exported +
  `8` internal): `poly2_lc_v`, `poly2_deriv_uv`, `poly2_eval_u_rat`, `mat_det_bareiss`,
  `newton_interp`, `poly2_resultant_v`, `poly2_vsf_sample`, `poly2_vsf_interp`,
  `poly2_vsf_ucontent`, `poly2_v_squarefree`, `poly2_disc_v`, `check_fiber_side`,
  `cert_curve_fibers`, `cert_curve_in_halfspace`, `check_alg_curves_disjoint`.
- Layer 4 (Exact Cyclotomic `Q(cos 2pi/n)`, `4` fns: `1` exported + `3` internal):
  `build_cyclo_raw`, `bisect_sqrt_bound`, `cyclo_bracket_frame`, `cyclotomic_cos_minpoly`.

## 100% Tier-1 End-to-End `byteSem` Functional Verification (`51 / 51` fns)
ALL `51` (`24` exported + `27` internal) functions across Layers 1–4 carry full machine-checked
mathematical value equalities and `CReal` soundness contracts directly through
`ModuleOk` -> `Realization byteSem` (`0` Tier-2 memory-only functions):
- Layer 1 (`20` fns): exact arbitrary-precision base-`2^32` signed integer arithmetic, Euclidean
  division/GCD, and outward-rounded dyadic-ball Horner sign soundness over `CReal`.
- Layer 2 (`12` fns): exact rational comparison, Horner evaluation, formal derivative, primitive
  part, positive-multiplier pseudo-remainder, exact `ℤ[x]` division, primitive PRS GCD (`ℚ[x]`
  Bézout), square-free decomposition, exact Sturm distinct real-root counting (`(a, b]` and
  `(-∞, +∞)`), isolating bracket refinement (`2^-steps` width), and exact `VkAlgReal` comparison.
- Layer 3 (`15` fns): exact bivariate `lc_v`, `∂F/∂u`/`∂F/∂v`, homogeneous `u = p/q` fiber
  specialization, fraction-free Bareiss determinant (`vkAlgDetReal`), Newton forward-difference
  interpolation, exact Sylvester resultant `Res_v(F, G)(u)`, `v`-squarefree stripping &
  discriminant, fiber-side root exclusion, `CReal` curve-in-halfspace soundness, and `CReal`
  algebraic curve disjointness soundness.
- Layer 4 (`4` fns): exact Chebyshev raw cyclotomic polynomials `F_d`, 16-step dyadic `sqrt`
  bounds, Sturm largest-root + `sin` bracket isolation, and exact cyclotomic minimal polynomial
  `Ψ_n(x)` + conjugate-free isolating `SO(2)` frame for `(cos(2π/n), sin(2π/n))` (`3 ≤ n ≤ 32`).

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports, `0` cross-subsystem
`Spec` imports, `0` blanket `public section`, `100%` explicit `@[expose] public def`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Separation-Logic Heap Predicates & Stratified Scratch Bands -/

/-- Valid fail-closed return status code for Stage V2 algebraic operations. -/
@[expose] public def vkAlgStatusOk (rc : BitVec 64) : Prop :=
  rc = 1#64 ∨ rc = 2#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64

/-- Committed-in-arena validity of a `VkAlgNumModel` inside `st`. -/
@[expose] public def VkAlgNumInArena (st : VkAlgArenaState) (n : VkAlgNumModel) : Prop :=
  n.off + n.len ≤ st.len ∧ VkAlgNumWf st.limbs n

/-- Committed-in-arena validity of a positive-denominator `VkAlgRatModel` inside `st`. -/
@[expose] public def VkAlgRatInArena (st : VkAlgArenaState) (q : VkAlgRatModel) : Prop :=
  VkAlgNumInArena st q.num ∧ VkAlgNumInArena st q.den ∧ 0 < q.den.len ∧ q.den.neg = 0

/-- Flat writable `u64` word buffer of length `nWords` starting at `base`. -/
@[expose] public def VkAlgWordSlots (base : BitVec 64) (nWords : Nat) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = nWords ∧ array64 base ws m

/-- Read-only contiguous `u64` array starting at `base` (stride `8`). -/
@[expose] public def VkAlgU64RoArrayAt (base : BitVec 64) (xs : List Nat) (m : Mem 64) : Prop :=
  xs.length < 2 ^ 60 ∧
  ∀ (i : Nat) (hi : i < xs.length),
    xs[i]'hi < 2 ^ 64 ∧
    loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some (BitVec.ofNat 64 (xs[i]'hi))

/-- Owned contiguous `u64` array starting at `base` (stride `8`). -/
@[expose] public def VkAlgU64ArrayAt (base : BitVec 64) (xs : List Nat) : Mem 64 → Prop :=
  fun m =>
    (∀ x ∈ xs, x < 2 ^ 64) ∧
    array64 base (xs.map (BitVec.ofNat 64)) m

/-- Encode a 32-byte `VkAlgNumModel` into 4 `u64` words. -/
@[expose] public def vkAlgNumWords (n : VkAlgNumModel) : List (BitVec 64) :=
  [BitVec.ofNat 64 n.off, BitVec.ofNat 64 n.len, BitVec.ofNat 64 n.neg, BitVec.ofNat 64 n.pad]

/-- Read-only 32-byte `BrepVkAlgNum` at `p`. -/
@[expose] public def VkAlgNumRoAt (p : BitVec 64) (n : VkAlgNumModel) (m : Mem 64) : Prop :=
  n.off < 2 ^ 64 ∧ n.len < 2 ^ 64 ∧ n.neg < 2 ^ 64 ∧ n.pad < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 n.off) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 n.len) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 n.neg) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 n.pad)

/-- Owned 32-byte `BrepVkAlgNum` at `p`. -/
@[expose] public def VkAlgNumAt (p : BitVec 64) (n : VkAlgNumModel) : Mem 64 → Prop :=
  fun m =>
    n.off < 2 ^ 64 ∧ n.len < 2 ^ 64 ∧ n.neg < 2 ^ 64 ∧ n.pad < 2 ^ 64 ∧
    array64 p (vkAlgNumWords n) m

/-- Owned writable 32-byte `BrepVkAlgNum` slot at `p`. -/
@[expose] public def VkAlgNumSlot (p : BitVec 64) : Mem 64 → Prop :=
  VkAlgWordSlots p 4

/-- Owned contiguous `BrepVkAlgNum` array (`xs.length` elements, flat `array64`). -/
@[expose] public def VkAlgNumArrayAt (p : BitVec 64) (xs : List VkAlgNumModel) : Mem 64 → Prop :=
  fun m =>
    (∀ n ∈ xs, n.off < 2 ^ 64 ∧ n.len < 2 ^ 64 ∧ n.neg < 2 ^ 64 ∧ n.pad < 2 ^ 64) ∧
    array64 p (xs.flatMap vkAlgNumWords) m

/-- Read-only contiguous `BrepVkAlgNum` array (`stride 32`). -/
@[expose] public def VkAlgNumRoArrayAt (base : BitVec 64) (xs : List VkAlgNumModel)
    (m : Mem 64) : Prop :=
  xs.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < xs.length),
    VkAlgNumRoAt (base + BitVec.ofNat 64 (32 * i)) (xs[i]'hi) m

/-- Read-only 64-byte `BrepVkAlgRat` at `p`. -/
@[expose] public def VkAlgRatRoAt (p : BitVec 64) (q : VkAlgRatModel) (m : Mem 64) : Prop :=
  VkAlgNumRoAt p q.num m ∧ VkAlgNumRoAt (p + 32#64) q.den m

/-- Owned 64-byte `BrepVkAlgRat` at `p`. -/
@[expose] public def VkAlgRatAt (p : BitVec 64) (q : VkAlgRatModel) : Mem 64 → Prop :=
  VkAlgNumAt p q.num ⋆ VkAlgNumAt (p + 32#64) q.den

/-- Owned writable 64-byte `BrepVkAlgRat` slot at `p`. -/
@[expose] public def VkAlgRatSlot (p : BitVec 64) : Mem 64 → Prop :=
  VkAlgWordSlots p 8

/-- Read-only 32-byte `BrepVkAlgBall` at `p`. -/
@[expose] public def VkAlgBallRoAt (p : BitVec 64) (b : VkAlgBall) (m : Mem 64) : Prop :=
  -2 ^ 63 ≤ b.mid ∧ b.mid < 2 ^ 63 ∧ b.rad < 2 ^ 64 ∧ -2 ^ 63 ≤ b.exp ∧ b.exp < 2 ^ 63 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 b.mid) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 b.rad) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 b.exp)

/-- Owned `BrepVkAlgArena` header + limb buffer (WITHOUT `tmp[0..15]`). -/
@[expose] public def VkAlgArenaLimbsAt (arenaPtr limbsPtr tmpPtr : BitVec 64)
    (st : VkAlgArenaState) : Mem 64 → Prop :=
  fun m =>
    st.Wf ∧
    (array64 arenaPtr
      [ limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr ] ⋆
     VkAlgU64ArrayAt limbsPtr st.limbs) m

/-- Owned `BrepVkAlgArena` + `tmp[0..k-1]` (`k ≤ 16`) for stratified framing. -/
@[expose] public def VkAlgArenaPrefixAt (arenaPtr limbsPtr tmpPtr : BitVec 64)
    (st : VkAlgArenaState) (k : Nat) : Mem 64 → Prop :=
  VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr (4 * k)

/-- Full owned `BrepVkAlgArena` with all `16` `tmp[0..15]` scratch slots. -/
@[expose] public def VkAlgArenaAt (arenaPtr : BitVec 64) (st : VkAlgArenaState) : Mem 64 → Prop :=
  fun m =>
    ∃ (limbsPtr tmpPtr : BitVec 64),
      VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 m

/-- Read-only 32-byte `BrepVkAlgPoly1` header + its coefficient array. -/
@[expose] public def VkAlgPoly1RoAt (p : BitVec 64) (poly : VkAlgPoly1Model) (m : Mem 64) : Prop :=
  ∃ cPtr : BitVec 64,
    poly.coeffs.length ≤ poly.cap ∧ poly.cap ≤ vkAlgMaxPoly1Len ∧ poly.pad < 2 ^ 64 ∧
    loadVal m i64 p = some cPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 poly.coeffs.length) ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 poly.cap) ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 poly.pad) ∧
    VkAlgNumRoArrayAt cPtr poly.coeffs m

/-- Owned writable `BrepVkAlgPoly1` buffer (header + `cap` coefficient slots). -/
@[expose] public def VkAlgPoly1BufSlot (p cPtr : BitVec 64) (cap : Nat) : Mem 64 → Prop :=
  fun m =>
    cap ≤ vkAlgMaxPoly1Len ∧
    ∃ len pad : BitVec 64,
      (array64 p [cPtr, len, BitVec.ofNat 64 cap, pad] ⋆ VkAlgWordSlots cPtr (4 * cap)) m

/-- Owned valid `BrepVkAlgPoly1` written inside `st` (`len ≤ cap`, all coeffs in `st`, norm). -/
@[expose] public def VkAlgPoly1BufAt (p cPtr : BitVec 64) (cap : Nat) (st : VkAlgArenaState)
    (cs : List VkAlgNumModel) : Mem 64 → Prop :=
  fun m =>
    cs.length ≤ cap ∧ cap ≤ vkAlgMaxPoly1Len ∧
    (∀ n ∈ cs, VkAlgNumInArena st n) ∧
    (∀ h : 0 < cs.length, 0 < (cs[cs.length - 1]'(by omega)).len) ∧
    ∃ pad : BitVec 64,
      (array64 p [cPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad] ⋆
       VkAlgNumArrayAt cPtr cs ⋆
       VkAlgWordSlots (cPtr + BitVec.ofNat 64 (32 * cs.length)) (4 * (cap - cs.length))) m

/-- Owned `BrepVkAlgReal` (header + mutable `[lo, hi]` brackets, coeffs read-only at `cPtr`). -/
@[expose] public def VkAlgRealAt (p cPtr : BitVec 64) (st : VkAlgArenaState)
    (poly : VkAlgPoly1Model) (lo hi : VkAlgRatModel) : Mem 64 → Prop :=
  fun m =>
    VkAlgRatInArena st lo ∧ VkAlgRatInArena st hi ∧
    (∀ n ∈ poly.coeffs, VkAlgNumInArena st n) ∧
    poly.coeffs.length ≤ poly.cap ∧ poly.cap ≤ vkAlgMaxPoly1Len ∧ poly.pad < 2 ^ 64 ∧
    (array64 p [cPtr, BitVec.ofNat 64 poly.coeffs.length, BitVec.ofNat 64 poly.cap,
       BitVec.ofNat 64 poly.pad] ⋆
     VkAlgRatAt (p + 32#64) lo ⋆ VkAlgRatAt (p + 96#64) hi) m

/-- Read-only 160-byte `BrepVkAlgReal` at `p`. -/
@[expose] public def VkAlgRealRoAt (p : BitVec 64) (r : VkAlgRealModel) (m : Mem 64) : Prop :=
  VkAlgPoly1RoAt p r.poly m ∧ VkAlgRatRoAt (p + 32#64) r.lo m ∧ VkAlgRatRoAt (p + 96#64) r.hi m

/-- Read-only 32-byte `BrepVkAlgPoly2` header + flat `v`-major coeff grid (`len_v * stride_u`). -/
@[expose] public def VkAlgPoly2RoAt (p : BitVec 64) (lenU lenV strideU : Nat)
    (grid : List VkAlgNumModel) (m : Mem 64) : Prop :=
  ∃ cPtr : BitVec 64,
    lenU ≤ strideU ∧ strideU ≤ vkAlgMaxBivLen ∧ lenV ≤ vkAlgMaxBivLen ∧
    grid.length = lenV * strideU ∧
    loadVal m i64 p = some cPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 lenU) ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 lenV) ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 strideU) ∧
    VkAlgNumRoArrayAt cPtr grid m

/-- Owned writable `BrepVkAlgPoly2` buffer (header + `13 * strideU` coefficient slots). -/
@[expose] public def VkAlgPoly2BufSlot (p cPtr : BitVec 64) (strideU : Nat) : Mem 64 → Prop :=
  fun m =>
    strideU ≤ vkAlgMaxBivLen ∧
    ∃ lu lv : BitVec 64,
      (array64 p [cPtr, lu, lv, BitVec.ofNat 64 strideU] ⋆
       VkAlgWordSlots cPtr (4 * (vkAlgMaxBivLen * strideU))) m

/-- Active subgrid validity (`j < lenV`, `i < lenU`) of a flat `BrepVkAlgPoly2` grid in `st`. -/
@[expose] public def VkAlgPoly2GridInArena (st : VkAlgArenaState) (lenU lenV strideU : Nat)
    (grid : List VkAlgNumModel) : Prop :=
  ∀ j i, j < lenV → i < lenU → ∀ h : j * strideU + i < grid.length,
    VkAlgNumInArena st (grid[j * strideU + i]'h)

/-- Owned valid `BrepVkAlgPoly2` with explicit flat coefficient grid `grid` in `st`. -/
@[expose] public def VkAlgPoly2BufGridAt (p cPtr : BitVec 64) (strideU : Nat)
    (st : VkAlgArenaState) (lenU lenV : Nat) (grid : List VkAlgNumModel) : Mem 64 → Prop :=
  fun m =>
    lenU ≤ strideU ∧ strideU ≤ vkAlgMaxBivLen ∧ lenV ≤ vkAlgMaxBivLen ∧
    grid.length = lenV * strideU ∧
    VkAlgPoly2GridInArena st lenU lenV strideU grid ∧
    (array64 p [cPtr, BitVec.ofNat 64 lenU, BitVec.ofNat 64 lenV, BitVec.ofNat 64 strideU] ⋆
     VkAlgNumArrayAt cPtr grid ⋆
     VkAlgWordSlots (cPtr + BitVec.ofNat 64 (32 * (lenV * strideU)))
       (4 * ((vkAlgMaxBivLen - lenV) * strideU))) m

/-- Owned valid `BrepVkAlgPoly2` written inside `st`. -/
@[expose] public def VkAlgPoly2BufAt (p cPtr : BitVec 64) (strideU : Nat) (st : VkAlgArenaState)
    (lenU lenV : Nat) : Mem 64 → Prop :=
  fun m =>
    lenU ≤ strideU ∧ strideU ≤ vkAlgMaxBivLen ∧ lenV ≤ vkAlgMaxBivLen ∧
    ∃ grid : List VkAlgNumModel,
      grid.length = lenV * strideU ∧
      VkAlgPoly2GridInArena st lenU lenV strideU grid ∧
      (array64 p [cPtr, BitVec.ofNat 64 lenU, BitVec.ofNat 64 lenV, BitVec.ofNat 64 strideU] ⋆
       VkAlgNumArrayAt cPtr grid ⋆
       VkAlgWordSlots (cPtr + BitVec.ofNat 64 (32 * (lenV * strideU)))
         (4 * ((vkAlgMaxBivLen - lenV) * strideU))) m

/-- Read-only 160-byte `BrepVkAlgCurveSeg` at `p`. -/
@[expose] public def VkAlgCurveSegRoAt (p : BitVec 64) (lenU lenV strideU : Nat)
    (grid : List VkAlgNumModel) (u0 u1 : VkAlgRatModel) (m : Mem 64) : Prop :=
  VkAlgPoly2RoAt p lenU lenV strideU grid m ∧
  VkAlgRatRoAt (p + 32#64) u0 m ∧ VkAlgRatRoAt (p + 96#64) u1 m

/-- Read-only 96-byte `BrepVkAlgLinHalf` at `p`. -/
@[expose] public def VkAlgLinHalfRoAt (p : BitVec 64) (lin : VkAlgLinHalfModel)
    (m : Mem 64) : Prop :=
  VkAlgNumRoAt p lin.a m ∧ VkAlgNumRoAt (p + 32#64) lin.b m ∧ VkAlgNumRoAt (p + 64#64) lin.c m

/-- Read-only 128-byte `BrepVkAlgRatRange` at `p`. -/
@[expose] public def VkAlgRatRangeRoAt (p : BitVec 64) (rng : VkAlgRatRangeModel)
    (m : Mem 64) : Prop :=
  VkAlgRatRoAt p rng.uL m ∧ VkAlgRatRoAt (p + 64#64) rng.uR m

/-- Owned writable 288-byte `BrepVkAlgCycloFrame` output buffer (`psi_2cos` + 4 rat slots). -/
@[expose] public def VkAlgCycloFrameSlot (p cPtr : BitVec 64) (cap : Nat) : Mem 64 → Prop :=
  VkAlgPoly1BufSlot p cPtr cap ⋆ VkAlgWordSlots (p + 32#64) 32

/-- Owned valid 288-byte `BrepVkAlgCycloFrame` written inside `st`. -/
@[expose] public def VkAlgCycloFrameAt (p cPtr : BitVec 64) (cap : Nat) (st : VkAlgArenaState)
    (psi : List VkAlgNumModel) (cLo cHi sLo sHi : VkAlgRatModel) : Mem 64 → Prop :=
  fun m =>
    VkAlgRatInArena st cLo ∧ VkAlgRatInArena st cHi ∧
    VkAlgRatInArena st sLo ∧ VkAlgRatInArena st sHi ∧
    (VkAlgPoly1BufAt p cPtr cap st psi ⋆
     VkAlgRatAt (p + 32#64) cLo ⋆ VkAlgRatAt (p + 96#64) cHi ⋆
     VkAlgRatAt (p + 160#64) sLo ⋆ VkAlgRatAt (p + 224#64) sHi) m

/-- Read-only 64-byte `BrepVkAlgScratch` header (never mutated by any kernel function!). -/
@[expose] public def VkAlgScratchHdrRoAt (scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
    (nCap pCap bCap rCap : Nat) (m : Mem 64) : Prop :=
  3584 ≤ nCap ∧ nCap ≤ vkAlgMaxCount ∧
  32 ≤ pCap ∧ pCap ≤ vkAlgMaxCount ∧
  8 ≤ bCap ∧ bCap ≤ vkAlgMaxCount ∧
  16 ≤ rCap ∧ rCap ≤ vkAlgMaxCount ∧
  loadVal m i64 scrPtr = some numsPtr ∧
  loadVal m i64 (scrPtr + 8#64) = some (BitVec.ofNat 64 nCap) ∧
  loadVal m i64 (scrPtr + 16#64) = some polysPtr ∧
  loadVal m i64 (scrPtr + 24#64) = some (BitVec.ofNat 64 pCap) ∧
  loadVal m i64 (scrPtr + 32#64) = some bivsPtr ∧
  loadVal m i64 (scrPtr + 40#64) = some (BitVec.ofNat 64 bCap) ∧
  loadVal m i64 (scrPtr + 48#64) = some ratsPtr ∧
  loadVal m i64 (scrPtr + 56#64) = some (BitVec.ofNat 64 rCap)

/-- Full owned `BrepVkAlgScratch` (all 4 mutable backing buffers). -/
@[expose] public def VkAlgScratchAt (scrPtr : BitVec 64) : Mem 64 → Prop :=
  fun m =>
    ∃ (numsPtr polysPtr bivsPtr ratsPtr : BitVec 64) (nCap pCap bCap rCap : Nat),
      3584 ≤ nCap ∧ nCap ≤ vkAlgMaxCount ∧
      32 ≤ pCap ∧ pCap ≤ vkAlgMaxCount ∧
      8 ≤ bCap ∧ bCap ≤ vkAlgMaxCount ∧
      16 ≤ rCap ∧ rCap ≤ vkAlgMaxCount ∧
      (array64 scrPtr
        [ numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap
        , bivsPtr, BitVec.ofNat 64 bCap, ratsPtr, BitVec.ofNat 64 rCap ] ⋆
       VkAlgWordSlots numsPtr (4 * nCap) ⋆
       VkAlgWordSlots polysPtr (4 * pCap) ⋆
       VkAlgWordSlots bivsPtr (4 * bCap) ⋆
       VkAlgWordSlots ratsPtr (8 * rCap)) m

/-! ## 2. Layer 1 Contracts (`copy_num` .. `ball_eval_poly1`, 13 functions) -/

/-- 0a. `brep_vkalg_copy_num(dst, src) -> BREP_OK` copies a 4-word `BrepVkAlgNum` descriptor. -/
@[expose] public def brepVkAlgCopyNumSpec : Spec [i64, i64] [i64] :=
  fun (dstPtr, srcPtr, ()) m Q _ =>
    ∃ (n : VkAlgNumModel) (R : Mem 64 → Prop),
      (VkAlgNumSlot dstPtr ⋆ R) m ∧
      (∀ mR, R mR → VkAlgNumRoAt srcPtr n mR) ∧
      ∀ m', (VkAlgNumAt dstPtr { n with pad := 0 } ⋆ R) m' → Q (1#64, ()) m'

/-- 0b. `brep_vkalg_copy_rat(dst, src) -> BREP_OK` copies an 8-word `BrepVkAlgRat` descriptor. -/
@[expose] public def brepVkAlgCopyRatSpec : Spec [i64, i64] [i64] :=
  fun (dstPtr, srcPtr, ()) m Q _ =>
    ∃ (q : VkAlgRatModel) (R : Mem 64 → Prop),
      (VkAlgRatSlot dstPtr ⋆ R) m ∧
      (∀ mR, R mR → VkAlgRatRoAt srcPtr q mR) ∧
      ∀ m',
        (VkAlgRatAt dstPtr ⟨{ q.num with pad := 0 }, { q.den with pad := 0 }⟩ ⋆ R) m' →
        Q (1#64, ()) m'

/-- 1. `brep_vkalg_bi_cmp_mag(limbs, off_a, len_a, off_b, len_b) -> {-1, 0, +1}`. -/
@[expose] public def brepVkAlgBiCmpMagSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (limbsPtr, offABv, lenABv, offBBv, lenBBv, ()) m Q _ =>
    ∃ (limbs : List Nat),
      VkAlgU64RoArrayAt limbsPtr limbs m ∧
      let na : VkAlgNumModel := ⟨offABv.toNat, lenABv.toNat, 0, 0⟩
      let nb : VkAlgNumModel := ⟨offBBv.toNat, lenBBv.toNat, 0, 0⟩
      VkAlgNumWf limbs na ∧ VkAlgNumWf limbs nb ∧
      let va := vkAlgLimbsVal (vkAlgNumSlice limbs na)
      let vb := vkAlgLimbsVal (vkAlgNumSlice limbs nb)
      Q (BitVec.ofInt 64 (vkAlgIntSign ((va : Int) - (vb : Int))), ()) m

/-- 2. `brep_vkalg_bi_cmp(limbs, a, b) -> {-1, 0, +1}` exact signed comparison. -/
@[expose] public def brepVkAlgBiCmpSpec : Spec [i64, i64, i64] [i64] :=
  fun (limbsPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (limbs : List Nat) (a b : VkAlgNumModel),
      VkAlgU64RoArrayAt limbsPtr limbs m ∧
      VkAlgNumRoAt aPtr a m ∧ VkAlgNumRoAt bPtr b m ∧
      VkAlgNumWf limbs a ∧ VkAlgNumWf limbs b ∧
      Q (BitVec.ofInt 64 (vkAlgIntSign (vkAlgNumVal limbs a - vkAlgNumVal limbs b)), ()) m

/-- 3a. `brep_vkalg_mag_add(arena, hi, lo, rneg, out) -> {1, 5}` exact unsigned sum. -/
@[expose] public def brepVkAlgMagAddSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, hiPtr, loPtr, rnegBv, outPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (hi lo : VkAlgNumModel)
      (R : Mem 64 → Prop),
      VkAlgNumInArena st hi ∧ VkAlgNumInArena st lo ∧
      0 < hi.len ∧ lo.len ≤ hi.len ∧ rnegBv.toNat ≤ 1 ∧
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → VkAlgNumRoAt hiPtr hi mR ∧ VkAlgNumRoAt loPtr lo mR) ∧
      let mag : Nat :=
        vkAlgLimbsVal (vkAlgNumSlice st.limbs hi) + vkAlgLimbsVal (vkAlgNumSlice st.limbs lo)
      let target : Int := if rnegBv.toNat = 1 then -(mag : Int) else (mag : Int)
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ res : VkAlgNumModel,
          VkAlgNumInArena st' res ∧
          vkAlgNumVal st'.limbs res = target ∧
          (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m') →
        (rc = 5#64 →
          (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumSlot outPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 3b. `brep_vkalg_mag_sub(arena, hi, lo, rneg, out) -> {1, 5}` exact unsigned difference. -/
@[expose] public def brepVkAlgMagSubSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, hiPtr, loPtr, rnegBv, outPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (hi lo : VkAlgNumModel)
      (R : Mem 64 → Prop),
      VkAlgNumInArena st hi ∧ VkAlgNumInArena st lo ∧
      0 < hi.len ∧ lo.len ≤ hi.len ∧ rnegBv.toNat ≤ 1 ∧
      vkAlgLimbsVal (vkAlgNumSlice st.limbs lo) < vkAlgLimbsVal (vkAlgNumSlice st.limbs hi) ∧
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → VkAlgNumRoAt hiPtr hi mR ∧ VkAlgNumRoAt loPtr lo mR) ∧
      let mag : Nat :=
        vkAlgLimbsVal (vkAlgNumSlice st.limbs hi) - vkAlgLimbsVal (vkAlgNumSlice st.limbs lo)
      let target : Int := if rnegBv.toNat = 1 then -(mag : Int) else (mag : Int)
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ res : VkAlgNumModel,
          VkAlgNumInArena st' res ∧
          vkAlgNumVal st'.limbs res = target ∧
          (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m') →
        (rc = 5#64 →
          (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumSlot outPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 3. `brep_vkalg_bi_add_sub(arena, a, b, flip_b, out) -> {1, 5}` exact signed `a ± b`. -/
@[expose] public def brepVkAlgBiAddSubSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, flipBv, outPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (a b : VkAlgNumModel)
      (R : Mem 64 → Prop),
      VkAlgNumInArena st a ∧ VkAlgNumInArena st b ∧
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR) ∧
      let target : Int :=
        if flipBv.toNat % 2 = 1 then vkAlgNumVal st.limbs a - vkAlgNumVal st.limbs b
        else vkAlgNumVal st.limbs a + vkAlgNumVal st.limbs b
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ res : VkAlgNumModel,
          VkAlgNumInArena st' res ∧
          vkAlgNumVal st'.limbs res = target ∧
          (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m') →
        (rc = 5#64 →
          (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumSlot outPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 4. `brep_vkalg_bi_mul(arena, a, b, out) -> {1, 5}` exact schoolbook `a * b`. -/
@[expose] public def brepVkAlgBiMulSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, outPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (a b : VkAlgNumModel)
      (R : Mem 64 → Prop),
      VkAlgNumInArena st a ∧ VkAlgNumInArena st b ∧
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR) ∧
      let target : Int := vkAlgNumVal st.limbs a * vkAlgNumVal st.limbs b
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ res : VkAlgNumModel,
          VkAlgNumInArena st' res ∧
          vkAlgNumVal st'.limbs res = target ∧
          (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m') →
        (rc = 5#64 →
          (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumSlot outPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 5. `brep_vkalg_bi_gcd_u64(a, b) -> gcd(a, b)` exact 64-bit Euclidean GCD. -/
@[expose] public def brepVkAlgBiGcdU64Spec : Spec [i64, i64] [i64] :=
  fun (aBv, bBv, ()) m Q _ =>
    Q (BitVec.ofNat 64 (Nat.gcd aBv.toNat bBv.toNat), ()) m

/-- 6a0. `brep_vkalg_divrem_shl1(limbs, r_off, rlen, bit)` exact left-shift by 1 bit + insert. -/
@[expose] public def brepVkAlgDivremShl1Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (limbsPtr, rOffBv, rlenBv, bitBv, ()) m Q _ =>
    ∃ (limbs : List Nat) (R : Mem 64 → Prop),
      rOffBv.toNat + rlenBv.toNat + 1 ≤ limbs.length ∧ limbs.length < 2 ^ 60 ∧
      bitBv.toNat ≤ 1 ∧ VkAlgNumWf limbs ⟨rOffBv.toNat, rlenBv.toNat, 0, 0⟩ ∧
      (VkAlgU64ArrayAt limbsPtr limbs ⋆ R) m ∧
      ∀ (rl' : BitVec 64) (limbs' : List Nat) (m' : Mem 64),
        limbs'.length = limbs.length → rl'.toNat ≤ rlenBv.toNat + 1 →
        (∀ p, p < rOffBv.toNat → limbs'.getD p 0 = limbs.getD p 0) →
        VkAlgNumWf limbs' ⟨rOffBv.toNat, rl'.toNat, 0, 0⟩ →
        vkAlgLimbsVal ((limbs'.drop rOffBv.toNat).take rl'.toNat) =
          2 * vkAlgLimbsVal ((limbs.drop rOffBv.toNat).take rlenBv.toNat) + bitBv.toNat →
        (VkAlgU64ArrayAt limbsPtr limbs' ⋆ R) m' →
        Q (rl', ()) m'

/-- 6a1. `brep_vkalg_divrem_sub_trim(limbs, r_off, rlen, boff, blen)` exact in-place `r -= b`. -/
@[expose] public def brepVkAlgDivremSubTrimSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (limbsPtr, rOffBv, rlenBv, bOffBv, blenBv, ()) m Q _ =>
    ∃ (limbs : List Nat) (R : Mem 64 → Prop),
      bOffBv.toNat + blenBv.toNat ≤ rOffBv.toNat ∧
      rOffBv.toNat + rlenBv.toNat ≤ limbs.length ∧ limbs.length < 2 ^ 60 ∧
      blenBv.toNat ≤ rlenBv.toNat ∧
      VkAlgNumWf limbs ⟨rOffBv.toNat, rlenBv.toNat, 0, 0⟩ ∧
      VkAlgNumWf limbs ⟨bOffBv.toNat, blenBv.toNat, 0, 0⟩ ∧
      vkAlgLimbsVal ((limbs.drop bOffBv.toNat).take blenBv.toNat) ≤
        vkAlgLimbsVal ((limbs.drop rOffBv.toNat).take rlenBv.toNat) ∧
      (VkAlgU64ArrayAt limbsPtr limbs ⋆ R) m ∧
      ∀ (rl' : BitVec 64) (limbs' : List Nat) (m' : Mem 64),
        limbs'.length = limbs.length → rl'.toNat ≤ rlenBv.toNat →
        (∀ p, p < rOffBv.toNat → limbs'.getD p 0 = limbs.getD p 0) →
        VkAlgNumWf limbs' ⟨rOffBv.toNat, rl'.toNat, 0, 0⟩ →
        vkAlgLimbsVal ((limbs'.drop rOffBv.toNat).take rl'.toNat) =
          vkAlgLimbsVal ((limbs.drop rOffBv.toNat).take rlenBv.toNat) -
            vkAlgLimbsVal ((limbs.drop bOffBv.toNat).take blenBv.toNat) →
        (VkAlgU64ArrayAt limbsPtr limbs' ⋆ R) m' →
        Q (rl', ()) m'

/-- 6a2. `brep_vkalg_divrem_core_loop(limbs, a, b, q_off, r_off)` bit-by-bit restoring loop. -/
@[expose] public def brepVkAlgDivremCoreLoopSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (limbsPtr, aPtr, bPtr, qOffBv, rOffBv, ()) m Q _ =>
    ∃ (st : VkAlgArenaState) (a b : VkAlgNumModel) (R : Mem 64 → Prop),
      st.Wf ∧ VkAlgNumInArena st a ∧ VkAlgNumInArena st b ∧ 0 < a.len ∧ 0 < b.len ∧
      qOffBv = BitVec.ofNat 64 st.len ∧ rOffBv = BitVec.ofNat 64 (st.len + a.len) ∧
      a.len + b.len + 1 ≤ st.cap - st.len ∧
      (VkAlgU64ArrayAt limbsPtr st.limbs ⋆ R) m ∧
      (∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR) ∧
      ∀ (rlen : BitVec 64) (pL : List Nat) (m' : Mem 64),
        rlen.toNat ≤ b.len → pL.length = st.cap →
        (∀ p, p < st.len → pL.getD p 0 = st.limbs.getD p 0) →
        (∀ j, j < a.len → pL.getD (st.len + j) 0 < vkAlgLimbBase) →
        VkAlgNumWf pL ⟨st.len + a.len, rlen.toNat, 0, 0⟩ →
        vkAlgLimbsVal (vkAlgNumSlice st.limbs a) =
          vkAlgLimbsVal ((pL.drop st.len).take a.len) * vkAlgLimbsVal (vkAlgNumSlice st.limbs b) +
          vkAlgLimbsVal ((pL.drop (st.len + a.len)).take rlen.toNat) →
        vkAlgLimbsVal ((pL.drop (st.len + a.len)).take rlen.toNat) <
          vkAlgLimbsVal (vkAlgNumSlice st.limbs b) →
        (VkAlgU64ArrayAt limbsPtr pL ⋆ R) m' →
        Q (rlen, ()) m'

/-- 6a. `brep_vkalg_bi_divrem_mag(arena, a, b, out_q, out_r) -> {1, 3, 5}` (`|a| = q*|b| + r`). -/
@[expose] public def brepVkAlgBiDivremMagSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, outQPtr, outRPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (a b : VkAlgNumModel)
      (R : Mem 64 → Prop),
      VkAlgNumInArena st a ∧ VkAlgNumInArena st b ∧
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
       VkAlgNumSlot outQPtr ⋆ VkAlgNumSlot outRPtr ⋆ R) m ∧
      (∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR) ∧
      let va := vkAlgLimbsVal (vkAlgNumSlice st.limbs a)
      let vb := vkAlgLimbsVal (vkAlgNumSlice st.limbs b)
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 3#64 → b.len = 0 ∧
          (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
           VkAlgNumSlot outQPtr ⋆ VkAlgNumSlot outRPtr ⋆ R) m') →
        (rc = 5#64 →
          (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
           VkAlgNumSlot outQPtr ⋆ VkAlgNumSlot outRPtr ⋆ R) m') →
        (rc = 1#64 → 0 < b.len ∧ ∃ q r : VkAlgNumModel,
          VkAlgNumInArena st' q ∧ VkAlgNumInArena st' r ∧
          q.neg = 0 ∧ r.neg = 0 ∧
          va = vkAlgLimbsVal (vkAlgNumSlice st'.limbs q) * vb +
            vkAlgLimbsVal (vkAlgNumSlice st'.limbs r) ∧
          vkAlgLimbsVal (vkAlgNumSlice st'.limbs r) < vb ∧
          (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
           VkAlgNumAt outQPtr q ⋆ VkAlgNumAt outRPtr r ⋆ R) m') →
        Q (rc, ()) m'

/-- 6. `brep_vkalg_bi_div_exact(arena, a, b, out_q) -> {1, 3, 5, 6}` exact signed division. -/
@[expose] public def brepVkAlgBiDivExactSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, outQPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (a b : VkAlgNumModel)
      (R : Mem 64 → Prop),
      VkAlgNumInArena st a ∧ VkAlgNumInArena st b ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ VkAlgNumSlot outQPtr ⋆ R) m ∧
      (∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ q : VkAlgNumModel,
          VkAlgNumInArena st' q ∧
          vkAlgNumVal st'.limbs q * vkAlgNumVal st.limbs b = vkAlgNumVal st.limbs a ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 4 ⋆ VkAlgNumAt outQPtr q ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 4 ⋆ VkAlgNumSlot outQPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 7. `brep_vkalg_bi_gcd(arena, a, b, out_g) -> {1, 2, 5}` exact non-negative Euclidean GCD. -/
@[expose] public def brepVkAlgBiGcdSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, outGPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (a b : VkAlgNumModel)
      (R : Mem 64 → Prop),
      VkAlgNumInArena st a ∧ VkAlgNumInArena st b ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ VkAlgNumSlot outGPtr ⋆ R) m ∧
      (∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 2#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ g : VkAlgNumModel,
          VkAlgNumInArena st' g ∧ g.neg = 0 ∧
          vkAlgLimbsVal (vkAlgNumSlice st'.limbs g) =
            Nat.gcd (vkAlgLimbsVal (vkAlgNumSlice st.limbs a))
                    (vkAlgLimbsVal (vkAlgNumSlice st.limbs b)) ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 4 ⋆ VkAlgNumAt outGPtr g ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 4 ⋆ VkAlgNumSlot outGPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 8a. `brep_vkalg_ball_norm_k(m, r) -> s` exact dyadic-ball halving shift count `s ≤ 34`. -/
@[expose] public def brepVkAlgBallNormKSpec : Spec [i64, i64] [i64] :=
  fun (mBv, rBv, ()) m Q _ =>
    mBv.toInt.natAbs ≤ 2 ^ 61 ∧ rBv.toNat ≤ 2 ^ 61 + 2 ∧
    ∀ s : BitVec 64,
      s.toNat ≤ 34 →
      let m' : BitVec 64 := mBv.sshiftRight s.toNat
      let r' : BitVec 64 := (rBv + (2#64 <<< s.toNat) - 2#64) >>> s.toNat
      m'.toInt.natAbs ≤ vkAlgBallMantMax →
      r'.toNat ≤ vkAlgBallMantMax →
      (∀ e : Int,
        vkAlgBallNorm 64 ⟨mBv.toInt, rBv.toNat, e⟩ = ⟨m'.toInt, r'.toNat, e + (s.toNat : Int)⟩) →
      Q (s, ()) m

/-- 8b1. `brep_vkalg_ball_add_m(m, e, ck)` raw aligned mantissa for dyadic-ball + bounded int. -/
@[expose] public def brepVkAlgBallAddMSpec : Spec [i64, i64, i64] [i64] :=
  fun (mBv, eBv, ckBv, ()) m Q _ =>
    mBv.toInt.natAbs ≤ vkAlgBallMantMax ∧ ckBv.toInt.natAbs ≤ vkAlgBallMantMax ∧
    -vkAlgBallExpMax ≤ eBv.toInt ∧ eBv.toInt ≤ vkAlgBallExpMax ∧
    ∀ res : BitVec 64,
      res.toInt.natAbs ≤ 2 ^ 60 →
      res.toInt =
        (if eBv.toInt = 0 then mBv.toInt + ckBv.toInt
         else if 0 < eBv.toInt then
           if eBv.toInt ≤ 29 then mBv.toInt * ((2 ^ eBv.toInt.toNat : Nat) : Int) + ckBv.toInt
           else mBv.toInt
         else if -eBv.toInt ≤ 29 then
           mBv.toInt + ckBv.toInt * ((2 ^ (-eBv.toInt).toNat : Nat) : Int)
         else ckBv.toInt) →
      Q (res, ()) m

/-- 8b2. `brep_vkalg_ball_add_r(r, e)` raw aligned radius for dyadic-ball + bounded int. -/
@[expose] public def brepVkAlgBallAddRSpec : Spec [i64, i64] [i64] :=
  fun (rBv, eBv, ()) m Q _ =>
    rBv.toNat ≤ vkAlgBallMantMax ∧ -vkAlgBallExpMax ≤ eBv.toInt ∧ eBv.toInt ≤ vkAlgBallExpMax ∧
    ∀ res : BitVec 64,
      res.toNat ≤ 2 ^ 60 →
      res.toNat =
        (if eBv.toInt = 0 then rBv.toNat
         else if 0 < eBv.toInt then
           if eBv.toInt ≤ 29 then rBv.toNat * 2 ^ eBv.toInt.toNat
           else rBv.toNat + 1
         else if -eBv.toInt ≤ 29 then rBv.toNat
         else 1) →
      Q (res, ()) m

/-- 8b3. `brep_vkalg_ball_add_e(e)` raw aligned exponent for dyadic-ball + bounded int. -/
@[expose] public def brepVkAlgBallAddESpec : Spec [i64] [i64] :=
  fun (eBv, ()) m Q _ =>
    -vkAlgBallExpMax ≤ eBv.toInt ∧ eBv.toInt ≤ vkAlgBallExpMax ∧
    ∀ res : BitVec 64,
      -vkAlgBallExpMax ≤ res.toInt → res.toInt ≤ vkAlgBallExpMax →
      res.toInt =
        (if eBv.toInt = 0 then 0
         else if 0 < eBv.toInt then if eBv.toInt ≤ 29 then 0 else eBv.toInt
         else if -eBv.toInt ≤ 29 then eBv.toInt else 0) →
      Q (res, ()) m

/-- 8. `brep_vkalg_ball_eval_poly1(limbs, p, ball, sgn_out) -> {1, 3, 6}` certified dyadic-ball
sign filter (`sgn ∈ {-1, 0, +1}`, sound over `CReal` via `vkAlg_ball_eval_poly1_sound`). -/
@[expose] public def brepVkAlgBallEvalPoly1Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (limbsPtr, pPtr, ballPtr, sgnOutPtr, ()) m Q _ =>
    ((limbsPtr = 0#64 ∨ pPtr = 0#64 ∨ ballPtr = 0#64 ∨ sgnOutPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (limbsPtr ≠ 0#64 ∧ pPtr ≠ 0#64 ∧ ballPtr ≠ 0#64 ∧ sgnOutPtr ≠ 0#64 ∧
     ∃ (limbs : List Nat) (poly : VkAlgPoly1Model) (ball : VkAlgBall)
       (oldSgn : BitVec 64) (R : Mem 64 → Prop),
       (cell64 sgnOutPtr oldSgn ⋆ R) m ∧
       (∀ mR, R mR →
         VkAlgU64RoArrayAt limbsPtr limbs mR ∧
         VkAlgPoly1RoAt pPtr poly mR ∧
         VkAlgBallRoAt ballPtr ball mR ∧
         ∀ n ∈ poly.coeffs, VkAlgNumWf limbs n) ∧
       ∀ (rc : BitVec 64) (s : Int) (m' : Mem 64),
         (rc = 1#64 ∨ rc = 6#64) →
         (rc = 1#64 → (s = -1 ∨ s = 0 ∨ s = 1) ∧
           (s ≠ 0 → ∀ x : CReal, vkAlgBallContains ball x →
             vkAlgRealHasSign (vkAlgEvalPoly1Real (poly.toIntList limbs) x) s) ∧
           (cell64 sgnOutPtr (BitVec.ofInt 64 s) ⋆ R) m') →
         (rc = 6#64 → (cell64 sgnOutPtr oldSgn ⋆ R) m') →
         Q (rc, ()) m')

/-! ## 3. Layer 2 Contracts (`rat_cmp` .. `algreal_cmp`, 12 functions) -/

/-- 9a. `brep_vkalg_rat_cmp(arena, a, b, cmp_out) -> {1, 3, 5}` exact rational comparison. -/
@[expose] public def brepVkAlgRatCmpSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, cmpOutPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (a b : VkAlgRatModel)
      (oldCmp : BitVec 64) (R : Mem 64 → Prop),
      VkAlgNumInArena st a.num ∧ VkAlgNumInArena st a.den ∧
      VkAlgNumInArena st b.num ∧ VkAlgNumInArena st b.den ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 cmpOutPtr oldCmp ⋆ R) m ∧
      (∀ mR, R mR → VkAlgRatRoAt aPtr a mR ∧ VkAlgRatRoAt bPtr b mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → 0 < a.den.len ∧ a.den.neg = 0 ∧ 0 < b.den.len ∧ b.den.neg = 0 ∧
          let c := vkAlgRatCmp (a.toRat st.limbs) (b.toRat st.limbs)
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
           cell64 cmpOutPtr (BitVec.ofInt 64 c) ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
           cell64 cmpOutPtr oldCmp ⋆ R) m') →
        Q (rc, ()) m'

/-- 9. `brep_vkalg_poly1_eval_rat_sgn(arena, p, x, sgn_out) -> {1, 3, 5, 6}` exact Horner sign. -/
@[expose] public def brepVkAlgPoly1EvalRatSgnSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, pPtr, xPtr, sgnOutPtr, ()) m Q _ =>
    ((arenaPtr = 0#64 ∨ pPtr = 0#64 ∨ xPtr = 0#64 ∨ sgnOutPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (arenaPtr ≠ 0#64 ∧ pPtr ≠ 0#64 ∧ xPtr ≠ 0#64 ∧ sgnOutPtr ≠ 0#64 ∧
     ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (poly : VkAlgPoly1Model)
       (x : VkAlgRatModel) (oldSgn : BitVec 64) (R : Mem 64 → Prop),
       (∀ n ∈ poly.coeffs, VkAlgNumInArena st n) ∧
       VkAlgNumInArena st x.num ∧ VkAlgNumInArena st x.den ∧
       (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 sgnOutPtr oldSgn ⋆ R) m ∧
       (∀ mR, R mR → VkAlgPoly1RoAt pPtr poly mR ∧ VkAlgRatRoAt xPtr x mR) ∧
       ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
         (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) →
         st'.Wf → st.Extends st' →
         (rc = 1#64 → 0 < x.den.len ∧ x.den.neg = 0 ∧
           let s := vkAlgIntSign (vkAlgEvalPoly1Hom (poly.toIntList st.limbs)
             (vkAlgNumVal st.limbs x.num) (vkAlgNumVal st.limbs x.den))
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
            cell64 sgnOutPtr (BitVec.ofInt 64 s) ⋆ R) m') →
         (rc ≠ 1#64 →
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
            cell64 sgnOutPtr oldSgn ⋆ R) m') →
         Q (rc, ()) m')

/-- 10. `brep_vkalg_poly1_deriv(arena, p, out_dp) -> {1, 3, 5, 6}` exact formal derivative. -/
@[expose] public def brepVkAlgPoly1DerivSpec : Spec [i64, i64, i64] [i64] :=
  fun (arenaPtr, pPtr, outPtr, ()) m Q _ =>
    ((arenaPtr = 0#64 ∨ pPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (arenaPtr ≠ 0#64 ∧ pPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
     ∃ (limbsPtr tmpPtr outCPtr : BitVec 64) (st : VkAlgArenaState) (poly : VkAlgPoly1Model)
       (outCap : Nat) (R : Mem 64 → Prop),
       (∀ n ∈ poly.coeffs, VkAlgNumInArena st n) ∧
       (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
        VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m ∧
       (∀ mR, R mR → VkAlgPoly1RoAt pPtr poly mR) ∧
       ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
         (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) →
         st'.Wf → st.Extends st' →
         (rc = 1#64 → ∃ dp : List VkAlgNumModel,
           dp.map (vkAlgNumVal st'.limbs) = vkAlgPoly1Deriv (poly.toIntList st.limbs) ∧
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
            VkAlgPoly1BufAt outPtr outCPtr outCap st' dp ⋆ R) m') →
         (rc ≠ 1#64 →
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
            VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m') →
         Q (rc, ()) m')

/-- 11a. `brep_vkalg_poly1_prim_part(arena, p, out_prim) -> {1, 2, 5, 6}` content stripping. -/
@[expose] public def brepVkAlgPoly1PrimPartSpec : Spec [i64, i64, i64] [i64] :=
  fun (arenaPtr, pPtr, outPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr outCPtr : BitVec 64) (st : VkAlgArenaState) (poly : VkAlgPoly1Model)
      (outCap : Nat) (R : Mem 64 → Prop),
      (∀ n ∈ poly.coeffs, VkAlgNumInArena st n) ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m ∧
      (∀ mR, R mR → VkAlgPoly1RoAt pPtr poly mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        vkAlgStatusOk rc → st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ outCs : List VkAlgNumModel,
          outCs.map (vkAlgNumVal st'.limbs) = vkAlgPoly1PrimPart (poly.toIntList st.limbs) ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
           VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
           VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m') →
        Q (rc, ()) m'

/-- 11. `brep_vkalg_poly1_pseudo_rem(arena, a, b, out_r, scr)` positive-multiplier PRS step. -/
@[expose] public def brepVkAlgPoly1PseudoRemSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, outPtr, scrPtr, ()) m Q _ =>
    ((arenaPtr = 0#64 ∨ aPtr = 0#64 ∨ bPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64) ∧
     Q (3#64, ()) m) ∨
    (arenaPtr ≠ 0#64 ∧ aPtr ≠ 0#64 ∧ bPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
     ∃ (limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
       (nCap pCap bCap rCap outCap : Nat) (st : VkAlgArenaState)
       (pa pb : VkAlgPoly1Model) (R : Mem 64 → Prop),
       (∀ n ∈ pa.coeffs, VkAlgNumInArena st n) ∧ (∀ n ∈ pb.coeffs, VkAlgNumInArena st n) ∧
       (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
        VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
        VkAlgWordSlots numsPtr (4 * 33) ⋆ R) m ∧
       (∀ mR, R mR →
         VkAlgPoly1RoAt aPtr pa mR ∧ VkAlgPoly1RoAt bPtr pb mR ∧
         VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR) ∧
       ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
         vkAlgStatusOk rc → st'.Wf → st.Extends st' →
         (rc = 1#64 → ∃ outCs : List VkAlgNumModel,
           outCs.length < pb.coeffs.length ∧
           0 < pb.coeffs.length ∧ vkAlgPoly1Lc (pb.toIntList st.limbs) ≠ 0 ∧
           (∃ (c : Int) (q : List Int), 0 < c ∧
             vkAlgPoly1Eq (vkAlgPoly1Scale c (pa.toIntList st.limbs))
               (vkAlgPoly1Add (vkAlgPoly1Mul q (pb.toIntList st.limbs))
                 (outCs.map (vkAlgNumVal st'.limbs)))) ∧
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
            VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
            VkAlgWordSlots numsPtr (4 * 33) ⋆ R) m') →
         (rc ≠ 1#64 →
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
            VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
            VkAlgWordSlots numsPtr (4 * 33) ⋆ R) m') →
         Q (rc, ()) m')

/-- 12a. `brep_vkalg_poly1_div_exact(arena, a, b, out_q, scr)` exact polynomial division. -/
@[expose] public def brepVkAlgPoly1DivExactSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, outPtr, scrPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
      (nCap pCap bCap rCap outCap : Nat) (st : VkAlgArenaState)
      (pa pb : VkAlgPoly1Model) (R : Mem 64 → Prop),
      (∀ n ∈ pa.coeffs, VkAlgNumInArena st n) ∧ (∀ n ∈ pb.coeffs, VkAlgNumInArena st n) ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots numsPtr (4 * 33) ⋆ R) m ∧
      (∀ mR, R mR →
        VkAlgPoly1RoAt aPtr pa mR ∧ VkAlgPoly1RoAt bPtr pb mR ∧
        VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        vkAlgStatusOk rc → st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ outCs : List VkAlgNumModel,
          0 < pb.coeffs.length ∧ vkAlgPoly1Lc (pb.toIntList st.limbs) ≠ 0 ∧
          vkAlgPoly1Eq (vkAlgPoly1Mul (outCs.map (vkAlgNumVal st'.limbs)) (pb.toIntList st.limbs))
            (pa.toIntList st.limbs) ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
           VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
           VkAlgWordSlots numsPtr (4 * 33) ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
           VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
           VkAlgWordSlots numsPtr (4 * 33) ⋆ R) m') →
        Q (rc, ()) m'

/-- 12. `brep_vkalg_poly1_gcd_prs(arena, a, b, out_g, scr)` exact primitive PRS GCD. -/
@[expose] public def brepVkAlgPoly1GcdPrsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, outPtr, scrPtr, ()) m Q _ =>
    ((arenaPtr = 0#64 ∨ aPtr = 0#64 ∨ bPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64) ∧
     Q (3#64, ()) m) ∨
    (arenaPtr ≠ 0#64 ∧ aPtr ≠ 0#64 ∧ bPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
     ∃ (limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
       (nCap pCap bCap rCap outCap : Nat) (st : VkAlgArenaState)
       (pa pb : VkAlgPoly1Model) (R : Mem 64 → Prop),
       (∀ n ∈ pa.coeffs, VkAlgNumInArena st n) ∧ (∀ n ∈ pb.coeffs, VkAlgNumInArena st n) ∧
       (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
        VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
        VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆ R) m ∧
       (∀ mR, R mR →
         VkAlgPoly1RoAt aPtr pa mR ∧ VkAlgPoly1RoAt bPtr pb mR ∧
         VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR) ∧
       ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
         vkAlgStatusOk rc → st'.Wf → st.Extends st' →
         (rc = 1#64 → ∃ outCs : List VkAlgNumModel,
           vkAlgPoly1IsGcdQ (pa.toIntList st.limbs) (pb.toIntList st.limbs)
             (outCs.map (vkAlgNumVal st'.limbs)) ∧
           (outCs ≠ [] → vkAlgPoly1Content (outCs.map (vkAlgNumVal st'.limbs)) = 1 ∧
             0 < vkAlgPoly1Lc (outCs.map (vkAlgNumVal st'.limbs))) ∧
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
            VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
            VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆ R) m') →
         (rc ≠ 1#64 →
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
            VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
            VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆ R) m') →
         Q (rc, ()) m')

/-- 13. `brep_vkalg_poly1_squarefree(arena, p, out_sf, scr)` square-free decomposition. -/
@[expose] public def brepVkAlgPoly1SquarefreeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, pPtr, outPtr, scrPtr, ()) m Q _ =>
    ((arenaPtr = 0#64 ∨ pPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (arenaPtr ≠ 0#64 ∧ pPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
     ∃ (limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
       (nCap pCap bCap rCap outCap : Nat) (st : VkAlgArenaState)
       (poly : VkAlgPoly1Model) (R : Mem 64 → Prop),
       (∀ n ∈ poly.coeffs, VkAlgNumInArena st n) ∧
       (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
        VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
        VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆ R) m ∧
       (∀ mR, R mR →
         VkAlgPoly1RoAt pPtr poly mR ∧
         VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR) ∧
       ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
         vkAlgStatusOk rc → st'.Wf → st.Extends st' →
         (rc = 1#64 → ∃ outCs : List VkAlgNumModel,
           vkAlgPoly1IsSquarefreeOf (poly.toIntList st.limbs)
             (outCs.map (vkAlgNumVal st'.limbs)) ∧
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
            VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
            VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆ R) m') →
         (rc ≠ 1#64 →
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
            VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
            VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆ R) m') →
         Q (rc, ()) m')

/-- 14. `brep_vkalg_poly1_sturm_count(arena, p, a_rat, b_rat, count_out, scr)` exact Sturm count. -/
@[expose] public def brepVkAlgPoly1SturmCountSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, pPtr, aPtr, bPtr, cntOutPtr, scrPtr, ()) m Q _ =>
    ((arenaPtr = 0#64 ∨ pPtr = 0#64 ∨ cntOutPtr = 0#64 ∨ scrPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (arenaPtr ≠ 0#64 ∧ pPtr ≠ 0#64 ∧ cntOutPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
     ∃ (limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
       (nCap pCap bCap rCap : Nat) (st : VkAlgArenaState) (poly : VkAlgPoly1Model)
       (qa qb : VkAlgRatModel) (oldCnt : BitVec 64) (R : Mem 64 → Prop),
       (∀ n ∈ poly.coeffs, VkAlgNumInArena st n) ∧
       (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 cntOutPtr oldCnt ⋆
        VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m ∧
       (∀ mR, R mR →
         VkAlgPoly1RoAt pPtr poly mR ∧
         VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR ∧
         (aPtr ≠ 0#64 → bPtr ≠ 0#64 →
           VkAlgNumInArena st qa.num ∧ VkAlgNumInArena st qa.den ∧
           VkAlgNumInArena st qb.num ∧ VkAlgNumInArena st qb.den ∧
           VkAlgRatRoAt aPtr qa mR ∧ VkAlgRatRoAt bPtr qb mR)) ∧
       ∀ (rc : BitVec 64) (cnt : Nat) (st' : VkAlgArenaState) (m' : Mem 64),
         vkAlgStatusOk rc → st'.Wf → st.Extends st' →
         (rc = 1#64 → cnt < 2 ^ 64 ∧
           ((aPtr = 0#64 ∧ bPtr = 0#64) ∨ (aPtr ≠ 0#64 ∧ bPtr ≠ 0#64)) ∧
           (aPtr = 0#64 → bPtr = 0#64 → vkAlgRealRootsAll (poly.toIntList st.limbs) cnt) ∧
           (aPtr ≠ 0#64 → bPtr ≠ 0#64 →
             (qa.toRat st.limbs).Valid ∧ (qb.toRat st.limbs).Valid ∧
             vkAlgRatToReal (qa.toRat st.limbs) ≤ vkAlgRatToReal (qb.toRat st.limbs) ∧
             vkAlgRealRootsIn (poly.toIntList st.limbs)
               (vkAlgRatToReal (qa.toRat st.limbs)) (vkAlgRatToReal (qb.toRat st.limbs)) cnt) ∧
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
            cell64 cntOutPtr (BitVec.ofNat 64 cnt) ⋆
            VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m') →
         (rc ≠ 1#64 →
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 cntOutPtr oldCnt ⋆
            VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m') →
         Q (rc, ()) m')

/-- 15a. `brep_vkalg_bisect_rat_step(arena, poly, lo, hi, slo, mid)` exact 1-bit bisection step. -/
@[expose] public def brepVkAlgBisectRatStepSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, pPtr, loPtr, hiPtr, sloBv, midPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (poly : VkAlgPoly1Model)
      (lo hi : VkAlgRatModel) (R : Mem 64 → Prop),
      (∀ n ∈ poly.coeffs, VkAlgNumInArena st n) ∧
      VkAlgRatInArena st lo ∧ VkAlgRatInArena st hi ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
       VkAlgRatAt loPtr lo ⋆ VkAlgRatAt hiPtr hi ⋆ VkAlgRatSlot midPtr ⋆ R) m ∧
      (∀ mR, R mR → VkAlgPoly1RoAt pPtr poly mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        vkAlgStatusOk rc → st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ lo' hi' : VkAlgRatModel,
          VkAlgRatInArena st' lo' ∧ VkAlgRatInArena st' hi' ∧
          vkAlgBisectStepVal (poly.toIntList st.limbs) (lo.toRat st.limbs) (hi.toRat st.limbs)
            sloBv.toInt (lo'.toRat st'.limbs) (hi'.toRat st'.limbs) ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
           VkAlgRatAt loPtr lo' ⋆ VkAlgRatAt hiPtr hi' ⋆ VkAlgRatSlot midPtr ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
           VkAlgRatSlot loPtr ⋆ VkAlgRatSlot hiPtr ⋆ VkAlgRatSlot midPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 15. `brep_vkalg_algreal_refine(arena, x, steps, scr)` exact bracket refinement. -/
@[expose] public def brepVkAlgAlgrealRefineSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, xPtr, stepsBv, scrPtr, ()) m Q _ =>
    ((arenaPtr = 0#64 ∨ xPtr = 0#64 ∨ scrPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (arenaPtr ≠ 0#64 ∧ xPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
     ∃ (limbsPtr tmpPtr cPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
       (nCap pCap bCap rCap : Nat) (st : VkAlgArenaState) (poly : VkAlgPoly1Model)
       (lo hi : VkAlgRatModel) (R : Mem 64 → Prop),
       (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
        VkAlgRealAt xPtr cPtr st poly lo hi ⋆ VkAlgWordSlots ratsPtr 8 ⋆ R) m ∧
       (∀ mR, R mR →
         VkAlgNumRoArrayAt cPtr poly.coeffs mR ∧
         VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR) ∧
       ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
         vkAlgStatusOk rc → st'.Wf → st.Extends st' →
         (rc = 1#64 → ∃ lo' hi' : VkAlgRatModel,
           stepsBv.toNat ≤ 256 ∧
           (∀ α : CReal,
             vkAlgIsoBracket (poly.toIntList st.limbs) (lo.toRat st.limbs) (hi.toRat st.limbs) α →
             vkAlgIsoBracket (poly.toIntList st.limbs) (lo'.toRat st'.limbs)
               (hi'.toRat st'.limbs) α ∧
             vkAlgRatToReal (lo.toRat st.limbs) ≤ vkAlgRatToReal (lo'.toRat st'.limbs) ∧
             vkAlgRatToReal (hi'.toRat st'.limbs) ≤ vkAlgRatToReal (hi.toRat st.limbs) ∧
             vkAlgRatToReal (hi'.toRat st'.limbs) - vkAlgRatToReal (lo'.toRat st'.limbs) ≤
               (vkAlgRatToReal (hi.toRat st.limbs) - vkAlgRatToReal (lo.toRat st.limbs)) /
                 vkAlgRealPow (2 : CReal) stepsBv.toNat) ∧
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
            VkAlgRealAt xPtr cPtr st' poly lo' hi' ⋆ VkAlgWordSlots ratsPtr 8 ⋆ R) m') →
         (rc ≠ 1#64 →
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
            VkAlgWordSlots xPtr 20 ⋆ VkAlgWordSlots ratsPtr 8 ⋆ R) m') →
         Q (rc, ()) m')

/-- 16. `brep_vkalg_algreal_cmp(arena, a, b, cmp_out, scr)` exact algebraic real comparison. -/
@[expose] public def brepVkAlgAlgrealCmpSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, cmpOutPtr, scrPtr, ()) m Q _ =>
    ((arenaPtr = 0#64 ∨ aPtr = 0#64 ∨ bPtr = 0#64 ∨ cmpOutPtr = 0#64 ∨ scrPtr = 0#64) ∧
     Q (3#64, ()) m) ∨
    (arenaPtr ≠ 0#64 ∧ aPtr ≠ 0#64 ∧ bPtr ≠ 0#64 ∧ cmpOutPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
     ∃ (st : VkAlgArenaState) (ra rb : VkAlgRealModel) (oldCmp : BitVec 64) (R : Mem 64 → Prop),
       (∀ n ∈ ra.poly.coeffs, VkAlgNumInArena st n) ∧ VkAlgRatInArena st ra.lo ∧
       VkAlgRatInArena st ra.hi ∧
       (∀ n ∈ rb.poly.coeffs, VkAlgNumInArena st n) ∧ VkAlgRatInArena st rb.lo ∧
       VkAlgRatInArena st rb.hi ∧
       (VkAlgArenaAt arenaPtr st ⋆ cell64 cmpOutPtr oldCmp ⋆ VkAlgScratchAt scrPtr ⋆ R) m ∧
       (∀ mR, R mR → VkAlgRealRoAt aPtr ra mR ∧ VkAlgRealRoAt bPtr rb mR) ∧
       ∀ (rc : BitVec 64) (c : Int) (st' : VkAlgArenaState) (m' : Mem 64),
         vkAlgStatusOk rc → st'.Wf → st.Extends st' →
         (rc = 1#64 → (c = -1 ∨ c = 0 ∨ c = 1) ∧
           (∀ α β : CReal,
             vkAlgIsoBracket (ra.poly.toIntList st.limbs) (ra.lo.toRat st.limbs)
               (ra.hi.toRat st.limbs) α →
             vkAlgIsoBracket (rb.poly.toIntList st.limbs) (rb.lo.toRat st.limbs)
               (rb.hi.toRat st.limbs) β →
             c = vkAlgRealSign (α - β)) ∧
           (VkAlgArenaAt arenaPtr st' ⋆ cell64 cmpOutPtr (BitVec.ofInt 64 c) ⋆
            VkAlgScratchAt scrPtr ⋆ R) m') →
         (rc ≠ 1#64 →
           (VkAlgArenaAt arenaPtr st' ⋆ cell64 cmpOutPtr oldCmp ⋆
            VkAlgScratchAt scrPtr ⋆ R) m') →
         Q (rc, ()) m')

/-! ## 4. Layer 3 Contracts (`poly2_lc_v` .. `check_alg_curves_disjoint`, 15 functions) -/

/-- 17. `brep_vkalg_poly2_lc_v(f, out_lc)` exact leading `v`-coefficient extraction. -/
@[expose] public def brepVkAlgPoly2LcVSpec : Spec [i64, i64] [i64] :=
  fun (fPtr, outPtr, ()) m Q _ =>
    ((fPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (fPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
     ∃ (outCPtr : BitVec 64) (st : VkAlgArenaState) (lenU lenV strideU outCap : Nat)
       (grid : List VkAlgNumModel) (R : Mem 64 → Prop),
       VkAlgPoly2GridInArena st lenU lenV strideU grid ∧
       (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m ∧
       (∀ mR, R mR → VkAlgPoly2RoAt fPtr lenU lenV strideU grid mR) ∧
       ∀ (rc : BitVec 64) (m' : Mem 64),
         vkAlgStatusOk rc →
         (rc = 1#64 → ∃ outCs : List VkAlgNumModel,
           outCs.map (vkAlgNumVal st.limbs) =
             vkAlgPoly2LcV (vkAlgGridToPoly2 st.limbs lenU lenV strideU grid) ∧
           (VkAlgPoly1BufAt outPtr outCPtr outCap st outCs ⋆ R) m') →
         (rc ≠ 1#64 → (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m') →
         Q (rc, ()) m')

/-- 18. `brep_vkalg_poly2_deriv_uv(arena, f, axis, out_df)` exact `∂F/∂u` / `∂F/∂v`. -/
@[expose] public def brepVkAlgPoly2DerivUvSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, fPtr, axisBv, outPtr, ()) m Q _ =>
    ((arenaPtr = 0#64 ∨ fPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (arenaPtr ≠ 0#64 ∧ fPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
     ∃ (limbsPtr tmpPtr outCPtr : BitVec 64) (st : VkAlgArenaState)
       (lenU lenV strideU outStride : Nat) (grid : List VkAlgNumModel) (R : Mem 64 → Prop),
       VkAlgPoly2GridInArena st lenU lenV strideU grid ∧
       (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
        VkAlgPoly2BufSlot outPtr outCPtr outStride ⋆ R) m ∧
       (∀ mR, R mR → VkAlgPoly2RoAt fPtr lenU lenV strideU grid mR) ∧
       ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
         vkAlgStatusOk rc → st'.Wf → st.Extends st' →
         (rc = 1#64 → ∃ (lu' lv' : Nat) (grid' : List VkAlgNumModel),
           (axisBv = 0#64 ∨ axisBv = 1#64) ∧ (lu' = 0 ↔ lv' = 0) ∧
           let fP := vkAlgGridToPoly2 st.limbs lenU lenV strideU grid
           let dfP := vkAlgGridToPoly2 st'.limbs lu' lv' outStride grid'
           (axisBv = 0#64 → vkAlgPoly2Eq dfP (vkAlgPoly2DerivU fP) ∧
             lv' = (vkAlgPoly2TrimV (vkAlgPoly2DerivU fP)).length) ∧
           (axisBv = 1#64 → vkAlgPoly2Eq dfP (vkAlgPoly2DerivV fP) ∧
             lv' = (vkAlgPoly2TrimV (vkAlgPoly2DerivV fP)).length) ∧
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
            VkAlgPoly2BufGridAt outPtr outCPtr outStride st' lu' lv' grid' ⋆ R) m') →
         (rc ≠ 1#64 →
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
            VkAlgPoly2BufSlot outPtr outCPtr outStride ⋆ R) m') →
         Q (rc, ()) m')

/-- 19. `brep_vkalg_poly2_eval_u_rat(arena, f, u_rat, out_pv, scr)` exact fiber specialization. -/
@[expose] public def brepVkAlgPoly2EvalURatSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, fPtr, uPtr, outPtr, scrPtr, ()) m Q _ =>
    ((arenaPtr = 0#64 ∨ fPtr = 0#64 ∨ uPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64) ∧
     Q (3#64, ()) m) ∨
    (arenaPtr ≠ 0#64 ∧ fPtr ≠ 0#64 ∧ uPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
     ∃ (limbsPtr tmpPtr outCPtr : BitVec 64) (st : VkAlgArenaState)
       (lenU lenV strideU outCap : Nat) (grid : List VkAlgNumModel)
       (uq : VkAlgRatModel) (R : Mem 64 → Prop),
       VkAlgPoly2GridInArena st lenU lenV strideU grid ∧
       VkAlgNumInArena st uq.num ∧ VkAlgNumInArena st uq.den ∧
       (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
        VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m ∧
       (∀ mR, R mR → VkAlgPoly2RoAt fPtr lenU lenV strideU grid mR ∧ VkAlgRatRoAt uPtr uq mR) ∧
       ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
         vkAlgStatusOk rc → st'.Wf → st.Extends st' →
         (rc = 1#64 → ∃ outCs : List VkAlgNumModel,
           0 < uq.den.len ∧ uq.den.neg = 0 ∧
           outCs.map (vkAlgNumVal st'.limbs) =
             (if lenU = 0 ∨ lenV = 0 then []
              else vkAlgPoly1Norm (vkAlgPoly2EvalURat
                (vkAlgGridToPoly2 st.limbs lenU lenV strideU grid)
                (lenU - 1) (vkAlgNumVal st.limbs uq.num) (vkAlgNumVal st.limbs uq.den))) ∧
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
            VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆ R) m') →
         (rc ≠ 1#64 →
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
            VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m') →
         Q (rc, ()) m')

/-- 20a. `brep_vkalg_mat_det_bareiss(arena, mat, n, out_det)` exact Bareiss integer determinant. -/
@[expose] public def brepVkAlgMatDetBareissSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, matPtr, nBv, outPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : VkAlgArenaState) (mat : List VkAlgNumModel)
      (R : Mem 64 → Prop),
      mat.length = nBv.toNat * nBv.toNat ∧ nBv.toNat ≤ 24 ∧
      (∀ x ∈ mat, VkAlgNumInArena st x) ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
       VkAlgNumArrayAt matPtr mat ⋆ VkAlgNumSlot outPtr ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        vkAlgStatusOk rc → st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ det : VkAlgNumModel,
          VkAlgNumInArena st' det ∧
          CReal.ofRat (vkAlgNumVal st'.limbs det : Rat) =
            vkAlgDetReal nBv.toNat (fun r c =>
              CReal.ofRat (vkAlgNumVal st.limbs (mat.getD (r * nBv.toNat + c) default) : Rat)) ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
           VkAlgWordSlots matPtr (4 * (nBv.toNat * nBv.toNat)) ⋆
           VkAlgNumAt outPtr det ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
           VkAlgWordSlots matPtr (4 * (nBv.toNat * nBv.toNat)) ⋆
           VkAlgNumSlot outPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 20b. `brep_vkalg_newton_interp(arena, y, deg, x0, out_p, scr)` exact Newton interpolation. -/
@[expose] public def brepVkAlgNewtonInterpSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, yPtr, degBv, x0Bv, outPtr, scrPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
      (nCap pCap bCap rCap outCap : Nat) (st : VkAlgArenaState) (ys : List VkAlgNumModel)
      (R : Mem 64 → Prop),
      degBv.toNat ≤ vkAlgMaxDeg ∧ x0Bv.toNat < 256 ∧ ys.length = degBv.toNat + 1 ∧
      (∀ x ∈ ys, VkAlgNumInArena st x) ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
       VkAlgNumArrayAt yPtr ys ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m ∧
      (∀ mR, R mR →
        VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        vkAlgStatusOk rc → st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ outCs : List VkAlgNumModel,
          outCs.length ≤ degBv.toNat + 1 ∧
          (∀ k, k ≤ degBv.toNat →
            vkAlgEvalPoly1Int (outCs.map (vkAlgNumVal st'.limbs)) ((x0Bv.toNat + k : Nat) : Int) =
              vkAlgNumVal st.limbs (ys.getD k default)) ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
           VkAlgWordSlots yPtr (4 * (degBv.toNat + 1)) ⋆
           VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
           VkAlgWordSlots yPtr (4 * (degBv.toNat + 1)) ⋆
           VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m') →
        Q (rc, ()) m'

/-- 20. `brep_vkalg_poly2_resultant_v(arena, f, g, out_res, scr)` exact Sylvester resultant. -/
@[expose] public def brepVkAlgPoly2ResultantVSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, fPtr, gPtr, outPtr, scrPtr, ()) m Q _ =>
    ((arenaPtr = 0#64 ∨ fPtr = 0#64 ∨ gPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64) ∧
     Q (3#64, ()) m) ∨
    (arenaPtr ≠ 0#64 ∧ fPtr ≠ 0#64 ∧ gPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
     ∃ (limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
       (nCap pCap bCap rCap outCap lu1 lv1 su1 lu2 lv2 su2 : Nat) (st : VkAlgArenaState)
       (g1 g2 : List VkAlgNumModel) (R : Mem 64 → Prop),
       VkAlgPoly2GridInArena st lu1 lv1 su1 g1 ∧ VkAlgPoly2GridInArena st lu2 lv2 su2 g2 ∧
       (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
        VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 741) ⋆
        VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
        VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m ∧
       (∀ mR, R mR →
         VkAlgPoly2RoAt fPtr lu1 lv1 su1 g1 mR ∧ VkAlgPoly2RoAt gPtr lu2 lv2 su2 g2 mR ∧
         VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR) ∧
       ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
         vkAlgStatusOk rc → st'.Wf → st.Extends st' →
         (rc = 1#64 → ∃ outCs : List VkAlgNumModel,
           ((lu1 = 0 ∨ lv1 = 0 ∨ lu2 = 0 ∨ lv2 = 0) → outCs = []) ∧
           (0 < lu1 → 0 < lv1 → 0 < lu2 → 0 < lv2 →
             ∀ u : CReal, vkAlgEvalPoly1Real (outCs.map (vkAlgNumVal st'.limbs)) u =
               vkAlgResultantReal (vkAlgGridToPoly2 st.limbs lu1 lv1 su1 g1)
                 (vkAlgGridToPoly2 st.limbs lu2 lv2 su2 g2) (lv1 - 1) (lv2 - 1) u) ∧
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
            VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
            VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 741) ⋆
            VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
            VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m') →
         (rc ≠ 1#64 →
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
            VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
            VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 741) ⋆
            VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
            VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m') →
         Q (rc, ()) m')

/-- 21a0. `brep_vkalg_poly2_vsf_sample(arena, f, lc_v, deg_h, scr)` sample `v`-sf slices. -/
@[expose] public def brepVkAlgPoly2VsfSampleSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, fPtr, lcPtr, degHBv, scrPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
      (nCap pCap bCap rCap lu lv su : Nat) (st : VkAlgArenaState)
      (grid : List VkAlgNumModel) (lcv : VkAlgPoly1Model) (R : Mem 64 → Prop),
      degHBv.toNat ≤ vkAlgMaxBivDeg ∧ 0 < lv ∧
      VkAlgPoly2GridInArena st lu lv su grid ∧ (∀ x ∈ lcv.coeffs, VkAlgNumInArena st x) ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
       VkAlgWordSlots numsPtr (4 * 264) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 66) ⋆
       VkAlgWordSlots polysPtr (4 * 8) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 2) ⋆
       VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆
       VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m ∧
      (∀ mR, R mR →
        VkAlgPoly2RoAt fPtr lu lv su grid mR ∧ VkAlgPoly1RoAt lcPtr lcv mR ∧
        VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        vkAlgStatusOk rc → st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ (dMax x0 : Nat) (samp : List VkAlgNumModel) (hC hSu : BitVec 64),
          2 ≤ dMax ∧ dMax ≤ vkAlgMaxBivLen ∧ x0 < 256 ∧ samp.length = 169 ∧
          (∀ j k, j < dMax → k ≤ degHBv.toNat → ∀ h : j * 13 + k < samp.length,
            VkAlgNumInArena st' (samp[j * 13 + k]'h)) ∧
          (0 < lu → ∀ k, k ≤ degHBv.toNat →
            let uM : CReal := CReal.ofRat (((x0 + k : Nat) : Int) : Rat)
            let fP := vkAlgGridToPoly2 st.limbs lu lv su grid
            let sPoly : List Int := (List.range dMax).map fun j =>
              vkAlgNumVal st'.limbs (samp.getD (j * 13 + k) default)
            vkAlgEvalPoly1Real (vkAlgPoly2LcV fP) uM ≠ (0 : CReal) ∧
            vkAlgNumVal st'.limbs (samp.getD ((dMax - 1) * 13 + k) default) =
              vkAlgEvalPoly1Int (vkAlgPoly2LcV fP) ((x0 + k : Nat) : Int) ∧
            (∀ v : CReal, vkAlgEvalPoly1Real sPoly v = (0 : CReal) ↔
              vkAlgEvalPoly2Real fP uM v = (0 : CReal)) ∧
            (∀ v : CReal, vkAlgEvalPoly1Real sPoly v = (0 : CReal) →
              vkAlgEvalPoly1Real (vkAlgPoly1Deriv sPoly) v ≠ (0 : CReal))) ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
           VkAlgWordSlots numsPtr (4 * 264) ⋆
           VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) samp ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 66) ⋆
           VkAlgWordSlots polysPtr (4 * 8) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 2) ⋆
           array64 (bivsPtr + 32#64) [hC, BitVec.ofNat 64 x0, BitVec.ofNat 64 dMax, hSu] ⋆
           VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
           VkAlgWordSlots numsPtr (4 * 264) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 66) ⋆
           VkAlgWordSlots polysPtr (4 * 8) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 2) ⋆
           VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆
           VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m') →
        Q (rc, ()) m'

/-- 21a1. `brep_vkalg_poly2_vsf_interp(arena, deg_h, x0, scr)` interpolate sampled slices. -/
@[expose] public def brepVkAlgPoly2VsfInterpSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, degHBv, x0Bv, scrPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr hC hSu : BitVec 64)
      (nCap pCap bCap rCap dMax x0H : Nat) (st : VkAlgArenaState)
      (samp : List VkAlgNumModel) (R : Mem 64 → Prop),
      degHBv.toNat ≤ vkAlgMaxBivDeg ∧ x0Bv.toNat < 256 ∧ 2 ≤ dMax ∧ dMax ≤ vkAlgMaxBivLen ∧
      samp.length = 169 ∧
      (∀ j k, j < dMax → k ≤ degHBv.toNat → ∀ h : j * 13 + k < samp.length,
        VkAlgNumInArena st (samp[j * 13 + k]'h)) ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 99) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372)) (4 * 169) ⋆
       VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) samp ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 33) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) 4 ⋆
       array64 (bivsPtr + 32#64) [hC, BitVec.ofNat 64 x0H, BitVec.ofNat 64 dMax, hSu] ⋆ R) m ∧
      (∀ mR, R mR →
        VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        vkAlgStatusOk rc → st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ (hMaxU : Nat) (hGrid : List VkAlgNumModel),
          hMaxU ≤ vkAlgMaxBivLen ∧
          (∀ j k, j < dMax → k ≤ degHBv.toNat →
            vkAlgEvalPoly1Int
              ((vkAlgGridToPoly2 st'.limbs hMaxU dMax vkAlgMaxBivLen hGrid).getD j [])
              ((x0Bv.toNat + k : Nat) : Int) =
              vkAlgNumVal st.limbs (samp.getD (j * 13 + k) default)) ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 99) ⋆
           VkAlgPoly2BufGridAt (bivsPtr + 32#64) (numsPtr + BitVec.ofNat 64 (32 * 1372))
             vkAlgMaxBivLen st' hMaxU dMax hGrid ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 33) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) 4 ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 99) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372)) (4 * 338) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 33) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) 4 ⋆
           VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆ R) m') →
        Q (rc, ()) m'

/-- 21a2. `brep_vkalg_poly2_vsf_ucontent(arena, out_sf, scr)` strip `u`-content into `out_sf`. -/
@[expose] public def brepVkAlgPoly2VsfUcontentSpec : Spec [i64, i64, i64] [i64] :=
  fun (arenaPtr, outPtr, scrPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
      (nCap pCap bCap rCap hMaxU dMax outSu : Nat) (st : VkAlgArenaState)
      (hGrid : List VkAlgNumModel) (R : Mem 64 → Prop),
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
       VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆
       VkAlgPoly2BufGridAt (bivsPtr + 32#64) (numsPtr + BitVec.ofNat 64 (32 * 1372))
         vkAlgMaxBivLen st hMaxU dMax hGrid ⋆
       VkAlgWordSlots numsPtr (4 * 165) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 99) ⋆
       VkAlgWordSlots polysPtr (4 * 5) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 3) ⋆ R) m ∧
      (∀ mR, R mR →
        VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        vkAlgStatusOk rc → st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ (lu' lv' : Nat) (outGrid : List VkAlgNumModel) (ucont : List Int),
          lv' = dMax ∧
          let hP := vkAlgGridToPoly2 st.limbs hMaxU dMax vkAlgMaxBivLen hGrid
          let oP := vkAlgGridToPoly2 st'.limbs lu' lv' outSu outGrid
          ((∃ j i, j < dMax ∧ i < hMaxU ∧ (hP.getD j []).getD i 0 ≠ 0) →
            vkAlgPoly1Norm ucont ≠ [] ∧
            ∀ j, j < dMax →
              vkAlgPoly1Eq (vkAlgPoly1Mul (oP.getD j []) ucont) (hP.getD j [])) ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
           VkAlgPoly2BufGridAt outPtr outCPtr outSu st' lu' lv' outGrid ⋆
           VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372)) (4 * 169) ⋆
           VkAlgWordSlots numsPtr (4 * 165) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 99) ⋆
           VkAlgWordSlots polysPtr (4 * 5) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 3) ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
           VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆
           VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372)) (4 * 169) ⋆
           VkAlgWordSlots numsPtr (4 * 165) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 99) ⋆
           VkAlgWordSlots polysPtr (4 * 5) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 3) ⋆ R) m') →
        Q (rc, ()) m'

/-- 21a. `brep_vkalg_poly2_v_squarefree(arena, f, out_sf, scr)` automatic `v`-squarefree strip. -/
@[expose] public def brepVkAlgPoly2VSquarefreeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, fPtr, outPtr, scrPtr, ()) m Q _ =>
    ((arenaPtr = 0#64 ∨ fPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (arenaPtr ≠ 0#64 ∧ fPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
     ∃ (limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
       (nCap pCap bCap rCap lu lv su outSu : Nat) (st : VkAlgArenaState)
       (grid : List VkAlgNumModel) (R : Mem 64 → Prop),
       VkAlgPoly2GridInArena st lu lv su grid ∧
       (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
        VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆
        VkAlgWordSlots numsPtr (4 * 1710) ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
        VkAlgWordSlots polysPtr (4 * 22) ⋆
        VkAlgWordSlots bivsPtr (4 * 2) ⋆
        VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m ∧
       (∀ mR, R mR →
         VkAlgPoly2RoAt fPtr lu lv su grid mR ∧
         VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR) ∧
       ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
         vkAlgStatusOk rc → st'.Wf → st.Extends st' →
         (rc = 1#64 → ∃ (lu' lv' : Nat) (outGrid : List VkAlgNumModel),
           vkAlgPoly2VSqfreeRel (vkAlgGridToPoly2 st.limbs lu lv su grid)
             (vkAlgGridToPoly2 st'.limbs lu' lv' outSu outGrid) lu lv lu' lv' ∧
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
            VkAlgPoly2BufGridAt outPtr outCPtr outSu st' lu' lv' outGrid ⋆
            VkAlgWordSlots numsPtr (4 * 1710) ⋆
            VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
            VkAlgWordSlots polysPtr (4 * 22) ⋆
            VkAlgWordSlots bivsPtr (4 * 2) ⋆
            VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m') →
         (rc ≠ 1#64 →
           (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
            VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆
            VkAlgWordSlots numsPtr (4 * 1710) ⋆
            VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
            VkAlgWordSlots polysPtr (4 * 22) ⋆
            VkAlgWordSlots bivsPtr (4 * 2) ⋆
            VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m') →
         Q (rc, ()) m')

/-- 21. `brep_vkalg_poly2_disc_v(arena, f, out_disc, scr)` exact `v`-discriminant. -/
@[expose] public def brepVkAlgPoly2DiscVSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, fPtr, outPtr, scrPtr, ()) m Q _ =>
    ((arenaPtr = 0#64 ∨ fPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (arenaPtr ≠ 0#64 ∧ fPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
     ∃ (outCPtr : BitVec 64) (lu lv su outCap : Nat) (st : VkAlgArenaState)
       (grid : List VkAlgNumModel) (R : Mem 64 → Prop),
       VkAlgPoly2GridInArena st lu lv su grid ∧
       (VkAlgArenaAt arenaPtr st ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
        VkAlgScratchAt scrPtr ⋆ R) m ∧
       (∀ mR, R mR → VkAlgPoly2RoAt fPtr lu lv su grid mR) ∧
       ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
         vkAlgStatusOk rc → st'.Wf → st.Extends st' →
         (rc = 1#64 → ∃ outCs : List VkAlgNumModel,
           (∃ (sfP : VkAlgPoly2) (lu' lv' : Nat),
             sfP.length = lv' ∧
             vkAlgPoly2VSqfreeRel (vkAlgGridToPoly2 st.limbs lu lv su grid) sfP lu lv lu' lv' ∧
             (lv' ≤ 1 → outCs = []) ∧
             (2 ≤ lv' →
               ((lu' = 0 ∨ (vkAlgPoly2TrimV (vkAlgPoly2DerivV sfP)).length = 0) → outCs = []) ∧
               (0 < lu' → 0 < (vkAlgPoly2TrimV (vkAlgPoly2DerivV sfP)).length →
                 ∀ u : CReal, vkAlgEvalPoly1Real (outCs.map (vkAlgNumVal st'.limbs)) u =
                   vkAlgResultantReal sfP (vkAlgPoly2DerivV sfP) (lv' - 1)
                     ((vkAlgPoly2TrimV (vkAlgPoly2DerivV sfP)).length - 1) u))) ∧
           (VkAlgArenaAt arenaPtr st' ⋆ VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
            VkAlgScratchAt scrPtr ⋆ R) m') →
         (rc ≠ 1#64 →
           (VkAlgArenaAt arenaPtr st' ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
            VkAlgScratchAt scrPtr ⋆ R) m') →
         Q (rc, ()) m')

/-- 22a. `brep_vkalg_check_fiber_side(arena, pv, v_cut, side_mode, ok_out, scr)`. -/
@[expose] public def brepVkAlgCheckFiberSideSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, pvPtr, vcPtr, modeBv, okOutPtr, scrPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
      (nCap pCap bCap rCap : Nat) (st : VkAlgArenaState) (pv : VkAlgPoly1Model)
      (vc : VkAlgRatModel) (oldOk : BitVec 64) (R : Mem 64 → Prop),
      (∀ x ∈ pv.coeffs, VkAlgNumInArena st x) ∧ VkAlgRatInArena st vc ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 okOutPtr oldOk ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) m ∧
      (∀ mR, R mR →
        VkAlgPoly1RoAt pvPtr pv mR ∧ VkAlgRatRoAt vcPtr vc mR ∧
        VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR) ∧
      ∀ (rc : BitVec 64) (okV : Nat) (st' : VkAlgArenaState) (m' : Mem 64),
        vkAlgStatusOk rc → st'.Wf → st.Extends st' →
        (rc = 1#64 → okV ≤ 1 ∧
          (vkAlgPoly1Norm (pv.toIntList st.limbs) ≠ [] →
            (okV = 1 ↔ vkAlgFiberSideOk (pv.toIntList st.limbs)
              (vkAlgRatToReal (vc.toRat st.limbs)) modeBv.toNat)) ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
           cell64 okOutPtr (BitVec.ofNat 64 okV) ⋆
           VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
           VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 okOutPtr oldOk ⋆
           VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
           VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) m') →
        Q (rc, ()) m'

/-- 22b. `brep_vkalg_cert_curve_fibers(arena, fsf, seg, lin, cert_out, scr)`. -/
@[expose] public def brepVkAlgCertCurveFibersSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, fsfPtr, segPtr, linPtr, certOutPtr, scrPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
      (nCap pCap bCap rCap lu lv su luS lvS suS : Nat) (st : VkAlgArenaState)
      (gridF gridS : List VkAlgNumModel) (u0 u1 : VkAlgRatModel) (lin : VkAlgLinHalfModel)
      (oldCert : BitVec 64) (R : Mem 64 → Prop),
      VkAlgPoly2GridInArena st lu lv su gridF ∧ VkAlgRatInArena st u0 ∧ VkAlgRatInArena st u1 ∧
      VkAlgNumInArena st lin.a ∧ VkAlgNumInArena st lin.b ∧ VkAlgNumInArena st lin.c ∧
      0 < lin.b.len ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 certOutPtr oldCert ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
       VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) m ∧
      (∀ mR, R mR →
        VkAlgPoly2RoAt fsfPtr lu lv su gridF mR ∧
        VkAlgCurveSegRoAt segPtr luS lvS suS gridS u0 u1 mR ∧
        VkAlgLinHalfRoAt linPtr lin mR ∧
        VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR) ∧
      ∀ (rc : BitVec 64) (certV : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        vkAlgStatusOk rc → st'.Wf → st.Extends st' →
        (certV = oldCert ∨
         (rc = 1#64 ∧ certV = 1#64 ∧
          let fsfP := vkAlgGridToPoly2 st.limbs lu lv su gridF
          let u0R := vkAlgRatToReal (u0.toRat st.limbs)
          let u1R := vkAlgRatToReal (u1.toRat st.limbs)
          let uMid := (u0R + u1R) / (2 : CReal)
          let aR := CReal.ofRat (vkAlgNumVal st.limbs lin.a : Rat)
          let bR := CReal.ofRat (vkAlgNumVal st.limbs lin.b : Rat)
          let cR := CReal.ofRat (vkAlgNumVal st.limbs lin.c : Rat)
          (0 < lu → 0 < lv → vkAlgEvalPoly1Real (vkAlgPoly2LcV fsfP) uMid ≠ (0 : CReal) →
            ∀ v : CReal, vkAlgEvalPoly2Real fsfP uMid v = (0 : CReal) →
              (0 : CReal) < aR * uMid + bR * v + cR) ∧
          (0 < lu → 0 < lv → vkAlgEvalPoly1Real (vkAlgPoly2LcV fsfP) u0R ≠ (0 : CReal) →
            ∀ v : CReal, vkAlgEvalPoly2Real fsfP u0R v = (0 : CReal) →
              (0 : CReal) ≤ aR * u0R + bR * v + cR) ∧
          (0 < lu → 0 < lv → vkAlgEvalPoly1Real (vkAlgPoly2LcV fsfP) u1R ≠ (0 : CReal) →
            ∀ v : CReal, vkAlgEvalPoly2Real fsfP u1R v = (0 : CReal) →
              (0 : CReal) ≤ aR * u1R + bR * v + cR))) →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 certOutPtr certV ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) m' →
        Q (rc, ()) m'

/-- 22. `brep_vkalg_cert_curve_in_halfspace(arena, seg, lin, cert_out, scr)`. -/
@[expose] public def brepVkAlgCertCurveInHalfspaceSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, segPtr, linPtr, certOutPtr, scrPtr, ()) m Q _ =>
    ((arenaPtr = 0#64 ∨ segPtr = 0#64 ∨ linPtr = 0#64 ∨ certOutPtr = 0#64 ∨ scrPtr = 0#64) ∧
     Q (3#64, ()) m) ∨
    (arenaPtr ≠ 0#64 ∧ segPtr ≠ 0#64 ∧ linPtr ≠ 0#64 ∧ certOutPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
     ∃ (lu lv su : Nat) (st : VkAlgArenaState) (grid : List VkAlgNumModel)
       (u0 u1 : VkAlgRatModel) (lin : VkAlgLinHalfModel) (oldCert : BitVec 64)
       (R : Mem 64 → Prop),
       VkAlgPoly2GridInArena st lu lv su grid ∧
       VkAlgNumInArena st u0.num ∧ VkAlgNumInArena st u0.den ∧
       VkAlgNumInArena st u1.num ∧ VkAlgNumInArena st u1.den ∧
       VkAlgNumInArena st lin.a ∧ VkAlgNumInArena st lin.b ∧ VkAlgNumInArena st lin.c ∧
       (VkAlgArenaAt arenaPtr st ⋆ cell64 certOutPtr oldCert ⋆ VkAlgScratchAt scrPtr ⋆ R) m ∧
       (∀ mR, R mR →
         VkAlgCurveSegRoAt segPtr lu lv su grid u0 u1 mR ∧ VkAlgLinHalfRoAt linPtr lin mR) ∧
       ∀ (rc : BitVec 64) (certV : Nat) (st' : VkAlgArenaState) (m' : Mem 64),
         vkAlgStatusOk rc → st'.Wf → st.Extends st' → certV ≤ 1 ∧
         (rc = 1#64 → certV = 1 →
           let fP := vkAlgGridToPoly2 st.limbs lu lv su grid
           let u0R := vkAlgRatToReal (u0.toRat st.limbs)
           let u1R := vkAlgRatToReal (u1.toRat st.limbs)
           let aI := vkAlgNumVal st.limbs lin.a
           let bI := vkAlgNumVal st.limbs lin.b
           let cI := vkAlgNumVal st.limbs lin.c
           (u0.toRat st.limbs).Valid ∧ (u1.toRat st.limbs).Valid ∧ u0R < u1R ∧
           (aI ≠ 0 ∨ bI ≠ 0) ∧
           (vkAlgPoly2IsVSqfree fP → vkAlgCurveInHalfspaceSound fP aI bI cI u0R u1R) ∧
           ∃ (sfP : VkAlgPoly2) (lu' lv' : Nat),
             sfP.length = lv' ∧ vkAlgPoly2VSqfreeRel fP sfP lu lv lu' lv' ∧
             vkAlgCurveInHalfspaceSound sfP aI bI cI u0R u1R) ∧
         (VkAlgArenaAt arenaPtr st' ⋆ cell64 certOutPtr (BitVec.ofNat 64 certV) ⋆
          VkAlgScratchAt scrPtr ⋆ R) m' →
         Q (rc, ()) m')

/-- 23. `brep_vkalg_check_alg_curves_disjoint(arena, f, g, range_u, disjoint_out, scr)`. -/
@[expose] public def brepVkAlgCheckAlgCurvesDisjointSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, fPtr, gPtr, rngPtr, disjOutPtr, scrPtr, ()) m Q _ =>
    ((arenaPtr = 0#64 ∨ fPtr = 0#64 ∨ gPtr = 0#64 ∨ rngPtr = 0#64 ∨
      disjOutPtr = 0#64 ∨ scrPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (arenaPtr ≠ 0#64 ∧ fPtr ≠ 0#64 ∧ gPtr ≠ 0#64 ∧ rngPtr ≠ 0#64 ∧
     disjOutPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
     ∃ (lu1 lv1 su1 lu2 lv2 su2 : Nat) (st : VkAlgArenaState) (g1 g2 : List VkAlgNumModel)
       (rng : VkAlgRatRangeModel) (oldDisj : BitVec 64) (R : Mem 64 → Prop),
       VkAlgPoly2GridInArena st lu1 lv1 su1 g1 ∧ VkAlgPoly2GridInArena st lu2 lv2 su2 g2 ∧
       VkAlgNumInArena st rng.uL.num ∧ VkAlgNumInArena st rng.uL.den ∧
       VkAlgNumInArena st rng.uR.num ∧ VkAlgNumInArena st rng.uR.den ∧
       (VkAlgArenaAt arenaPtr st ⋆ cell64 disjOutPtr oldDisj ⋆ VkAlgScratchAt scrPtr ⋆ R) m ∧
       (∀ mR, R mR →
         VkAlgPoly2RoAt fPtr lu1 lv1 su1 g1 mR ∧ VkAlgPoly2RoAt gPtr lu2 lv2 su2 g2 mR ∧
         VkAlgRatRangeRoAt rngPtr rng mR) ∧
       ∀ (rc : BitVec 64) (disjV : Nat) (st' : VkAlgArenaState) (m' : Mem 64),
         vkAlgStatusOk rc → st'.Wf → st.Extends st' → disjV ≤ 1 ∧
         (rc = 1#64 → disjV = 1 →
           let fP := vkAlgGridToPoly2 st.limbs lu1 lv1 su1 g1
           let gP := vkAlgGridToPoly2 st.limbs lu2 lv2 su2 g2
           let uLR := vkAlgRatToReal (rng.uL.toRat st.limbs)
           let uRR := vkAlgRatToReal (rng.uR.toRat st.limbs)
           (rng.uL.toRat st.limbs).Valid ∧ (rng.uR.toRat st.limbs).Valid ∧ uLR < uRR ∧
           (vkAlgPoly2IsVSqfree fP → vkAlgPoly2IsVSqfree gP →
             vkAlgCurvesDisjointOn fP gP uLR uRR) ∧
           ∃ (fsfP gsfP : VkAlgPoly2) (lu1' lv1' lu2' lv2' : Nat),
             fsfP.length = lv1' ∧ gsfP.length = lv2' ∧
             vkAlgPoly2VSqfreeRel fP fsfP lu1 lv1 lu1' lv1' ∧
             vkAlgPoly2VSqfreeRel gP gsfP lu2 lv2 lu2' lv2' ∧
             vkAlgCurvesDisjointOn fsfP gsfP uLR uRR) ∧
         (VkAlgArenaAt arenaPtr st' ⋆ cell64 disjOutPtr (BitVec.ofNat 64 disjV) ⋆
          VkAlgScratchAt scrPtr ⋆ R) m' →
         Q (rc, ()) m')

/-! ## 5. Layer 4 Contracts (`build_cyclo_raw`, `bisect_sqrt_bound`, `cyclotomic_cos_minpoly`) -/

/-- 24a. `brep_vkalg_build_cyclo_raw(arena, d, out_f, scr)` raw monic Chebyshev `F_d(x)`. -/
@[expose] public def brepVkAlgBuildCycloRawSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, dBv, outPtr, scrPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
      (nCap pCap bCap rCap outCap : Nat) (st : VkAlgArenaState) (R : Mem 64 → Prop),
      3 ≤ dBv.toNat ∧ dBv.toNat ≤ vkAlgMaxCycN ∧ vkAlgMaxPoly1Len ≤ outCap ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * 99) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * 3) ⋆ R) m ∧
      (∀ mR, R mR →
        VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        vkAlgStatusOk rc → st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ outCs : List VkAlgNumModel,
          outCs.map (vkAlgNumVal st'.limbs) = vkAlgCycloRawPoly dBv.toNat ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
           VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * 99) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * 3) ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
           VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * 99) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * 3) ⋆ R) m') →
        Q (rc, ()) m'

/-- 24b. `brep_vkalg_bisect_sqrt_bound(arena, target, want_upper, out_r, scr)`. -/
@[expose] public def brepVkAlgBisectSqrtBoundSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, tgtPtr, upBv, outPtr, scrPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
      (nCap pCap bCap rCap : Nat) (st : VkAlgArenaState) (tgt : VkAlgRatModel)
      (R : Mem 64 → Prop),
      VkAlgRatInArena st tgt ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ VkAlgRatSlot outPtr ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 15)) 8 ⋆ R) m ∧
      (∀ mR, R mR →
        VkAlgRatRoAt tgtPtr tgt mR ∧
        VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        vkAlgStatusOk rc → st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ res : VkAlgRatModel,
          VkAlgRatInArena st' res ∧
          vkAlgSqrtBoundOk (vkAlgRatToReal (tgt.toRat st.limbs))
            (vkAlgRatToReal (res.toRat st'.limbs)) upBv.toNat ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ VkAlgRatAt outPtr res ⋆
           VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
           VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 15)) 8 ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ VkAlgRatSlot outPtr ⋆
           VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
           VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 15)) 8 ⋆ R) m') →
        Q (rc, ()) m'

/-- 24c. `brep_vkalg_cyclo_bracket_frame(arena, out_frame, scr)` Sturm+sqrt bracket pass. -/
@[expose] public def brepVkAlgCycloBracketFrameSpec : Spec [i64, i64, i64] [i64] :=
  fun (arenaPtr, outPtr, scrPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
      (nCap pCap bCap rCap outCap : Nat) (st : VkAlgArenaState) (psi : List VkAlgNumModel)
      (R : Mem 64 → Prop),
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st psi ⋆
       VkAlgWordSlots (outPtr + 32#64) 32 ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m ∧
      (∀ mR, R mR →
        VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR) ∧
      ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
        vkAlgStatusOk rc → st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ cLo cHi sLo sHi,
          vkAlgCycloBracketOk (psi.map (vkAlgNumVal st.limbs))
            (cLo.toRat st'.limbs) (cHi.toRat st'.limbs)
            (sLo.toRat st'.limbs) (sHi.toRat st'.limbs) ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
           VkAlgCycloFrameAt outPtr outCPtr outCap st' psi cLo cHi sLo sHi ⋆
           VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
           VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
           VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
           VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
           VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
           VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
           VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
        Q (rc, ()) m'

/-- 24. `brep_vkalg_cyclotomic_cos_minpoly(arena, n, out_frame, scr)` exact `Q(cos 2pi/n)` frame. -/
@[expose] public def brepVkAlgCyclotomicCosMinpolySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, nBv, outPtr, scrPtr, ()) m Q _ =>
    ((arenaPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (arenaPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
     ∃ (outCPtr : BitVec 64) (outCap : Nat) (st : VkAlgArenaState) (R : Mem 64 → Prop),
       (VkAlgArenaAt arenaPtr st ⋆ VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
        VkAlgScratchAt scrPtr ⋆ R) m ∧
       ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
         vkAlgStatusOk rc → st'.Wf → st.Extends st' →
         (rc = 1#64 → ∃ psi cLo cHi sLo sHi,
           3 ≤ nBv.toNat ∧ nBv.toNat ≤ vkAlgMaxCycN ∧
           vkAlgCycloCosFrameOk nBv.toNat (psi.map (vkAlgNumVal st'.limbs))
             (cLo.toRat st'.limbs) (cHi.toRat st'.limbs)
             (sLo.toRat st'.limbs) (sHi.toRat st'.limbs) ∧
           (VkAlgArenaAt arenaPtr st' ⋆
            VkAlgCycloFrameAt outPtr outCPtr outCap st' psi cLo cHi sLo sHi ⋆
            VkAlgScratchAt scrPtr ⋆ R) m') →
         (rc ≠ 1#64 →
           (VkAlgArenaAt arenaPtr st' ⋆ VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
            VkAlgScratchAt scrPtr ⋆ R) m') →
         Q (rc, ()) m')

/-! ## 6. Complete `SpecTable` & Canonical `Env` for `brepVKernelAlgMod` (`51` Functions) -/

@[expose] public def brepVKernelAlgSpecs : List SpecEntry :=
  [ ⟨"brep_vkalg_copy_num", [i64, i64], [i64], brepVkAlgCopyNumSpec, false⟩
  , ⟨"brep_vkalg_copy_rat", [i64, i64], [i64], brepVkAlgCopyRatSpec, false⟩
  , ⟨"brep_vkalg_bi_cmp_mag", [i64, i64, i64, i64, i64], [i64], brepVkAlgBiCmpMagSpec, false⟩
  , ⟨"brep_vkalg_bi_cmp", [i64, i64, i64], [i64], brepVkAlgBiCmpSpec, false⟩
  , ⟨"brep_vkalg_mag_add", [i64, i64, i64, i64, i64], [i64], brepVkAlgMagAddSpec, false⟩
  , ⟨"brep_vkalg_mag_sub", [i64, i64, i64, i64, i64], [i64], brepVkAlgMagSubSpec, false⟩
  , ⟨"brep_vkalg_bi_add_sub", [i64, i64, i64, i64, i64], [i64], brepVkAlgBiAddSubSpec, false⟩
  , ⟨"brep_vkalg_bi_mul", [i64, i64, i64, i64], [i64], brepVkAlgBiMulSpec, false⟩
  , ⟨"brep_vkalg_bi_gcd_u64", [i64, i64], [i64], brepVkAlgBiGcdU64Spec, false⟩
  , ⟨"brep_vkalg_divrem_shl1", [i64, i64, i64, i64], [i64], brepVkAlgDivremShl1Spec, false⟩
  , ⟨"brep_vkalg_divrem_sub_trim", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgDivremSubTrimSpec, false⟩
  , ⟨"brep_vkalg_divrem_core_loop", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgDivremCoreLoopSpec, false⟩
  , ⟨"brep_vkalg_bi_divrem_mag", [i64, i64, i64, i64, i64], [i64], brepVkAlgBiDivremMagSpec, false⟩
  , ⟨"brep_vkalg_bi_div_exact", [i64, i64, i64, i64], [i64], brepVkAlgBiDivExactSpec, false⟩
  , ⟨"brep_vkalg_bi_gcd", [i64, i64, i64, i64], [i64], brepVkAlgBiGcdSpec, false⟩
  , ⟨"brep_vkalg_ball_norm_k", [i64, i64], [i64], brepVkAlgBallNormKSpec, false⟩
  , ⟨"brep_vkalg_ball_add_m", [i64, i64, i64], [i64], brepVkAlgBallAddMSpec, false⟩
  , ⟨"brep_vkalg_ball_add_r", [i64, i64], [i64], brepVkAlgBallAddRSpec, false⟩
  , ⟨"brep_vkalg_ball_add_e", [i64], [i64], brepVkAlgBallAddESpec, false⟩
  , ⟨"brep_vkalg_ball_eval_poly1", [i64, i64, i64, i64], [i64], brepVkAlgBallEvalPoly1Spec, false⟩
  , ⟨"brep_vkalg_rat_cmp", [i64, i64, i64, i64], [i64], brepVkAlgRatCmpSpec, false⟩
  , ⟨"brep_vkalg_poly1_eval_rat_sgn", [i64, i64, i64, i64], [i64],
      brepVkAlgPoly1EvalRatSgnSpec, false⟩
  , ⟨"brep_vkalg_poly1_deriv", [i64, i64, i64], [i64], brepVkAlgPoly1DerivSpec, false⟩
  , ⟨"brep_vkalg_poly1_prim_part", [i64, i64, i64], [i64], brepVkAlgPoly1PrimPartSpec, false⟩
  , ⟨"brep_vkalg_poly1_pseudo_rem", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgPoly1PseudoRemSpec, false⟩
  , ⟨"brep_vkalg_poly1_div_exact", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgPoly1DivExactSpec, false⟩
  , ⟨"brep_vkalg_poly1_gcd_prs", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgPoly1GcdPrsSpec, false⟩
  , ⟨"brep_vkalg_poly1_squarefree", [i64, i64, i64, i64], [i64],
      brepVkAlgPoly1SquarefreeSpec, false⟩
  , ⟨"brep_vkalg_poly1_sturm_count", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkAlgPoly1SturmCountSpec, false⟩
  , ⟨"brep_vkalg_bisect_rat_step", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkAlgBisectRatStepSpec, false⟩
  , ⟨"brep_vkalg_algreal_refine", [i64, i64, i64, i64], [i64],
      brepVkAlgAlgrealRefineSpec, false⟩
  , ⟨"brep_vkalg_algreal_cmp", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgAlgrealCmpSpec, false⟩
  , ⟨"brep_vkalg_poly2_lc_v", [i64, i64], [i64], brepVkAlgPoly2LcVSpec, false⟩
  , ⟨"brep_vkalg_poly2_deriv_uv", [i64, i64, i64, i64], [i64],
      brepVkAlgPoly2DerivUvSpec, false⟩
  , ⟨"brep_vkalg_poly2_eval_u_rat", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgPoly2EvalURatSpec, false⟩
  , ⟨"brep_vkalg_mat_det_bareiss", [i64, i64, i64, i64], [i64],
      brepVkAlgMatDetBareissSpec, false⟩
  , ⟨"brep_vkalg_newton_interp", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkAlgNewtonInterpSpec, false⟩
  , ⟨"brep_vkalg_poly2_resultant_v", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgPoly2ResultantVSpec, false⟩
  , ⟨"brep_vkalg_poly2_vsf_sample", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgPoly2VsfSampleSpec, false⟩
  , ⟨"brep_vkalg_poly2_vsf_interp", [i64, i64, i64, i64], [i64],
      brepVkAlgPoly2VsfInterpSpec, false⟩
  , ⟨"brep_vkalg_poly2_vsf_ucontent", [i64, i64, i64], [i64],
      brepVkAlgPoly2VsfUcontentSpec, false⟩
  , ⟨"brep_vkalg_poly2_v_squarefree", [i64, i64, i64, i64], [i64],
      brepVkAlgPoly2VSquarefreeSpec, false⟩
  , ⟨"brep_vkalg_poly2_disc_v", [i64, i64, i64, i64], [i64], brepVkAlgPoly2DiscVSpec, false⟩
  , ⟨"brep_vkalg_check_fiber_side", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkAlgCheckFiberSideSpec, false⟩
  , ⟨"brep_vkalg_cert_curve_fibers", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkAlgCertCurveFibersSpec, false⟩
  , ⟨"brep_vkalg_cert_curve_in_halfspace", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgCertCurveInHalfspaceSpec, false⟩
  , ⟨"brep_vkalg_check_alg_curves_disjoint", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkAlgCheckAlgCurvesDisjointSpec, false⟩
  , ⟨"brep_vkalg_build_cyclo_raw", [i64, i64, i64, i64], [i64],
      brepVkAlgBuildCycloRawSpec, false⟩
  , ⟨"brep_vkalg_bisect_sqrt_bound", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgBisectSqrtBoundSpec, false⟩
  , ⟨"brep_vkalg_cyclo_bracket_frame", [i64, i64, i64], [i64],
      brepVkAlgCycloBracketFrameSpec, false⟩
  , ⟨"brep_vkalg_cyclotomic_cos_minpoly", [i64, i64, i64, i64], [i64],
      brepVkAlgCyclotomicCosMinpolySpec, false⟩
  ]

end LeanQbe.T.Examples.BRep.Spec
