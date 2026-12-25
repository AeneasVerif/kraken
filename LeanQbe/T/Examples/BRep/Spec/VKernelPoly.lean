/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.Bsp3D
public import LeanQbe.T.Examples.BRep.Ref.MinkowskiProd
public import LeanQbe.T.Examples.BRep.Ref.PolyBoolTotal
public import LeanQbe.T.Examples.BRep.Ref.VKernelPoly

/-!
# Arch-Free `Spec.XFree` Separation-Logic Contracts for Stage V1a Canonical Polyhedral VKernel
  (`BRep/Spec/VKernelPoly.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `48` pure-GPR dual-arch
(`Amd64` + `Arm64`) functions (`20` public API exports + `28` internal helpers) in
`BRep/Src/VKernelPoly.lean`:
* Exact pure-GPR 64-bit / 128-bit arithmetic (`gcd_u64`, `umul64_hi`, `mul128_hi`,
  `mul_u64_i64_hi`, `hom_pt_eq`, `orient2d`, `proj_uv`, `pair_twins`).
* Canonical arena-backed `VkPolyShell` validator & direct verified converters (`check_shell_wf`,
  `from_profile_prod`, `to_xform_in`, `from_xform_out`).
* Exact Eberly multi-hole bridging & ear-clipping triangulator (`find_eberly_bridge`,
  `bridge_and_earclip_face`).
* Exact Green-Gauss `6 * Vol`, symbolic `(+∞, +∞², +∞³)`, face-side perturbation, & polyhedral
  BSP builder (`shell_signed_vol6`, `bsp_eval_inf`, `bsp_eval_face_side`, `face_side_mask`,
  `bsp_build_nonconvex`, `shell_to_bsp`).
* Exact 3×3 Cramer convex half-space materializer (`cramer_triple`, `check_pt_in_hspaces`,
  `reduce_cramer_vert`, `materialize_hspaces`).
* Direct `VkPolyShell -> StepExport v2` packer (`pack_step_export_v2`) & `PolyBoolTotal`
  reassembler (`decode_pbt_num`, `pbt_polys_to_shell`).

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` cross-`Spec` imports, `0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Range Predicates & Pure Flat-Word Decoders -/

/-- Exact signed 64-bit two's-complement range `[-2^63, 2^63)`. -/
@[expose] public def vkPolyInI64 (v : Int) : Prop :=
  -(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63

/-- Pure flat-word decoder for `VkPolyVertModel` at record index `i` (4 words/record). -/
@[expose] public def vkPolyDecVert (ws : List (BitVec 64)) (i : Nat) : VkPolyVertModel :=
  ⟨(ws.getD (4 * i) 0#64).toInt,
   (ws.getD (4 * i + 1) 0#64).toInt,
   (ws.getD (4 * i + 2) 0#64).toInt,
   (ws.getD (4 * i + 3) 0#64).toInt⟩

/-- Pure flat-word decoder for `VkPolySurfModel` at record index `i` (8 words/record). -/
@[expose] public def vkPolyDecSurf (ws : List (BitVec 64)) (i : Nat) : VkPolySurfModel :=
  ⟨(ws.getD (8 * i) 0#64).toNat,
   (ws.getD (8 * i + 1) 0#64).toInt,
   (ws.getD (8 * i + 2) 0#64).toInt,
   (ws.getD (8 * i + 3) 0#64).toInt,
   (ws.getD (8 * i + 4) 0#64).toInt,
   (ws.getD (8 * i + 5) 0#64).toInt,
   (ws.getD (8 * i + 6) 0#64).toNat,
   (ws.getD (8 * i + 7) 0#64).toNat⟩

/-- Pure flat-word decoder for `VkPolyFaceModel` at record index `i` (4 words/record). -/
@[expose] public def vkPolyDecFace (ws : List (BitVec 64)) (i : Nat) : VkPolyFaceModel :=
  ⟨(ws.getD (4 * i) 0#64).toNat,
   (ws.getD (4 * i + 1) 0#64).toNat,
   (ws.getD (4 * i + 2) 0#64).toNat,
   (ws.getD (4 * i + 3) 0#64).toNat⟩

/-- Pure flat-word decoder for `VkPolyLoopModel` at record index `i` (4 words/record). -/
@[expose] public def vkPolyDecLoop (ws : List (BitVec 64)) (i : Nat) : VkPolyLoopModel :=
  ⟨(ws.getD (4 * i) 0#64).toNat,
   (ws.getD (4 * i + 1) 0#64).toNat,
   (ws.getD (4 * i + 2) 0#64).toNat,
   (ws.getD (4 * i + 3) 0#64).toNat⟩

/-- Pure flat-word decoder for `VkPolyHeModel` at record index `i` (6 words/record). -/
@[expose] public def vkPolyDecHe (ws : List (BitVec 64)) (i : Nat) : VkPolyHeModel :=
  ⟨(ws.getD (6 * i) 0#64).toNat,
   (ws.getD (6 * i + 1) 0#64).toNat,
   (ws.getD (6 * i + 2) 0#64).toNat,
   (ws.getD (6 * i + 3) 0#64).toNat,
   (ws.getD (6 * i + 4) 0#64).toNat,
   (ws.getD (6 * i + 5) 0#64).toNat⟩

/-- Pure flat-word decoder for `VkPolyShellHdrModel` (8 words). -/
@[expose] public def vkPolyDecHdr (ws : List (BitVec 64)) : VkPolyShellHdrModel :=
  ⟨(ws.getD 0 0#64).toNat,
   (ws.getD 1 0#64).toNat,
   (ws.getD 2 0#64).toNat,
   (ws.getD 3 0#64).toNat,
   (ws.getD 4 0#64).toNat,
   (ws.getD 5 0#64).toInt,
   (ws.getD 6 0#64).toNat,
   (ws.getD 7 0#64).toNat⟩

/-- Pure flat-word decoder for `Bsp3DNodeModel` at record index `i` (8 words/record). -/
@[expose] public def vkPolyDecBspNode (ws : List (BitVec 64)) (i : Nat) : Bsp3DNodeModel :=
  ⟨(ws.getD (8 * i) 0#64).toInt,
   (ws.getD (8 * i + 1) 0#64).toInt,
   (ws.getD (8 * i + 2) 0#64).toInt,
   (ws.getD (8 * i + 3) 0#64).toInt,
   (ws.getD (8 * i + 4) 0#64).toNat,
   (ws.getD (8 * i + 5) 0#64).toNat,
   (ws.getD (8 * i + 6) 0#64).toNat,
   (ws.getD (8 * i + 7) 0#64).toNat⟩

/-- Pure flat-word decoder for `VkPolyTri2Model` at record index `i` (3 words/record). -/
@[expose] public def vkPolyDecTri2 (ws : List (BitVec 64)) (i : Nat) : VkPolyTri2Model :=
  ⟨(ws.getD (3 * i) 0#64).toNat,
   (ws.getD (3 * i + 1) 0#64).toNat,
   (ws.getD (3 * i + 2) 0#64).toNat⟩

/-- Decode a full `VkPolyShellModel` from flat header + 5 flat word arrays. -/
@[expose] public def vkPolyDecShell (hWs vWs sWs fWs lWs heWs : List (BitVec 64)) :
    VkPolyShellModel :=
  let hdr := vkPolyDecHdr hWs
  { hdr := hdr
    verts := (List.range hdr.nVerts).map (vkPolyDecVert vWs)
    surfs := (List.range hdr.nSurfs).map (vkPolyDecSurf sWs)
    faces := (List.range hdr.nFaces).map (vkPolyDecFace fWs)
    loops := (List.range hdr.nLoops).map (vkPolyDecLoop lWs)
    hes := (List.range hdr.nHes).map (vkPolyDecHe heWs) }

/-! ## 2. Read-Only & Owned Separation-Logic Heap Predicates -/

/-- Owned writable `n`-word 64-bit buffer at `p`. -/
@[expose] public def VkPolyWordsBuf (p : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = n ∧ array64 p ws m

/-- Read-only 32-byte `VkPolyVert` at `p`. -/
@[expose] public def VkPolyVertRoAt (p : BitVec 64) (v : VkPolyVertModel) (m : Mem 64) : Prop :=
  vkPolyInI64 v.x ∧ vkPolyInI64 v.y ∧ vkPolyInI64 v.z ∧ vkPolyInI64 v.w ∧
  loadVal m i64 p = some (BitVec.ofInt 64 v.x) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 v.y) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 v.z) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 v.w)

/-- Owned 32-byte `VkPolyVert` at `p`. -/
@[expose] public def VkPolyVertAt (p : BitVec 64) (v : VkPolyVertModel) : Mem 64 → Prop :=
  fun m =>
    vkPolyInI64 v.x ∧ vkPolyInI64 v.y ∧ vkPolyInI64 v.z ∧ vkPolyInI64 v.w ∧
    array64 p
      [ BitVec.ofInt 64 v.x, BitVec.ofInt 64 v.y
      , BitVec.ofInt 64 v.z, BitVec.ofInt 64 v.w ] m

/-- Read-only 64-byte `VkPolySurf` at `p`. -/
@[expose] public def VkPolySurfRoAt (p : BitVec 64) (s : VkPolySurfModel) (m : Mem 64) : Prop :=
  s.kind < 2 ^ 64 ∧ vkPolyInI64 s.p0 ∧ vkPolyInI64 s.p1 ∧ vkPolyInI64 s.p2 ∧
  vkPolyInI64 s.p3 ∧ vkPolyInI64 s.orient ∧ s.tag0 < 2 ^ 64 ∧ s.tag1 < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 s.kind) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 s.p0) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 s.p1) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 s.p2) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 s.p3) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 s.orient) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 s.tag0) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 s.tag1)

/-- Read-only 32-byte `VkPolyFace` at `p`. -/
@[expose] public def VkPolyFaceRoAt (p : BitVec 64) (f : VkPolyFaceModel) (m : Mem 64) : Prop :=
  f.surfId < 2 ^ 64 ∧ f.firstLoop < 2 ^ 64 ∧ f.nLoops < 2 ^ 64 ∧ f.topoTag < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 f.surfId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 f.firstLoop) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 f.nLoops) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 f.topoTag)

/-- Read-only 32-byte `VkPolyLoop` at `p`. -/
@[expose] public def VkPolyLoopRoAt (p : BitVec 64) (l : VkPolyLoopModel) (m : Mem 64) : Prop :=
  l.faceId < 2 ^ 64 ∧ l.firstHe < 2 ^ 64 ∧ l.nHes < 2 ^ 64 ∧ l.isHole < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 l.faceId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 l.firstHe) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 l.nHes) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 l.isHole)

/-- Read-only 48-byte `VkPolyHe` at `p`. -/
@[expose] public def VkPolyHeRoAt (p : BitVec 64) (h : VkPolyHeModel) (m : Mem 64) : Prop :=
  h.v0 < 2 ^ 64 ∧ h.v1 < 2 ^ 64 ∧ h.twin < 2 ^ 64 ∧
  h.next < 2 ^ 64 ∧ h.prev < 2 ^ 64 ∧ h.loopId < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 h.v0) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 h.v1) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 h.twin) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 h.next) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 h.prev) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 h.loopId)

/-- Read-only 64-byte `VkPolyShellHdr` at `p`. -/
@[expose] public def VkPolyShellHdrRoAt (p : BitVec 64) (h : VkPolyShellHdrModel)
    (m : Mem 64) : Prop :=
  h.nVerts < 2 ^ 64 ∧ h.nSurfs < 2 ^ 64 ∧ h.nFaces < 2 ^ 64 ∧
  h.nLoops < 2 ^ 64 ∧ h.nHes < 2 ^ 64 ∧ vkPolyInI64 h.scaleDen ∧
  h.nShells < 2 ^ 64 ∧ h.flags < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 h.nVerts) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 h.nSurfs) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 h.nFaces) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 h.nLoops) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 h.nHes) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 h.scaleDen) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 h.nShells) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 h.flags)

/-- Capacities record for a `VkPolyShellBufs` descriptor. -/
public structure VkPolyCaps where
  vCap  : Nat
  sCap  : Nat
  fCap  : Nat
  lCap  : Nat
  heCap : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Read-only complete `VkPolyShell` (`hdr` + `bufs` + all 5 backing arrays). -/
@[expose] public def VkPolyShellRoAt (hdrPtr bufsPtr : BitVec 64) (sh : VkPolyShellModel)
    (caps : VkPolyCaps) (m : Mem 64) : Prop :=
  ∃ (vPtr sPtr fPtr lPtr hPtr : BitVec 64),
    VkPolyShellHdrRoAt hdrPtr sh.hdr m ∧
    caps.vCap < 2 ^ 64 ∧ caps.sCap < 2 ^ 64 ∧ caps.fCap < 2 ^ 64 ∧
    caps.lCap < 2 ^ 64 ∧ caps.heCap < 2 ^ 64 ∧
    loadVal m i64 bufsPtr = some vPtr ∧
    loadVal m i64 (bufsPtr + 8#64) = some (BitVec.ofNat 64 caps.vCap) ∧
    loadVal m i64 (bufsPtr + 16#64) = some sPtr ∧
    loadVal m i64 (bufsPtr + 24#64) = some (BitVec.ofNat 64 caps.sCap) ∧
    loadVal m i64 (bufsPtr + 32#64) = some fPtr ∧
    loadVal m i64 (bufsPtr + 40#64) = some (BitVec.ofNat 64 caps.fCap) ∧
    loadVal m i64 (bufsPtr + 48#64) = some lPtr ∧
    loadVal m i64 (bufsPtr + 56#64) = some (BitVec.ofNat 64 caps.lCap) ∧
    loadVal m i64 (bufsPtr + 64#64) = some hPtr ∧
    loadVal m i64 (bufsPtr + 72#64) = some (BitVec.ofNat 64 caps.heCap) ∧
    sh.verts.length = sh.hdr.nVerts ∧ sh.surfs.length = sh.hdr.nSurfs ∧
    sh.faces.length = sh.hdr.nFaces ∧ sh.loops.length = sh.hdr.nLoops ∧
    sh.hes.length = sh.hdr.nHes ∧
    (∀ (i : Nat) (hi : i < sh.verts.length),
      VkPolyVertRoAt (vPtr + BitVec.ofNat 64 (32 * i)) (sh.verts[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sh.surfs.length),
      VkPolySurfRoAt (sPtr + BitVec.ofNat 64 (64 * i)) (sh.surfs[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sh.faces.length),
      VkPolyFaceRoAt (fPtr + BitVec.ofNat 64 (32 * i)) (sh.faces[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sh.loops.length),
      VkPolyLoopRoAt (lPtr + BitVec.ofNat 64 (32 * i)) (sh.loops[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sh.hes.length),
      VkPolyHeRoAt (hPtr + BitVec.ofNat 64 (48 * i)) (sh.hes[i]'hi) m)

/-- Owned writable `VkPolyShellBufs` arena (flat `array64` backing arrays + pointer table). -/
@[expose] public def VkPolyShellOutAt (bufsPtr hdrPtr : BitVec 64) (caps : VkPolyCaps)
    (sh : VkPolyShellModel) : Mem 64 → Prop :=
  fun m =>
    ∃ (vPtr sPtr fPtr lPtr hPtr : BitVec 64)
      (hWs vWs sWs fWs lWs heWs : List (BitVec 64)),
      caps.vCap < 2 ^ 56 ∧ caps.sCap < 2 ^ 56 ∧ caps.fCap < 2 ^ 56 ∧
      caps.lCap < 2 ^ 56 ∧ caps.heCap < 2 ^ 56 ∧
      hWs.length = 8 ∧ vWs.length = 4 * caps.vCap ∧ sWs.length = 8 * caps.sCap ∧
      fWs.length = 4 * caps.fCap ∧ lWs.length = 4 * caps.lCap ∧ heWs.length = 6 * caps.heCap ∧
      sh = vkPolyDecShell hWs vWs sWs fWs lWs heWs ∧
      (array64 bufsPtr
        [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
        , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
        , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
       array64 hdrPtr hWs ⋆ array64 vPtr vWs ⋆ array64 sPtr sWs ⋆
       array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs) m

/-- Owned writable uninitialized `VkPolyShellBufs` + `VkPolyShellHdr` arena. -/
@[expose] public def VkPolyShellOutSlots (bufsPtr hdrPtr : BitVec 64) (caps : VkPolyCaps) :
    Mem 64 → Prop :=
  fun m => ∃ sh, VkPolyShellOutAt bufsPtr hdrPtr caps sh m

/-- Owned 16-byte `VkPolyI128` slot at `p`. -/
@[expose] public def VkPolyI128At (p : BitVec 64) (x : VkPolyI128Model) : Mem 64 → Prop :=
  fun m =>
    x.Wf ∧ array64 p [BitVec.ofNat 64 x.lo, BitVec.ofInt 64 x.hi] m

/-- Read-only 16-byte `VkPolyPt2` array (stride `16`). -/
@[expose] public def VkPolyPt2RoArrayAt (base : BitVec 64) (pts : List VkPolyPt2Model)
    (m : Mem 64) : Prop :=
  pts.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < pts.length),
    vkPolyInI64 (pts[i]'hi).u ∧ vkPolyInI64 (pts[i]'hi).v ∧
    loadVal m i64 (base + BitVec.ofNat 64 (16 * i)) = some (BitVec.ofInt 64 (pts[i]'hi).u) ∧
    loadVal m i64 (base + BitVec.ofNat 64 (16 * i) + 8#64) = some (BitVec.ofInt 64 (pts[i]'hi).v)

/-- Read-only 16-byte `VkPolyLoop2` array (stride `16`). -/
@[expose] public def VkPolyLoop2RoArrayAt (base : BitVec 64) (lps : List VkPolyLoop2Model)
    (m : Mem 64) : Prop :=
  lps.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < lps.length),
    (lps[i]'hi).start < 2 ^ 64 ∧ (lps[i]'hi).count < 2 ^ 64 ∧
    loadVal m i64 (base + BitVec.ofNat 64 (16 * i)) = some (BitVec.ofNat 64 (lps[i]'hi).start) ∧
    loadVal m i64 (base + BitVec.ofNat 64 (16 * i) + 8#64) =
      some (BitVec.ofNat 64 (lps[i]'hi).count)

/-- Read-only `u64` array at `base` (stride `8`). -/
@[expose] public def VkPolyU64RoArrayAt (base : BitVec 64) (xs : List Nat) (m : Mem 64) : Prop :=
  xs.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < xs.length),
    xs[i]'hi < 2 ^ 64 ∧
    loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some (BitVec.ofNat 64 (xs[i]'hi))

/-- Owned `VkPolyEarOut` arena (descriptor + `ring`, `hole_order`, `hole_rm`, `tris`). -/
@[expose] public def VkPolyEarOutAt (p : BitVec 64) (rCap hCap tCap : Nat)
    (tris : List VkPolyTri2Model) (totalArea2 : Int) : Mem 64 → Prop :=
  fun m =>
    ∃ (rPtr hoPtr hrPtr tPtr : BitVec 64)
      (rWs hoWs hrWs tWs : List (BitVec 64)) (pad : Nat),
      rCap < 2 ^ 56 ∧ hCap < 2 ^ 56 ∧ tCap < 2 ^ 56 ∧
      tris.length ≤ tCap ∧ vkPolyInI64 totalArea2 ∧ pad < 2 ^ 64 ∧
      rWs.length = rCap ∧ hoWs.length = hCap ∧ hrWs.length = hCap ∧ tWs.length = 3 * tCap ∧
      tris = (List.range tris.length).map (vkPolyDecTri2 tWs) ∧
      (array64 p
        [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
        , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 tris.length
        , BitVec.ofInt 64 totalArea2, BitVec.ofNat 64 pad ] ⋆
       array64 rPtr rWs ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆ array64 tPtr tWs) m

/-- Owned writable uninitialized `VkPolyEarOut` arena. -/
@[expose] public def VkPolyEarOutSlots (p : BitVec 64) (rCap hCap tCap : Nat) : Mem 64 → Prop :=
  fun m => ∃ tris a2, VkPolyEarOutAt p rCap hCap tCap tris a2 m

/-- Read-only 64-byte `VkBsp3DNode` array (stride `64`). -/
@[expose] public def VkPolyBspNodeRoArrayAt (base : BitVec 64) (nodes : List Bsp3DNodeModel)
    (m : Mem 64) : Prop :=
  nodes.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < nodes.length),
    let nd := nodes[i]'hi
    let a := base + BitVec.ofNat 64 (64 * i)
    vkPolyInI64 nd.a ∧ vkPolyInI64 nd.b ∧ vkPolyInI64 nd.c ∧ vkPolyInI64 nd.d ∧
    nd.isLeaf < 2 ^ 64 ∧ nd.solid < 2 ^ 64 ∧ nd.childNeg < 2 ^ 64 ∧ nd.childPos < 2 ^ 64 ∧
    loadVal m i64 a = some (BitVec.ofInt 64 nd.a) ∧
    loadVal m i64 (a + 8#64) = some (BitVec.ofInt 64 nd.b) ∧
    loadVal m i64 (a + 16#64) = some (BitVec.ofInt 64 nd.c) ∧
    loadVal m i64 (a + 24#64) = some (BitVec.ofInt 64 nd.d) ∧
    loadVal m i64 (a + 32#64) = some (BitVec.ofNat 64 nd.isLeaf) ∧
    loadVal m i64 (a + 40#64) = some (BitVec.ofNat 64 nd.solid) ∧
    loadVal m i64 (a + 48#64) = some (BitVec.ofNat 64 nd.childNeg) ∧
    loadVal m i64 (a + 56#64) = some (BitVec.ofNat 64 nd.childPos)

/-- Read-only 64-byte `VkPolyFaceSideQuery` at `p`. -/
@[expose] public def VkPolyFaceSideQueryRoAt (p : BitVec 64) (q : VkPolyFaceSideQueryModel)
    (m : Mem 64) : Prop :=
  vkPolyInI64 q.px ∧ vkPolyInI64 q.py ∧ vkPolyInI64 q.pz ∧ vkPolyInI64 q.w ∧
  vkPolyInI64 q.nx ∧ vkPolyInI64 q.ny ∧ vkPolyInI64 q.nz ∧ vkPolyInI64 q.dirS ∧
  loadVal m i64 p = some (BitVec.ofInt 64 q.px) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 q.py) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 q.pz) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 q.w) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 q.nx) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 q.ny) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 q.nz) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 q.dirS)

/-- Owned writable `VkBsp3DBuf` + flat `array64` node backing buffer. -/
@[expose] public def VkPolyBspBufAt (bufPtr : BitVec 64) (cap : Nat)
    (nodes : List Bsp3DNodeModel) : Mem 64 → Prop :=
  fun m =>
    ∃ (nPtr : BitVec 64) (nWs : List (BitVec 64)) (pad : Nat),
      cap < 2 ^ 56 ∧ nodes.length ≤ cap ∧ pad < 2 ^ 64 ∧ nWs.length = 8 * cap ∧
      nodes = (List.range nodes.length).map (vkPolyDecBspNode nWs) ∧
      (array64 bufPtr
        [ nPtr, BitVec.ofNat 64 cap, BitVec.ofNat 64 nodes.length, BitVec.ofNat 64 pad ] ⋆
       array64 nPtr nWs) m

/-- Owned writable `VkPolyBspWork` scratch arena (`176 B` header + backing pools). -/
@[expose] public def VkPolyBspWorkSlots (p : BitVec 64)
    (pCap sCap epCap elCap rCap hCap tCap : Nat) :
    Mem 64 → Prop :=
  fun m =>
    ∃ (fp sn ss sl ep el ev eo : BitVec 64) (tmpWs : List (BitVec 64)),
      pCap < 2 ^ 56 ∧ sCap < 2 ^ 56 ∧ epCap < 2 ^ 56 ∧ elCap < 2 ^ 56 ∧
      tmpWs.length = 10 ∧
      (array64 p
        ([ fp, BitVec.ofNat 64 pCap, sn, ss, sl, BitVec.ofNat 64 sCap
         , ep, el, ev, eo, BitVec.ofNat 64 epCap, BitVec.ofNat 64 elCap ] ++ tmpWs) ⋆
       VkPolyWordsBuf fp pCap ⋆ VkPolyWordsBuf sn sCap ⋆
       VkPolyWordsBuf ss sCap ⋆ VkPolyWordsBuf sl sCap ⋆
       VkPolyWordsBuf ep (2 * epCap) ⋆ VkPolyWordsBuf el (2 * elCap) ⋆
       VkPolyWordsBuf ev epCap ⋆ VkPolyEarOutSlots eo rCap hCap tCap) m

/-- Read-only 32-byte `VkMinkPlane` (`Plane3D`) array (stride `32`). -/
@[expose] public def VkPolyPlaneRoArrayAt (base : BitVec 64) (planes : List Plane3D)
    (m : Mem 64) : Prop :=
  planes.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < planes.length),
    let pl := planes[i]'hi
    let a := base + BitVec.ofNat 64 (32 * i)
    vkPolyInI64 pl.a ∧ vkPolyInI64 pl.b ∧ vkPolyInI64 pl.c ∧ vkPolyInI64 pl.d ∧
    loadVal m i64 a = some (BitVec.ofInt 64 pl.a) ∧
    loadVal m i64 (a + 8#64) = some (BitVec.ofInt 64 pl.b) ∧
    loadVal m i64 (a + 16#64) = some (BitVec.ofInt 64 pl.c) ∧
    loadVal m i64 (a + 24#64) = some (BitVec.ofInt 64 pl.d)

/-- Read-only 64-byte `VkPolyCramerPt` at `p`. -/
@[expose] public def VkPolyCramerPtRoAt (p : BitVec 64) (pt : HomPt3) (m : Mem 64) : Prop :=
  ∃ (nx ny nz : VkPolyI128Model) (pad : Nat),
    nx.Wf ∧ ny.Wf ∧ nz.Wf ∧ vkPolyInI64 pt.w ∧ pad < 2 ^ 64 ∧
    nx.val = pt.x ∧ ny.val = pt.y ∧ nz.val = pt.z ∧
    loadVal m i64 p = some (BitVec.ofNat 64 nx.lo) ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 nx.hi) ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 ny.lo) ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 ny.hi) ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 nz.lo) ∧
    loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 nz.hi) ∧
    loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 pt.w) ∧
    loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 pad)

/-- Owned 64-byte `VkPolyCramerPt` at `p`. -/
@[expose] public def VkPolyCramerPtAt (p : BitVec 64) (pt : HomPt3) : Mem 64 → Prop :=
  fun m =>
    ∃ (nx ny nz : VkPolyI128Model) (pad : Nat),
      nx.Wf ∧ ny.Wf ∧ nz.Wf ∧ vkPolyInI64 pt.w ∧ pad < 2 ^ 64 ∧
      nx.val = pt.x ∧ ny.val = pt.y ∧ nz.val = pt.z ∧
      array64 p
        [ BitVec.ofNat 64 nx.lo, BitVec.ofInt 64 nx.hi
        , BitVec.ofNat 64 ny.lo, BitVec.ofInt 64 ny.hi
        , BitVec.ofNat 64 nz.lo, BitVec.ofInt 64 nz.hi
        , BitVec.ofInt 64 pt.w, BitVec.ofNat 64 pad ] m

/-- Owned writable `VkPolyMatWork` scratch arena (`128 B` header + `face_verts` + `aux_buf`). -/
@[expose] public def VkPolyMatWorkSlots (p : BitVec 64) (fvCap auxCap : Nat) : Mem 64 → Prop :=
  fun m =>
    ∃ (fvPtr auxPtr : BitVec 64) (tmpWs : List (BitVec 64)),
      fvCap < 2 ^ 56 ∧ auxCap < 2 ^ 56 ∧ tmpWs.length = 12 ∧
      (array64 p ([fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ++ tmpWs) ⋆
       VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap) m

/-- Read-only `ProfileProd` extrude output bundle for `brep_vk_from_profile_prod`. -/
@[expose] public def VkPolyProfBundleRoAt (inpPtr pbufsPtr pcntPtr : BitVec 64)
    (loops : List VkPolyProfLoopModel) (mSegs : Nat)
    (verts : List VkPolyVertModel) (surfs : List VkPolyProfSurfModel)
    (faces : List VkPolyProfFaceModel) (hes : List VkPolyProfHeModel)
    (cnts : VkPolyProfCountsModel) (m : Mem 64) : Prop :=
  ∃ (lpPtr sgPtr vPtr sPtr fPtr hPtr : BitVec 64) (vc sc fc hc : Nat),
    loops.length < 2 ^ 58 ∧ mSegs < 2 ^ 58 ∧
    verts.length < 2 ^ 58 ∧ surfs.length < 2 ^ 58 ∧
    faces.length < 2 ^ 58 ∧ hes.length < 2 ^ 58 ∧
    vc < 2 ^ 64 ∧ sc < 2 ^ 64 ∧ fc < 2 ^ 64 ∧ hc < 2 ^ 64 ∧
    cnts.nVerts < 2 ^ 64 ∧ cnts.nSurfs < 2 ^ 64 ∧ cnts.nFaces < 2 ^ 64 ∧ cnts.nHes < 2 ^ 64 ∧
    loadVal m i64 inpPtr = some lpPtr ∧
    loadVal m i64 (inpPtr + 8#64) = some (BitVec.ofNat 64 loops.length) ∧
    loadVal m i64 (inpPtr + 16#64) = some sgPtr ∧
    loadVal m i64 (inpPtr + 24#64) = some (BitVec.ofNat 64 mSegs) ∧
    loadVal m i64 pbufsPtr = some vPtr ∧
    loadVal m i64 (pbufsPtr + 8#64) = some (BitVec.ofNat 64 vc) ∧
    loadVal m i64 (pbufsPtr + 16#64) = some sPtr ∧
    loadVal m i64 (pbufsPtr + 24#64) = some (BitVec.ofNat 64 sc) ∧
    loadVal m i64 (pbufsPtr + 32#64) = some fPtr ∧
    loadVal m i64 (pbufsPtr + 40#64) = some (BitVec.ofNat 64 fc) ∧
    loadVal m i64 (pbufsPtr + 48#64) = some hPtr ∧
    loadVal m i64 (pbufsPtr + 56#64) = some (BitVec.ofNat 64 hc) ∧
    loadVal m i64 pcntPtr = some (BitVec.ofNat 64 cnts.nVerts) ∧
    loadVal m i64 (pcntPtr + 8#64) = some (BitVec.ofNat 64 cnts.nSurfs) ∧
    loadVal m i64 (pcntPtr + 16#64) = some (BitVec.ofNat 64 cnts.nFaces) ∧
    loadVal m i64 (pcntPtr + 24#64) = some (BitVec.ofNat 64 cnts.nHes) ∧
    (∀ (i : Nat) (hi : i < loops.length),
      let lp := loops[i]'hi
      let a := lpPtr + BitVec.ofNat 64 (32 * i)
      lp.segStart < 2 ^ 64 ∧ lp.segCount < 2 ^ 64 ∧ lp.isHole < 2 ^ 64 ∧ lp.loopId < 2 ^ 64 ∧
      loadVal m i64 a = some (BitVec.ofNat 64 lp.segStart) ∧
      loadVal m i64 (a + 8#64) = some (BitVec.ofNat 64 lp.segCount) ∧
      loadVal m i64 (a + 16#64) = some (BitVec.ofNat 64 lp.isHole) ∧
      loadVal m i64 (a + 24#64) = some (BitVec.ofNat 64 lp.loopId)) ∧
    (∀ (i : Nat) (hi : i < verts.length),
      VkPolyVertRoAt (vPtr + BitVec.ofNat 64 (32 * i)) (verts[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < surfs.length),
      let sf := surfs[i]'hi
      let a := sPtr + BitVec.ofNat 64 (64 * i)
      sf.kind < 2 ^ 64 ∧ vkPolyInI64 sf.p0 ∧ vkPolyInI64 sf.p1 ∧ vkPolyInI64 sf.p2 ∧
      vkPolyInI64 sf.p3 ∧ vkPolyInI64 sf.orient ∧ sf.tag0 < 2 ^ 64 ∧ sf.tag1 < 2 ^ 64 ∧
      loadVal m i64 a = some (BitVec.ofNat 64 sf.kind) ∧
      loadVal m i64 (a + 8#64) = some (BitVec.ofInt 64 sf.p0) ∧
      loadVal m i64 (a + 16#64) = some (BitVec.ofInt 64 sf.p1) ∧
      loadVal m i64 (a + 24#64) = some (BitVec.ofInt 64 sf.p2) ∧
      loadVal m i64 (a + 32#64) = some (BitVec.ofInt 64 sf.p3) ∧
      loadVal m i64 (a + 40#64) = some (BitVec.ofInt 64 sf.orient) ∧
      loadVal m i64 (a + 48#64) = some (BitVec.ofNat 64 sf.tag0) ∧
      loadVal m i64 (a + 56#64) = some (BitVec.ofNat 64 sf.tag1)) ∧
    (∀ (i : Nat) (hi : i < faces.length),
      let fc := faces[i]'hi
      let a := fPtr + BitVec.ofNat 64 (32 * i)
      fc.surfId < 2 ^ 64 ∧ fc.firstHe < 2 ^ 64 ∧ fc.nLoops < 2 ^ 64 ∧ fc.originTag < 2 ^ 64 ∧
      loadVal m i64 a = some (BitVec.ofNat 64 fc.surfId) ∧
      loadVal m i64 (a + 8#64) = some (BitVec.ofNat 64 fc.firstHe) ∧
      loadVal m i64 (a + 16#64) = some (BitVec.ofNat 64 fc.nLoops) ∧
      loadVal m i64 (a + 24#64) = some (BitVec.ofNat 64 fc.originTag)) ∧
    (∀ (i : Nat) (hi : i < hes.length),
      let he := hes[i]'hi
      let a := hPtr + BitVec.ofNat 64 (64 * i)
      he.v0 < 2 ^ 64 ∧ he.v1 < 2 ^ 64 ∧ he.twin < 2 ^ 64 ∧ he.next < 2 ^ 64 ∧
      he.prev < 2 ^ 64 ∧ he.face < 2 ^ 64 ∧ he.loop < 2 ^ 58 ∧ he.flags < 2 ^ 64 ∧
      loadVal m i64 a = some (BitVec.ofNat 64 he.v0) ∧
      loadVal m i64 (a + 8#64) = some (BitVec.ofNat 64 he.v1) ∧
      loadVal m i64 (a + 16#64) = some (BitVec.ofNat 64 he.twin) ∧
      loadVal m i64 (a + 24#64) = some (BitVec.ofNat 64 he.next) ∧
      loadVal m i64 (a + 32#64) = some (BitVec.ofNat 64 he.prev) ∧
      loadVal m i64 (a + 40#64) = some (BitVec.ofNat 64 he.face) ∧
      loadVal m i64 (a + 48#64) = some (BitVec.ofNat 64 he.loop) ∧
      loadVal m i64 (a + 56#64) = some (BitVec.ofNat 64 he.flags))

/-- Owned writable `VkPolyXformPackBufs` + `VkXformShellIn` slots. -/
@[expose] public def VkPolyXformPackSlots (xbufsPtr xinPtr : BitVec 64)
    (vCap pCap hCap : Nat) : Mem 64 → Prop :=
  fun m =>
    ∃ (vPtr pPtr hPtr : BitVec 64),
      vCap < 2 ^ 56 ∧ pCap < 2 ^ 56 ∧ hCap < 2 ^ 56 ∧
      (array64 xbufsPtr
        [ vPtr, BitVec.ofNat 64 vCap, pPtr, BitVec.ofNat 64 pCap
        , hPtr, BitVec.ofNat 64 hCap ] ⋆
       VkPolyWordsBuf xinPtr 8 ⋆
       VkPolyWordsBuf vPtr (4 * vCap) ⋆
       VkPolyWordsBuf pPtr (8 * pCap) ⋆
       VkPolyWordsBuf hPtr (8 * hCap)) m

/-- Read-only `VkXformShellOut` bundle for `brep_vk_from_xform_out`. -/
@[expose] public def VkPolyXformOutRoAt (xoutPtr : BitVec 64) (nv nf nh : Nat)
    (m : Mem 64) : Prop :=
  ∃ (vPtr pPtr hPtr : BitVec 64) (cv cf ch ne pad : Nat) (ds : Int),
    nv < 2 ^ 56 ∧ nf < 2 ^ 56 ∧ nh < 2 ^ 56 ∧
    cv < 2 ^ 64 ∧ cf < 2 ^ 64 ∧ ch < 2 ^ 64 ∧ ne < 2 ^ 64 ∧ pad < 2 ^ 64 ∧ vkPolyInI64 ds ∧
    loadVal m i64 xoutPtr = some vPtr ∧
    loadVal m i64 (xoutPtr + 8#64) = some (BitVec.ofNat 64 cv) ∧
    loadVal m i64 (xoutPtr + 16#64) = some (BitVec.ofNat 64 nv) ∧
    loadVal m i64 (xoutPtr + 24#64) = some pPtr ∧
    loadVal m i64 (xoutPtr + 32#64) = some (BitVec.ofNat 64 cf) ∧
    loadVal m i64 (xoutPtr + 40#64) = some (BitVec.ofNat 64 nf) ∧
    loadVal m i64 (xoutPtr + 48#64) = some hPtr ∧
    loadVal m i64 (xoutPtr + 56#64) = some (BitVec.ofNat 64 ch) ∧
    loadVal m i64 (xoutPtr + 64#64) = some (BitVec.ofNat 64 nh) ∧
    (∀ i, i < 4 * nv → ∃ w, loadVal m i64 (vPtr + BitVec.ofNat 64 (8 * i)) = some w) ∧
    (∀ i, i < 8 * nf → ∃ w, loadVal m i64 (pPtr + BitVec.ofNat 64 (8 * i)) = some w) ∧
    (∀ i, i < 8 * nh → ∃ w, loadVal m i64 (hPtr + BitVec.ofNat 64 (8 * i)) = some w)

/-- Owned writable 64-byte `VkStepEdge` cell layout at `p`. -/
@[expose] public def VkPolyStepEdgeAt (p : BitVec 64) (e : VkPolyStepEdgeModel) : Mem 64 → Prop :=
  fun m =>
    e.geomEdgeId < 2 ^ 64 ∧ e.vStart < 2 ^ 32 ∧ e.vEnd < 2 ^ 32 ∧
    vkPolyInI64 e.dirXUm ∧ vkPolyInI64 e.dirYUm ∧ vkPolyInI64 e.dirZUm ∧
    e.lenUm < 2 ^ 64 ∧ e.curveKind < 2 ^ 32 ∧ e.flags < 2 ^ 32 ∧ e.pad < 2 ^ 64 ∧
    (cell (t := i64) p (BitVec.ofNat 64 e.geomEdgeId) ⋆
     cell (t := i32) (p + 8#64) (BitVec.ofNat 32 e.vStart) ⋆
     cell (t := i32) (p + 12#64) (BitVec.ofNat 32 e.vEnd) ⋆
     cell (t := i64) (p + 16#64) (BitVec.ofInt 64 e.dirXUm) ⋆
     cell (t := i64) (p + 24#64) (BitVec.ofInt 64 e.dirYUm) ⋆
     cell (t := i64) (p + 32#64) (BitVec.ofInt 64 e.dirZUm) ⋆
     cell (t := i64) (p + 40#64) (BitVec.ofNat 64 e.lenUm) ⋆
     cell (t := i32) (p + 48#64) (BitVec.ofNat 32 e.curveKind) ⋆
     cell (t := i32) (p + 52#64) (BitVec.ofNat 32 e.flags) ⋆
     cell (t := i64) (p + 56#64) (BitVec.ofNat 64 e.pad)) m

@[expose] public def VkPolyStepEdgeSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ e, VkPolyStepEdgeAt p e m

@[expose] public def VkPolyStepEdgeArrayAt (p : BitVec 64) :
    List VkPolyStepEdgeModel → Mem 64 → Prop
  | [] => emp
  | e :: rest => VkPolyStepEdgeAt p e ⋆ VkPolyStepEdgeArrayAt (p + 64#64) rest

@[expose] public def VkPolyStepEdgeSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkPolyStepEdgeSlot p ⋆ VkPolyStepEdgeSlots (p + 64#64) n

/-- Owned writable 128-byte `VkStepFace` cell layout at `p`. -/
@[expose] public def VkPolyStepFaceAt (p : BitVec 64) (f : VkPolyStepFaceModel) : Mem 64 → Prop :=
  fun m =>
    f.faceId < 2 ^ 32 ∧ f.sheetId < 2 ^ 32 ∧ f.surfKind < 2 ^ 32 ∧ f.orient < 2 ^ 32 ∧
    f.loopStart < 2 ^ 32 ∧ f.loopCnt < 2 ^ 32 ∧
    vkPolyInI64 f.origXUm ∧ vkPolyInI64 f.origYUm ∧ vkPolyInI64 f.origZUm ∧
    vkPolyInI64 f.axXUm ∧ vkPolyInI64 f.axYUm ∧ vkPolyInI64 f.axZUm ∧
    vkPolyInI64 f.refXUm ∧ vkPolyInI64 f.refYUm ∧ vkPolyInI64 f.refZUm ∧
    f.rMajorUm < 2 ^ 64 ∧ f.rMinorUm < 2 ^ 64 ∧ f.pad0 < 2 ^ 64 ∧ f.pad1 < 2 ^ 64 ∧
    (cell (t := i32) p (BitVec.ofNat 32 f.faceId) ⋆
     cell (t := i32) (p + 4#64) (BitVec.ofNat 32 f.sheetId) ⋆
     cell (t := i32) (p + 8#64) (BitVec.ofNat 32 f.surfKind) ⋆
     cell (t := i32) (p + 12#64) (BitVec.ofNat 32 f.orient) ⋆
     cell (t := i32) (p + 16#64) (BitVec.ofNat 32 f.loopStart) ⋆
     cell (t := i32) (p + 20#64) (BitVec.ofNat 32 f.loopCnt) ⋆
     cell (t := i64) (p + 24#64) (BitVec.ofInt 64 f.origXUm) ⋆
     cell (t := i64) (p + 32#64) (BitVec.ofInt 64 f.origYUm) ⋆
     cell (t := i64) (p + 40#64) (BitVec.ofInt 64 f.origZUm) ⋆
     cell (t := i64) (p + 48#64) (BitVec.ofInt 64 f.axXUm) ⋆
     cell (t := i64) (p + 56#64) (BitVec.ofInt 64 f.axYUm) ⋆
     cell (t := i64) (p + 64#64) (BitVec.ofInt 64 f.axZUm) ⋆
     cell (t := i64) (p + 72#64) (BitVec.ofInt 64 f.refXUm) ⋆
     cell (t := i64) (p + 80#64) (BitVec.ofInt 64 f.refYUm) ⋆
     cell (t := i64) (p + 88#64) (BitVec.ofInt 64 f.refZUm) ⋆
     cell (t := i64) (p + 96#64) (BitVec.ofNat 64 f.rMajorUm) ⋆
     cell (t := i64) (p + 104#64) (BitVec.ofNat 64 f.rMinorUm) ⋆
     cell (t := i64) (p + 112#64) (BitVec.ofNat 64 f.pad0) ⋆
     cell (t := i64) (p + 120#64) (BitVec.ofNat 64 f.pad1)) m

@[expose] public def VkPolyStepFaceSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ f, VkPolyStepFaceAt p f m

@[expose] public def VkPolyStepFaceArrayAt (p : BitVec 64) :
    List VkPolyStepFaceModel → Mem 64 → Prop
  | [] => emp
  | f :: rest => VkPolyStepFaceAt p f ⋆ VkPolyStepFaceArrayAt (p + 128#64) rest

@[expose] public def VkPolyStepFaceSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkPolyStepFaceSlot p ⋆ VkPolyStepFaceSlots (p + 128#64) n

/-- Owned writable `VkPolyStepPackBufs` + `VkStepDesc` arena (with exact `StepExport v2` layout). -/
@[expose] public def VkPolyStepPackSlots (sbufsPtr descPtr : BitVec 64)
    (vCap eCap hCap lCap fCap mCap : Nat) : Mem 64 → Prop :=
  fun m =>
    ∃ (vPtr ePtr hPtr lPtr fPtr mPtr : BitVec 64)
      (hWs lWs : List (BitVec 32)),
      vCap < 2 ^ 55 ∧ eCap < 2 ^ 55 ∧ hCap < 2 ^ 55 ∧
      lCap < 2 ^ 55 ∧ fCap < 2 ^ 55 ∧ mCap < 2 ^ 55 ∧
      hWs.length = 4 * hCap ∧ lWs.length = 4 * lCap ∧
      (array64 sbufsPtr
        [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
        , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
        , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
       VkPolyWordsBuf descPtr 12 ⋆
       VkPolyWordsBuf vPtr (4 * vCap) ⋆
       VkPolyStepEdgeSlots ePtr eCap ⋆
       array (t := i32) hPtr hWs ⋆
       array (t := i32) lPtr lWs ⋆
       VkPolyStepFaceSlots fPtr fCap ⋆
       VkPolyWordsBuf mPtr mCap) m

/-- Owned packed `StepExport v2` output state satisfying `VkPolyStepPackOk`. -/
@[expose] public def VkPolyStepPackOutAt (sbufsPtr descPtr : BitVec 64)
    (vCap eCap hCap lCap fCap mCap : Nat)
    (verts : List VkPolyStepVertModel) (edges : List VkPolyStepEdgeModel)
    (hes : List VkPolyStepHeModel) (loops : List VkPolyStepLoopModel)
    (faces : List VkPolyStepFaceModel) (nSheets flags : Nat) : Mem 64 → Prop :=
  fun m =>
    ∃ (vPtr ePtr hPtr lPtr fPtr mPtr : BitVec 64)
      (vWs : List (BitVec 64)) (hWs lWs : List (BitVec 32)),
      verts.length ≤ vCap ∧ edges.length ≤ eCap ∧ hes.length ≤ hCap ∧
      loops.length ≤ lCap ∧ faces.length ≤ fCap ∧
      vWs.length = 4 * vCap ∧ hWs.length = 4 * hCap ∧ lWs.length = 4 * lCap ∧
      verts = (List.range verts.length).map (fun i =>
        ⟨(vWs.getD (4 * i) 0#64).toNat, (vWs.getD (4 * i + 1) 0#64).toInt,
         (vWs.getD (4 * i + 2) 0#64).toInt, (vWs.getD (4 * i + 3) 0#64).toInt⟩) ∧
      hes = (List.range hes.length).map (fun i =>
        ⟨(hWs.getD (4 * i) 0#32).toNat, (hWs.getD (4 * i + 1) 0#32).toNat,
         (hWs.getD (4 * i + 2) 0#32).toNat, (hWs.getD (4 * i + 3) 0#32).toNat⟩) ∧
      loops = (List.range loops.length).map (fun i =>
        ⟨(lWs.getD (4 * i) 0#32).toNat, (lWs.getD (4 * i + 1) 0#32).toNat,
         (lWs.getD (4 * i + 2) 0#32).toNat, (lWs.getD (4 * i + 3) 0#32).toNat⟩) ∧
      (array64 sbufsPtr
        [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
        , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
        , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
       array64 descPtr
        [ vPtr, BitVec.ofNat 64 verts.length, ePtr, BitVec.ofNat 64 edges.length
        , hPtr, BitVec.ofNat 64 hes.length, lPtr, BitVec.ofNat 64 loops.length
        , fPtr, BitVec.ofNat 64 faces.length, BitVec.ofNat 64 nSheets
        , BitVec.ofNat 64 flags ] ⋆
       array64 vPtr vWs ⋆
       VkPolyStepEdgeArrayAt ePtr edges ⋆
       VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
       array (t := i32) hPtr hWs ⋆
       array (t := i32) lPtr lWs ⋆
       VkPolyStepFaceArrayAt fPtr faces ⋆
       VkPolyStepFaceSlots (fPtr + BitVec.ofNat 64 (128 * faces.length)) (fCap - faces.length) ⋆
       VkPolyWordsBuf mPtr mCap) m

/-- Read-only 32-byte `VkPbtNum` at `p`. -/
@[expose] public def VkPolyPbtNumRoAt (p : BitVec 64) (n : PbtNumModel) (m : Mem 64) : Prop :=
  n.off < 2 ^ 64 ∧ n.len < 2 ^ 64 ∧ n.neg < 2 ^ 64 ∧ n.pad < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 n.off) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 n.len) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 n.neg) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 n.pad)

/-- Read-only `VkPolyPbtIn` bundle for `brep_vk_pbt_polys_to_shell`. -/
@[expose] public def VkPolyPbtInRoAt (pinPtr : BitVec 64) (nPolys : Nat) (m : Mem 64) : Prop :=
  ∃ (lPtr vPtr plPtr poPtr : BitVec 64) (lLen nv npl : Nat),
    lLen < 2 ^ 56 ∧ nv < 2 ^ 56 ∧ npl < 2 ^ 56 ∧ nPolys < 2 ^ 56 ∧
    loadVal m i64 pinPtr = some lPtr ∧
    loadVal m i64 (pinPtr + 8#64) = some (BitVec.ofNat 64 lLen) ∧
    loadVal m i64 (pinPtr + 16#64) = some vPtr ∧
    loadVal m i64 (pinPtr + 24#64) = some (BitVec.ofNat 64 nv) ∧
    loadVal m i64 (pinPtr + 32#64) = some plPtr ∧
    loadVal m i64 (pinPtr + 40#64) = some (BitVec.ofNat 64 npl) ∧
    loadVal m i64 (pinPtr + 48#64) = some poPtr ∧
    loadVal m i64 (pinPtr + 56#64) = some (BitVec.ofNat 64 nPolys) ∧
    (∀ i, i < lLen → ∃ w, loadVal m i64 (lPtr + BitVec.ofNat 64 (8 * i)) = some w) ∧
    (∀ i, i < 16 * nv → ∃ w, loadVal m i64 (vPtr + BitVec.ofNat 64 (8 * i)) = some w) ∧
    (∀ i, i < 16 * npl → ∃ w, loadVal m i64 (plPtr + BitVec.ofNat 64 (8 * i)) = some w) ∧
    (∀ i, i < 8 * nPolys → ∃ w, loadVal m i64 (poPtr + BitVec.ofNat 64 (8 * i)) = some w)

/-- Exact unsigned 128-bit value of a `(lo, hi)` 64-bit word pair. -/
@[expose] public def vkPolyU128 (lo hi : BitVec 64) : Nat :=
  hi.toNat * 2 ^ 64 + lo.toNat

/-- Exact unsigned `<= 4`-limb (128-bit) value decoded from `limbs[off .. off + len)`. -/
@[expose] public def vkPolyPbtNumU128 (limbs : List Nat) (off len : Nat) : Nat :=
  (if 1 ≤ len then limbs.getD off 0 % 2 ^ 32 else 0) +
  (if 2 ≤ len then (limbs.getD (off + 1) 0 % 2 ^ 32) * 2 ^ 32 else 0) +
  (if 3 ≤ len then (limbs.getD (off + 2) 0 % 2 ^ 32) * 2 ^ 64 else 0) +
  (if len = 4 then (limbs.getD (off + 3) 0 % 2 ^ 32) * 2 ^ 96 else 0)

/-- Component-wise reduced magnitude bound for `brep_vk_decode_pbt_hom4`. -/
@[expose] public def vkPolyPbtHom4MaxQ (mode i : Nat) : Nat :=
  if mode = 0 then vkPolyHomBound.toNat
  else if i < 3 then vkPolyCoordBound.toNat
  else vkPolyPlaneDBound.toNat

/-- Well-formedness of a 4-tuple of `<= 4`-limb `VkPbtNum`s for vertex (`mode=0`) or plane. -/
@[expose] public def vkPolyPbtHom4Valid (limbs : List Nat)
    (nums : Fin 4 → PbtNumModel) (mode : Nat) : Prop :=
  (∀ i : Fin 4,
    (nums i).len ≤ 4 ∧ (nums i).off ≤ limbs.length ∧
    (nums i).len ≤ limbs.length - (nums i).off ∧ (nums i).neg ≤ 1) ∧
  (mode = 0 → 0 < vkPolyPbtNumU128 limbs (nums 3).off (nums 3).len ∧ (nums 3).neg = 0) ∧
  (mode ≠ 0 →
    0 < vkPolyPbtNumU128 limbs (nums 0).off (nums 0).len +
        vkPolyPbtNumU128 limbs (nums 1).off (nums 1).len +
        vkPolyPbtNumU128 limbs (nums 2).off (nums 2).len)

/-- Exact 128-bit GCD of all 4 components of a `VkPbtHomPt` / `VkPbtHomPlane`. -/
@[expose] public def vkPolyPbtHom4Gcd (limbs : List Nat) (nums : Fin 4 → PbtNumModel) : Nat :=
  Nat.gcd
    (Nat.gcd
      (Nat.gcd (vkPolyPbtNumU128 limbs (nums 0).off (nums 0).len)
               (vkPolyPbtNumU128 limbs (nums 1).off (nums 1).len))
      (vkPolyPbtNumU128 limbs (nums 2).off (nums 2).len))
    (vkPolyPbtNumU128 limbs (nums 3).off (nums 3).len)

/-- Exact post-GCD reduced bounds predicate for `brep_vk_decode_pbt_hom4`. -/
@[expose] public def vkPolyPbtHom4InBounds (limbs : List Nat)
    (nums : Fin 4 → PbtNumModel) (mode : Nat) : Prop :=
  let g := vkPolyPbtHom4Gcd limbs nums
  0 < g ∧
  (∀ i : Fin 4,
    vkPolyPbtNumU128 limbs (nums i).off (nums i).len / g ≤ vkPolyPbtHom4MaxQ mode i.val) ∧
  (mode = 0 → 0 < vkPolyPbtNumU128 limbs (nums 3).off (nums 3).len / g)

/-- Exact reduced signed 64-bit word emitted by `brep_vk_decode_pbt_hom4` for component `i`. -/
@[expose] public def vkPolyPbtHom4Word (limbs : List Nat)
    (nums : Fin 4 → PbtNumModel) (mode : Nat) (i : Fin 4) : BitVec 64 :=
  let q := BitVec.ofNat 64
    (vkPolyPbtNumU128 limbs (nums i).off (nums i).len / vkPolyPbtHom4Gcd limbs nums)
  let effNeg := if mode = 2 then 1 - (nums i).neg else (nums i).neg
  if effNeg ≠ 0 then 0#64 - q else q

/-- Read-only 128-byte 4-tuple of `VkPbtNum` (`VkPbtHomPt` / `VkPbtHomPlane`) at `p`. -/
@[expose] public def VkPolyPbtNum4ModelRoAt (p : BitVec 64)
    (nums : Fin 4 → PbtNumModel) (m : Mem 64) : Prop :=
  ∀ i : Fin 4, VkPolyPbtNumRoAt (p + BitVec.ofNat 64 (32 * i.val)) (nums i) m

/-- Exact signed cross-product component selected by `ecode` (`0..5`). -/
@[expose] public def vkPolyRadialCrossBv (ax ay az bx by_ bz ecode : BitVec 64) : BitVec 64 :=
  let c :=
    if ecode.toNat < 2 then ay * bz - az * by_
    else if ecode.toNat < 4 then az * bx - ax * bz
    else ax * by_ - ay * bx
  if (ecode &&& 1#64) ≠ 0#64 then 0#64 - c else c

/-- Exact CCW half-plane (`0#64` for `[0°, 180°)`, `1#64` for `[180°, 360°)`) wrt `m0`. -/
@[expose] public def vkPolyRadialHalfBv (m0x m0y m0z mx my mz ecode : BitVec 64) : BitVec 64 :=
  let c := vkPolyRadialCrossBv m0x m0y m0z mx my mz ecode
  let d := m0x * mx + m0y * my + m0z * mz
  if 0 < c.toInt ∨ (c = 0#64 ∧ 0 < d.toInt) then 0#64 else 1#64

/-- Exact deterministic CCW cyclic radial comparator (`-1#64`, `0#64`, `+1#64`). -/
@[expose] public def vkPolyRadialCmpBv (m0x m0y m0z max may maz mbx mby mbz ecode : BitVec 64) :
    BitVec 64 :=
  let ha := vkPolyRadialHalfBv m0x m0y m0z max may maz ecode
  let hb := vkPolyRadialHalfBv m0x m0y m0z mbx mby mbz ecode
  if ha.toNat < hb.toNat then 0#64 - 1#64
  else if hb.toNat < ha.toNat then 1#64
  else
    let cab := vkPolyRadialCrossBv max may maz mbx mby mbz ecode
    if 0 < cab.toInt then 0#64 - 1#64
    else if cab.toInt < 0 then 1#64
    else 0#64

/-- Exact unbounded `Int` cross-product component selected by `ecode` (`0..5`). -/
@[expose] public def vkPolyRadialCrossInt (ax ay az bx by_ bz : Int) (ecode : Nat) : Int :=
  let c :=
    if ecode < 2 then ay * bz - az * by_
    else if ecode < 4 then az * bx - ax * bz
    else ax * by_ - ay * bx
  if ecode % 2 = 1 then -c else c

/-- Exact unbounded `Int` CCW half-plane (`0` for `[0°, 180°)`, `1` for `[180°, 360°)`) wrt `m0`. -/
@[expose] public def vkPolyRadialHalfInt (m0x m0y m0z mx my mz : Int) (ecode : Nat) : Nat :=
  let c := vkPolyRadialCrossInt m0x m0y m0z mx my mz ecode
  let d := m0x * mx + m0y * my + m0z * mz
  if 0 < c ∨ (c = 0 ∧ 0 < d) then 0 else 1

/-- Exact unbounded `Int` CCW cyclic radial comparator (`-1`, `0`, `+1`). -/
@[expose] public def vkPolyRadialCmpInt (m0x m0y m0z max may maz mbx mby mbz : Int)
    (ecode : Nat) : Int :=
  let ha := vkPolyRadialHalfInt m0x m0y m0z max may maz ecode
  let hb := vkPolyRadialHalfInt m0x m0y m0z mbx mby mbz ecode
  if ha < hb then -1
  else if hb < ha then 1
  else
    let cab := vkPolyRadialCrossInt max may maz mbx mby mbz ecode
    if 0 < cab then -1
    else if cab < 0 then 1
    else 0

/-- Exact read-only vertex/surface/face/loop word view for radial pinch-edge pairing specs. -/
@[expose] public def VkPolyRadialGeomAt (vPtr sPtr fPtr lPtr : BitVec 64)
    (nVerts nPolys : Nat) (vWs sWs fWs lWs : List (BitVec 64)) (m : Mem 64) : Prop :=
  4 * nVerts ≤ vWs.length ∧ 8 * nPolys ≤ sWs.length ∧
  4 * nPolys ≤ fWs.length ∧ 4 * nPolys ≤ lWs.length ∧
  (∀ i, i < 4 * nVerts →
    loadVal m i64 (vPtr + BitVec.ofNat 64 (8 * i)) = some (vWs.getD i 0#64)) ∧
  (∀ i, i < 8 * nPolys →
    loadVal m i64 (sPtr + BitVec.ofNat 64 (8 * i)) = some (sWs.getD i 0#64)) ∧
  (∀ i, i < 4 * nPolys →
    loadVal m i64 (fPtr + BitVec.ofNat 64 (8 * i)) = some (fWs.getD i 0#64)) ∧
  (∀ i, i < 4 * nPolys →
    loadVal m i64 (lPtr + BitVec.ofNat 64 (8 * i)) = some (lWs.getD i 0#64))

/-- Exact edge-axis code (`0..5`, or `6` if degenerate) for homogeneous edge `va -> vb`. -/
@[expose] public def vkPolyRadialEdgeCode (vWs : List (BitVec 64)) (va vb : Nat) : BitVec 64 :=
  let vax := vWs.getD (4 * va) 0#64; let vay := vWs.getD (4 * va + 1) 0#64
  let vaz := vWs.getD (4 * va + 2) 0#64; let vaw := vWs.getD (4 * va + 3) 0#64
  let vbx := vWs.getD (4 * vb) 0#64; let vby := vWs.getD (4 * vb + 1) 0#64
  let vbz := vWs.getD (4 * vb + 2) 0#64; let vbw := vWs.getD (4 * vb + 3) 0#64
  let ex := vbx * vaw - vax * vbw
  let ey := vby * vaw - vay * vbw
  let ez := vbz * vaw - vaz * vbw
  if 0 < ex.toInt then 0#64
  else if ex.toInt < 0 then 1#64
  else if 0 < ey.toInt then 2#64
  else if ey.toInt < 0 then 3#64
  else if 0 < ez.toInt then 4#64
  else if ez.toInt < 0 then 5#64
  else 6#64

/-- Oriented face-normal vector `M_h = ±N(surf(face(loop(h))))` for half-edge `h` at `va`. -/
@[expose] public def vkPolyRadialHeVec (sWs fWs lWs heWs : List (BitVec 64))
    (va : BitVec 64) (h : Nat) : BitVec 64 × BitVec 64 × BitVec 64 :=
  let v0 := heWs.getD (6 * h) 0#64
  let lid := (heWs.getD (6 * h + 5) 0#64).toNat
  let fid := (lWs.getD (4 * lid) 0#64).toNat
  let sid := (fWs.getD (4 * fid) 0#64).toNat
  let p0 := sWs.getD (8 * sid + 1) 0#64
  let p1 := sWs.getD (8 * sid + 2) 0#64
  let p2 := sWs.getD (8 * sid + 3) 0#64
  if v0 ≠ va then (0#64 - p0, 0#64 - p1, 0#64 - p2) else (p0, p1, p2)

/-- Exact CCW radial comparator between half-edges `ha`, `hb` around `va -> vb` wrt `h0`. -/
@[expose] public def vkPolyRadialHeCmp (vWs sWs fWs lWs heWs : List (BitVec 64))
    (va vb h0 ha hb : BitVec 64) : BitVec 64 :=
  let m0 := vkPolyRadialHeVec sWs fWs lWs heWs va h0.toNat
  let ma := vkPolyRadialHeVec sWs fWs lWs heWs va ha.toNat
  let mb := vkPolyRadialHeVec sWs fWs lWs heWs va hb.toNat
  vkPolyRadialCmpBv m0.1 m0.2.1 m0.2.2 ma.1 ma.2.1 ma.2.2 mb.1 mb.2.1 mb.2.2
    (vkPolyRadialEdgeCode vWs va.toNat vb.toNat)

/-- All non-twin half-edge words (`v0,v1,next,prev,loop_id` for `h < nHes`) and all words
beyond `nHes` are preserved verbatim. -/
@[expose] public def VkPolyHeNonTwinPreserved (heWs heWs' : List (BitVec 64)) (nHes : Nat) :
    Prop :=
  ∀ i, i < heWs.length → (∀ h, h < nHes → i ≠ 6 * h + 2) →
    heWs'.getD i 0#64 = heWs.getD i 0#64

/-- Valid distinct-angle strictly alternating `2k`-sheet pinch-edge configuration. -/
@[expose] public def VkPolyPinchEdgeValid (vWs sWs fWs lWs heWs : List (BitVec 64))
    (va vb : BitVec 64) (sheets : List (BitVec 64)) : Prop :=
  let h0 := sheets.getD 0 0#64
  let cmp := fun a b => vkPolyRadialHeCmp vWs sWs fWs lWs heWs va vb h0 a b
  vkPolyRadialEdgeCode vWs va.toNat vb.toNat ≠ 6#64 ∧
  (∀ x, x ∈ sheets → x ≠ h0 → (cmp h0 x).toInt < 0) ∧
  (∀ a, a ∈ sheets → ∀ b, b ∈ sheets → a ≠ b → (cmp a b).toInt ≠ 0) ∧
  (∀ a, a ∈ sheets → ∀ b, b ∈ sheets → ((cmp a b).toInt < 0 ↔ 0 < (cmp b a).toInt)) ∧
  (∀ a, a ∈ sheets → ∀ b, b ∈ sheets → ∀ c, c ∈ sheets →
    (cmp a b).toInt < 0 → (cmp b c).toInt < 0 → (cmp a c).toInt < 0) ∧
  (∀ sorted : List (BitVec 64), List.Perm sorted sheets →
    sorted.getD 0 0#64 = h0 →
    (∀ k, k + 1 < sorted.length →
      (cmp (sorted.getD k 0#64) (sorted.getD (k + 1) 0#64)).toInt < 0) →
    ∀ k, k < sorted.length →
      let kn := if k + 1 = sorted.length then 0 else k + 1
      (heWs.getD (6 * (sorted.getD k 0#64).toNat) 0#64 = va) ≠
        (heWs.getD (6 * (sorted.getD kn 0#64).toNat) 0#64 = va))

/-- Ascending list of half-edge indices `< nh` incident to undirected edge `{va, vb}`. -/
@[expose] public def vkPolyRadialIncident (heWs : List (BitVec 64)) (nh : Nat)
    (va vb : BitVec 64) : List (BitVec 64) :=
  ((List.range nh).filter (fun j =>
    let jv0 := heWs.getD (6 * j) 0#64
    let jv1 := heWs.getD (6 * j + 1) 0#64
    decide ((jv0 = va ∧ jv1 = vb) ∨ (jv0 = vb ∧ jv1 = va)))).map (BitVec.ofNat 64)

/-- Valid manifold / strictly alternating `2k`-sheet pinch-edge shell within `auxCap`. -/
@[expose] public def VkPolyRadialPairable (vWs sWs fWs lWs heWs : List (BitVec 64))
    (nv np nh auxCap : Nat) : Prop :=
  1 ≤ nh ∧ nh ≤ vkPolyMaxHes ∧
  (∀ h, h < nh →
    let v0 := heWs.getD (6 * h) 0#64
    let v1 := heWs.getD (6 * h + 1) 0#64
    let lid := (heWs.getD (6 * h + 5) 0#64).toNat
    v0.toNat < nv ∧ v1.toNat < nv ∧ v0 ≠ v1 ∧
    lid < np ∧ (lWs.getD (4 * lid) 0#64).toNat < np ∧
    (fWs.getD (4 * (lWs.getD (4 * lid) 0#64).toNat) 0#64).toNat < np) ∧
  (∀ h, h < nh →
    let v0 := heWs.getD (6 * h) 0#64
    let v1 := heWs.getD (6 * h + 1) 0#64
    let va := if v0.toNat > v1.toNat then v1 else v0
    let vb := if v0.toNat > v1.toNat then v0 else v1
    let inc := vkPolyRadialIncident heWs nh va vb
    let fwd := (inc.filter (fun idx => decide (heWs.getD (6 * idx.toNat) 0#64 = va))).length
    let bwd := (inc.filter (fun idx => decide (heWs.getD (6 * idx.toNat) 0#64 ≠ va))).length
    inc.length ≤ auxCap ∧ 1 ≤ fwd ∧ fwd = bwd ∧
    (2 ≤ fwd → VkPolyPinchEdgeValid vWs sWs fWs lWs heWs va vb inc))

/-- Read-only valid topology view for radial pinch-edge comparison & pairing. -/
@[expose] public def VkPolyRadialTopoRoAt (bufsPtr : BitVec 64)
    (nVerts nPolys nHes : Nat) (m : Mem 64) : Prop :=
  ∃ (vPtr sPtr fPtr lPtr hPtr : BitVec 64),
    nVerts < 2 ^ 56 ∧ nPolys < 2 ^ 56 ∧ nHes < 2 ^ 56 ∧
    loadVal m i64 bufsPtr = some vPtr ∧
    loadVal m i64 (bufsPtr + 16#64) = some sPtr ∧
    loadVal m i64 (bufsPtr + 32#64) = some fPtr ∧
    loadVal m i64 (bufsPtr + 48#64) = some lPtr ∧
    loadVal m i64 (bufsPtr + 64#64) = some hPtr ∧
    (∀ i, i < 4 * nVerts → ∃ w, loadVal m i64 (vPtr + BitVec.ofNat 64 (8 * i)) = some w) ∧
    (∀ i, i < 8 * nPolys → ∃ w, loadVal m i64 (sPtr + BitVec.ofNat 64 (8 * i)) = some w) ∧
    (∀ h, h < nHes →
      ∃ (v0 v1 lid fid sid : BitVec 64),
        v0.toNat < nVerts ∧ v1.toNat < nVerts ∧
        lid.toNat < nPolys ∧ fid.toNat < nPolys ∧ sid.toNat < nPolys ∧
        loadVal m i64 (hPtr + BitVec.ofNat 64 (48 * h)) = some v0 ∧
        loadVal m i64 (hPtr + BitVec.ofNat 64 (48 * h + 8)) = some v1 ∧
        loadVal m i64 (hPtr + BitVec.ofNat 64 (48 * h + 40)) = some lid ∧
        loadVal m i64 (lPtr + BitVec.ofNat 64 (32 * lid.toNat)) = some fid ∧
        loadVal m i64 (fPtr + BitVec.ofNat 64 (32 * fid.toNat)) = some sid)

/-! ## 3. Exit-Insensitive (`Spec.XFree`) Contracts for All `54` Functions -/

/-- 1. `brep_vk_gcd_u64(a, b) -> gcd(a, b)`. -/
@[expose] public def brepVkGcdU64Spec : Spec [i64, i64] [i64] :=
  fun (a, b, ()) m Q _ =>
    Q (BitVec.ofNat 64 (vkPolyGcdNat a.toNat b.toNat), ()) m

/-- 2. `brep_vk_umul64_hi(ua, ub) -> (ua * ub) / 2^64`. -/
@[expose] public def brepVkUmul64HiSpec : Spec [i64, i64] [i64] :=
  fun (ua, ub, ()) m Q _ =>
    Q (BitVec.ofNat 64 (vkPolyUmul64Hi ua.toNat ub.toNat), ()) m

/-- 3. `brep_vk_mul128_hi(a, b) -> floor((a * b) / 2^64)`. -/
@[expose] public def brepVkMul128HiSpec : Spec [i64, i64] [i64] :=
  fun (a, b, ()) m Q _ =>
    Q (BitVec.ofInt 64 (vkPolyMul128Hi a.toInt b.toInt), ()) m

/-- 4. `brep_vk_mul_u64_i64_hi(ux, c) -> floor((ux * c) / 2^64)`. -/
@[expose] public def brepVkMulU64I64HiSpec : Spec [i64, i64] [i64] :=
  fun (ux, c, ()) m Q _ =>
    Q (BitVec.ofInt 64 (vkPolyMulU64I64Hi ux.toNat c.toInt), ()) m

/-- 5. `brep_vk_hom_pt_eq(a, b) -> 1 iff w > 0 and projective equality holds`. -/
@[expose] public def brepVkHomPtEqSpec : Spec [i64, i64] [i64] :=
  fun (aPtr, bPtr, ()) m Q _ =>
    ∃ va vb : VkPolyVertModel,
      VkPolyVertRoAt aPtr va m ∧ VkPolyVertRoAt bPtr vb m ∧
      let r : BitVec 64 :=
        if decide (0 < va.w ∧ 0 < vb.w) && homPtEq va.toHomPt3 vb.toHomPt3 then 1#64 else 0#64
      Q (r, ()) m

/-- 6. `brep_vk_orient2d(au, av, bu, bv, cu, cv) -> exact 2D orientation determinant`. -/
@[expose] public def brepVkOrient2dSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (au, av, bu, bv, cu, cv, ()) m Q _ =>
    Q (BitVec.ofInt 64
        (vkPolyOrient2d ⟨au.toInt, av.toInt⟩ ⟨bu.toInt, bv.toInt⟩ ⟨cu.toInt, cv.toInt⟩), ()) m

/-- 7. `brep_vk_proj_uv(v, proj, axis) -> projected 2D coordinate`. -/
@[expose] public def brepVkProjUvSpec : Spec [i64, i64, i64] [i64] :=
  fun (vPtr, projBv, axisBv, ()) m Q _ =>
    ∃ v : VkPolyVertModel,
      VkPolyVertRoAt vPtr v m ∧
      Q (BitVec.ofInt 64 (vkPolyProjUV v projBv.toNat axisBv.toNat), ()) m

/-- 8. `brep_vk_pair_twins(hes, n_hes) -> pairs unique opposite-endpoint twins`. -/
@[expose] public def brepVkPairTwinsSpec : Spec [i64, i64] [i64] :=
  fun (hesPtr, nhBv, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      ws.length = 6 * nhBv.toNat ∧ nhBv.toNat < 2 ^ 56 ∧
      (array64 hesPtr ws ⋆ R) m ∧
      ∀ (rc : BitVec 64) (ws' : List (BitVec 64)) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64) →
        ws'.length = 6 * nhBv.toNat →
        (array64 hesPtr ws' ⋆ R) m' →
        (rc = 1#64 →
          1 ≤ nhBv.toNat ∧ nhBv.toNat ≤ vkPolyMaxHes ∧
          ∀ i, i < nhBv.toNat →
            let hi := vkPolyDecHe ws' i
            hi.v0 ≠ hi.v1 ∧ hi.twin < nhBv.toNat ∧ hi.twin ≠ i ∧
            let ht := vkPolyDecHe ws' hi.twin
            ht.v0 = hi.v1 ∧ ht.v1 = hi.v0) →
        Q (rc, ()) m'

/-- Sub-predicate 9a: header counts/caps/scaleDen/nShells/flags + all vertices well-formed. -/
@[expose] public def VkPolyShellHvWf (sh : VkPolyShellModel) (caps : VkPolyCaps) : Prop :=
  sh.verts.length = sh.hdr.nVerts ∧ sh.surfs.length = sh.hdr.nSurfs ∧
  sh.faces.length = sh.hdr.nFaces ∧ sh.loops.length = sh.hdr.nLoops ∧
  sh.hes.length = sh.hdr.nHes ∧
  1 ≤ sh.hdr.nVerts ∧ sh.hdr.nVerts ≤ vkPolyMaxCount ∧ sh.hdr.nVerts ≤ caps.vCap ∧
  1 ≤ sh.hdr.nSurfs ∧ sh.hdr.nSurfs ≤ vkPolyMaxCount ∧ sh.hdr.nSurfs ≤ caps.sCap ∧
  1 ≤ sh.hdr.nFaces ∧ sh.hdr.nFaces ≤ vkPolyMaxCount ∧ sh.hdr.nFaces ≤ caps.fCap ∧
  1 ≤ sh.hdr.nLoops ∧ sh.hdr.nLoops ≤ vkPolyMaxCount ∧ sh.hdr.nLoops ≤ caps.lCap ∧
  1 ≤ sh.hdr.nHes ∧ sh.hdr.nHes ≤ vkPolyMaxHes ∧ sh.hdr.nHes ≤ caps.heCap ∧
  1 ≤ sh.hdr.scaleDen ∧ sh.hdr.scaleDen ≤ vkPolyCoordBound ∧
  1 ≤ sh.hdr.nShells ∧ sh.hdr.nShells ≤ sh.hdr.nFaces ∧ sh.hdr.flags ≤ 1 ∧
  (∀ (i : Nat) (hi : i < sh.verts.length), (sh.verts[i]'hi).Wf)

/-- Sub-predicate 9b: all surfaces well-formed. -/
@[expose] public def VkPolyShellSurfsWf (sh : VkPolyShellModel) : Prop :=
  ∀ (i : Nat) (hi : i < sh.surfs.length), (sh.surfs[i]'hi).Wf sh.hdr.nShells

/-- Sub-predicate 9c: all faces and loops well-formed, mutually owned, exact count sums, and
each loop is a single simple `next`-cycle of exact length `nHes`. -/
@[expose] public def VkPolyShellFlWf (sh : VkPolyShellModel) : Prop :=
  (∀ (f : Nat) (hf : f < sh.faces.length),
    let fc := sh.faces[f]'hf
    fc.surfId < sh.hdr.nSurfs ∧ 1 ≤ fc.nLoops ∧ fc.firstLoop ≤ sh.hdr.nLoops ∧
    fc.nLoops ≤ sh.hdr.nLoops - fc.firstLoop ∧ fc.topoTag < 2 ^ 64 ∧
    (sh.loops.getD fc.firstLoop default).isHole = 0 ∧
    ∀ k, k < fc.nLoops → (sh.loops.getD (fc.firstLoop + k) default).faceId = f) ∧
  vkPolySumFaceLoops sh.faces = sh.hdr.nLoops ∧
  (∀ (l : Nat) (hl : l < sh.loops.length),
    let lp := sh.loops[l]'hl
    lp.faceId < sh.hdr.nFaces ∧ 2 ≤ lp.nHes ∧ lp.firstHe ≤ sh.hdr.nHes ∧
    lp.nHes ≤ sh.hdr.nHes - lp.firstHe ∧ lp.isHole ≤ 1 ∧
    (∀ k, k < lp.nHes → (sh.hes.getD (lp.firstHe + k) default).loopId = l) ∧
    VkPolyLoopSingleCycle sh.hes sh.hdr.nHes lp.firstHe lp.nHes) ∧
  vkPolySumLoopHes sh.loops = sh.hdr.nHes

/-- Sub-predicate 9d: all half-edges satisfy closed 2-manifold topology. -/
@[expose] public def VkPolyShellHeWf (sh : VkPolyShellModel) : Prop :=
  ∀ (h : Nat) (hh : h < sh.hes.length),
    let he := sh.hes[h]'hh
    he.v0 < sh.hdr.nVerts ∧ he.v1 < sh.hdr.nVerts ∧ he.v0 ≠ he.v1 ∧
    he.loopId < sh.hdr.nLoops ∧ he.twin < sh.hdr.nHes ∧ he.twin ≠ h ∧
    he.next < sh.hdr.nHes ∧ he.next ≠ h ∧ he.prev < sh.hdr.nHes ∧ he.prev ≠ h ∧
    let tw := sh.hes.getD he.twin default
    let nx := sh.hes.getD he.next default
    let pv := sh.hes.getD he.prev default
    tw.twin = h ∧ tw.v0 = he.v1 ∧ tw.v1 = he.v0 ∧
    nx.prev = h ∧ pv.next = h ∧ nx.v0 = he.v1 ∧ nx.loopId = he.loopId

/-- 9a. `brep_vk_check_shell_hv(hdr, bufs) -> 1 iff VkPolyShellHvWf`. -/
@[expose] public def brepVkCheckShellHvSpec : Spec [i64, i64] [i64] :=
  fun (hdrPtr, bufsPtr, ()) m Q _ =>
    ∃ (sh : VkPolyShellModel) (caps : VkPolyCaps),
      VkPolyShellRoAt hdrPtr bufsPtr sh caps m ∧
      ∀ (rc : BitVec 64), (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ VkPolyShellHvWf sh caps) → Q (rc, ()) m

/-- 9b. `brep_vk_check_shell_surfs(hdr, bufs) -> 1 iff VkPolyShellSurfsWf`. -/
@[expose] public def brepVkCheckShellSurfsSpec : Spec [i64, i64] [i64] :=
  fun (hdrPtr, bufsPtr, ()) m Q _ =>
    ∃ (sh : VkPolyShellModel) (caps : VkPolyCaps),
      VkPolyShellRoAt hdrPtr bufsPtr sh caps m ∧
      VkPolyShellHvWf sh caps ∧
      ∀ (rc : BitVec 64), (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ VkPolyShellSurfsWf sh) → Q (rc, ()) m

/-- 9c. `brep_vk_check_shell_fl(hdr, bufs) -> 1 iff VkPolyShellFlWf`. -/
@[expose] public def brepVkCheckShellFlSpec : Spec [i64, i64] [i64] :=
  fun (hdrPtr, bufsPtr, ()) m Q _ =>
    ∃ (sh : VkPolyShellModel) (caps : VkPolyCaps),
      VkPolyShellRoAt hdrPtr bufsPtr sh caps m ∧
      VkPolyShellHvWf sh caps ∧
      ∀ (rc : BitVec 64), (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ VkPolyShellFlWf sh) → Q (rc, ()) m

/-- 9d. `brep_vk_check_shell_he(hdr, bufs) -> 1 iff VkPolyShellHeWf`. -/
@[expose] public def brepVkCheckShellHeSpec : Spec [i64, i64] [i64] :=
  fun (hdrPtr, bufsPtr, ()) m Q _ =>
    ∃ (sh : VkPolyShellModel) (caps : VkPolyCaps),
      VkPolyShellRoAt hdrPtr bufsPtr sh caps m ∧
      VkPolyShellHvWf sh caps ∧
      ∀ (rc : BitVec 64), (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ VkPolyShellHeWf sh) → Q (rc, ()) m

/-- 9. `brep_vk_check_shell_wf(hdr, bufs) -> 1 iff full closed 2-manifold VkPolyShellWf`. -/
@[expose] public def brepVkCheckShellWfSpec : Spec [i64, i64] [i64] :=
  fun (hdrPtr, bufsPtr, ()) m Q _ =>
    ∃ (sh : VkPolyShellModel) (caps : VkPolyCaps),
      VkPolyShellRoAt hdrPtr bufsPtr sh caps m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          (VkPolyShellWf sh ∧
           sh.hdr.nVerts ≤ caps.vCap ∧ sh.hdr.nSurfs ≤ caps.sCap ∧
           sh.hdr.nFaces ≤ caps.fCap ∧ sh.hdr.nLoops ≤ caps.lCap ∧
           sh.hdr.nHes ≤ caps.heCap)) →
        Q (rc, ()) m

/-- 10a. `brep_vk_prof_copy_vs(pbufs, out_bufs, nv, ns) -> copies verts & converts surfs`. -/
@[expose] public def brepVkProfCopyVsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pbufsPtr, outBufsPtr, nvBv, nsBv, ()) m Q _ =>
    ∃ (inpPtr pcntPtr vPtr sPtr fPtr lPtr hPtr : BitVec 64)
      (loops : List VkPolyProfLoopModel) (mSegs : Nat)
      (verts : List VkPolyVertModel) (surfs : List VkPolyProfSurfModel)
      (faces : List VkPolyProfFaceModel) (hes : List VkPolyProfHeModel)
      (cnts : VkPolyProfCountsModel) (caps : VkPolyCaps)
      (vWs sWs : List (BitVec 64)) (R : Mem 64 → Prop),
      nvBv.toNat = verts.length ∧ nsBv.toNat = surfs.length ∧
      nvBv.toNat ≤ caps.vCap ∧ nsBv.toNat ≤ caps.sCap ∧
      caps.vCap < 2 ^ 56 ∧ caps.sCap < 2 ^ 56 ∧ caps.fCap < 2 ^ 56 ∧
      caps.lCap < 2 ^ 56 ∧ caps.heCap < 2 ^ 56 ∧
      vWs.length = 4 * caps.vCap ∧ sWs.length = 8 * caps.sCap ∧
      (array64 outBufsPtr
        [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
        , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
        , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
       array64 vPtr vWs ⋆ array64 sPtr sWs ⋆ R) m ∧
      (∀ mR, R mR →
        VkPolyProfBundleRoAt inpPtr pbufsPtr pcntPtr loops mSegs verts surfs faces hes cnts mR) ∧
      ∀ (rc : BitVec 64) (vWs' sWs' : List (BitVec 64)) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        vWs'.length = 4 * caps.vCap → sWs'.length = 8 * caps.sCap →
        (array64 outBufsPtr
          [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
          , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
          , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
         array64 vPtr vWs' ⋆ array64 sPtr sWs' ⋆ R) m' →
        (rc = 1#64 →
          (∀ (i : Nat) (hi : i < verts.length), vkPolyDecVert vWs' i = verts[i]'hi) ∧
          (∀ (i : Nat) (hi : i < surfs.length),
            let sf := surfs[i]'hi
            vkPolyDecSurf sWs' i =
              ⟨sf.kind - 1, sf.p0, sf.p1, sf.p2, sf.p3, sf.orient, sf.tag0, sf.tag1⟩)) →
        Q (rc, ()) m'

/-- 10b. `brep_vk_prof_fill_topo(inp, pbufs, out_bufs, m) -> fills faces, loops, hes`. -/
@[expose] public def brepVkProfFillTopoSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (inpPtr, pbufsPtr, outBufsPtr, mBv, ()) m Q _ =>
    ∃ (pcntPtr vPtr sPtr fPtr lPtr hPtr : BitVec 64)
      (loops : List VkPolyProfLoopModel)
      (verts : List VkPolyVertModel) (surfs : List VkPolyProfSurfModel)
      (faces : List VkPolyProfFaceModel) (hes : List VkPolyProfHeModel)
      (cnts : VkPolyProfCountsModel) (caps : VkPolyCaps)
      (fWs lWs heWs : List (BitVec 64)) (R : Mem 64 → Prop),
      2 ≤ mBv.toNat ∧ mBv.toNat ≤ 32760 ∧
      1 ≤ loops.length ∧ 2 * loops.length + mBv.toNat ≤ vkPolyMaxCount ∧
      (∀ (i : Nat) (hi : i < loops.length), (loops[i]'hi).segStart ≤ mBv.toNat) ∧
      2 + mBv.toNat ≤ faces.length ∧ 6 * mBv.toNat ≤ hes.length ∧
      2 + mBv.toNat ≤ caps.fCap ∧ 2 * loops.length + mBv.toNat ≤ caps.lCap ∧
      6 * mBv.toNat ≤ caps.heCap ∧
      caps.vCap < 2 ^ 56 ∧ caps.sCap < 2 ^ 56 ∧ caps.fCap < 2 ^ 56 ∧
      caps.lCap < 2 ^ 56 ∧ caps.heCap < 2 ^ 56 ∧
      fWs.length = 4 * caps.fCap ∧ lWs.length = 4 * caps.lCap ∧ heWs.length = 6 * caps.heCap ∧
      (array64 outBufsPtr
        [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
        , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
        , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
       array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R) m ∧
      (∀ mR, R mR →
        VkPolyProfBundleRoAt inpPtr pbufsPtr pcntPtr loops mBv.toNat
          verts surfs faces hes cnts mR) ∧
      ∀ (fWs' lWs' heWs' : List (BitVec 64)) (m' : Mem 64),
        fWs'.length = 4 * caps.fCap → lWs'.length = 4 * caps.lCap →
        heWs'.length = 6 * caps.heCap →
        (array64 outBufsPtr
          [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
          , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
          , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
         array64 fPtr fWs' ⋆ array64 lPtr lWs' ⋆ array64 hPtr heWs' ⋆ R) m' →
        let ref := vkPolyOfProfExtrude loops mBv.toNat verts surfs faces hes
        ((List.range (2 + mBv.toNat)).map (vkPolyDecFace fWs') = ref.faces ∧
         (List.range (2 * loops.length + mBv.toNat)).map (vkPolyDecLoop lWs') = ref.loops ∧
         (List.range (6 * mBv.toNat)).map (vkPolyDecHe heWs') = ref.hes) →
        Q (1#64, ()) m'

/-- 10. `brep_vk_from_profile_prod(inp, pbufs, pcnt, out_bufs, out_hdr) -> VkPolyShellWf`. -/
@[expose] public def brepVkFromProfileProdSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (inpPtr, pbufsPtr, pcntPtr, outBufsPtr, outHdrPtr, ()) m Q _ =>
    ∃ (loops : List VkPolyProfLoopModel) (mSegs : Nat)
      (verts : List VkPolyVertModel) (surfs : List VkPolyProfSurfModel)
      (faces : List VkPolyProfFaceModel) (hes : List VkPolyProfHeModel)
      (cnts : VkPolyProfCountsModel) (caps : VkPolyCaps) (R : Mem 64 → Prop),
      (VkPolyShellOutSlots outBufsPtr outHdrPtr caps ⋆ R) m ∧
      (∀ mR, R mR →
        VkPolyProfBundleRoAt inpPtr pbufsPtr pcntPtr loops mSegs verts surfs faces hes cnts mR) ∧
      verts.length = cnts.nVerts ∧ surfs.length = cnts.nSurfs ∧
      faces.length = cnts.nFaces ∧ hes.length = cnts.nHes ∧
      ∀ (rc : BitVec 64) (sh : VkPolyShellModel) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (VkPolyShellOutAt outBufsPtr outHdrPtr caps sh ⋆ R) m' →
        (rc = 1#64 →
          VkPolyShellWf sh ∧
          sh = vkPolyOfProfExtrude loops mSegs verts surfs faces hes) →
        Q (rc, ()) m'

/-- 11. `brep_vk_to_xform_in(hdr, bufs, xbufs, xin) -> marshals VkPolyShell to XformProd`. -/
@[expose] public def brepVkToXformInSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (hdrPtr, bufsPtr, xbufsPtr, xinPtr, ()) m Q _ =>
    ∃ (sh : VkPolyShellModel) (caps : VkPolyCaps) (vCap pCap hCap : Nat) (R : Mem 64 → Prop),
      (VkPolyXformPackSlots xbufsPtr xinPtr vCap pCap hCap ⋆ R) m ∧
      (∀ mR, R mR → VkPolyShellRoAt hdrPtr bufsPtr sh caps mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 4#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (VkPolyXformPackSlots xbufsPtr xinPtr vCap pCap hCap ⋆ R) m' →
        (rc = 1#64 →
          VkPolyShellWf sh ∧
          (∀ (i : Nat) (hi : i < sh.verts.length), (sh.verts[i]'hi).IsIntGrid) ∧
          (∀ (f : Nat) (hf : f < sh.faces.length),
            (sh.surfs.getD (sh.faces[f]'hf).surfId default).kind = vkPolySurfPlane)) →
        Q (rc, ()) m'

/-- 12a. `brep_vk_xform_copy_vp(xout, out_bufs, onv, xnf, out_shells) -> copies verts & planes`. -/
@[expose] public def brepVkXformCopyVpSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (xoutPtr, outBufsPtr, onvBv, xnfBv, _outShBv, ()) m Q _ =>
    ∃ (xnh : Nat) (vPtr sPtr fPtr lPtr hPtr : BitVec 64) (caps : VkPolyCaps)
      (vWs sWs : List (BitVec 64)) (R : Mem 64 → Prop),
      onvBv.toNat ≤ caps.vCap ∧ xnfBv.toNat ≤ caps.sCap ∧
      caps.vCap < 2 ^ 56 ∧ caps.sCap < 2 ^ 56 ∧ caps.fCap < 2 ^ 56 ∧
      caps.lCap < 2 ^ 56 ∧ caps.heCap < 2 ^ 56 ∧
      vWs.length = 4 * caps.vCap ∧ sWs.length = 8 * caps.sCap ∧
      (array64 outBufsPtr
        [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
        , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
        , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
       array64 vPtr vWs ⋆ array64 sPtr sWs ⋆ R) m ∧
      (∀ mR, R mR → VkPolyXformOutRoAt xoutPtr onvBv.toNat xnfBv.toNat xnh mR) ∧
      ∀ (rc : BitVec 64) (vWs' sWs' : List (BitVec 64)) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        vWs'.length = 4 * caps.vCap → sWs'.length = 8 * caps.sCap →
        (array64 outBufsPtr
          [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
          , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
          , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
         array64 vPtr vWs' ⋆ array64 sPtr sWs' ⋆ R) m' →
        Q (rc, ()) m'

/-- 12b. `brep_vk_xform_copy_topo(xout, tpl_hdr, tpl_bufs, out_bufs, n_copies) -> copies topo`. -/
@[expose] public def brepVkXformCopyTopoSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (xoutPtr, tplHdrPtr, tplBufsPtr, outBufsPtr, ncBv, ()) m Q _ =>
    ∃ (xnv : Nat) (tpl : VkPolyShellModel) (tplCaps caps : VkPolyCaps)
      (vPtr sPtr fPtr lPtr hPtr : BitVec 64)
      (fWs lWs heWs : List (BitVec 64)) (R : Mem 64 → Prop),
      VkPolyShellWf tpl ∧
      ncBv.toNat * tpl.hdr.nFaces ≤ caps.fCap ∧
      ncBv.toNat * tpl.hdr.nLoops ≤ caps.lCap ∧
      ncBv.toNat * tpl.hdr.nHes ≤ caps.heCap ∧
      caps.vCap < 2 ^ 56 ∧ caps.sCap < 2 ^ 56 ∧ caps.fCap < 2 ^ 56 ∧
      caps.lCap < 2 ^ 56 ∧ caps.heCap < 2 ^ 56 ∧
      fWs.length = 4 * caps.fCap ∧ lWs.length = 4 * caps.lCap ∧ heWs.length = 6 * caps.heCap ∧
      (array64 outBufsPtr
        [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
        , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
        , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
       array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R) m ∧
      (∀ mR, R mR →
        VkPolyXformOutRoAt xoutPtr xnv (ncBv.toNat * tpl.hdr.nFaces)
          (ncBv.toNat * tpl.hdr.nHes) mR ∧
        VkPolyShellRoAt tplHdrPtr tplBufsPtr tpl tplCaps mR) ∧
      ∀ (fWs' lWs' heWs' : List (BitVec 64)) (m' : Mem 64),
        fWs'.length = 4 * caps.fCap → lWs'.length = 4 * caps.lCap →
        heWs'.length = 6 * caps.heCap →
        (array64 outBufsPtr
          [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
          , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
          , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
         array64 fPtr fWs' ⋆ array64 lPtr lWs' ⋆ array64 hPtr heWs' ⋆ R) m' →
        Q (1#64, ()) m'

/-- 12. `brep_vk_from_xform_out(xout, tpl_hdr, tpl_bufs, out_bufs, out_hdr) -> VkPolyShellWf`. -/
@[expose] public def brepVkFromXformOutSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (xoutPtr, tplHdrPtr, tplBufsPtr, outBufsPtr, outHdrPtr, ()) m Q _ =>
    ∃ (xnv xnf xnh : Nat) (tpl : VkPolyShellModel) (tplCaps outCaps : VkPolyCaps)
      (R : Mem 64 → Prop),
      (VkPolyShellOutSlots outBufsPtr outHdrPtr outCaps ⋆ R) m ∧
      (∀ mR, R mR →
        VkPolyXformOutRoAt xoutPtr xnv xnf xnh mR ∧
        VkPolyShellRoAt tplHdrPtr tplBufsPtr tpl tplCaps mR) ∧
      ∀ (rc : BitVec 64) (sh : VkPolyShellModel) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (VkPolyShellOutAt outBufsPtr outHdrPtr outCaps sh ⋆ R) m' →
        (rc = 1#64 → VkPolyShellWf sh) →
        Q (rc, ()) m'

/-- 13a. `brep_vk_eberly_pick_dup(pts, ring, rlen, m_idx, best_pos) -> chosen < rlen`. -/
@[expose] public def brepVkEberlyPickDupSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ptsPtr, ringPtr, rlenBv, mIdxBv, bestPosBv, ()) m Q _ =>
    ∃ (pts : List VkPolyPt2Model) (ring : List Nat),
      VkPolyPt2RoArrayAt ptsPtr pts m ∧
      VkPolyU64RoArrayAt ringPtr ring m ∧
      ring.length = rlenBv.toNat ∧ 3 ≤ rlenBv.toNat ∧
      mIdxBv.toNat < pts.length ∧ bestPosBv.toNat < rlenBv.toNat ∧
      (∀ i, i < ring.length → ring.getD i 0 < pts.length) ∧
      ∀ (chosen : BitVec 64), chosen.toNat < rlenBv.toNat → Q (chosen, ()) m

/-- 13. `brep_vk_find_eberly_bridge(pts, ring, ring_len, m_idx) -> bridge index ≤ ring_len`. -/
@[expose] public def brepVkFindEberlyBridgeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ptsPtr, ringPtr, rlenBv, mIdxBv, ()) m Q _ =>
    ∃ (pts : List VkPolyPt2Model) (ring : List Nat),
      VkPolyPt2RoArrayAt ptsPtr pts m ∧
      VkPolyU64RoArrayAt ringPtr ring m ∧
      ring.length = rlenBv.toNat ∧
      mIdxBv.toNat < pts.length ∧
      (∀ i, i < ring.length → ring.getD i 0 < pts.length) ∧
      ∀ (pos : BitVec 64), pos.toNat ≤ rlenBv.toNat → Q (pos, ()) m

/-- 14a. `brep_vk_ear_prep_holes(pts, n_pts, loops, n_loops, out) -> validates & sorts holes`. -/
@[expose] public def brepVkEarPrepHolesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ptsPtr, npBv, lpsPtr, nlBv, outPtr, ()) m Q _ =>
    ∃ (pts : List VkPolyPt2Model) (loops : List VkPolyLoop2Model)
      (rCap hCap tCap : Nat) (R : Mem 64 → Prop),
      pts.length = npBv.toNat ∧ loops.length = nlBv.toNat ∧
      1 ≤ loops.length ∧ loops.length ≤ vkPolyMaxEarLoops ∧
      3 ≤ pts.length ∧ pts.length ≤ vkPolyMaxEarPts ∧ loops.length ≤ hCap ∧
      (VkPolyEarOutSlots outPtr rCap hCap tCap ⋆ R) m ∧
      (∀ mR, R mR → VkPolyPt2RoArrayAt ptsPtr pts mR ∧ VkPolyLoop2RoArrayAt lpsPtr loops mR) ∧
      ∀ (rc : BitVec 64) (rPtr hoPtr hrPtr tPtr : BitVec 64)
        (rWs hoWs hrWs tWs : List (BitVec 64)) (nt pad : Nat) (a2 : Int) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64 ∨ rc = 6#64) →
        rCap < 2 ^ 56 → hCap < 2 ^ 56 → tCap < 2 ^ 56 →
        nt ≤ tCap → vkPolyInI64 a2 → pad < 2 ^ 64 →
        rWs.length = rCap → hoWs.length = hCap → hrWs.length = hCap → tWs.length = 3 * tCap →
        (array64 outPtr
          [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
          , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 nt
          , BitVec.ofInt 64 a2, BitVec.ofNat 64 pad ] ⋆
         array64 rPtr rWs ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆ array64 tPtr tWs ⋆ R) m' →
        (rc = 1#64 →
          VkPolyEarInputWf pts loops ∧
          a2 = vkPolyLoopsTotalArea2 pts loops ∧ 0 < a2 ∧
          (∀ l, l < loops.length →
            let hid := (hoWs.getD l 0#64).toNat
            let hrm := (hrWs.getD l 0#64).toNat
            hid < loops.length ∧ hrm < pts.length ∧
            (loops.getD hid default).start ≤ hrm ∧
            hrm < (loops.getD hid default).start + (loops.getD hid default).count) ∧
          (List.range loops.length).foldl (fun acc l =>
            acc + (loops.getD (hoWs.getD l 0#64).toNat default).count) 0 = pts.length ∧
          (hoWs.getD 0 0#64).toNat = 0) →
        Q (rc, ()) m'

/-- 14b. `brep_vk_ear_bridge_all(pts, loops, n_loops, out) -> builds & bridges CCW ring`. -/
@[expose] public def brepVkEarBridgeAllSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ptsPtr, lpsPtr, nlBv, outPtr, ()) m Q _ =>
    ∃ (pts : List VkPolyPt2Model) (loops : List VkPolyLoop2Model)
      (rPtr hoPtr hrPtr tPtr : BitVec 64) (rCap hCap tCap nt pad : Nat) (a2 : Int)
      (rWs hoWs hrWs tWs : List (BitVec 64)) (R : Mem 64 → Prop),
      loops.length = nlBv.toNat ∧ VkPolyEarInputWf pts loops ∧
      pts.length + 2 * (loops.length - 1) ≤ rCap ∧ loops.length ≤ hCap ∧
      rCap < 2 ^ 56 ∧ hCap < 2 ^ 56 ∧ tCap < 2 ^ 56 ∧
      nt ≤ tCap ∧ vkPolyInI64 a2 ∧ pad < 2 ^ 64 ∧
      rWs.length = rCap ∧ hoWs.length = hCap ∧ hrWs.length = hCap ∧ tWs.length = 3 * tCap ∧
      (∀ l, l < loops.length →
        let hid := (hoWs.getD l 0#64).toNat
        let hrm := (hrWs.getD l 0#64).toNat
        hid < loops.length ∧ hrm < pts.length ∧
        (loops.getD hid default).start ≤ hrm ∧
        hrm < (loops.getD hid default).start + (loops.getD hid default).count) ∧
      (List.range loops.length).foldl (fun acc l =>
        acc + (loops.getD (hoWs.getD l 0#64).toNat default).count) 0 = pts.length ∧
      (hoWs.getD 0 0#64).toNat = 0 ∧
      (array64 outPtr
        [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
        , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 nt
        , BitVec.ofInt 64 a2, BitVec.ofNat 64 pad ] ⋆
       array64 rPtr rWs ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆ array64 tPtr tWs ⋆ R) m ∧
      (∀ mR, R mR → VkPolyPt2RoArrayAt ptsPtr pts mR ∧ VkPolyLoop2RoArrayAt lpsPtr loops mR) ∧
      ∀ (rlenBv : BitVec 64) (rWs' : List (BitVec 64)) (m' : Mem 64),
        rWs'.length = rCap →
        (array64 outPtr
          [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
          , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 nt
          , BitVec.ofInt 64 a2, BitVec.ofNat 64 pad ] ⋆
         array64 rPtr rWs' ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆ array64 tPtr tWs ⋆ R) m' →
        (rlenBv = 0#64 ∨
          (rlenBv.toNat = pts.length + 2 * (loops.length - 1) ∧
           ∀ k, k < rlenBv.toNat → (rWs'.getD k 0#64).toNat < pts.length)) →
        Q (rlenBv, ()) m'

/-- 14. `brep_vk_bridge_and_earclip_face(pts, n_pts, loops, n_loops, out) -> VkPolyEarClipOk`. -/
@[expose] public def brepVkBridgeAndEarclipFaceSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ptsPtr, npBv, lpsPtr, nlBv, outPtr, ()) m Q _ =>
    ∃ (pts : List VkPolyPt2Model) (loops : List VkPolyLoop2Model)
      (rCap hCap tCap : Nat) (R : Mem 64 → Prop),
      pts.length = npBv.toNat ∧ loops.length = nlBv.toNat ∧
      (VkPolyEarOutSlots outPtr rCap hCap tCap ⋆ R) m ∧
      (∀ mR, R mR → VkPolyPt2RoArrayAt ptsPtr pts mR ∧ VkPolyLoop2RoArrayAt lpsPtr loops mR) ∧
      ∀ (rc : BitVec 64) (tris : List VkPolyTri2Model) (a2 : Int) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (VkPolyEarOutAt outPtr rCap hCap tCap tris a2 ⋆ R) m' →
        (rc = 1#64 → VkPolyEarInputWf pts loops ∧ VkPolyEarClipOk pts loops tris a2) →
        Q (rc, ()) m'

/-- 15. `brep_vk_shell_signed_vol6(hdr, bufs, out_vol6) -> exact 128-bit Green-Gauss 6*Vol`. -/
@[expose] public def brepVkShellSignedVol6Spec : Spec [i64, i64, i64] [i64] :=
  fun (hdrPtr, bufsPtr, outPtr, ()) m Q _ =>
    ∃ (sh : VkPolyShellModel) (caps : VkPolyCaps) (R : Mem 64 → Prop),
      VkPolyPlanarGridShellWf sh ∧
      (VkPolyWordsBuf outPtr 2 ⋆ R) m ∧
      (∀ mR, R mR → VkPolyShellRoAt hdrPtr bufsPtr sh caps mR) ∧
      ∀ (v6 : VkPolyI128Model) (m' : Mem 64),
        (VkPolyI128At outPtr v6 ⋆ R) m' →
        v6.val = vkPolyShellSignedVol6 sh →
        Q (1#64, ()) m'

/-- 16. `brep_vk_bsp_eval_inf(nodes, n_nodes) -> exact symbolic (+∞, +∞², +∞³) leaf`. -/
@[expose] public def brepVkBspEvalInfSpec : Spec [i64, i64] [i64] :=
  fun (nodesPtr, nnBv, ()) m Q _ =>
    ∃ nodes : List Bsp3DNodeModel,
      VkPolyBspNodeRoArrayAt nodesPtr nodes m ∧
      nodes.length = nnBv.toNat ∧
      Q (BitVec.ofNat 64 (vkPolyBspEvalInf nodes), ()) m

/-- 17. `brep_vk_bsp_eval_face_side(nodes, n_nodes, q) -> exact symbolic face-side leaf`. -/
@[expose] public def brepVkBspEvalFaceSideSpec : Spec [i64, i64, i64] [i64] :=
  fun (nodesPtr, nnBv, qPtr, ()) m Q _ =>
    ∃ (nodes : List Bsp3DNodeModel) (q : VkPolyFaceSideQueryModel),
      VkPolyBspNodeRoArrayAt nodesPtr nodes m ∧
      VkPolyFaceSideQueryRoAt qPtr q m ∧
      nodes.length = nnBv.toNat ∧
      (∀ (i : Nat) (hi : i < nodes.length),
        let nd := nodes[i]'hi
        nd.isLeaf ≠ 1 →
        vkPolyInI64 (nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w) ∧
        vkPolyInI64 (q.dirS * (nd.a * q.nx + nd.b * q.ny + nd.c * q.nz))) ∧
      Q (BitVec.ofNat 64 (vkPolyBspEvalFaceSide nodes q), ()) m

/-- 18. `brep_vk_face_side_mask(bufs, f, pa, pb, pc, pd) -> 2-bit face-plane side mask`. -/
@[expose] public def brepVkFaceSideMaskSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (bufsPtr, fBv, paBv, pbBv, pcBv, pdBv, ()) m Q _ =>
    ∃ (hdrPtr : BitVec 64) (sh : VkPolyShellModel) (caps : VkPolyCaps),
      VkPolyShellRoAt hdrPtr bufsPtr sh caps m ∧
      VkPolyShellWf sh ∧
      (∀ (i : Nat) (hi : i < sh.verts.length), (sh.verts[i]'hi).IsIntGrid) ∧
      fBv.toNat < sh.faces.length ∧
      Plane3D.Bounded ⟨paBv.toInt, pbBv.toInt, pcBv.toInt, pdBv.toInt⟩ ∧
      ∀ (msk : BitVec 64),
        msk.toNat ≤ 3 →
        (msk = 0#64 ↔
          let fc := sh.faces.getD fBv.toNat default
          let pl : Plane3D := ⟨paBv.toInt, pbBv.toInt, pcBv.toInt, pdBv.toInt⟩
          ∀ lk, lk < fc.nLoops →
            let lp := sh.loops.getD (fc.firstLoop + lk) default
            ∀ hk, hk < lp.nHes →
              evalPlaneInt
                (sh.verts.getD (sh.hes.getD (lp.firstHe + hk) default).v0 default).toPt3Int
                pl = 0) →
        Q (msk, ()) m

/-- 19a. `brep_vk_bsp_pick_split(bufs, face_pool, st, len) -> best_idx < len`. -/
@[expose] public def brepVkBspPickSplitSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufsPtr, poolPtr, stBv, lenBv, ()) m Q _ =>
    ∃ (hdrPtr : BitVec 64) (sh : VkPolyShellModel) (caps : VkPolyCaps) (pool : List Nat),
      VkPolyShellRoAt hdrPtr bufsPtr sh caps m ∧
      VkPolyPlanarGridShellWf sh ∧
      VkPolyU64RoArrayAt poolPtr pool m ∧
      1 ≤ lenBv.toNat ∧ stBv.toNat + lenBv.toNat ≤ pool.length ∧
      (∀ k, k < lenBv.toNat → pool.getD (stBv.toNat + k) 0 < sh.faces.length) ∧
      ∀ (bestIdx : BitVec 64), bestIdx.toNat < lenBv.toNat → Q (bestIdx, ()) m

/-- 19. `brep_vk_bsp_build_nonconvex(hdr, bufs, work, out_bsp) -> flat Bsp3D nodes`. -/
@[expose] public def brepVkBspBuildNonconvexSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (hdrPtr, bufsPtr, workPtr, bspPtr, ()) m Q _ =>
    ∃ (sh : VkPolyShellModel) (caps : VkPolyCaps)
      (pCap sCap epCap elCap rCap hCap tCap bCap : Nat) (initNodes : List Bsp3DNodeModel)
      (R : Mem 64 → Prop),
      VkPolyPlanarGridShellWf sh ∧
      (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆
       VkPolyBspBufAt bspPtr bCap initNodes ⋆ R) m ∧
      (∀ mR, R mR → VkPolyShellRoAt hdrPtr bufsPtr sh caps mR) ∧
      ∀ (rc : BitVec 64) (outNodes : List Bsp3DNodeModel) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆
         VkPolyBspBufAt bspPtr bCap outNodes ⋆ R) m' →
        (rc = 1#64 →
          ∀ (i : Nat) (hi : i < outNodes.length),
            (outNodes[i]'hi).isLeaf = 0 → (outNodes[i]'hi).plane.Bounded) →
        Q (rc, ()) m'

/-- 20a. `brep_vk_bsp_check_planar(hdr, bufs) -> 0=nonconv, 1=conv, 4/6=err`. -/
@[expose] public def brepVkBspCheckPlanarSpec : Spec [i64, i64] [i64] :=
  fun (hdrPtr, bufsPtr, ()) m Q _ =>
    ∃ (sh : VkPolyShellModel) (caps : VkPolyCaps),
      VkPolyShellRoAt hdrPtr bufsPtr sh caps m ∧
      VkPolyShellWf sh ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 4#64 ∨ rc = 6#64) →
        ((rc = 0#64 ∨ rc = 1#64) → VkPolyPlanarGridShellWf sh ∧ VkPolyShellFacesPlanar sh) →
        (rc = 0#64 → ¬ VkPolyShellConvex sh) →
        Q (rc, ()) m

/-- 20b. `brep_vk_bsp_verify_faces(hdr, bufs, work, out_bsp) -> verifies flat BSP & face sides`. -/
@[expose] public def brepVkBspVerifyFacesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (hdrPtr, bufsPtr, workPtr, bspPtr, ()) m Q _ =>
    ∃ (sh : VkPolyShellModel) (caps : VkPolyCaps)
      (pCap sCap epCap elCap rCap hCap tCap bCap : Nat) (nodes : List Bsp3DNodeModel)
      (R : Mem 64 → Prop),
      VkPolyPlanarGridShellWf sh ∧ VkPolyShellFacesPlanar sh ∧
      (∀ (i : Nat) (hi : i < nodes.length),
        (nodes[i]'hi).isLeaf = 0 → (nodes[i]'hi).plane.Bounded) ∧
      (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆
       VkPolyBspBufAt bspPtr bCap nodes ⋆ R) m ∧
      (∀ mR, R mR → VkPolyShellRoAt hdrPtr bufsPtr sh caps mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆
         VkPolyBspBufAt bspPtr bCap nodes ⋆ R) m' →
        (rc = 1#64 →
          Bsp3DFlatWf nodes ∧ vkPolyBspEvalInf nodes = 0 ∧
          ∀ (f : Nat) (_ : f < sh.faces.length),
            let pl := (sh.surfs.getD (sh.faces.getD f default).surfId default).toPlane3D
            ∃ (px py pz : Int),
              pl.a * px + pl.b * py + pl.c * pz + pl.d * 3 = 0 ∧
              vkPolyBspEvalFaceSide nodes ⟨px, py, pz, 3, pl.a, pl.b, pl.c, -1⟩ = 1 ∧
              vkPolyBspEvalFaceSide nodes ⟨px, py, pz, 3, pl.a, pl.b, pl.c, 1⟩ = 0) →
        Q (rc, ()) m'

/-- 20. `brep_vk_shell_to_bsp(hdr, bufs, work, out_bsp) -> VkPolyShellBspOk`. -/
@[expose] public def brepVkShellToBspSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (hdrPtr, bufsPtr, workPtr, bspPtr, ()) m Q _ =>
    ∃ (sh : VkPolyShellModel) (caps : VkPolyCaps)
      (pCap sCap epCap elCap rCap hCap tCap bCap : Nat) (initNodes : List Bsp3DNodeModel)
      (R : Mem 64 → Prop),
      (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆
       VkPolyBspBufAt bspPtr bCap initNodes ⋆ R) m ∧
      (∀ mR, R mR → VkPolyShellRoAt hdrPtr bufsPtr sh caps mR) ∧
      ∀ (rc : BitVec 64) (outNodes : List Bsp3DNodeModel) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64 ∨ rc = 4#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆
         VkPolyBspBufAt bspPtr bCap outNodes ⋆ R) m' →
        (rc = 1#64 → VkPolyShellBspOk sh outNodes) →
        Q (rc, ()) m'

/-- 21. `brep_vk_cramer_triple(planes, i, j, l, out) -> exact det > 0 Cramer HomPt3`. -/
@[expose] public def brepVkCramerTripleSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (plPtr, iBv, jBv, lBv, outPtr, ()) m Q _ =>
    ∃ (planes : List Plane3D) (R : Mem 64 → Prop),
      iBv.toNat < planes.length ∧ jBv.toNat < planes.length ∧ lBv.toNat < planes.length ∧
      VkPolyHspaceBounded (planes.getD iBv.toNat default) ∧
      VkPolyHspaceBounded (planes.getD jBv.toNat default) ∧
      VkPolyHspaceBounded (planes.getD lBv.toNat default) ∧
      (VkPolyWordsBuf outPtr 8 ⋆ R) m ∧
      (∀ mR, R mR → VkPolyPlaneRoArrayAt plPtr planes mR) ∧
      let p1 := planes.getD iBv.toNat default
      let p2 := planes.getD jBv.toNat default
      let p3 := planes.getD lBv.toNat default
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64) →
        (rc = 1#64 ↔ vkPolyCramerDet p1 p2 p3 ≠ 0) →
        (rc = 1#64 → (VkPolyCramerPtAt outPtr (vkPolyCramerHomPt p1 p2 p3) ⋆ R) m') →
        (rc = 3#64 → (VkPolyWordsBuf outPtr 8 ⋆ R) m') →
        Q (rc, ()) m'

/-- 22. `brep_vk_check_pt_in_hspaces(planes, k, pt) -> 1 iff ∀ m < k, evalHom ≤ 0`. -/
@[expose] public def brepVkCheckPtInHspacesSpec : Spec [i64, i64, i64] [i64] :=
  fun (plPtr, kBv, ptPtr, ()) m Q _ =>
    ∃ (planes : List Plane3D) (pt : HomPt3),
      VkPolyPlaneRoArrayAt plPtr planes m ∧
      VkPolyCramerPtRoAt ptPtr pt m ∧
      planes.length = kBv.toNat ∧
      (∀ (i : Nat) (hi : i < planes.length), VkPolyHspaceBounded (planes[i]'hi)) ∧
      -(2 ^ 68 : Int) ≤ pt.x ∧ pt.x ≤ 2 ^ 68 ∧
      -(2 ^ 68 : Int) ≤ pt.y ∧ pt.y ≤ 2 ^ 68 ∧
      -(2 ^ 68 : Int) ≤ pt.z ∧ pt.z ≤ 2 ^ 68 ∧
      pt.w ≤ 2 ^ 52 ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          (0 < pt.w ∧
           ∀ i, i < planes.length →
             evalHomPlaneInt pt (vkPolyPlaneToHom (planes.getD i default)) ≤ 0)) →
        Q (rc, ()) m

/-- 23. `brep_vk_reduce_cramer_vert(pt, out_v) -> exact GCD-reduced VkPolyVert`. -/
@[expose] public def brepVkReduceCramerVertSpec : Spec [i64, i64] [i64] :=
  fun (ptPtr, outPtr, ()) m Q _ =>
    ∃ (pt : HomPt3) (R : Mem 64 → Prop),
      -(2 ^ 68 : Int) ≤ pt.x ∧ pt.x ≤ 2 ^ 68 ∧
      -(2 ^ 68 : Int) ≤ pt.y ∧ pt.y ≤ 2 ^ 68 ∧
      -(2 ^ 68 : Int) ≤ pt.z ∧ pt.z ≤ 2 ^ 68 ∧
      pt.w ≤ 2 ^ 52 ∧
      (VkPolyWordsBuf outPtr 4 ⋆ R) m ∧
      (∀ mR, R mR → VkPolyCramerPtRoAt ptPtr pt mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 →
          ∃ v : VkPolyVertModel,
            v.Wf ∧ 0 < pt.w ∧ homPtEq v.toHomPt3 pt = true ∧
            (VkPolyVertAt outPtr v ⋆ R) m') →
        (rc ≠ 1#64 → (VkPolyWordsBuf outPtr 4 ⋆ R) m') →
        Q (rc, ()) m'

/-- 24a. `brep_vk_mat_collect_verts(planes, k, work, out_bufs, out_hdr) -> feasible verts`. -/
@[expose] public def brepVkMatCollectVertsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (plPtr, kBv, workPtr, outBufsPtr, outHdrPtr, ()) m Q _ =>
    ∃ (planes : List Plane3D) (fvCap auxCap : Nat) (caps : VkPolyCaps) (R : Mem 64 → Prop),
      planes.length = kBv.toNat ∧ 4 ≤ planes.length ∧ planes.length ≤ vkPolyMaxHspaces ∧
      (∀ (i : Nat) (hi : i < planes.length), VkPolyHspaceBounded (planes[i]'hi)) ∧
      (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
       VkPolyShellOutSlots outBufsPtr outHdrPtr caps ⋆ R) m ∧
      (∀ mR, R mR → VkPolyPlaneRoArrayAt plPtr planes mR) ∧
      ∀ (rc : BitVec 64) (sh : VkPolyShellModel) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
         VkPolyShellOutAt outBufsPtr outHdrPtr caps sh ⋆ R) m' →
        (rc = 1#64 →
          4 ≤ sh.hdr.nVerts ∧ sh.hdr.nVerts ≤ caps.vCap ∧
          ∀ (v : Nat) (hv : v < sh.verts.length),
            (sh.verts[v]'hv).Wf ∧ VkPolyCramerVertWit planes (sh.verts[v]'hv)) →
        Q (rc, ()) m'

/-- 24b. `brep_vk_mat_sort_face(out_bufs, face_verts, c, proj) -> CCW sorted vertex list`. -/
@[expose] public def brepVkMatSortFaceSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (outBufsPtr, fvPtr, cBv, _projBv, ()) m Q _ =>
    ∃ (vPtr sPtr fPtr lPtr hPtr : BitVec 64) (caps : VkPolyCaps) (nv : Nat)
      (fvWs : List (BitVec 64)) (R : Mem 64 → Prop),
      3 ≤ cBv.toNat ∧ cBv.toNat ≤ fvWs.length ∧ fvWs.length < 2 ^ 56 ∧
      nv ≤ caps.vCap ∧ caps.vCap < 2 ^ 56 ∧
      (∀ i, i < cBv.toNat → (fvWs.getD i 0#64).toNat < nv) ∧
      (array64 fvPtr fvWs ⋆ R) m ∧
      (∀ mR, R mR →
        loadVal mR i64 outBufsPtr = some vPtr ∧
        loadVal mR i64 (outBufsPtr + 8#64) = some (BitVec.ofNat 64 caps.vCap) ∧
        loadVal mR i64 (outBufsPtr + 16#64) = some sPtr ∧
        loadVal mR i64 (outBufsPtr + 32#64) = some fPtr ∧
        loadVal mR i64 (outBufsPtr + 48#64) = some lPtr ∧
        loadVal mR i64 (outBufsPtr + 64#64) = some hPtr ∧
        ∀ i, i < nv → ∃ v : VkPolyVertModel,
          VkPolyVertRoAt (vPtr + BitVec.ofNat 64 (32 * i)) v mR) ∧
      ∀ (fvWs' : List (BitVec 64)) (m' : Mem 64),
        fvWs'.length = fvWs.length →
        (array64 fvPtr fvWs' ⋆ R) m' →
        (∀ i, i < cBv.toNat → (fvWs'.getD i 0#64).toNat < nv) →
        Q (1#64, ()) m'

/-- 24. `brep_vk_materialize_hspaces(planes, k, work, out_bufs, out_hdr) -> VkPolyMatHspacesOk`. -/
@[expose] public def brepVkMaterializeHspacesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (plPtr, kBv, workPtr, outBufsPtr, outHdrPtr, ()) m Q _ =>
    ∃ (planes : List Plane3D) (fvCap auxCap : Nat) (caps : VkPolyCaps) (R : Mem 64 → Prop),
      planes.length = kBv.toNat ∧
      (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
       VkPolyShellOutSlots outBufsPtr outHdrPtr caps ⋆ R) m ∧
      (∀ mR, R mR → VkPolyPlaneRoArrayAt plPtr planes mR) ∧
      ∀ (rc : BitVec 64) (sh : VkPolyShellModel) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
         VkPolyShellOutAt outBufsPtr outHdrPtr caps sh ⋆ R) m' →
        (rc = 1#64 →
          4 ≤ planes.length ∧ planes.length ≤ vkPolyMaxHspaces ∧
          (∀ (i : Nat) (hi : i < planes.length), VkPolyHspaceBounded (planes[i]'hi)) ∧
          VkPolyMatHspacesOk planes sh) →
        Q (rc, ()) m'

/-- Owned `StepExport v2` intermediate state after `step_pack_ve` (verts + edges + map). -/
@[expose] public def VkPolyStepVeAt (sbufsPtr : BitVec 64)
    (vCap eCap hCap lCap fCap mCap : Nat)
    (verts : List VkPolyStepVertModel) (edges : List VkPolyStepEdgeModel)
    (heMap : List (BitVec 64)) : Mem 64 → Prop :=
  fun m =>
    ∃ (vPtr ePtr hPtr lPtr fPtr mPtr : BitVec 64)
      (vWs : List (BitVec 64)) (hWs lWs : List (BitVec 32)),
      vCap < 2 ^ 55 ∧ eCap < 2 ^ 55 ∧ hCap < 2 ^ 55 ∧
      lCap < 2 ^ 55 ∧ fCap < 2 ^ 55 ∧ mCap < 2 ^ 55 ∧
      verts.length ≤ vCap ∧ edges.length ≤ eCap ∧
      vWs.length = 4 * vCap ∧ hWs.length = 4 * hCap ∧ lWs.length = 4 * lCap ∧
      heMap.length = mCap ∧
      verts = (List.range verts.length).map (fun i =>
        ⟨(vWs.getD (4 * i) 0#64).toNat, (vWs.getD (4 * i + 1) 0#64).toInt,
         (vWs.getD (4 * i + 2) 0#64).toInt, (vWs.getD (4 * i + 3) 0#64).toInt⟩) ∧
      (array64 sbufsPtr
        [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
        , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
        , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
       array64 vPtr vWs ⋆
       VkPolyStepEdgeArrayAt ePtr edges ⋆
       VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
       array (t := i32) hPtr hWs ⋆
       array (t := i32) lPtr lWs ⋆
       VkPolyStepFaceSlots fPtr fCap ⋆
       array64 mPtr heMap) m

/-- Owned `StepExport v2` intermediate state after `step_pack_hl` (+ hes & loops). -/
@[expose] public def VkPolyStepHlAt (sbufsPtr : BitVec 64)
    (vCap eCap hCap lCap fCap mCap : Nat)
    (verts : List VkPolyStepVertModel) (edges : List VkPolyStepEdgeModel)
    (hes : List VkPolyStepHeModel) (loops : List VkPolyStepLoopModel) : Mem 64 → Prop :=
  fun m =>
    ∃ (vPtr ePtr hPtr lPtr fPtr mPtr : BitVec 64)
      (vWs : List (BitVec 64)) (hWs lWs : List (BitVec 32)),
      vCap < 2 ^ 55 ∧ eCap < 2 ^ 55 ∧ hCap < 2 ^ 55 ∧
      lCap < 2 ^ 55 ∧ fCap < 2 ^ 55 ∧ mCap < 2 ^ 55 ∧
      verts.length ≤ vCap ∧ edges.length ≤ eCap ∧ hes.length ≤ hCap ∧ loops.length ≤ lCap ∧
      vWs.length = 4 * vCap ∧ hWs.length = 4 * hCap ∧ lWs.length = 4 * lCap ∧
      verts = (List.range verts.length).map (fun i =>
        ⟨(vWs.getD (4 * i) 0#64).toNat, (vWs.getD (4 * i + 1) 0#64).toInt,
         (vWs.getD (4 * i + 2) 0#64).toInt, (vWs.getD (4 * i + 3) 0#64).toInt⟩) ∧
      hes = (List.range hes.length).map (fun i =>
        ⟨(hWs.getD (4 * i) 0#32).toNat, (hWs.getD (4 * i + 1) 0#32).toNat,
         (hWs.getD (4 * i + 2) 0#32).toNat, (hWs.getD (4 * i + 3) 0#32).toNat⟩) ∧
      loops = (List.range loops.length).map (fun i =>
        ⟨(lWs.getD (4 * i) 0#32).toNat, (lWs.getD (4 * i + 1) 0#32).toNat,
         (lWs.getD (4 * i + 2) 0#32).toNat, (lWs.getD (4 * i + 3) 0#32).toNat⟩) ∧
      (array64 sbufsPtr
        [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
        , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
        , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
       array64 vPtr vWs ⋆
       VkPolyStepEdgeArrayAt ePtr edges ⋆
       VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
       array (t := i32) hPtr hWs ⋆
       array (t := i32) lPtr lWs ⋆
       VkPolyStepFaceSlots fPtr fCap ⋆
       VkPolyWordsBuf mPtr mCap) m

/-- 25a. `brep_vk_step_pack_ve(hdr, bufs, sbufs) -> packs verts, edges, & he_edge_map`. -/
@[expose] public def brepVkStepPackVeSpec : Spec [i64, i64, i64] [i64] :=
  fun (hdrPtr, bufsPtr, sbufsPtr, ()) m Q _ =>
    ∃ (sh : VkPolyShellModel) (caps : VkPolyCaps)
      (vCap eCap hCap lCap fCap mCap : Nat) (descPtr : BitVec 64) (R : Mem 64 → Prop),
      VkPolyShellWf sh ∧ sh.hdr.nHes % 2 = 0 ∧
      sh.hdr.nVerts ≤ vCap ∧ sh.hdr.nHes / 2 ≤ eCap ∧ sh.hdr.nHes ≤ hCap ∧
      sh.hdr.nLoops ≤ lCap ∧ sh.hdr.nFaces ≤ fCap ∧ sh.hdr.nHes ≤ mCap ∧
      (VkPolyStepPackSlots sbufsPtr descPtr vCap eCap hCap lCap fCap mCap ⋆ R) m ∧
      (∀ mR, R mR → VkPolyShellRoAt hdrPtr bufsPtr sh caps mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64 ∨ rc = 6#64) →
        (rc = 1#64 →
          ∃ verts edges heMap,
            verts.length = sh.hdr.nVerts ∧ edges.length = sh.hdr.nHes / 2 ∧
            (∀ (i : Nat) (hi : i < verts.length), (verts[i]'hi).geomVertId = i) ∧
            (∀ (e : Nat) (he : e < edges.length),
              let ed := edges[e]'he
              ed.geomEdgeId = e ∧ ed.vStart < verts.length ∧ ed.vEnd < verts.length ∧
              ed.vStart ≠ ed.vEnd ∧ 0 < ed.lenUm ∧ ed.curveKind = 1) ∧
            (∀ (h : Nat) (hh : h < sh.hes.length),
              let eid := (heMap.getD h 0#64).toNat
              eid < edges.length ∧
              let ed := edges.getD eid default
              let he := sh.hes[h]'hh
              (if h < he.twin then ed.vStart = he.v0 ∧ ed.vEnd = he.v1
               else ed.vStart = he.v1 ∧ ed.vEnd = he.v0)) ∧
            (VkPolyStepVeAt sbufsPtr vCap eCap hCap lCap fCap mCap verts edges heMap ⋆
             VkPolyWordsBuf descPtr 12 ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkPolyStepPackSlots sbufsPtr descPtr vCap eCap hCap lCap fCap mCap ⋆ R) m') →
        Q (rc, ()) m'

/-- 25b. `brep_vk_step_pack_hl(hdr, bufs, sbufs) -> packs hes & closed loops`. -/
@[expose] public def brepVkStepPackHlSpec : Spec [i64, i64, i64] [i64] :=
  fun (hdrPtr, bufsPtr, sbufsPtr, ()) m Q _ =>
    ∃ (sh : VkPolyShellModel) (caps : VkPolyCaps)
      (vCap eCap hCap lCap fCap mCap : Nat)
      (verts : List VkPolyStepVertModel) (edges : List VkPolyStepEdgeModel)
      (heMap : List (BitVec 64)) (R : Mem 64 → Prop),
      VkPolyShellWf sh ∧ sh.hdr.nHes % 2 = 0 ∧
      verts.length = sh.hdr.nVerts ∧ edges.length = sh.hdr.nHes / 2 ∧
      sh.hdr.nHes ≤ hCap ∧ sh.hdr.nLoops ≤ lCap ∧ sh.hdr.nHes ≤ mCap ∧
      (∀ (h : Nat) (hh : h < sh.hes.length),
        let eid := (heMap.getD h 0#64).toNat
        eid < edges.length ∧
        let ed := edges.getD eid default
        let he := sh.hes[h]'hh
        (if h < he.twin then ed.vStart = he.v0 ∧ ed.vEnd = he.v1
         else ed.vStart = he.v1 ∧ ed.vEnd = he.v0)) ∧
      (VkPolyStepVeAt sbufsPtr vCap eCap hCap lCap fCap mCap verts edges heMap ⋆ R) m ∧
      (∀ mR, R mR → VkPolyShellRoAt hdrPtr bufsPtr sh caps mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 →
          ∃ hes loops,
            hes.length = sh.hdr.nHes ∧ loops.length = sh.hdr.nLoops ∧
            (∀ (h : Nat) (hh : h < hes.length),
              let ho := hes[h]'hh
              ho.geomEdgeId < edges.length ∧ ho.sense ≤ 1 ∧ ho.loopId < loops.length) ∧
            (∀ (l : Nat) (hl : l < loops.length),
              let lp := loops[l]'hl
              2 ≤ lp.heCnt ∧ lp.heStart ≤ hes.length ∧ lp.heCnt ≤ hes.length - lp.heStart ∧
              lp.isOuter ≤ 1 ∧ lp.faceId < sh.hdr.nFaces ∧
              ∀ k, k < lp.heCnt →
                let h0 := hes.getD (lp.heStart + k) default
                let h1 := hes.getD (lp.heStart + (if k + 1 < lp.heCnt then k + 1 else 0)) default
                let e0 := edges.getD h0.geomEdgeId default
                let e1 := edges.getD h1.geomEdgeId default
                (if h0.sense ≠ 0 then e0.vEnd else e0.vStart) =
                (if h1.sense ≠ 0 then e1.vStart else e1.vEnd)) ∧
            (VkPolyStepHlAt sbufsPtr vCap eCap hCap lCap fCap mCap verts edges hes loops ⋆ R) m') →
        (rc ≠ 1#64 →
          ∃ heMap',
            (VkPolyStepVeAt sbufsPtr vCap eCap hCap lCap fCap mCap verts edges heMap' ⋆ R) m') →
        Q (rc, ()) m'

/-- 25c. `brep_vk_step_pack_faces(hdr, bufs, sbufs) -> packs faces & checks sheets`. -/
@[expose] public def brepVkStepPackFacesSpec : Spec [i64, i64, i64] [i64] :=
  fun (hdrPtr, bufsPtr, sbufsPtr, ()) m Q _ =>
    ∃ (sh : VkPolyShellModel) (caps : VkPolyCaps)
      (vCap eCap hCap lCap fCap mCap : Nat) (descPtr : BitVec 64)
      (verts : List VkPolyStepVertModel) (edges : List VkPolyStepEdgeModel)
      (hes : List VkPolyStepHeModel) (loops : List VkPolyStepLoopModel) (R : Mem 64 → Prop),
      VkPolyShellWf sh ∧
      verts.length = sh.hdr.nVerts ∧ edges.length = sh.hdr.nHes / 2 ∧
      hes.length = sh.hdr.nHes ∧ loops.length = sh.hdr.nLoops ∧ sh.hdr.nFaces ≤ fCap ∧
      (VkPolyStepHlAt sbufsPtr vCap eCap hCap lCap fCap mCap verts edges hes loops ⋆
       VkPolyWordsBuf descPtr 12 ⋆ R) m ∧
      (∀ mR, R mR → VkPolyShellRoAt hdrPtr bufsPtr sh caps mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 4#64 ∨ rc = 6#64) →
        (rc = 1#64 →
          ∃ faces : List VkPolyStepFaceModel,
            faces.length = sh.hdr.nFaces ∧
            (∀ (f : Nat) (hf : f < faces.length),
              let fc := faces[f]'hf
              fc.faceId = f ∧ fc.sheetId < sh.hdr.nShells ∧ fc.surfKind = 1 ∧ fc.orient = 1 ∧
              1 ≤ fc.loopCnt ∧ fc.loopStart ≤ loops.length ∧
              fc.loopCnt ≤ loops.length - fc.loopStart ∧
              (fc.axXUm ≠ 0 ∨ fc.axYUm ≠ 0 ∨ fc.axZUm ≠ 0) ∧
              (fc.refXUm ≠ 0 ∨ fc.refYUm ≠ 0 ∨ fc.refZUm ≠ 0) ∧
              fc.axXUm * fc.refXUm + fc.axYUm * fc.refYUm + fc.axZUm * fc.refZUm = 0) ∧
            ∃ (vPtr ePtr hPtr lPtr fPtr mPtr : BitVec 64)
              (vWs : List (BitVec 64)) (hWs lWs : List (BitVec 32)),
              vWs.length = 4 * vCap ∧ hWs.length = 4 * hCap ∧ lWs.length = 4 * lCap ∧
              verts = (List.range verts.length).map (fun i =>
                ⟨(vWs.getD (4 * i) 0#64).toNat, (vWs.getD (4 * i + 1) 0#64).toInt,
                 (vWs.getD (4 * i + 2) 0#64).toInt, (vWs.getD (4 * i + 3) 0#64).toInt⟩) ∧
              hes = (List.range hes.length).map (fun i =>
                ⟨(hWs.getD (4 * i) 0#32).toNat, (hWs.getD (4 * i + 1) 0#32).toNat,
                 (hWs.getD (4 * i + 2) 0#32).toNat, (hWs.getD (4 * i + 3) 0#32).toNat⟩) ∧
              loops = (List.range loops.length).map (fun i =>
                ⟨(lWs.getD (4 * i) 0#32).toNat, (lWs.getD (4 * i + 1) 0#32).toNat,
                 (lWs.getD (4 * i + 2) 0#32).toNat, (lWs.getD (4 * i + 3) 0#32).toNat⟩) ∧
              (array64 sbufsPtr
                [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
                , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
                , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
               VkPolyWordsBuf descPtr 12 ⋆
               array64 vPtr vWs ⋆
               VkPolyStepEdgeArrayAt ePtr edges ⋆
               VkPolyStepEdgeSlots
                 (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
               array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
               VkPolyStepFaceArrayAt fPtr faces ⋆
               VkPolyStepFaceSlots
                 (fPtr + BitVec.ofNat 64 (128 * faces.length)) (fCap - faces.length) ⋆
               VkPolyWordsBuf mPtr mCap ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkPolyStepPackSlots sbufsPtr descPtr vCap eCap hCap lCap fCap mCap ⋆ R) m') →
        Q (rc, ()) m'

/-- 25. `brep_vk_pack_step_export_v2(hdr, bufs, sbufs, flags, out_desc) -> VkPolyStepPackOk`. -/
@[expose] public def brepVkPackStepExportV2Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (hdrPtr, bufsPtr, sbufsPtr, flagsBv, descPtr, ()) m Q _ =>
    ∃ (sh : VkPolyShellModel) (caps : VkPolyCaps)
      (vCap eCap hCap lCap fCap mCap : Nat) (R : Mem 64 → Prop),
      (VkPolyStepPackSlots sbufsPtr descPtr vCap eCap hCap lCap fCap mCap ⋆ R) m ∧
      (∀ mR, R mR → VkPolyShellRoAt hdrPtr bufsPtr sh caps mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64 ∨ rc = 4#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 →
          ∃ verts edges hes loops faces,
            VkPolyShellWf sh ∧ flagsBv.toNat ≤ 1 ∧
            VkPolyStepPackOk verts edges hes loops faces sh.hdr.nShells ∧
            (VkPolyStepPackOutAt sbufsPtr descPtr vCap eCap hCap lCap fCap mCap
              verts edges hes loops faces sh.hdr.nShells flagsBv.toNat ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkPolyStepPackSlots sbufsPtr descPtr vCap eCap hCap lCap fCap mCap ⋆ R) m') →
        Q (rc, ()) m'

/-- 26. `brep_vk_decode_pbt_num(limbs, llen, n, out) -> bounded i64 decode`. -/
@[expose] public def brepVkDecodePbtNumSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (limbsPtr, llenBv, nPtr, outPtr, ()) m Q _ =>
    ∃ (limbs : List Nat) (num : PbtNumModel) (R : Mem 64 → Prop),
      limbs.length = llenBv.toNat ∧
      (VkPolyWordsBuf outPtr 1 ⋆ R) m ∧
      (∀ mR, R mR → VkPolyU64RoArrayAt limbsPtr limbs mR ∧ VkPolyPbtNumRoAt nPtr num mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (VkPolyWordsBuf outPtr 1 ⋆ R) m' →
        Q (rc, ()) m'

/-- 26a. `brep_vk_gcd_u128(alo, ahi, blo, bhi, out_lo, out_hi) -> exact 128-bit `Nat.gcd``. -/
@[expose] public def brepVkGcdU128Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (alo, ahi, blo, bhi, outLoPtr, outHiPtr, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (VkPolyWordsBuf outLoPtr 1 ⋆ VkPolyWordsBuf outHiPtr 1 ⋆ R) m ∧
      ∀ (glo ghi : BitVec 64) (m' : Mem 64),
        vkPolyU128 glo ghi = Nat.gcd (vkPolyU128 alo ahi) (vkPolyU128 blo bhi) →
        (array64 outLoPtr [glo] ⋆ array64 outHiPtr [ghi] ⋆ R) m' →
        Q (0#64, ()) m'

/-- 26b. `brep_vk_div_u128_bounded(nlo, nhi, dlo, dhi, max_q) -> exact bounded 128/128 div`. -/
@[expose] public def brepVkDivU128BoundedSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (nlo, nhi, dlo, dhi, maxQ, ()) m Q _ =>
    let n := vkPolyU128 nlo nhi
    let d := vkPolyU128 dlo dhi
    let ret : BitVec 64 :=
      if d = 0 ∨ n / d > maxQ.toNat then 0xFFFFFFFFFFFFFFFF#64
      else BitVec.ofNat 64 (n / d)
    Q (ret, ()) m

/-- 26c. `brep_vk_decode_pbt_hom4(limbs, llen, nums, out, mode) -> exact total <=4-limb decode`. -/
@[expose] public def brepVkDecodePbtHom4Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (limbsPtr, llenBv, numsPtr, outPtr, modeBv, ()) m Q _ =>
    ∃ (limbs : List Nat) (nums : Fin 4 → PbtNumModel) (R : Mem 64 → Prop),
      limbs.length = llenBv.toNat ∧
      (VkPolyWordsBuf outPtr 4 ⋆ R) m ∧
      (∀ mR, R mR → VkPolyU64RoArrayAt limbsPtr limbs mR ∧
        VkPolyPbtNum4ModelRoAt numsPtr nums mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (VkPolyWordsBuf outPtr 4 ⋆ R) m' →
        (rc = 1#64 ↔
          vkPolyPbtHom4Valid limbs nums modeBv.toNat ∧
          vkPolyPbtHom4InBounds limbs nums modeBv.toNat) →
        (rc = 1#64 →
          (array64 outPtr
            [ vkPolyPbtHom4Word limbs nums modeBv.toNat 0
            , vkPolyPbtHom4Word limbs nums modeBv.toNat 1
            , vkPolyPbtHom4Word limbs nums modeBv.toNat 2
            , vkPolyPbtHom4Word limbs nums modeBv.toNat 3 ] ⋆ R) m') →
        Q (rc, ()) m'

/-- 27a. `brep_vk_pbt_collect_verts(pin, work, out_bufs, out_hdr) -> deduplicates PBT verts`. -/
@[expose] public def brepVkPbtCollectVertsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pinPtr, workPtr, outBufsPtr, outHdrPtr, ()) m Q _ =>
    ∃ (nPolys fvCap auxCap : Nat) (caps : VkPolyCaps) (R : Mem 64 → Prop),
      1 ≤ nPolys ∧ nPolys ≤ vkPolyMaxCount ∧
      (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
       VkPolyShellOutSlots outBufsPtr outHdrPtr caps ⋆ R) m ∧
      (∀ mR, R mR → VkPolyPbtInRoAt pinPtr nPolys mR) ∧
      ∀ (rc : BitVec 64) (sh : VkPolyShellModel) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
         VkPolyShellOutAt outBufsPtr outHdrPtr caps sh ⋆ R) m' →
        (rc = 1#64 → sh.hdr.nVerts ≤ caps.vCap) →
        Q (rc, ()) m'

/-- 27b. `brep_vk_pbt_split_edge(work, out_bufs, n_verts, va, vb, loop_len) -> split loop_len`. -/
@[expose] public def brepVkPbtSplitEdgeSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, outBufsPtr, nvBv, vaBv, vbBv, loopLenBv, ()) m Q _ =>
    ∃ (auxPtr vPtr sPtr fPtr lPtr hPtr : BitVec 64) (auxCap : Nat) (caps : VkPolyCaps)
      (R : Mem 64 → Prop),
      nvBv.toNat ≤ caps.vCap ∧ vaBv.toNat < nvBv.toNat ∧ vbBv.toNat < nvBv.toNat ∧
      loopLenBv.toNat ≤ auxCap ∧ auxCap < 2 ^ 56 ∧
      (VkPolyWordsBuf auxPtr auxCap ⋆ R) m ∧
      (∀ mR, R mR →
        loadVal mR i64 (workPtr + 16#64) = some auxPtr ∧
        loadVal mR i64 (workPtr + 24#64) = some (BitVec.ofNat 64 auxCap) ∧
        loadVal mR i64 outBufsPtr = some vPtr ∧
        loadVal mR i64 (outBufsPtr + 8#64) = some (BitVec.ofNat 64 caps.vCap) ∧
        loadVal mR i64 (outBufsPtr + 16#64) = some sPtr ∧
        loadVal mR i64 (outBufsPtr + 32#64) = some fPtr ∧
        loadVal mR i64 (outBufsPtr + 48#64) = some lPtr ∧
        loadVal mR i64 (outBufsPtr + 64#64) = some hPtr ∧
        ∀ i, i < nvBv.toNat → ∃ v : VkPolyVertModel,
          VkPolyVertRoAt (vPtr + BitVec.ofNat 64 (32 * i)) v mR) ∧
      ∀ (retLen : BitVec 64) (m' : Mem 64),
        (retLen = 0xFFFFFFFFFFFFFFFF#64 ∨ retLen.toNat ≤ auxCap) →
        (VkPolyWordsBuf auxPtr auxCap ⋆ R) m' →
        Q (retLen, ()) m'

/-- 27c. `brep_vk_radial_cmp(bufs, va, h0, ha, hb, ecode) -> exact CCW cyclic comparator`. -/
@[expose] public def brepVkRadialCmpSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (bufsPtr, vaBv, h0Bv, haBv, hbBv, ecodeBv, ()) m Q _ =>
    ∃ (nVerts nPolys nHes : Nat)
      (sPtr fPtr lPtr hPtr : BitVec 64)
      (v00 lid0 fid0 sid0 p00 p01 p02 : BitVec 64)
      (v0a lida fida sida pa0 pa1 pa2 : BitVec 64)
      (v0b lidb fidb sidb pb0 pb1 pb2 : BitVec 64),
      h0Bv.toNat < nHes ∧ haBv.toNat < nHes ∧ hbBv.toNat < nHes ∧
      VkPolyRadialTopoRoAt bufsPtr nVerts nPolys nHes m ∧
      loadVal m i64 (bufsPtr + 16#64) = some sPtr ∧
      loadVal m i64 (bufsPtr + 32#64) = some fPtr ∧
      loadVal m i64 (bufsPtr + 48#64) = some lPtr ∧
      loadVal m i64 (bufsPtr + 64#64) = some hPtr ∧
      loadVal m i64 (hPtr + h0Bv * 48) = some v00 ∧
      loadVal m i64 (hPtr + h0Bv * 48 + 40) = some lid0 ∧
      loadVal m i64 (lPtr + lid0 * 32) = some fid0 ∧
      loadVal m i64 (fPtr + fid0 * 32) = some sid0 ∧
      loadVal m i64 (sPtr + sid0 * 64 + 8) = some p00 ∧
      loadVal m i64 (sPtr + sid0 * 64 + 16) = some p01 ∧
      loadVal m i64 (sPtr + sid0 * 64 + 24) = some p02 ∧
      loadVal m i64 (hPtr + haBv * 48) = some v0a ∧
      loadVal m i64 (hPtr + haBv * 48 + 40) = some lida ∧
      loadVal m i64 (lPtr + lida * 32) = some fida ∧
      loadVal m i64 (fPtr + fida * 32) = some sida ∧
      loadVal m i64 (sPtr + sida * 64 + 8) = some pa0 ∧
      loadVal m i64 (sPtr + sida * 64 + 16) = some pa1 ∧
      loadVal m i64 (sPtr + sida * 64 + 24) = some pa2 ∧
      loadVal m i64 (hPtr + hbBv * 48) = some v0b ∧
      loadVal m i64 (hPtr + hbBv * 48 + 40) = some lidb ∧
      loadVal m i64 (lPtr + lidb * 32) = some fidb ∧
      loadVal m i64 (fPtr + fidb * 32) = some sidb ∧
      loadVal m i64 (sPtr + sidb * 64 + 8) = some pb0 ∧
      loadVal m i64 (sPtr + sidb * 64 + 16) = some pb1 ∧
      loadVal m i64 (sPtr + sidb * 64 + 24) = some pb2 ∧
      let m0x := if v00 ≠ vaBv then 0#64 - p00 else p00
      let m0y := if v00 ≠ vaBv then 0#64 - p01 else p01
      let m0z := if v00 ≠ vaBv then 0#64 - p02 else p02
      let max := if v0a ≠ vaBv then 0#64 - pa0 else pa0
      let may := if v0a ≠ vaBv then 0#64 - pa1 else pa1
      let maz := if v0a ≠ vaBv then 0#64 - pa2 else pa2
      let mbx := if v0b ≠ vaBv then 0#64 - pb0 else pb0
      let mby := if v0b ≠ vaBv then 0#64 - pb1 else pb1
      let mbz := if v0b ≠ vaBv then 0#64 - pb2 else pb2
      Q (vkPolyRadialCmpBv m0x m0y m0z max may maz mbx mby mbz ecodeBv, ()) m

/-- 27d. `brep_vk_pair_pinch_edge(bufs, work, va, vb, cnt) -> radial-sorted 2k-sheet pairing`. -/
@[expose] public def brepVkPairPinchEdgeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bufsPtr, workPtr, vaBv, vbBv, cntBv, ()) m Q _ =>
    ∃ (vPtr sPtr fPtr lPtr hPtr auxPtr : BitVec 64)
      (vWs sWs fWs lWs auxWs heWs : List (BitVec 64))
      (nVerts nPolys nHes auxCap heCap : Nat) (R : Mem 64 → Prop),
      vaBv ≠ vbBv ∧ vaBv.toNat < nVerts ∧ vbBv.toNat < nVerts ∧
      2 ≤ cntBv.toNat ∧ cntBv.toNat ≤ auxCap ∧ auxCap < 2 ^ 56 ∧
      nHes ≤ heCap ∧ heCap < 2 ^ 56 ∧ nVerts < 2 ^ 56 ∧ nPolys < 2 ^ 56 ∧
      auxWs.length = auxCap ∧ heWs.length = 6 * heCap ∧
      List.Nodup (auxWs.take cntBv.toNat) ∧
      (∀ k, k < cntBv.toNat →
        let h := (auxWs.getD k 0#64).toNat
        h < nHes ∧
        ((heWs.getD (6 * h) 0#64 = vaBv ∧ heWs.getD (6 * h + 1) 0#64 = vbBv) ∨
         (heWs.getD (6 * h) 0#64 = vbBv ∧ heWs.getD (6 * h + 1) 0#64 = vaBv))) ∧
      (∀ h, h < nHes →
        let lid := (heWs.getD (6 * h + 5) 0#64).toNat
        (heWs.getD (6 * h) 0#64).toNat < nVerts ∧
        (heWs.getD (6 * h + 1) 0#64).toNat < nVerts ∧
        lid < nPolys ∧ (lWs.getD (4 * lid) 0#64).toNat < nPolys ∧
        (fWs.getD (4 * (lWs.getD (4 * lid) 0#64).toNat) 0#64).toNat < nPolys) ∧
      (array64 auxPtr auxWs ⋆ array64 hPtr heWs ⋆ R) m ∧
      (∀ mR, R mR →
        loadVal mR i64 (workPtr + 16#64) = some auxPtr ∧
        loadVal mR i64 bufsPtr = some vPtr ∧
        loadVal mR i64 (bufsPtr + 16#64) = some sPtr ∧
        loadVal mR i64 (bufsPtr + 32#64) = some fPtr ∧
        loadVal mR i64 (bufsPtr + 48#64) = some lPtr ∧
        loadVal mR i64 (bufsPtr + 64#64) = some hPtr ∧
        VkPolyRadialGeomAt vPtr sPtr fPtr lPtr nVerts nPolys vWs sWs fWs lWs mR) ∧
      ∀ (rc : BitVec 64) (auxWs' heWs' : List (BitVec 64)) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64) →
        auxWs'.length = auxCap → heWs'.length = 6 * heCap →
        VkPolyHeNonTwinPreserved heWs heWs' nHes →
        (∀ h, h < nHes → (∀ k, k < cntBv.toNat → (auxWs.getD k 0#64).toNat ≠ h) →
          heWs'.getD (6 * h + 2) 0#64 = heWs.getD (6 * h + 2) 0#64) →
        (array64 auxPtr auxWs' ⋆ array64 hPtr heWs' ⋆ R) m' →
        (rc = 1#64 →
          vkPolyRadialEdgeCode vWs vaBv.toNat vbBv.toNat ≠ 6#64 ∧
          List.Perm (auxWs'.take cntBv.toNat) (auxWs.take cntBv.toNat) ∧
          auxWs'.getD 0 0#64 = auxWs.getD 0 0#64 ∧
          (∀ k, k + 1 < cntBv.toNat →
            (vkPolyRadialHeCmp vWs sWs fWs lWs heWs vaBv vbBv (auxWs.getD 0 0#64)
              (auxWs'.getD k 0#64) (auxWs'.getD (k + 1) 0#64)).toInt < 0) ∧
          (∀ k, k < cntBv.toNat →
            let kn := if k + 1 = cntBv.toNat then 0 else k + 1
            (heWs.getD (6 * (auxWs'.getD k 0#64).toNat) 0#64 = vaBv) ≠
              (heWs.getD (6 * (auxWs'.getD kn 0#64).toNat) 0#64 = vaBv)) ∧
          (∀ k, k < cntBv.toNat →
            let kn := if k + 1 = cntBv.toNat then 0 else k + 1
            let hk := auxWs'.getD k 0#64
            let hkn := auxWs'.getD kn 0#64
            heWs.getD (6 * hk.toNat) 0#64 ≠ vaBv →
              heWs'.getD (6 * hk.toNat + 2) 0#64 = hkn ∧
              heWs'.getD (6 * hkn.toNat + 2) 0#64 = hk) ∧
          (∀ k, k < cntBv.toNat →
            let h := (auxWs'.getD k 0#64).toNat
            let tw := (heWs'.getD (6 * h + 2) 0#64).toNat
            tw < nHes ∧ tw ≠ h ∧
            (heWs'.getD (6 * tw + 2) 0#64).toNat = h ∧
            heWs'.getD (6 * tw) 0#64 = heWs'.getD (6 * h + 1) 0#64 ∧
            heWs'.getD (6 * tw + 1) 0#64 = heWs'.getD (6 * h) 0#64 ∧
            ∃ k', k' < cntBv.toNat ∧ (auxWs'.getD k' 0#64).toNat = tw)) →
        (VkPolyPinchEdgeValid vWs sWs fWs lWs heWs vaBv vbBv (auxWs.take cntBv.toNat) →
          rc = 1#64) →
        Q (rc, ()) m'

/-- 27e. `brep_vk_pair_twins_radial(bufs, work, n_verts, n_polys, n_hes) -> 2/2k twin matcher`. -/
@[expose] public def brepVkPairTwinsRadialSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bufsPtr, workPtr, nvBv, npBv, nhBv, ()) m Q _ =>
    ∃ (vPtr sPtr fPtr lPtr hPtr auxPtr : BitVec 64)
      (vWs sWs fWs lWs heWs : List (BitVec 64)) (auxCap heCap : Nat) (R : Mem 64 → Prop),
      nvBv.toNat < 2 ^ 56 ∧ npBv.toNat < 2 ^ 56 ∧ nhBv.toNat ≤ heCap ∧
      heCap < 2 ^ 56 ∧ auxCap < 2 ^ 56 ∧ heWs.length = 6 * heCap ∧
      (VkPolyWordsBuf auxPtr auxCap ⋆ array64 hPtr heWs ⋆ R) m ∧
      (∀ mR, R mR →
        loadVal mR i64 (workPtr + 16#64) = some auxPtr ∧
        loadVal mR i64 (workPtr + 24#64) = some (BitVec.ofNat 64 auxCap) ∧
        loadVal mR i64 bufsPtr = some vPtr ∧
        loadVal mR i64 (bufsPtr + 16#64) = some sPtr ∧
        loadVal mR i64 (bufsPtr + 32#64) = some fPtr ∧
        loadVal mR i64 (bufsPtr + 48#64) = some lPtr ∧
        loadVal mR i64 (bufsPtr + 64#64) = some hPtr ∧
        VkPolyRadialGeomAt vPtr sPtr fPtr lPtr nvBv.toNat npBv.toNat vWs sWs fWs lWs mR) ∧
      ∀ (rc : BitVec 64) (heWs' : List (BitVec 64)) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64) →
        heWs'.length = 6 * heCap →
        VkPolyHeNonTwinPreserved heWs heWs' nhBv.toNat →
        (VkPolyWordsBuf auxPtr auxCap ⋆ array64 hPtr heWs' ⋆ R) m' →
        (rc = 1#64 →
          1 ≤ nhBv.toNat ∧ nhBv.toNat ≤ vkPolyMaxHes ∧
          ∀ h, h < nhBv.toNat →
            let v0 := heWs'.getD (6 * h) 0#64
            let v1 := heWs'.getD (6 * h + 1) 0#64
            let tw := (heWs'.getD (6 * h + 2) 0#64).toNat
            v0.toNat < nvBv.toNat ∧ v1.toNat < nvBv.toNat ∧ v0 ≠ v1 ∧
            tw < nhBv.toNat ∧ tw ≠ h ∧
            (heWs'.getD (6 * tw + 2) 0#64).toNat = h ∧
            heWs'.getD (6 * tw) 0#64 = v1 ∧
            heWs'.getD (6 * tw + 1) 0#64 = v0) →
        (VkPolyRadialPairable vWs sWs fWs lWs heWs nvBv.toNat npBv.toNat nhBv.toNat auxCap →
          rc = 1#64) →
        Q (rc, ()) m'

/-- 27. `brep_vk_pbt_polys_to_shell(pin, work, out_bufs, out_hdr) -> VkPolyShellWf`. -/
@[expose] public def brepVkPbtPolysToShellSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pinPtr, workPtr, outBufsPtr, outHdrPtr, ()) m Q _ =>
    ∃ (nPolys fvCap auxCap : Nat) (caps : VkPolyCaps) (R : Mem 64 → Prop),
      (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
       VkPolyShellOutSlots outBufsPtr outHdrPtr caps ⋆ R) m ∧
      (∀ mR, R mR → VkPolyPbtInRoAt pinPtr nPolys mR) ∧
      ∀ (rc : BitVec 64) (sh : VkPolyShellModel) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
         VkPolyShellOutAt outBufsPtr outHdrPtr caps sh ⋆ R) m' →
        (nPolys = 0 → rc = 3#64) →
        (rc = 1#64 → VkPolyShellWf sh) →
        Q (rc, ()) m'

/-! ## 4. Canonical `SpecEntry` Table (`brepVKernelPolySpecs`, 54 entries) -/

/-- Exact canonical `SpecEntry` table matching `brepVKernelPoly_fns` 1-for-1 (`54` functions). -/
@[expose] public def brepVKernelPolySpecs : List SpecEntry :=
  [ ⟨"brep_vk_gcd_u64", [i64, i64], [i64], brepVkGcdU64Spec, false⟩
  , ⟨"brep_vk_umul64_hi", [i64, i64], [i64], brepVkUmul64HiSpec, false⟩
  , ⟨"brep_vk_mul128_hi", [i64, i64], [i64], brepVkMul128HiSpec, false⟩
  , ⟨"brep_vk_mul_u64_i64_hi", [i64, i64], [i64], brepVkMulU64I64HiSpec, false⟩
  , ⟨"brep_vk_hom_pt_eq", [i64, i64], [i64], brepVkHomPtEqSpec, false⟩
  , ⟨"brep_vk_orient2d", [i64, i64, i64, i64, i64, i64], [i64], brepVkOrient2dSpec, false⟩
  , ⟨"brep_vk_proj_uv", [i64, i64, i64], [i64], brepVkProjUvSpec, false⟩
  , ⟨"brep_vk_pair_twins", [i64, i64], [i64], brepVkPairTwinsSpec, false⟩
  , ⟨"brep_vk_check_shell_hv", [i64, i64], [i64], brepVkCheckShellHvSpec, false⟩
  , ⟨"brep_vk_check_shell_surfs", [i64, i64], [i64], brepVkCheckShellSurfsSpec, false⟩
  , ⟨"brep_vk_check_shell_fl", [i64, i64], [i64], brepVkCheckShellFlSpec, false⟩
  , ⟨"brep_vk_check_shell_he", [i64, i64], [i64], brepVkCheckShellHeSpec, false⟩
  , ⟨"brep_vk_check_shell_wf", [i64, i64], [i64], brepVkCheckShellWfSpec, false⟩
  , ⟨"brep_vk_prof_copy_vs", [i64, i64, i64, i64], [i64], brepVkProfCopyVsSpec, false⟩
  , ⟨"brep_vk_prof_fill_topo", [i64, i64, i64, i64], [i64], brepVkProfFillTopoSpec, false⟩
  , ⟨"brep_vk_from_profile_prod", [i64, i64, i64, i64, i64], [i64],
      brepVkFromProfileProdSpec, false⟩
  , ⟨"brep_vk_to_xform_in", [i64, i64, i64, i64], [i64], brepVkToXformInSpec, false⟩
  , ⟨"brep_vk_xform_copy_vp", [i64, i64, i64, i64, i64], [i64], brepVkXformCopyVpSpec, false⟩
  , ⟨"brep_vk_xform_copy_topo", [i64, i64, i64, i64, i64], [i64], brepVkXformCopyTopoSpec, false⟩
  , ⟨"brep_vk_from_xform_out", [i64, i64, i64, i64, i64], [i64], brepVkFromXformOutSpec, false⟩
  , ⟨"brep_vk_eberly_pick_dup", [i64, i64, i64, i64, i64], [i64], brepVkEberlyPickDupSpec, false⟩
  , ⟨"brep_vk_find_eberly_bridge", [i64, i64, i64, i64], [i64], brepVkFindEberlyBridgeSpec, false⟩
  , ⟨"brep_vk_ear_prep_holes", [i64, i64, i64, i64, i64], [i64], brepVkEarPrepHolesSpec, false⟩
  , ⟨"brep_vk_ear_bridge_all", [i64, i64, i64, i64], [i64], brepVkEarBridgeAllSpec, false⟩
  , ⟨"brep_vk_bridge_and_earclip_face", [i64, i64, i64, i64, i64], [i64],
      brepVkBridgeAndEarclipFaceSpec, false⟩
  , ⟨"brep_vk_shell_signed_vol6", [i64, i64, i64], [i64], brepVkShellSignedVol6Spec, false⟩
  , ⟨"brep_vk_bsp_eval_inf", [i64, i64], [i64], brepVkBspEvalInfSpec, false⟩
  , ⟨"brep_vk_bsp_eval_face_side", [i64, i64, i64], [i64], brepVkBspEvalFaceSideSpec, false⟩
  , ⟨"brep_vk_face_side_mask", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkFaceSideMaskSpec, false⟩
  , ⟨"brep_vk_bsp_pick_split", [i64, i64, i64, i64], [i64], brepVkBspPickSplitSpec, false⟩
  , ⟨"brep_vk_bsp_build_nonconvex", [i64, i64, i64, i64], [i64],
      brepVkBspBuildNonconvexSpec, false⟩
  , ⟨"brep_vk_bsp_check_planar", [i64, i64], [i64], brepVkBspCheckPlanarSpec, false⟩
  , ⟨"brep_vk_bsp_verify_faces", [i64, i64, i64, i64], [i64], brepVkBspVerifyFacesSpec, false⟩
  , ⟨"brep_vk_shell_to_bsp", [i64, i64, i64, i64], [i64], brepVkShellToBspSpec, false⟩
  , ⟨"brep_vk_cramer_triple", [i64, i64, i64, i64, i64], [i64], brepVkCramerTripleSpec, false⟩
  , ⟨"brep_vk_check_pt_in_hspaces", [i64, i64, i64], [i64], brepVkCheckPtInHspacesSpec, false⟩
  , ⟨"brep_vk_reduce_cramer_vert", [i64, i64], [i64], brepVkReduceCramerVertSpec, false⟩
  , ⟨"brep_vk_mat_collect_verts", [i64, i64, i64, i64, i64], [i64],
      brepVkMatCollectVertsSpec, false⟩
  , ⟨"brep_vk_mat_sort_face", [i64, i64, i64, i64], [i64], brepVkMatSortFaceSpec, false⟩
  , ⟨"brep_vk_materialize_hspaces", [i64, i64, i64, i64, i64], [i64],
      brepVkMaterializeHspacesSpec, false⟩
  , ⟨"brep_vk_step_pack_ve", [i64, i64, i64], [i64], brepVkStepPackVeSpec, false⟩
  , ⟨"brep_vk_step_pack_hl", [i64, i64, i64], [i64], brepVkStepPackHlSpec, false⟩
  , ⟨"brep_vk_step_pack_faces", [i64, i64, i64], [i64], brepVkStepPackFacesSpec, false⟩
  , ⟨"brep_vk_pack_step_export_v2", [i64, i64, i64, i64, i64], [i64],
      brepVkPackStepExportV2Spec, false⟩
  , ⟨"brep_vk_decode_pbt_num", [i64, i64, i64, i64], [i64], brepVkDecodePbtNumSpec, false⟩
  , ⟨"brep_vk_gcd_u128", [i64, i64, i64, i64, i64, i64], [i64], brepVkGcdU128Spec, false⟩
  , ⟨"brep_vk_div_u128_bounded", [i64, i64, i64, i64, i64], [i64],
      brepVkDivU128BoundedSpec, false⟩
  , ⟨"brep_vk_decode_pbt_hom4", [i64, i64, i64, i64, i64], [i64], brepVkDecodePbtHom4Spec, false⟩
  , ⟨"brep_vk_pbt_collect_verts", [i64, i64, i64, i64], [i64], brepVkPbtCollectVertsSpec, false⟩
  , ⟨"brep_vk_pbt_split_edge", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkPbtSplitEdgeSpec, false⟩
  , ⟨"brep_vk_radial_cmp", [i64, i64, i64, i64, i64, i64], [i64], brepVkRadialCmpSpec, false⟩
  , ⟨"brep_vk_pair_pinch_edge", [i64, i64, i64, i64, i64], [i64], brepVkPairPinchEdgeSpec, false⟩
  , ⟨"brep_vk_pair_twins_radial", [i64, i64, i64, i64, i64], [i64],
      brepVkPairTwinsRadialSpec, false⟩
  , ⟨"brep_vk_pbt_polys_to_shell", [i64, i64, i64, i64], [i64], brepVkPbtPolysToShellSpec, false⟩
  ]

end LeanQbe.T.Examples.BRep.Spec
