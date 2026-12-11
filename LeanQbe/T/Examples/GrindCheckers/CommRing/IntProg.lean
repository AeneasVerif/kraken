/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.MonProg
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.GrindCheckers.CommRing.RpnProgElab

/-!
# `GrindCheckers.CommRing.IntProg`: Profile B (General `[CommRing α]` / `Int` + `LcnfC0BigNum`)

Acyclic, `<= 6` args, `0` externs, `0` malloc, `canon3BufAbi`-compatible C0 direct polynomial
normalizer (`Mode 0: RING_EQ`) + opaque-certificate ideal checker (`Mode 1: IDEAL_EQ`,
`Mode 2: IDEAL_UNSAT`) proved sound for ANY `[Lean.Grind.CommRing α]`:

* Tagged `u64` coefficient representation:
  - `(c & 1) == 1`: inline signed 63-bit integer `((i64)c) >> 1 ∈ [-2^62, 2^62 - 1]` (zero
    allocations, zero memory reads; `1ULL` is canonical `0`).
  - `(c & 1) == 0` (`c != 0`): append-only BigNum handle at `off = c >> 1` in `bn_pool` with
    arbitrary-precision base-`2^64` arithmetic via verified `LcnfC0BigNum` (`bn_trim`, `bn_copy`,
    `bn_zero`, `bn_cmp_fixed`, `bn_cmp`, `bn_add`, `bn_sub`, `bn_mul`).
* Workspace layout inside `work[0 .. 2048 + 16 * unit - 1]` (`unit >= 64`):
  - `hdr` (`[0, 2048)`), `pool` (`+0`, `3*unit`), `tmon` (`+3*unit`), `tcoef` (`+4*unit`),
    `tmp_mon` (`+5*unit`), `tmp_coef` (`+6*unit`), `ix` (`+7*unit`), `ix2` (`+8*unit`),
    `bn_pool` (`+9*unit`, `4*unit`), `bn_a` (`+13*unit`), `bn_b` (`+14*unit`), `bn_out`
    (`+15*unit`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.Frontend.C0 LeanQbe.T.LeanLCNF
open Std.ExtHashMap

@[expose] public section

elab_crp_int_core!

/-- Pure-limb subset of `LcnfC0BigNum` (`0` externs, `0` alloc, `0` panic). -/
def crpBnLimbFns : List Fn :=
  [bn_trim, bn_copy, bn_zero, bn_cmp_fixed, bn_cmp, bn_add, bn_sub, bn_mul]

/-- Linked Profile B module: pure-limb `LcnfC0BigNum` + shared `crpMon` + `crpIntCore`
(`0` externs!). -/
def crpIntFns : List Fn := crpBnLimbFns ++ crpMon_fns ++ crpIntCore_fns

def crpIntModule : Module := ⟨crpIntFns, [], [], []⟩

/-! ## Profile B Workspace State Invariant & Contracts -/

/-- Disjoint 12-region decomposition of Profile B's workspace `work` (`2048 + 16 * unit` words). -/
def IntWorkMem (work : BitVec 64) (unit : Nat)
    (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
    (m : Mem 64) : Prop :=
  hdr.length = 2048 ∧
  pool.length = 3 * unit ∧
  tmon.length = unit ∧ tcoef.length = unit ∧
  tmpMon.length = unit ∧ tmpCoef.length = unit ∧
  ix.length = unit ∧ ix2.length = unit ∧
  bnPool.length = 4 * unit ∧
  bnA.length = unit ∧ bnB.length = unit ∧ bnOut.length = unit ∧
  64 ≤ unit ∧ 2048 + 16 * unit < 2 ^ 58 ∧
  (array64 work hdr ⋆
   array64 (work + BitVec.ofNat 64 (8 * 2048)) pool ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 3 * unit))) tmon ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 4 * unit))) tcoef ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 5 * unit))) tmpMon ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 6 * unit))) tmpCoef ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 7 * unit))) ix ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * unit))) ix2 ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 9 * unit))) bnPool ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 13 * unit))) bnA ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 14 * unit))) bnB ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 15 * unit))) bnOut) m

/-- Semantic invariant of Profile B's workspace. -/
def IntStateWf (unit : Nat) (hdr pool tmon tcoef bnPool : List (BitVec 64)) : Prop :=
  let mtop := (hdr.getD 0 0#64).toNat
  let ttop := (hdr.getD 1 0#64).toNat
  let sp := (hdr.getD 2 0#64).toNat
  let nh := (hdr.getD 3 0#64).toNat
  let ns := (hdr.getD 4 0#64).toNat
  let btop := (hdr.getD 7 0#64).toNat
  1 ≤ mtop ∧ mtop ≤ 3 * unit ∧ pool.getD 0 0#64 = 0#64 ∧
  1 ≤ btop ∧ btop ≤ 4 * unit ∧
  ttop ≤ unit ∧ sp ≤ 64 ∧ nh ≤ 256 ∧ ns ≤ 512 ∧
  (∀ k < ttop, MonValid pool mtop (tmon.getD k 0#64).toNat ∧
    CoefValid bnPool btop (tcoef.getD k 0#64)) ∧
  (∀ s < sp, (hdr.getD (64 + s) 0#64).toNat + (hdr.getD (128 + s) 0#64).toNat ≤ ttop ∧
    (hdr.getD (192 + s) 0#64 = 0#64 ∨ hdr.getD (192 + s) 0#64 = 1#64)) ∧
  (∀ h < nh, (hdr.getD (256 + h) 0#64).toNat + (hdr.getD (512 + h) 0#64).toNat ≤ ttop) ∧
  (∀ t < ns, (hdr.getD (768 + t) 0#64).toNat + (hdr.getD (1280 + t) 0#64).toNat ≤ ttop)

/-- Denotation of stack slot `s` in Profile B over ANY `[CommRing α]`. -/
noncomputable def intStkDen {α : Type} [CommRing α] (ctx : Context α)
    (hdr pool tmon tcoef bnPool : List (BitVec 64)) (s : Nat) : α :=
  polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD (64 + s) 0#64).toNat
    (hdr.getD (128 + s) 0#64).toNat)

/-- Denotation of hypothesis `h` in Profile B over ANY `[CommRing α]`. -/
noncomputable def intHypDen {α : Type} [CommRing α] (ctx : Context α)
    (hdr pool tmon tcoef bnPool : List (BitVec 64)) (h : Nat) : α :=
  polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD (256 + h) 0#64).toNat
    (hdr.getD (512 + h) 0#64).toNat)

/-- Denotation of step `t` in Profile B over ANY `[CommRing α]`. -/
noncomputable def intStepDen {α : Type} [CommRing α] (ctx : Context α)
    (hdr pool tmon tcoef bnPool : List (BitVec 64)) (t : Nat) : α :=
  polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD (768 + t) 0#64).toNat
    (hdr.getD (1280 + t) 0#64).toNat)

/-- Ideal soundness invariant across ALL `[CommRing α]`. -/
def IntIdealSound (hdr pool tmon tcoef bnPool : List (BitVec 64)) : Prop :=
  ∀ {α : Type} [CommRing α] (ctx : Context α),
    (∀ h < (hdr.getD 3 0#64).toNat, intHypDen ctx hdr pool tmon tcoef bnPool h = 0) →
    (∀ s < (hdr.getD 2 0#64).toNat,
      hdr.getD (192 + s) 0#64 = 1#64 → intStkDen ctx hdr pool tmon tcoef bnPool s = 0) ∧
    (∀ t < (hdr.getD 4 0#64).toNat, intStepDen ctx hdr pool tmon tcoef bnPool t = 0)

/-- Append-only preservation of pool/terms/bnPool/hyps/steps in Profile B. -/
def IntExtends (hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' : List (BitVec 64)) :
    Prop :=
  let mtop := (hdr.getD 0 0#64).toNat
  let ttop := (hdr.getD 1 0#64).toNat
  let nh := (hdr.getD 3 0#64).toNat
  let ns := (hdr.getD 4 0#64).toNat
  let btop := (hdr.getD 7 0#64).toNat
  mtop ≤ (hdr'.getD 0 0#64).toNat ∧
  ttop ≤ (hdr'.getD 1 0#64).toNat ∧
  btop ≤ (hdr'.getD 7 0#64).toNat ∧
  pool'.take mtop = pool.take mtop ∧
  tmon'.take ttop = tmon.take ttop ∧
  tcoef'.take ttop = tcoef.take ttop ∧
  bnPool'.take btop = bnPool.take btop ∧
  hdr'.getD 3 0#64 = hdr.getD 3 0#64 ∧
  ns ≤ (hdr'.getD 4 0#64).toNat ∧
  (∀ h < nh, hdr'.getD (256 + h) 0#64 = hdr.getD (256 + h) 0#64 ∧
    hdr'.getD (512 + h) 0#64 = hdr.getD (512 + h) 0#64) ∧
  (∀ t < ns, hdr'.getD (768 + t) 0#64 = hdr.getD (768 + t) 0#64 ∧
    hdr'.getD (1280 + t) 0#64 = hdr.getD (1280 + t) 0#64)

/-- List of stack denotations from top (`sp - 1`) down to `0` over ANY `[CommRing α]`. -/
noncomputable def intStkList {α : Type} [CommRing α] (ctx : Context α)
    (hdr pool tmon tcoef bnPool : List (BitVec 64)) : Nat → List α
  | 0 => []
  | s + 1 => intStkDen ctx hdr pool tmon tcoef bnPool s ::
      intStkList ctx hdr pool tmon tcoef bnPool s

/-- Soundness property certified when `crp_int_check_words` / `crp_int_check` returns `1#64`
(holds for ANY `[Lean.Grind.CommRing α]`!). -/
def IntProbValid (pwords : List (BitVec 64)) : Prop :=
  2 ≤ pwords.length ∧
  let w0 := pwords.getD 0 0#64
  let mode := (w0 >>> 32).toNat
  let nExprs := (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat
  let n := wordStream pwords
  (mode = 0 ∧ nExprs = 2 ∧
    ∀ {α : Type} [CommRing α] (ctx : Context α), denoteLhsK ctx n = denoteRhsK ctx n) ∨
  (mode = 1 ∧ 2 ≤ nExprs ∧
    ∀ {α : Type} [CommRing α] (ctx : Context α),
      denoteHypsK ctx (nExprs - 2) n →
      denoteGoalLhsK ctx (nExprs - 2) n = denoteGoalRhsK ctx (nExprs - 2) n) ∨
  (mode = 2 ∧
    ∀ {α : Type} [CommRing α] [IsCharP α 0] (ctx : Context α),
      denoteHypsK ctx nExprs n → False)

/-- Contract for `crp_bn_pack(work, unit, sign, nlimbs)`. -/
def intBnPackSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, sign, nlimbs, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      (sign = 0#64 ∨ sign = 1#64) ∧
      nlimbs.toNat ≤ unit.toNat ∧
      1 ≤ (hdr.getD 7 0#64).toNat ∧ (hdr.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
      ∀ (r : BitVec 64) (hdr' bnPool' : List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool' bnA bnB
          bnOut ⋆ R) mem' →
        (∀ j, j ≠ 7 → hdr'.getD j 0#64 = hdr.getD j 0#64) →
        (hdr.getD 7 0#64).toNat ≤ (hdr'.getD 7 0#64).toNat ∧
        (hdr'.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
        bnPool'.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat →
        (r ≠ 0#64 →
          CoefValid bnPool' (hdr'.getD 7 0#64).toNat r ∧
          coefVal bnPool' r =
            if sign = 1#64 then -(limbsVal (bnOut.take nlimbs.toNat) : Int)
            else (limbsVal (bnOut.take nlimbs.toNat) : Int)) →
        Q (r, ()) mem'

/-- Contract for `crp_bn_unpack(bn_pool, c, dst, cap, sign_out)`. -/
def intBnUnpackSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨bnPoolPtr, c, dst, cap, signOut, ⟨⟩⟩ mem Q _ =>
    ∃ (bnPool dstXs : List (BitVec 64)) (btop : Nat) (sOld : BitVec 64) (R : Mem 64 → Prop),
      (array64 bnPoolPtr bnPool ⋆ array64 dst dstXs ⋆ cell64 signOut sOld ⋆ R) mem ∧
      bnPool.length < 2 ^ 59 ∧ dstXs.length < 2 ^ 59 ∧ cap.toNat ≤ dstXs.length ∧
      CoefValid bnPool btop c ∧
      ∀ (n : BitVec 64) (dstXs' : List (BitVec 64)) (sNew : BitVec 64) (mem' : Mem 64),
        dstXs'.length = dstXs.length →
        (array64 bnPoolPtr bnPool ⋆ array64 dst dstXs' ⋆ cell64 signOut sNew ⋆ R) mem' →
        (n ≠ 0xFFFFFFFFFFFFFFFF#64 →
          n.toNat ≤ cap.toNat ∧ (sNew = 0#64 ∨ sNew = 1#64) ∧
          (if sNew = 1#64 then -(limbsVal (dstXs'.take n.toNat) : Int)
           else (limbsVal (dstXs'.take n.toNat) : Int)) = coefVal bnPool c) →
        Q (n, ()) mem'

/-- Contract for `crp_int_neg(work, unit, a)`. -/
def intNegSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨work, unit, a, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      1 ≤ (hdr.getD 7 0#64).toNat ∧ (hdr.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
      CoefValid bnPool (hdr.getD 7 0#64).toNat a ∧
      ∀ (r : BitVec 64) (hdr' bnPool' bnOut' : List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool' bnA bnB
          bnOut' ⋆ R) mem' →
        (∀ j, j ≠ 7 → hdr'.getD j 0#64 = hdr.getD j 0#64) →
        (hdr.getD 7 0#64).toNat ≤ (hdr'.getD 7 0#64).toNat →
        (hdr'.getD 7 0#64).toNat ≤ 4 * unit.toNat →
        bnPool'.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat →
        (r ≠ 0#64 →
          CoefValid bnPool' (hdr'.getD 7 0#64).toNat r ∧
          coefVal bnPool' r = - coefVal bnPool a) →
        Q (r, ()) mem'

/-- Contract for `crp_int_add(work, unit, a, b)`. -/
def intAddSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, a, b, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      1 ≤ (hdr.getD 7 0#64).toNat ∧ (hdr.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
      CoefValid bnPool (hdr.getD 7 0#64).toNat a ∧
      CoefValid bnPool (hdr.getD 7 0#64).toNat b ∧
      ∀ (r : BitVec 64) (hdr' bnPool' bnA' bnB' bnOut' : List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool' bnA' bnB'
          bnOut' ⋆ R) mem' →
        (∀ j, j ≠ 7 → j ≠ 8 → j ≠ 9 → j ≠ 14 → j ≠ 15 → hdr'.getD j 0#64 = hdr.getD j 0#64) →
        (hdr.getD 7 0#64).toNat ≤ (hdr'.getD 7 0#64).toNat →
        (hdr'.getD 7 0#64).toNat ≤ 4 * unit.toNat →
        bnPool'.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat →
        (r ≠ 0#64 →
          CoefValid bnPool' (hdr'.getD 7 0#64).toNat r ∧
          coefVal bnPool' r = coefVal bnPool a + coefVal bnPool b) →
        Q (r, ()) mem'

/-- Contract for `crp_int_mul(work, unit, a, b)`. -/
def intMulSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, a, b, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      1 ≤ (hdr.getD 7 0#64).toNat ∧ (hdr.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
      CoefValid bnPool (hdr.getD 7 0#64).toNat a ∧
      CoefValid bnPool (hdr.getD 7 0#64).toNat b ∧
      ∀ (r : BitVec 64) (hdr' bnPool' bnA' bnB' bnOut' : List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool' bnA' bnB'
          bnOut' ⋆ R) mem' →
        (∀ j, j ≠ 7 → j ≠ 8 → j ≠ 9 → j ≠ 14 → j ≠ 15 → hdr'.getD j 0#64 = hdr.getD j 0#64) →
        (hdr.getD 7 0#64).toNat ≤ (hdr'.getD 7 0#64).toNat →
        (hdr'.getD 7 0#64).toNat ≤ 4 * unit.toNat →
        bnPool'.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat →
        (r ≠ 0#64 →
          CoefValid bnPool' (hdr'.getD 7 0#64).toNat r ∧
          coefVal bnPool' r = coefVal bnPool a * coefVal bnPool b) →
        Q (r, ()) mem'

/-- Contract for `crp_int_copy_terms(tmon, tcoef, tmp_mon, tmp_coef, base, k)`. -/
def intCopyTermsSpec : Spec [i64, i64, i64, i64, i64, i64] [] := crpCopyTermsSpec

/-- Contract for `crp_int_scan_group(work, unit, base, n, i)`. -/
def intScanGroupSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, base, n, i, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (mtop : Nat) (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      mtop ≤ pool.length ∧
      1 ≤ (hdr.getD 7 0#64).toNat ∧ (hdr.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
      base.toNat + n.toNat ≤ unit.toNat ∧
      i.toNat < n.toNat ∧
      (∀ u < n.toNat, (ix.getD u 0#64).toNat < n.toNat) ∧
      (∀ u < n.toNat, MonValid pool mtop (tmon.getD (base.toNat + u) 0#64).toNat ∧
        CoefValid bnPool (hdr.getD 7 0#64).toNat (tcoef.getD (base.toNat + u) 0#64)) ∧
      ∀ (j : BitVec 64) (hdr' bnPool' bnA' bnB' bnOut' : List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool' bnA' bnB'
          bnOut' ⋆ R) mem' →
        (∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 →
          hdr'.getD u 0#64 = hdr.getD u 0#64) →
        (hdr.getD 7 0#64).toNat ≤ (hdr'.getD 7 0#64).toNat →
        (hdr'.getD 7 0#64).toNat ≤ 4 * unit.toNat →
        bnPool'.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat →
        (j ≠ 0#64 →
          i.toNat < j.toNat ∧ j.toNat ≤ n.toNat ∧
          MonValid pool mtop (hdr'.getD 14 0#64).toNat ∧
          CoefValid bnPool' (hdr'.getD 7 0#64).toNat (hdr'.getD 15 0#64) ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            coefVal bnPool' (hdr'.getD 15 0#64) •
              monWordsDen ctx (monSlice pool (hdr'.getD 14 0#64).toNat) +
              polyDenB ctx pool bnPool' (((ix.take n.toNat).drop j.toNat).map fun idx =>
                (tmon.getD (base.toNat + idx.toNat) 0#64,
                 tcoef.getD (base.toNat + idx.toNat) 0#64)) =
            polyDenB ctx pool bnPool (((ix.take n.toNat).drop i.toNat).map fun idx =>
              (tmon.getD (base.toNat + idx.toNat) 0#64,
               tcoef.getD (base.toNat + idx.toNat) 0#64)))) →
        Q (j, ()) mem'

/-- Contract for `crp_int_combine(work, unit, base, n)`. Returns `k + 1` on success, `0` on OOM. -/
def intCombineSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, base, n, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (mtop : Nat) (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      mtop ≤ pool.length ∧
      1 ≤ (hdr.getD 7 0#64).toNat ∧ (hdr.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
      base.toNat + n.toNat ≤ unit.toNat ∧
      (∀ j < n.toNat, MonValid pool mtop (tmon.getD (base.toNat + j) 0#64).toNat ∧
        CoefValid bnPool (hdr.getD 7 0#64).toNat (tcoef.getD (base.toNat + j) 0#64)) ∧
      ∀ (kp1 : BitVec 64) (hdr' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
          List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ R) mem' →
        (∀ j, j ≠ 7 → j ≠ 8 → j ≠ 9 → j ≠ 14 → j ≠ 15 → hdr'.getD j 0#64 = hdr.getD j 0#64) →
        (hdr.getD 7 0#64).toNat ≤ (hdr'.getD 7 0#64).toNat →
        (hdr'.getD 7 0#64).toNat ≤ 4 * unit.toNat →
        bnPool'.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat →
        tmon'.take base.toNat = tmon.take base.toNat →
        tcoef'.take base.toNat = tcoef.take base.toNat →
        (kp1 ≠ 0#64 →
          let k := kp1.toNat - 1
          1 ≤ kp1.toNat ∧ k ≤ n.toNat ∧
          (∀ j < k, MonValid pool mtop (tmon'.getD (base.toNat + j) 0#64).toNat ∧
            CoefValid bnPool' (hdr'.getD 7 0#64).toNat (tcoef'.getD (base.toNat + j) 0#64)) ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            polyDenB ctx pool bnPool' (polySlice tmon' tcoef' base.toNat k) =
              polyDenB ctx pool bnPool (polySlice tmon tcoef base.toNat n.toNat))) →
        Q (kp1, ()) mem'

/-- Contract for `crp_int_op_neg(work, unit)`. -/
def intOpNegSpec : Spec [i64, i64] [i64] :=
  fun ⟨work, unit, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      ∀ (r : BitVec 64) (hdr' tmon' tcoef' bnPool' bnOut' : List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool tmon' tcoef' tmpMon tmpCoef ix ix2 bnPool' bnA bnB
          bnOut' ⋆ R) mem' →
        (r ≠ 0#64 →
          1 ≤ (hdr.getD 2 0#64).toNat ∧
          IntStateWf unit.toNat hdr' pool tmon' tcoef' bnPool' ∧
          IntIdealSound hdr' pool tmon' tcoef' bnPool' ∧
          IntExtends hdr pool tmon tcoef bnPool hdr' pool tmon' tcoef' bnPool' ∧
          hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
          hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
          CrpStkPres hdr hdr' ((hdr.getD 2 0#64).toNat - 1) ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            intStkDen ctx hdr' pool tmon' tcoef' bnPool' ((hdr.getD 2 0#64).toNat - 1) =
              - intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1))) →
        Q (r, ()) mem'

/-- Contract for `crp_int_op_addsub(work, unit, neg_b)`. -/
def intOpAddSubSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨work, unit, neg_b, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      ∀ (r : BitVec 64)
        (hdr' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' : List (BitVec 64))
        (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ R) mem' →
        (r ≠ 0#64 →
          2 ≤ (hdr.getD 2 0#64).toNat ∧
          IntStateWf unit.toNat hdr' pool tmon' tcoef' bnPool' ∧
          IntIdealSound hdr' pool tmon' tcoef' bnPool' ∧
          IntExtends hdr pool tmon tcoef bnPool hdr' pool tmon' tcoef' bnPool' ∧
          (hdr'.getD 2 0#64).toNat = (hdr.getD 2 0#64).toNat - 1 ∧
          hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
          CrpStkPres hdr hdr' ((hdr.getD 2 0#64).toNat - 2) ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            intStkDen ctx hdr' pool tmon' tcoef' bnPool' ((hdr.getD 2 0#64).toNat - 2) =
              if neg_b ≠ 0#64 then
                intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 2) -
                  intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1)
              else
                intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 2) +
                  intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1))) →
        Q (r, ()) mem'

/-- Contract for `crp_int_mul_row(work, unit, ma, ca, bbase, blen)`. -/
def intMulRowSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, ma, ca, bbase, blen, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      let mtop := (hdr.getD 0 0#64).toNat
      let ttop := (hdr.getD 1 0#64).toNat
      let btop := (hdr.getD 7 0#64).toNat
      let cnt := (hdr.getD 14 0#64).toNat
      1 ≤ mtop ∧ mtop ≤ 3 * unit.toNat ∧ pool.getD 0 0#64 = 0#64 ∧
      1 ≤ btop ∧ btop ≤ 4 * unit.toNat ∧
      ttop + cnt ≤ unit.toNat ∧
      bbase.toNat + blen.toNat ≤ ttop ∧
      MonValid pool mtop ma.toNat ∧ CoefValid bnPool btop ca ∧
      (∀ k < ttop + cnt, MonValid pool mtop (tmon.getD k 0#64).toNat ∧
        CoefValid bnPool btop (tcoef.getD k 0#64)) ∧
      ∀ (r : BitVec 64)
        (hdr' pool' tmon' tcoef' bnPool' bnA' bnB' bnOut' : List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon tmpCoef ix ix2 bnPool' bnA' bnB'
          bnOut' ⋆ R) mem' →
        (r ≠ 0#64 →
          let mtop' := (hdr'.getD 0 0#64).toNat
          let btop' := (hdr'.getD 7 0#64).toNat
          let cnt' := (hdr'.getD 14 0#64).toNat
          (∀ u, u ≠ 0 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 →
            hdr'.getD u 0#64 = hdr.getD u 0#64) ∧
          mtop ≤ mtop' ∧ mtop' ≤ 3 * unit.toNat ∧ pool'.take mtop = pool.take mtop ∧
          btop ≤ btop' ∧ btop' ≤ 4 * unit.toNat ∧ bnPool'.take btop = bnPool.take btop ∧
          cnt ≤ cnt' ∧ ttop + cnt' ≤ unit.toNat ∧
          tmon'.take (ttop + cnt) = tmon.take (ttop + cnt) ∧
          tcoef'.take (ttop + cnt) = tcoef.take (ttop + cnt) ∧
          (∀ k < ttop + cnt', MonValid pool' mtop' (tmon'.getD k 0#64).toNat ∧
            CoefValid bnPool' btop' (tcoef'.getD k 0#64)) ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            polyDenB ctx pool' bnPool' (polySlice tmon' tcoef' ttop cnt') =
              polyDenB ctx pool bnPool (polySlice tmon tcoef ttop cnt) +
                (coefVal bnPool ca • monWordsDen ctx (monSlice pool ma.toNat)) *
                  polyDenB ctx pool bnPool (polySlice tmon tcoef bbase.toNat blen.toNat))) →
        Q (r, ()) mem'

/-- Contract for `crp_int_mul_slices(work, unit, abase, alen, bbase, blen)`. -/
def intMulSlicesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, abase, alen, bbase, blen, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      abase.toNat + alen.toNat ≤ (hdr.getD 1 0#64).toNat ∧
      bbase.toNat + blen.toNat ≤ (hdr.getD 1 0#64).toNat ∧
      ∀ (r : BitVec 64)
        (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
          List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ R) mem' →
        (r ≠ 0#64 →
          IntStateWf unit.toNat hdr' pool' tmon' tcoef' bnPool' ∧
          IntIdealSound hdr' pool' tmon' tcoef' bnPool' ∧
          IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' ∧
          hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
          hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
          CrpStkPres hdr hdr' (hdr.getD 2 0#64).toNat ∧
          (∀ u, 10 ≤ u → u ≤ 13 → hdr'.getD u 0#64 = hdr.getD u 0#64) ∧
          (hdr'.getD 5 0#64).toNat + (hdr'.getD 6 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            polyDenB ctx pool' bnPool' (polySlice tmon' tcoef' (hdr'.getD 5 0#64).toNat
              (hdr'.getD 6 0#64).toNat) =
            polyDenB ctx pool bnPool (polySlice tmon tcoef abase.toNat alen.toNat) *
              polyDenB ctx pool bnPool (polySlice tmon tcoef bbase.toNat blen.toNat))) →
        Q (r, ()) mem'

/-- Contract for `crp_int_pow_step(work, unit, e)`. -/
def intPowStepSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨work, unit, e, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      0 < e.toNat ∧
      (hdr.getD 10 0#64).toNat + (hdr.getD 11 0#64).toNat ≤ (hdr.getD 1 0#64).toNat ∧
      (hdr.getD 12 0#64).toNat + (hdr.getD 13 0#64).toNat ≤ (hdr.getD 1 0#64).toNat ∧
      ∀ (r : BitVec 64)
        (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
          List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ R) mem' →
        (r ≠ 0#64 →
          IntStateWf unit.toNat hdr' pool' tmon' tcoef' bnPool' ∧
          IntIdealSound hdr' pool' tmon' tcoef' bnPool' ∧
          IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' ∧
          hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
          hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
          CrpStkPres hdr hdr' (hdr.getD 2 0#64).toNat ∧
          (hdr'.getD 10 0#64).toNat + (hdr'.getD 11 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
          (hdr'.getD 12 0#64).toNat + (hdr'.getD 13 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            let res0 := polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 10 0#64).toNat
              (hdr.getD 11 0#64).toNat)
            let cur0 := polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 12 0#64).toNat
              (hdr.getD 13 0#64).toNat)
            let res1 := polyDenB ctx pool' bnPool' (polySlice tmon' tcoef' (hdr'.getD 10 0#64).toNat
              (hdr'.getD 11 0#64).toNat)
            let cur1 := polyDenB ctx pool' bnPool' (polySlice tmon' tcoef' (hdr'.getD 12 0#64).toNat
              (hdr'.getD 13 0#64).toNat)
            res1 * cur1 ^ (e.toNat / 2) = res0 * cur0 ^ e.toNat)) →
        Q (r, ()) mem'

/-- Contract for `crp_int_op_pow(work, unit, exp)`. -/
def intOpPowSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨work, unit, exp, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      ∀ (r : BitVec 64)
        (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
          List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ R) mem' →
        (r ≠ 0#64 →
          1 ≤ (hdr.getD 2 0#64).toNat ∧
          IntStateWf unit.toNat hdr' pool' tmon' tcoef' bnPool' ∧
          IntIdealSound hdr' pool' tmon' tcoef' bnPool' ∧
          IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' ∧
          hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
          hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
          CrpStkPres hdr hdr' ((hdr.getD 2 0#64).toNat - 1) ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            intStkDen ctx hdr' pool' tmon' tcoef' bnPool' ((hdr.getD 2 0#64).toNat - 1) =
              (intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1)) ^
                exp.toNat)) →
        Q (r, ()) mem'

/-- Contract for `crp_int_eval_step(work, unit, w, allow_cert)`. -/
def intEvalStepSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, w, allow_cert, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      ∀ (r : BitVec 64)
        (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
          List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ R) mem' →
        (r ≠ 0#64 →
          IntStateWf unit.toNat hdr' pool' tmon' tcoef' bnPool' ∧
          IntIdealSound hdr' pool' tmon' tcoef' bnPool' ∧
          IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' ∧
          (allow_cert = 0#64 →
            hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
            ∀ {α : Type} [CommRing α] (ctx : Context α),
              intStkList ctx hdr' pool' tmon' tcoef' bnPool' (hdr'.getD 2 0#64).toNat =
                rpnStepK ctx w.toNat
                  (intStkList ctx hdr pool tmon tcoef bnPool (hdr.getD 2 0#64).toNat))) →
        Q (r, ()) mem'

/-- Contract for `crp_int_eval_rpn(work, unit, code, len, allow_cert)`. -/
def intEvalRpnSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, code, len, allow_cert, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut cs : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        array64 code cs ⋆ R) mem ∧
      len.toNat ≤ cs.length ∧ cs.length < 2 ^ 59 ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      ∀ (r : BitVec 64)
        (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
          List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ array64 code cs ⋆ R) mem' →
        (r ≠ 0#64 →
          IntStateWf unit.toNat hdr' pool' tmon' tcoef' bnPool' ∧
          IntIdealSound hdr' pool' tmon' tcoef' bnPool' ∧
          IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' ∧
          (allow_cert = 0#64 →
            hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
            ∀ {α : Type} [CommRing α] (ctx : Context α),
              intStkList ctx hdr' pool' tmon' tcoef' bnPool' (hdr'.getD 2 0#64).toNat =
                rpnLoopK ctx len.toNat (wordStream cs)
                  (intStkList ctx hdr pool tmon tcoef bnPool (hdr.getD 2 0#64).toNat))) →
        Q (r, ()) mem'

/-- Contract for `crp_int_load_hyps(prob, pwords, work, unit, m)`. -/
def intLoadHypsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, pwords, work, unit, m, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ps : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        array64 prob ps ⋆ R) mem ∧
      ps.length = pwords.toNat ∧ ps.length < 2 ^ 58 ∧ 2 ≤ ps.length ∧
      m.toNat ≤ 256 ∧
      hdr.getD 2 0#64 = 0#64 ∧ hdr.getD 3 0#64 = 0#64 ∧ hdr.getD 4 0#64 = 0#64 ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      ∀ (pos : BitVec 64)
        (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
          List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ array64 prob ps ⋆ R) mem' →
        (pos ≠ 0#64 →
          pos.toNat ≤ ps.length ∧
          IntStateWf unit.toNat hdr' pool' tmon' tcoef' bnPool' ∧
          IntIdealSound hdr' pool' tmon' tcoef' bnPool' ∧
          hdr'.getD 2 0#64 = 0#64 ∧
          hdr'.getD 3 0#64 = m ∧
          skipExprsK m.toNat (probBody (wordStream ps)) = wordStream (ps.drop pos.toNat) ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            denoteHypsK ctx m.toNat (wordStream ps) →
            ∀ h < m.toNat, intHypDen ctx hdr' pool' tmon' tcoef' bnPool' h = 0)) →
        Q (pos, ()) mem'

/-- Contract for `crp_int_eval_diff(prob, pwords, work, unit, pos)`. -/
def intEvalDiffSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, pwords, work, unit, pos, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ps : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        array64 prob ps ⋆ R) mem ∧
      ps.length = pwords.toNat ∧ ps.length < 2 ^ 58 ∧
      hdr.getD 2 0#64 = 0#64 ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      ∀ (r : BitVec 64)
        (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
          List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ array64 prob ps ⋆ R) mem' →
        (r ≠ 0#64 →
          IntStateWf unit.toNat hdr' pool' tmon' tcoef' bnPool' ∧
          IntIdealSound hdr' pool' tmon' tcoef' bnPool' ∧
          IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' ∧
          hdr'.getD 2 0#64 = 1#64 ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            intStkDen ctx hdr' pool' tmon' tcoef' bnPool' 0 =
              denoteHeadExprK ctx (wordStream (ps.drop pos.toNat)) -
                denoteHeadExprK ctx (skipOneExprK (wordStream (ps.drop pos.toNat))))) →
        Q (r, ()) mem'

/-- Contract for `crp_int_check_cert_eq(cert, cwords, work, unit)`. -/
def intCheckCertEqSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨cert, cwords, work, unit, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut cs : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        array64 cert cs ⋆ R) mem ∧
      cs.length = cwords.toNat ∧ cs.length < 2 ^ 58 ∧
      hdr.getD 2 0#64 = 1#64 ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      ∀ (r : BitVec 64)
        (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
          List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ array64 cert cs ⋆ R) mem' →
        (r = 1#64 →
          ∀ {α : Type} [CommRing α] (ctx : Context α),
            (∀ h < (hdr.getD 3 0#64).toNat, intHypDen ctx hdr pool tmon tcoef bnPool h = 0) →
            intStkDen ctx hdr pool tmon tcoef bnPool 0 = 0) →
        Q (r, ()) mem'

/-- Contract for `crp_int_check_cert_unsat(cert, cwords, work, unit)`. -/
def intCheckCertUnsatSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨cert, cwords, work, unit, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut cs : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        array64 cert cs ⋆ R) mem ∧
      cs.length = cwords.toNat ∧ cs.length < 2 ^ 58 ∧
      hdr.getD 2 0#64 = 0#64 ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      ∀ (r : BitVec 64)
        (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
          List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ array64 cert cs ⋆ R) mem' →
        (r = 1#64 →
          ∀ {α : Type} [CommRing α] [IsCharP α 0] (ctx : Context α),
            (∀ h < (hdr.getD 3 0#64).toNat, intHypDen ctx hdr pool tmon tcoef bnPool h = 0) →
            False) →
        Q (r, ()) mem'

/-- Contract for `crp_int_check_words`. -/
def intCheckWordsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  crpCheckWordsSpec IntProbValid

/-- Byte-buffer `canon3BufAbi` contract for `crp_int_check`. -/
def intCheckSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  crpCheckSpec IntProbValid

end

end LeanQbe.T.Examples.GrindCheckers.CommRing
