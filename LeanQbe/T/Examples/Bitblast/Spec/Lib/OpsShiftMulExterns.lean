/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Hdr
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Predicates & Localized Extern Specs for `OpsShiftMul` (`Spec.Lib.OpsShiftMulExterns`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref

/-- Framing predicate: `h2` agrees with `h1` on every `BVHdr` field except `aig_len`,
`lits_len`, and `oom`. -/
abbrev BVHdrState.OpsFrame (h1 h2 : BVHdrState) : Prop :=
  Modifies [.aig_len, .lits_len, .oom] h1 h2

namespace OpsShiftMul

/-- Exact runtime slice validity check matching `OpsCore.bv_slice_ok(h, off, w)`. -/
@[expose] def sliceOkBool (hdr : BVHdrState) (off w : BitVec 32) : Bool :=
  decide (hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
    (0 < w.toNat → hdr.lits_ptr ≠ 0#64) ∧
    off.toNat ≤ hdr.lits_len.toNat ∧
    w.toNat ≤ hdr.lits_len.toNat - off.toNat)

/-- Well-formedness of a `w`-literal slice at `litsPool[off ..< off + w]` with respect to `g`. -/
@[expose] def SliceLitsWf (g : Aig) (litsPool : List (BitVec 32)) (off w : Nat) : Prop :=
  ∀ j < w, ((litsPool.getD (off + j) 0#32) >>> 1).toNat < g.A + 1 + g.nodes.size

/-- Variable-shift bitvector semantics indexed by C0 opcode (`19` = shl, `20` = ushr, `21` =
ashr). -/
@[expose]
def bvShiftSem (op : BitVec 32) {w nw : Nat} (va : BitVec w) (vb : BitVec nw) : BitVec w :=
  if op = 19#32 then va <<< vb
  else if op = 20#32 then va >>> vb
  else va.sshiftRight' vb

/-- Shared canonical body for binary AIG-allocating `lits`-slice operations taking `(h, aOff,
aw, bOff, bw)` with opcode check `opOk`, input WF guard, and output semantic combinator `sem`. -/
@[expose] def bvBlastBinOpSpecBody (h : BitVec 64) (aOff aw bOff bw : BitVec 32) (opOk : Bool)
    (sem : BitVec aw.toNat → BitVec bw.toNat → BitVec aw.toNat)
    (requireOk : Bool) (m : Mem 64) (Q : Post [i32]) : Prop :=
  ∃ (hdr : BVHdrState) (g : Aig) (aigWords : List (BitVec 64))
    (htSlots litsPool : List (BitVec 32)) (R : Mem 64 → Prop),
    AigInv hdr g aigWords htSlots ∧
    litsPool.length = hdr.lits_cap.toNat ∧
    (requireOk = true →
      hdr.oom = 0#32 ∧ opOk = true ∧
      sliceOkBool hdr aOff aw = true ∧ sliceOkBool hdr bOff bw = true) ∧
    (hdr.oom = 0#32 → opOk = true → sliceOkBool hdr aOff aw = true →
      sliceOkBool hdr bOff bw = true →
      SliceLitsWf g litsPool aOff.toNat aw.toNat ∧
      SliceLitsWf g litsPool bOff.toNat bw.toNat) ∧
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
      array (t := i32) hdr.ht_ptr htSlots ⋆
      array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
    ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig)
      (aigWords' : List (BitVec 64)) (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
      hdr.OpsFrame hdr' →
      g ≤ g' →
      AigInv hdr' g' aigWords' htSlots' →
      litsPool'.length = litsPool.length →
      hdr.lits_len.toNat ≤ hdr'.lits_len.toNat →
      (hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
        hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat) →
      (∀ p < hdr.lits_len.toNat, litsPool'.getD p 0#32 = litsPool.getD p 0#32) →
      (hdr.oom ≠ 0#32 ∨ opOk = false ∨
        sliceOkBool hdr aOff aw = false ∨ sliceOkBool hdr bOff bw = false →
        hdr'.oom ≠ 0#32) →
      (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
      (hdr'.oom = 0#32 →
        hdr.oom = 0#32 ∧ opOk = true ∧
        sliceOkBool hdr aOff aw = true ∧ sliceOkBool hdr bOff bw = true ∧
        ret = hdr.lits_len ∧
        hdr'.lits_len = hdr.lits_len + aw ∧
        SliceLitsWf g' litsPool' ret.toNat aw.toNat ∧
        ∀ (ρ : Nat → Bool) (va : BitVec aw.toNat) (vb : BitVec bw.toNat),
          SliceDenotes g ρ (litsSlice litsPool aOff.toNat aw.toNat) va →
          SliceDenotes g ρ (litsSlice litsPool bOff.toNat bw.toNat) vb →
          SliceDenotes g' ρ (litsSlice litsPool' ret.toNat aw.toNat) (sem va vb)) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
        array (t := i32) hdr'.ht_ptr htSlots' ⋆
        array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
      Q (ret, ⟨⟩) m'

/-- Shared canonical spec body for pure `lits`-reindexing operators (`replicate`, `rotl`, `rotr`,
`ashrc`, `reverse`). -/
@[expose] def bvLitsPureOpBody (h : BitVec 64) (ok : BVHdrState → Bool) (outW : BitVec 32)
    (idxFn : Nat → Nat) (m : Mem 64) (Q : Post [i32]) : Prop :=
  ∃ (hdr : BVHdrState) (litsPool : List (BitVec 32)) (R : Mem 64 → Prop),
    litsPool.length = hdr.lits_cap.toNat ∧
    (bvHdrMem h hdr ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
    ∀ (ret : BitVec 32) (hdr' : BVHdrState) (litsPool' : List (BitVec 32)) (m' : Mem 64),
      hdr.OpsFrame hdr' →
      hdr'.aig_len = hdr.aig_len →
      litsPool'.length = litsPool.length →
      (∀ p < hdr.lits_len.toNat, litsPool'.getD p 0#32 = litsPool.getD p 0#32) →
      (ok hdr = true →
        hdr'.oom = 0#32 ∧
        ret = hdr.lits_len ∧
        hdr'.lits_len = hdr.lits_len + outW ∧
        ∀ j < outW.toNat,
          litsPool'.getD (ret.toNat + j) 0#32 = litsPool.getD (idxFn j) 0#32) →
      (ok hdr = false →
        hdr'.oom = 1#32 ∧
        hdr'.lits_len = hdr.lits_len ∧
        ret = 0xFFFFFFFF#32 ∧
        litsPool' = litsPool) →
      (bvHdrMem h hdr' ⋆ array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
      Q (ret, ⟨⟩) m'

/-- Canonical spec for extern `bv_slice_ok(h, off, w)`. -/
@[expose] def smBvSliceOkSpec : Spec [i64, i32, i32] [.bool] :=
  fun ⟨h, off, w, ⟨⟩⟩ m Q _X =>
    ∃ (hdr : BVHdrState) (R : Mem 64 → Prop),
      (bvHdrMem h hdr ⋆ R) m ∧ Q (sliceOkBool hdr off w, ⟨⟩) m

theorem smBvSliceOkSpec_xfree : smBvSliceOkSpec.XFree := fun _ _ _ _ _ h => h

/-- Canonical spec for extern `bv_blast_add(h, a_off, b_off, w)`. -/
@[expose] def smBvBlastAddSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨h, aOff, bOff, w, ⟨⟩⟩ m Q _X =>
    bvBlastBinOpSpecBody h aOff w bOff w true (· + ·) true m Q

theorem smBvBlastAddSpec_xfree : smBvBlastAddSpec.XFree := fun _ _ _ _ _ h => h

end OpsShiftMul
end LeanQbe.T.Examples.Bitblast.Spec
end
