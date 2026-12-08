/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.NatGcdKernel
public import LeanQbe.T.FastInterp.NatDivKernelLemmas
public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.FastInterp.LayoutLemmas
public import LeanQbe.T.FastInterp.SlotAllocLemmas
public import LeanQbe.T.FastInterp.FuseLemmas
public import LeanQbe.T.FastInterp.CodeLemmas
public import LeanQbe.T.FastInterp.CompileSoundCall
public import LeanQbe.T.FastInterp.VMLemmas
public import LeanQbe.T.FastInterp.CallBankLiveLemmas
public import LeanQbe.T.FastInterp.FrameLemmas
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_gcd
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.InterpArenaBytes
import LeanQbe.T.OpsLemmas

/-!
# Soundness & Refinement Proofs for `NatGcdKernel` (`LeanQbe.T.FastInterp.NatGcdKernelLemmas`)

Full `<= std3` (`0` sorry, `0` warnings) soundness proofs for `LeanQbe.T.FastInterp.NatGcdKernel`
matching `bnNatGcdSpec` (`LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_gcd`) and post-Lehmer
`bn_nat_gcd`:

1. **Multi-limb `Nat.gcd` codec specs**: `natGcdLimbLen_eq_limbLenNat`, `natGcdLimbs_eq`,
   `natGcdWriteLimbsFast_spec`, `natGcdMemFast_size`, `natGcdGuardFast_of_natGcdMemFast`.
2. **Operand decoding & linear-memory refinement**: `decodeNatArgFast_eq_of_natRep`,
   `natGcdMemFast_refines_bnNatGcdSpec` (proving exact separation-logic refinement of
   `bnNatGcdSpec` across both unboxed scalar `< 2^63` and deterministic bump-allocated MPZ
   `≥ 2^63` results).
3. **`BnNatGcdAt`, pipeline transport & call-closure structural recognition**:
   `bnNatGcdAt_of_module` (reusing `bn_nat_gcd_wp` via `ModuleOk` + `compile_sound`),
   `bnNatGcdAt_slotAlloc`, `bnNatGcdAt_fuse`, and `bnNatGcdAt_of_checkBnNatGcdClosure`
   (supporting multi-function closed call graphs such as Lehmer `bn_nat_gcd`'s 7-fn closure in
   `bignumFiOptMod`).
4. **Whole-function `VM.stepSafe` & `CallBank` (`PackStateRel`) refinement**:
   `natGcdKernelStep_sound`, `natGcdBankStep_sound`, and `natGcdBankStep_refines` (clean
   `dirtyOk = false` and liveness-gated `dirtyOk = true` with `checkEntryArgsLive P fnIdx 3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open NatDivImpl

/-! ## 1. Multi-Limb `Nat.gcd` Primitive Specs & Size Preservation -/

/-- `natGcdLimbLen` agrees definitionally with `Runtime.Ref.limbLenNat`. -/
public theorem natGcdLimbLen_eq_limbLenNat (n : Nat) :
    natGcdLimbLen n = limbLenNat n := rfl

/-- `natGcdLimbs` computes exact `Nat.gcd` of the two `baLimbs` interpretations. -/
public theorem natGcdLimbs_eq (mem : ByteArray) (hsz : mem.size < USize.size)
    (a : USize) (na : Nat) (ha : a.toNat + na * 8 ≤ mem.size)
    (b : USize) (nb : Nat) (hb : b.toNat + nb * 8 ≤ mem.size) :
    natGcdLimbs mem hsz a na ha b nb hb =
      Nat.gcd (limbsVal (baLimbs mem a.toNat na)) (limbsVal (baLimbs mem b.toNat nb)) := by
  unfold natGcdLimbs
  rw [decodeLimbsLE_eq_limbsVal, decodeLimbsLE_eq_limbsVal]

private theorem natGcdWriteLimbsFast_size {mem mem' : ByteArray} (hsz : mem.size < USize.size)
    {a na b nb out outCap tgU : UInt64}
    (h : natGcdWriteLimbsFast mem hsz a na b nb out outCap = some (tgU, mem')) :
    mem'.size = mem.size := by
  unfold natGcdWriteLimbsFast at h
  split at h; rotate_left; cases h
  split at h; rotate_left; cases h
  split at h; rotate_left; cases h
  dsimp only at h
  split at h; rotate_left; cases h
  split at h; rotate_left; cases h
  split at h; rotate_left; cases h
  split at h; rotate_left; cases h
  split at h; rotate_left; cases h
  cases h; exact (encodeLimbsLEAux ..).2

/-- Functional specification of `natGcdWriteLimbsFast`: writes canonical `natToLimbs g tg`
at `out` with `tg = limbLenNat g`, preserving `mem.size` and every byte outside
`[out, out + 8 * tg)`. -/
public theorem natGcdWriteLimbsFast_spec {mem mem' : ByteArray} (hsz : mem.size < USize.size)
    {a na b nb out outCap tgU : UInt64}
    (h : natGcdWriteLimbsFast mem hsz a na b nb out outCap = some (tgU, mem')) :
    let g := Nat.gcd (limbsVal (baLimbs mem a.toNat na.toNat))
                     (limbsVal (baLimbs mem b.toNat nb.toNat))
    mem'.size = mem.size ∧
    tgU.toNat = limbLenNat g ∧
    baLimbs mem' out.toNat tgU.toNat = natToLimbs g tgU.toNat ∧
    limbsVal (baLimbs mem' out.toNat tgU.toNat) = g ∧
    (∀ j (hj : j < mem'.size),
      ¬(out.toNat ≤ j ∧ j < out.toNat + tgU.toNat * 8) →
      mem'[j]'hj = mem[j]'(by rw [← natGcdWriteLimbsFast_size hsz h]; exact hj)) := by
  have hszMem := natGcdWriteLimbsFast_size hsz h
  unfold natGcdWriteLimbsFast at h
  split at h; rotate_left; cases h
  next hna =>
  split at h; rotate_left; cases h
  next hnb =>
  split at h; rotate_left; cases h
  next hoc =>
  dsimp only at h
  split at h; rotate_left; cases h
  next ha =>
  split at h; rotate_left; cases h
  next hb =>
  split at h; rotate_left; cases h
  next ho =>
  split at h; rotate_left; cases h
  split at h; rotate_left; cases h
  next htg =>
  cases h
  have haN := natGcd_rangeInBounds_nat hsz ha
  have hbN := natGcd_rangeInBounds_nat hsz hb
  have hoN := natGcd_rangeInBounds_nat hsz ho
  have hoFit : out.toUSize.toNat + outCap.toNat * 8 ≤ mem.size := by
    rw [hoN.1, ← natGcd_shl3_lt_2p28 hoc]; exact hoN.2
  have haFit : a.toUSize.toNat + na.toNat * 8 ≤ mem.size := by
    rw [haN.1, ← natGcd_shl3_lt_2p28 hna]; exact haN.2
  have hbFit : b.toUSize.toNat + nb.toNat * 8 ≤ mem.size := by
    rw [hbN.1, ← natGcd_shl3_lt_2p28 hnb]; exact hbN.2
  have hgEq : natGcdLimbs mem hsz a.toUSize na.toNat haFit b.toUSize nb.toNat hbFit =
      Nat.gcd (limbsVal (baLimbs mem a.toNat na.toNat))
              (limbsVal (baLimbs mem b.toNat nb.toNat)) := by
    rw [natGcdLimbs_eq, haN.1, hbN.1]
  let g := Nat.gcd (limbsVal (baLimbs mem a.toNat na.toNat))
                   (limbsVal (baLimbs mem b.toNat nb.toNat))
  have htg0 :
      natGcdLimbLen (natGcdLimbs mem hsz a.toUSize na.toNat haFit b.toUSize nb.toNat hbFit) ≤
      outCap.toNat := htg
  have htgLeOut : limbLenNat g ≤ outCap.toNat := by
    have h := htg0
    rw [hgEq, natGcdLimbLen_eq_limbLenNat] at h
    exact h
  have htgLt : limbLenNat g < 2 ^ 64 := by
    have h1 : outCap.toNat < 0x10000000 := hoc
    omega
  have htgToNat :
      (UInt64.ofNat (natGcdLimbLen
        (natGcdLimbs mem hsz a.toUSize na.toNat haFit b.toUSize nb.toNat hbFit))).toNat =
      limbLenNat g := by
    rw [hgEq, natGcdLimbLen_eq_limbLenNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt htgLt]
  have hEncEq : (encodeLimbsLEAux mem.size hsz
      (natGcdLimbLen (natGcdLimbs mem hsz a.toUSize na.toNat haFit b.toUSize nb.toNat hbFit))
      mem rfl out.toUSize
      (natGcdLimbs mem hsz a.toUSize na.toNat haFit b.toUSize nb.toNat hbFit)
      (by omega)).1 =
      encodeLimbsLE mem out.toUSize (limbLenNat g) g (by omega) hsz := by
    have hcongr : ∀ (n1 n2 v1 v2 : Nat) (hn : n1 = n2) (hv : v1 = v2)
        (hb1 : out.toUSize.toNat + n1 * 8 ≤ mem.size)
        (hb2 : out.toUSize.toNat + n2 * 8 ≤ mem.size),
        (encodeLimbsLEAux mem.size hsz n1 mem rfl out.toUSize v1 hb1).1 =
        (encodeLimbsLEAux mem.size hsz n2 mem rfl out.toUSize v2 hb2).1 := by
      intro _ _ _ _ hn hv; subst hn; subst hv; intros; rfl
    exact hcongr _ _ _ _ (by rw [hgEq]; rfl) hgEq _ _
  refine ⟨by rw [hEncEq, size_encodeLimbsLE], htgToNat, ?_, ?_, ?_⟩
  · rw [hEncEq, htgToNat, ← hoN.1]
    exact baLimbs_encodeLimbsLE_self mem out.toUSize (limbLenNat g) g _ hsz
  · rw [hEncEq, htgToNat, ← hoN.1, baLimbs_encodeLimbsLE_self, limbsVal_natToLimbs]
    exact Nat.mod_eq_of_lt limbLenNat_lt_pow
  · intro j hj hnot
    rw [htgToNat] at hnot
    have hcongr : ∀ (b1 b2 : ByteArray) (heq : b1 = b2) (h1 : j < b1.size) (h2 : j < b2.size),
        b1[j]'h1 = b2[j]'h2 := by intro _ _ heq; subst heq; intros; rfl
    have hj2 : j < (encodeLimbsLE mem out.toUSize (limbLenNat g) g (by omega) hsz).size := by
      rw [← hEncEq]; exact hj
    rw [hcongr _ _ hEncEq hj hj2, getElem_encodeLimbsLE]
    have hnot' : ¬(out.toUSize.toNat ≤ j ∧ j < out.toUSize.toNat + limbLenNat g * 8) := by
      rw [hoN.1]; exact hnot
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot')]

private theorem opt_ite_some {α : Type} {b : Bool} {x : Option α} {v : α}
    (h : (if b = true then x else none) = some v) : x = some v := by
  cases b with
  | false => cases h
  | true => exact h

/-- `natGcdAllocMpzFast` preserves `mem.size`. -/
public theorem natGcdAllocMpzFast_size {mem mem' : ByteArray} (hsz : mem.size < USize.size)
    {rt p : UInt64} {g : Nat} (h : natGcdAllocMpzFast mem hsz rt g = some (p, mem')) :
    mem'.size = mem.size := by
  unfold natGcdAllocMpzFast at h
  dsimp only at h
  split at h; rotate_left; cases h
  split at h; rotate_left; cases h
  split at h; rotate_left; cases h
  have h := opt_ite_some h
  split at h; rotate_left; cases h
  split at h; rotate_left; cases h
  cases h
  exact (encodeLimbsLEAux ..).2

/-- `natGcdMemFast` preserves `mem.size`. -/
public theorem natGcdMemFast_size {mem mem' : ByteArray} (hsz : mem.size < USize.size)
    {rt a b res : UInt64} (h : natGcdMemFast mem hsz rt a b = some (res, mem')) :
    mem'.size = mem.size := by
  unfold natGcdMemFast at h
  cases ha : decodeNatArgFast mem hsz a with
  | none => rw [ha] at h; cases h
  | some pA =>
    rcases pA with ⟨vA, nA⟩
    rw [ha] at h
    cases hb : decodeNatArgFast mem hsz b with
    | none => rw [hb] at h; cases h
    | some pB =>
      rcases pB with ⟨vB, nB⟩
      rw [hb] at h
      dsimp only at h
      split at h
      · cases h; rfl
      · cases hrt : natGcdRtOk mem hsz rt _ with
        | none => rw [hrt] at h; cases h
        | some _ =>
          rw [hrt] at h
          dsimp only at h
          split at h
          · cases h; rfl
          · exact natGcdAllocMpzFast_size hsz h

private theorem decodeNatArgHeaderOk_of_decodeNatArgFast {mem : ByteArray}
    (hsz : mem.size < USize.size) {w : UInt64} {v n : Nat}
    (h : decodeNatArgFast mem hsz w = some (v, n)) :
    decodeNatArgHeaderOk mem hsz w = some n := by
  unfold decodeNatArgFast at h
  unfold decodeNatArgHeaderOk
  split at h
  · next h1 => simp only [h1, ↓reduceIte] at h ⊢; cases h; rfl
  · next h1 =>
    simp only [h1] at h ⊢
    split at h
    · next h2 =>
      simp only [h2, ↓reduceIte] at h ⊢
      split at h
      · next h3 =>
        simp only [h3, ↓reduceDIte] at h ⊢
        split at h
        · next h4 =>
          simp only [h4, ↓reduceDIte] at h ⊢
          split at h
          · next h5 =>
            simp only [h5, ↓reduceDIte] at h ⊢
            split at h
            · next h6 => simp only [h6, ↓reduceIte] at h ⊢; cases h; rfl
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h

/-- If `natGcdMemFast` fires (`some _`), the `O(1)` runtime guard `natGcdGuardFast` is `true`. -/
public theorem natGcdGuardFast_of_natGcdMemFast {mem mem' : ByteArray}
    (hsz : mem.size < USize.size) {rt a b res : UInt64}
    (h : natGcdMemFast mem hsz rt a b = some (res, mem')) :
    natGcdGuardFast mem hsz rt a b = true := by
  unfold natGcdMemFast at h
  unfold natGcdGuardFast
  cases ha : decodeNatArgFast mem hsz a with
  | none => rw [ha] at h; cases h
  | some pA =>
    rcases pA with ⟨vA, nA⟩
    cases hb : decodeNatArgFast mem hsz b with
    | none => rw [ha, hb] at h; cases h
    | some pB =>
      rcases pB with ⟨vB, nB⟩
      rw [ha, hb] at h
      rw [decodeNatArgHeaderOk_of_decodeNatArgFast hsz ha,
          decodeNatArgHeaderOk_of_decodeNatArgFast hsz hb]
      dsimp only at h ⊢
      split at h
      · next h0 => simp [h0]
      · next h0 =>
        simp only [h0]
        cases hrt : natGcdRtOk mem hsz rt _ with
        | none => rw [hrt] at h; cases h
        | some _ => simp

/-! ## 2. `MemRefines` Bridge Helpers & `decodeNatArgFast` Exactness -/

private theorem lcnfHeap_extract {objs : List LcnfObj} {obj : LcnfObj}
    (hmem : obj ∈ objs) :
    ∀ {R : Mem 64 → Prop} {m : Mem 64},
      (lcnfHeap objs ⋆ R) m → ∃ R', (lcnfObjMem obj ⋆ R') m := by
  induction objs with
  | nil => cases hmem
  | cons o os ih =>
    intro R m hm
    unfold lcnfHeap at hm
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact ⟨lcnfHeap os ⋆ R, sep_cast hm (by ac_rfl)⟩
    · have hm' : (lcnfHeap os ⋆ (lcnfObjMem o ⋆ R)) m := sep_cast hm (by ac_rfl)
      exact ih htl hm'

private theorem ugetUInt64LE_eq_of_loadVal {mem : ByteArray} {m : Mem 64}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    {p v : BitVec 64} (hload : loadVal m i64 p = some v)
    (hfit : (UInt64.ofBitVec p).toUSize.toNat + 8 ≤ mem.size) :
    mem.ugetUInt64LE (UInt64.ofBitVec p).toUSize hfit = UInt64.ofBitVec v := by
  have hld := ld8_of_loadVal href hsz hload (by omega)
  unfold ld8 at hld
  rw [hld]
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  simp

private theorem ugetUInt64LE_eq_of_cell64 {mem : ByteArray} {m : Mem 64} {R : Mem 64 → Prop}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    {p v : BitVec 64} (hm : (cell64 p v ⋆ R) m)
    (hfit : (UInt64.ofBitVec p).toUSize.toNat + 8 ≤ mem.size) :
    mem.ugetUInt64LE (UInt64.ofBitVec p).toUSize hfit = UInt64.ofBitVec v :=
  ugetUInt64LE_eq_of_loadVal href hsz (loadVal_cell64 hm) hfit

private theorem baLimbs_eq_of_array64 {mem : ByteArray} {m : Mem 64} {R : Mem 64 → Prop}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    {p : BitVec 64} {xs : List (BitVec 64)}
    (hfit : p.toNat + xs.length * 8 ≤ mem.size)
    (hm : (array64 p xs ⋆ R) m) :
    baLimbs mem p.toNat xs.length = xs := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsz' : mem.size < 2 ^ System.Platform.numBits := hsz
  apply List.ext_getElem (baLimbs_length mem p.toNat xs.length)
  intro i hi1 hi2
  rw [baLimbs_getElem mem p.toNat xs.length i hi2]
  have hld := loadVal_array64 (i := i) hi2 hm
  have hpi : (p + BitVec.ofNat 64 (8 * i)).toNat = p.toNat + i * 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hpiU : (UInt64.ofBitVec (p + BitVec.ofNat 64 (8 * i))).toUSize.toNat = p.toNat + i * 8 := by
    rw [UInt64.toNat_toUSize]
    change (p + BitVec.ofNat 64 (8 * i)).toNat % 2 ^ System.Platform.numBits = p.toNat + i * 8
    rw [hpi, Nat.mod_eq_of_lt (by omega)]
  have hget := ugetUInt64LE_eq_of_loadVal href hsz hld (by rw [hpiU]; omega)
  have hbv := ugetUInt64LE_toBitVec mem (UInt64.ofBitVec (p + BitVec.ofNat 64 (8 * i))).toUSize
    (by rw [hpiU]; omega) hsz
  rw [hget, hpiU] at hbv
  exact hbv.symm

/-- Exactness of `decodeNatArgFast`: whenever `mem` refines a heap containing `natRep w val objs`,
a successful decode returns the exact mathematical `(val, limbLenNat val)`. -/
public theorem decodeNatArgFast_eq_of_natRep {mem : ByteArray} {m : Mem 64}
    {objs : List LcnfObj} {R : Mem 64 → Prop} {w : UInt64} {val v n : Nat}
    (hsz : mem.size < USize.size) (href : MemRefines mem m)
    (hm : (lcnfHeap objs ⋆ R) m) (hrep : natRep w.toBitVec val objs)
    (hdec : decodeNatArgFast mem hsz w = some (v, n)) :
    v = val ∧ n = limbLenNat val := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  by_cases hsmall : val < 2 ^ 63
  · simp only [natRep, hsmall, ↓reduceIte] at hrep
    have hwNat : w.toNat = 2 * val + 1 := by
      have := congrArg BitVec.toNat hrep
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * val + 1 < 2 ^ 64)] using this
    have hand1 : ((w &&& 1) != 0) = true := by
      apply bne_iff_ne.mpr
      intro h0
      have := congrArg UInt64.toNat h0
      rw [UInt64.toNat_and, hwNat] at this
      change (2 * val + 1) &&& (2 ^ 1 - 1) = 0 at this
      rw [Nat.and_two_pow_sub_one_eq_mod] at this
      omega
    have hshr : (w >>> 1).toNat = val := by
      rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 from rfl,
        Nat.shiftRight_eq_div_pow, hwNat]
      omega
    unfold decodeNatArgFast at hdec
    simp only [hand1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdec
    rcases hdec with ⟨rfl, rfl⟩
    refine ⟨hshr, ?_⟩
    by_cases hv0 : val = 0
    · subst hv0
      have h0 : w >>> 1 = 0 := UInt64.toNat.inj (by simpa using hshr)
      simp [h0, limbLenNat]
    · have hne : (w >>> 1 == 0) = false := beq_false_of_ne (fun h => by
        have := congrArg UInt64.toNat h; rw [hshr] at this; exact hv0 this)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact (limbLenNat_eq_one_of_pos_lt (Nat.pos_of_ne_zero hv0) (by omega)).symm
  · simp only [natRep, hsmall, ↓reduceIte] at hrep
    rcases hrep with ⟨heven, obj, hmemObj, haddr, hcanon⟩
    rcases hcanon with ⟨hwf, htag, hother, harr, hlen1, hlenMax, hlastNz, hlimbsVal, hvalGe⟩
    have hand0 : ((w &&& 1) != 0) = false := by
      have h0 : w &&& 1 = 0 := UInt64.toBitVec_inj.mp heven
      simp [h0]
    unfold decodeNatArgFast at hdec
    simp only [hand0, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec; rotate_left; cases hdec
    split at hdec; rotate_left; cases hdec
    next h16 =>
    split at hdec; rotate_left; cases hdec
    next hhdr =>
    split at hdec; rotate_left; cases hdec
    next hlim =>
    split at hdec; rotate_left; cases hdec
    cases hdec
    obtain ⟨R', hmObj⟩ := lcnfHeap_extract hmemObj hm
    unfold lcnfObjMem at hmObj
    simp only [htag, mpzTag, closureTag, arrayTag, sarrayTag, stringTag,
      show (250 : Nat) ≠ 245 by decide, show (250 : Nat) ≠ 246 by decide,
      show (250 : Nat) ≠ 248 by decide, show (250 : Nat) ≠ 249 by decide,
      ↓reduceIte, haddr] at hmObj
    have h16N := natGcd_rangeInBounds_nat hsz h16
    have hw8Eq : UInt64.ofBitVec (w.toBitVec + 8#64) = w + 8 := rfl
    have hw8Fit : (w + 8).toUSize.toNat + 8 ≤ mem.size :=
      (natGcd_add_off_toUSize hsz (by
        have := h16N.2; change w.toNat + 16 ≤ mem.size at this
        change w.toNat + 8 + 8 ≤ mem.size; omega)).2
    have hmetaEq : mem.ugetUInt64LE (w + 8).toUSize hw8Fit = UInt64.ofBitVec obj.mpzMeta := by
      have hmMeta : (cell64 (w.toBitVec + 8#64) obj.mpzMeta ⋆
          (cell64 w.toBitVec obj.header ⋆ array64 (w.toBitVec + 16#64) obj.limbs ⋆ R')) m :=
        sep_cast hmObj (by ac_rfl)
      have := ugetUInt64LE_eq_of_cell64 href hsz hmMeta (by simpa [hw8Eq] using hw8Fit)
      simpa [hw8Eq] using this
    have hcapLen : obj.cap = obj.limbs.length := by
      have := hwf.2.2.2.2.2.2.2.2.2
      simp only [htag, mpzTag, closureTag, arrayTag, sarrayTag, stringTag,
        show (250 : Nat) ≠ 245 by decide, show (250 : Nat) ≠ 246 by decide,
        show (250 : Nat) ≠ 248 by decide, show (250 : Nat) ≠ 249 by decide,
        ↓reduceIte] at this
      exact this.1.symm
    have hlenLt32 : obj.limbs.length < 2 ^ 32 := by
      unfold mpzMaxLimbs at hlenMax; omega
    have hnEq : (UInt64.ofBitVec obj.mpzMeta >>> 32).toNat = obj.limbs.length := by
      unfold LcnfObj.mpzMeta
      rw [harr, hcapLen]
      rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from rfl,
        Nat.shiftRight_eq_div_pow]
      change ((BitVec.ofNat 64 obj.limbs.length |||
        (BitVec.ofNat 64 obj.limbs.length <<< 32)).toNat) / 2 ^ 32 = obj.limbs.length
      rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : obj.limbs.length < 2 ^ 64),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : obj.limbs.length * 2 ^ 32 < 2 ^ 64)]
      rw [Nat.or_comm, ← Nat.shiftLeft_eq,
        ← Nat.shiftLeft_add_eq_or_of_lt (a := obj.limbs.length) hlenLt32,
        Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ 32), Nat.mul_add_div (Nat.two_pow_pos 32),
        Nat.div_eq_of_lt hlenLt32, Nat.add_zero]
    have hnMetaEq : (mem.ugetUInt64LE (w + 8).toUSize hw8Fit >>> 32).toNat = obj.limbs.length := by
      rw [hmetaEq]; exact hnEq
    have hnMax : (mem.ugetUInt64LE (w + 8).toUSize hw8Fit >>> 32) ≤ natGcdMaxLimbs := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr; exact hhdr.2
    have hlimN := natGcd_rangeInBounds_nat hsz hlim
    have hlimFit : (w + 16).toUSize.toNat + obj.limbs.length * 8 ≤ mem.size := by
      have := natGcd_mpzLimbs_lt hsz hnMax hlim
      rwa [hnMetaEq] at this
    have hmArr : (array64 (w.toBitVec + 16#64) obj.limbs ⋆
        (cell64 w.toBitVec obj.header ⋆ cell64 (w.toBitVec + 8#64) obj.mpzMeta ⋆ R')) m :=
      sep_cast hmObj (by ac_rfl)
    have hbaEq : baLimbs mem (w + 16).toUSize.toNat obj.limbs.length = obj.limbs := by
      rw [hlimN.1]
      have hfitNat : (w.toBitVec + 16#64).toNat + obj.limbs.length * 8 ≤ mem.size := by
        change (w + 16).toNat + obj.limbs.length * 8 ≤ mem.size
        rw [← hlimN.1]; exact hlimFit
      exact baLimbs_eq_of_array64 href hsz hfitNat hmArr
    have hne : obj.limbs ≠ [] := by intro h0; simp [h0] at hlen1
    have hlenCanon : limbLenNat val = obj.limbs.length := by
      rw [← hlimbsVal, limbLenNat_eq_length_of_trimmed hne hlastNz]
    refine ⟨?_, by rw [hnMetaEq, hlenCanon]⟩
    rw [decodeLimbsLE_eq_limbsVal]
    simp only [hnMetaEq]
    rw [hbaEq, hlimbsVal]

/-! ## 3. Linear-Memory Store / `encodeLimbsLE` Refinement & `natGcdMemFast_refines_bnNatGcdSpec` -/

private theorem region_to_cell64_sep {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 8 ⋆ R) m) : ∃ v : BitVec 64, (cell64 a v ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  obtain ⟨v, hv⟩ := region_to_cell64 h1
  exact ⟨v, sep_iff.mpr ⟨m1, m2, hu, hd, hv, h2⟩⟩

private theorem memRefines_usetUInt64LE_storeMem {mem : ByteArray} {m : Mem 64}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    {p v : BitVec 64} (hok : storeOk m i64 p)
    (hfit : (UInt64.ofBitVec p).toUSize.toNat + 8 ≤ mem.size) :
    MemRefines
      (mem.usetUInt64LE (UInt64.ofBitVec p).toUSize (UInt64.ofBitVec v) hfit)
      (storeMem m i64 p v) := by
  have hst := st8_of_storeMem (t := i64) (p := p) (v := v) href hsz rfl (by decide) hok (by omega)
  have hvEq : UInt64.ofNat (toBits i64 v).toNat = UInt64.ofBitVec v := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    simp [toBits]
  unfold st8 at hst
  rw [hvEq] at hst
  exact hst.2

private theorem memRefines_uset_step {mem : ByteArray} {m : Mem 64}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    {p v : BitVec 64} {off : USize} {vU : UInt64}
    (hok : storeOk m i64 p) (hfit : off.toNat + 8 ≤ mem.size)
    (hoff : off = (UInt64.ofBitVec p).toUSize) (hv : vU = UInt64.ofBitVec v) :
    MemRefines (mem.usetUInt64LE off vU hfit) (storeMem m i64 p v) := by
  subst hoff; subst hv
  exact memRefines_usetUInt64LE_storeMem href hsz hok hfit

/-- Auxiliary: `bytes64 (natToLimbs v n)` has exact byte `k` equal to `(v >>> (8 * k)) % 256`. -/
private theorem bytes64_natToLimbs_getElem (v n k : Nat)
    (hk : k < (bytes64 (natToLimbs v n)).length) :
    (bytes64 (natToLimbs v n))[k]'hk = UInt8.ofNat ((v >>> (8 * k)) % 256) := by
  induction n generalizing v k with
  | zero => simp [natToLimbs, bytes64] at hk
  | succ m ih =>
    have h8len : (Int.toBytes 8 (BitVec.ofNat 64 v).toInt).length = 8 := Int.toBytes_length 8 _
    have hlenSplit : (bytes64 (natToLimbs v (m + 1))).length =
        8 + (bytes64 (natToLimbs (v >>> 64) m)).length := by
      simp only [natToLimbs, bytes64, List.flatMap_cons, List.length_append, h8len]
    simp only [natToLimbs, bytes64, List.flatMap_cons]
    by_cases hk8 : k < 8
    · rw [List.getElem_append_left (by omega)]
      have htb : Int.toBytes 8 (BitVec.ofNat 64 v).toInt = Nat.toBytes 8 (v % 2 ^ 64) := by
        rw [← Int.toBytes_emod]
        have hmod : (BitVec.ofNat 64 v).toInt.take (8 * 8) = ((v % 2 ^ 64 : Nat) : Int) := by
          simp only [Int.take, BitVec.toInt_eq_msb_cond]
          have hlt : (BitVec.ofNat 64 v).toNat < 2 ^ 64 := (BitVec.ofNat 64 v).isLt
          have htn : (BitVec.ofNat 64 v).toNat = v % 2 ^ 64 := BitVec.toNat_ofNat v 64
          cases (BitVec.ofNat 64 v).msb
          · simp only [Bool.false_eq_true, ↓reduceIte, htn]
            exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
          · simp only [↓reduceIte, htn]
            rw [show (2 : Int) ^ (8 * 8) = ((2 ^ 64 : Nat) : Int) by decide, Int.sub_emod_right]
            exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
        rw [hmod]
        exact int_toBytes_natCast' 8 (v % 2 ^ 64)
      have hget : ∀ (bs1 bs2 : List UInt8) (heq : bs1 = bs2)
          (h1 : k < bs1.length) (h2 : k < bs2.length),
          bs1[k]'h1 = bs2[k]'h2 := by intro _ _ heq; subst heq; intros; rfl
      rw [hget _ _ htb (by omega) (by rw [Nat.toBytes_length]; exact hk8)]
      have hnb : ∀ (m0 w j : Nat) (hj : j < m0),
          (Nat.toBytes m0 w)[j]'(by rw [Nat.toBytes_length]; exact hj) =
            UInt8.ofNat ((w >>> (8 * j)) % 256) := by
        intro m0
        induction m0 with
        | zero => intro _ _ hj; omega
        | succ m0 ih0 =>
          intro w j hj
          cases j with
          | zero => simp [Nat.toBytes, Nat.take]
          | succ j' =>
            simp only [Nat.toBytes, List.getElem_cons_succ]
            rw [ih0 (w / 256) j' (by omega), Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
              Nat.div_div_eq_div_mul, show (256 : Nat) * 2 ^ (8 * j') = 2 ^ (8 * (j' + 1)) by
                rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add]; congr 1; omega]
      rw [hnb 8 (v % 2 ^ 64) k hk8, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hfac : 2 ^ 64 = 2 ^ (8 * k) * 2 ^ (64 - 8 * k) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hfac, Nat.mod_mul_right_div_self]
      have hdvd : 2 ^ 8 ∣ 2 ^ (64 - 8 * k) := Nat.pow_dvd_pow 2 (by omega)
      rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.mod_mod_of_dvd _ hdvd]
    · rw [List.getElem_append_right (by omega)]
      have hih := ih (v >>> 64) (k - 8) (by omega)
      simp only [h8len]
      change (bytes64 (natToLimbs (v >>> 64) m))[k - 8]'(by omega) = _
      rw [hih, ← Nat.shiftRight_add, show 64 + 8 * (k - 8) = 8 * k by omega]

private theorem memRefines_encodeLimbsLE_array64 {mem : ByteArray} {m : Mem 64} {R : Mem 64 → Prop}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    {p : BitVec 64} {n v : Nat}
    (hfit : p.toNat + n * 8 ≤ mem.size)
    (hm : (region p (8 * n) ⋆ R) m) :
    ∃ m', (array64 p (natToLimbs v n) ⋆ R) m' ∧
      MemRefines
        (encodeLimbsLE mem (UInt64.ofBitVec p).toUSize n v
          (by
            have hsz' : mem.size < 2 ^ System.Platform.numBits := hsz
            have hpU : (UInt64.ofBitVec p).toUSize.toNat = p.toNat := by
              rw [UInt64.toNat_toUSize]
              exact Nat.mod_eq_of_lt
                (by simpa [USize.size] using (by omega : p.toNat < 2 ^ System.Platform.numBits))
            rw [hpU]; exact hfit) hsz)
        m' := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsz' : mem.size < 2 ^ System.Platform.numBits := hsz
  have hpU : (UInt64.ofBitVec p).toUSize.toNat = p.toNat := by
    rw [UInt64.toNat_toUSize]
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : p.toNat < 2 ^ System.Platform.numBits))
  have hfitU : (UInt64.ofBitVec p).toUSize.toNat + n * 8 ≤ mem.size := by rw [hpU]; exact hfit
  let mem' := encodeLimbsLE mem (UInt64.ofBitVec p).toUSize n v hfitU hsz
  have hsz'Eq : mem'.size = mem.size := size_encodeLimbsLE ..
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hreg, hR⟩
  rcases hreg with ⟨oldBs, holdLen, hm1Eq⟩
  let newXs := natToLimbs v n
  have hnewLen : newXs.length = n := natToLimbs_length v n
  let newBs := bytes64 newXs
  have hnewBsLen : newBs.length = 8 * n := by
    rw [bytes64_length, hnewLen]
  have hm1New : array64 p newXs (newBs.At p) := array64_bytes p newXs (by rw [hnewLen]; omega)
  have hdomEq : ∀ x : BitVec 64, x ∈ newBs.At p ↔ x ∈ m1 := by
    intro x
    rw [hm1Eq, mem_At_iff, mem_At_iff, hnewBsLen, holdLen]
  have hdNew : (newBs.At p).inter m2 = ∅ := by
    apply ExtHashMap.ext_getElem?
    intro x
    rw [ExtHashMap.getElem?_empty, ExtHashMap.getElem?_eq_none]
    intro hmem
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hmem
    have hmem1 : x ∈ m1 := (hdomEq x).mp hmem.1
    have hi : x ∈ m1.inter m2 := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hmem1, hmem.2⟩
    rw [hd] at hi
    exact ExtHashMap.not_mem_empty hi
  let m' := (newBs.At p).union m2
  refine ⟨m', sep_iff.mpr ⟨newBs.At p, m2, rfl, hdNew, hm1New, hR⟩, ?_⟩
  intro q b hget
  dsimp only [m'] at hget
  rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hget
  by_cases hqm2 : q ∈ m2
  · obtain ⟨b2, h2⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hqm2)
    rw [h2] at hget
    have hb2 : b2 = b := by simpa using hget
    have hget2 : m2[q]? = some b := by rw [h2, hb2]
    have hnot1 : q ∉ m1 := by
      intro hqm1
      have hi : q ∈ m1.inter m2 := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hqm1, hqm2⟩
      rw [hd] at hi; exact ExtHashMap.not_mem_empty hi
    have hnotRange : ¬(p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + n * 8) := by
      rintro ⟨hlo, hhi⟩
      apply hnot1
      rw [hm1Eq, mem_At_iff]
      refine ⟨q.toNat - p.toNat, by omega, ?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hgetM : m.get? q = some b := by
      rw [← hu, ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union, hget2]
      rfl
    obtain ⟨hqLt, hqEq⟩ := href q b hgetM
    refine ⟨by rw [hsz'Eq]; exact hqLt, ?_⟩
    rw [getElem_encodeLimbsLE]
    have hnotU : ¬((UInt64.ofBitVec p).toUSize.toNat ≤ q.toNat ∧
        q.toNat < (UInt64.ofBitVec p).toUSize.toNat + n * 8) := by
      rw [hpU]; exact hnotRange
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnotU)]
    exact hqEq
  · rw [ExtHashMap.getElem?_eq_none hqm2] at hget
    dsimp only [Option.or] at hget
    have hqIn : q ∈ newBs.At p := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hget]; rfl)
    obtain ⟨k, hk, hqEq⟩ := (mem_At_iff newBs p q).mp hqIn
    have hqNat : q.toNat = p.toNat + k := by
      rw [hqEq, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have hkLt : k < n * 8 := by omega
    refine ⟨by rw [hsz'Eq, hqNat]; omega, ?_⟩
    have hgetAt : (newBs.At p).get? q = some (newBs[k]'hk) := by
      rw [hqEq, get?_At_idx newBs p k (by omega) (by omega), List.getElem?_eq_getElem hk]
    have hbEq : newBs[k]'hk = b := Option.some.inj (hgetAt.symm.trans (by
      rwa [ExtHashMap.get?_eq_getElem?]))
    rw [← hbEq]
    rw [getElem_encodeLimbsLE]
    have hin : (UInt64.ofBitVec p).toUSize.toNat ≤ q.toNat ∧
        q.toNat < (UInt64.ofBitVec p).toUSize.toNat + n * 8 := by
      rw [hpU, hqNat]; omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hin h), hpU, hqNat, Nat.add_sub_cancel_left]
    exact (bytes64_natToLimbs_getElem v n k hk).symm

private theorem mpzNatCanon_natToLimbs {p : BitVec 64} {g : Nat}
    (hpNz : p ≠ 0#64) (hpAl : p.toNat % 8 = 0)
    (hgBig : 2 ^ 63 ≤ g) (htgMax : limbLenNat g ≤ mpzMaxLimbs) :
    let tg := limbLenNat g
    let szBytes := 16 + 8 * tg
    let cs := if szBytes < 65536 then szBytes else 0
    mpzNatCanon
      { addr := p, rc := 1#32, csSz := cs, other := 0, tag := mpzTag,
        cap := tg, arrSize := tg, limbs := natToLimbs g tg } g := by
  intro tg szBytes cs
  have htgPos : 1 ≤ tg := limbLenNat_pos_iff.mpr (by omega)
  have hlen : (natToLimbs g tg).length = tg := natToLimbs_length g tg
  have hval : limbsVal (natToLimbs g tg) = g := by
    rw [limbsVal_natToLimbs, Nat.mod_eq_of_lt limbLenNat_lt_pow]
  have hlastNz : (natToLimbs g tg).getLast! ≠ 0#64 := by
    have hne : natToLimbs g tg ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen; omega
    rw [list_getLast!_eq_getLast _ hne, List.getLast_eq_getElem hne]
    have hidx : (natToLimbs g tg).length - 1 = tg - 1 := by rw [hlen]
    have hnt : ∀ (k m w : Nat) (hk : k < m),
        (natToLimbs w m)[k]'(by rw [natToLimbs_length]; exact hk) =
          BitVec.ofNat 64 (w >>> (64 * k)) := by
      intro k m
      induction m generalizing k with
      | zero => intro _ hk; omega
      | succ m ih =>
        intro w hk
        cases k with
        | zero => simp [natToLimbs]
        | succ j =>
          simp only [natToLimbs, List.getElem_cons_succ]
          rw [ih j (w >>> 64) (by omega), ← Nat.shiftRight_add,
            show 64 + 64 * j = 64 * (j + 1) by omega]
    have hlb : 2 ^ (64 * (tg - 1)) ≤ g := pow_le_of_limbLenNat (by omega)
    have hub : g < 2 ^ (64 * tg) := limbLenNat_lt_pow
    have hdivPos : 0 < g / 2 ^ (64 * (tg - 1)) := Nat.div_pos hlb (Nat.two_pow_pos _)
    have hdivLt : g / 2 ^ (64 * (tg - 1)) < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
        show 64 + 64 * (tg - 1) = 64 * tg by omega]
      exact hub
    intro h0
    have h1 := congrArg BitVec.toNat h0
    have hget := hnt (tg - 1) tg g (by omega)
    have hpos : (natToLimbs g tg)[(natToLimbs g tg).length - 1]'(by omega) =
        BitVec.ofNat 64 (g >>> (64 * (tg - 1))) := by
      simpa [hidx] using hget
    rw [hpos, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hdivLt] at h1
    change g / 2 ^ (64 * (tg - 1)) = 0 at h1
    omega
  have hwf : LcnfObj.Wf
      { addr := p, rc := 1#32, csSz := cs, other := 0, tag := mpzTag,
        cap := tg, arrSize := tg, limbs := natToLimbs g tg } := by
    unfold LcnfObj.Wf LcnfObj.totalBytes
    simp only [mpzTag, closureTag, arrayTag, sarrayTag, stringTag,
      show (250 : Nat) ≠ 245 by decide, show (250 : Nat) ≠ 246 by decide,
      show (250 : Nat) ≠ 248 by decide, show (250 : Nat) ≠ 249 by decide,
      ↓reduceIte, rtMinObjBytes, rtMaxObjBytes]
    unfold mpzMaxLimbs at htgMax
    refine ⟨hpNz, hpAl, by decide, ?_, by decide, by decide, by omega, by omega, by omega,
      hlen, htgMax, by omega⟩
    dsimp only [cs]; split <;> omega
  exact ⟨hwf, rfl, rfl, hlen.symm, by rw [hlen]; exact htgPos, by rw [hlen]; exact htgMax,
    hlastNz, hval, hgBig⟩

/-- Helper: bump-arena MPZ allocation soundness (`g ≥ 2^63`) for `natGcdAllocMpzFast`. -/
private theorem natGcdAllocMpzFast_refines_bnNatGcdSpec {mem mem' : ByteArray}
    (hsz : mem.size < USize.size) {rt res : UInt64}
    {st : RtC0State} {scr : BitVec 64} {scrLimbs : List (BitVec 64)}
    {objs : List LcnfObj} {g : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (href : MemRefines mem m)
    (hwf : BigNumRtWf rt.toBitVec st scr scrLimbs)
    (hm : (bigNumRtInv rt.toBitVec st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hgBig : ¬g < 2 ^ 63)
    (hfast : natGcdAllocMpzFast mem hsz rt g = some (res, mem')) :
    mem'.size = mem.size ∧
    ∃ st' objs' m',
      st'.PreservesMeta st ∧
      st'.rem ≤ st.rem ∧
      BigNumRtWf rt.toBitVec st' scr scrLimbs ∧
      natRep res.toBitVec g objs' ∧
      (∀ o ∈ objs, o ∈ objs') ∧
      (bigNumRtInv rt.toBitVec st' scr scrLimbs ⋆ lcnfHeap objs' ⋆ R) m' ∧
      MemRefines mem' m' := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hmemSz : mem'.size = mem.size := natGcdAllocMpzFast_size hsz hfast
  have hgGe : 2 ^ 63 ≤ g := Nat.le_of_not_lt hgBig
  let tg := limbLenNat g
  unfold natGcdAllocMpzFast at hfast
  dsimp only at hfast
  split at hfast; rotate_left; cases hfast
  next htg1 =>
  split at hfast; rotate_left; cases hfast
  next htgMax =>
  split at hfast; rotate_left; cases hfast
  next hrtRng =>
  have hfast := opt_ite_some hfast
  split at hfast; rotate_left; cases hfast
  next hcurCond =>
  split at hfast; rotate_left; cases hfast
  next hcurRng =>
  cases hfast
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hcurCond
  have hrtN := natGcd_rangeInBounds_nat hsz hrtRng
  have hrtFit : rt.toNat + 33688 ≤ mem.size := hrtN.2
  let F : Mem 64 → Prop :=
    array64 rt.toBitVec st.extraArgs ⋆
    array64 (rt.toBitVec + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
    array64 (rt.toBitVec + 33024#64) st.freeList ⋆
    array64 st.hdr.s_work st.workBuf ⋆
    smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
    largeFreeList st.hdr.s_large_free st.largeNodes ⋆
    cell64 (rt.toBitVec + 33672#64) scr ⋆
    cell64 (rt.toBitVec + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
    array64 scr scrLimbs ⋆
    lcnfHeap objs ⋆ R
  have hmRtSplit : (LcnfC0Rt.At rt.toBitVec st.hdr ⋆ (region st.hdr.s_cur st.rem ⋆ F)) m := by
    unfold bigNumRtInv rtC0Inv at hm
    exact sep_cast hm (by dsimp only [F]; ac_rfl)
  have hcurFit : (rt + natGcdCurOff).toUSize.toNat + 8 ≤ mem.size :=
    (natGcd_add_off_toUSize hsz (by change rt.toNat + 33552 + 8 ≤ mem.size; omega)).2
  have hendFit : (rt + natGcdEndOff).toUSize.toNat + 8 ≤ mem.size :=
    (natGcd_add_off_toUSize hsz (by change rt.toNat + 33560 + 8 ≤ mem.size; omega)).2
  have hallocFit : (rt + natGcdAllocsOff).toUSize.toNat + 8 ≤ mem.size :=
    (natGcd_add_off_toUSize hsz (by change rt.toNat + 33608 + 8 ≤ mem.size; omega)).2
  have hliveFit : (rt + natGcdLiveOff).toUSize.toNat + 8 ≤ mem.size :=
    (natGcd_add_off_toUSize hsz (by change rt.toNat + 33624 + 8 ≤ mem.size; omega)).2
  have hpeakFit : (rt + natGcdPeakLiveOff).toUSize.toNat + 8 ≤ mem.size :=
    (natGcd_add_off_toUSize hsz (by change rt.toNat + 33632 + 8 ≤ mem.size; omega)).2
  have hbytesFit : (rt + natGcdBytesOff).toUSize.toNat + 8 ≤ mem.size :=
    (natGcd_add_off_toUSize hsz (by change rt.toNat + 33664 + 8 ≤ mem.size; omega)).2
  have hcurEq : mem.ugetUInt64LE (rt + natGcdCurOff).toUSize hcurFit =
      UInt64.ofBitVec st.hdr.s_cur :=
    ugetUInt64LE_eq_of_loadVal href hsz (LcnfC0Rt.load_s_cur hmRtSplit) hcurFit
  have hendEq : mem.ugetUInt64LE (rt + natGcdEndOff).toUSize hendFit =
      UInt64.ofBitVec st.hdr.s_end :=
    ugetUInt64LE_eq_of_loadVal href hsz (LcnfC0Rt.load_s_end hmRtSplit) hendFit
  have hallocEq : mem.ugetUInt64LE (rt + natGcdAllocsOff).toUSize hallocFit =
      UInt64.ofBitVec st.hdr.s_st_allocs :=
    ugetUInt64LE_eq_of_loadVal href hsz (LcnfC0Rt.load_s_st_allocs hmRtSplit) hallocFit
  have hliveEq : mem.ugetUInt64LE (rt + natGcdLiveOff).toUSize hliveFit =
      UInt64.ofBitVec st.hdr.s_st_live :=
    ugetUInt64LE_eq_of_loadVal href hsz (LcnfC0Rt.load_s_st_live hmRtSplit) hliveFit
  have hpeakEq : mem.ugetUInt64LE (rt + natGcdPeakLiveOff).toUSize hpeakFit =
      UInt64.ofBitVec st.hdr.s_st_peak_live :=
    ugetUInt64LE_eq_of_loadVal href hsz (LcnfC0Rt.load_s_st_peak_live hmRtSplit) hpeakFit
  have hbytesEq : mem.ugetUInt64LE (rt + natGcdBytesOff).toUSize hbytesFit =
      UInt64.ofBitVec st.hdr.s_st_bytes :=
    ugetUInt64LE_eq_of_loadVal href hsz (LcnfC0Rt.load_s_st_bytes hmRtSplit) hbytesFit
  have htgMax' : tg ≤ natGcdMaxLimbs.toNat := htgMax
  let tgU : UInt64 := UInt64.ofNat tg
  let szBytes : UInt64 := (16 : UInt64) + (tgU <<< 3)
  have htgU : tgU.toNat = tg := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by have : natGcdMaxLimbs.toNat = 0x01fffffd := rfl; omega)
  have htgShl : (tgU <<< 3).toNat = tg * 8 := by
    have hlt : tgU < natGcdMaxScrCap := UInt64.lt_iff_toNat_lt.mpr (by
      rw [htgU]; have : natGcdMaxLimbs.toNat = 0x01fffffd := rfl
      have : natGcdMaxScrCap.toNat = 0x10000000 := rfl; omega)
    rw [natGcd_shl3_lt_2p28 hlt, htgU]
  have hszB : szBytes.toNat = 16 + tg * 8 := by
    rw [UInt64.toNat_add, htgShl]
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have hmx : natGcdMaxLimbs.toNat = 0x01fffffd := rfl
    rw [h16, Nat.mod_eq_of_lt (by omega)]
  have hszLeRem : szBytes.toNat ≤ st.rem := by
    have hleCurEnd := hcurCond.1.1.1.2
    have hleDiff := hcurCond.1.1.2
    rw [hcurEq, hendEq] at hleCurEnd hleDiff
    have hsub : (UInt64.ofBitVec st.hdr.s_end - UInt64.ofBitVec st.hdr.s_cur).toNat =
        st.hdr.s_end.toNat - st.hdr.s_cur.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hleCurEnd]; rfl
    have : szBytes.toNat ≤
        (UInt64.ofBitVec st.hdr.s_end - UInt64.ofBitVec st.hdr.s_cur).toNat := hleDiff
    unfold RtC0State.rem; omega
  have hcurN := natGcd_rangeInBounds_nat hsz hcurRng
  have hcurBytes : st.hdr.s_cur.toNat + (16 + tg * 8) ≤ mem.size := by
    have h2 : (mem.ugetUInt64LE (rt + natGcdCurOff).toUSize hcurFit).toNat +
        szBytes.toNat ≤ mem.size := hcurN.2
    rw [hcurEq, hszB] at h2; exact h2
  let newCur : BitVec 64 := st.hdr.s_cur + szBytes.toBitVec
  let newAllocs : BitVec 64 := st.hdr.s_st_allocs + 1#64
  let newBytes : BitVec 64 := st.hdr.s_st_bytes + szBytes.toBitVec
  let newLive : BitVec 64 := st.hdr.s_st_live + 1#64
  let newPeak : BitVec 64 :=
    if UInt64.ofBitVec st.hdr.s_st_peak_live < UInt64.ofBitVec newLive then newLive
    else st.hdr.s_st_peak_live
  let hdr1 := { st.hdr with s_cur := newCur }
  let hdr2 := { hdr1 with s_st_allocs := newAllocs }
  let hdr3 := { hdr2 with s_st_bytes := newBytes }
  let hdr4 := { hdr3 with s_st_live := newLive }
  let hdr5 := { hdr4 with s_st_peak_live := newPeak }
  have ⟨hok1, hm1⟩ := LcnfC0Rt.store_s_cur newCur hmRtSplit
  have ⟨hok2, hm2⟩ := LcnfC0Rt.store_s_st_allocs newAllocs hm1
  have ⟨hok3, hm3⟩ := LcnfC0Rt.store_s_st_bytes newBytes hm2
  have ⟨hok4, hm4⟩ := LcnfC0Rt.store_s_st_live newLive hm3
  have ⟨hok5, hm5⟩ := LcnfC0Rt.store_s_st_peak_live newPeak hm4
  let ba1 := mem.usetUInt64LE (rt + natGcdCurOff).toUSize
    (mem.ugetUInt64LE (rt + natGcdCurOff).toUSize hcurFit + szBytes) hcurFit
  have hba1Sz : ba1.size = mem.size := ByteArray.size_usetUInt64LE ..
  have href1 : MemRefines ba1 (storeMem m i64 (rt.toBitVec + 33552#64) newCur) :=
    memRefines_uset_step href hsz hok1 hcurFit rfl (by rw [hcurEq]; rfl)
  let ba2 := ba1.usetUInt64LE (rt + natGcdAllocsOff).toUSize
    (mem.ugetUInt64LE (rt + natGcdAllocsOff).toUSize hallocFit + 1)
    (by rw [hba1Sz]; exact hallocFit)
  have hba2Sz : ba2.size = mem.size := (ByteArray.size_usetUInt64LE ..).trans hba1Sz
  have href2 : MemRefines ba2
      (storeMem (storeMem m i64 (rt.toBitVec + 33552#64) newCur) i64
        (rt.toBitVec + 33608#64) newAllocs) :=
    memRefines_uset_step href1 (by rw [hba1Sz]; exact hsz) hok2
      (by rw [hba1Sz]; exact hallocFit) rfl (by rw [hallocEq]; rfl)
  let ba3 := ba2.usetUInt64LE (rt + natGcdBytesOff).toUSize
    (mem.ugetUInt64LE (rt + natGcdBytesOff).toUSize hbytesFit + szBytes)
    (by rw [hba2Sz]; exact hbytesFit)
  have hba3Sz : ba3.size = mem.size := (ByteArray.size_usetUInt64LE ..).trans hba2Sz
  have href3 : MemRefines ba3 (storeMem _ i64 (rt.toBitVec + 33664#64) newBytes) :=
    memRefines_uset_step href2 (by rw [hba2Sz]; exact hsz) hok3
      (by rw [hba2Sz]; exact hbytesFit) rfl (by rw [hbytesEq]; rfl)
  let ba4 := ba3.usetUInt64LE (rt + natGcdLiveOff).toUSize
    (mem.ugetUInt64LE (rt + natGcdLiveOff).toUSize hliveFit + 1)
    (by rw [hba3Sz]; exact hliveFit)
  have hba4Sz : ba4.size = mem.size := (ByteArray.size_usetUInt64LE ..).trans hba3Sz
  have href4 : MemRefines ba4 (storeMem _ i64 (rt.toBitVec + 33624#64) newLive) :=
    memRefines_uset_step href3 (by rw [hba3Sz]; exact hsz) hok4
      (by rw [hba3Sz]; exact hliveFit) rfl (by rw [hliveEq]; rfl)
  let ba5 := ba4.usetUInt64LE (rt + natGcdPeakLiveOff).toUSize
    (if mem.ugetUInt64LE (rt + natGcdPeakLiveOff).toUSize hpeakFit <
        mem.ugetUInt64LE (rt + natGcdLiveOff).toUSize hliveFit + 1
     then mem.ugetUInt64LE (rt + natGcdLiveOff).toUSize hliveFit + 1
     else mem.ugetUInt64LE (rt + natGcdPeakLiveOff).toUSize hpeakFit)
    (by rw [hba4Sz]; exact hpeakFit)
  have hba5Sz : ba5.size = mem.size := (ByteArray.size_usetUInt64LE ..).trans hba4Sz
  have href5 : MemRefines ba5 (storeMem _ i64 (rt.toBitVec + 33632#64) newPeak) :=
    memRefines_uset_step href4 (by rw [hba4Sz]; exact hsz) hok5
      (by rw [hba4Sz]; exact hpeakFit) rfl (by
        dsimp only [newPeak, newLive]; rw [hpeakEq, hliveEq]
        by_cases hpk :
            UInt64.ofBitVec st.hdr.s_st_peak_live < UInt64.ofBitVec (st.hdr.s_st_live + 1#64)
        · have hpk' :
              UInt64.ofBitVec st.hdr.s_st_peak_live < UInt64.ofBitVec st.hdr.s_st_live + 1 := hpk
          simp only [hpk, hpk', ↓reduceIte]; rfl
        · have hpk' :
              ¬(UInt64.ofBitVec st.hdr.s_st_peak_live < UInt64.ofBitVec st.hdr.s_st_live + 1) := hpk
          simp only [hpk, hpk', ↓reduceIte])
  let p : BitVec 64 := st.hdr.s_cur
  have hremSplit : region p st.rem =
      (region p szBytes.toNat ⋆ region newCur (st.rem - szBytes.toNat)) := by
    have h1 := region_split (a := p) (n1 := szBytes.toNat) (n2 := st.rem - szBytes.toNat)
      (by have := st.curLeEnd; have := hwf.1
          unfold RtC0State.Bounded48 at this; unfold RtC0State.rem; omega)
    rw [Nat.add_sub_of_le hszLeRem] at h1
    have hnew : p + BitVec.ofNat 64 szBytes.toNat = newCur := by
      apply BitVec.eq_of_toNat_eq; simp [newCur, p]
    rwa [hnew] at h1
  have h16Split : region p szBytes.toNat =
      (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) (8 * tg)) := by
    have h1 := region_split (a := p) (n1 := 8) (n2 := 8 + 8 * tg) (by
      have : natGcdMaxLimbs.toNat = 0x01fffffd := rfl; omega)
    have h2 := region_split (a := p + 8#64) (n1 := 8) (n2 := 8 * tg) (by
      have : natGcdMaxLimbs.toNat = 0x01fffffd := rfl; omega)
    rw [show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by bv_omega] at h2
    rw [hszB, show 16 + tg * 8 = 8 + (8 + 8 * tg) by omega, h1, h2]
    ac_rfl
  rw [hremSplit, h16Split] at hm5
  let cs : Nat := if szBytes.toNat < 65536 then szBytes.toNat else 0
  let newObj : LcnfObj :=
    { addr := p, rc := 1#32, csSz := cs, other := 0, tag := mpzTag,
      cap := tg, arrSize := tg, limbs := natToLimbs g tg }
  have hm5c0 : (region p 8 ⋆
      (region (p + 8#64) 8 ⋆ region (p + 16#64) (8 * tg) ⋆
       LcnfC0Rt.At rt.toBitVec hdr5 ⋆ region newCur (st.rem - szBytes.toNat) ⋆ F)) _ :=
    sep_cast hm5 (by ac_rfl)
  obtain ⟨_, hm5_v0⟩ := region_to_cell64_sep hm5c0
  have ⟨hok6, hm6⟩ := store_cell64 newObj.header hm5_v0
  have hm6c8 : (region (p + 8#64) 8 ⋆
      (cell64 p newObj.header ⋆ region (p + 16#64) (8 * tg) ⋆
       LcnfC0Rt.At rt.toBitVec hdr5 ⋆ region newCur (st.rem - szBytes.toNat) ⋆ F)) _ :=
    sep_cast hm6 (by ac_rfl)
  obtain ⟨_, hm6_v8⟩ := region_to_cell64_sep hm6c8
  have ⟨hok7, hm7⟩ := store_cell64 newObj.mpzMeta hm6_v8
  have hp0Fit : (mem.ugetUInt64LE (rt + natGcdCurOff).toUSize hcurFit).toUSize.toNat + 8 ≤
      ba5.size := by
    rw [hba5Sz, hcurN.1, hcurEq]; change st.hdr.s_cur.toNat + 8 ≤ mem.size; omega
  have hhdrWEq : UInt64.ofBitVec newObj.header =
      ((1 : UInt64) ||| ((if szBytes < 65536 then szBytes else 0) <<< 32) |||
        (natGcdMpzTag <<< 56)) := by
    apply UInt64.toBitVec_inj.mp
    unfold LcnfObj.header; dsimp only [newObj, cs]
    have hcs : (if szBytes.toNat < 65536 then szBytes.toNat else 0) =
        (if szBytes < 65536 then szBytes else 0).toNat := by
      by_cases hlt : szBytes.toNat < 65536
      · have hlt' : szBytes < 65536 := hlt; simp [hlt, hlt']
      · have hlt' : ¬(szBytes < 65536) := hlt; simp [hlt, hlt']
    rw [hcs]
    have hbvCs : BitVec.ofNat 64 (if szBytes < 65536 then szBytes else 0).toNat =
        (if szBytes < 65536 then szBytes else 0).toBitVec := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [hbvCs]
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, mpzTag, natGcdMpzTag]
    rw [BitVec.shiftLeft_eq', BitVec.shiftLeft_eq']
    change (1#64 ||| (if szBytes < 65536 then szBytes else 0).toBitVec <<< 32) ||| 0#64 |||
        250#64 <<< 56 =
      (1#64 ||| (if szBytes < 65536 then szBytes else 0).toBitVec <<< 32) ||| 250#64 <<< 56
    simp
  have hmetaWEq : UInt64.ofBitVec newObj.mpzMeta = tgU ||| (tgU <<< 32) := by
    apply UInt64.toBitVec_inj.mp
    unfold LcnfObj.mpzMeta; dsimp only [newObj]
    have hbvTg : BitVec.ofNat 64 tg = tgU.toBitVec := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]
      change tg % 2 ^ 64 = tgU.toNat
      rw [htgU, Nat.mod_eq_of_lt (by have : natGcdMaxLimbs.toNat = 0x01fffffd := rfl; omega)]
    rw [hbvTg]; simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft]
    rw [BitVec.shiftLeft_eq']; rfl
  let ba6 := ba5.usetUInt64LE (mem.ugetUInt64LE (rt + natGcdCurOff).toUSize hcurFit).toUSize
    ((1 : UInt64) ||| ((if szBytes < 65536 then szBytes else 0) <<< 32) |||
      (natGcdMpzTag <<< 56)) hp0Fit
  have hba6Sz : ba6.size = mem.size := (ByteArray.size_usetUInt64LE ..).trans hba5Sz
  have href6 : MemRefines ba6 (storeMem _ i64 p newObj.header) :=
    memRefines_uset_step href5 (by rw [hba5Sz]; exact hsz) hok6 hp0Fit
      (by rw [hcurEq]) hhdrWEq.symm
  have hp8Fit : ((mem.ugetUInt64LE (rt + natGcdCurOff).toUSize hcurFit) + 8).toUSize.toNat + 8 ≤
      ba6.size := by
    rw [hba6Sz]
    exact (natGcd_add_off_toUSize hsz (by
      have h2 : (mem.ugetUInt64LE (rt + natGcdCurOff).toUSize hcurFit).toNat +
          szBytes.toNat ≤ mem.size := hcurN.2
      rw [hszB] at h2
      change (mem.ugetUInt64LE (rt + natGcdCurOff).toUSize hcurFit).toNat + 8 + 8 ≤ mem.size
      omega)).2
  let ba7 := ba6.usetUInt64LE
    ((mem.ugetUInt64LE (rt + natGcdCurOff).toUSize hcurFit) + 8).toUSize
    (tgU ||| (tgU <<< 32)) hp8Fit
  have hba7Sz : ba7.size = mem.size := (ByteArray.size_usetUInt64LE ..).trans hba6Sz
  have href7 : MemRefines ba7 (storeMem _ i64 (p + 8#64) newObj.mpzMeta) :=
    memRefines_uset_step href6 (by rw [hba6Sz]; exact hsz) hok7 hp8Fit
      (by rw [hcurEq]; rfl) hmetaWEq.symm
  have hm7Limbs : (region (p + 16#64) (8 * tg) ⋆
      (cell64 p newObj.header ⋆ cell64 (p + 8#64) newObj.mpzMeta ⋆
       LcnfC0Rt.At rt.toBitVec hdr5 ⋆ region newCur (st.rem - szBytes.toNat) ⋆ F)) _ :=
    sep_cast hm7 (by ac_rfl)
  have hp16Nat : (p + 16#64).toNat + tg * 8 ≤ ba7.size := by
    rw [hba7Sz]
    have h1 : (p + 16#64).toNat = p.toNat + 16 := by
      dsimp only [p]
      rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    dsimp only [p] at h1 ⊢; omega
  obtain ⟨mFinal, hmFinal, hrefFinal⟩ :=
    memRefines_encodeLimbsLE_array64 (v := g) href7 (by rw [hba7Sz]; exact hsz) hp16Nat hm7Limbs
  have hnewCurNat : newCur.toNat = st.hdr.s_cur.toNat + szBytes.toNat := by
    dsimp only [newCur]; rw [BitVec.toNat_add]
    have := st.curLeEnd; have := hwf.1; unfold RtC0State.Bounded48 at this
    unfold RtC0State.rem at hszLeRem
    change (st.hdr.s_cur.toNat + szBytes.toNat) % 2 ^ 64 = st.hdr.s_cur.toNat + szBytes.toNat
    exact Nat.mod_eq_of_lt (by omega)
  let st' : RtC0State :=
    { extraArgs := st.extraArgs, globals := st.globals, freeList := st.freeList,
      hdr := hdr5, workBuf := st.workBuf, smallPools := st.smallPools,
      largeNodes := st.largeNodes, extraLen := st.extraLen, globalsLen := st.globalsLen,
      freeListLen := st.freeListLen, workLen := st.workLen,
      curLeEnd := by
        show newCur.toNat ≤ st.hdr.s_end.toNat
        rw [hnewCurNat]; unfold RtC0State.rem at hszLeRem; omega
      arenaAlign := by
        show newCur.toNat % 8 = 0
        rw [hnewCurNat, hszB]; have := st.arenaAlign; omega
      curNz := by
        show newCur ≠ 0#64; intro h0
        have := congrArg BitVec.toNat h0; rw [hnewCurNat, hszB] at this
        change st.hdr.s_cur.toNat + (16 + tg * 8) = 0 at this; omega }
  have hrem' : st'.rem = st.rem - szBytes.toNat := by
    unfold RtC0State.rem
    show st.hdr.s_end.toNat - newCur.toNat =
      st.hdr.s_end.toNat - st.hdr.s_cur.toNat - szBytes.toNat
    rw [hnewCurNat]; omega
  have hcanon : mpzNatCanon newObj g := by
    have hcsEq : cs = (if 16 + 8 * tg < 65536 then 16 + 8 * tg else 0) := by
      dsimp only [cs]; rw [hszB, Nat.mul_comm tg 8]
    simpa [newObj, hcsEq] using mpzNatCanon_natToLimbs st.curNz st.arenaAlign hgGe htgMax
  have hobjMem : lcnfObjMem newObj =
      (cell64 p newObj.header ⋆ cell64 (p + 8#64) newObj.mpzMeta ⋆
       array64 (p + 16#64) (natToLimbs g tg)) := by
    unfold lcnfObjMem
    simp only [newObj, mpzTag, closureTag, arrayTag, sarrayTag, stringTag,
      show (250 : Nat) ≠ 245 by decide, show (250 : Nat) ≠ 246 by decide,
      show (250 : Nat) ≠ 248 by decide, show (250 : Nat) ≠ 249 by decide, ↓reduceIte]
  have hFinalInv : (bigNumRtInv rt.toBitVec st' scr scrLimbs ⋆
      lcnfHeap (newObj :: objs) ⋆ R) mFinal := by
    unfold bigNumRtInv rtC0Inv lcnfHeap
    rw [hrem', hobjMem]
    exact sep_cast hmFinal (by dsimp only [F]; ac_rfl)
  have hba7Lt : ba7.size < USize.size := by rw [hba7Sz]; exact hsz
  have hp16Fit1 :
      ((mem.ugetUInt64LE (rt + natGcdCurOff).toUSize hcurFit) + 16).toUSize.toNat +
      tg * 8 ≤ mem.size :=
    (natGcd_add_off_toUSize hsz (by
      have h2 : (mem.ugetUInt64LE (rt + natGcdCurOff).toUSize hcurFit).toNat +
          szBytes.toNat ≤ mem.size := hcurN.2
      rw [hszB] at h2
      change (mem.ugetUInt64LE (rt + natGcdCurOff).toUSize hcurFit).toNat + 16 + tg * 8 ≤ mem.size
      omega)).2
  have hp16Fit2 : (UInt64.ofBitVec (p + 16#64)).toUSize.toNat + tg * 8 ≤ ba7.size := by
    rw [hba7Sz]
    have hoEq : (UInt64.ofBitVec (p + 16#64)).toUSize =
        ((mem.ugetUInt64LE (rt + natGcdCurOff).toUSize hcurFit) + 16).toUSize := by
      rw [hcurEq]; rfl
    rw [hoEq]; exact hp16Fit1
  have hEncFinalEq :
      (encodeLimbsLEAux mem.size hsz (natGcdLimbLen g) ba7 hba7Sz
        ((mem.ugetUInt64LE (rt + natGcdCurOff).toUSize hcurFit) + 16).toUSize g hp16Fit1).1 =
      encodeLimbsLE ba7 (UInt64.ofBitVec (p + 16#64)).toUSize tg g hp16Fit2 hba7Lt := by
    have hcongr : ∀ (s1 s2 : Nat) (hsEq : s1 = s2) (h1 : s1 < USize.size) (h2 : s2 < USize.size)
        (hm1 : ba7.size = s1) (hm2 : ba7.size = s2)
        (o1 o2 : USize) (hoEq : o1 = o2)
        (hb1 : o1.toNat + tg * 8 ≤ s1) (hb2 : o2.toNat + tg * 8 ≤ s2),
        (encodeLimbsLEAux s1 h1 tg ba7 hm1 o1 g hb1).1 =
        (encodeLimbsLEAux s2 h2 tg ba7 hm2 o2 g hb2).1 := by
      intro _ _ hsEq; subst hsEq; intro _ _ _ _ _ _ hoEq; subst hoEq; intros; rfl
    have hoEq : ((mem.ugetUInt64LE (rt + natGcdCurOff).toUSize hcurFit) + 16).toUSize =
        (UInt64.ofBitVec (p + 16#64)).toUSize := by rw [hcurEq]; rfl
    exact hcongr mem.size ba7.size hba7Sz.symm hsz hba7Lt hba7Sz rfl _ _ hoEq hp16Fit1 hp16Fit2
  refine ⟨hmemSz, st', newObj :: objs, mFinal,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    by rw [hrem']; exact Nat.sub_le _ _,
    ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩,
    ?_, fun _ ho => List.mem_cons_of_mem _ ho, hFinalInv, ?_⟩
  · simp only [natRep, hgBig, ↓reduceIte]
    refine ⟨?_, newObj, List.mem_cons_self, by rw [hcurEq], hcanon⟩
    rw [hcurEq]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]
    change st.hdr.s_cur.toNat &&& (2 ^ 1 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    have := st.arenaAlign; omega
  · exact Eq.mpr (congrArg (fun b => MemRefines b mFinal) hEncFinalEq) hrefFinal

/-- **Exact Separation-Logic Soundness of `natGcdMemFast` against `bnNatGcdSpec`:**
Whenever concrete `mem : ByteArray` refines an abstract `m : Mem 64` satisfying `bnNatGcdSpec`'s
precondition (`BigNumRtWf`, `natRep a aVal objs`, `natRep b bVal objs`,
`bigNumRtInv ⋆ lcnfHeap objs ⋆ R`) and `natGcdMemFast mem hsz rt a b = some (res, mem')`,
there exist post-states `(st', objs', m')` satisfying `bnNatGcdSpec`'s exact postcondition with
`MemRefines mem' m'` and `mem'.size = mem.size`! -/
public theorem natGcdMemFast_refines_bnNatGcdSpec {mem mem' : ByteArray}
    (hsz : mem.size < USize.size) {rt a b res : UInt64}
    {st : RtC0State} {scr : BitVec 64} {scrLimbs : List (BitVec 64)}
    {objs : List LcnfObj} {aVal bVal : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (href : MemRefines mem m)
    (hwf : BigNumRtWf rt.toBitVec st scr scrLimbs)
    (hna : natRep a.toBitVec aVal objs) (hnb : natRep b.toBitVec bVal objs)
    (hm : (bigNumRtInv rt.toBitVec st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hfast : natGcdMemFast mem hsz rt a b = some (res, mem')) :
    mem'.size = mem.size ∧
    ∃ st' objs' m',
      st'.PreservesMeta st ∧
      st'.rem ≤ st.rem ∧
      BigNumRtWf rt.toBitVec st' scr scrLimbs ∧
      natRep res.toBitVec (Nat.gcd aVal bVal) objs' ∧
      (∀ o ∈ objs, o ∈ objs') ∧
      (bigNumRtInv rt.toBitVec st' scr scrLimbs ⋆ lcnfHeap objs' ⋆ R) m' ∧
      MemRefines mem' m' := by
  have hmHeap : (lcnfHeap objs ⋆ (bigNumRtInv rt.toBitVec st scr scrLimbs ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  unfold natGcdMemFast at hfast
  cases hda : decodeNatArgFast mem hsz a with
  | none => rw [hda] at hfast; cases hfast
  | some pA =>
    cases hdb : decodeNatArgFast mem hsz b with
    | none => rw [hda, hdb] at hfast; cases hfast
    | some pB =>
      rw [hda, hdb] at hfast
      rcases pA with ⟨vA, nA⟩
      rcases pB with ⟨vB, nB⟩
      obtain ⟨hvA, hnA⟩ := decodeNatArgFast_eq_of_natRep hsz href hmHeap hna hda
      obtain ⟨hvB, hnB⟩ := decodeNatArgFast_eq_of_natRep hsz href hmHeap hnb hdb
      subst vA; subst nA; subst vB; subst nB
      dsimp only at hfast
      split at hfast
      · next h00 =>
        cases hfast
        simp only [Bool.and_eq_true, beq_iff_eq] at h00
        have ha0 : aVal = 0 := by
          by_cases h : aVal = 0; · exact h
          · have := limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero h); omega
        have hb0 : bVal = 0 := by
          by_cases h : bVal = 0; · exact h
          · have := limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero h); omega
        refine ⟨rfl, st, objs, m, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          Nat.le_refl _, hwf, ?_, fun _ ho => ho, hm, href⟩
        simp [ha0, hb0, natRep]
      · cases hrtOk : natGcdRtOk mem hsz rt _ with
        | none => rw [hrtOk] at hfast; cases hfast
        | some _ =>
          rw [hrtOk] at hfast
          dsimp only at hfast
          split at hfast
          · next hgSmall =>
            cases hfast
            refine ⟨rfl, st, objs, m, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
              Nat.le_refl _, hwf, ?_, fun _ ho => ho, hm, href⟩
            simp only [natRep, hgSmall, ↓reduceIte]
            apply BitVec.eq_of_toNat_eq
            change ((UInt64.ofNat (Nat.gcd aVal bVal) <<< 1) ||| 1).toNat =
              (BitVec.ofNat 64 (2 * Nat.gcd aVal bVal + 1)).toNat
            rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat',
              show (1 : UInt64).toNat % 64 = 1 from rfl,
              show (1 : UInt64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega : Nat.gcd aVal bVal < 2 ^ 64),
              Nat.shiftLeft_eq, show (2 : Nat) ^ 1 = 2 from rfl,
              Nat.mod_eq_of_lt (by omega : Nat.gcd aVal bVal * 2 < 2 ^ 64),
              BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : 2 * Nat.gcd aVal bVal + 1 < 2 ^ 64)]
            rw [Nat.or_comm, Nat.mul_comm (Nat.gcd aVal bVal) 2,
              show 1 ||| 2 * Nat.gcd aVal bVal = 2 * Nat.gcd aVal bVal + 1 by
                rw [Nat.mul_comm 2, show (2 : Nat) = 2 ^ 1 from rfl,
                  ← Nat.shiftLeft_eq, Nat.or_comm]
                have := Nat.shiftLeft_add_eq_or_of_lt (a := Nat.gcd aVal bVal) (b := 1)
                  (i := 1) (by decide)
                rw [← this, Nat.shiftLeft_eq]]
          · next hgBig =>
            exact natGcdAllocMpzFast_refines_bnNatGcdSpec hsz href hwf hm hgBig hfast

/-! ## 4. `BnNatGcdAt`, Pipeline Transport & Multi-Function Call-Closure Validator -/

/-- Semantic witness that function `fnIdx` (with descriptor `info`) in compiled bytecode `P`
implements `bnNatGcdSpec`. -/
public structure BnNatGcdAt (P : Prog) (fnIdx : Nat) (info : FnInfo) : Prop where
  wf : Prog.wf P = true
  closed : P.closed = true
  hname : ∃ nm, P.findFn nm = some fnIdx
  hinfo : P.fns[fnIdx]? = some info
  harity : info.arity = 3
  hret : info.retCount = 1
  hspec : ∀ (rt a b : BitVec 64) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) (objs : List LcnfObj) (aVal bVal : Nat)
    (R : Mem 64 → Prop) (m : Mem 64),
    BigNumRtWf rt st scr scrLimbs →
    natRep a aVal objs → natRep b bVal objs →
    natGcdOk aVal bVal scrLimbs.length st →
    (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m →
    ∃ (steps : Nat) (res : BitVec 64) (st' : RtC0State)
      (scrLimbs' : List (BitVec 64)) (objs' : List LcnfObj) (m' : Mem 64),
      AVM.run P steps
        { pc := info.entry.toNat,
          frame := AVM.initFrame info.numSlots.toNat
            [UInt64.ofBitVec rt, UInt64.ofBitVec a, UInt64.ofBitVec b],
          retCount := 1,
          mem := m,
          stk := [] } = .done [UInt64.ofBitVec res] m' ∧
      st'.PreservesMeta st ∧ st'.rem ≤ st.rem ∧ BigNumRtWf rt st' scr scrLimbs' ∧
      natRep res (Nat.gcd aVal bVal) objs' ∧ (∀ o ∈ objs, o ∈ objs') ∧
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m'

/-- Build `BnNatGcdAt P fnIdx info` from any `ModuleOk Γ M` containing `bn_nat_gcd` satisfying
`bnNatGcdSpec` (reusing `bn_nat_gcd_wp` via `ModuleOk` + `interpFn_terminates_of_wp` +
`compile_sound`, with zero re-verification of Lehmer GCD). -/
public theorem bnNatGcdAt_of_module {Γ : Env} {M : Module} {P : Prog} {fn : Fn}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hc : compile M = .ok P)
    (hfn : fn ∈ M.fns) (hname : fn.name = "bn_nat_gcd")
    (has : fn.as = [i64, i64, i64]) (hrs : fn.rs = [i64])
    (hgcd : Γ.Has "bn_nat_gcd" bnNatGcdSpec) :
    ∃ idx info, P.findFn "bn_nat_gcd" = some idx ∧
      P.fns[idx]? = some info ∧ BnNatGcdAt P idx info := by
  rcases compile_fn_info hc hfn with
    ⟨idx, info, _, hpfns, _, hfind, _, _, _, _, _, _, _, _, _, harEq, hrcEq, _, _, _⟩
  rw [hname] at hfind
  have har3 : info.arity = 3 := by
    apply UInt16.toNat.inj; rw [harEq, has]; rfl
  have hrc1 : info.retCount = 1 := by
    apply UInt16.toNat.inj; rw [hrcEq, hrs]; rfl
  refine ⟨idx, info, hfind, hpfns, ⟨compile_wf hc, compile_closed hc, ⟨"bn_nat_gcd", hfind⟩,
    hpfns, har3, hrc1, ?_⟩⟩
  intro rt a b st scr scrLimbs objs aVal bVal R m hwf hna hnb hok hm
  let Post : Post [i64] := fun rs m' =>
    ∃ st' scrLimbs' objs',
      st'.PreservesMeta st ∧ st'.rem ≤ st.rem ∧ BigNumRtWf rt st' scr scrLimbs' ∧
      natRep rs.1 (Nat.gcd aVal bVal) objs' ∧ (∀ o ∈ objs, o ∈ objs') ∧
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m'
  let args : Tup Val [i64, i64, i64] := (rt, a, b, ())
  have hspecΓ : Γ "bn_nat_gcd" [i64, i64, i64] [i64] args m Post (fun _ _ _ _ => False) :=
    hgcd args m Post (fun _ _ _ _ => False)
      ⟨st, scr, scrLimbs, objs, aVal, bVal, R, hwf, hna, hnb, hok, hm,
        fun res st' scrLimbs' objs' m' h1 h2 h3 h4 h5 h6 =>
          ⟨st', scrLimbs', objs', h1, h2, h3, h4, h5, h6⟩⟩
  have hwp : Func.wp (Env.ofModule M Γ) fn.body (has.symm ▸ args) m
      (fun r m' => Post (hrs ▸ r) m') (fun _ _ _ _ => False) := by
    refine hM.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), ?_⟩
    cases fn with
    | mk nm as_ rs_ body_ =>
      dsimp only at hname has hrs ⊢
      subst hname; subst has; subst hrs
      exact hspecΓ
  obtain ⟨fuel, res, m', hinterp, hpost⟩ := interpFn_terminates_of_wp hM hext hfn hwp
  obtain ⟨steps, hrun⟩ := compile_sound hc hfn hinterp
  have hbv : ∀ x : BitVec 64, UInt64.ofNat x.toNat = UInt64.ofBitVec x := fun x =>
    UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by simp))
  have hencArgs : encTup (has.symm ▸ args) =
      [UInt64.ofBitVec rt, UInt64.ofBitVec a, UInt64.ofBitVec b] := by
    cases fn with
    | mk nm as_ rs_ body_ =>
      dsimp only at has ⊢; subst has
      simp [args, encTup, encVal, hbv]
  have hencRes : encTup res = [UInt64.ofBitVec (hrs ▸ res).1] := by
    cases fn with
    | mk nm as_ rs_ body_ =>
      dsimp only at hrs ⊢; subst hrs
      rcases res with ⟨r0, ⟨⟩⟩
      simp [encTup, encVal, hbv]
  rw [hname, hencArgs, hencRes] at hrun
  simp only [AVM.init, hfind, hpfns, hrc1] at hrun
  obtain ⟨st', scrLimbs', objs', h1, h2, h3, h4, h5, h6⟩ := hpost
  exact ⟨steps, (hrs ▸ res).1, st', scrLimbs', objs', m',
    by simpa using hrun, h1, h2, h3, h4, h5, h6⟩

/-- `FastInterp.slotAlloc` preserves `BnNatGcdAt`. -/
public theorem bnNatGcdAt_slotAlloc {P : Prog} {idx : Nat} {info : FnInfo}
    (h : BnNatGcdAt P idx info) :
    ∃ info', (slotAlloc P).fns[idx]? = some info' ∧ BnNatGcdAt (slotAlloc P) idx info' := by
  obtain ⟨nm, hfind⟩ := h.hname
  obtain ⟨hfind', hinfo', har', hrc'⟩ := slotAlloc_fn_spec P nm hfind h.hinfo
  refine ⟨_, hinfo', ⟨slotAlloc_wf P h.wf, slotAlloc_closed P h.closed, ⟨nm, hfind'⟩,
    hinfo', har'.trans h.harity, hrc'.trans h.hret, ?_⟩⟩
  intro rt a b st scr scrLimbs objs aVal bVal R m hwf hna hnb hok hm
  obtain ⟨steps, res, st', scrLimbs', objs', m', hrun, h1, h2, h3, h4, h5, h6⟩ :=
    h.hspec rt a b st scr scrLimbs objs aVal bVal R m hwf hna hnb hok hm
  have hrunInit : AVM.run P steps (AVM.init P nm
      [UInt64.ofBitVec rt, UInt64.ofBitVec a, UInt64.ofBitVec b] m) =
      .done [UInt64.ofBitVec res] m' := by
    simp only [AVM.init, hfind, h.hinfo, h.hret]; simpa using hrun
  obtain ⟨steps', hrun'⟩ := slotAlloc_avm_sim h.wf hrunInit
  unfold AVM.init at hrun'
  rw [hfind'] at hrun'; dsimp only at hrun'
  rw [hinfo'] at hrun'; dsimp only at hrun'
  rw [hrc'.trans h.hret] at hrun'
  exact ⟨steps', res, st', scrLimbs', objs', m', by simpa using hrun', h1, h2, h3, h4, h5, h6⟩

/-- `FastInterp.fuse` preserves `BnNatGcdAt`. -/
public theorem bnNatGcdAt_fuse {P : Prog} {idx : Nat} {info : FnInfo}
    (h : BnNatGcdAt P idx info) :
    ∃ info', (fuse P).fns[idx]? = some info' ∧ BnNatGcdAt (fuse P) idx info' := by
  obtain ⟨nm, hfind⟩ := h.hname
  obtain ⟨hfind', hinfo', har', hrc', _⟩ := fuse_fn_spec P nm hfind h.hinfo
  refine ⟨_, hinfo', ⟨fuse_wf P h.wf, fuse_closed P h.closed, ⟨nm, hfind'⟩,
    hinfo', har'.trans h.harity, hrc'.trans h.hret, ?_⟩⟩
  intro rt a b st scr scrLimbs objs aVal bVal R m hwf hna hnb hok hm
  obtain ⟨steps, res, st', scrLimbs', objs', m', hrun, h1, h2, h3, h4, h5, h6⟩ :=
    h.hspec rt a b st scr scrLimbs objs aVal bVal R m hwf hna hnb hok hm
  have hrunInit : AVM.run P steps (AVM.init P nm
      [UInt64.ofBitVec rt, UInt64.ofBitVec a, UInt64.ofBitVec b] m) =
      .done [UInt64.ofBitVec res] m' := by
    simp only [AVM.init, hfind, h.hinfo, h.hret]; simpa using hrun
  obtain ⟨steps', hrun'⟩ := fuse_sound h.wf hrunInit
  unfold AVM.init at hrun'
  rw [hfind'] at hrun'; dsimp only at hrun'
  rw [hinfo'] at hrun'; dsimp only at hrun'
  rw [hrc'.trans h.hret] at hrun'
  exact ⟨steps', res, st', scrLimbs', objs', m', by simpa using hrun', h1, h2, h3, h4, h5, h6⟩

private def pcInClosure (P0 : Prog) (closure : Array Nat) (pc : Nat) : Prop :=
  ∃ j infoJ, closure.contains j = true ∧ P0.fns[j]? = some infoJ ∧
    infoJ.entry.toNat ≤ pc ∧ pc < infoJ.entry.toNat + infoJ.codeLen.toNat

private theorem avm_step_in_fn_range {P : Prog} {info : FnInfo} {s s1 : AVM.State}
    {ins : Instr} (hcl : P.closed = true) (hfn : info ∈ P.fns.toList)
    (hlen : 0 < info.codeLen.toNat)
    (hlo : info.entry.toNat ≤ s.pc) (hhi : s.pc < info.entry.toNat + info.codeLen.toNat)
    (hget : P.code[s.pc]? = some ins) (hwf : ins.wf P.fns info = true)
    (hcr : isCallOrRet ins = false)
    (hstep : AVM.dstep P ins.sem s = .next s1) :
    info.entry.toNat ≤ s1.pc ∧ s1.pc < info.entry.toNat + info.codeLen.toNat ∧ s1.stk = s.stk := by
  have hfall : ins.isTerminator = false →
      info.entry.toNat ≤ s.pc + 1 ∧ s.pc + 1 < info.entry.toNat + info.codeLen.toNat := fun ht =>
    ⟨by omega, closed_next_in_range (prog_closed_fn hcl hfn) hlen hlo hhi hget ht⟩
  cases ins <;>
    first
    | (simp [isCallOrRet] at hcr; done)
    | (simp [Instr.sem, AVM.dstep] at hstep; done)
    | (simp only [Instr.sem, AVM.dstep, AVM.StepResult.next.injEq] at hstep
       rw [← hstep]; dsimp only
       simp only [Instr.wf, tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
       exact ⟨hwf.1, hwf.2, rfl⟩)
    | (have hf := hfall rfl
       simp only [Instr.sem, AVM.dstep, AVM.StepResult.next.injEq] at hstep
       rw [← hstep]; dsimp only
       exact ⟨hf.1, hf.2, rfl⟩)
    | (have hf := hfall rfl
       simp only [Instr.sem, AVM.dstep, AVM.StepResult.next.injEq] at hstep
       rw [← hstep]; dsimp only
       simp only [Instr.wf, tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
       split <;> exact ⟨by omega, by omega, rfl⟩)
    | (have hf := hfall rfl
       simp only [Instr.sem, AVM.dstep] at hstep
       split at hstep
       · cases hstep
       · simp only [AVM.StepResult.next.injEq] at hstep
         rw [← hstep]; dsimp only; exact ⟨hf.1, hf.2, rfl⟩)
    | (have hf := hfall rfl
       simp only [Instr.sem, AVM.dstep] at hstep
       split at hstep
       · cases hstep
       · simp only [AVM.StepResult.next.injEq] at hstep
         rw [← hstep]; dsimp only
         simp only [Instr.wf, tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
         split <;> exact ⟨by omega, by omega, rfl⟩)

private theorem avm_run_closure_transfer {P0 P : Prog} {closure : Array Nat}
    (hwf0 : Prog.wf P0 = true) (hcl0 : P0.closed = true)
    (hmatch : ∀ j, closure.contains j = true →
      ∃ infoJ, P0.fns[j]? = some infoJ ∧ P.fns[j]? = some infoJ ∧
        (∀ k, k < infoJ.codeLen.toNat →
          P.code[infoJ.entry.toNat + k]? = P0.code[infoJ.entry.toNat + k]?) ∧
        (∀ k, k < infoJ.codeLen.toNat →
          match P0.code[infoJ.entry.toNat + k]? with
          | some (.call c _ _) => closure.contains c.toNat = true
          | _ => True)) :
    ∀ (steps : Nat) (s : AVM.State) {rs : List UInt64} {m' : Mem 64},
      pcInClosure P0 closure s.pc →
      (∀ sv ∈ s.stk, pcInClosure P0 closure sv.pc) →
      AVM.run P0 steps s = .done rs m' →
      AVM.run P steps s = .done rs m' := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ h; cases h
  | succ k ih =>
    intro s rs m' hpc hstk hrun
    rcases hpc with ⟨j, infoJ, hjMem, hfn0J, hlo, hhi⟩
    obtain ⟨infoJ', hfn0J', hfnPJ, hcodeEq, hcalls⟩ := hmatch j hjMem
    have hEqInfo : infoJ' = infoJ := Option.some.inj (hfn0J'.symm.trans hfn0J)
    subst infoJ'
    have hfnMem : infoJ ∈ P0.fns.toList := by
      have h := Array.getElem?_eq_some_iff.mp hfn0J
      exact Array.mem_toList_iff.mpr (h.2 ▸ Array.getElem_mem h.1)
    have ⟨_, hlenPos, hbound, _, hwfr⟩ := prog_wf_fn_props hwf0 hfnMem
    have hpc0 : s.pc < P0.code.size := by omega
    have hget0 : P0.code[s.pc]? = some (P0.code[s.pc]'hpc0) := Array.getElem?_eq_getElem hpc0
    have hgetP : P.code[s.pc]? = some (P0.code[s.pc]'hpc0) := by
      have h1 := hcodeEq (s.pc - infoJ.entry.toNat) (by omega)
      rw [show infoJ.entry.toNat + (s.pc - infoJ.entry.toNat) = s.pc by omega] at h1
      exact h1.trans hget0
    obtain ⟨ins', hget', hwfIns'⟩ := wfRange_getElem _ _ _ hwfr hlo hhi
    have hwfIns : (P0.code[s.pc]'hpc0).wf P0.fns infoJ = true := by
      have heq := Option.some.inj (hget0.symm.trans hget')
      rwa [heq]
    have hstepEq : AVM.step P s = AVM.step P0 s := by
      unfold AVM.step
      rw [hgetP, hget0]
      cases hins : P0.code[s.pc]'hpc0 with
      | call c ab rb =>
        have hcIn := hcalls (s.pc - infoJ.entry.toNat) (by omega)
        rw [show infoJ.entry.toNat + (s.pc - infoJ.entry.toNat) = s.pc by omega,
          hget0, hins] at hcIn
        obtain ⟨infoC, hfn0C, hfnPC, _, _⟩ := hmatch c.toNat hcIn
        simp [Instr.sem, AVM.dstep, hfn0C, hfnPC]
      | _ => rfl
    unfold AVM.run at hrun ⊢
    rw [hstepEq]
    cases hs : AVM.step P0 s with
    | trap => rw [hs] at hrun; cases hrun
    | done rs1 m1 => rw [hs] at hrun; exact hrun
    | next s1 =>
      rw [hs] at hrun
      have hdstep : AVM.dstep P0 (P0.code[s.pc]'hpc0).sem s = .next s1 := by
        unfold AVM.step at hs; rwa [hget0] at hs
      by_cases hcr : isCallOrRet (P0.code[s.pc]'hpc0) = false
      · have hpr := avm_step_in_fn_range hcl0 hfnMem hlenPos hlo hhi hget0 hwfIns hcr hdstep
        exact ih s1 ⟨j, infoJ, hjMem, hfn0J, hpr.1, hpr.2.1⟩ (hpr.2.2 ▸ hstk) hrun
      · cases hins : P0.code[s.pc]'hpc0 with
        | call c ab rb =>
          rw [hins] at hdstep
          have hcIn := hcalls (s.pc - infoJ.entry.toNat) (by omega)
          rw [show infoJ.entry.toNat + (s.pc - infoJ.entry.toNat) = s.pc by omega,
            hget0, hins] at hcIn
          obtain ⟨infoC, hfn0C, _, _, _⟩ := hmatch c.toNat hcIn
          have hfnCMem : infoC ∈ P0.fns.toList := by
            have h := Array.getElem?_eq_some_iff.mp hfn0C
            exact Array.mem_toList_iff.mpr (h.2 ▸ Array.getElem_mem h.1)
          have ⟨_, hlenC, _, _, _⟩ := prog_wf_fn_props hwf0 hfnCMem
          simp only [Instr.sem, AVM.dstep, hfn0C, AVM.StepResult.next.injEq] at hdstep
          subst hdstep
          have hretIn : s.pc + 1 < infoJ.entry.toNat + infoJ.codeLen.toNat :=
            closed_next_in_range (prog_closed_fn hcl0 hfnMem) hlenPos hlo hhi
              (by rwa [hins] at hget0) rfl
          refine ih _ ⟨c.toNat, infoC, hcIn, hfn0C, Nat.le_refl _,
            Nat.lt_add_of_pos_right hlenC⟩ ?_ hrun
          intro sv hsv
          rcases List.mem_cons.mp hsv with rfl | hsv'
          · exact ⟨j, infoJ, hjMem, hfn0J, Nat.le_trans hlo (Nat.le_succ _), hretIn⟩
          · exact hstk sv hsv'
        | ret rb =>
          rw [hins] at hdstep
          cases hst : s.stk with
          | nil => simp [Instr.sem, AVM.dstep, hst] at hdstep
          | cons sv rest =>
            simp only [Instr.sem, AVM.dstep, hst, AVM.StepResult.next.injEq] at hdstep
            subst hdstep
            refine ih _ (hstk sv (by rw [hst]; exact List.mem_cons_self)) ?_ hrun
            intro sv' hsv'
            exact hstk sv' (by rw [hst]; exact List.mem_cons_of_mem _ hsv')
        | _ => rw [hins] at hcr; simp [isCallOrRet] at hcr

/-- **Call-closure structural bytecode-equality transfer (`checkBnNatGcdClosure`):**
If reference program `P0` satisfies `BnNatGcdAt P0 fnIdx info0`, then ANY well-formed closed
program `P` passing `checkBnNatGcdClosure P0 P fnIdx closure = true` (which checks
`checkBnNatGcdSlice P fnIdx (extractSlice P0.code info0)` plus matching `FnInfo`/slices on the
closed callee set `closure`, such as Lehmer `bn_nat_gcd`'s 7-fn closure in `bignumFiOptMod`)
satisfies `BnNatGcdAt P fnIdx info0`! -/
public theorem bnNatGcdAt_of_checkBnNatGcdClosure {P0 P : Prog} {fnIdx : Nat}
    {info0 : FnInfo} {closure : Array Nat} {nm : String}
    (h0 : BnNatGcdAt P0 fnIdx info0)
    (hwf : Prog.wf P = true) (hcl : P.closed = true)
    (hfind : P.findFn nm = some fnIdx)
    (hchk : checkBnNatGcdClosure P0 P fnIdx closure = true) :
    BnNatGcdAt P fnIdx info0 := by
  unfold checkBnNatGcdClosure at hchk
  rw [h0.hinfo] at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hIn, _⟩, hAll⟩ := hchk
  have hmatch : ∀ j, closure.contains j = true →
      ∃ infoJ, P0.fns[j]? = some infoJ ∧ P.fns[j]? = some infoJ ∧
        (∀ k, k < infoJ.codeLen.toNat →
          P.code[infoJ.entry.toNat + k]? = P0.code[infoJ.entry.toNat + k]?) ∧
        (∀ k (hk : k < infoJ.codeLen.toNat),
          match P0.code[infoJ.entry.toNat + k]? with
          | some (.call c _ _) => closure.contains c.toNat = true
          | _ => True) := by
    intro j hj
    have hmem : j ∈ closure.toList := by
      have h1 : j ∈ closure := Array.contains_iff_mem.mp hj
      exact Array.mem_toList_iff.mpr h1
    obtain ⟨idx, hidx, hjEq⟩ := List.getElem_of_mem hmem
    have hidx' : idx < closure.size := by simpa using hidx
    have hOne := Array.all_eq_true.mp hAll idx hidx'
    have hjEq' : closure[idx]'hidx' = j := hjEq
    rw [hjEq'] at hOne
    cases hfn0J : P0.fns[j]? with
    | none => rw [hfn0J] at hOne; cases hOne
    | some infoJ =>
      rw [hfn0J] at hOne
      simp only [Bool.and_eq_true] at hOne
      obtain ⟨hSl, hCalls⟩ := hOne
      unfold checkFnSliceMatch at hSl
      rw [hfn0J] at hSl
      cases hfnPJ : P.fns[j]? with
      | none => rw [hfnPJ] at hSl; cases hSl
      | some infoP =>
        rw [hfnPJ] at hSl
        simp only [Bool.and_eq_true, beq_iff_eq] at hSl
        obtain ⟨⟨⟨⟨⟨hEnt, hLen⟩, hNS⟩, hAr⟩, hRc⟩, hSeg⟩ := hSl
        have hEqInfo : infoP = infoJ := by
          cases infoP; cases infoJ; simp_all
        subst infoP
        obtain ⟨hleP, hgetP⟩ := checkCodeSegAt_sound hSeg
        have hfnMem : infoJ ∈ P0.fns.toList := by
          have h := Array.getElem?_eq_some_iff.mp hfn0J
          exact Array.mem_toList_iff.mpr (h.2 ▸ Array.getElem_mem h.1)
        have ⟨_, _, hbound0, _, _⟩ := prog_wf_fn_props h0.wf hfnMem
        refine ⟨infoJ, rfl, rfl, ?_, ?_⟩
        · intro k hk
          have hk' : k < (extractSlice P0.code infoJ).size := by rw [extractSlice_size]; exact hk
          have hP : P.code[infoJ.entry.toNat + k]? =
              some (P.code[infoJ.entry.toNat + k]'(by omega)) :=
            Array.getElem?_eq_getElem (by omega)
          have hP0 : P0.code[infoJ.entry.toNat + k]? =
              some (P0.code[infoJ.entry.toNat + k]'(by omega)) :=
            Array.getElem?_eq_getElem (by omega)
          rw [hP, hP0, hgetP k hk']
          simp [extractSlice, show infoJ.entry.toNat + k < P0.code.size by omega]
        · intro k hk
          have hk' : k < (extractSlice P0.code infoJ).size := by rw [extractSlice_size]; exact hk
          have h0k : P0.code[infoJ.entry.toNat + k]? =
              some (P0.code[infoJ.entry.toNat + k]'(by omega)) :=
            Array.getElem?_eq_getElem (by omega)
          rw [h0k]
          have hck := Array.all_eq_true.mp hCalls k hk'
          have hslk : (extractSlice P0.code infoJ)[k]'hk' =
              P0.code[infoJ.entry.toNat + k]'(by omega) := by
            simp [extractSlice, show infoJ.entry.toNat + k < P0.code.size by omega]
          rw [hslk] at hck
          cases hIns : P0.code[infoJ.entry.toNat + k]'(by omega) with
          | call c _ _ => rw [hIns] at hck; exact hck
          | _ => trivial
  obtain ⟨info0', hfn0', hfnP0, _, _⟩ := hmatch fnIdx hIn
  have hEq0 : info0' = info0 := Option.some.inj (hfn0'.symm.trans h0.hinfo)
  subst info0'
  have hfn0Mem : info0 ∈ P0.fns.toList := by
    have h := Array.getElem?_eq_some_iff.mp h0.hinfo
    exact Array.mem_toList_iff.mpr (h.2 ▸ Array.getElem_mem h.1)
  have ⟨_, hlenPos, _, _, _⟩ := prog_wf_fn_props h0.wf hfn0Mem
  refine ⟨hwf, hcl, ⟨nm, hfind⟩, hfnP0, h0.harity, h0.hret, ?_⟩
  intro rt a b st scr scrLimbs objs aVal bVal R m hwfRt hna hnb hok hm
  obtain ⟨steps, res, st', scrLimbs', objs', m', hrun0, h1, h2, h3, h4, h5, h6⟩ :=
    h0.hspec rt a b st scr scrLimbs objs aVal bVal R m hwfRt hna hnb hok hm
  have hrunP := avm_run_closure_transfer h0.wf h0.closed hmatch steps _
    ⟨fnIdx, info0, hIn, h0.hinfo, Nat.le_refl _, Nat.lt_add_of_pos_right hlenPos⟩
    (fun _ h => by cases h) hrun0
  exact ⟨steps, res, st', scrLimbs', objs', m', hrunP, h1, h2, h3, h4, h5, h6⟩

/-! ## 5. `VM.stepSafe` (`VMStepRel`) & `CallBank` (`PackStateRel`) Refinement Theorems -/

private theorem initFrame_getElem_lt3 (ns : Nat) (rt a b : UInt64) (hns : 3 ≤ ns) :
    AVM.frameGet (AVM.initFrame ns [rt, a, b]) 0 = rt ∧
    AVM.frameGet (AVM.initFrame ns [rt, a, b]) 1 = a ∧
    AVM.frameGet (AVM.initFrame ns [rt, a, b]) 2 = b := by
  have hget : ∀ (k : Nat) (hk : k < 3),
      (AVM.initFrame ns [rt, a, b]).getD k 0 = [rt, a, b][k]'hk := by
    intro k hk
    unfold AVM.initFrame
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
      List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by simp; omega)]
    rfl
  exact ⟨hget 0 (by decide), hget 1 (by decide), hget 2 (by decide)⟩

private theorem readSlice_one_eq {hi : ByteArray} (hhi : hi.size < USize.size)
    {base rc : UInt16} (hrc : rc = 1) (hres : Frame.SliceOk hi base rc) :
    Frame.readSlice hi base rc hres hhi =
      [Frame.get hi base
        (by have h := hres.2 0 (by rw [hrc]; decide); simpa [Frame.SlotOk] using h) hhi] := by
  subst hrc
  rw [Frame.readSlice, Frame.readSliceAux]
  simp only [show ((1 : UInt16) == 0) = false by decide, Bool.false_eq_true, ↓reduceDIte]
  rw [Frame.readSliceAux]
  simp only [show ((1 : UInt16) - 1 == 0) = true by decide, ↓reduceDIte, List.cons.injEq, and_true]
  simp [Frame.get, Frame.slotGet, UInt16.add_zero]

private theorem copySliceAux_zero_eq (srcHi : ByteArray) (srcBase : UInt16)
    (dstHi : ByteArray) (dstBase count i rem : UInt16) (hrem : rem = 0)
    (hsrc : Frame.SliceOk srcHi srcBase count) (hdst : Frame.SliceOk dstHi dstBase count)
    (hsrcSz : srcHi.size < USize.size) (hdstSz : dstHi.size < USize.size)
    (hir : i.toNat + rem.toNat = count.toNat) :
    Frame.copySliceAux srcHi srcBase dstHi dstBase count i rem hsrc hdst hsrcSz hdstSz hir =
      dstHi := by
  subst hrem; unfold Frame.copySliceAux; simp

private theorem copySlice_one_eq {src dst : ByteArray} {sb db rc : Slot}
    (hrc : rc = 1) (hsrc : src.size < USize.size) (hdst : dst.size < USize.size)
    (h1 : Frame.SliceOk src sb rc) (h2 : Frame.SliceOk dst db rc) :
    Frame.copySlice src sb dst db rc h1 h2 hsrc hdst =
      Frame.set dst db
        (Frame.get src sb
          (by have h := h1.2 0 (by rw [hrc]; decide); simpa [Frame.SlotOk] using h) hsrc)
        (by have h := h2.2 0 (by rw [hrc]; decide); simpa [Frame.SlotOk] using h) hdst := by
  subst hrc
  rw [Frame.copySlice, Frame.copySliceAux]
  simp only [show ((1 : UInt16) == 0) = false by decide, Bool.false_eq_true, ↓reduceDIte]
  exact (copySliceAux_zero_eq _ _ _ _ _ _ _ (by decide) _ _ _ _ _).trans
    (by simp [Frame.get, Frame.set, Frame.slotGet, Frame.slotSet, UInt16.add_zero])

private theorem vmStepRel_of_avm_done_gcd {P : Prog} (hwf : Prog.wf P = true) :
    ∀ (steps : Nat) (a : AVM.State) (c : VM.State) {rs : List UInt64} {m' : Mem 64},
      StateRel P a c →
      AVM.run P steps a = .done rs m' →
      ∃ mem', mem'.size = c.mem.size ∧ MemRefines mem' m' ∧ VMStepRel P c (.done rs mem') := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ h; cases h
  | succ k ih =>
    intro a c rs m' hrel hrun
    unfold AVM.run at hrun
    cases hstep : AVM.step P a with
    | trap => rw [hstep] at hrun; cases hrun
    | done rsA mA =>
      rw [hstep] at hrun; cases hrun
      obtain ⟨hs, hmatch⟩ := stepSafe_sim hwf hrel (by simp [hstep])
      rw [hstep] at hmatch
      cases hvm : VM.stepSafe P c hs with
      | next _ => rw [hvm] at hmatch; exact False.elim hmatch
      | done rs' mem' =>
        rw [hvm] at hmatch
        have hsz := VM.stepSafe_mem_size P c hs
        rw [hvm] at hsz
        exact ⟨mem', hsz, hmatch.2, hmatch.1 ▸ VMStepRel.one hs _ hvm⟩
    | next a1 =>
      rw [hstep] at hrun
      obtain ⟨hs, hmatch⟩ := stepSafe_sim hwf hrel (by simp [hstep])
      rw [hstep] at hmatch
      cases hvm : VM.stepSafe P c hs with
      | done _ _ => rw [hvm] at hmatch; exact False.elim hmatch
      | next c1 =>
        rw [hvm] at hmatch
        have hsz1 := VM.stepSafe_mem_size P c hs
        rw [hvm] at hsz1
        obtain ⟨mem', hsz2, href', hrel'⟩ := ih a1 c1 hmatch hrun
        exact ⟨mem', hsz2.trans hsz1, href', VMStepRel.trans hs hvm _ hrel'⟩

private theorem vmStepRel_reachIn_caller_ret1 {P : Prog} (hwf : Prog.wf P = true) :
    ∀ (steps : Nat) (a : AVM.State) (c : VM.State)
      (savedA : AVM.SavedFrame) (restA : List AVM.SavedFrame)
      (savedC : VM.SavedFrame) (restC : List VM.SavedFrame)
      (resVM : UInt64) (m' : Mem 64),
      0 < steps →
      StateRel P a c →
      (∃ s0 : AVM.State, a = { s0 with stk := s0.stk ++ (savedA :: restA) } ∧
        AVM.run P steps s0 = .done [resVM] m') →
      (∃ prefC : List VM.SavedFrame, c.stk = prefC ++ (savedC :: restC) ∧
        prefC.length = (a.stk.length - (savedA :: restA).length)) →
      ∃ (hsOk : Frame.SlotOk savedC.hi savedC.retBase)
        (hsSz : savedC.hi.size < USize.size)
        (mem' : ByteArray),
        mem'.size = c.mem.size ∧ MemRefines mem' m' ∧
        VMStepRel P c (.next ⟨savedC.pc,
          Frame.set savedC.hi savedC.retBase resVM hsOk hsSz,
          mem', restC, savedC.retCount⟩) := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ _ _ _ hpos; omega
  | succ k ih =>
    intro a c savedA restA savedC restC resVM m' _ hrel ⟨s0, haEq, hrun0⟩ ⟨prefC, hcStk, hprefLen⟩
    unfold AVM.run at hrun0
    cases hcode : P.code[s0.pc]? with
    | none => simp [AVM.step, hcode] at hrun0
    | some ins =>
      have hpcEq : a.pc = s0.pc := by rw [haEq]
      have hstepS0 : AVM.step P s0 = AVM.dstep P ins.sem s0 := by simp [AVM.step, hcode]
      have hstepA : AVM.step P a = AVM.dstep P ins.sem a := by simp [AVM.step, hpcEq, hcode]
      rw [hstepS0] at hrun0
      by_cases hcr : isCallOrRet ins = false
      · have ⟨hnc, hnr⟩ := instr_nonCallRet_sem hcr
        have hm0 := dstep_nonCallRet_stk_append P ins.sem s0 (savedA :: restA) hnc hnr
        cases hd : AVM.dstep P ins.sem s0 with
        | trap => rw [hd] at hrun0; cases hrun0
        | done _ _ => rw [hd] at hm0; exact False.elim hm0
        | next s1 =>
          rw [hd] at hrun0 hm0
          have hStepA_val : AVM.step P a = .next { s1 with stk := s1.stk ++ savedA :: restA } := by
            rw [hstepA, haEq]; exact hm0.1
          obtain ⟨hsC, hmatch⟩ := stepSafe_sim hwf hrel (by rw [hStepA_val]; simp)
          rw [hStepA_val] at hmatch
          cases hvm : VM.stepSafe P c hsC with
          | done _ _ => rw [hvm] at hmatch; exact False.elim hmatch
          | next c1 =>
            rw [hvm] at hmatch
            have hpcC : c.pc.toNat = s0.pc := by rw [← hpcEq, hrel.2.1]
            have hcodeC : P.code.uget c.pc hsC.hpc = ins := by
              have h1 : P.code[c.pc.toNat]? = some ins := by rw [hpcC]; exact hcode
              have h2 : P.code[c.pc.toNat]? = some (P.code[c.pc.toNat]'hsC.hpc) :=
                Array.getElem?_eq_getElem hsC.hpc
              exact Option.some.inj (h2.symm.trans h1)
            have hc1Stk : c1.stk = c.stk := by
              rw [stepSafe_at hcodeC] at hvm
              obtain ⟨_, _, _, h1, _⟩ := stepSafeAux_nonCallRet_next c.pc c.hi c.mem
                ⟨c.stk, [], c.retCount, 0⟩ ⟨[], [], 0, 0⟩ hsC.hmem hsC.hhi
                (fun _ hx => by cases hx) (fun _ hx => by cases hx) ins hcr
                (hcodeC ▸ hsC.hins) (instrSafe_nonCallRet_irrel hcr (hcodeC ▸ hsC.hins))
              rw [h1] at hvm; cases hvm; rfl
            have hsz1 := VM.stepSafe_mem_size P c hsC
            rw [hvm] at hsz1
            obtain ⟨hsOk, hsSz, mem', hsz2, href', htr⟩ :=
              ih _ c1 savedA restA savedC restC resVM m'
              (by cases k with | zero => simp [AVM.run] at hrun0 | succ _ => omega)
              hmatch ⟨s1, rfl, hrun0⟩
              ⟨prefC, hc1Stk.trans hcStk, by
                rw [haEq] at hprefLen; simp [hm0.2] at hprefLen ⊢; exact hprefLen⟩
            exact ⟨hsOk, hsSz, mem', hsz2.trans hsz1, href', VMStepRel.trans hsC hvm _ htr⟩
      · cases ins with
        | ret resBase =>
          cases hs0Stk : s0.stk with
          | nil =>
            have hpref0 : prefC = [] := by
              have h1 : a.stk.length = (savedA :: restA).length := by rw [haEq, hs0Stk]; simp
              have h2 : prefC.length = 0 := by omega
              exact List.eq_nil_of_length_eq_zero h2
            subst hpref0
            simp only [List.nil_append] at hcStk
            dsimp only [Instr.sem, AVM.dstep] at hrun0
            rw [hs0Stk] at hrun0
            dsimp only at hrun0
            simp only [AVM.RunResult.done.injEq] at hrun0
            rcases hrun0 with ⟨hrs0, hm'Eq⟩
            have hrc1 : s0.retCount = 1 := by
              have hlenRS : ∀ (f : List UInt64) (b n : Nat), (AVM.readSlice f b n).length = n := by
                intro f b n
                induction n generalizing b with
                | zero => rfl
                | succ m ih => simp [AVM.readSlice, ih]
              have hl := congrArg List.length hrs0
              rw [hlenRS] at hl
              exact hl
            have hStepA_val : AVM.step P a = .next
                { pc := savedA.pc,
                  frame := AVM.writeSlice savedA.frame savedA.retBase.toNat [resVM],
                  retCount := savedA.retCount, mem := s0.mem, stk := restA } := by
              rw [hstepA, haEq, hs0Stk]
              dsimp only [Instr.sem, AVM.dstep]
              simp only [List.nil_append]
              rw [hrs0]
            obtain ⟨hsC, hmatch⟩ := stepSafe_sim hwf hrel (by rw [hStepA_val]; simp)
            have hpcC : c.pc.toNat = s0.pc := by rw [← hpcEq, hrel.2.1]
            have hcodeC : P.code.uget c.pc hsC.hpc = .ret resBase := by
              have h1 : P.code[c.pc.toNat]? = some (.ret resBase) := by rw [hpcC]; exact hcode
              have h2 : P.code[c.pc.toNat]? = some (P.code[c.pc.toNat]'hsC.hpc) :=
                Array.getElem?_eq_getElem hsC.hpc
              exact Option.some.inj (h2.symm.trans h1)
            have hrcC1 : c.retCount = 1 := by
              apply UInt16.toNat.inj
              have := hrel.2.2.2.2.1
              rw [haEq, hrc1] at this
              change c.retCount.toNat = 1
              omega
            have hinsRet : VM.InstrSafe P c (.ret resBase) := hcodeC ▸ hsC.hins
            have hdstOk : savedC.hi.size < USize.size ∧
                Frame.SliceOk savedC.hi savedC.retBase c.retCount := by
              have := hinsRet.2; rw [hcStk] at this; exact this
            have hsOk : Frame.SlotOk savedC.hi savedC.retBase := by
              have h1 := hdstOk.2.2 0 (by rw [hrcC1]; decide)
              simpa [Frame.SlotOk] using h1
            have hresVal : Frame.get c.hi resBase
                (by have h1 := hinsRet.1.2 0 (by rw [hrcC1]; decide); simpa [Frame.SlotOk] using h1)
                hsC.hhi = resVM := by
              obtain ⟨fn, hfnMem, hfrC, hloFn, hhiFn, hrcFn⟩ := hrel.2.2.2.2.2.1
              have ⟨_, _, _, _, hwfr⟩ := prog_wf_fn_props hwf hfnMem
              obtain ⟨ins', hget', hwfIns'⟩ :=
                wfRange_getElem fn.entry.toNat fn.codeLen.toNat s0.pc hwfr
                (by rw [← hpcEq]; exact hloFn) (by rw [← hpcEq]; exact hhiFn)
              have heqIns : ins' = .ret resBase := Option.some.inj (hget'.symm.trans hcode)
              rw [heqIns] at hwfIns'
              simp only [Instr.wf, decide_eq_true_eq] at hwfIns'
              have hrcFn1 : fn.retCount.toNat = 1 := by rw [← hrcFn, haEq, hrc1]
              have hltNs : resBase.toNat < fn.numSlots.toNat := by omega
              have hgetEq := hfrC.get (s := resBase) hltNs
                (by have h1 := hinsRet.1.2 0 (by rw [hrcC1]; decide); simpa [Frame.SlotOk] using h1)
                hsC.hhi
              rw [hgetEq, haEq]
              dsimp only
              rw [hrc1] at hrs0
              simp only [AVM.readSlice, List.cons.injEq, and_true] at hrs0
              exact hrs0
            have hvmRet : VM.stepSafe P c hsC =
                .next ⟨savedC.pc, Frame.set savedC.hi savedC.retBase resVM hsOk hdstOk.1,
                  c.mem, restC, savedC.retCount⟩ := by
              rw [stepSafe_at hcodeC]
              dsimp only [VM.stepSafeAux]
              unfold VM.execRet
              cases c with
              | mk cpc chi cmem cstk crc =>
                dsimp only at hcStk hrcC1 hsOk hdstOk hresVal ⊢
                subst hcStk; subst hrcC1
                dsimp only [VM.LoopOut.toStepOut]
                congr 2
                rw [Frame.copyRetFast_eq, copySlice_one_eq rfl hsC.hhi hdstOk.1 hinsRet.1 hdstOk.2,
                  hresVal]
            rw [hStepA_val, hvmRet] at hmatch
            exact ⟨hsOk, hdstOk.1, c.mem, rfl, hm'Eq ▸ hmatch.2.2.2.1, VMStepRel.one hsC _ hvmRet⟩
          | cons svA srA =>
            have hprefPos : 0 < prefC.length := by
              rw [hprefLen, haEq, hs0Stk]; simp; omega
            cases prefC with
            | nil => simp at hprefPos
            | cons svC srC =>
              simp only [List.cons_append] at hcStk
              dsimp only [Instr.sem, AVM.dstep] at hrun0
              rw [hs0Stk] at hrun0
              have hStepA_val : AVM.step P a = .next
                  { pc := svA.pc,
                    frame := AVM.writeSlice svA.frame svA.retBase.toNat
                      (AVM.readSlice s0.frame resBase.toNat s0.retCount),
                    retCount := svA.retCount, mem := s0.mem,
                    stk := srA ++ savedA :: restA } := by
                rw [hstepA, haEq, hs0Stk]
                simp only [Instr.sem, AVM.dstep, List.cons_append]
              obtain ⟨hsC, hmatch⟩ := stepSafe_sim hwf hrel (by rw [hStepA_val]; simp)
              rw [hStepA_val] at hmatch
              cases hvm : VM.stepSafe P c hsC with
              | done _ _ => rw [hvm] at hmatch; exact False.elim hmatch
              | next c1 =>
                rw [hvm] at hmatch
                have hpcC : c.pc.toNat = s0.pc := by rw [← hpcEq, hrel.2.1]
                have hcodeC : P.code.uget c.pc hsC.hpc = .ret resBase := by
                  have h1 : P.code[c.pc.toNat]? = some (.ret resBase) := by rw [hpcC]; exact hcode
                  have h2 : P.code[c.pc.toNat]? = some (P.code[c.pc.toNat]'hsC.hpc) :=
                    Array.getElem?_eq_getElem hsC.hpc
                  exact Option.some.inj (h2.symm.trans h1)
                have hc1Stk : c1.stk = srC ++ savedC :: restC := by
                  rw [stepSafe_at hcodeC] at hvm
                  dsimp only [VM.stepSafeAux] at hvm
                  unfold VM.execRet at hvm
                  cases c with
                  | mk cpc chi cmem cstk crc =>
                    dsimp only at hcStk hvm
                    subst hcStk
                    dsimp only [VM.LoopOut.toStepOut] at hvm
                    cases hvm; rfl
                have hsz1 := VM.stepSafe_mem_size P c hsC
                rw [hvm] at hsz1
                obtain ⟨hsOk, hsSz, mem', hsz2, href', htr⟩ :=
              ih _ c1 savedA restA savedC restC resVM m'
                  (by cases k with | zero => simp [AVM.run] at hrun0 | succ _ => omega)
                  hmatch ⟨_, rfl, hrun0⟩
                  ⟨srC, hc1Stk, by
                    rw [haEq, hs0Stk] at hprefLen; simp [List.length_append] at hprefLen ⊢; omega⟩
                exact ⟨hsOk, hsSz, mem', hsz2.trans hsz1, href', VMStepRel.trans hsC hvm _ htr⟩
        | call fnIdx ab rb =>
          dsimp only [Instr.sem, AVM.dstep] at hrun0
          cases hf : P.fns[fnIdx.toNat]? with
          | none => rw [hf] at hrun0; cases hrun0
          | some callee =>
            rw [hf] at hrun0
            have hStepA_val : AVM.step P a = .next
                { pc := callee.entry.toNat,
                  frame := AVM.initFrame callee.numSlots.toNat
                    (AVM.readSlice s0.frame ab.toNat callee.arity.toNat),
                  retCount := callee.retCount.toNat, mem := s0.mem,
                  stk := ⟨s0.pc + 1, s0.frame, s0.retCount, rb⟩ ::
                    (s0.stk ++ savedA :: restA) } := by
              rw [hstepA, haEq]
              simp only [Instr.sem, AVM.dstep, hf]
            obtain ⟨hsC, hmatch⟩ := stepSafe_sim hwf hrel (by rw [hStepA_val]; simp)
            rw [hStepA_val] at hmatch
            cases hvm : VM.stepSafe P c hsC with
            | done _ _ => rw [hvm] at hmatch; exact False.elim hmatch
            | next c1 =>
              rw [hvm] at hmatch
              have hpcC : c.pc.toNat = s0.pc := by rw [← hpcEq, hrel.2.1]
              have hcodeC : P.code.uget c.pc hsC.hpc = .call fnIdx ab rb := by
                have h1 : P.code[c.pc.toNat]? = some (.call fnIdx ab rb) := by
                  rw [hpcC]; exact hcode
                have h2 : P.code[c.pc.toNat]? = some (P.code[c.pc.toNat]'hsC.hpc) :=
                  Array.getElem?_eq_getElem hsC.hpc
                exact Option.some.inj (h2.symm.trans h1)
              have hc1Stk : ∃ svNew, c1.stk = svNew :: (prefC ++ savedC :: restC) := by
                rw [stepSafe_at hcodeC] at hvm
                dsimp only [VM.stepSafeAux] at hvm
                unfold VM.execCall at hvm
                dsimp only at hvm
                have hfin : ∀ (callee : FnInfo)
                    (harg : Frame.SliceOk c.hi ab callee.arity)
                    (har : callee.arity.toNat ≤ callee.numSlots.toNat)
                    (res : Frame.AllocRes)
                    (hbp : Frame.BytePrefix (Frame.initRegs callee.numSlots) res.buf),
                    (VM.finishAlloc callee c.pc c.hi c.mem c.stk ab rb c.retCount 0 hsC.hhi
                      harg har res hbp).toStepOut = .next c1 →
                    ∃ svNew, c1.stk = svNew :: (prefC ++ savedC :: restC) := by
                  intro callee harg har res hbp hEq
                  cases res <;>
                    (simp only [VM.finishAlloc, VM.LoopOut.toStepOut, VM.StepOut.next.injEq] at hEq
                     rw [← hEq]
                     exact ⟨⟨c.pc + 1, c.hi, rb, c.retCount⟩, by dsimp only; rw [hcStk]⟩)
                exact hfin _ _ _ _ _ hvm
              obtain ⟨svNew, hstk1⟩ := hc1Stk
              have hsz1 := VM.stepSafe_mem_size P c hsC
              rw [hvm] at hsz1
              obtain ⟨hsOk, hsSz, mem', hsz2, href', htr⟩ :=
              ih _ c1 savedA restA savedC restC resVM m'
                (by cases k with | zero => simp [AVM.run] at hrun0 | succ _ => omega)
                hmatch ⟨_, rfl, hrun0⟩
                ⟨svNew :: prefC, hstk1, by rw [haEq] at hprefLen; simp at hprefLen ⊢; omega⟩
              exact ⟨hsOk, hsSz, mem', hsz2.trans hsz1, href', VMStepRel.trans hsC hvm _ htr⟩
        | _ => simp [isCallOrRet] at hcr

/-- Exact postcondition relation linking a fast-path `natGcdKernelStep` output `outFast` to a
bytecode `VMStepRel` output `outVM` and `bnNatGcdSpec`. -/
@[expose] public def NatGcdStepRefines (rt : BitVec 64) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) (objs : List LcnfObj) (aVal bVal : Nat)
    (R : Mem 64 → Prop) (mem0Size : Nat) (outFast outVM : VM.StepOut) : Prop :=
  match outFast, outVM with
  | .done [resFast] memFast, .done [resVM] memVM =>
    memFast.size = mem0Size ∧ memVM.size = mem0Size ∧
    (Nat.gcd aVal bVal < 2 ^ 63 → resFast = resVM) ∧
    ∃ st' objs' mFast,
      st'.PreservesMeta st ∧ st'.rem ≤ st.rem ∧ BigNumRtWf rt st' scr scrLimbs ∧
      natRep resFast.toBitVec (Nat.gcd aVal bVal) objs' ∧ (∀ o ∈ objs, o ∈ objs') ∧
      (bigNumRtInv rt st' scr scrLimbs ⋆ lcnfHeap objs' ⋆ R) mFast ∧
      MemRefines memFast mFast
  | .next sFast, .next sVM =>
    sFast.pc = sVM.pc ∧ sFast.stk = sVM.stk ∧ sFast.retCount = sVM.retCount ∧
    sFast.hi.size = sVM.hi.size ∧ sFast.mem.size = mem0Size ∧ sVM.mem.size = mem0Size ∧
    ∃ (saved : VM.SavedFrame) (resFast resVM : UInt64)
      (hsOk : Frame.SlotOk saved.hi saved.retBase) (hsSz : saved.hi.size < USize.size),
      sFast.hi = Frame.set saved.hi saved.retBase resFast hsOk hsSz ∧
      sVM.hi = Frame.set saved.hi saved.retBase resVM hsOk hsSz ∧
      (Nat.gcd aVal bVal < 2 ^ 63 → resFast = resVM) ∧
      ∃ st' objs' mFast,
        st'.PreservesMeta st ∧ st'.rem ≤ st.rem ∧ BigNumRtWf rt st' scr scrLimbs ∧
        natRep resFast.toBitVec (Nat.gcd aVal bVal) objs' ∧ (∀ o ∈ objs, o ∈ objs') ∧
        (bigNumRtInv rt st' scr scrLimbs ⋆ lcnfHeap objs' ⋆ R) mFast ∧
        MemRefines sFast.mem mFast
  | _, _ => False

/-- **Main `VM.State` Soundness Theorem (`natGcdKernelStep_sound`):**
When `P` has verified `bn_nat_gcd` at `fnIdx` (`BnNatGcdAt P fnIdx info`), VM state `s0` is at
`bn_nat_gcd`'s entry with `s0.retCount = 1`, valid initialized frame (`FrameRel`), valid call
stack (`StackRel`), and `s0.mem` refines `m` satisfying `bnNatGcdSpec`'s precondition, then any
fast-path transition `natGcdKernelStep s0 hhi hmem = some outFast` refines a terminating
multi-step bytecode `VM.stepSafe` execution (`VMStepRel P s0 outVM`) AND satisfies `bnNatGcdSpec`
with exact scalar result equality (`Nat.gcd aVal bVal < 2^63 → resFast = resVM`)! -/
public theorem natGcdKernelStep_sound {P : Prog} {fnIdx : Nat} {info : FnInfo}
    (hbn : BnNatGcdAt P fnIdx info)
    {s0 : VM.State} {rt a b : UInt64} {aStk : List AVM.SavedFrame}
    {st : RtC0State} {scr : BitVec 64} {scrLimbs : List (BitVec 64)}
    {objs : List LcnfObj} {aVal bVal : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hhi : s0.hi.size < USize.size) (hmem : s0.mem.size < USize.size)
    (hpc : s0.pc = info.entry.toUSize) (hrc : s0.retCount = 1)
    (hfr : FrameRel info.numSlots (AVM.initFrame info.numSlots.toNat [rt, a, b]) s0.hi)
    (hstk : StackRel P 1 aStk s0.stk)
    (href : MemRefines s0.mem m)
    (hwfRt : BigNumRtWf rt.toBitVec st scr scrLimbs)
    (hna : natRep a.toBitVec aVal objs) (hnb : natRep b.toBitVec bVal objs)
    (hok : natGcdOk aVal bVal scrLimbs.length st)
    (hm : (bigNumRtInv rt.toBitVec st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    {outFast : VM.StepOut}
    (hstep : natGcdKernelStep s0 hhi hmem = some outFast) :
    ∃ outVM, VMStepRel P s0 outVM ∧
      NatGcdStepRefines rt.toBitVec st scr scrLimbs objs aVal bVal R s0.mem.size outFast outVM := by
  have hfn_mem : info ∈ P.fns.toList := by
    have h := Array.getElem?_eq_some_iff.mp hbn.hinfo
    exact Array.mem_toList_iff.mpr (h.2 ▸ Array.getElem_mem h.1)
  have ⟨_, hlenPos, _, harLe, _⟩ := prog_wf_fn_props hbn.wf hfn_mem
  have hns3 : 3 ≤ info.numSlots.toNat := by rw [hbn.harity] at harLe; exact harLe
  have h24 : 24 ≤ s0.hi.size := by have := hfr.2.1; omega
  have hargs := initFrame_getElem_lt3 info.numSlots.toNat rt a b hns3
  unfold natGcdKernelStep at hstep
  simp only [h24, ↓reduceDIte, hrc, beq_self_eq_true, ↓reduceIte] at hstep
  have fg := fun (i : Slot) (hi3 : i.toNat < 3) =>
    hfr.get (s := i) (by omega) (natGcd_slot_lt3_ok h24 i hi3) hhi
  rw [fg 0 (by decide), fg 1 (by decide), fg 2 (by decide),
      hargs.1, hargs.2.1, hargs.2.2] at hstep
  cases hfast : natGcdMemFast s0.mem hmem rt a b with
  | none => rw [hfast] at hstep; cases hstep
  | some pFast =>
    rcases pFast with ⟨resFast, memFast⟩
    rw [hfast] at hstep
    obtain ⟨hfastSz, st', objs', mFast, hmeta, hrem, hwf', hrepFast, hobjsSub, hmFast, hrefFast⟩ :=
      natGcdMemFast_refines_bnNatGcdSpec hmem href hwfRt hna hnb hm hfast
    obtain ⟨steps, resVM, stVM, scrVM, objsVM, mVM, hrunAVM, _, _, _, hrepVM, _, _⟩ :=
      hbn.hspec rt.toBitVec a.toBitVec b.toBitVec st scr scrLimbs objs aVal bVal R m
        hwfRt hna hnb hok hm
    have hscalarEq : Nat.gcd aVal bVal < 2 ^ 63 → resFast = UInt64.ofBitVec resVM := by
      intro hlt
      simp only [natRep, hlt, ↓reduceIte] at hrepFast hrepVM
      exact UInt64.toBitVec_inj.mp (hrepFast.trans hrepVM.symm)
    have hstateRel : StateRel P
        { pc := info.entry.toNat,
          frame := AVM.initFrame info.numSlots.toNat [rt, a, b],
          retCount := 1, mem := m, stk := aStk } s0 := by
      refine ⟨hbn.closed, ?_, hmem, href, ?_, ?_, hstk⟩
      · rw [hpc, UInt32.toNat_toUSize]
      · rw [hrc]; rfl
      · exact ⟨info, hfn_mem, hfr, Nat.le_refl _, Nat.lt_add_of_pos_right hlenPos,
          by rw [hbn.hret]; rfl⟩
    cases hstkC : s0.stk with
    | nil =>
      rw [hstkC] at hstep hstk
      cases aStk with
      | cons _ _ => cases hstk
      | nil =>
        cases hstep
        obtain ⟨memVM, hvmSz, _, hvmRel⟩ :=
          vmStepRel_of_avm_done_gcd hbn.wf steps _ s0 hstateRel hrunAVM
        exact ⟨.done [UInt64.ofBitVec resVM] memVM, hvmRel,
          hfastSz, hvmSz, hscalarEq, st', objs', mFast,
          hmeta, hrem, hwf', hrepFast, hobjsSub, hmFast, hrefFast⟩
    | cons savedC restC =>
      rw [hstkC] at hstep hstk
      cases aStk with
      | nil => cases hstk
      | cons savedA restA =>
        dsimp only at hstep
        split at hstep; rotate_left; cases hstep
        next hsOk =>
        split at hstep; rotate_left; cases hstep
        next hsSz =>
        cases hstep
        have hstepsPos : 0 < steps := by
          cases steps with | zero => cases hrunAVM | succ _ => omega
        obtain ⟨hsOk', hsSz', memVM, hvmSz, _, hvmRel⟩ :=
          vmStepRel_reachIn_caller_ret1 hbn.wf steps _ s0 savedA restA savedC restC
            (UInt64.ofBitVec resVM) mVM hstepsPos hstateRel
            ⟨{ pc := info.entry.toNat,
               frame := AVM.initFrame info.numSlots.toNat [rt, a, b],
               retCount := 1, mem := m, stk := [] }, rfl, hrunAVM⟩
            ⟨[], by simp [hstkC], by simp⟩
        refine ⟨.next ⟨savedC.pc,
            Frame.set savedC.hi savedC.retBase (UInt64.ofBitVec resVM) hsOk' hsSz',
            memVM, restC, savedC.retCount⟩, hvmRel,
          rfl, rfl, rfl,
          (Frame.set_size savedC.hi savedC.retBase resFast hsOk hsSz).trans
            (Frame.set_size savedC.hi savedC.retBase (UInt64.ofBitVec resVM) hsOk' hsSz').symm,
          hfastSz, hvmSz,
          savedC, resFast, UInt64.ofBitVec resVM, hsOk, hsSz, rfl, rfl, hscalarEq,
          st', objs', mFast, hmeta, hrem, hwf', hrepFast, hobjsSub, hmFast, hrefFast⟩

private theorem checkEntryArgsLive_unique_gcd {P : Prog} {fnIdx arity : Nat}
    {info : FnInfo} (hinfo : P.fns[fnIdx]? = some info)
    (hchk : checkEntryArgsLive P fnIdx arity = true) :
    ∀ {j : Nat} (hj : j < P.fns.size),
      P.fns[j].entry.toNat ≤ info.entry.toNat →
      info.entry.toNat < P.fns[j].entry.toNat + P.fns[j].codeLen.toNat →
      j = fnIdx := by
  unfold checkEntryArgsLive at hchk
  rw [hinfo] at hchk
  simp only [Bool.and_eq_true] at hchk
  have huniq := hchk.1
  unfold checkFnEntryUnique at huniq
  intro j hj hle hlt
  have hall := (rangeAll_iff 0 P.fns.size _).mp huniq j (Nat.zero_le _) (by omega)
  by_cases heq : j = fnIdx
  · exact heq
  · have hbeq : (j == fnIdx) = false := beq_false_of_ne heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Array.getElem?_eq_getElem hj] at hall
    simp [hle, hlt] at hall

private theorem checkEntryArgsLive_get_gcd {P : Prog} {fnIdx arity : Nat}
    {info : FnInfo} (hinfo : P.fns[fnIdx]? = some info)
    (hchk : checkEntryArgsLive P fnIdx arity = true)
    (hlt : arity ≤ info.numSlots.toNat)
    (hpos : 0 < (computeLiveHintsBits P.fns info (extractSlice P.code info)).size) :
    ∀ u, u < arity → (fnLiveRow P fnIdx 0).getD u false = true := by
  unfold checkEntryArgsLive at hchk
  rw [hinfo] at hchk
  simp only [Bool.and_eq_true] at hchk
  intro u hu
  have hall := (rangeAll_iff 0 arity _).mp hchk.2 u (Nat.zero_le _) (by omega)
  unfold fnLiveRow fnLiveTable
  rw [hinfo]
  dsimp only
  have hrow0 : ((computeLiveHintsBits P.fns info (extractSlice P.code info)).map
      (bitsToRow info.numSlots.toNat)).getD 0 #[] =
      bitsToRow info.numSlots.toNat
        ((computeLiveHintsBits P.fns info (extractSlice P.code info))[0]'hpos) := by
    simp [Array.getD, hpos]
  rw [hrow0]
  unfold bitsToRow
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; omega),
    Option.getD_some, Array.getElem_ofFn]
  have h0 : (computeLiveHintsBits P.fns info (extractSlice P.code info)).getD 0 #[] =
      (computeLiveHintsBits P.fns info (extractSlice P.code info))[0]'hpos := by
    simp [Array.getD, hpos]
  rwa [h0] at hall

/-- **Wave-2 `CallBank` / `PackStateRel` Refinement Theorem (`natGcdBankStep_sound`):**
When `P` has verified `bn_nat_gcd` at `fnIdx` (`BnNatGcdAt P fnIdx info`) and `c0 : BankCfg`
refines `s0 : VM.State` via `PackStateRel P s0 c0` (clean `dirtyOk = false` or liveness-gated
`dirtyOk = true` with `checkEntryArgsLive P fnIdx 3 = true`), any fast-path `natGcdBankStep`
transition matches `natGcdKernelStep s0`, preserves `PackStateRel` verbatim (including
`retCount = 1` return-value writeback to `caller.hi[retBase]`), and refines `VMStepRel` +
`bnNatGcdSpec`! -/
public theorem natGcdBankStep_sound {P : Prog} {fnIdx : Nat} {info : FnInfo}
    (hbn : BnNatGcdAt P fnIdx info)
    {s0 : VM.State} {c0 : BankCfg} {rt a b : UInt64} {aStk : List AVM.SavedFrame}
    {st : RtC0State} {scr : BitVec 64} {scrLimbs : List (BitVec 64)}
    {objs : List LcnfObj} {aVal bVal : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hs0_hi : s0.hi.size < USize.size) (hs0_mem : s0.mem.size < USize.size)
    (hpc : s0.pc = info.entry.toUSize) (hrc : s0.retCount = 1)
    (hfr : FrameRel info.numSlots (AVM.initFrame info.numSlots.toNat [rt, a, b]) s0.hi)
    (hstk : StackRel P 1 aStk s0.stk)
    (hpsr : PackStateRel P s0 c0)
    (hliveArgs : c0.bank.dirtyOk = true → checkEntryArgsLive P fnIdx 3 = true)
    (href : MemRefines s0.mem m)
    (hwfRt : BigNumRtWf rt.toBitVec st scr scrLimbs)
    (hna : natRep a.toBitVec aVal objs) (hnb : natRep b.toBitVec bVal objs)
    (hok : natGcdOk aVal bVal scrLimbs.length st)
    (hm : (bigNumRtInv rt.toBitVec st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hc_hi : c0.hi.size < USize.size) (hc_mem : c0.mem.size < USize.size)
    (hc_bank : CallBankOk c0.bank)
    (hc_stk : match c0.bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase c0.bank.retCount)
    {outBank : BankOut}
    (hbstep : natGcdBankStep c0.hi c0.mem c0.bank hc_hi hc_mem hc_bank hc_stk = some outBank) :
    ∃ outFast outVM,
      natGcdKernelStep s0 hs0_hi hs0_mem = some outFast ∧
      VMStepRel P s0 outVM ∧
      NatGcdStepRefines rt.toBitVec st scr scrLimbs objs aVal bVal R s0.mem.size outFast outVM ∧
      match outBank, outFast with
      | .done rsB memB, .done rsF memF => rsB = rsF ∧ memB = memF
      | .next pc' hi' mem' bank', .next s1 => PackStateRel P s1 ⟨pc', hi', mem', bank'⟩
      | _, _ => False := by
  have hfn_mem : info ∈ P.fns.toList := by
    have h := Array.getElem?_eq_some_iff.mp hbn.hinfo
    exact Array.mem_toList_iff.mpr (h.2 ▸ Array.getElem_mem h.1)
  have ⟨_, hlenPos, _, harLe, _⟩ := prog_wf_fn_props hbn.wf hfn_mem
  have hns3 : 3 ≤ info.numSlots.toNat := by rw [hbn.harity] at harLe; exact harLe
  have h24_s0 : 24 ≤ s0.hi.size := by have := hfr.2.1; omega
  have hargs := initFrame_getElem_lt3 info.numSlots.toNat rt a b hns3
  unfold natGcdBankStep at hbstep
  split at hbstep; rotate_left; cases hbstep
  next h24_c =>
  split at hbstep; rotate_left; cases hbstep
  next hrc_c =>
  have hslotsEq : ∀ (i : Slot) (hi3 : i.toNat < 3),
      Frame.get c0.hi i (natGcd_slot_lt3_ok h24_c i hi3) hc_hi =
      Frame.get s0.hi i (natGcd_slot_lt3_ok h24_s0 i hi3) hs0_hi := by
    intro i hi3
    unfold PackStateRel at hpsr
    by_cases hdir : c0.bank.dirtyOk = true
    · simp only [hdir, ↓reduceIte] at hpsr
      obtain ⟨hg, hlive⟩ := hpsr
      rcases hlive with ⟨_, _, _, _, _, idx', hidx', hge', hlt', _, hag⟩
      have hfn_lt : fnIdx < P.fns.size := (Array.getElem?_eq_some_iff.mp hbn.hinfo).1
      have hfn_eq : P.fns[fnIdx]'hfn_lt = info :=
        Option.some.inj ((Array.getElem?_eq_getElem hfn_lt).symm.trans hbn.hinfo)
      have hpc_nat : s0.pc.toNat = info.entry.toNat := by rw [hpc, UInt32.toNat_toUSize]
      have hidxEq : idx' = fnIdx :=
        checkEntryArgsLive_unique_gcd hbn.hinfo (hliveArgs hdir) hidx'
          (hpc_nat ▸ hge') (hpc_nat ▸ hlt')
      subst idx'
      have hoff0 : s0.pc.toNat - P.fns[fnIdx].entry.toNat = 0 := by rw [hpc_nat, hfn_eq]; omega
      rw [hoff0] at hag
      have hposBits : 0 < (computeLiveHintsBits P.fns info (extractSlice P.code info)).size := by
        have hsz := hg.row_sz hfn_lt (by rw [hfn_eq]; exact hlenPos)
        unfold fnLiveRow fnLiveTable at hsz
        rw [hbn.hinfo] at hsz
        dsimp only at hsz
        cases hbits : (computeLiveHintsBits P.fns info (extractSlice P.code info)).size with
        | zero =>
          have hgetD : ((computeLiveHintsBits P.fns info (extractSlice P.code info)).map
              (bitsToRow info.numSlots.toNat)).getD 0 #[] = #[] := by
            simp [Array.getD, hbits]
          rw [hgetD, hfn_eq] at hsz; simp at hsz; omega
        | succ _ => exact Nat.succ_pos _
      have hlive_i :=
        checkEntryArgsLive_get_gcd hbn.hinfo (hliveArgs hdir) hns3 hposBits i.toNat hi3
      exact hag.2.2.2.2.2 i (by rw [hfn_eq]; omega) hlive_i
        (natGcd_slot_lt3_ok h24_s0 i hi3) (natGcd_slot_lt3_ok h24_c i hi3) hs0_hi hc_hi
    · simp only [hdir] at hpsr
      exact hpsr.2.1.get_eq (natGcd_slot_lt3_ok h24_s0 i hi3) (natGcd_slot_lt3_ok h24_c i hi3)
        hs0_hi hc_hi
  have hmemEqC : c0.mem = s0.mem := by
    unfold PackStateRel at hpsr
    by_cases hdir : c0.bank.dirtyOk = true
    · simp only [hdir, ↓reduceIte] at hpsr; exact hpsr.2.2.1
    · simp only [hdir] at hpsr; exact hpsr.2.2.1
  have hgS := fun (i : Slot) (hi3 : i.toNat < 3) =>
    (hslotsEq i hi3).trans (hfr.get (s := i) (by omega) _ hs0_hi)
  dsimp only at hbstep
  rw [hgS 0 (by decide), hgS 1 (by decide), hgS 2 (by decide),
      hargs.1, hargs.2.1, hargs.2.2] at hbstep
  have hfastCongr : natGcdMemFast c0.mem hc_mem rt a b = natGcdMemFast s0.mem hs0_mem rt a b := by
    have hc : ∀ (m1 m2 : ByteArray) (heq : m1 = m2) (h1 : m1.size < USize.size)
        (h2 : m2.size < USize.size),
        natGcdMemFast m1 h1 rt a b = natGcdMemFast m2 h2 rt a b := by
      intro _ _ heq; subst heq; intros; rfl
    exact hc c0.mem s0.mem hmemEqC hc_mem hs0_mem
  rw [hfastCongr] at hbstep
  cases hfast : natGcdMemFast s0.mem hs0_mem rt a b with
  | none => rw [hfast] at hbstep; cases hbstep
  | some pFast =>
    rcases pFast with ⟨resFast, memFast⟩
    rw [hfast] at hbstep
    simp only [Option.some.injEq] at hbstep
    let hi1 := Frame.set c0.hi 0 resFast (natGcd_slot_lt3_ok h24_c 0 (by decide)) hc_hi
    have hsz1 : hi1.size = c0.hi.size := Frame.set_size c0.hi 0 resFast _ hc_hi
    have hhi1 : hi1.size < USize.size := hsz1 ▸ hc_hi
    have hres1 : Frame.SliceOk hi1 0 c0.bank.retCount := by
      rw [hrc_c]; refine ⟨by decide, fun i hi => ?_⟩
      have hi0 : i = 0 := by change i < 1 at hi; omega
      subst hi0; rw [hsz1]; change (0 + 0) * 8 + 7 < c0.hi.size; omega
    have hgetHi1 : Frame.get hi1 0
        (by have h := hres1.2 0 (by rw [hrc_c]; decide); simpa [Frame.SlotOk] using h) hhi1 =
        resFast :=
      Frame.get_set_same c0.hi 0 resFast (natGcd_slot_lt3_ok h24_c 0 (by decide)) hc_hi
    have hread1 : Frame.readSlice hi1 0 c0.bank.retCount hres1 hhi1 = [resFast] := by
      rw [readSlice_one_eq hhi1 hrc_c hres1, hgetHi1]
    have hcopy1 : ∀ (dstHi : ByteArray) (dstBase : Slot)
        (h2 : Frame.SliceOk dstHi dstBase c0.bank.retCount) (hdst : dstHi.size < USize.size),
        Frame.copySlice hi1 0 dstHi dstBase c0.bank.retCount hres1 h2 hhi1 hdst =
        Frame.set dstHi dstBase resFast
          (by have h := h2.2 0 (by rw [hrc_c]; decide); simpa [Frame.SlotOk] using h) hdst := by
      intro dstHi dstBase h2 hdst
      rw [copySlice_one_eq hrc_c hhi1 hdst hres1 h2, hgetHi1]
    have hmkKernelStep : ∀ (outFast : VM.StepOut),
        (match s0.stk with
          | [] => some (.done [resFast] memFast)
          | saved :: rest =>
            if hsOk : saved.retBase.toNat * 8 + 7 < saved.hi.size then
              if hsSz : saved.hi.size < USize.size then
                some (.next ⟨saved.pc, Frame.set saved.hi saved.retBase resFast hsOk hsSz,
                  memFast, rest, saved.retCount⟩)
              else none
            else none) = some outFast →
        natGcdKernelStep s0 hs0_hi hs0_mem = some outFast := by
      intro outFast hEq
      unfold natGcdKernelStep
      simp only [h24_s0, ↓reduceDIte, hrc, beq_self_eq_true, ↓reduceIte]
      have fg := fun (i : Slot) (hi3 : i.toNat < 3) =>
        hfr.get (s := i) (by omega) (natGcd_slot_lt3_ok h24_s0 i hi3) hs0_hi
      rw [fg 0 (by decide), fg 1 (by decide), fg 2 (by decide),
          hargs.1, hargs.2.1, hargs.2.2, hfast]
      exact hEq
    unfold PackStateRel at hpsr
    by_cases hdir : c0.bank.dirtyOk = true
    · simp only [hdir, ↓reduceIte] at hpsr
      obtain ⟨hg, hlive⟩ := hpsr
      rcases hlive with ⟨_, _, _, _, hstkL, _, _, _, _, _, _⟩
      generalize hts : c0.bank.toStack = ts at hstkL
      generalize hss : s0.stk = ss at hstkL
      cases hstkL with
      | nil =>
        have hretNil := CallBank.execRet_nil hi1 memFast c0.bank 0 hhi1 hc_bank hres1 hc_stk hts
        rw [hretNil, hread1] at hbstep; subst hbstep
        have hkStep := hmkKernelStep (.done [resFast] memFast) (by rw [hss])
        obtain ⟨outVM, hvmRel, hrefStep⟩ :=
          natGcdKernelStep_sound hbn hs0_hi hs0_mem hpc hrc hfr hstk href hwfRt hna hnb hok hm
            hkStep
        exact ⟨_, outVM, hkStep, hvmRel, hrefStep, rfl, rfl⟩
      | cons cidx hcidx ck hck1 hspc hspc_eq hsrb hsrc hcfn_rc hcrb_le hsag hcpost hrest =>
        rename_i sa sb ra rb
        obtain ⟨bank', hretCons, hok', hdk', hrc', hts'⟩ :=
          CallBank.execRet_cons hi1 memFast c0.bank 0 hhi1 hc_bank hres1 hc_stk hts
        have hsbOk : Frame.SlotOk sb.hi sb.retBase := by
          have h := (hts ▸ hc_stk).2.2 0 (by rw [hrc_c]; decide)
          simpa [Frame.SlotOk] using h
        have hsaSz : sa.hi.size < USize.size := hsag.hiA_lt
        have hsaOk : Frame.SlotOk sa.hi sa.retBase := by
          unfold Frame.SlotOk; have := hsag.2.1; have := hcrb_le; rw [hrc] at this
          change sa.retBase.toNat + 1 ≤ P.fns[cidx].numSlots.toNat at this; omega
        rw [hretCons, hcopy1 sb.hi sb.retBase (hts ▸ hc_stk).2 (hts ▸ hc_stk).1] at hbstep
        subst hbstep
        let s1 : VM.State :=
          ⟨sa.pc, Frame.set sa.hi sa.retBase resFast hsaOk hsaSz, memFast, ra, sa.retCount⟩
        have hkStep := hmkKernelStep (.next s1) (by
          rw [hss]; dsimp only
          have hsaOk' : sa.retBase.toNat * 8 + 7 < sa.hi.size := hsaOk
          simp only [hsaOk', hsaSz, ↓reduceDIte, s1])
        obtain ⟨outVM, hvmRel, hrefStep⟩ :=
          natGcdKernelStep_sound hbn hs0_hi hs0_mem hpc hrc hfr hstk href hwfRt hna hnb hok hm
            hkStep
        refine ⟨.next s1, outVM, hkStep, hvmRel, hrefStep, ?_⟩
        unfold PackStateRel
        have hdir' : bank'.dirtyOk = true := hdk'.trans hdir
        simp only [hdir', ↓reduceIte]
        have hoff_c : sa.pc.toNat - P.fns[cidx].entry.toNat = ck + 1 := by omega
        refine ⟨hg, hspc.symm, rfl, hrc'.trans hsrc.symm, hok',
          by dsimp only [s1]; exact hts'.symm ▸ (hcfn_rc.symm ▸ hrest), cidx, hcidx,
          by dsimp only [s1]; omega, by dsimp only [s1]; omega, hcfn_rc, ?_⟩
        dsimp only [s1]
        rw [hoff_c]
        have hszA1 : (Frame.set sa.hi sa.retBase resFast hsaOk hsaSz).size = sa.hi.size :=
          Frame.set_size ..
        have hszB1 :
            (Frame.set sb.hi sb.retBase resFast hsbOk (hts ▸ hc_stk).1).size = sb.hi.size :=
          Frame.set_size ..
        refine ⟨hg.row_sz hcidx hck1, by rw [hszA1]; exact hsag.2.1,
          by rw [hszA1]; exact hsag.2.2.1, by rw [hszB1]; exact hsag.2.2.2.1,
          by rw [hszB1]; exact hsag.2.2.2.2.1, fun v hv hliveV hA hB hza hzb => ?_⟩
        by_cases hveq : v = sa.retBase
        · subst hveq
          rw [Frame.get_set_same sa.hi sa.retBase resFast hsaOk hsaSz]
          rcases sb with ⟨sbPc, sbHi, sbRb, sbRc⟩
          dsimp only at hsrb hsbOk hts hc_stk hszB1 hB hzb ⊢
          subst hsrb
          rw [Frame.get_set_same sbHi sa.retBase resFast hsbOk (hts ▸ hc_stk).1]
        · have hveqB : v ≠ sb.retBase := by rw [← hsrb]; exact hveq
          have hA0 : Frame.SlotOk sa.hi v := by unfold Frame.SlotOk at hA ⊢; rw [← hszA1]; exact hA
          have hB0 : Frame.SlotOk sb.hi v := by unfold Frame.SlotOk at hB ⊢; rw [← hszB1]; exact hB
          rw [Frame.get_set_other sa.hi sa.retBase v resFast (Ne.symm hveq) hsaOk hA0 hsaSz,
              Frame.get_set_other sb.hi sb.retBase v resFast (Ne.symm hveqB) hsbOk hB0
                (hts ▸ hc_stk).1]
          exact hsag.2.2.2.2.2 v hv (hcpost v.toNat hv hliveV (by
            rw [hrc]; change ¬(sa.retBase.toNat ≤ v.toNat ∧ v.toNat < sa.retBase.toNat + 1)
            intro hlt; exact hveq (UInt16.toNat.inj (by omega))))
            hA0 hB0 hsaSz (hts ▸ hc_stk).1
    · simp only [hdir] at hpsr
      rcases hpsr with ⟨_, _, _, hstkP, _, _⟩
      generalize hts : c0.bank.toStack = ts at hstkP
      cases hstk0 : s0.stk with
      | nil =>
        rw [hstk0] at hstkP
        cases ts with
        | cons _ _ => cases hstkP
        | nil =>
          have hretNil := CallBank.execRet_nil hi1 memFast c0.bank 0 hhi1 hc_bank hres1 hc_stk hts
          rw [hretNil, hread1] at hbstep; subst hbstep
          have hkStep := hmkKernelStep (.done [resFast] memFast) (by rw [hstk0])
          obtain ⟨outVM, hvmRel, hrefStep⟩ :=
            natGcdKernelStep_sound hbn hs0_hi hs0_mem hpc hrc hfr hstk href hwfRt hna hnb hok hm
            hkStep
          exact ⟨_, outVM, hkStep, hvmRel, hrefStep, rfl, rfl⟩
      | cons sa ra =>
        rw [hstk0] at hstkP
        cases ts with
        | nil => cases hstkP
        | cons sb rb =>
          cases hstkP with
          | cons hspc hsbp hsrb hsrc hrestP =>
            obtain ⟨bank', hretCons, hok', hdk', hrc', hts'⟩ :=
              CallBank.execRet_cons hi1 memFast c0.bank 0 hhi1 hc_bank hres1 hc_stk hts
            have hsbOk : Frame.SlotOk sb.hi sb.retBase := by
              have h := (hts ▸ hc_stk).2.2 0 (by rw [hrc_c]; decide)
              simpa [Frame.SlotOk] using h
            have hsaSz : sa.hi.size < USize.size :=
              Nat.lt_of_le_of_lt hsbp.1 (hts ▸ hc_stk).1
            have hsaOk : Frame.SlotOk sa.hi sa.retBase := by
              rw [hstk0] at hstk
              cases aStk with
              | nil => cases hstk
              | cons saA raA =>
                rcases hstk with ⟨_, _, hrbEq, fn, _, hfrA, _, _, _, hrbLe, _⟩
                have := hfrA.2.1
                unfold Frame.SlotOk; rw [hrbEq]; omega
            rw [hretCons, hcopy1 sb.hi sb.retBase (hts ▸ hc_stk).2 (hts ▸ hc_stk).1] at hbstep
            subst hbstep
            let s1 : VM.State :=
              ⟨sa.pc, Frame.set sa.hi sa.retBase resFast hsaOk hsaSz, memFast, ra, sa.retCount⟩
            have hkStep := hmkKernelStep (.next s1) (by
              rw [hstk0]; dsimp only
              have hsaOk' : sa.retBase.toNat * 8 + 7 < sa.hi.size := hsaOk
              simp only [hsaOk', hsaSz, ↓reduceDIte, s1])
            obtain ⟨outVM, hvmRel, hrefStep⟩ :=
              natGcdKernelStep_sound hbn hs0_hi hs0_mem hpc hrc hfr hstk href hwfRt hna hnb hok hm
                hkStep
            refine ⟨.next s1, outVM, hkStep, hvmRel, hrefStep, ?_⟩
            unfold PackStateRel
            have hdir' : ¬bank'.dirtyOk = true := by rw [hdk']; exact hdir
            simp only [hdir']
            have hbpSet : Frame.BytePrefix
                (Frame.set sa.hi sa.retBase resFast hsaOk hsaSz)
                (Frame.set sb.hi sb.retBase resFast hsbOk (hts ▸ hc_stk).1) := by
              rcases sb with ⟨sbPc, sbHi, sbRb, sbRc⟩
              dsimp only at hsrb hsbOk hts hc_stk hsbp ⊢
              subst hsrb
              exact hsbp.set_pres resFast hsaOk hsbOk hsaSz (hts ▸ hc_stk).1
            exact ⟨hspc.symm, hbpSet, rfl, hts'.symm ▸ hrestP, hrc'.trans hsrc.symm, hok',
              Bool.eq_false_iff.mpr hdir'⟩

/-- **One-Stop Pure-Bytecode `Pack64VM` Loop Refinement Theorem (`natGcdBankStep_refines`):**
Combines `natGcdBankStep_sound`, `VMStepRel.safeHaltsIn_pred`, and `bnNatGcdSpec` refinement
ready for wiring into `Pack64VM`. -/
public theorem natGcdBankStep_refines {P : Prog} {fnIdx : Nat} {info : FnInfo}
    (hbn : BnNatGcdAt P fnIdx info)
    {n : Nat} {s0 : VM.State} {c0 : BankCfg} {rt a b : UInt64} {aStk : List AVM.SavedFrame}
    {st : RtC0State} {scr : BitVec 64} {scrLimbs : List (BitVec 64)}
    {objs : List LcnfObj} {aVal bVal : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : VM.SafeHaltsIn P n s0)
    (hs0_hi : s0.hi.size < USize.size) (hs0_mem : s0.mem.size < USize.size)
    (hpc : s0.pc = info.entry.toUSize) (hrc : s0.retCount = 1)
    (hfr : FrameRel info.numSlots (AVM.initFrame info.numSlots.toNat [rt, a, b]) s0.hi)
    (hstk : StackRel P 1 aStk s0.stk)
    (hpsr : PackStateRel P s0 c0)
    (hliveArgs : c0.bank.dirtyOk = true → checkEntryArgsLive P fnIdx 3 = true)
    (href : MemRefines s0.mem m)
    (hwfRt : BigNumRtWf rt.toBitVec st scr scrLimbs)
    (hna : natRep a.toBitVec aVal objs) (hnb : natRep b.toBitVec bVal objs)
    (hok : natGcdOk aVal bVal scrLimbs.length st)
    (hm : (bigNumRtInv rt.toBitVec st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hc_hi : c0.hi.size < USize.size) (hc_mem : c0.mem.size < USize.size)
    (hc_bank : CallBankOk c0.bank)
    (hc_stk : match c0.bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase c0.bank.retCount)
    {outBank : BankOut}
    (hbstep : natGcdBankStep c0.hi c0.mem c0.bank hc_hi hc_mem hc_bank hc_stk = some outBank) :
    match outBank with
    | .done rs mem' =>
      ∃ resVM memVM,
        (∀ (hsh : VM.SafeHalts P s0),
          VM.runSafeSlow P s0.pc s0.hi s0.mem s0.stk s0.retCount hsh = ([resVM], memVM)) ∧
        NatGcdStepRefines rt.toBitVec st scr scrLimbs objs aVal bVal R s0.mem.size
          (.done rs mem') (.done [resVM] memVM)
    | .next pc' hi' mem' bank' =>
      ∃ (mStep : Nat) (sFast sVM : VM.State),
        mStep < n ∧ VM.SafeHaltsIn P mStep sVM ∧
        PackStateRel P sFast ⟨pc', hi', mem', bank'⟩ ∧
        NatGcdStepRefines rt.toBitVec st scr scrLimbs objs aVal bVal R s0.mem.size
          (.next sFast) (.next sVM) := by
  obtain ⟨outFast, outVM, _, hvmRel, hrefStep, hmatch⟩ :=
    natGcdBankStep_sound hbn hs0_hi hs0_mem hpc hrc hfr hstk hpsr hliveArgs
      href hwfRt hna hnb hok hm hc_hi hc_mem hc_bank hc_stk hbstep
  cases outBank with
  | done rsB memB =>
    cases outFast with
    | next _ => exact False.elim hmatch
    | done rsF memF =>
      rcases hmatch with ⟨rfl, rfl⟩
      cases outVM with
      | next _ =>
        unfold NatGcdStepRefines at hrefStep
        cases rsB with
        | nil => exact False.elim hrefStep
        | cons _ tl => cases tl <;> exact False.elim hrefStep
      | done rsVM memVM =>
        cases rsB with
        | nil => exact False.elim hrefStep
        | cons rB tlB =>
          cases tlB with
          | cons _ _ => exact False.elim hrefStep
          | nil =>
            cases rsVM with
            | nil => exact False.elim hrefStep
            | cons rVM tlVM =>
              cases tlVM with
              | cons _ _ => exact False.elim hrefStep
              | nil =>
                refine ⟨rVM, memVM, fun hsh => ?_, hrefStep⟩
                rw [← VM.runSafe_eq_slow (lo := ())]
                exact hvmRel.runSafe_done rfl hsh
  | next pc' hi' mem' bank' =>
    cases outFast with
    | done _ _ => exact False.elim hmatch
    | next sFast =>
      cases outVM with
      | done _ _ => exact False.elim hrefStep
      | next sVM =>
        obtain ⟨mStep, hmn, hmStep⟩ := hvmRel.safeHaltsIn_pred hn rfl
        exact ⟨mStep, sFast, sVM, hmn, hmStep, hmatch, hrefStep⟩

end LeanQbe.T.FastInterp
