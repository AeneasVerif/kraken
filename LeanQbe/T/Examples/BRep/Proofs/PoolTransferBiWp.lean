/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.PoolTransfer
public import LeanQbe.T.Examples.BRep.Spec.PoolTransfer
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Examples.BRep.Proofs.PoolTransferScalarWp

/-!
# FrameCalc V2 WP Proof — Cross-Pool `BigInt` Deep Transfer (`BRep/Proofs/PoolTransferBiWp.lean`)

`Γ`-parametric `FrameCalc` V2 (`sym => fsteps`, `floop_inv`, `fperm`, `<= std3`, `0 sorry`)
proof of `brep_bi_transfer_wp`:
* Inline 63-bit handles pass through in O(1) without touching either pool.
* Promoted handles deep-copy their `1 + biLimbs z` limb slice from immutable `src` into `dst`,
  returning `0#64` cleanly on `dst` OOM and certifying `BigInt.Denotes stDst' h' z` on success!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.BRep.Src.PoolTransfer
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Proofs.PoolTransferKit (poolState_extends_refl_bi)

/-! ## Private List & BitVec Helpers -/

private theorem list_drop_take_eq_of_getD {α : Type} [Inhabited α]
    {a b : List α} {oa ob n : Nat}
    (ha : oa + n ≤ a.length) (hb : ob + n ≤ b.length)
    (heq : ∀ j, j < n → a.getD (oa + j) default = b.getD (ob + j) default) :
    (a.drop oa).take n = (b.drop ob).take n := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro j hja hjb
    have hj : j < n := by simp [List.length_take, List.length_drop] at hja; omega
    have h1 : ((a.drop oa).take n)[j]'hja = a[oa + j]'(by omega) := by
      simp [List.getElem_take, List.getElem_drop]
    have h2 : ((b.drop ob).take n)[j]'hjb = b[ob + j]'(by omega) := by
      simp [List.getElem_take, List.getElem_drop]
    rw [h1, h2]
    have hget := heq j hj
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget
    exact hget

private theorem list_take_set_ge {α : Type} {xs : List α} {k idx : Nat} {v : α}
    (h : k ≤ idx) : (xs.set idx v).take k = xs.take k := by
  apply List.ext_getElem
  · simp [List.length_take]
  · intro j hj1 hj2
    have hjk : j < k := by simp [List.length_take] at hj1; omega
    have hne : idx ≠ j := by omega
    simp [List.getElem_take, List.getElem_set_ne hne]

private theorem getD_set_self_of_lt {α : Type} (xs : List α) (i : Nat) (v d : α)
    (hi : i < xs.length) : (xs.set i v).getD i d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]; rfl

private theorem getD_set_ne_of_ne {α : Type} (xs : List α) (i j : Nat) (v d : α)
    (hne : i ≠ j) : (xs.set i v).getD j d = xs.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem bv64_shr1_of_2n_add_bit (n neg : Nat) (hn : n < 2 ^ 62) (hneg : neg ≤ 1) :
    (BitVec.ofNat 64 (2 * n + neg) >>> (1#64 : BitVec 64)).toNat = n := by
  change (BitVec.ofNat 64 (2 * n + neg) >>> (1 : Nat)).toNat = n
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.shiftRight_eq_div_pow]
  omega

private theorem bv64_shl1_add1_toNat (k : Nat) (_hk : k < 2 ^ 58) :
    ((BitVec.ofNat 64 k + 1#64) <<< (1#64 : BitVec 64)) = BitVec.ofNat 64 (2 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat 64 k + 1#64) <<< (1 : Nat)).toNat = (BitVec.ofNat 64 (2 * (k + 1))).toNat
  c0_grind

/-! ## `brep_bi_transfer_wp` (`1`) -/

public theorem brep_bi_transfer_wp (Γ : Env) :
    ∀ xs m Q X, brepBiTransferSpec xs m Q X → Func.wp Γ brep_bi_transfer.body xs m Q X := by
  dsimp [brep_bi_transfer]
  rintro ⟨dstPtr, srcPtr, h, ⟨⟩⟩ m Q X ⟨stDst, stSrc, z, R, hDstWf, hSrcWf, hDen, hm, hQ⟩
  have hne0 : h ≠ 0#64 := BigInt.Denotes.ne_zero hDen
  unfold Func.wp brep_bi_transfer_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        -- Inline handle: pool-independent!
        have hinl : isInlineInt z ∧ h = encodeInline z := by
          rcases hDen with hi | hp
          · exact hi
          · exact absurd (hp.2.2.1.symm.trans hc) (by decide)
        exact hQ h stDst m hDstWf (poolState_extends_refl_bi stDst)
          (fun _ => Or.inl hinl) hm
    · ftactic =>
        -- Promoted handle: unpack BigInt.Denotes stSrc h z
        have hprom : ¬ isInlineInt z ∧ h ≠ 0#64 ∧ (h &&& 1#64) = 0#64 ∧
            let idx := (h >>> 1).toNat - 1
            let n := biLimbs z
            let neg := if z < 0 then 1 else 0
            idx + 1 + n ≤ stSrc.len ∧ 1 ≤ n ∧ n < biMaxLimbs ∧
            h = BitVec.ofNat 64 (2 * (idx + 1)) ∧
            stSrc.limbs.getD idx 0#64 = BitVec.ofNat 64 (2 * n + neg) ∧
            limbsVal ((stSrc.limbs.drop (idx + 1)).take n) = z.natAbs ∧
            stSrc.limbs.getD (idx + n) 0#64 ≠ 0#64 := by
          have hDen' := hDen
          rcases hDen' with hi | hp
          · have h1 := BigInt.Denotes.and1_eq_one_of_inline hDen hi.1
            exact absurd h1 hc
          · exact hp
        rcases hprom with ⟨hni, _, hand0, hbound, h1n, hnmax, hheq, hhdr, hval, htop⟩
        let srcIdx : Nat := (h >>> 1).toNat - 1
        let n : Nat := biLimbs z
        let neg : Nat := if z < 0 then 1 else 0
        have hnegLe : neg ≤ 1 := by dsimp [neg]; split <;> omega
        have hnLt62 : n < 2 ^ 62 := by
          have : biMaxLimbs = 0x0FFFFFFF := rfl; omega
        have hsrcIdxLt : srcIdx < stSrc.limbs.length := by have := hSrcWf.1; omega
        have hshr1Nat : (h >>> 1).toNat = srcIdx + 1 := by
          have h1 : (h >>> (1 : Nat)).toNat = srcIdx + 1 := by
            rw [hheq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by have := hSrcWf.1; have := hSrcWf.2.1; omega),
              Nat.shiftRight_eq_div_pow]
            omega
          exact h1
        have hidxSimp :
            (2 ^ 64 - 1 % 2 ^ 64 + (h >>> 1).toNat) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
            srcIdx := by
          have hlt58 : srcIdx < 2 ^ 58 := by have := hSrcWf.2.1; omega
          rw [hshr1Nat]; omega
        have hhdrElem : stSrc.limbs[srcIdx]'hsrcIdxLt = BitVec.ofNat 64 (2 * n + neg) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsrcIdxLt] at hhdr
          exact hhdr
        have hwordsSimp : ((stSrc.limbs[srcIdx]'hsrcIdxLt >>> (1 : Nat)).toNat +
            (1 : BitVec 64).toNat) % 2 ^ 64 = n + 1 := by
          rw [hhdrElem]
          have hs : (BitVec.ofNat 64 (2 * n + neg) >>> (1 : Nat)).toNat = n :=
            bv64_shr1_of_2n_add_bit n neg hnLt62 hnegLe
          rw [hs]
          change (n + 1) % 2 ^ 64 = n + 1
          exact Nat.mod_eq_of_lt (by omega)
        have hwordsBv : ((stSrc.limbs[srcIdx]'hsrcIdxLt >>> (1 : Nat)) + 1#64) =
            BitVec.ofNat 64 (n + 1) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hhdrElem]
          have hs : (BitVec.ofNat 64 (2 * n + neg) >>> (1 : Nat)).toNat = n :=
            bv64_shr1_of_2n_add_bit n neg hnLt62 hnegLe
          rw [hs, BitVec.toNat_ofNat]
          rfl
        have hmUnp : (cell64 dstPtr stDst.limbsPtr ⋆
            cell64 (dstPtr + 8#64) (BitVec.ofNat 64 stDst.len) ⋆
            cell64 (dstPtr + 16#64) (BitVec.ofNat 64 stDst.limbs.length) ⋆
            cell64 (dstPtr + 24#64) stDst.scratchPtr ⋆
            cell64 (dstPtr + 32#64) (BitVec.ofNat 64 stDst.scratch.length) ⋆
            array64 stDst.limbsPtr stDst.limbs ⋆
            array64 stDst.scratchPtr stDst.scratch ⋆
            cell64 srcPtr stSrc.limbsPtr ⋆
            cell64 (srcPtr + 8#64) (BitVec.ofNat 64 stSrc.len) ⋆
            cell64 (srcPtr + 16#64) (BitVec.ofNat 64 stSrc.limbs.length) ⋆
            cell64 (srcPtr + 24#64) stSrc.scratchPtr ⋆
            cell64 (srcPtr + 32#64) (BitVec.ofNat 64 stSrc.scratch.length) ⋆
            array64 stSrc.limbsPtr stSrc.limbs ⋆
            array64 stSrc.scratchPtr stSrc.scratch ⋆ R) m := by
          unfold BiPool.At BiPool.LimbsAt at hm
          fperm hm
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact hQ 0#64 stDst m hDstWf (poolState_extends_refl_bi stDst)
                (fun h0 => absurd rfl h0) hm
          · ftactic =>
              exact hQ 0#64 stDst m hDstWf (poolState_extends_refl_bi stDst)
                (fun h0 => absurd rfl h0) hm
          · ftactic =>
              have hcap1 : n + 1 ≤ stDst.limbs.length := by
                have hgt : ¬ (stDst.limbs.length % 2 ^ 64 <
                    ((stSrc.limbs[(2 ^ 64 - 1 % 2 ^ 64 + (h >>> 1).toNat) % 2 ^ 64 *
                      (8 % 2 ^ 64) % 2 ^ 64 / 8] >>> (1 : Nat)).toNat +
                      (1 : BitVec 64).toNat) % 2 ^ 64) := by assumption
                simp only [hidxSimp, hwordsSimp] at hgt
                have := hDstWf.2.1; omega
              have hcap2 : stDst.len + (n + 1) ≤ stDst.limbs.length := by
                have hgt := hc
                simp only [hidxSimp, hwordsSimp] at hgt
                have h1 := hDstWf.1; have h2 := hDstWf.2.1; omega
              floop_inv
                (inv := fun (i, ()) ml =>
                  i.toNat ≤ n + 1 ∧
                  ∃ limbs' : List (BitVec 64),
                    limbs'.length = stDst.limbs.length ∧
                    limbs'.take stDst.len = stDst.limbs.take stDst.len ∧
                    (∀ j, j < i.toNat →
                      limbs'.getD (stDst.len + j) 0#64 = stSrc.limbs.getD (srcIdx + j) 0#64) ∧
                    (cell64 dstPtr stDst.limbsPtr ⋆
                     cell64 (dstPtr + 8#64) (BitVec.ofNat 64 stDst.len) ⋆
                     cell64 (dstPtr + 16#64) (BitVec.ofNat 64 stDst.limbs.length) ⋆
                     cell64 (dstPtr + 24#64) stDst.scratchPtr ⋆
                     cell64 (dstPtr + 32#64) (BitVec.ofNat 64 stDst.scratch.length) ⋆
                     array64 stDst.limbsPtr limbs' ⋆
                     array64 stDst.scratchPtr stDst.scratch ⋆
                     cell64 srcPtr stSrc.limbsPtr ⋆
                     cell64 (srcPtr + 8#64) (BitVec.ofNat 64 stSrc.len) ⋆
                     cell64 (srcPtr + 16#64) (BitVec.ofNat 64 stSrc.limbs.length) ⋆
                     cell64 (srcPtr + 24#64) stSrc.scratchPtr ⋆
                     cell64 (srcPtr + 32#64) (BitVec.ofNat 64 stSrc.scratch.length) ⋆
                     array64 stSrc.limbsPtr stSrc.limbs ⋆
                     array64 stSrc.scratchPtr stSrc.scratch ⋆ R) ml)
                (μ := fun (i, ()) => n + 1 - i.toNat)
              · fjump
                refine ⟨Nat.zero_le _, stDst.limbs, rfl, rfl, fun j hj => by
                  change j < 0 at hj; omega, hmUnp⟩
              · rename_i J ih hiLe limbs' hLen' hTake' hCopy' hmL
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hiLt : i.toNat < n + 1 := by
                        have hlt := hc
                        simp only [hidxSimp, hwordsSimp] at hlt
                        exact hlt
                      have hsrcJ : srcIdx + i.toNat < stSrc.limbs.length := by
                        have := hSrcWf.1; omega
                      have hdstJ : stDst.len + i.toNat < limbs'.length := by omega
                      have hi1 : (i + 1).toNat = i.toNat + 1 := by
                        change (i + 1#64).toNat = i.toNat + 1
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      have hsrcOff : ((h >>> 1 - 1#64 + i) * 8#64).toNat / 8 =
                          srcIdx + i.toNat := by
                        have := hSrcWf.2.1; c0_grind
                      have hdstOff : ((BitVec.ofNat 64 stDst.len + i) * 8#64).toNat / 8 =
                          stDst.len + i.toNat := by
                        have := hDstWf.2.1; c0_grind
                      sym =>
                        fsteps_nogrp
                        · ftactic => rw [hi1]; omega
                        · ftactic =>
                            rename_i pk pk_h hpk _hmPost
                            have hpkEq : pk = limbs'.set (stDst.len + i.toNat)
                                (stSrc.limbs[srcIdx + i.toNat]'hsrcJ) := by
                              rw [pk_h]; simp only [hsrcOff, hdstOff]
                            refine ⟨by rw [hi1]; omega, pk, hpk.trans hLen', ?_,
                              fun j hj => ?_, by fperm⟩
                            · rw [hpkEq, list_take_set_ge (by omega)]; exact hTake'
                            · rw [hpkEq]
                              rw [hi1] at hj
                              by_cases hjEq : j = i.toNat
                              · subst hjEq
                                rw [getD_set_self_of_lt _ _ _ _ hdstJ,
                                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsrcJ]; rfl
                              · rw [getD_set_ne_of_ne _ _ _ _ _ (by omega)]
                                exact hCopy' j (by omega)
                  · ftactic =>
                      have hiEq : i.toNat = n + 1 := by
                        have hge := hc
                        simp only [hidxSimp, hwordsSimp] at hge
                        omega
                      sym =>
                        fsteps
                        tactic =>
                          let stDst' : PoolState :=
                            { stDst with len := stDst.len + (n + 1), limbs := limbs' }
                          have hstDst'Wf : stDst'.Wf :=
                            ⟨by dsimp [stDst']; omega,
                             by dsimp [stDst']; rw [hLen']; exact hDstWf.2.1,
                             hDstWf.2.2⟩
                          have hExt' : stDst.Extends stDst' :=
                            ⟨rfl, rfl, hLen', rfl, Nat.le_add_right _ _, hTake'⟩
                          have hsrcDiv : ((h >>> 1 - 1#64) * 8#64).toNat / 8 = srcIdx := by
                            have := hSrcWf.2.1; c0_grind
                          have hlenNew : BitVec.ofNat 64 stDst.len +
                              (stSrc.limbs[((h >>> 1 - 1#64) * 8#64).toNat / 8]'(by
                                rw [hsrcDiv]; exact hsrcIdxLt) >>>
                                (1 : Nat) + 1#64) =
                              BitVec.ofNat 64 stDst'.len := by
                            simp only [hsrcDiv, hwordsBv]
                            apply BitVec.eq_of_toNat_eq; dsimp [stDst']; c0_grind
                          have hRetEq : (BitVec.ofNat 64 stDst.len + 1#64) <<< 1#64 =
                              BitVec.ofNat 64 (2 * (stDst.len + 1)) :=
                            bv64_shl1_add1_toNat stDst.len
                              (by have := hDstWf.1; have := hDstWf.2.1; omega)
                          have hDen' : BigInt.Denotes stDst'
                              ((BitVec.ofNat 64 stDst.len + 1#64) <<< 1#64) z := by
                            rw [hRetEq]
                            have hidx' : (BitVec.ofNat 64 (2 * (stDst.len + 1)) >>> 1).toNat - 1 =
                                stDst.len := by
                              rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by have := hDstWf.1; have := hDstWf.2.1; omega),
                                Nat.shiftRight_eq_div_pow]
                              omega
                            refine Or.inr ⟨hni, ?_, ?_, ?_, h1n, hnmax, ?_, ?_, ?_, ?_⟩
                            · intro hz0
                              have := congrArg BitVec.toNat hz0
                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                                (by have := hDstWf.1; have := hDstWf.2.1; omega)] at this
                              change 2 * (stDst.len + 1) = 0 at this; omega
                            · apply BitVec.eq_of_toNat_eq
                              rw [BitVec.toNat_and, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by have := hDstWf.1; have := hDstWf.2.1; omega),
                                show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
                                Nat.and_two_pow_sub_one_eq_mod]
                              change 2 * (stDst.len + 1) % 2 = 0; omega
                            · rw [hidx']; dsimp [stDst']; omega
                            · rw [hidx']
                            · rw [hidx']; dsimp [stDst']
                              have h0 := hCopy' 0 (by omega)
                              simp only [Nat.add_zero] at h0
                              rw [h0]; exact hhdr
                            · rw [hidx']; dsimp [stDst']
                              have hslice := list_drop_take_eq_of_getD
                                (a := limbs') (b := stSrc.limbs)
                                (oa := stDst.len + 1) (ob := srcIdx + 1) (n := n)
                                (by omega) (by have := hSrcWf.1; omega)
                                (fun j hj => by
                                  have h1 := hCopy' (j + 1) (by omega)
                                  have heq1 : stDst.len + (j + 1) = stDst.len + 1 + j := by omega
                                  have heq2 : srcIdx + (j + 1) = srcIdx + 1 + j := by omega
                                  rw [heq1, heq2] at h1; exact h1)
                              rw [hslice]; exact hval
                            · rw [hidx']; dsimp [stDst']
                              have hn := hCopy' n (by omega)
                              rw [hn]; exact htop
                          apply hQ ((BitVec.ofNat 64 stDst.len + 1#64) <<< 1#64) stDst' _
                            hstDst'Wf hExt' (fun _ => hDen')
                          unfold BiPool.At BiPool.LimbsAt
                          dsimp only [stDst']
                          rw [hLen', ← hlenNew]
                          fperm

#assert_std3 brep_bi_transfer_wp

end LeanQbe.T.Examples.BRep.Proofs
