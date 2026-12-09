/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Witness.Src.ParseAig
public import LeanQbe.T.Examples.Cec.Witness.Spec.Stages
public import LeanQbe.T.Examples.Cec.Witness.Proofs.Common
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Header
public import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Parse19
import LeanQbe.T.Examples.CircuitLib.ByteParse
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proofs for AIGER Loading (`Cec/Witness/Proofs/LoadAig.lean`)

Proves `wc_load_latches_wp`, `wc_load_lits_wp`, `wc_skip_jf_wp`, `wc_load_ands_wp`, and
`wc_load_aiger_wp` (`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Witness.Proofs

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs
open LeanQbe.T.Examples.Cec.Witness.Src.ParseAig
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.CircuitLib.ByteParse

/-! ## 1. Pure Helpers for Latch, Literal, and AND Section Loading -/

private theorem bv32_u8_eq_of_zext {b : UInt8} {k : Nat} (hk : k < 256)
    (h : BitVec.setWidth 32 b.toBitVec = BitVec.ofNat 32 k) : b = UInt8.ofNat k :=
  fd19_u8_eq_of_zext_nat hk h

private theorem bv32_add1_lt {x lim : BitVec 32} (h : x.toNat < lim.toNat) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) lim.isLt)

private theorem bv64_add1_lt {x lim : BitVec 64} (h : x.toNat < lim.toNat) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) lim.isLt)

private theorem bv32_maxLit_toNat {m : BitVec 32} (hm : m.toNat ≤ 67108862) :
    (2#32 * m + 1#32).toNat = 2 * m.toNat + 1 := by
  have h2 : (2#32 : BitVec 32).toNat = 2 := rfl
  have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_mul, h2, h1, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem bv32_two_mul_lt {j : BitVec 32} (h : 2 * j.toNat < 2 ^ 32) :
    (2#32 * j).toNat = 2 * j.toNat := by
  rw [BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl, Nat.mod_eq_of_lt h]

private theorem bv32_two_mul_add1_lt {j : BitVec 32} (h : 2 * j.toNat + 1 < 2 ^ 32) :
    (2#32 * j + 1#32).toNat = 2 * j.toNat + 1 := by
  rw [BitVec.toNat_add, bv32_two_mul_lt (by omega), show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt h]

private theorem bv32_rst_undef_toNat {sI idx : BitVec 32} (h : sI.toNat + 1 + idx.toNat < 2 ^ 31) :
    (2 * (sI + 1 + idx)).toNat = 2 * (sI.toNat + 1 + idx.toNat) := by
  have h1 : (1 : BitVec 32).toNat = 1 := rfl
  have h2 : (2 : BitVec 32).toNat = 2 := rfl
  have ha : (sI + 1).toNat = sI.toNat + 1 := by
    rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  have hb : (sI + 1 + idx).toNat = sI.toNat + 1 + idx.toNat := by
    rw [BitVec.toNat_add, ha, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, h2, hb, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_ands_lhs_toNat {sI sL j : BitVec 32}
    (h : sI.toNat + sL.toNat + 1 + j.toNat ≤ 67108862) :
    (2#32 * (sI + sL + 1#32 + j)).toNat = 2 * (sI.toNat + sL.toNat + 1 + j.toNat) := by
  have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
  have h2 : (2#32 : BitVec 32).toNat = 2 := rfl
  have ha : (sI + sL).toNat = sI.toNat + sL.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hb : (sI + sL + 1#32).toNat = sI.toNat + sL.toNat + 1 := by
    rw [BitVec.toNat_add, ha, h1, Nat.mod_eq_of_lt (by omega)]
  have hc : (sI + sL + 1#32 + j).toNat = sI.toNat + sL.toNat + 1 + j.toNat := by
    rw [BitVec.toNat_add, hb, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, h2, hc, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_setWidth64_toNat (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem maxLit_mod {m : Nat} (hm : m ≤ 67108862) : (2 * m + 1) % 2 ^ 32 = 2 * m + 1 :=
  Nat.mod_eq_of_lt (by omega)

private theorem nat_sub_eq_succ {a b : Nat} (h : b < a) : a - b = (a - (b + 1)) + 1 := by omega

private theorem ands_bound {i l a m j : Nat} (hm : m ≤ 67108862) (hs : m = i + l + a)
    (hj : j < a) : i + l + 1 + j ≤ 67108862 := by omega

private theorem ands_d0_mod {x : Nat} (hx : x ≤ 67108862) :
    (2 * (x % 2 ^ 32)) % 2 ^ 32 = 2 * x := by omega

private theorem ands_d1_mod {x y : Nat} (hx : x ≤ 67108862) (hy : y ≤ 2 * x) :
    (2 ^ 32 - y + 2 * (x % 2 ^ 32)) % 2 ^ 32 = 2 * x - y := by
  rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 32)]; omega

private theorem ands_2j1_lt {j : Nat} (hj : j ≤ 67108862) : 2 * j + 1 < 2 ^ 32 := by omega

private theorem ands_r0_lt {x y : Nat} (hx : x ≤ 67108862) : 2 * x - y < 2 ^ 32 := by omega

private theorem la_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem la_rst_undef_sum {i l a m x : Nat}
    (h1 : m ≤ 67108862) (h2 : m = i + l + a) (h3 : x < l) :
    i + 1 + x < 2 ^ 31 := by omega

private theorem wcAnds_pref_step {curAnds : List (BitVec 32)} {acc : Array (UInt32 × UInt32)}
    {j n : Nat} {r0bv r1bv : BitVec 32} {p0 p1 : UInt32}
    (hALen : curAnds.length = 2 * n) (hJLt : j < n) (hAcc : acc.size = j)
    (hr1 : r1bv = p1.toBitVec) (hr0 : r0bv = p0.toBitVec)
    (hPref : ∀ k < j, curAnds[2 * k]? = some (acc.getD k (0, 0)).1.toBitVec ∧
      curAnds[2 * k + 1]? = some (acc.getD k (0, 0)).2.toBitVec) :
    ∀ k < j + 1,
      ((curAnds.set (2 * j) r1bv).set (2 * j + 1) r0bv)[2 * k]? =
        some ((acc.push (p1, p0)).getD k (0, 0)).1.toBitVec ∧
      ((curAnds.set (2 * j) r1bv).set (2 * j + 1) r0bv)[2 * k + 1]? =
        some ((acc.push (p1, p0)).getD k (0, 0)).2.toBitVec := by
  intro k hk
  by_cases hkEq : k = j
  · subst hkEq
    rw [array_getD_push_of_eq hAcc.symm]
    constructor
    · rw [list_getElem?_set_of_lt (by simp [hALen]; omega)]
      simp only [show 2 * k ≠ 2 * k + 1 by omega, ↓reduceIte]
      rw [list_getElem?_set_of_lt (by omega)]
      simp only [↓reduceIte, hr1]
    · rw [list_getElem?_set_of_lt (by simp [hALen]; omega)]
      simp only [↓reduceIte, hr0]
  · have hkLt : k < j := by omega
    rw [array_getD_push_of_lt (by omega : k < acc.size)]
    have ⟨hp1, hp2⟩ := hPref k hkLt
    constructor
    · rw [list_getElem?_set_of_lt (by simp [hALen]; omega)]
      simp only [show 2 * k ≠ 2 * j + 1 by omega, ↓reduceIte]
      rw [list_getElem?_set_of_lt (by omega)]
      simp only [show 2 * k ≠ 2 * j by omega, ↓reduceIte]
      exact hp1
    · rw [list_getElem?_set_of_lt (by simp [hALen]; omega)]
      simp only [show 2 * k + 1 ≠ 2 * j + 1 by omega, ↓reduceIte]
      rw [list_getElem?_set_of_lt (by omega)]
      simp only [show 2 * k + 1 ≠ 2 * j by omega, ↓reduceIte]
      exact hp2

private theorem list_eq_wcU32List_of_prefix {xs : List (BitVec 32)} {acc : Array UInt32} {n : Nat}
    (hLen : xs.length = n) (hAcc : acc.size = n)
    (hPref : ∀ k < n, xs[k]? = some (acc.getD k 0).toBitVec) :
    xs = wcU32List acc :=
  list_eq_array_map_of_prefix (d := 0) hLen hAcc hPref

private theorem list_eq_wcRstBytes_of_prefix {xs : List UInt8} {acc : Array LatchReset} {n : Nat}
    (hLen : xs.length = n) (hAcc : acc.size = n)
    (hPref : ∀ k < n, xs[k]? = some (wcRstByte (acc.getD k .undef))) :
    xs = wcRstBytes acc :=
  list_eq_array_map_of_prefix (d := .undef) hLen hAcc hPref

private theorem list_eq_wcAndsFlat_of_prefix {xs : List (BitVec 32)}
    {acc : Array (UInt32 × UInt32)} {n : Nat}
    (hLen : xs.length = 2 * n) (hAcc : acc.size = n)
    (hPref : ∀ k < n,
      xs[2 * k]? = some (acc.getD k (0, 0)).1.toBitVec ∧
      xs[2 * k + 1]? = some (acc.getD k (0, 0)).2.toBitVec) :
    xs = wcAndsFlat acc := by
  apply List.ext_getElem
  · rw [wcAndsFlat_length, hLen, hAcc]
  · intro i h1 h2
    have hk : i / 2 < acc.size := by omega
    have hD : acc.getD (i / 2) (0, 0) = acc[i / 2] := by simp [Array.getD, hk]
    by_cases hEv : i % 2 = 0
    · have hP := (hPref (i / 2) (by omega)).1
      rw [hD, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hP
      have hX : xs[i]'h1 = xs[2 * (i / 2)]'(by omega) := by congr 1; omega
      have hW : (wcAndsFlat acc)[i]'h2 = (wcAndsFlat acc)[2 * (i / 2)]'(by
        rw [wcAndsFlat_length]; omega) := by congr 1; omega
      rw [hX, hW, wcAndsFlat_get_even (ands := acc) hk, hP]
    · have hP := (hPref (i / 2) (by omega)).2
      rw [hD, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hP
      have hX : xs[i]'h1 = xs[2 * (i / 2) + 1]'(by omega) := by congr 1; omega
      have hW : (wcAndsFlat acc)[i]'h2 = (wcAndsFlat acc)[2 * (i / 2) + 1]'(by
        rw [wcAndsFlat_length]; omega) := by congr 1; omega
      rw [hX, hW, wcAndsFlat_get_odd (ands := acc) hk, hP]

/-! ## 2. `wc_load_latches_wp` -/

/-- FrameCalc V2 WP soundness for `wc_load_latches`. -/
public theorem wc_load_latches_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, wcLoadLatchesSpec xs m Q X → Func.wp Γ wc_load_latches_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, aigBs, lnxt0, lrst0, R, hLen, hNw, hMBd, hMSum, hLn0, hLr0, hm, hQ⟩
  have hTake : aigBs.take s.aig_len.toNat = aigBs := by rw [hLen]; exact List.take_length
  have hLenLe : s.aig_len.toNat ≤ aigBs.length := Nat.le_of_eq hLen
  have hMaxM : s.M.toNat ≤ 67108862 := hMBd
  have hMaxLit : (2#32 * s.M + 1#32).toNat = 2 * s.M.toNat + 1 := bv32_maxLit_toNat hMaxM
  simp only [wcCtxMem_eq_At] at hm hQ
  sym =>
    fsteps_nogrp
    floop (pCur : BitVec 64) (idx : BitVec 32) (_nxt : BitVec 32) (_rst : BitVec 32) (_ok : Bool)
      ghost (curLnxt : List (BitVec 32)) (curLrst : List UInt8)
        (accN : Array UInt32) (accR : Array LatchReset)
      inv
        (hIdx : idx.toNat ≤ s.L.toNat)
        (hLnLen : curLnxt.length = s.L.toNat)
        (hLrLen : curLrst.length = s.L.toNat)
        (hAccN : accN.size = idx.toNat)
        (hAccR : accR.size = idx.toNat)
        (hPrefN : ∀ k < idx.toNat, curLnxt[k]? = some (accN.getD k 0).toBitVec)
        (hPrefR : ∀ k < idx.toNat, curLrst[k]? = some (wcRstByte (accR.getD k .undef)))
        (hParse : parseLatchesAux aigBs s.I.toNat s.M.toNat s.L.toNat 0 s.aig_pos.toNat #[] #[] =
          parseLatchesAux aigBs s.I.toNat s.M.toNat s.L.toNat idx.toNat pCur.toNat accN accR)
      mem (Eq ((toWcCtx s).At cx) ⋆ bytesMem s.aig_ptr aigBs ⋆
        array (t := i32) s.lnxt curLnxt ⋆ bytesMem s.lrst curLrst ⋆ R)
      decreasing (s.L.toNat - idx.toNat)
    · fsteps_nogrp
      ftactic =>
        exact ⟨(lnxt0, lrst0, #[], #[]), Nat.zero_le _, hLn0, hLr0, rfl, rfl,
          fun _ hk => absurd hk (Nat.not_lt_zero _),
          fun _ hk => absurd hk (Nat.not_lt_zero _), rfl, hm⟩
    · fsteps_nogrp
      · ftactic =>
          let RL : Mem 64 → Prop :=
            Eq ((toWcCtx s).At cx) ⋆ array (t := i32) s.lnxt curLnxt ⋆ bytesMem s.lrst curLrst ⋆ R
          have hmB : (bytesMem s.aig_ptr aigBs ⋆ RL) _ :=
            la_sep_of_eq hm (by dsimp only [RL]; ac_rfl)
          have hFailL : Q (false, ()) _ :=
            hQ false s curLnxt curLrst _ hLnLen hLrLen (fun h => by cases h) (fun _ => rfl) hm
          apply wp_call_of_spec; apply hPnum; dsimp only [vals, Arg.val]
          refine ⟨aigBs, RL, hLenLe, hNw, hmB, fun ok1 p1 nxt1 hN1T hN1F => ?_⟩
          cases ok1
        · fsteps_nogrp; ftactic => exact hFailL
        ftactic =>
          have hNum1 : parseDec aigBs pCur.toNat = some (UInt32.ofBitVec nxt1, p1.toNat) := by
            simpa [hTake] using hN1T rfl
          clear hN1T hN1F
        fsteps_nogrp
        · ftactic => exact hFailL
        · ftactic => exact hFailL
        · tactic =>
            have hIdxLt : idx.toNat < s.L.toNat := ‹idx.toNat < s.L.toNat›
            have hp1Aig : p1.toNat < s.aig_len.toNat := Nat.lt_of_not_le hc
            have hp1Lt : p1.toNat < aigBs.length := by rw [← hLen]; exact hp1Aig
            have hp1Add : (p1 + 1).toNat = p1.toNat + 1 := bv64_add1_lt hp1Aig
            have hNxtLe : (UInt32.ofBitVec nxt1).toNat ≤ 2 * s.M.toNat + 1 := by
              change nxt1.toNat ≤ 2 * s.M.toNat + 1
              have hNot :
                  ¬ (BitVec.toNat (2#32) * s.M.toNat + BitVec.toNat (1#32)) % 2 ^ 32 <
                    nxt1.toNat := ‹_›
              have h21 : (BitVec.toNat (2#32) * s.M.toNat + BitVec.toNat (1#32)) % 2 ^ 32 =
                  2 * s.M.toNat + 1 := maxLit_mod hMaxM
              rw [h21] at hNot; exact Nat.le_of_not_lt hNot
            have hByteCh :
                BitVec.ofInt 8 (Int.ofBytes ((aigBs.drop p1.toNat).take 1)) =
                  (aigBs[p1.toNat]'hp1Lt).toBitVec :=
              FC.ofInt_ofBytes_take1 aigBs p1.toNat hp1Lt
            have hBufFit : aigBs.length ≤ 2 ^ 64 := by
              rw [← hLen]; exact Nat.le_of_lt s.aig_len.isLt
            rw [bytesMem_eq_bytes s.aig_ptr aigBs hBufFit] at hm
            sym =>
              fsteps_nogrp
              tactic =>
                rw [← bytesMem_eq_bytes s.aig_ptr aigBs hBufFit] at hm
                refine wp_join_group (ts := [i64, i32, .bool, i8])
                  (fun (pNext, _rst', _ok', cls, ()) mJ =>
                    (Eq ((toWcCtx s).At cx) ⋆ bytesMem s.aig_ptr aigBs ⋆
                      array (t := i32) s.lnxt curLnxt ⋆ bytesMem s.lrst curLrst ⋆ R) mJ ∧
                    ∃ r : LatchReset,
                      cls = (wcRstByte r).toBitVec ∧
                      parseLatchesAux aigBs s.I.toNat s.M.toNat s.L.toNat 0 s.aig_pos.toNat #[]
                          #[] =
                        parseLatchesAux aigBs s.I.toNat s.M.toNat s.L.toNat (idx.toNat + 1)
                          pNext.toNat (accN.push (UInt32.ofBitVec nxt1)) (accR.push r))
                  ?_ ?_
                · rintro _ ⟨pNext, rst', ok', cls, ⟨⟩⟩ mJ ⟨hmJ, r, hCls, hPNext⟩
                  have hIdxAdd : (idx + 1).toNat = idx.toNat + 1 := bv32_add1_lt hIdxLt
                  have hLrFit : curLrst.length ≤ 2 ^ 64 := by
                    rw [hLrLen]; exact Nat.le_of_lt (Nat.lt_trans s.L.isLt (by decide))
                  rw [bytesMem_eq_bytes s.lrst curLrst hLrFit] at hmJ
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ⟨(curLnxt.set idx.toNat nxt1,
                        curLrst.set idx.toNat (UInt8.ofBitVec cls),
                        accN.push (UInt32.ofBitVec nxt1), accR.push r),
                        ⟨by rw [hIdxAdd]; exact Nat.succ_le_of_lt hIdxLt,
                         by simp [hLnLen],
                         by simp [hLrLen],
                         by rw [hIdxAdd]; simp [hAccN],
                         by rw [hIdxAdd]; simp [hAccR],
                         fun k hk => by
                           rw [hIdxAdd] at hk
                           exact list_set_pref_push (hLnLen ▸ hIdxLt) hAccN rfl hPrefN k hk,
                         fun k hk => by
                           rw [hIdxAdd] at hk
                           exact list_set_pref_push (hLrLen ▸ hIdxLt) hAccR
                             (by rw [hCls, UInt8.ofBitVec_toBitVec]) hPrefR k hk,
                         by rw [hIdxAdd]; exact hPNext,
                         by
                           rw [bytesMem_eq_bytes s.lrst _ (by simp [hLrFit])]
                           rw [← list_take_set_drop_byte (hLrLen ▸ hIdxLt)]
                           framecalc⟩,
                        by rw [hIdxAdd]; exact Nat.sub_succ_lt_self s.L.toNat idx.toNat hIdxLt⟩
                · intro J hJ
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hCh32 : aigBs[p1.toNat] = 32 :=
                          bv32_u8_eq_of_zext (by decide)
                            (by simpa +zetaDelta [hByteCh] using hc)
                        apply wp_call_of_spec; apply hPnum; dsimp only [vals, Arg.val]
                        refine ⟨aigBs, RL, hLenLe, hNw, hmB, fun ok2 p2 rst2 hN2T hN2F => ?_⟩
                        cases ok2
                      · fsteps_nogrp; ftactic => exact hFailL
                      ftactic =>
                        have hDecR : parseDec aigBs (p1.toNat + 1) =
                            some (UInt32.ofBitVec rst2, p2.toNat) := by
                          have h := hN2T rfl; rwa [hTake, hp1Add] at h
                        clear hN2T hN2F
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hPch; dsimp only [vals, Arg.val]
                        refine ⟨aigBs, RL, hLenLe, hNw, hmB, fun ok3 p3 hC3T hC3F => ?_⟩
                        cases ok3
                      · fsteps_nogrp; ftactic => exact hFailL
                      ftactic =>
                        have hChNl : parseCh aigBs p2.toNat 10 = some p3.toNat := by
                          simpa [hTake] using hC3T rfl
                        clear hC3T hC3F
                      fsteps
                      · ftactic =>
                          have hEq0 : UInt32.ofBitVec rst2 = 0 :=
                            UInt32.eq_of_toBitVec_eq ‹rst2 = 0›
                          refine ⟨hm, .zero, rfl, ?_⟩
                          rw [hParse]
                          exact parseLatchesAux_step_sp hIdxLt hNum1 hNxtLe hp1Lt hCh32
                            hDecR hChNl (by simp [hEq0])
                      · ftactic =>
                          have hEq1 : UInt32.ofBitVec rst2 = 1 :=
                            UInt32.eq_of_toBitVec_eq ‹rst2 = 1›
                          refine ⟨hm, .one, rfl, ?_⟩
                          rw [hParse]
                          exact parseLatchesAux_step_sp hIdxLt hNum1 hNxtLe hp1Lt hCh32
                            hDecR hChNl (by simp [hEq1])
                      · ftactic =>
                          have hNe0 : (UInt32.ofBitVec rst2 == 0) = false :=
                            beq_false_of_ne (fun h =>
                              ‹¬ rst2 = 0› (congrArg UInt32.toBitVec h))
                          have hNe1 : (UInt32.ofBitVec rst2 == 1) = false :=
                            beq_false_of_ne (fun h =>
                              ‹¬ rst2 = 1› (congrArg UInt32.toBitVec h))
                          have h2Eq : (UInt32.ofBitVec rst2).toNat =
                              2 * (s.I.toNat + 1 + idx.toNat) := by
                            have hSum := la_rst_undef_sum hMaxM hMSum hIdxLt
                            rw [fd19_u32_ofBV_toNat, ‹rst2 = 2 * (s.I + 1 + idx)›]
                            exact bv32_rst_undef_toNat hSum
                          refine ⟨hm, .undef, rfl, ?_⟩
                          rw [hParse]
                          exact parseLatchesAux_step_sp hIdxLt hNum1 hNxtLe hp1Lt hCh32
                            hDecR hChNl (by simp [hNe0, hNe1, h2Eq])
                      · ftactic => exact hFailL
                    · ftactic => exact hFailL
                    · ftactic =>
                        have hCh10 : aigBs[p1.toNat] = 10 :=
                          bv32_u8_eq_of_zext (by decide)
                            (by simpa +zetaDelta [hByteCh] using hc)
                        refine ⟨hm, .zero, rfl, ?_⟩
                        rw [hParse, hp1Add]
                        exact parseLatchesAux_step_nl hIdxLt hNum1 hNxtLe hp1Lt hCh10
      · ftactic =>
          have hIdxEq : idx.toNat = s.L.toNat :=
            Nat.le_antisymm hIdx (Nat.le_of_not_lt ‹¬ idx.toNat < s.L.toNat›)
          have hEnd :
              parseLatchesAux aigBs s.I.toNat s.M.toNat s.L.toNat 0 s.aig_pos.toNat #[] #[] =
              some (accN, accR, pCur.toNat) := by
            rw [hParse]; unfold parseLatchesAux; simp [hIdxEq]
          have hLnEq := list_eq_wcU32List_of_prefix hLnLen (hAccN.trans hIdxEq)
            (by simpa [hIdxEq] using hPrefN)
          have hLrEq := list_eq_wcRstBytes_of_prefix hLrLen (hAccR.trans hIdxEq)
            (by simpa [hIdxEq] using hPrefR)
          apply hQ true { s with aig_pos := pCur } curLnxt curLrst _ hLnLen hLrLen
            (fun _ => ⟨accN, accR, pCur.toNat, hEnd, by simp [BitVec.ofNat_toNat], rfl, hLnEq,
              hLrEq⟩)
            (fun h => by cases h)
          have hCtx : toWcCtx { s with aig_pos := pCur } = (toWcCtx s).set_aig_pos pCur := rfl
          rw [hCtx]; exact la_sep_of_eq ‹_› (by ac_rfl)

/-! ## 3. `wc_load_lits_wp` -/

/-- FrameCalc V2 WP soundness for `wc_load_lits`. -/
public theorem wc_load_lits_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, wcLoadLitsSpec xs m Q X → Func.wp Γ wc_load_lits_body xs m Q X := by
  rintro ⟨cx, dstPtr, cnt, ⟨⟩⟩ m Q X ⟨s, aigBs, dst0, R, hLen, hNw, hMBd, hDst0, hm, hQ⟩
  have hTake : aigBs.take s.aig_len.toNat = aigBs := by rw [hLen]; exact List.take_length
  have hLenLe : s.aig_len.toNat ≤ aigBs.length := Nat.le_of_eq hLen
  have hMaxM : s.M.toNat ≤ 67108862 := hMBd
  have hMaxLit : (2#32 * s.M + 1#32).toNat = 2 * s.M.toNat + 1 := bv32_maxLit_toNat hMaxM
  simp only [wcCtxMem_eq_At] at hm hQ
  sym =>
    fsteps_nogrp
    floop (pCur : BitVec 64) (j : BitVec 32) (_lit : BitVec 32) (_ok : Bool)
      ghost (curDst : List (BitVec 32)) (acc : Array UInt32)
      inv
        (hJ : j.toNat ≤ cnt.toNat)
        (hDstLen : curDst.length = cnt.toNat)
        (hAcc : acc.size = j.toNat)
        (hPref : ∀ k < j.toNat, curDst[k]? = some (acc.getD k 0).toBitVec)
        (hParse : parseLitSecAux aigBs s.M.toNat cnt.toNat s.aig_pos.toNat #[] =
          parseLitSecAux aigBs s.M.toNat (cnt.toNat - j.toNat) pCur.toNat acc)
      mem (Eq ((toWcCtx s).At cx) ⋆ bytesMem s.aig_ptr aigBs ⋆
        array (t := i32) dstPtr curDst ⋆ R)
      decreasing (cnt.toNat - j.toNat)
    · fsteps_nogrp
      ftactic =>
        exact ⟨(dst0, #[]), Nat.zero_le _, hDst0, rfl,
          fun _ hk => absurd hk (Nat.not_lt_zero _), by simp, hm⟩
    · fsteps_nogrp
      · ftactic =>
          let RL : Mem 64 → Prop := Eq ((toWcCtx s).At cx) ⋆ array (t := i32) dstPtr curDst ⋆ R
          have hmB : (bytesMem s.aig_ptr aigBs ⋆ RL) _ :=
            la_sep_of_eq hm (by dsimp only [RL]; ac_rfl)
          have hFailL : Q (false, ()) _ :=
            hQ false s curDst _ hDstLen (fun h => by cases h) (fun _ => rfl) hm
          apply wp_call_of_spec; apply hPnum; dsimp only [vals, Arg.val]
          refine ⟨aigBs, RL, hLenLe, hNw, hmB, fun ok1 p1 lit1 hN1T hN1F => ?_⟩
          cases ok1
        · fsteps_nogrp; ftactic => exact hFailL
        ftactic =>
          have hDec : parseDec aigBs pCur.toNat = some (UInt32.ofBitVec lit1, p1.toNat) := by
            simpa [hTake] using hN1T rfl
          clear hN1T hN1F
        fsteps_nogrp
        · ftactic => exact hFailL
        · ftactic =>
            apply wp_call_of_spec; apply hPch; dsimp only [vals, Arg.val]
            refine ⟨aigBs, RL, hLenLe, hNw, hmB, fun ok2 p2 hC2T hC2F => ?_⟩
            cases ok2
          · fsteps_nogrp; ftactic => exact hFailL
          ftactic =>
            have hCh : parseCh aigBs p1.toNat 10 = some p2.toNat := by
              simpa [hTake] using hC2T rfl
            clear hC2T hC2F
          fsteps_nogrp
          ftactic =>
            have hJLt : j.toNat < cnt.toNat := ‹j.toNat < cnt.toNat›
            have hJAdd : (j + 1).toNat = j.toNat + 1 := bv32_add1_lt hJLt
            have hRem : cnt.toNat - j.toNat = (cnt.toNat - (j.toNat + 1)) + 1 :=
              nat_sub_eq_succ hJLt
            have hLitLe : (UInt32.ofBitVec lit1).toNat ≤ 2 * s.M.toNat + 1 := by
              change lit1.toNat ≤ 2 * s.M.toNat + 1
              have hNot :
                  ¬ (BitVec.toNat (2#32) * s.M.toNat + BitVec.toNat (1#32)) % 2 ^ 32 <
                    lit1.toNat := ‹_›
              have h21 : (BitVec.toNat (2#32) * s.M.toNat + BitVec.toNat (1#32)) % 2 ^ 32 =
                  2 * s.M.toNat + 1 := maxLit_mod hMaxM
              rw [h21] at hNot; exact Nat.le_of_not_lt hNot
            have hPNext : parseLitSecAux aigBs s.M.toNat cnt.toNat s.aig_pos.toNat #[] =
                parseLitSecAux aigBs s.M.toNat (cnt.toNat - (j.toNat + 1)) p2.toNat
                  (acc.push (UInt32.ofBitVec lit1)) := by
              rw [hParse, hRem]
              exact parseLitSecAux_step hDec hLitLe hCh
            refine ⟨(curDst.set j.toNat lit1, acc.push (UInt32.ofBitVec lit1)),
              ⟨by rw [hJAdd]; exact Nat.succ_le_of_lt hJLt,
               by simp [hDstLen],
               by rw [hJAdd]; simp [hAcc],
               fun k hk => by
                 rw [hJAdd] at hk
                 exact list_set_pref_push (hDstLen ▸ hJLt) hAcc rfl hPref k hk,
               by rw [hJAdd]; exact hPNext,
               by framecalc⟩,
              by rw [hJAdd]; exact Nat.sub_succ_lt_self cnt.toNat j.toNat hJLt⟩
      · ftactic =>
          have hJEq : j.toNat = cnt.toNat :=
            Nat.le_antisymm hJ (Nat.le_of_not_lt ‹¬ j.toNat < cnt.toNat›)
          have hEnd : parseLitSecAux aigBs s.M.toNat cnt.toNat s.aig_pos.toNat #[] =
              some (acc, pCur.toNat) := by
            rw [hParse, hJEq, Nat.sub_self]; rfl
          have hArr := list_eq_wcU32List_of_prefix hDstLen (hAcc.trans hJEq)
            (by simpa [hJEq] using hPref)
          apply hQ true { s with aig_pos := pCur } curDst _ hDstLen
            (fun _ => ⟨acc, pCur.toNat, hEnd, by simp [BitVec.ofNat_toNat], rfl, hArr⟩)
            (fun h => by cases h)
          have hCtx : toWcCtx { s with aig_pos := pCur } = (toWcCtx s).set_aig_pos pCur := rfl
          rw [hCtx]; exact la_sep_of_eq ‹_› (by ac_rfl)

/-! ## 4. `wc_skip_jf_wp` -/

/-- FrameCalc V2 WP soundness for `wc_skip_jf`. -/
public theorem wc_skip_jf_wp (Γ : Env)
    (hSum : Γ.Has "fd19_sum_sizes" fd19SumSizesSpec)
    (hSkip : Γ.Has "fd19_skip_lits" fd19SkipLitsSpec) :
    ∀ xs m Q X, wcSkipJfSpec xs m Q X → Func.wp Γ wc_skip_jf_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, aigBs, R, hLen, hNw, hMBd, hm, hQ⟩
  have hTake : aigBs.take s.aig_len.toNat = aigBs := by rw [hLen]; exact List.take_length
  have hLenLe : s.aig_len.toNat ≤ aigBs.length := Nat.le_of_eq hLen
  have hMaxMFd : s.M.toNat ≤ fdAigerMaxMNat := hMBd
  have hMaxM : s.M.toNat ≤ 67108862 := hMBd
  have hMaxLit : (2#32 * s.M + 1#32).toNat = 2 * s.M.toNat + 1 := bv32_maxLit_toNat hMaxM
  simp only [wcCtxMem_eq_At] at hm hQ
  let R' : Mem 64 → Prop := Eq ((toWcCtx s).At cx) ⋆ R
  have hmB : (bytesMem s.aig_ptr aigBs ⋆ R') m := la_sep_of_eq hm (by dsimp only [R']; ac_rfl)
  have hFail : ∀ m', (bytesMem s.aig_ptr aigBs ⋆ R') m' → Q (false, ()) m' :=
    fun m' hm' => hQ false s m' (fun h => by cases h) (fun _ => rfl)
      (la_sep_of_eq hm' (by dsimp only [R']; ac_rfl))
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hSum; dsimp only [vals, Arg.val]
      refine ⟨aigBs, R', hLenLe, hNw, hmB, fun ok1 p6 jtot m1 hSumT hm1 => ?_⟩
      cases ok1
    · fsteps_nogrp; ftactic => exact hFail m1 hm1
    ftactic => obtain ⟨jSizes, hJSz, hJTotEq⟩ := hSumT rfl; clear hSumT
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hSkip; dsimp only [vals, Arg.val]
      refine ⟨aigBs, s.M.toNat, R', hLenLe, hNw, hMaxMFd, hMaxLit, hm1,
        fun ok2 p7 m2 hSkipJT hm2 => ?_⟩
      cases ok2
    · fsteps_nogrp; ftactic => exact hFail m2 hm2
    ftactic => obtain ⟨allJLits, hJLitsSum⟩ := hSkipJT rfl; clear hSkipJT; dsimp only [R'] at hm2
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hSkip; dsimp only [vals, Arg.val]
      refine ⟨aigBs, s.M.toNat, R', hLenLe, hNw, hMaxMFd, hMaxLit, hm2,
        fun ok3 p8 m3 hSkipFT hm3 => ?_⟩
      cases ok3
    · fsteps_nogrp; ftactic => exact hFail m3 hm3
    ftactic => obtain ⟨fair, hFair⟩ := hSkipFT rfl; clear hSkipFT; dsimp only [R'] at hm3
    fsteps_nogrp
    ftactic =>
      rw [hTake] at hJSz hJLitsSum hFair
      rw [hJTotEq] at hJLitsSum
      obtain ⟨justice, hJustice⟩ := parseJusticeLitsAux_of_sum hJLitsSum
      have hF64 : (BitVec.setWidth 64 s.F).toNat = s.F.toNat := bv32_setWidth64_toNat s.F
      rw [hF64] at hFair
      apply hQ true { s with aig_pos := p8 } _
        (fun _ => ⟨jSizes, justice, fair, p6.toNat, p7.toNat, p8.toNat,
          hJSz, hJustice, hFair, by simp [BitVec.ofNat_toNat], rfl⟩)
        (fun h => by cases h)
      have hCtx : toWcCtx { s with aig_pos := p8 } = (toWcCtx s).set_aig_pos p8 := rfl
      rw [hCtx]; exact la_sep_of_eq ‹_› (by ac_rfl)

/-! ## 5. `wc_load_ands_wp` -/

/-- FrameCalc V2 WP soundness for `wc_load_ands`. -/
public theorem wc_load_ands_wp (Γ : Env)
    (hPvar : Γ.Has "fd_pvarint" fdPvarintSpec) :
    ∀ xs m Q X, wcLoadAndsSpec xs m Q X → Func.wp Γ wc_load_ands_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, aigBs, ands0, R, hLen, hNw, hMBd, hMSum, hA0, hm, hQ⟩
  have hTake : aigBs.take s.aig_len.toNat = aigBs := by rw [hLen]; exact List.take_length
  have hLenLe : s.aig_len.toNat ≤ aigBs.length := Nat.le_of_eq hLen
  have hMaxM : s.M.toNat ≤ aigerMaxM := hMBd
  unfold aigerMaxM at hMaxM
  simp only [wcCtxMem_eq_At] at hm hQ
  sym =>
    fsteps_nogrp
    floop (pCur : BitVec 64) (j : BitVec 32) (_d0 : BitVec 32) (_d1 : BitVec 32) (_ok : Bool)
      ghost (curAnds : List (BitVec 32)) (acc : Array (UInt32 × UInt32))
      inv
        (hJ : j.toNat ≤ s.A.toNat)
        (hALen : curAnds.length = 2 * s.A.toNat)
        (hAcc : acc.size = j.toNat)
        (hPref : ∀ k < j.toNat,
          curAnds[2 * k]? = some (acc.getD k (0, 0)).1.toBitVec ∧
          curAnds[2 * k + 1]? = some (acc.getD k (0, 0)).2.toBitVec)
        (hParse : parseAigAndsAux aigBs s.I.toNat s.L.toNat s.A.toNat 0 s.aig_pos.toNat #[] =
          parseAigAndsAux aigBs s.I.toNat s.L.toNat s.A.toNat j.toNat pCur.toNat acc)
      mem (Eq ((toWcCtx s).At cx) ⋆ bytesMem s.aig_ptr aigBs ⋆
        array (t := i32) s.ands curAnds ⋆ R)
      decreasing (s.A.toNat - j.toNat)
    · fsteps_nogrp
      ftactic =>
        exact ⟨(ands0, #[]), Nat.zero_le _, hA0, rfl,
          fun _ hk => absurd hk (Nat.not_lt_zero _), rfl, hm⟩
    · fsteps_nogrp
      · ftactic =>
          let RL : Mem 64 → Prop := Eq ((toWcCtx s).At cx) ⋆ array (t := i32) s.ands curAnds ⋆ R
          have hmB : (bytesMem s.aig_ptr aigBs ⋆ RL) _ :=
            la_sep_of_eq hm (by dsimp only [RL]; ac_rfl)
          have hFailL : Q (false, ()) _ :=
            hQ false s curAnds _ hALen (fun h => by cases h) (fun _ => rfl) hm
          apply wp_call_of_spec; apply hPvar; dsimp only [vals, Arg.val]
          refine ⟨aigBs, RL, hLenLe, hNw, hmB, fun ok0 p1 d0 hV0T hV0F => ?_⟩
          cases ok0
        · fsteps_nogrp; ftactic => exact hFailL
        ftactic =>
          have hV0 : parseVarint aigBs pCur.toNat = some (UInt32.ofBitVec d0, p1.toNat) := by
            simpa [hTake] using hV0T rfl
          clear hV0T hV0F
        fsteps_nogrp
        · ftactic => exact hFailL
        · ftactic => exact hFailL
        · ftactic =>
            apply wp_call_of_spec; apply hPvar; dsimp only [vals, Arg.val]
            refine ⟨aigBs, RL, hLenLe, hNw, hmB, fun ok1 p2 d1 hV1T hV1F => ?_⟩
            cases ok1
          · fsteps_nogrp; ftactic => exact hFailL
          ftactic =>
            have hV1 : parseVarint aigBs p1.toNat = some (UInt32.ofBitVec d1, p2.toNat) := by
              simpa [hTake] using hV1T rfl
            clear hV1T hV1F
          fsteps_nogrp
          · ftactic => exact hFailL
          · ftactic =>
              have hJLt : j.toNat < s.A.toNat := ‹j.toNat < s.A.toNat›
              have hJAdd : (j + 1).toNat = j.toNat + 1 := bv32_add1_lt hJLt
              have hBound : s.I.toNat + s.L.toNat + 1 + j.toNat ≤ 67108862 :=
                ands_bound hMaxM hMSum hJLt
              have hLhsNat : (2#32 * (s.I + s.L + 1#32 + j)).toNat =
                  2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) := bv32_ands_lhs_toNat hBound
              have hd0Ne : UInt32.ofBitVec d0 ≠ 0 :=
                fun h => ‹¬ d0 = 0› (congrArg UInt32.toBitVec h)
              have hd0Le :
                  (UInt32.ofBitVec d0).toNat ≤ 2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) := by
                change d0.toNat ≤ 2 * (s.I.toNat + s.L.toNat + 1 + j.toNat)
                have hNot :
                    ¬ BitVec.toNat (2#32) *
                        ((s.I.toNat + s.L.toNat + BitVec.toNat (1#32) + j.toNat) % 2 ^ 32) %
                        2 ^ 32 < d0.toNat := ‹_›
                have hEq :
                    BitVec.toNat (2#32) *
                        ((s.I.toNat + s.L.toNat + BitVec.toNat (1#32) + j.toNat) % 2 ^ 32) %
                        2 ^ 32 = 2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) := ands_d0_mod hBound
                rw [hEq] at hNot; exact Nat.le_of_not_lt hNot
              have hr0Nat : (2#32 * (s.I + s.L + 1#32 + j) - d0).toNat =
                  2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) - d0.toNat := by
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hLhsNat]; exact hd0Le)),
                  hLhsNat]
              have hd1Le : (UInt32.ofBitVec d1).toNat ≤
                  2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) - d0.toNat := by
                change d1.toNat ≤ 2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) - d0.toNat
                have hNot :
                    ¬ (2 ^ 32 - d0.toNat +
                        BitVec.toNat (2#32) *
                          ((s.I.toNat + s.L.toNat + BitVec.toNat (1#32) + j.toNat) % 2 ^ 32)) %
                        2 ^ 32 < d1.toNat := ‹_›
                have hEq :
                    (2 ^ 32 - d0.toNat +
                        BitVec.toNat (2#32) *
                          ((s.I.toNat + s.L.toNat + BitVec.toNat (1#32) + j.toNat) % 2 ^ 32)) %
                        2 ^ 32 = 2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) - d0.toNat :=
                  ands_d1_mod hBound hd0Le
                rw [hEq] at hNot; exact Nat.le_of_not_lt hNot
              have hr1Nat : (2#32 * (s.I + s.L + 1#32 + j) - d0 - d1).toNat =
                  2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) - d0.toNat - d1.toNat := by
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hr0Nat]; exact hd1Le)),
                  hr0Nat]
              have hPNext : parseAigAndsAux aigBs s.I.toNat s.L.toNat s.A.toNat 0 s.aig_pos.toNat
                    #[] =
                  parseAigAndsAux aigBs s.I.toNat s.L.toNat s.A.toNat (j.toNat + 1) p2.toNat
                    (acc.push (UInt32.ofNat (2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) -
                        d0.toNat - d1.toNat),
                      UInt32.ofNat (2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) - d0.toNat))) := by
                rw [hParse]
                exact parseAigAndsAux_step hJLt hV0 hd0Ne hd0Le hV1 hd1Le
              have h2jLt : 2 * j.toNat + 1 < 2 ^ 32 :=
                ands_2j1_lt (Nat.le_trans (Nat.le_add_left _ _) hBound)
              have h2j : (2#32 * j).toNat = 2 * j.toNat :=
                bv32_two_mul_lt (Nat.lt_trans (Nat.lt_succ_self _) h2jLt)
              have h2j1 : (2#32 * j + 1#32).toNat = 2 * j.toNat + 1 := bv32_two_mul_add1_lt h2jLt
              let r0bv := 2#32 * (s.I + s.L + 1#32 + j) - d0
              let r1bv := r0bv - d1
              have hr0Lt : 2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) - d0.toNat < 2 ^ 32 :=
                ands_r0_lt hBound
              have hr0Eq : r0bv =
                  (UInt32.ofNat (2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) - d0.toNat)).toBitVec :=
                fd19_u32_ofNat_bv_eq r0bv _ hr0Lt hr0Nat
              have hr1Eq : r1bv =
                  (UInt32.ofNat (2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) - d0.toNat -
                    d1.toNat)).toBitVec :=
                fd19_u32_ofNat_bv_eq r1bv _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hr0Lt) hr1Nat
              refine ⟨((curAnds.set (2 * j.toNat) r1bv).set (2 * j.toNat + 1) r0bv,
                acc.push (UInt32.ofNat (2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) -
                    d0.toNat - d1.toNat),
                  UInt32.ofNat (2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) - d0.toNat))),
                ⟨by rw [hJAdd]; exact Nat.succ_le_of_lt hJLt,
                 by simp [hALen],
                 by rw [hJAdd]; simp [hAcc],
                 fun k hk => by
                   rw [hJAdd] at hk
                   exact wcAnds_pref_step hALen hJLt hAcc hr1Eq hr0Eq hPref k hk,
                 by rw [hJAdd]; exact hPNext,
                 by rw [← h2j1, ← h2j]; framecalc⟩,
                by rw [hJAdd]; exact Nat.sub_succ_lt_self s.A.toNat j.toNat hJLt⟩
      · ftactic =>
          have hJEq : j.toNat = s.A.toNat :=
            Nat.le_antisymm hJ (Nat.le_of_not_lt ‹¬ j.toNat < s.A.toNat›)
          have hEnd : parseAigAndsAux aigBs s.I.toNat s.L.toNat s.A.toNat 0 s.aig_pos.toNat #[] =
              some (acc, pCur.toNat) := by
            rw [hParse]; unfold parseAigAndsAux; simp [hJEq]
          have hArr := list_eq_wcAndsFlat_of_prefix hALen (hAcc.trans hJEq)
            (by simpa [hJEq] using hPref)
          apply hQ true { s with aig_pos := pCur } curAnds _ hALen
            (fun _ => ⟨acc, pCur.toNat, hEnd, by simp [BitVec.ofNat_toNat], rfl, hArr⟩)
            (fun h => by cases h)
          have hCtx : toWcCtx { s with aig_pos := pCur } = (toWcCtx s).set_aig_pos pCur := rfl
          rw [hCtx]; exact la_sep_of_eq ‹_› (by ac_rfl)

/-! ## 6. `wc_load_aiger_wp` -/

private def wcArenaUntouched (s : WcCtxState) (val0 st0 : List UInt8) : Mem 64 → Prop :=
  region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat))
    (align8Nat (4 * s.L.toNat) - 4 * s.L.toNat) ⋆
  region (s.lrst + BitVec.ofNat 64 s.L.toNat) (align8Nat s.L.toNat - s.L.toNat) ⋆
  region (s.bad + BitVec.ofNat 64 (4 * s.n_bad.toNat))
    (align8Nat (4 * s.n_bad.toNat) - 4 * s.n_bad.toNat) ⋆
  region (s.cons + BitVec.ofNat 64 (4 * s.C.toNat))
    (align8Nat (4 * s.C.toNat) - 4 * s.C.toNat) ⋆
  bytesMem s.val val0 ⋆
  region (s.val + BitVec.ofNat 64 (s.M.toNat + 1))
    (align8Nat (s.M.toNat + 1) - (s.M.toNat + 1)) ⋆
  bytesMem s.state st0 ⋆
  region (s.state + BitVec.ofNat 64 s.L.toNat) (align8Nat s.L.toNat - s.L.toNat) ⋆
  region (s.work_ptr + BitVec.ofNat 64 (wcNeedBytes s))
    (s.work_cap.toNat - wcNeedBytes s)

private theorem wcArenaMem_unpack {s : WcCtxState} {lnxt bad cons ands : List (BitVec 32)}
    {lrst val0 st0 : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (wcArenaMem s lnxt lrst bad cons ands val0 st0 ⋆ R) m) :
    (wcCtxMem s.work_ptr s ⋆ array (t := i32) s.lnxt lnxt ⋆ bytesMem s.lrst lrst ⋆
      array (t := i32) s.bad bad ⋆ array (t := i32) s.cons cons ⋆
      array (t := i32) s.ands ands ⋆ wcArenaUntouched s val0 st0 ⋆ R) m := by
  unfold wcArenaMem at hm
  unfold wcArenaUntouched
  dsimp only at hm ⊢
  exact la_sep_of_eq hm (by ac_rfl)

private theorem wcArenaMem_pack {s s' : WcCtxState} {p : BitVec 64} {aigBs : List UInt8}
    {lnxt bad cons ands : List (BitVec 32)} {lrst val0 st0 : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : s' = { s with aig_pos := p })
    (hm : (wcCtxMem s.work_ptr s' ⋆ array (t := i32) s.lnxt lnxt ⋆ bytesMem s.lrst lrst ⋆
      array (t := i32) s.bad bad ⋆ array (t := i32) s.cons cons ⋆
      array (t := i32) s.ands ands ⋆ wcArenaUntouched s val0 st0 ⋆
      bytesMem s.aig_ptr aigBs ⋆ R) m) :
    (wcArenaMem s' lnxt lrst bad cons ands val0 st0 ⋆ bytesMem s.aig_ptr aigBs ⋆ R) m := by
  subst hs
  unfold wcArenaMem
  unfold wcArenaUntouched at hm
  dsimp only [wcNeedBytes] at hm ⊢
  exact la_sep_of_eq hm (by ac_rfl)

/-- FrameCalc V2 WP soundness for `wc_load_aiger`. -/
public theorem wc_load_aiger_wp (Γ : Env)
    (hLat : Γ.Has "wc_load_latches" wcLoadLatchesSpec)
    (hLits : Γ.Has "wc_load_lits" wcLoadLitsSpec)
    (hSkipLits : Γ.Has "fd19_skip_lits" fd19SkipLitsSpec)
    (hSkipJf : Γ.Has "wc_skip_jf" wcSkipJfSpec)
    (hAnds : Γ.Has "wc_load_ands" wcLoadAndsSpec) :
    ∀ xs m Q X, wcLoadAigerSpec xs m Q X → Func.wp Γ wc_load_aiger_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X
    ⟨s, hdr, aigBs, lnxt0, lrst0, bad0, cons0, ands0, val0, st0, R,
      hCx, hLen, hNw, hHdr, hMatch, hLn0, hLr0, hBad0, hCons0, hAnds0, hVal0, hSt0, hm, hQ⟩
  subst hCx
  rcases hMatch with ⟨hM, hI, hL, hO, hA, hB, hC, hJ, hF, hNb, hMaxM, hSumM⟩
  have hTake : aigBs.take s.aig_len.toNat = aigBs := by rw [hLen]; exact List.take_length
  have hLenLe : s.aig_len.toNat ≤ aigBs.length := Nat.le_of_eq hLen
  have hMaxM' : s.M.toNat ≤ wcAigerMaxMNat := by rw [hM]; exact hMaxM
  have hMaxMFd : s.M.toNat ≤ fdAigerMaxMNat := hMaxM'
  have hSumM' : s.M.toNat = s.I.toNat + s.L.toNat + s.A.toNat := by
    rw [hM, hI, hL, hA]; exact hSumM
  have hmU := wcArenaMem_unpack (m := m) (R := bytesMem s.aig_ptr aigBs ⋆ R)
    (la_sep_of_eq hm (by ac_rfl))
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hLat; dsimp only [vals, Arg.val]
      refine ⟨s, aigBs, lnxt0, lrst0,
        array (t := i32) s.bad bad0 ⋆ array (t := i32) s.cons cons0 ⋆
          array (t := i32) s.ands ands0 ⋆ wcArenaUntouched s val0 st0 ⋆ R,
        hLen, hNw, hMaxM', hSumM', hLn0, hLr0, la_sep_of_eq hmU (by ac_rfl),
        fun ok1 s1 lnxt1 lrst1 m1 hLn1 hLr1 hLatT hLatF hm1 => ?_⟩
      cases ok1
    · fsteps_nogrp
      ftactic =>
        have hs1Eq := hLatF rfl
        have hs1S : s1 = { s with aig_pos := s.aig_pos } := hs1Eq
        refine hQ false s1 lnxt1 lrst1 bad0 cons0 ands0 m1 hLn1 hLr1 hBad0 hCons0 hAnds0
          ⟨s.aig_pos, hs1S⟩ (fun h => by cases h)
          (wcArenaMem_pack hs1S (la_sep_of_eq hm1 (by ac_rfl)))
    ftactic =>
      obtain ⟨lnArr, lrArr, p2, hLatP, hs1Eq, hs1Pos, hLn1Eq, hLr1Eq⟩ := hLatT rfl
      clear hLatT hLatF
    fsteps_nogrp
    tactic =>
      refine wp_join_group (ts := [])
        (fun () mB =>
          ∃ (s' : WcCtxState) (bad1 : List (BitVec 32)) (outsArr badArr : Array UInt32)
            (p3 p4 : Nat),
            bad1.length = s.n_bad.toNat ∧
            s' = { s with aig_pos := BitVec.ofNat 64 p4 } ∧
            s'.aig_pos.toNat = p4 ∧
            parseAigOutsAux aigBs hdr.M hdr.O p2 #[] = some (outsArr, p3) ∧
            parseLitSecAux aigBs hdr.M hdr.B p3 #[] = some (badArr, p4) ∧
            bad1 = wcU32List (if badArr.size = 0 then outsArr else badArr) ∧
            (wcCtxMem s.work_ptr s' ⋆ array (t := i32) s.lnxt lnxt1 ⋆
              bytesMem s.lrst lrst1 ⋆ array (t := i32) s.bad bad1 ⋆
              array (t := i32) s.cons cons0 ⋆ array (t := i32) s.ands ands0 ⋆
              wcArenaUntouched s val0 st0 ⋆ bytesMem s.aig_ptr aigBs ⋆ R) mB)
        ?_ ?_
      · rintro _ ⟨⟩ mB ⟨s', bad1, outsArr, badArr, p3, p4, hBad1, hSEq, hSPos, hOutP, hBadP,
          hBad1Eq, hmB⟩
        subst hSEq
        rw [wcCtxMem_eq_At] at hmB
        sym =>
          fsteps_nogrp
          ftactic =>
            rw [← wcCtxMem_eq_At] at hmB
            apply wp_call_of_spec; apply hLits; dsimp only [vals, Arg.val]
            refine ⟨{ s with aig_pos := BitVec.ofNat 64 p4 }, aigBs, cons0,
              array (t := i32) s.lnxt lnxt1 ⋆ bytesMem s.lrst lrst1 ⋆
                array (t := i32) s.bad bad1 ⋆ array (t := i32) s.ands ands0 ⋆
                wcArenaUntouched s val0 st0 ⋆ R,
              hLen, hNw, hMaxM', hCons0, la_sep_of_eq hmB (by ac_rfl),
              fun ok3 s3 cons1 m3 hCons1 hConsT hConsF hm3 => ?_⟩
            cases ok3
          · fsteps_nogrp
            ftactic =>
              have hs3Eq := hConsF rfl
              have hs3S : s3 = { s with aig_pos := BitVec.ofNat 64 p4 } := hs3Eq
              refine hQ false s3 lnxt1 lrst1 bad1 cons1 ands0 m3 hLn1 hLr1 hBad1
                hCons1 hAnds0 ⟨BitVec.ofNat 64 p4, hs3S⟩ (fun h => by cases h)
                (wcArenaMem_pack hs3S (la_sep_of_eq hm3 (by ac_rfl)))
          ftactic =>
            obtain ⟨consArr, p5, hConsP, hs3Eq, hs3Pos, hCons1Eq⟩ := hConsT rfl
            clear hConsT hConsF
          fsteps_nogrp
          ftactic =>
            have hs3Len : s3.aig_len.toNat = aigBs.length := by rw [hs3Eq]; exact hLen
            have hs3Nw : s3.aig_ptr.toNat + s3.aig_len.toNat < 2 ^ 64 := by rw [hs3Eq]; exact hNw
            have hs3M : s3.M.toNat ≤ wcAigerMaxMNat := by rw [hs3Eq]; exact hMaxM'
            have hs3Ap : s3.aig_ptr = s.aig_ptr := by rw [hs3Eq]
            apply wp_call_of_spec; apply hSkipJf; dsimp only [vals, Arg.val]
            refine ⟨s3, aigBs,
              array (t := i32) s.cons cons1 ⋆ array (t := i32) s.lnxt lnxt1 ⋆
                bytesMem s.lrst lrst1 ⋆ array (t := i32) s.bad bad1 ⋆
                array (t := i32) s.ands ands0 ⋆ wcArenaUntouched s val0 st0 ⋆ R,
              hs3Len, hs3Nw, hs3M, by rw [hs3Ap]; exact la_sep_of_eq hm3 (by ac_rfl),
              fun ok4 s4 m4 hJfT hJfF hm4 => ?_⟩
            cases ok4
          · fsteps_nogrp
            ftactic =>
              have hs4Eq := hJfF rfl
              have hs4S : s4 = { s with aig_pos := s3.aig_pos } := by rw [hs4Eq, hs3Eq]
              rw [hs3Ap] at hm4
              refine hQ false s4 lnxt1 lrst1 bad1 cons1 ands0 m4 hLn1 hLr1 hBad1
                hCons1 hAnds0 ⟨s3.aig_pos, hs4S⟩ (fun h => by cases h)
                (wcArenaMem_pack hs4S (la_sep_of_eq hm4 (by ac_rfl)))
          ftactic =>
            obtain ⟨jSizes, justice, fair, p6, p7, p8, hJSz, hJLits, hFair, hs4Eq, hs4Pos⟩ :=
              hJfT rfl
            clear hJfT hJfF
          fsteps_nogrp
          ftactic =>
            have hs4Len : s4.aig_len.toNat = aigBs.length := by rw [hs4Eq, hs3Eq]; exact hLen
            have hs4Nw : s4.aig_ptr.toNat + s4.aig_len.toNat < 2 ^ 64 := by
              rw [hs4Eq, hs3Eq]; exact hNw
            have hs4M : s4.M.toNat ≤ wcAigerMaxMNat := by rw [hs4Eq, hs3Eq]; exact hMaxM'
            have hs4Sum : s4.M.toNat = s4.I.toNat + s4.L.toNat + s4.A.toNat := by
              rw [hs4Eq, hs3Eq]; exact hSumM'
            have hs4A : ands0.length = 2 * s4.A.toNat := by rw [hs4Eq, hs3Eq]; exact hAnds0
            have hs4Ap : s4.aig_ptr = s.aig_ptr := by rw [hs4Eq, hs3Eq]
            have hs4Ands : s4.ands = s.ands := by rw [hs4Eq, hs3Eq]
            rw [hs3Ap] at hm4
            apply wp_call_of_spec; apply hAnds; dsimp only [vals, Arg.val]
            refine ⟨s4, aigBs, ands0,
              array (t := i32) s.cons cons1 ⋆ array (t := i32) s.lnxt lnxt1 ⋆
                bytesMem s.lrst lrst1 ⋆ array (t := i32) s.bad bad1 ⋆
                wcArenaUntouched s val0 st0 ⋆ R,
              hs4Len, hs4Nw, hs4M, hs4Sum, hs4A,
              by rw [hs4Ap, hs4Ands]; exact la_sep_of_eq hm4 (by ac_rfl),
              fun ok5 s5 ands1 m5 hAnds1 hAndsT hAndsF hm5 => ?_⟩
            cases ok5
          · fsteps_nogrp
            ftactic =>
              have hs5Eq := hAndsF rfl
              have hs5S : s5 = { s with aig_pos := s4.aig_pos } := by rw [hs5Eq, hs4Eq, hs3Eq]
              rw [hs4Ap, hs4Ands] at hm5
              refine hQ false s5 lnxt1 lrst1 bad1 cons1 ands1 m5 hLn1 hLr1 hBad1
                hCons1 (by rw [hs4Eq, hs3Eq] at hAnds1; exact hAnds1)
                ⟨s4.aig_pos, hs5S⟩ (fun h => by cases h)
                (wcArenaMem_pack hs5S (la_sep_of_eq hm5 (by ac_rfl)))
          fsteps_nogrp
          ftactic =>
            obtain ⟨andsArr, p9, hAndsP, hs5Eq, hs5Pos, hAnds1Eq⟩ := hAndsT rfl
            have hs5S : s5 = { s with aig_pos := BitVec.ofNat 64 p9 } := by rw [hs5Eq, hs4Eq, hs3Eq]
            have hLatP' :
                parseLatchesAux aigBs hdr.I hdr.M hdr.L 0 s.aig_pos.toNat #[] #[] =
                  some (lnArr, lrArr, p2) := by rw [← hI, ← hM, ← hL]; exact hLatP
            have hConsP' : parseLitSecAux aigBs hdr.M hdr.C p4 #[] = some (consArr, p5) := by
              rw [← hM, ← hC, ← hSPos]; exact hConsP
            have hJSz' : parseJusticeSizesAux aigBs hdr.J p5 #[] = some (jSizes, p6) := by
              have hs3J : s3.J = s.J := by rw [hs3Eq]
              rw [← hJ, ← hs3J, ← hs3Pos]; exact hJSz
            have hJLits' : parseJusticeLitsAux aigBs hdr.M jSizes 0 p6 #[] =
                some (justice, p7) := by
              have hs3M : s3.M = s.M := by rw [hs3Eq]
              rw [← hM, ← hs3M]; exact hJLits
            have hFair' : parseLitSecAux aigBs hdr.M hdr.F p7 #[] = some (fair, p8) := by
              have hs3M : s3.M = s.M := by rw [hs3Eq]
              have hs3F : s3.F = s.F := by rw [hs3Eq]
              rw [← hM, ← hF, ← hs3M, ← hs3F]; exact hFair
            have hAndsP' : parseAigAndsAux aigBs hdr.I hdr.L hdr.A 0 p8 #[] =
                some (andsArr, p9) := by
              have hs4I : s4.I = s.I := by rw [hs4Eq, hs3Eq]
              have hs4L : s4.L = s.L := by rw [hs4Eq, hs3Eq]
              have hs4A' : s4.A = s.A := by rw [hs4Eq, hs3Eq]
              rw [← hI, ← hL, ← hA, ← hs4I, ← hs4L, ← hs4A', ← hs4Pos]; exact hAndsP
            have hFull := parseAiger19_of_all_stages hHdr hLatP' hOutP hBadP hConsP'
              hJSz' hJLits' hFair' hAndsP'
            have hBadSz : (if badArr.size = 0 then outsArr else badArr).size = s.n_bad.toNat := by
              have hOb := parseLitSecAux_size hdr.O p2 #[] outsArr p3 hOutP
              have hBb := parseLitSecAux_size hdr.B p3 #[] badArr p4 hBadP
              simp only [Array.size_empty, Nat.zero_add] at hOb hBb
              rw [hNb, hBb]; split
              · exact hOb
              · exact hBb
            have hConsSz : consArr.size = s.C.toNat := by
              have := parseLitSecAux_size hdr.C p4 #[] consArr p5 hConsP'
              simp only [Array.size_empty, Nat.zero_add] at this
              rw [hC]; exact this
            rw [hs4Ap, hs4Ands] at hm5
            refine hQ true s5 lnxt1 lrst1 bad1 cons1 ands1 m5 hLn1 hLr1 hBad1
              hCons1 (by rw [hs4Eq, hs3Eq] at hAnds1; exact hAnds1)
              ⟨BitVec.ofNat 64 p9, hs5S⟩
              (fun _ => ⟨_, hFull, hI.symm, hL.symm, hO.symm, hA.symm,
                by change hdr.I + hdr.L + hdr.A = s.M.toNat; rw [hM]; exact hSumM.symm,
                hBadSz, hConsSz, hLn1Eq, hLr1Eq, hBad1Eq, hCons1Eq, hAnds1Eq⟩)
              (wcArenaMem_pack hs5S (la_sep_of_eq hm5 (by ac_rfl)))
      · intro J hJ
        subst hs1Eq
        have hMaxLit1 : (2#32 * s.M + 1#32).toNat = 2 * s.M.toNat + 1 :=
          bv32_maxLit_toNat hMaxM'
        rw [wcCtxMem_eq_At] at hm1
        sym =>
          fsteps_nogrp
          · ftactic =>
              rw [← wcCtxMem_eq_At] at hm1
              have hB0 : hdr.B = 0 := by rw [← hB, ‹s.B = 0›]; rfl
              have hBadO : bad0.length = s.O.toNat := by
                rw [hBad0, hNb, hB0]; simp only [↓reduceIte]; exact hO.symm
              apply wp_call_of_spec; apply hLits; dsimp only [vals, Arg.val]
              refine ⟨{ s with aig_pos := BitVec.ofNat 64 p2 }, aigBs, bad0,
                array (t := i32) s.lnxt lnxt1 ⋆ bytesMem s.lrst lrst1 ⋆
                  array (t := i32) s.cons cons0 ⋆ array (t := i32) s.ands ands0 ⋆
                  wcArenaUntouched s val0 st0 ⋆ R,
                hLen, hNw, hMaxM', hBadO, la_sep_of_eq hm1 (by ac_rfl),
                fun okB sB bad1 mB hBad1 hBadT hBadF hmB => ?_⟩
              cases okB
            · fsteps_nogrp
              ftactic =>
                have hsBEq := hBadF rfl
                have hBad1' : bad1.length = s.n_bad.toNat := by
                  rw [hNb, hB0]; simp only [↓reduceIte]; rw [← hO]; exact hBad1
                have hsBS : sB = { s with aig_pos := BitVec.ofNat 64 p2 } := hsBEq
                refine hQ false sB lnxt1 lrst1 bad1 cons0 ands0 mB hLn1 hLr1 hBad1' hCons0
                  hAnds0 ⟨BitVec.ofNat 64 p2, hsBS⟩ (fun h => by cases h)
                  (wcArenaMem_pack hsBS (la_sep_of_eq hmB (by ac_rfl)))
            fsteps_nogrp
            ftactic =>
              obtain ⟨outsArr, p3, hOutP, hsBEq, hsBPos, hBad1Eq⟩ := hBadT rfl
              have hOutP' : parseAigOutsAux aigBs hdr.M hdr.O p2 #[] = some (outsArr, p3) := by
                rw [← hM, ← hO, ← hs1Pos]; exact hOutP
              have hBadP' : parseLitSecAux aigBs hdr.M hdr.B p3 #[] = some (#[], p3) := by
                rw [hB0]; rfl
              have hBad1' : bad1.length = s.n_bad.toNat := by
                rw [hNb, hB0]; simp only [↓reduceIte]; rw [← hO]; exact hBad1
              refine ⟨sB, bad1, outsArr, #[], p3, p3, hBad1',
                hsBEq, hsBPos, hOutP', hBadP', by simpa using hBad1Eq,
                la_sep_of_eq hmB (by ac_rfl)⟩
          · ftactic =>
              apply wp_call_of_spec; apply hSkipLits; dsimp only [vals, Arg.val]
              refine ⟨aigBs, s.M.toNat,
                Eq ((toWcCtx { s with aig_pos := BitVec.ofNat 64 p2 }).At s.work_ptr) ⋆
                  array (t := i32) s.lnxt lnxt1 ⋆ bytesMem s.lrst lrst1 ⋆
                  array (t := i32) s.bad bad0 ⋆ array (t := i32) s.cons cons0 ⋆
                  array (t := i32) s.ands ands0 ⋆ wcArenaUntouched s val0 st0 ⋆ R,
                hLenLe, hNw, hMaxMFd, hMaxLit1, la_sep_of_eq hm1 (by ac_rfl),
                fun okO p3 mO hOutT hmO => ?_⟩
              cases okO
            · fsteps_nogrp
              ftactic =>
                rw [← wcCtxMem_eq_At] at hmO
                refine hQ false { s with aig_pos := BitVec.ofNat 64 p2 } lnxt1 lrst1 bad0 cons0
                  ands0 mO hLn1 hLr1 hBad0 hCons0 hAnds0
                  ⟨BitVec.ofNat 64 p2, rfl⟩ (fun h => by cases h)
                  (wcArenaMem_pack rfl (la_sep_of_eq hmO (by ac_rfl)))
            ftactic => obtain ⟨outsArr, hOutP⟩ := hOutT rfl; clear hOutT
            fsteps_nogrp
            ftactic =>
              rename_i hmStore
              have hs1p : toWcCtx { s with aig_pos := p3 } =
                  (toWcCtx { s with aig_pos := BitVec.ofNat 64 p2 }).set_aig_pos p3 := rfl
              rw [← hs1p, ← wcCtxMem_eq_At] at hmStore
              have hBNe0 : hdr.B ≠ 0 := by
                intro hz; apply ‹¬ s.B = 0›
                apply BitVec.eq_of_toNat_eq; rw [hB]; exact hz
              have hBadB : bad0.length = s.B.toNat := by
                rw [hBad0, hNb]; simp only [hBNe0, ↓reduceIte]; exact hB.symm
              apply wp_call_of_spec; apply hLits; dsimp only [vals, Arg.val]
              refine ⟨{ s with aig_pos := p3 }, aigBs, bad0,
                array (t := i32) s.lnxt lnxt1 ⋆ bytesMem s.lrst lrst1 ⋆
                  array (t := i32) s.cons cons0 ⋆ array (t := i32) s.ands ands0 ⋆
                  wcArenaUntouched s val0 st0 ⋆ R,
                hLen, hNw, hMaxM', hBadB, la_sep_of_eq hmStore (by ac_rfl),
                fun okB sB bad1 mB hBad1 hBadT hBadF hmB => ?_⟩
              cases okB
            · fsteps_nogrp
              ftactic =>
                have hsBEq := hBadF rfl
                have hBad1' : bad1.length = s.n_bad.toNat := by
                  rw [hNb]; simp only [hBNe0, ↓reduceIte]; rw [← hB]; exact hBad1
                have hsBS : sB = { s with aig_pos := p3 } := hsBEq
                refine hQ false sB lnxt1 lrst1 bad1 cons0 ands0 mB hLn1 hLr1 hBad1' hCons0
                  hAnds0 ⟨p3, hsBS⟩ (fun h => by cases h)
                  (wcArenaMem_pack hsBS (la_sep_of_eq hmB (by ac_rfl)))
            fsteps_nogrp
            ftactic =>
              obtain ⟨badArr, p4, hBadP, hsBEq, hsBPos, hBad1Eq⟩ := hBadT rfl
              rw [hTake] at hOutP
              have hO64 : (BitVec.setWidth 64 s.O).toNat = hdr.O :=
                (bv32_setWidth64_toNat s.O).trans hO
              rw [hO64, hs1Pos] at hOutP
              have hBadP' : parseLitSecAux aigBs hdr.M hdr.B p3.toNat #[] =
                  some (badArr, p4) := by
                rw [← hM, ← hB]; exact hBadP
              have hBadSz : badArr.size = hdr.B := by
                have h0 := parseLitSecAux_size hdr.B p3.toNat #[] badArr p4 hBadP'
                simpa using h0
              have hBad1' : bad1.length = s.n_bad.toNat := by
                rw [hNb]; simp only [hBNe0, ↓reduceIte]; rw [← hB]; exact hBad1
              have hBadEq :
                  bad1 = wcU32List (if badArr.size = 0 then outsArr else badArr) := by
                rw [hBadSz]; simp only [hBNe0, ↓reduceIte]; exact hBad1Eq
              refine ⟨sB, bad1, outsArr, badArr, p3.toNat, p4, hBad1',
                hsBEq, hsBPos, by rw [← hM]; exact hOutP, hBadP', hBadEq,
                la_sep_of_eq hmB (by ac_rfl)⟩

end LeanQbe.T.Examples.Cec.Witness.Proofs
