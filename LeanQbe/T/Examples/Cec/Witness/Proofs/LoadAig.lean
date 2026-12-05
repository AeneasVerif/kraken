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
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proofs for AIGER Loading (`Cec/Witness/Proofs/LoadAig.lean`)

Proves `wc_load_latches_wp`, `wc_load_lits_wp`, `wc_skip_jf_wp`, `wc_load_ands_wp`, and
`wc_load_aiger_wp` (`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Witness.Proofs

open LeanQbe.T
open LeanQbe.T.ProofKit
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

/-! ## 1. Pure Helpers for Latch, Literal, and AND Section Loading -/

private theorem bv32_u8_eq_of_zext {b : UInt8} {k : Nat} (hk : k < 256)
    (h : BitVec.setWidth 32 b.toBitVec = BitVec.ofNat 32 k) : b = UInt8.ofNat k :=
  fd19_u8_eq_of_zext_nat hk h

private theorem bv64_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem list_eq_wcU32List_of_prefix {xs : List (BitVec 32)} {acc : Array UInt32} {n : Nat}
    (hLen : xs.length = n) (hAcc : acc.size = n)
    (hPref : ∀ k < n, xs[k]? = some (acc.getD k 0).toBitVec) :
    xs = wcU32List acc := by
  apply List.ext_getElem
  · simp [wcU32List, hLen, hAcc]
  · intro i h1 h2
    have hi : i < n := by omega
    have hP := hPref i hi
    rw [List.getElem?_eq_getElem h1, Option.some.injEq] at hP
    have hD : acc.getD i 0 = acc[i]'(by omega) := by simp [Array.getD, show i < acc.size by omega]
    rw [hD] at hP
    simpa [wcU32List, Array.getElem_toList] using hP

private theorem list_eq_wcRstBytes_of_prefix {xs : List UInt8} {acc : Array LatchReset} {n : Nat}
    (hLen : xs.length = n) (hAcc : acc.size = n)
    (hPref : ∀ k < n, xs[k]? = some (wcRstByte (acc.getD k .undef))) :
    xs = wcRstBytes acc := by
  apply List.ext_getElem
  · simp [wcRstBytes, hLen, hAcc]
  · intro i h1 h2
    have hi : i < n := by omega
    have hP := hPref i hi
    rw [List.getElem?_eq_getElem h1, Option.some.injEq] at hP
    have hD : acc.getD i .undef = acc[i]'(by omega) := by
      simp [Array.getD, show i < acc.size by omega]
    rw [hD] at hP
    simpa [wcRstBytes, Array.getElem_toList] using hP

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
    have hi : i < 2 * n := by omega
    by_cases hEv : i % 2 = 0
    · have hk : i / 2 < acc.size := by omega
      have heq : i = 2 * (i / 2) := by omega
      have hG := wcAndsFlat_get_even (ands := acc) hk
      have hP := (hPref (i / 2) (by omega)).1
      have hD : acc.getD (i / 2) (0, 0) = acc[i / 2] := by simp [Array.getD, hk]
      rw [hD] at hP
      have hX : xs[i]'h1 = xs[2 * (i / 2)]'(by omega) := by congr 1
      have hW : (wcAndsFlat acc)[i]'h2 = (wcAndsFlat acc)[2 * (i / 2)]'(by
        rw [wcAndsFlat_length]; omega) := by congr 1
      rw [hX, hW, hG]
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hP
      exact hP
    · have hk : i / 2 < acc.size := by omega
      have heq : i = 2 * (i / 2) + 1 := by omega
      have hG := wcAndsFlat_get_odd (ands := acc) hk
      have hP := (hPref (i / 2) (by omega)).2
      have hD : acc.getD (i / 2) (0, 0) = acc[i / 2] := by simp [Array.getD, hk]
      rw [hD] at hP
      have hX : xs[i]'h1 = xs[2 * (i / 2) + 1]'(by omega) := by congr 1
      have hW : (wcAndsFlat acc)[i]'h2 = (wcAndsFlat acc)[2 * (i / 2) + 1]'(by
        rw [wcAndsFlat_length]; omega) := by congr 1
      rw [hX, hW, hG]
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hP
      exact hP

private theorem parseLatchesAux_step_nl {bs : List UInt8} {I M total idx pos pos1 : Nat}
    {accN : Array UInt32} {accR : Array LatchReset} {nxt : UInt32}
    (hIdx : idx < total) (hDec : parseDec bs pos = some (nxt, pos1))
    (hNxt : nxt.toNat ≤ 2 * M + 1) (hp1 : pos1 < bs.length) (hCh : bs[pos1] = 10) :
    parseLatchesAux bs I M total idx pos accN accR =
      parseLatchesAux bs I M total (idx + 1) (pos1 + 1)
        (accN.push nxt) (accR.push .zero) := by
  rw [parseLatchesAux_one_step hIdx]
  unfold parseOneLatch
  have hN : ¬ 2 * M + 1 < nxt.toNat := by omega
  simp [hDec, hN, hp1, hCh]

private theorem parseLatchesAux_step_sp {bs : List UInt8}
    {I M total idx pos pos1 pos2 pos3 : Nat}
    {accN : Array UInt32} {accR : Array LatchReset} {nxt rst : UInt32} {r : LatchReset}
    (hIdx : idx < total) (hDec : parseDec bs pos = some (nxt, pos1))
    (hNxt : nxt.toNat ≤ 2 * M + 1) (hp1 : pos1 < bs.length) (hCh : bs[pos1] = 32)
    (hRst : parseDec bs (pos1 + 1) = some (rst, pos2))
    (hNl : parseCh bs pos2 10 = some pos3)
    (hLr : (if rst == 0 then some LatchReset.zero
            else if rst == 1 then some LatchReset.one
            else if rst.toNat == 2 * (I + 1 + idx) then some LatchReset.undef
            else none) = some r) :
    parseLatchesAux bs I M total idx pos accN accR =
      parseLatchesAux bs I M total (idx + 1) pos3 (accN.push nxt) (accR.push r) := by
  rw [parseLatchesAux_one_step hIdx]
  unfold parseOneLatch
  have hN : ¬ 2 * M + 1 < nxt.toNat := by omega
  have hNe10 : (bs[pos1] == 10) = false := by rw [hCh]; decide
  have hEq32 : (bs[pos1] == 32) = true := by rw [hCh]; decide
  simp only [hDec, hN, ↓reduceIte, hp1, ↓reduceDIte, hNe10, Bool.false_eq_true, hEq32, hRst, hNl]
  by_cases h0 : (rst == 0) = true
  · simp [h0] at hLr ⊢; subst hLr; rfl
  · by_cases h1 : (rst == 1) = true
    · simp [h0, h1] at hLr ⊢; subst hLr; rfl
    · by_cases h2 : (rst.toNat == 2 * (I + 1 + idx)) = true
      · simp [h0, h1, h2] at hLr ⊢; subst hLr; rfl
      · simp [h0, h1, h2] at hLr

private theorem parseLitSecAux_step_wc {bs : List UInt8} {M rem pos pos1 pos2 : Nat}
    {acc : Array UInt32} {lit : UInt32}
    (hDec : parseDec bs pos = some (lit, pos1)) (hMax : lit.toNat ≤ 2 * M + 1)
    (hCh : parseCh bs pos1 10 = some pos2) :
    parseLitSecAux bs M (rem + 1) pos acc =
      parseLitSecAux bs M rem pos2 (acc.push lit) := by
  unfold parseLitSecAux
  conv => lhs; unfold parseAigOutsAux
  have hN : ¬ 2 * M + 1 < lit.toNat := by omega
  simp [hDec, hN, hCh]

private theorem parseAigAndsAux_step_wc {bs : List UInt8} {I L total j pos pos1 pos2 : Nat}
    {acc : Array (UInt32 × UInt32)} {d0 d1 : UInt32}
    (hj : j < total)
    (hV0 : parseVarint bs pos = some (d0, pos1))
    (hd0Ne : d0 ≠ 0) (hd0Le : d0.toNat ≤ 2 * (I + L + 1 + j))
    (hV1 : parseVarint bs pos1 = some (d1, pos2))
    (hd1Le : d1.toNat ≤ 2 * (I + L + 1 + j) - d0.toNat) :
    parseAigAndsAux bs I L total j pos acc =
      parseAigAndsAux bs I L total (j + 1) pos2
        (acc.push (UInt32.ofNat (2 * (I + L + 1 + j) - d0.toNat - d1.toNat),
          UInt32.ofNat (2 * (I + L + 1 + j) - d0.toNat))) := by
  conv => lhs; unfold parseAigAndsAux
  have h0b : (d0 == 0) = false := beq_false_of_ne hd0Ne
  have h1 : ¬ 2 * (I + L + 1 + j) < d0.toNat := by omega
  have h2 : ¬ 2 * (I + L + 1 + j) - d0.toNat < d1.toNat := by omega
  simp [hj, hV0, h0b, h1, hV1, h2]

private theorem parseLitSecAux_size {bs : List UInt8} {M : Nat} :
    ∀ k pos (acc arr : Array UInt32) pEnd,
      parseLitSecAux bs M k pos acc = some (arr, pEnd) →
      arr.size = acc.size + k := by
  intro k
  induction k with
  | zero =>
    intro pos acc arr pEnd h
    unfold parseLitSecAux parseAigOutsAux at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; simp
  | succ k ih =>
    intro pos acc arr pEnd h
    unfold parseLitSecAux parseAigOutsAux at h
    rcases hd : parseDec bs pos with _ | ⟨lit, p1⟩; · simp [hd] at h
    simp only [hd] at h
    split at h
    · cases h
    · rcases hc : parseCh bs p1 10 with _ | p2; · simp [hc] at h
      simp only [hc] at h
      have hSub := ih p2 (acc.push lit) arr pEnd h
      simp only [Array.size_push] at hSub
      omega

private theorem list_getElem?_set_of_lt {α : Type} {xs : List α} {idx k : Nat} {v : α}
    (hidx : idx < xs.length) :
    (xs.set idx v)[k]? = if k = idx then some v else xs[k]? := by
  by_cases hEq : k = idx
  · subst hEq
    simp only [↓reduceIte]
    rw [List.getElem?_eq_getElem (by simp [hidx]), List.getElem_set_self]
  · simp only [hEq, ↓reduceIte]
    exact List.getElem?_set_ne (Ne.symm hEq)

private theorem array_getD_push_of_eq {α : Type} {a : Array α} {x d : α} {k : Nat}
    (hk : k = a.size) : (a.push x).getD k d = x := by
  subst hk; simp [Array.getD]

private theorem array_getD_push_of_lt {α : Type} {a : Array α} {x d : α} {k : Nat}
    (hk : k < a.size) : (a.push x).getD k d = a.getD k d := by
  simp [Array.getD, hk, show k < a.size + 1 by omega, Array.getElem_push_lt hk]

private theorem int_toBytes1_bv8 (x : BitVec 8) : Int.toBytes 1 x.toInt = [UInt8.ofBitVec x] := by
  simp only [Int.toBytes, Int.take]
  congr 1
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have hlt := x.isLt
  have heq : (x.toInt % (2 ^ 8 : Int)).toNat = x.toNat := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  rw [UInt8.toNat_toBitVec, UInt8.toNat_ofNat', heq, Nat.mod_eq_of_lt hlt]

private theorem list_take_set_drop_byte {xs : List UInt8} {idx : Nat} {x : BitVec 8}
    (hidx : idx < xs.length) :
    xs.take idx ++ Int.toBytes 1 x.toInt ++ xs.drop (idx + 1) =
      xs.set idx (UInt8.ofBitVec x) := by
  rw [int_toBytes1_bv8]
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_set] at h2
    by_cases hi1 : i < idx
    · rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega),
        List.getElem_take, List.getElem_set_ne (by omega)]
    · by_cases hi2 : i = idx
      · subst hi2
        rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        simp [show i ≤ xs.length by omega]
      · rw [List.getElem_append_right (by simp; omega),
          List.getElem_drop, List.getElem_set_ne (by omega)]
        congr 1; simp; omega

/-! ## 2. `wc_load_latches_wp` -/

/-- FrameCalc V2 WP soundness for `wc_load_latches`. -/
public theorem wc_load_latches_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, wcLoadLatchesSpec xs m Q X → Func.wp Γ wc_load_latches_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, aigBs, lnxt0, lrst0, R, hLen, hNw, hMBd, hMSum, hLn0, hLr0, hm, hQ⟩
  have hTake : aigBs.take s.aig_len.toNat = aigBs := by rw [hLen]; exact List.take_length
  have hMaxM : s.M.toNat ≤ aigerMaxM := hMBd
  unfold aigerMaxM at hMaxM
  have hMaxLit : (2#32 * s.M + 1#32).toNat = 2 * s.M.toNat + 1 := by
    c0_bv_omega [hMaxM]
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
      · fcall hPnum
        rename_i ok1 p1 nxt1 hN1T hN1F
        fsteps_nogrp
        · ftactic =>
            exact hQ false s curLnxt curLrst _ hLnLen hLrLen
              (fun h => by cases h) (fun _ => rfl) (by framecalc)
        · ftactic =>
            exact hQ false s curLnxt curLrst _ hLnLen hLrLen
              (fun h => by cases h) (fun _ => rfl) (by framecalc)
        · tactic =>
            have hIdxLt : idx.toNat < s.L.toNat := ‹idx.toNat < s.L.toNat›
            have hp1Lt : p1.toNat < aigBs.length := by rw [← hLen]; omega
            have hp1Add : (p1 + 1).toNat = p1.toNat + 1 := by
              have := s.aig_len.isLt; c0_bv_omega [hp1Lt, hLen]
            have hNum1 : parseDec aigBs pCur.toNat = some (UInt32.ofBitVec nxt1, p1.toNat) := by
              simpa [hTake] using hN1T ‹ok1 = true›
            have hNxtLe : (UInt32.ofBitVec nxt1).toNat ≤ 2 * s.M.toNat + 1 := by
              change nxt1.toNat ≤ 2 * s.M.toNat + 1
              have hNot :
                  ¬ (BitVec.toNat (2#32) * s.M.toNat + BitVec.toNat (1#32)) % 2 ^ 32 <
                    nxt1.toNat := ‹_›
              have h21 : (BitVec.toNat (2#32) * s.M.toNat + BitVec.toNat (1#32)) % 2 ^ 32 =
                  2 * s.M.toNat + 1 := by
                change (2 * s.M.toNat + 1) % 2 ^ 32 = 2 * s.M.toNat + 1; omega
              omega
            have hByteCh :
                BitVec.ofInt 8 (Int.ofBytes ((aigBs.drop p1.toNat).take 1)) =
                  (aigBs[p1.toNat]'hp1Lt).toBitVec :=
              FC.ofInt_ofBytes_take1 aigBs p1.toNat hp1Lt
            have hBufFit : aigBs.length ≤ 2 ^ 64 := by have := s.aig_len.isLt; omega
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
                  have hIdxAdd : (idx + 1).toNat = idx.toNat + 1 := by
                    have := s.L.isLt; c0_bv_omega [hIdxLt]
                  have hLrFit : curLrst.length ≤ 2 ^ 64 := by have := s.L.isLt; omega
                  rw [bytesMem_eq_bytes s.lrst curLrst hLrFit] at hmJ
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ⟨(curLnxt.set idx.toNat nxt1,
                        curLrst.set idx.toNat (UInt8.ofBitVec cls),
                        accN.push (UInt32.ofBitVec nxt1), accR.push r),
                        ⟨by rw [hIdxAdd]; omega,
                         by simp [hLnLen],
                         by simp [hLrLen],
                         by simp [hAccN],
                         by simp [hAccR],
                         fun k hk => by
                           rw [hIdxAdd] at hk
                           rw [list_getElem?_set_of_lt (by omega)]
                           by_cases hkEq : k = idx.toNat
                           · subst hkEq
                             simp only [↓reduceIte, Array.size_push, hAccN,
                               show idx.toNat < idx.toNat + 1 by omega, ↓reduceDIte]
                             change some nxt1 =
                               some ((accN.push (UInt32.ofBitVec nxt1))[idx.toNat]'(by
                                 simp; omega)).toBitVec
                             simp [Array.getElem_push, hAccN]
                           · have hkLt : k < idx.toNat := by omega
                             simp only [hkEq, ↓reduceIte]
                             rw [hPrefN k hkLt]
                             have hLtN : k < accN.size := by omega
                             simp only [Array.size_push, hLtN,
                               show k < accN.size + 1 by omega, ↓reduceDIte]
                             change some (accN[k]'hLtN).toBitVec =
                               some ((accN.push (UInt32.ofBitVec nxt1))[k]'(by
                                 simp; omega)).toBitVec
                             rw [Array.getElem_push_lt hLtN],
                         fun k hk => by
                           rw [hIdxAdd] at hk
                           rw [list_getElem?_set_of_lt (by omega)]
                           by_cases hkEq : k = idx.toNat
                           · subst hkEq
                             simp only [↓reduceIte, Array.size_push, hAccR,
                               show idx.toNat < idx.toNat + 1 by omega, ↓reduceDIte, hCls]
                             change some (wcRstByte r) =
                               some (wcRstByte ((accR.push r)[idx.toNat]'(by simp; omega)))
                             simp [Array.getElem_push, hAccR]
                           · have hkLt : k < idx.toNat := by omega
                             simp only [hkEq, ↓reduceIte]
                             rw [hPrefR k hkLt]
                             have hLtR : k < accR.size := by omega
                             simp only [Array.size_push, hLtR,
                               show k < accR.size + 1 by omega, ↓reduceDIte]
                             change some (wcRstByte (accR[k]'hLtR)) =
                               some (wcRstByte ((accR.push r)[k]'(by simp; omega)))
                             rw [Array.getElem_push_lt hLtR],
                         by rw [hIdxAdd]; exact hPNext,
                         by
                           rw [bytesMem_eq_bytes s.lrst _ (by simp [hLrLen]; omega)]
                           rw [← list_take_set_drop_byte (by omega : idx.toNat < curLrst.length)]
                           framecalc⟩,
                        by rw [hIdxAdd]; omega⟩
                · intro J hJ
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hCh32 : aigBs[p1.toNat] = 32 :=
                          bv32_u8_eq_of_zext (by decide)
                            (by simpa +zetaDelta [hByteCh] using hc)
                        sym =>
                          fcall hPnum
                          rename_i ok2 p2 rst2 hN2T hN2F
                          fsteps_nogrp
                          · fcall hPch
                            rename_i ok3 p3 hC3T hC3F
                            fsteps
                            · ftactic =>
                                have hEq0 : UInt32.ofBitVec rst2 = 0 :=
                                  UInt32.eq_of_toBitVec_eq ‹rst2 = 0›
                                have hDecR : parseDec aigBs (p1.toNat + 1) =
                                    some (UInt32.ofBitVec rst2, p2.toNat) := by
                                  simpa [hTake, hp1Add] using hN2T ‹ok2 = true›
                                have hChNl : parseCh aigBs p2.toNat 10 = some p3.toNat := by
                                  simpa [hTake] using hC3T ‹ok3 = true›
                                refine ⟨by framecalc, .zero, rfl, ?_⟩
                                rw [hParse]
                                exact parseLatchesAux_step_sp hIdxLt hNum1 hNxtLe hp1Lt hCh32
                                  hDecR hChNl (by simp [hEq0])
                            · ftactic =>
                                have hEq1 : UInt32.ofBitVec rst2 = 1 :=
                                  UInt32.eq_of_toBitVec_eq ‹rst2 = 1›
                                have hDecR : parseDec aigBs (p1.toNat + 1) =
                                    some (UInt32.ofBitVec rst2, p2.toNat) := by
                                  simpa [hTake, hp1Add] using hN2T ‹ok2 = true›
                                have hChNl : parseCh aigBs p2.toNat 10 = some p3.toNat := by
                                  simpa [hTake] using hC3T ‹ok3 = true›
                                refine ⟨by framecalc, .one, rfl, ?_⟩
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
                                  have hSum : s.I.toNat + 1 + idx.toNat < 2 ^ 31 := by omega
                                  rw [fd19_u32_ofBV_toNat, ‹rst2 = 2 * (s.I + 1 + idx)›]
                                  c0_bv_omega [hSum]
                                have hDecR : parseDec aigBs (p1.toNat + 1) =
                                    some (UInt32.ofBitVec rst2, p2.toNat) := by
                                  simpa [hTake, hp1Add] using hN2T ‹ok2 = true›
                                have hChNl : parseCh aigBs p2.toNat 10 = some p3.toNat := by
                                  simpa [hTake] using hC3T ‹ok3 = true›
                                refine ⟨by framecalc, .undef, rfl, ?_⟩
                                rw [hParse]
                                exact parseLatchesAux_step_sp hIdxLt hNum1 hNxtLe hp1Lt hCh32
                                  hDecR hChNl (by simp [hNe0, hNe1, h2Eq])
                            · ftactic =>
                                exact hQ false s curLnxt curLrst _ hLnLen hLrLen
                                  (fun h => by cases h) (fun _ => rfl) (by framecalc)
                            · ftactic =>
                                exact hQ false s curLnxt curLrst _ hLnLen hLrLen
                                  (fun h => by cases h) (fun _ => rfl) (by framecalc)
                          · ftactic =>
                              exact hQ false s curLnxt curLrst _ hLnLen hLrLen
                                (fun h => by cases h) (fun _ => rfl) (by framecalc)
                    · ftactic =>
                        exact hQ false s curLnxt curLrst _ hLnLen hLrLen
                          (fun h => by cases h) (fun _ => rfl) (by framecalc)
                    · ftactic =>
                        have hCh10 : aigBs[p1.toNat] = 10 :=
                          bv32_u8_eq_of_zext (by decide)
                            (by simpa +zetaDelta [hByteCh] using hc)
                        refine ⟨by framecalc, .zero, rfl, ?_⟩
                        rw [hParse, hp1Add]
                        exact parseLatchesAux_step_nl hIdxLt hNum1 hNxtLe hp1Lt hCh10
        · ftactic =>
            exact hQ false s curLnxt curLrst _ hLnLen hLrLen
              (fun h => by cases h) (fun _ => rfl) (by framecalc)
      · ftactic =>
          have hIdxEq : idx.toNat = s.L.toNat := by omega
          have hEnd :
              parseLatchesAux aigBs s.I.toNat s.M.toNat s.L.toNat 0 s.aig_pos.toNat #[] #[] =
              some (accN, accR, pCur.toNat) := by
            rw [hParse]; unfold parseLatchesAux; simp [hIdxEq]
          have hLnEq := list_eq_wcU32List_of_prefix hLnLen (hAccN.trans hIdxEq)
            (by simpa [hIdxEq] using hPrefN)
          have hLrEq := list_eq_wcRstBytes_of_prefix hLrLen (hAccR.trans hIdxEq)
            (by simpa [hIdxEq] using hPrefR)
          apply hQ true { s with aig_pos := pCur } curLnxt curLrst _ hLnLen hLrLen
            (fun _ => ⟨accN, accR, pCur.toNat, hEnd, by rw [bv64_ofNat_toNat], rfl, hLnEq, hLrEq⟩)
            (fun h => by cases h)
          have hCtx : toWcCtx { s with aig_pos := pCur } = (toWcCtx s).set_aig_pos pCur := rfl
          rw [hCtx]; framecalc

/-! ## 3. `wc_load_lits_wp` -/

/-- FrameCalc V2 WP soundness for `wc_load_lits`. -/
public theorem wc_load_lits_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, wcLoadLitsSpec xs m Q X → Func.wp Γ wc_load_lits_body xs m Q X := by
  rintro ⟨cx, dstPtr, cnt, ⟨⟩⟩ m Q X ⟨s, aigBs, dst0, R, hLen, hNw, hMBd, hDst0, hm, hQ⟩
  have hTake : aigBs.take s.aig_len.toNat = aigBs := by rw [hLen]; exact List.take_length
  have hMaxM : s.M.toNat ≤ aigerMaxM := hMBd
  unfold aigerMaxM at hMaxM
  have hMaxLit : (2#32 * s.M + 1#32).toNat = 2 * s.M.toNat + 1 := by
    c0_bv_omega [hMaxM]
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
      · fcall hPnum
        rename_i ok1 p1 lit1 hN1T hN1F
        fsteps_nogrp
        · ftactic =>
            exact hQ false s curDst _ hDstLen (fun h => by cases h) (fun _ => rfl) (by framecalc)
        · fcall hPch
          rename_i ok2 p2 hC2T hC2F
          fsteps_nogrp
          · ftactic =>
              have hJLt : j.toNat < cnt.toNat := ‹j.toNat < cnt.toNat›
              have hJAdd : (j + 1).toNat = j.toNat + 1 := by
                have := cnt.isLt; c0_bv_omega [hJLt]
              have hRem : cnt.toNat - j.toNat = (cnt.toNat - (j.toNat + 1)) + 1 := by omega
              have hDec : parseDec aigBs pCur.toNat = some (UInt32.ofBitVec lit1, p1.toNat) := by
                simpa [hTake] using hN1T ‹ok1 = true›
              have hLitLe : (UInt32.ofBitVec lit1).toNat ≤ 2 * s.M.toNat + 1 := by
                change lit1.toNat ≤ 2 * s.M.toNat + 1
                have hNot :
                    ¬ (BitVec.toNat (2#32) * s.M.toNat + BitVec.toNat (1#32)) % 2 ^ 32 <
                      lit1.toNat := ‹_›
                have h21 : (BitVec.toNat (2#32) * s.M.toNat + BitVec.toNat (1#32)) % 2 ^ 32 =
                    2 * s.M.toNat + 1 := by
                  change (2 * s.M.toNat + 1) % 2 ^ 32 = 2 * s.M.toNat + 1; omega
                omega
              have hCh : parseCh aigBs p1.toNat 10 = some p2.toNat := by
                simpa [hTake] using hC2T ‹ok2 = true›
              have hPNext : parseLitSecAux aigBs s.M.toNat cnt.toNat s.aig_pos.toNat #[] =
                  parseLitSecAux aigBs s.M.toNat (cnt.toNat - (j.toNat + 1)) p2.toNat
                    (acc.push (UInt32.ofBitVec lit1)) := by
                rw [hParse, hRem]
                exact parseLitSecAux_step_wc hDec hLitLe hCh
              refine ⟨(curDst.set j.toNat lit1, acc.push (UInt32.ofBitVec lit1)),
                ⟨by rw [hJAdd]; omega,
                 by simp [hDstLen],
                 by simp [hAcc],
                 fun k hk => by
                   rw [hJAdd] at hk
                   rw [list_getElem?_set_of_lt (by omega)]
                   by_cases hkEq : k = j.toNat
                   · subst hkEq; simp [array_getD_push_of_eq hAcc.symm]
                   · have hkLt : k < j.toNat := by omega
                     simp [hkEq, array_getD_push_of_lt (by omega : k < acc.size), hPref k hkLt],
                 by rw [hJAdd]; exact hPNext,
                 by framecalc⟩,
                by rw [hJAdd]; omega⟩
          · ftactic =>
              exact hQ false s curDst _ hDstLen (fun h => by cases h) (fun _ => rfl) (by framecalc)
        · ftactic =>
            exact hQ false s curDst _ hDstLen (fun h => by cases h) (fun _ => rfl) (by framecalc)
      · ftactic =>
          have hJEq : j.toNat = cnt.toNat := by omega
          have hEnd : parseLitSecAux aigBs s.M.toNat cnt.toNat s.aig_pos.toNat #[] =
              some (acc, pCur.toNat) := by
            rw [hParse, hJEq, Nat.sub_self]; rfl
          have hArr := list_eq_wcU32List_of_prefix hDstLen (hAcc.trans hJEq)
            (by simpa [hJEq] using hPref)
          apply hQ true { s with aig_pos := pCur } curDst _ hDstLen
            (fun _ => ⟨acc, pCur.toNat, hEnd, by rw [bv64_ofNat_toNat], rfl, hArr⟩)
            (fun h => by cases h)
          have hCtx : toWcCtx { s with aig_pos := pCur } = (toWcCtx s).set_aig_pos pCur := rfl
          rw [hCtx]; framecalc

/-! ## 4. `wc_skip_jf_wp` -/

/-- FrameCalc V2 WP soundness for `wc_skip_jf`. -/
public theorem wc_skip_jf_wp (Γ : Env)
    (hSum : Γ.Has "fd19_sum_sizes" fd19SumSizesSpec)
    (hSkip : Γ.Has "fd19_skip_lits" fd19SkipLitsSpec) :
    ∀ xs m Q X, wcSkipJfSpec xs m Q X → Func.wp Γ wc_skip_jf_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, aigBs, R, hLen, hNw, hMBd, hm, hQ⟩
  have hTake : aigBs.take s.aig_len.toNat = aigBs := by rw [hLen]; exact List.take_length
  have hMaxMFd : s.M.toNat ≤ fdAigerMaxMNat := hMBd
  have hMaxM : s.M.toNat ≤ aigerMaxM := hMBd
  unfold aigerMaxM at hMaxM
  have hMaxLit : (2#32 * s.M + 1#32).toNat = 2 * s.M.toNat + 1 := by
    c0_bv_omega [hMaxM]
  simp only [wcCtxMem_eq_At] at hm hQ
  sym =>
    fsteps_nogrp
    fcall hSum; rename_i ok1 p6 jtot m1 hSumT; fsteps_nogrp
    · fcall hSkip; rename_i ok2 p7 m2 hSkipJT; fsteps_nogrp
      · fcall hSkip; rename_i ok3 p8 m3 hSkipFT; fsteps_nogrp
        · ftactic =>
            obtain ⟨jSizes, hJSz, hJTotEq⟩ := hSumT ‹ok1 = true›
            obtain ⟨allJLits, hJLitsSum⟩ := hSkipJT ‹ok2 = true›
            obtain ⟨fair, hFair⟩ := hSkipFT ‹ok3 = true›
            rw [hTake] at hJSz hJLitsSum hFair
            rw [hJTotEq] at hJLitsSum
            obtain ⟨justice, hJustice⟩ := parseJusticeLitsAux_of_sum hJLitsSum
            have hF64 : (BitVec.setWidth 64 s.F).toNat = s.F.toNat := by
              have := s.F.isLt; c0_bv_omega
            rw [hF64] at hFair
            apply hQ true { s with aig_pos := p8 } _
              (fun _ => ⟨jSizes, justice, fair, p6.toNat, p7.toNat, p8.toNat,
                hJSz, hJustice, hFair, by rw [bv64_ofNat_toNat], rfl⟩)
              (fun h => by cases h)
            have hCtx : toWcCtx { s with aig_pos := p8 } = (toWcCtx s).set_aig_pos p8 := rfl
            rw [hCtx]; framecalc
        · ftactic =>
            exact hQ false s _ (fun h => by cases h) (fun _ => rfl) (by framecalc)
      · ftactic =>
          exact hQ false s _ (fun h => by cases h) (fun _ => rfl) (by framecalc)
    · ftactic =>
        exact hQ false s _ (fun h => by cases h) (fun _ => rfl) (by framecalc)

/-! ## 5. `wc_load_ands_wp` -/

/-- FrameCalc V2 WP soundness for `wc_load_ands`. -/
public theorem wc_load_ands_wp (Γ : Env)
    (hPvar : Γ.Has "fd_pvarint" fdPvarintSpec) :
    ∀ xs m Q X, wcLoadAndsSpec xs m Q X → Func.wp Γ wc_load_ands_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, aigBs, ands0, R, hLen, hNw, hMBd, hMSum, hA0, hm, hQ⟩
  have hTake : aigBs.take s.aig_len.toNat = aigBs := by rw [hLen]; exact List.take_length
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
      · fcall hPvar
        rename_i ok0 p1 d0 hV0T hV0F
        fsteps_nogrp
        · ftactic =>
            exact hQ false s curAnds _ hALen (fun h => by cases h) (fun _ => rfl) (by framecalc)
        · ftactic =>
            exact hQ false s curAnds _ hALen (fun h => by cases h) (fun _ => rfl) (by framecalc)
        · fcall hPvar
          rename_i ok1 p2 d1 hV1T hV1F
          fsteps_nogrp
          · ftactic =>
              exact hQ false s curAnds _ hALen (fun h => by cases h) (fun _ => rfl) (by framecalc)
          · ftactic =>
              have hJLt : j.toNat < s.A.toNat := ‹j.toNat < s.A.toNat›
              have hJAdd : (j + 1).toNat = j.toNat + 1 := by
                have := s.A.isLt; c0_bv_omega [hJLt]
              have hLhsNat : (2#32 * (s.I + s.L + 1#32 + j)).toNat =
                  2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) := by
                have hBound : s.I.toNat + s.L.toNat + 1 + j.toNat ≤ s.M.toNat := by omega
                c0_bv_omega [hBound, hMaxM]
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
                        2 ^ 32 = 2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) := by
                  change (2 * ((s.I.toNat + s.L.toNat + 1 + j.toNat) % 2 ^ 32)) % 2 ^ 32 = _
                  omega
                omega
              have hr0Nat : (2#32 * (s.I + s.L + 1#32 + j) - d0).toNat =
                  2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) - d0.toNat := by
                c0_bv_omega [hLhsNat, hd0Le]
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
                        2 ^ 32 = 2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) - d0.toNat := by
                  have hSumLt : s.I.toNat + s.L.toNat + 1 + j.toNat < 2 ^ 31 := by omega
                  change (2 ^ 32 - d0.toNat +
                    2 * ((s.I.toNat + s.L.toNat + 1 + j.toNat) % 2 ^ 32)) % 2 ^ 32 = _
                  rw [Nat.mod_eq_of_lt (by omega : s.I.toNat + s.L.toNat + 1 + j.toNat < 2 ^ 32)]
                  have hD0Le : d0.toNat ≤ 2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) := hd0Le
                  omega
                omega
              have hr1Nat : (2#32 * (s.I + s.L + 1#32 + j) - d0 - d1).toNat =
                  2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) - d0.toNat - d1.toNat := by
                c0_bv_omega [hr0Nat, hd1Le]
              have hV0 : parseVarint aigBs pCur.toNat = some (UInt32.ofBitVec d0, p1.toNat) := by
                simpa [hTake] using hV0T ‹ok0 = true›
              have hV1 : parseVarint aigBs p1.toNat = some (UInt32.ofBitVec d1, p2.toNat) := by
                simpa [hTake] using hV1T ‹ok1 = true›
              have hPNext : parseAigAndsAux aigBs s.I.toNat s.L.toNat s.A.toNat 0 s.aig_pos.toNat
                    #[] =
                  parseAigAndsAux aigBs s.I.toNat s.L.toNat s.A.toNat (j.toNat + 1) p2.toNat
                    (acc.push (UInt32.ofNat (2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) -
                        d0.toNat - d1.toNat),
                      UInt32.ofNat (2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) - d0.toNat))) := by
                rw [hParse]
                exact parseAigAndsAux_step_wc hJLt hV0 hd0Ne hd0Le hV1 hd1Le
              have h2j : (2#32 * j).toNat = 2 * j.toNat := by
                have : 2 * j.toNat < 2 ^ 32 := by omega
                c0_bv_omega [this]
              have h2j1 : (2#32 * j + 1#32).toNat = 2 * j.toNat + 1 := by
                have : 2 * j.toNat + 1 < 2 ^ 32 := by omega
                c0_bv_omega [h2j, this]
              let r0bv := 2#32 * (s.I + s.L + 1#32 + j) - d0
              let r1bv := r0bv - d1
              have hr0Eq : r0bv =
                  (UInt32.ofNat (2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) - d0.toNat)).toBitVec :=
                fd19_u32_ofNat_bv_eq r0bv _ (by omega) hr0Nat
              have hr1Eq : r1bv =
                  (UInt32.ofNat (2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) - d0.toNat -
                    d1.toNat)).toBitVec :=
                fd19_u32_ofNat_bv_eq r1bv _ (by omega) hr1Nat
              refine ⟨((curAnds.set (2 * j.toNat) r1bv).set (2 * j.toNat + 1) r0bv,
                acc.push (UInt32.ofNat (2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) -
                    d0.toNat - d1.toNat),
                  UInt32.ofNat (2 * (s.I.toNat + s.L.toNat + 1 + j.toNat) - d0.toNat))),
                ⟨by rw [hJAdd]; omega,
                 by simp [hALen],
                 by simp [hAcc],
                 fun k hk => by
                   rw [hJAdd] at hk
                   by_cases hkEq : k = j.toNat
                   · subst hkEq
                     rw [array_getD_push_of_eq hAcc.symm]
                     constructor
                     · rw [list_getElem?_set_of_lt (by simp [hALen]; omega)]
                       simp only [show 2 * j.toNat ≠ 2 * j.toNat + 1 by omega, ↓reduceIte]
                       rw [list_getElem?_set_of_lt (by omega)]
                       simp only [↓reduceIte, hr1Eq]
                     · rw [list_getElem?_set_of_lt (by simp [hALen]; omega)]
                       simp only [↓reduceIte, hr0Eq]
                   · have hkLt : k < j.toNat := by omega
                     rw [array_getD_push_of_lt (by omega : k < acc.size)]
                     have ⟨hp1, hp2⟩ := hPref k hkLt
                     constructor
                     · rw [list_getElem?_set_of_lt (by simp [hALen]; omega)]
                       simp only [show 2 * k ≠ 2 * j.toNat + 1 by omega, ↓reduceIte]
                       rw [list_getElem?_set_of_lt (by omega)]
                       simp only [show 2 * k ≠ 2 * j.toNat by omega, ↓reduceIte]
                       exact hp1
                     · rw [list_getElem?_set_of_lt (by simp [hALen]; omega)]
                       simp only [show 2 * k + 1 ≠ 2 * j.toNat + 1 by omega, ↓reduceIte]
                       rw [list_getElem?_set_of_lt (by omega)]
                       simp only [show 2 * k + 1 ≠ 2 * j.toNat by omega, ↓reduceIte]
                       exact hp2,
                 by rw [hJAdd]; exact hPNext,
                 by rw [← h2j1, ← h2j]; framecalc⟩,
                by rw [hJAdd]; omega⟩
          · ftactic =>
              exact hQ false s curAnds _ hALen (fun h => by cases h) (fun _ => rfl) (by framecalc)
        · ftactic =>
            exact hQ false s curAnds _ hALen (fun h => by cases h) (fun _ => rfl) (by framecalc)
      · ftactic =>
          have hJEq : j.toNat = s.A.toNat := by omega
          have hEnd : parseAigAndsAux aigBs s.I.toNat s.L.toNat s.A.toNat 0 s.aig_pos.toNat #[] =
              some (acc, pCur.toNat) := by
            rw [hParse]; unfold parseAigAndsAux; simp [hJEq]
          have hArr := list_eq_wcAndsFlat_of_prefix hALen (hAcc.trans hJEq)
            (by simpa [hJEq] using hPref)
          apply hQ true { s with aig_pos := pCur } curAnds _ hALen
            (fun _ => ⟨acc, pCur.toNat, hEnd, by rw [bv64_ofNat_toNat], rfl, hArr⟩)
            (fun h => by cases h)
          have hCtx : toWcCtx { s with aig_pos := pCur } = (toWcCtx s).set_aig_pos pCur := rfl
          rw [hCtx]; framecalc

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
  framecalc using hm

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
  framecalc using hm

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
  have hMaxM' : s.M.toNat ≤ wcAigerMaxMNat := by rw [hM]; exact hMaxM
  have hMaxMFd : s.M.toNat ≤ fdAigerMaxMNat := hMaxM'
  have hSumM' : s.M.toNat = s.I.toNat + s.L.toNat + s.A.toNat := by
    rw [hM, hI, hL, hA]; exact hSumM
  have hmU := wcArenaMem_unpack (m := m) (R := bytesMem s.aig_ptr aigBs ⋆ R) (by framecalc using hm)
  clear hm
  sym =>
    fsteps_nogrp
    fcall hLat
    rename_i ok1 s1 lnxt1 lrst1 m1 hLn1 hLr1 hLatT hLatF
    fsteps_nogrp
    · tactic =>
        obtain ⟨lnArr, lrArr, p2, hLatP, hs1Eq, hs1Pos, hLn1Eq, hLr1Eq⟩ := hLatT ‹ok1 = true›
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
          have hs'F : s'.C = s.C ∧ s'.M = s.M ∧ s'.A = s.A ∧ s'.I = s.I ∧ s'.L = s.L ∧
              s'.aig_ptr = s.aig_ptr ∧ s'.aig_len = s.aig_len ∧ s'.cons = s.cons ∧
              s'.ands = s.ands ∧ s'.J = s.J ∧ s'.F = s.F := by
            rw [hSEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          rw [wcCtxMem_eq_At] at hmB
          sym =>
            fsteps_nogrp
            tactic =>
              rw [← wcCtxMem_eq_At] at hmB
              sym =>
                fcall hLits
                rename_i ok3 s3 cons1 m3 hCons1 hConsT hConsF
                fsteps_nogrp
                · fcall hSkipJf
                  rename_i ok4 s4 m4 hJfT hJfF
                  fsteps_nogrp
                  · fcall hAnds
                    rename_i ok5 s5 ands1 m5 hAnds1 hAndsT hAndsF
                    fsteps_nogrp
                    ftactic =>
                      by_cases hOk5 : ok5 = true
                      · subst hOk5
                        obtain ⟨consArr, p5, hConsP, hs3Eq, hs3Pos, hCons1Eq⟩ := hConsT ‹ok3 = true›
                        obtain ⟨jSizes, justice, fair, p6, p7, p8, hJSz, hJLits, hFair, hs4Eq,
                          hs4Pos⟩ := hJfT ‹ok4 = true›
                        obtain ⟨andsArr, p9, hAndsP, hs5Eq, hs5Pos, hAnds1Eq⟩ := hAndsT rfl
                        have hs5S : s5 = { s with aig_pos := BitVec.ofNat 64 p9 } := by
                          rw [hs5Eq, hs4Eq, hs3Eq, hSEq]
                        have hLatP' :
                            parseLatchesAux aigBs hdr.I hdr.M hdr.L 0 s.aig_pos.toNat #[] #[] =
                              some (lnArr, lrArr, p2) := by rw [← hI, ← hM, ← hL]; exact hLatP
                        have hConsP' : parseLitSecAux aigBs hdr.M hdr.C p4 #[] =
                            some (consArr, p5) := by
                          rw [← hM, ← hC, ← hs'F.2.1, ← hs'F.1, ← hSPos]; exact hConsP
                        have hJSz' : parseJusticeSizesAux aigBs hdr.J p5 #[] =
                            some (jSizes, p6) := by
                          have hs3J : s3.J = s.J := by rw [hs3Eq, hSEq]
                          rw [← hJ, ← hs3J, ← hs3Pos]; exact hJSz
                        have hJLits' : parseJusticeLitsAux aigBs hdr.M jSizes 0 p6 #[] =
                            some (justice, p7) := by
                          have hs3M : s3.M = s.M := by rw [hs3Eq, hSEq]
                          rw [← hM, ← hs3M]; exact hJLits
                        have hFair' : parseLitSecAux aigBs hdr.M hdr.F p7 #[] =
                            some (fair, p8) := by
                          have hs3M : s3.M = s.M := by rw [hs3Eq, hSEq]
                          have hs3F : s3.F = s.F := by rw [hs3Eq, hSEq]
                          rw [← hM, ← hF, ← hs3M, ← hs3F]; exact hFair
                        have hAndsP' : parseAigAndsAux aigBs hdr.I hdr.L hdr.A 0 p8 #[] =
                            some (andsArr, p9) := by
                          have hs4I : s4.I = s.I := by rw [hs4Eq, hs3Eq, hSEq]
                          have hs4L : s4.L = s.L := by rw [hs4Eq, hs3Eq, hSEq]
                          have hs4A : s4.A = s.A := by rw [hs4Eq, hs3Eq, hSEq]
                          rw [← hI, ← hL, ← hA, ← hs4I, ← hs4L, ← hs4A, ← hs4Pos]; exact hAndsP
                        have hFull := parseAiger19_of_all_stages hHdr hLatP' hOutP hBadP hConsP'
                          hJSz' hJLits' hFair' hAndsP'
                        have hBadSz : (if badArr.size = 0 then outsArr else badArr).size =
                            s.n_bad.toNat := by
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
                        refine hQ true s5 lnxt1 lrst1 bad1 cons1 ands1 m5 hLn1 hLr1 hBad1
                          (by rw [hs'F.1] at hCons1; exact hCons1)
                          (by rw [hs4Eq, hs3Eq, hSEq] at hAnds1; exact hAnds1)
                          ⟨BitVec.ofNat 64 p9, hs5S⟩
                          (fun _ => ⟨_, hFull, hI.symm, hL.symm, hO.symm, hA.symm,
                            by change hdr.I + hdr.L + hdr.A = s.M.toNat; rw [hM]; exact hSumM.symm,
                            hBadSz, hConsSz, hLn1Eq, hLr1Eq, hBad1Eq, hCons1Eq, hAnds1Eq⟩)
                          (wcArenaMem_pack hs5S (by framecalc using hm))
                      · have hOk5F : ok5 = false := Bool.eq_false_iff.mpr hOk5
                        subst hOk5F
                        have hs5Eq := hAndsF rfl
                        obtain ⟨_, _, _, hs3Eq, _, _⟩ := hConsT ‹ok3 = true›
                        obtain ⟨_, _, _, _, _, _, _, _, _, hs4Eq, _⟩ := hJfT ‹ok4 = true›
                        have hs5S : s5 = { s with aig_pos := s4.aig_pos } := by
                          rw [hs5Eq, hs4Eq, hs3Eq, hSEq]
                        refine hQ false s5 lnxt1 lrst1 bad1 cons1 ands1 m5 hLn1 hLr1 hBad1
                          (by rw [hs'F.1] at hCons1; exact hCons1)
                          (by rw [hs4Eq, hs3Eq, hSEq] at hAnds1; exact hAnds1)
                          ⟨s4.aig_pos, hs5S⟩ (fun h => by cases h)
                          (wcArenaMem_pack hs5S (by framecalc using hm))
                  · ftactic =>
                      obtain ⟨_, _, _, hs3Eq, _, _⟩ := hConsT ‹ok3 = true›
                      have hs4Eq := hJfF ‹ok4 = false›
                      have hs4S : s4 = { s with aig_pos := s3.aig_pos } := by
                        rw [hs4Eq, hs3Eq, hSEq]
                      refine hQ false s4 lnxt1 lrst1 bad1 cons1 ands0 m4 hLn1 hLr1 hBad1
                        (by rw [hs'F.1] at hCons1; exact hCons1) hAnds0
                        ⟨s3.aig_pos, hs4S⟩ (fun h => by cases h)
                        (wcArenaMem_pack hs4S (by framecalc using hm))
                · ftactic =>
                    have hs3Eq := hConsF ‹ok3 = false›
                    have hs3S : s3 = { s with aig_pos := s'.aig_pos } := by rw [hs3Eq, hSEq]
                    refine hQ false s3 lnxt1 lrst1 bad1 cons1 ands0 m3 hLn1 hLr1 hBad1
                      (by rw [hs'F.1] at hCons1; exact hCons1) hAnds0
                      ⟨s'.aig_pos, hs3S⟩ (fun h => by cases h)
                      (wcArenaMem_pack hs3S (by framecalc using hm))
        · intro J hJ
          have hs1Props : s1.work_ptr = s.work_ptr ∧ s1.aig_ptr = s.aig_ptr ∧
              s1.aig_len = s.aig_len ∧ s1.M = s.M ∧ s1.O = s.O ∧ s1.B = s.B ∧
              s1.C = s.C ∧ s1.n_bad = s.n_bad ∧ s1.bad = s.bad ∧ s1.cons = s.cons := by
            rw [hs1Eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          have hMaxLit1 : (2#32 * s1.M + 1#32).toNat = 2 * s.M.toNat + 1 := by
            have hMm : s.M.toNat ≤ 67108862 := hMaxM'
            rw [hs1Props.2.2.2.1]; c0_bv_omega [hMm]
          rw [wcCtxMem_eq_At] at hm
          sym =>
            fsteps_nogrp
            · tactic =>
                rw [← wcCtxMem_eq_At] at hm
                sym =>
                  fcall hLits
                  rename_i okB sB bad1 mB hBad1 hBadT hBadF
                  fsteps_nogrp
                  · ftactic =>
                      obtain ⟨outsArr, p3, hOutP, hsBEq, hsBPos, hBad1Eq⟩ := hBadT ‹okB = true›
                      have hB0 : hdr.B = 0 := by rw [← hB, ← hs1Props.2.2.2.2.2.1, ‹s1.B = 0›]; rfl
                      have hOutP' : parseAigOutsAux aigBs hdr.M hdr.O p2 #[] =
                          some (outsArr, p3) := by
                        rw [← hM, ← hO, ← hs1Props.2.2.2.1, ← hs1Props.2.2.2.2.1, ← hs1Pos]
                        exact hOutP
                      have hBadP' : parseLitSecAux aigBs hdr.M hdr.B p3 #[] = some (#[], p3) := by
                        rw [hB0]; rfl
                      have hBad1' : bad1.length = s.n_bad.toNat := by
                        rw [hNb, hB0]; simp only [↓reduceIte]; rw [← hO, ← hs1Props.2.2.2.2.1]
                        exact hBad1
                      refine ⟨sB, bad1, outsArr, #[], p3, p3, hBad1',
                        by rw [hsBEq, hs1Eq], hsBPos, hOutP', hBadP', by simpa using hBad1Eq,
                        by framecalc using hm⟩
                  · ftactic =>
                      have hsBEq := hBadF ‹okB = false›
                      have hB0 : hdr.B = 0 := by rw [← hB, ← hs1Props.2.2.2.2.2.1, ‹s1.B = 0›]; rfl
                      have hBad1' : bad1.length = s.n_bad.toNat := by
                        rw [hNb, hB0]; simp only [↓reduceIte]; rw [← hO, ← hs1Props.2.2.2.2.1]
                        exact hBad1
                      have hsBS : sB = { s with aig_pos := s1.aig_pos } := by rw [hsBEq, hs1Eq]
                      refine hQ false sB lnxt1 lrst1 bad1 cons0 ands0 mB hLn1 hLr1 hBad1' hCons0
                        hAnds0 ⟨s1.aig_pos, hsBS⟩ (fun h => by cases h)
                        (wcArenaMem_pack hsBS (by framecalc using hm))
            · fcall hSkipLits
              rename_i okO p3 mO hOutT
              fsteps_nogrp
              · tactic =>
                  rename_i hmStore
                  have hs1p : toWcCtx { s1 with aig_pos := p3 } =
                      (toWcCtx s1).set_aig_pos p3 := rfl
                  rw [← hs1p, ← wcCtxMem_eq_At] at hmStore
                  sym =>
                    fcall hLits
                    rename_i okB sB bad1 mB hBad1 hBadT hBadF
                    fsteps_nogrp
                    · ftactic =>
                        obtain ⟨outsArr, hOutP⟩ := hOutT ‹okO = true›
                        obtain ⟨badArr, p4, hBadP, hsBEq, hsBPos, hBad1Eq⟩ := hBadT ‹okB = true›
                        rw [hs1Props.2.2.1, hTake] at hOutP
                        have hO64 : (BitVec.setWidth 64 s1.O).toNat = hdr.O := by
                          have := s1.O.isLt; rw [← hO, ← hs1Props.2.2.2.2.1]; c0_bv_omega
                        rw [hO64, hs1Pos] at hOutP
                        have hBNe0 : hdr.B ≠ 0 := by
                          intro hz; apply ‹¬ s1.B = 0›
                          apply BitVec.eq_of_toNat_eq; rw [hs1Props.2.2.2.2.2.1, hB]; exact hz
                        have hBadP' : parseLitSecAux aigBs hdr.M hdr.B p3.toNat #[] =
                            some (badArr, p4) := by
                          rw [← hM, ← hB, ← hs1Props.2.2.2.1, ← hs1Props.2.2.2.2.2.1]; exact hBadP
                        have hBadSz : badArr.size = hdr.B := by
                          have h0 := parseLitSecAux_size hdr.B p3.toNat #[] badArr p4 hBadP'
                          simpa using h0
                        have hBad1' : bad1.length = s.n_bad.toNat := by
                          rw [hNb]; simp only [hBNe0, ↓reduceIte]; rw [← hB, ← hs1Props.2.2.2.2.2.1]
                          exact hBad1
                        have hBadEq :
                            bad1 = wcU32List (if badArr.size = 0 then outsArr else badArr) := by
                          rw [hBadSz]; simp only [hBNe0, ↓reduceIte]; exact hBad1Eq
                        refine ⟨sB, bad1, outsArr, badArr, p3.toNat, p4, hBad1',
                          by rw [hsBEq, hs1Eq], hsBPos,
                          by rw [← hM]; exact hOutP, hBadP', hBadEq, by framecalc using hm⟩
                    · ftactic =>
                        have hsBEq := hBadF ‹okB = false›
                        have hBNe0 : hdr.B ≠ 0 := by
                          intro hz; apply ‹¬ s1.B = 0›
                          apply BitVec.eq_of_toNat_eq; rw [hs1Props.2.2.2.2.2.1, hB]; exact hz
                        have hBad1' : bad1.length = s.n_bad.toNat := by
                          rw [hNb]; simp only [hBNe0, ↓reduceIte]; rw [← hB, ← hs1Props.2.2.2.2.2.1]
                          exact hBad1
                        have hsBS : sB = { s with aig_pos := p3 } := by rw [hsBEq, hs1Eq]
                        refine hQ false sB lnxt1 lrst1 bad1 cons0 ands0 mB hLn1 hLr1 hBad1' hCons0
                          hAnds0 ⟨p3, hsBS⟩ (fun h => by cases h)
                          (wcArenaMem_pack hsBS (by framecalc using hm))
              · ftactic =>
                  rw [← wcCtxMem_eq_At] at hm
                  refine hQ false s1 lnxt1 lrst1 bad0 cons0 ands0 _ hLn1 hLr1 hBad0 hCons0 hAnds0
                    ⟨_, hs1Eq⟩ (fun h => by cases h)
                    (wcArenaMem_pack hs1Eq (by framecalc))
    · ftactic =>
        have hs1Eq := hLatF ‹ok1 = false›
        have hs1S : s1 = { s with aig_pos := s.aig_pos } := hs1Eq
        refine hQ false s1 lnxt1 lrst1 bad0 cons0 ands0 m1 hLn1 hLr1 hBad0 hCons0 hAnds0
          ⟨s.aig_pos, hs1S⟩ (fun h => by cases h)
          (wcArenaMem_pack hs1S (by framecalc))

end LeanQbe.T.Examples.Cec.Witness.Proofs
