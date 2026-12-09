/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Program
import LeanQbe.T.Examples.GrindCheckers.BvPoly.ProofsParse
import LeanQbe.T.Examples.GrindCheckers.BvPoly.ProofsOps
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `GrindCheckers.BvPoly.ProofsTop`: Word/Byte Entrypoints, Contract Env & `ModuleOk`

Proves (`set_option framecalc.check true`, `<= std3`) the top-level checkers
`bvpoly_check_words` and `bvpoly_check_bytes`, exports the normalized contract environment
`bvPolyEnv`, and closes `bvPolyModule_ok : ModuleOk bvPolyEnv bvpoly_module`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.BvPoly

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Byte-Buffer & Parser Composition Helpers -/

private theorem bytesOf64_length (ws : List (BitVec 64)) :
    (bytesOf (t := i64) ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    change (Int.toBytes 8 ((toBits i64 w).setWidth 64).toInt ++
      bytesOf (t := i64) rest).length = 8 * (rest.length + 1)
    rw [List.length_append, Int.toBytes_length, ih, Nat.mul_add, Nat.mul_one, Nat.add_comm 8]

private theorem exists_words64 (k : Nat) (bs : List UInt8) (hlen : bs.length = 8 * k) :
    ∃ ws : List (BitVec 64), ws.length = k ∧ bytesOf (t := i64) ws = bs := by
  obtain ⟨ws, hwsl, hbw⟩ := Common.exists_words64 k bs hlen
  exact ⟨ws, hwsl, (Common.bytesOf_i64_eq_bytes64 ws).trans hbw⟩

private theorem array64_eq_bytes (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) :
    array (t := i64) p ws = bytes p (bytesOf (t := i64) ws) := by
  rw [← array64_eq_array, Common.bytesOf_i64_eq_bytes64]; exact Common.array64_eq_bytes p ws h

private theorem parseProbWords_of_parts {ps : List (BitVec 64)} {w mode nLhs nRhs nHyps : Nat}
    {lhs rhs : List (List BvTerm × List BvTerm)} {hyps : List (List BvTerm)}
    {p1 p2 : Nat}
    (hlen : 6 ≤ ps.length)
    (hmag : ps.getD 0 0#64 = bvPolyMagic)
    (hw : (ps.getD 1 0#64).toNat = w) (hvw : ValidWidth w)
    (hmode : (ps.getD 2 0#64).toNat = mode) (hmodeLe : mode ≤ 1)
    (hnl : (ps.getD 3 0#64).toNat = nLhs)
    (hnr : (ps.getD 4 0#64).toNat = nRhs)
    (hnh : (ps.getD 5 0#64).toNat = nHyps)
    (hm1 : mode = 1 → nLhs = 0 ∧ nRhs = 0)
    (hlhs : parsePairsAt ps nLhs 6 = some (lhs, p1))
    (hrhs : parsePairsAt ps nRhs p1 = some (rhs, p2))
    (hhyps : parsePolysAt ps nHyps p2 = some (hyps, ps.length)) :
    parseProbWords ps = some ⟨w, mode, lhs, rhs, hyps⟩ := by
  have hwBool : (w == 8 || w == 16 || w == 32 || w == 64) = true := by
    rcases hvw with rfl | rfl | rfl | rfl <;> decide
  have hm1Bool : (mode == 1 && (nLhs != 0 || nRhs != 0)) = false := by
    by_cases h1 : mode = 1
    · obtain ⟨hl0, hr0⟩ := hm1 h1
      simp [h1, hl0, hr0]
    · simp [h1]
  unfold parseProbWords
  have hnotlt : ¬ ps.length < 6 := Nat.not_lt_of_ge hlen
  have hnotgt : ¬ mode > 1 := Nat.not_lt_of_ge hmodeLe
  simp only [hnotlt, hmag, bne_self_eq_false, hw, hwBool, Bool.not_true, hmode, hnotgt,
    hnl, hnr, hnh, hm1Bool, Bool.false_eq_true, ↓reduceIte,
    Option.bind_eq_bind, hlhs, hrhs, hhyps, Option.bind_some, beq_self_eq_true]

private theorem toNat_shr3 (x : BitVec 64) : (x >>> (3 : BitVec 64)).toNat = x.toNat / 8 := by
  change x.toNat >>> 3 = x.toNat / 8
  rw [Nat.shiftRight_eq_div_pow]

private theorem toNat_shr6 (x : BitVec 64) : (x >>> (6 : BitVec 64)).toNat = x.toNat / 64 := by
  change x.toNat >>> 6 = x.toNat / 64
  rw [Nat.shiftRight_eq_div_pow]

/-! ## 2. Top-Level Word & Byte Checker WP Proofs -/

/-- `bvpoly_check_words` satisfies `checkWordsSpec`. -/
public theorem bvpoly_check_words_wp (Γ : Env)
    (hWM : Γ.Has "bvpoly_width_mask" widthMaskSpec)
    (hMO : Γ.Has "bvpoly_mode_ok" modeOkSpec)
    (hIA : Γ.Has "bvpoly_init_acc" initAccSpec)
    (hAP : Γ.Has "bvpoly_acc_pairs" accPairsSpec)
    (hAH : Γ.Has "bvpoly_acc_hyps" accHypsSpec)
    (hST : Γ.Has "bvpoly_sort" sortSpec)
    (hCZ : Γ.Has "bvpoly_check_zero" checkZeroSpec) :
    ∀ xs m Q X, checkWordsSpec xs m Q X → Func.wp Γ bvpoly_check_words_body xs m Q X := by
  rintro ⟨prob, pwords, cert, cwords, work, cap, ⟨⟩⟩ mem Q X
    ⟨ps, cs, ws, R, hm, hpw, hcw, hwl, hpsLt, hcsLt, hcapLt, hQ⟩
  change BitVec 64 at prob pwords cert cwords work cap
  unfold Func.wp bvpoly_check_words_body
  have hzeroRet : ∀ ws' ml', ws'.length = ws.length →
      (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆
        array (t := i64) work ws' ⋆ R) ml' →
      Q (0#64, ()) ml' :=
    fun ws' ml' hl hm' => hQ 0#64 ws' ml' hl (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have h6cap2Lt : 8 * (6 * cap.toNat + 2) < 2 ^ 64 := Nat.lt_trans
    (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right
      (Nat.mul_lt_mul_of_pos_left hcapLt (by decide)) 2) (by decide)) (by decide)
  have h48Lt : 8 * (6 * cap.toNat) < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left 8 (Nat.le_add_right _ 2)) h6cap2Lt
  have h6Lt : 6 * cap.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right _ (by decide : 1 ≤ 8))) h48Lt
  have h6cap : (6#64 * cap).toNat = 6 * cap.toNat := by
    rw [BitVec.toNat_mul, show (6#64 : BitVec 64).toNat = 6 from rfl, Nat.mod_eq_of_lt h6Lt]
  have hstAddr : work + BitVec.ofNat 64 (8 * (6 * cap.toNat)) = work + 6#64 * cap * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, h6cap, show (8#64 : BitVec 64).toNat = 8 from rfl,
      BitVec.toNat_ofNat, Nat.mul_comm (6 * cap.toNat) 8, Nat.mod_eq_of_lt h48Lt]
  have hrejoin : ∀ (w6 : List (BitVec 64)) (a b : BitVec 64) (m' : Mem 64),
      w6.length = 6 * cap.toNat →
      (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆ array (t := i64) work w6 ⋆
        array (t := i64) (work + 6#64 * cap * 8#64) [a, b] ⋆ R) m' →
      ∃ ws' : List (BitVec 64), ws'.length = ws.length ∧
        (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆
          array (t := i64) work ws' ⋆ R) m' := by
    intro w6 a b m' hw6 hm'
    refine ⟨w6 ++ [a, b], by simp [hw6, hwl], ?_⟩
    have hsp := array64_split work (w6 ++ [a, b]) (6 * cap.toNat) (by simp [hw6])
      (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
        hw6]; exact Nat.le_of_lt h6cap2Lt)
    rw [hstAddr, List.take_left' hw6, List.drop_left' hw6] at hsp
    rw [hsp]
    framecalc using hm'
  have habort : ∀ (w6 : List (BitVec 64)) (a b : BitVec 64) (ml' : Mem 64),
      w6.length = 6 * cap.toNat →
      (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆ array (t := i64) work w6 ⋆
        array (t := i64) (work + 6#64 * cap * 8#64) [a, b] ⋆ R) ml' →
      Q (0#64, ()) ml' := fun w6 a b ml' hw6 hm' =>
    let ⟨ws', hws'l, hmOut⟩ := hrejoin w6 a b ml' hw6 hm'
    hzeroRet ws' ml' hws'l hmOut
  sym =>
    fsteps_nogrp
    · tactic => exact hzeroRet ws mem rfl hm
    · tactic => exact hzeroRet ws mem rfl hm
    · tactic => exact hzeroRet ws mem rfl hm
    fcall hWM
    rename_i mask hmaskOk
    fsteps_nogrp
    · tactic => exact hzeroRet ws mem rfl hm
    fcall hMO
    rename_i rmode hmodeOk
    fsteps_nogrp
    · tactic => exact hzeroRet ws mem rfl hm
    fcall hIA
    rename_i acc0 ws0 ml0 hws0l hacc0Cap heval0
    fsteps_nogrp
    ftactic =>
      rename_i hpwGe hcapPos hcapSmall hmagEq hmaskNe _ pk1 hpk1eq hpk1l
        _ m0' pk0 hpk0eq hpk0l hmpk0
      have hpsGe6 : 6 ≤ ps.length := hpw ▸ Nat.le_of_not_lt hpwGe
      have hpsGt : ∀ k < 6, k < ps.length := fun _ hk => Nat.lt_of_lt_of_le hk hpsGe6
      have hcapPosN : 0 < cap.toNat := by wnf_omega
      have ⟨hvw, hmaskEq⟩ :
          ValidWidth (ps.getD 1 0#64).toNat ∧ mask = widthMask (ps.getD 1 0#64).toNat := by
        have h := hmaskOk hmaskNe
        have h1 : ps[8 / 8]'(hpsGt 1 (by decide)) = ps.getD 1 0#64 := getElem_eq_getD0 ps _ rfl
        rwa [h1] at h
      let w := (ps.getD 1 0#64).toNat
      have hwLe64 : w ≤ 64 := validWidth_le64 hvw
      have hmagGet : ps.getD 0 0#64 = bvPolyMagic := by
        rw [getD0_eq_getElem _ _ (hpsGt 0 (by decide))]; exact hmagEq
      have hmodeGet : ps[16 / 8]'(hpsGt 2 (by decide)) = ps.getD 2 0#64 :=
        getElem_eq_getD0 ps _ rfl
      have hnlGet : ps[24 / 8]'(hpsGt 3 (by decide)) = ps.getD 3 0#64 :=
        getElem_eq_getD0 ps _ rfl
      have hnrGet : ps[32 / 8]'(hpsGt 4 (by decide)) = ps.getD 4 0#64 :=
        getElem_eq_getD0 ps _ rfl
      have ⟨hmodeLe1, hm1Ok⟩ :
          (ps.getD 2 0#64).toNat ≤ 1 ∧
          ((ps.getD 2 0#64).toNat = 1 →
            (ps.getD 3 0#64).toNat = 0 ∧ (ps.getD 4 0#64).toNat = 0) := by
        have h := hmodeOk hc
        rwa [hmodeGet, hnlGet, hnrGet] at h
      have hws0Cap : ws0.length = 6 * cap.toNat + 2 := hws0l.trans hwl
      have hpk0Cap : pk0.length = 6 * cap.toNat + 2 := hpk0l.trans (hpk1l.trans hws0Cap)
      have hpk0Eq : pk0 = (ws0.set (6 * cap.toNat) acc0).set (6 * cap.toNat + 1) 6#64 := by
        rw [hpk0eq, hpk1eq]
      have htkEq : pk0.take (6 * cap.toNat) = ws0.take (6 * cap.toNat) := by
        rw [hpk0Eq, List.take_set_of_le (Nat.le_succ _), List.take_set_of_le (Nat.le_refl _)]
      have h6Lt1 : 6 * cap.toNat < (ws0.set (6 * cap.toNat) acc0).length := by
        rw [List.length_set, hws0Cap]; exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)
      have h61Lt : 6 * cap.toNat + 1 < (ws0.set (6 * cap.toNat) acc0).length := by
        rw [List.length_set, hws0Cap]; exact Nat.lt_succ_self _
      have hdropEq : pk0.drop (6 * cap.toNat) = [acc0, 6#64] := by
        have hdLen : (pk0.drop (6 * cap.toNat)).length = 2 := by
          rw [List.length_drop, hpk0Cap, Nat.add_comm (6 * cap.toNat) 2, Nat.add_sub_cancel]
        apply List.ext_getElem (by simpa using hdLen)
        intro i hi1 _
        rw [hdLen] at hi1
        match i, hi1 with
        | 0, _ =>
          simp only [List.getElem_drop, Nat.add_zero, List.getElem_cons_zero]
          rw [← getD0_eq_getElem pk0 (6 * cap.toNat) (hpk0Cap ▸
              Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)),
            hpk0Eq, getD0_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self _)),
            getD0_set_self _ _ _ (hws0Cap ▸ Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))]
        | 1, _ =>
          simp only [List.getElem_drop, List.getElem_cons_succ, List.getElem_cons_zero]
          rw [← getD0_eq_getElem pk0 (6 * cap.toNat + 1) (hpk0Cap ▸ Nat.lt_succ_self _),
            hpk0Eq, getD0_set_self _ _ _ h61Lt]
        | n + 2, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 n))
      have hsp0 := array64_split work pk0 (6 * cap.toNat)
        (hpk0Cap ▸ Nat.le_add_right _ 2) (hpk0Cap ▸ Nat.le_of_lt h6cap2Lt)
      rw [hstAddr, htkEq, hdropEq] at hsp0
      have hml0' : (array (t := i64) prob ps ⋆ array (t := i64) work (ws0.take (6 * cap.toNat)) ⋆
          array (t := i64) (work + 6#64 * cap * 8#64) [acc0, 6#64] ⋆
          (array (t := i64) cert cs ⋆ R)) m0' := by
        rw [hsp0] at hmpk0
        framecalc using hmpk0
      have htk0Len : (ws0.take (6 * cap.toNat)).length = 6 * cap.toNat := by
        rw [List.length_take, hws0Cap, Nat.min_eq_left (Nat.le_add_right _ 2)]
      sym =>
        fcall hAP using hml0'
        rename_i rL wsL accL posL mlL hwsLl hrL01 hLhsOk
        fsteps_nogrp
        · tactic => exact habort wsL accL posL mlL (hwsLl.trans htk0Len) (by framecalc using hm)
        fcall hAP
        rename_i rR wsR accR posR mlR hwsRl hrR01 hRhsOk
        fsteps_nogrp
        · tactic =>
            exact habort wsR accR posR mlR (hwsRl.trans (hwsLl.trans htk0Len))
              (by framecalc using hm)
        fcall hAH
        rename_i rH wsH accH posH mlH hwsHl hrH01 hHypOk
        fsteps_nogrp
        · tactic =>
            exact habort wsH accH posH mlH (hwsHl.trans (hwsRl.trans (hwsLl.trans htk0Len)))
              (by framecalc using hm)
        · tactic =>
            exact habort wsH accH posH mlH (hwsHl.trans (hwsRl.trans (hwsLl.trans htk0Len)))
              (by framecalc using hm)
        fcall hST
        rename_i wsS mlS hwsSl hpermS
        fsteps_nogrp
        fcall hCZ
        rename_i rZero hrZero01 hzeroOk
        fsteps
        tactic =>
          rename_i hrLNe _ hrRNe _ hrHNe
          have hrL1 : rL = 1#64 := hrL01.resolve_left hrLNe
          have hrR1 : rR = 1#64 := hrR01.resolve_left hrRNe
          have hrH1 : rH = 1#64 := hrH01.resolve_left hrHNe
          obtain ⟨haccLCap, hposLLe, lhsProds, hparseL, hevalL⟩ := hLhsOk hrL1
          obtain ⟨haccRCap, hposRLe, rhsProds, hparseR, hevalR⟩ := hRhsOk hrR1
          obtain ⟨haccHCap, hposHLe, hyps, hparseH, hevalH⟩ := hHypOk hrH1
          have hposEnd : posH.toNat = ps.length := by wnf_omega
          rw [hnlGet, show (6#64).toNat = 6 from rfl] at hparseL
          rw [hnrGet] at hparseR
          rw [hposEnd] at hparseH
          obtain ⟨ws', hws'l, hmOut⟩ := hrejoin wsS accH posH mlS
            (hwsSl.trans (hwsHl.trans (hwsRl.trans (hwsLl.trans htk0Len))))
            (by framecalc using hm)
          refine hQ rZero ws' mlS hws'l hrZero01 hmOut (fun hr1 => ?_)
          let probParsed : BvPolyProb :=
            ⟨w, (ps.getD 2 0#64).toNat, lhsProds, rhsProds, hyps⟩
          refine ⟨probParsed, ?_, ?_⟩
          · exact parseProbWords_of_parts hpsGe6 hmagGet rfl hvw rfl hmodeLe1 rfl rfl rfl
              hm1Ok hparseL hparseR hparseH
          · have hmode01 : probParsed.mode = 0 ∨ probParsed.mode = 1 :=
              match h2 : (ps.getD 2 0#64).toNat, hmodeLe1 with
              | 0, _ => Or.inl h2
              | 1, _ => Or.inr h2
              | m + 2, hle => absurd hle (Nat.not_le_of_lt (Nat.lt_of_lt_of_le
                  (by decide : 1 < 2) (Nat.le_add_left 2 m)))
            refine ⟨hvw, hmode01, fun hm1 => ?_,
              termsSlice wsH cap.toNat 0 accH.toNat, fun env hhz => ?_,
              termsSlice wsS cap.toNat 0 accH.toNat, hpermS, hzeroOk hr1⟩
            · obtain ⟨hl0, hr0⟩ := hm1Ok hm1
              rw [hl0] at hparseL
              rw [hr0] at hparseR
              simp only [parsePairsAt, Option.some.injEq, Prod.mk.injEq] at hparseL hparseR
              exact ⟨hparseL.1.symm, hparseR.1.symm⟩
            · rw [hevalH w hwLe64 env hhz, hevalR w hwLe64 env, hevalL w hwLe64 env]
              have htkSlice : termsSlice (ws0.take (6 * cap.toNat)) cap.toNat 0 acc0.toNat =
                  termsSlice ws0 cap.toNat 0 acc0.toNat := by
                unfold termsSlice
                apply List.map_congr_left
                intro k hk
                rw [List.mem_range] at hk
                unfold termAt
                simp only [List.getD_eq_getElem?_getD, Nat.zero_add]
                have hkCap : k < cap.toNat := Nat.lt_of_lt_of_le hk hacc0Cap
                have hk0 : k < 6 * cap.toNat := Nat.lt_of_lt_of_le hkCap
                  (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
                    (Nat.mul_le_mul_right _ (by decide : 1 ≤ 6)))
                have hk1 : cap.toNat + k < 6 * cap.toNat := Nat.lt_of_lt_of_le
                  (Nat.add_lt_add_left hkCap cap.toNat)
                  (Nat.le_trans (Nat.le_of_eq (Nat.two_mul _).symm)
                    (Nat.mul_le_mul_right _ (by decide : 2 ≤ 6)))
                have hk2 : 2 * cap.toNat + k < 6 * cap.toNat := Nat.lt_of_lt_of_le
                  (Nat.add_lt_add_left hkCap (2 * cap.toNat))
                  (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul 2 _).symm)
                    (Nat.mul_le_mul_right _ (by decide : 3 ≤ 6)))
                rw [List.getElem?_take_of_lt hk0, List.getElem?_take_of_lt hk1,
                    List.getElem?_take_of_lt hk2]
              rw [htkSlice]
              have h0 := heval0 w hvw env
              rw [hmodeGet] at h0
              have h1t : BitVec.truncate w 1 = 1#w := truncate_one (validWidth_pos hvw)
              have hm1t : BitVec.truncate w 18446744073709551615 = -(1#w) :=
                truncate_neg_one hwLe64
              rw [h0, h1t, BitVec.one_mul, hm1t, BitVec.neg_mul, BitVec.one_mul,
                  BitVec.sub_eq_add_neg]

/-- `bvpoly_check_bytes` satisfies `checkBytesSpec`. -/
public theorem bvpoly_check_bytes_wp (Γ : Env)
    (hCW : Γ.Has "bvpoly_check_words" checkWordsSpec) :
    ∀ xs m Q X, checkBytesSpec xs m Q X → Func.wp Γ bvpoly_check_bytes_body xs m Q X := by
  rintro ⟨prob, plen, cert, clen, work, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hpl, hcl, hwl, hplLt, hclLt, hwlLt, hQ⟩
  change BitVec 64 at prob plen cert clen work wlen
  unfold Func.wp bvpoly_check_bytes_body
  have hzero : Q (0#64, ()) mem :=
    hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => absurd h (by decide))
  sym =>
    fsteps_nogrp
    · tactic => exact hzero
    · tactic => exact hzero
    · tactic => exact hzero
    · tactic => exact hzero
    · tactic => exact hzero
    · tactic => exact hzero
    · ftactic =>
        rename_i hpMod hcMod hpSmall hcSmall hwSmall
        have hpMod8 : pb.length % 8 = 0 := hpl ▸ Common.toNat_mod8_of_and7 plen hpMod
        have hcMod8 : cb.length % 8 = 0 := hcl ▸ Common.toNat_mod8_of_and7 clen hcMod
        have hpLt32 : pb.length < 2 ^ 32 := hpl ▸ by wnf_omega
        have hcLt32 : cb.length < 2 ^ 32 := hcl ▸ by wnf_omega
        have hwLt32 : wb.length < 2 ^ 32 := hwl ▸ by wnf_omega
        have hp8 : pb.length = 8 * (pb.length / 8) :=
          (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hpMod8)).symm
        have hc8 : cb.length = 8 * (cb.length / 8) :=
          (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hcMod8)).symm
        obtain ⟨ps, hpsLen, hpsBytes⟩ := exists_words64 (pb.length / 8) pb hp8
        obtain ⟨cs, hcsLen, hcsBytes⟩ := exists_words64 (cb.length / 8) cb hc8
        let capNat := wb.length / 64
        have hcapEq : (wlen >>> (6 : BitVec 64)).toNat = capNat := by
          rw [toNat_shr6, hwl]
        have hcapPos : 0 < capNat :=
          Nat.pos_of_ne_zero (fun h => hc (BitVec.eq_of_toNat_eq (hcapEq.trans h)))
        have h48Le : 48 * capNat + 16 ≤ wb.length := Nat.le_trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hcapPos) (48 * capNat))
          (Nat.le_trans (Nat.le_of_eq (Nat.add_mul 48 16 capNat).symm)
            (Nat.mul_div_le wb.length 64))
        have hpreEq : 8 * (6 * capNat + 2) = 48 * capNat + 16 := by
          rw [Nat.mul_add, ← Nat.mul_assoc]
        obtain ⟨ws, hwsLen, hwsBytes⟩ :=
          exists_words64 (6 * capNat + 2) (wb.take (48 * capNat + 16))
            (by rw [List.length_take_of_le h48Le, hpreEq])
        have hwbFit : wb.length ≤ 2 ^ 64 :=
          Nat.le_of_lt (Nat.lt_trans hwlLt (by decide))
        have hpsFit : 8 * ps.length ≤ 2 ^ 64 := by
          rw [hpsLen, ← hp8]; exact Nat.le_of_lt (Nat.lt_trans hplLt (by decide))
        have hcsFit : 8 * cs.length ≤ 2 ^ 64 := by
          rw [hcsLen, ← hc8]; exact Nat.le_of_lt (Nat.lt_trans hclLt (by decide))
        have hwsFit : 8 * ws.length ≤ 2 ^ 64 := by
          rw [hwsLen, hpreEq]; exact Nat.le_trans h48Le hwbFit
        have hps30 : ps.length < 2 ^ 30 := Nat.lt_trans (Nat.lt_of_mul_lt_mul_left
          (show 8 * ps.length < 8 * 2 ^ 29 by rw [hpsLen, ← hp8]; exact hpLt32)) (by decide)
        have hcs30 : cs.length < 2 ^ 30 := Nat.lt_trans (Nat.lt_of_mul_lt_mul_left
          (show 8 * cs.length < 8 * 2 ^ 29 by rw [hcsLen, ← hc8]; exact hcLt32)) (by decide)
        have hcap30 : capNat < 2 ^ 30 := Nat.lt_trans (Nat.lt_of_mul_lt_mul_left
          (show 64 * capNat < 64 * 2 ^ 26 by
            exact Nat.lt_of_le_of_lt (Nat.mul_div_le wb.length 64) hwLt32)) (by decide)
        have hwbSplit := Common.bytes_split_at work wb (48 * capNat + 16) h48Le hwbFit
        have hmArr : (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆
            array (t := i64) work ws ⋆
            (bytes (work + BitVec.ofNat 64 (48 * capNat + 16))
              (wb.drop (48 * capNat + 16)) ⋆ R)) mem := by
          rw [array64_eq_bytes prob ps hpsFit, array64_eq_bytes cert cs hcsFit,
              array64_eq_bytes work ws hwsFit, hpsBytes, hcsBytes, hwsBytes]
          rw [hwbSplit] at hm
          framecalc using hm
        have hpw : (plen >>> (3 : BitVec 64)).toNat = ps.length := by
          rw [toNat_shr3, hpl, hpsLen]
        have hcw : (clen >>> (3 : BitVec 64)).toNat = cs.length := by
          rw [toNat_shr3, hcl, hcsLen]
        sym =>
          fcall hCW using hmArr
          rename_i r ws' ml' hws'l hr01 hvalid
          fsteps
          tactic =>
            let wb' := bytesOf (t := i64) ws' ++ wb.drop (48 * capNat + 16)
            have hlenPre : (bytesOf (t := i64) ws').length = 48 * capNat + 16 := by
              rw [bytesOf64_length, hws'l, hwsLen, hpreEq]
            have hwb'Len : wb'.length = wb.length := by
              rw [List.length_append, hlenPre, List.length_drop, Nat.add_sub_of_le h48Le]
            have hmOut : (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb' ⋆ R) ml' := by
              have hbw' := eq_append_At work (bytesOf (t := i64) ws') (wb.drop (48 * capNat + 16))
                (by rw [hlenPre, List.length_drop, Nat.add_sub_of_le h48Le]; exact hwbFit)
              rw [hlenPre] at hbw'
              have hwb'Eq : bytes work wb' =
                  (array (t := i64) work ws' ⋆
                    bytes (work + BitVec.ofNat 64 (48 * capNat + 16))
                      (wb.drop (48 * capNat + 16))) := by
                rw [array64_eq_bytes work ws' (hws'l ▸ hwsFit)]
                exact hbw'
              rw [hwb'Eq, ← hpsBytes, ← array64_eq_bytes prob ps hpsFit,
                  ← hcsBytes, ← array64_eq_bytes cert cs hcsFit]
              framecalc
            refine hQ r wb' ml' hwb'Len hr01 hmOut (fun hr1 => ?_)
            obtain ⟨p, hp, hv⟩ := hvalid hr1
            exact ⟨ps, p, hpsBytes, hp, hv⟩

/-! ## 3. Contract Environment & Module Verification -/

/-- Contract environment binding all 16 functions of `bvpoly_module`. -/
@[expose] public def bvPolyEnv : Env
  | name, [.bits 64], [.bits 64] =>
    match name with
    | "bvpoly_width_mask" => widthMaskSpec
    | _ => fun _ _ _ _ => False
  | name, [.bits 64, .bits 64, .bits 64], [.bits 64] =>
    match name with
    | "bvpoly_sort" => sortSpec
    | "bvpoly_poly_end" => polyEndSpec
    | "bvpoly_mode_ok" => modeOkSpec
    | "bvpoly_init_acc" => initAccSpec
    | _ => fun _ _ _ _ => False
  | name, [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    match name with
    | "bvpoly_monom_le" => monomLeSpec
    | "bvpoly_check_zero" => checkZeroSpec
    | _ => fun _ _ _ _ => False
  | name, [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    match name with
    | "bvpoly_merge_pass" => mergePassSpec
    | _ => fun _ _ _ _ => False
  | name, [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    match name with
    | "bvpoly_copy_range" => copyRangeSpec
    | "bvpoly_merge_run" => mergeRunSpec
    | "bvpoly_mul_row" => mulRowSpec
    | "bvpoly_mul_acc" => mulAccSpec
    | "bvpoly_acc_pairs" => accPairsSpec
    | "bvpoly_acc_hyps" => accHypsSpec
    | "bvpoly_check_words" => checkWordsSpec
    | "bvpoly_check_bytes" => checkBytesSpec
    | _ => fun _ _ _ _ => False
  | _, _, _ => fun _ _ _ _ => False

private theorem bvpoly_module_acyclic : bvpoly_module.checkAcyclic = true := by t_kernel_rfl

/-- Every function of `bvpoly_module` is well formed and satisfies its contract (`<= std3`). -/
public theorem bvPolyModule_ok : ModuleOk bvPolyEnv bvpoly_module := by
  refine Module.moduleOk_of_checkAcyclic bvpoly_module_acyclic (fun fn hfn => ?_)
    (fun fn hfn => ?_)
  · simp only [bvpoly_module, bvpoly_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact bvpoly_copy_range_wf
    · exact bvpoly_monom_le_wf
    · exact bvpoly_merge_run_wf
    · exact bvpoly_merge_pass_wf
    · exact bvpoly_sort_wf
    · exact bvpoly_check_zero_wf
    · exact bvpoly_poly_end_wf
    · exact bvpoly_mul_row_wf
    · exact bvpoly_mul_acc_wf
    · exact bvpoly_width_mask_wf
    · exact bvpoly_mode_ok_wf
    · exact bvpoly_init_acc_wf
    · exact bvpoly_acc_pairs_wf
    · exact bvpoly_acc_hyps_wf
    · exact bvpoly_check_words_wf
    · exact bvpoly_check_bytes_wf
  · simp only [bvpoly_module, bvpoly_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact bvpoly_copy_range_wp bvPolyEnv
    · exact bvpoly_monom_le_wp bvPolyEnv
    · exact bvpoly_merge_run_wp bvPolyEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact bvpoly_merge_pass_wp bvPolyEnv (fun _ _ _ _ h => h)
    · exact bvpoly_sort_wp bvPolyEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact bvpoly_check_zero_wp bvPolyEnv
    · exact bvpoly_poly_end_wp bvPolyEnv
    · exact bvpoly_mul_row_wp bvPolyEnv
    · exact bvpoly_mul_acc_wp bvPolyEnv (fun _ _ _ _ h => h)
    · exact bvpoly_width_mask_wp bvPolyEnv
    · exact bvpoly_mode_ok_wp bvPolyEnv
    · exact bvpoly_init_acc_wp bvPolyEnv
    · exact bvpoly_acc_pairs_wp bvPolyEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact bvpoly_acc_hyps_wp bvPolyEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact bvpoly_check_words_wp bvPolyEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h)
    · exact bvpoly_check_bytes_wp bvPolyEnv (fun _ _ _ _ h => h)

end LeanQbe.T.Examples.GrindCheckers.BvPoly
