/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Universal `∀ bs : List UInt8` SingleFile Binary Decoder WPs — Part 3
(`SingleFile/UnivDecodeHelpersWp3`)

Architecture-free (`0` ISA imports, `XPost := False`, `set_option framecalc.check true`,
`<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`) universal `∀ bs : List UInt8` WPs for:
1. `lk_sf_dec_nat_limbs_expr_univ_wp` (arbitrary multi-limb `Nat` literals `nl ≤ 4096`)
2. `lk_sf_dec_expr_one_univ_wp` (ALL 12 `Expr` tags `0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, else`)
3. `lk_sf_dec_exprs_univ_wp` (full bottom-up expression table loop)
4. `lk_sf_dec_hints_univ_wp`, `lk_sf_dec_cval_univ_wp`, `lk_sf_dec_indtype_univ_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp3

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp2
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDecodeHelpersWp3 leaked arch imports: {arch.toList}"

public section

/-! ## 1. Universal `∀ bs` Multi-Limb Nat Literal Decoder (`lk_sf_dec_nat_limbs_expr`) -/

@[expose] def univDecNatLimbsExprSpec (M : DecodeModel) : Spec [i64, i64] [i64] :=
  fun (rt, c, ()) m Q _ =>
    ∃ (buf : BitVec 64) (bs : List UInt8) (pos : Nat) (pad : BitVec 32)
      (st : M.St) (roots : Bag) (R : Mem 64 → Prop),
      pos ≤ bs.length ∧ bs.length < 2 ^ 64 ∧
      (M.inv rt st roots ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
        bytes buf bs ⋆ R) m ∧
      ∀ (ex : BitVec 64) (pos' : Nat) (err' : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
        pos' ≤ bs.length → M.PreservesRoots st st' roots →
        (M.inv rt st' (bagAdd extra roots) ⋆
          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
          bytes buf bs ⋆ R) m' →
        (ex ≠ 0#64 → err' = 0#32 ∧ extra = bagSingle ex ∧
          ∃ (nl : Nat) (bs1 : List UInt8) (ls : List Nat),
            nl ≤ 4096 ∧
            univDecU32 (bs.drop pos) = some (nl, bs1) ∧
            univDecLimbsAux nl bs1 = some (ls, bs.drop pos') ∧
            M.denExpr st' ex (.lit (.natVal (univLimbsToNat ls)))) →
        Q (ex, ()) m'

theorem univDecNatLimbsExprSpec_mono (M : DecodeModel) :
    SfSpecMono (univDecNatLimbsExprSpec M) := by
  rintro ⟨rt, c, ⟨⟩⟩ m Q1 Q2 _ _ ⟨buf, bs, pos, pad, st, roots, R, hp, hf, hm, hk⟩ imp
  exact ⟨buf, bs, pos, pad, st, roots, R, hp, hf, hm,
    fun ex pos' err' st' exB m' a b c d => imp _ _ (hk ex pos' err' st' exB m' a b c d)⟩

private theorem univDecLimbsAux_concat :
    ∀ (k1 k2 : Nat) (bs0 bs1 bs2 : List UInt8) (l1 l2 : List Nat),
      univDecLimbsAux k1 bs0 = some (l1, bs1) →
      univDecLimbsAux k2 bs1 = some (l2, bs2) →
      univDecLimbsAux (k1 + k2) bs0 = some (l1 ++ l2, bs2)
  | 0, k2, bs0, bs1, bs2, l1, l2, h1, h2 => by
    simp only [univDecLimbsAux, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩; simpa using h2
  | k1 + 1, k2, bs0, bs1, bs2, l1, l2, h1, h2 => by
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega]
    dsimp only [univDecLimbsAux, bind, Option.bind] at h1 ⊢
    cases hu : univDecU64 bs0 with
    | none => rw [hu] at h1; cases h1
    | some p1 =>
      rw [hu] at h1; dsimp only at h1 ⊢
      cases hr : univDecLimbsAux k1 p1.2 with
      | none => rw [hr] at h1; cases h1
      | some p2 =>
        rw [hr] at h1; dsimp only at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        rw [univDecLimbsAux_concat k1 k2 p1.2 p2.2 bs2 p2.1 l2 hr h2]
        rfl

theorem lk_sf_dec_nat_limbs_expr_univ_wp (M : DecodeModel) (Γ : Env)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hU64 : Γ.Has "lk_sf_cur_u64" univCurU64Spec)
    (hB : DecodeBaseSpecs M Γ) :
    ∀ xs m Q X, univDecNatLimbsExprSpec M xs m Q X →
      Func.wp Γ lk_sf_dec_nat_limbs_expr.body xs m Q X := by
  dsimp [lk_sf_dec_nat_limbs_expr]
  rintro ⟨rt, c, ⟨⟩⟩ m Q X ⟨buf, bs, pos, pad, st, roots, R, hpos, hfit, hm, hk⟩
  unfold Func.wp lk_sf_dec_nat_limbs_expr_body
  refine sf_wp_call_m hU32 univCurU32Spec_mono
    ⟨buf, bs, pos, 0#32, pad, M.inv rt st roots ⋆ R, hpos, hfit, by framecalc using hm,
      fun nl32 pos1 err1 m1 hpos1 hm1 herr1 hu32 => ?_⟩ (fun _ _ h => h)
  let nl : BitVec 64 := nl32.setWidth 64
  have hnlNat : nl.toNat = nl32.toNat := by
    dsimp only [nl]
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans nl32.isLt (by decide))]
  have hsubPos : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pos1 =
      BitVec.ofNat 64 (bs.length - pos1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]; omega
  unfold sfCursorMem at hm1
  by_cases hbad : err1 ≠ 0#32 ∨ (4096#64 : BitVec 64).ult nl = true ∨
      (BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pos1).ult (nl <<< 3#64) = true
  · sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
      have hFail : _J () m1 := by
        apply hJ; sym => fsteps; ftactic =>
          exact hk 0#64 pos1 1#32 st bagEmpty _ hpos1 (DecodeModel.PreservesRoots.refl _ _)
            (by rw [bagAdd_empty_left]; unfold sfCursorMem; framecalc) (fun h => absurd rfl h)
      clear hJ
      rcases hbad with he | h1 | h2
      · sym => fsteps
      · by_cases he : err1 ≠ 0#32; · sym => fsteps
        have he0 : err1 = 0#32 := Classical.not_not.mp he; subst he0; sym => fsteps
      · by_cases he : err1 ≠ 0#32; · sym => fsteps
        have he0 : err1 = 0#32 := Classical.not_not.mp he; subst he0
        by_cases h1 : (4096#64 : BitVec 64).ult nl = true; · sym => fsteps
        have h1f : (4096#64 : BitVec 64).ult nl = false := Bool.eq_false_iff.mpr h1
        sym => fsteps
  · have ⟨he1n, hrest⟩ := not_or.mp hbad
    have ⟨hmax, hrem⟩ := not_or.mp hrest
    have he10 : err1 = 0#32 := Classical.not_not.mp he1n; subst he10
    have ⟨_, hu32Eq⟩ := hu32 rfl
    have hmaxF : (4096#64 : BitVec 64).ult nl = false := Bool.eq_false_iff.mpr hmax
    have hremF : (BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pos1).ult (nl <<< 3#64) = false :=
      Bool.eq_false_iff.mpr hrem
    have hnlLe : nl.toNat ≤ 4096 := by
      have : ¬ 4096 < nl.toNat := by simpa [BitVec.ult, decide_eq_true_eq] using hmaxF
      omega
    have hsh3 : nl <<< 3#64 = BitVec.ofNat 64 (nl.toNat * 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (3#64 : BitVec 64).toNat = 3 from rfl,
        Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hremGe : pos1 + nl.toNat * 8 ≤ bs.length := by
      rw [hsubPos, hsh3] at hremF
      have : ¬ bs.length - pos1 < nl.toNat * 8 := by
        simpa [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : bs.length - pos1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : nl.toNat * 8 < 2 ^ 64), decide_eq_true_eq] using hremF
      omega
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_Jnv, ⟨⟩⟩ ⟨hJnv, _⟩; dsimp only [Blocks.get] at hJnv
        have hAfterNv (nv : BitVec 64) (ls : List Nat) (pos2 : Nat) (st2 : M.St) (m2 : Mem 64)
            (hpos2 : pos2 ≤ bs.length) (hp2 : M.PreservesRoots st st2 roots)
            (hdenNv : M.denNat st2 nv (univLimbsToNat ls))
            (hdecL : univDecLimbsAux nl.toNat (bs.drop pos1) = some (ls, bs.drop pos2))
            (hm2 : (M.inv rt st2 (bagAdd (bagSingle nv) roots) ⋆
              sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos2) 0#32 pad ⋆
              bytes buf bs ⋆ R) m2) : _Jnv (nv, ()) m2 := by
          apply hJnv; clear hJnv
          sym => fsteps; ftactic =>
            refine sf_wp_call_m hB.hLitNat (lkCtor1ObjSpec_mono M _)
              ⟨st2, roots, .nat (univLimbsToNat ls), .lit (.natVal (univLimbsToNat ls)),
                sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos2) 0#32 pad ⋆
                bytes buf bs ⋆ R, ⟨_, rfl, rfl⟩, hdenNv, by framecalc using hm2,
                fun stO exO mO hpO hmO => ?_, fun lit st3 m3 hlitNe hp3 hdenLit hm3 => ?_⟩
              (fun _ _ h => h)
            · unfold sfCursorMem at hmO
              sym => fsteps; ftactic =>
                exact hk 0#64 pos2 2#32 stO exO _ hpos2 (hp2.trans hpO)
                  (by unfold sfCursorMem; framecalc) (fun h => absurd rfl h)
            · sym => fsteps; ftactic =>
                refine sf_wp_call_m hB.hExprLit (lkCtor1ObjSpec_mono M _)
                  ⟨st3, roots, .lit (.natVal (univLimbsToNat ls)),
                    .expr (.lit (.natVal (univLimbsToNat ls))),
                    sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos2) 0#32 pad ⋆
                    bytes buf bs ⋆ R, ⟨_, rfl, rfl⟩, hdenLit, hm3,
                    fun stO exO mO hpO hmO => ?_, fun ex st4 m4 hexNe hp4 hdenEx hm4 => ?_⟩
                  (fun _ _ h => h)
                · unfold sfCursorMem at hmO
                  sym => fsteps; ftactic =>
                    exact hk 0#64 pos2 2#32 stO exO _ hpos2 ((hp2.trans hp3).trans hpO)
                      (by unfold sfCursorMem; framecalc) (fun h => absurd rfl h)
                · sym => fsteps; ftactic =>
                    refine hk ex pos2 0#32 st4 (bagSingle ex) m4 hpos2 ((hp2.trans hp3).trans hp4)
                      (by framecalc using hm4)
                      fun _ => ⟨rfl, rfl, nl.toNat, bs.drop pos1, ls, hnlLe, ?_, hdecL, hdenEx⟩
                    rw [hnlNat]; exact hu32Eq
        clear hJnv
        by_cases hnlPos : 0 < nl.toNat
        · have hgt0 : (0#64 : BitVec 64).ult nl = true := by
            unfold BitVec.ult; change decide (0 < nl.toNat) = true; exact decide_eq_true hnlPos
          sym => fsteps; ftactic =>
            have hszPos : 0 < (nl <<< 3#64).toNat := by
              rw [hsh3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            refine sf_wp_call_m hB.hMal (mheapMallocObjSpec_mono M)
              ⟨hszPos, st, roots,
                sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) 0#32 pad ⋆
                bytes buf bs ⋆ R, by unfold sfCursorMem; framecalc using hm1,
                fun stO mO hpO hmO => ?_, fun lraw stM tokM mM hlrawNe hpM hliveM hneM hmM => ?_⟩
              (fun _ _ h => h)
            · clear hAfterNv; unfold sfCursorMem at hmO
              sym => fsteps; ftactic =>
                exact hk 0#64 pos1 2#32 stO bagEmpty _ hpos1 hpO
                  (by rw [bagAdd_empty_left]; unfold sfCursorMem; framecalc) (fun h => absurd rfl h)
            · have hshNat : (BitVec.setWidth 64 nl32 <<< (3 : Nat)).toNat = nl.toNat * 8 := by
                change (nl <<< 3#64).toNat = nl.toNat * 8
                rw [hsh3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hshNatBv : (BitVec.setWidth 64 nl32 <<< (3#64 : BitVec 64)).toNat =
                  nl.toNat * 8 := hshNat
              dsimp only [Arg.val, Prod.fst] at hliveM hmM
              try rw [hshNat] at hliveM hmM
              try rw [hshNatBv] at hliveM hmM
              obtain ⟨olds, hOldLen, hmArr⟩ := univ_region_to_array64 (base := lraw) (n := nl.toNat)
                (by omega) (R := M.inv rt stM roots ⋆ M.rawSlack lraw (nl.toNat * 8) tokM ⋆
                  sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) 0#32 pad ⋆
                  bytes buf bs ⋆ R) (m := mM) (by framecalc using hmM)
              clear hm1 hmM
              sym => fsteps_nogrp; ftactic =>
                refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
                  (fun k => (k, ())) (fun k => nl.toNat - k.toNat)
                  (fun k ml => ∃ (wsL : List (BitVec 64)),
                    k.toNat ≤ nl.toNat ∧ wsL.length = nl.toNat ∧
                    univDecLimbsAux k.toNat (bs.drop pos1) =
                      some ((wsL.take k.toNat).map BitVec.toNat, bs.drop (pos1 + k.toNat * 8)) ∧
                    (M.inv rt stM roots ⋆ array64 lraw wsL ⋆
                      M.rawSlack lraw (nl.toNat * 8) tokM ⋆
                      sfCursorMem c buf (BitVec.ofNat 64 bs.length)
                        (BitVec.ofNat 64 (pos1 + k.toNat * 8)) 0#32 pad ⋆
                      bytes buf bs ⋆ R) ml)
                  (fun _L hL => by
                    dsimp only [wp, vals, Arg.val]
                    exact hL 0#64 mM ⟨olds, Nat.zero_le _, hOldLen, by simp [univDecLimbsAux],
                      by framecalc using hmArr⟩)
                  fun _L k ml ⟨wsL, hkle, hwLen, hdecK, hml⟩ ih => ?_
                dsimp only [Blocks.get] at hkle hwLen hdecK hml ⊢
                by_cases hklt : k.toNat < nl.toNat
                · have hultK : k.ult nl = true := by simp [BitVec.ult, hklt]
                  have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  have hm8k : k * 8#64 = BitVec.ofNat 64 (k.toNat * 8) :=
                    sfBv64MulEq k 8 (by decide) (by omega)
                  sym => fsteps; ftactic =>
                    refine sf_wp_call_m hU64 univCurU64Spec_mono
                      ⟨buf, bs, pos1 + k.toNat * 8, 0#32, pad,
                        M.inv rt stM roots ⋆ array64 lraw wsL ⋆
                        M.rawSlack lraw (nl.toNat * 8) tokM ⋆ R,
                        by omega, hfit, by framecalc using hml,
                        fun w posW errW mW hposW hmW herrW hu64 => ?_⟩ (fun _ _ h => h)
                    have heW : errW = 0#32 := herrW.mpr ⟨rfl, by omega⟩
                    subst heW
                    obtain ⟨hposWEq, hu64Eq⟩ := hu64 rfl
                    have hcell := univ_array64_cell_at (xs := wsL) (i := k.toNat)
                      (by omega) (by omega)
                      (R := M.inv rt stM roots ⋆ M.rawSlack lraw (nl.toNat * 8) tokM ⋆
                        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posW)
                          0#32 pad ⋆ bytes buf bs ⋆ R) (m := mW) (by framecalc using hmW)
                    rw [← hm8k] at hcell
                    have hNext : ∃ _ : Unit, ∀ y my, nl.toNat - y.toNat < nl.toNat - k.toNat →
                        (∃ wsY : List (BitVec 64), y.toNat ≤ nl.toNat ∧ wsY.length = nl.toNat ∧
                          univDecLimbsAux y.toNat (bs.drop pos1) =
                            some ((wsY.take y.toNat).map BitVec.toNat,
                              bs.drop (pos1 + y.toNat * 8)) ∧
                          (M.inv rt stM roots ⋆ array64 lraw wsY ⋆
                            M.rawSlack lraw (nl.toNat * 8) tokM ⋆
                            sfCursorMem c buf (BitVec.ofNat 64 bs.length)
                              (BitVec.ofNat 64 (pos1 + y.toNat * 8)) 0#32 pad ⋆
                            bytes buf bs ⋆ R) my) → _L (y, ()) my := ⟨(), ih⟩
                    clear ih hml hmW
                    sym => fsteps; ftactic =>
                      rename_i mW2 hmW2
                      rcases hNext with ⟨_, hNext⟩
                      have hset := univ_array64_set_at (xs := wsL) (i := k.toNat) (v := w)
                        (by omega) (by omega)
                        (R := M.inv rt stM roots ⋆ M.rawSlack lraw (nl.toNat * 8) tokM ⋆
                          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posW)
                            0#32 pad ⋆ bytes buf bs ⋆ R) (m := mW2)
                            (by rw [← hm8k]; framecalc using hmW2)
                      have htkSet : (wsL.set k.toNat w).take (k.toNat + 1) =
                          wsL.take k.toNat ++ [w] := by
                        apply List.ext_getElem (by simp; omega)
                        intro j hj1 _
                        simp only [List.getElem_take, List.getElem_append]
                        by_cases hj : j < k.toNat
                        · rw [List.getElem_set_ne (by omega : k.toNat ≠ j)]
                          simp [List.length_take_of_le (by omega : k.toNat ≤ wsL.length), hj]
                        · have hjEq : j = k.toNat := by simp at hj1; omega
                          subst hjEq
                          simp [List.length_take_of_le (by omega : k.toNat ≤ wsL.length)]
                      have hdec1 : univDecLimbsAux 1 (bs.drop (pos1 + k.toNat * 8)) =
                          some ([w.toNat], bs.drop (pos1 + (k.toNat + 1) * 8)) := by
                        dsimp only [univDecLimbsAux, bind, Option.bind]
                        rw [hu64Eq, hposWEq, show pos1 + k.toNat * 8 + 8 = pos1 + (k.toNat + 1) * 8
                          by omega]
                      have hdecNext : univDecLimbsAux (k.toNat + 1) (bs.drop pos1) =
                          some (((wsL.set k.toNat w).take (k.toNat + 1)).map BitVec.toNat,
                            bs.drop (pos1 + (k.toNat + 1) * 8)) := by
                        rw [htkSet, List.map_append]
                        exact univDecLimbsAux_concat k.toNat 1 (bs.drop pos1)
                          (bs.drop (pos1 + k.toNat * 8)) (bs.drop (pos1 + (k.toNat + 1) * 8))
                          ((wsL.take k.toNat).map BitVec.toNat) [w.toNat] hdecK hdec1
                      refine hNext (k + 1#64) mW2 (by rw [hk1]; omega)
                        ⟨wsL.set k.toNat w, by rw [hk1]; omega, by simp [hwLen],
                          by rw [hk1]; exact hdecNext, ?_⟩
                      rw [hk1, show pos1 + (k.toNat + 1) * 8 = posW by omega]
                      framecalc using hset
                · have hultK : k.ult nl = false := by simp [BitVec.ult, hklt]
                  have hkEq : k.toNat = nl.toNat := by omega
                  rw [hkEq, List.take_of_length_le (by omega)] at hdecK
                  rw [hkEq] at hml; clear ih
                  sym => fsteps; ftactic =>
                    refine sf_wp_call_m hB.hMpzLimbs (lkAllocMpzLimbsObjSpec_mono M)
                      ⟨wsL, stM, roots,
                        M.rawSlack lraw (nl.toNat * 8) tokM ⋆
                        sfCursorMem c buf (BitVec.ofNat 64 bs.length)
                          (BitVec.ofNat 64 (pos1 + nl.toNat * 8)) 0#32 pad ⋆ bytes buf bs ⋆ R,
                        hwLen, by omega, by omega, by framecalc using hml,
                        fun stO exO mO hpO hmO => ?_, fun nv stA mA hnvNe hpA hdenNv hmA => ?_⟩
                      (fun _ _ h => h)
                    · clear hAfterNv
                      have hregO := univ_array64_to_region (base := lraw) (xs := wsL) (by omega)
                        (R := M.inv rt stO (bagAdd exO roots) ⋆
                          M.rawSlack lraw (nl.toNat * 8) tokM ⋆
                          sfCursorMem c buf (BitVec.ofNat 64 bs.length)
                            (BitVec.ofNat 64 (pos1 + nl.toNat * 8)) 0#32 pad ⋆ bytes buf bs ⋆ R)
                        (m := mO) (by framecalc using hmO)
                      rw [hwLen] at hregO
                      sym => fsteps; ftactic =>
                        refine sf_wp_call_m hB.hFree (mheapFreeObjSpec_mono M)
                          ⟨stO, bagAdd exO roots, nl.toNat * 8, tokM,
                            sfCursorMem c buf (BitVec.ofNat 64 bs.length)
                              (BitVec.ofNat 64 (pos1 + nl.toNat * 8)) 0#32 pad ⋆ bytes buf bs ⋆ R,
                            hpO.2 lraw _ tokM hliveM, by framecalc using hregO,
                            fun stF mF hpF hmF => ?_⟩ (fun _ _ h => h)
                        unfold sfCursorMem at hmF
                        sym => fsteps; ftactic =>
                          have hpAll : M.PreservesRoots st stF roots :=
                            ⟨fun q v hq hd => hpF.1 q v (bagAdd_pos_right hq)
                                ((hpM.trans hpO).1 q v hq hd),
                             fun q sz tk hl => hpF.2 q sz tk (hneM q sz tk hl)
                                ((hpM.trans hpO).2 q sz tk hl)⟩
                          exact hk 0#64 (pos1 + nl.toNat * 8) 2#32 stF exO _ hremGe hpAll
                            (by unfold sfCursorMem; framecalc) (fun h => absurd rfl h)
                    · have hregA := univ_array64_to_region (base := lraw) (xs := wsL) (by omega)
                        (R := M.inv rt stA (bagAdd (bagSingle nv) roots) ⋆
                          M.rawSlack lraw (nl.toNat * 8) tokM ⋆
                          sfCursorMem c buf (BitVec.ofNat 64 bs.length)
                            (BitVec.ofNat 64 (pos1 + nl.toNat * 8)) 0#32 pad ⋆ bytes buf bs ⋆ R)
                        (m := mA) (by framecalc using hmA)
                      rw [hwLen] at hregA
                      sym => fsteps; ftactic =>
                        refine sf_wp_call_m hB.hFree (mheapFreeObjSpec_mono M)
                          ⟨stA, bagAdd (bagSingle nv) roots, nl.toNat * 8, tokM,
                            sfCursorMem c buf (BitVec.ofNat 64 bs.length)
                              (BitVec.ofNat 64 (pos1 + nl.toNat * 8)) 0#32 pad ⋆ bytes buf bs ⋆ R,
                            hpA.2 lraw _ tokM hliveM, by framecalc using hregA,
                            fun stF mF hpF hmF => ?_⟩ (fun _ _ h => h)
                        have hpAll : M.PreservesRoots st stF roots :=
                          ⟨fun q v hq hd => hpF.1 q v (bagAdd_pos_right hq)
                              ((hpM.trans hpA).1 q v hq hd),
                           fun q sz tk hl => hpF.2 q sz tk (hneM q sz tk hl)
                              ((hpM.trans hpA).2 q sz tk hl)⟩
                        have hdenNvF := hpF.1 nv _ (bagAdd_pos_left (bagSingle_pos nv)) hdenNv
                        have hgo := hAfterNv nv (wsL.map BitVec.toNat) (pos1 + nl.toNat * 8) stF mF
                          hremGe hpAll hdenNvF hdecK (by framecalc using hmF)
                        clear hAfterNv; sym => fsteps
        · have hnl0 : nl = 0#64 := BitVec.eq_of_toNat_eq (by change nl.toNat = 0; omega)
          have hgt0 : (0#64 : BitVec 64).ult nl = false := by rw [hnl0]; rfl
          obtain ⟨st0, hp0, hden0, hm0⟩ := M.scalar_intro rt st roots 1#64 (.nat 0)
            (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) 0#32 pad ⋆
             bytes buf bs ⋆ R) m1 LkDecScalarVal.natZero
            (by unfold sfCursorMem; framecalc using hm1)
          have hdec0 : univDecLimbsAux nl.toNat (bs.drop pos1) = some ([], bs.drop pos1) := by
            rw [hnl0]; rfl
          have hgo := hAfterNv 1#64 [] pos1 st0 m1 hpos1 hp0 hden0 hdec0 (by framecalc using hm0)
          clear hAfterNv; sym => fsteps

/-! ## 2. Universal `∀ bs` Hints, ConstantVal, & InductiveType Decoders -/

/-- Universal `∀ bs : List UInt8` soundness contract for `lk_sf_dec_hints(rt, c)`. -/
@[expose] def univDecHintsSpec (M : DecodeModel) : Spec [i64, i64] [i64] :=
  fun (rt, c, ()) m Q _ =>
    ∃ (buf : BitVec 64) (bs : List UInt8) (pos : Nat) (pad : BitVec 32)
      (st : M.St) (roots : Bag) (R : Mem 64 → Prop),
      pos ≤ bs.length ∧ bs.length < 2 ^ 64 ∧
      (M.inv rt st roots ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
        bytes buf bs ⋆ R) m ∧
      ∀ (h : BitVec 64) (pos' : Nat) (err' : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
        pos' ≤ bs.length → M.PreservesRoots st st' roots →
        (M.inv rt st' (bagAdd extra roots) ⋆
          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
          bytes buf bs ⋆ R) m' →
        (h ≠ 0#64 → err' = 0#32 ∧ extra = bagSingle h ∧
          ∃ rh, univDecHints (bs.drop pos) = some (rh, bs.drop pos') ∧ M.den st' h (.hints rh)) →
        Q (h, ()) m'

theorem univDecHintsSpec_mono (M : DecodeModel) : SfSpecMono (univDecHintsSpec M) := by
  rintro ⟨rt, c, ⟨⟩⟩ m Q1 Q2 _ _ ⟨buf, bs, pos, pad, st, roots, R, hp, hf, hm, hk⟩ imp
  exact ⟨buf, bs, pos, pad, st, roots, R, hp, hf, hm,
    fun h pos' err' st' ex m' a b c d => imp _ _ (hk h pos' err' st' ex m' a b c d)⟩

theorem lk_sf_dec_hints_univ_wp (M : DecodeModel) (Γ : Env)
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hB : DecodeBaseSpecs M Γ) :
    ∀ xs m Q X, univDecHintsSpec M xs m Q X →
      Func.wp Γ lk_sf_dec_hints.body xs m Q X := by
  rintro ⟨rt, c, ⟨⟩⟩ m Q X ⟨buf, bs, pos, pad, st, roots, R, hpos, hfit, hm, hk⟩
  refine lk_sf_dec_hints_wp Γ univCurU8Spec_mono univCurU32Spec_mono (lkRhRegularObjSpec_mono M)
    hU8 hU32 hB.hRhOpaque hB.hRhAbbrev hB.hRhRegular (rt, c, ()) m Q X ?_
  dsimp only [lkSfDecHintsSpec]
  refine ⟨buf, bs, pos, 0#32, pad, M.inv rt st roots ⋆ R, hpos, hfit, by framecalc using hm,
    fun hk32 pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  refine ⟨buf, bs, pos1, err1, pad, M.inv rt st roots ⋆ R, hpos1, hfit, hm1,
    fun hh32 pos2 err2 m2 hpos2 hm2 herr2 hu32 => ?_⟩
  unfold sfCursorMem at hm2
  refine ⟨err2, _, by framecalc using hm2, ?_⟩
  by_cases he2 : err2 ≠ 0#32
  · rw [ite_eq_left he2]
    exact hk 0#64 pos2 err2 st bagEmpty m2 hpos2 (DecodeModel.PreservesRoots.refl _ _)
      (by rw [bagAdd_empty_left]; unfold sfCursorMem; framecalc using hm2) (fun h => absurd rfl h)
  · rw [ite_eq_right he2]
    have he20 : err2 = 0#32 := Classical.not_not.mp he2; subst he20
    have ⟨he10, _⟩ := herr2.mp rfl
    have ⟨_, hu8Eq⟩ := hu8 he10
    have ⟨_, hu32Eq⟩ := hu32 rfl
    by_cases h0 : hk32 = 0#32
    · rw [ite_eq_left h0]; subst h0
      obtain ⟨st', hp', hden', hm'⟩ := M.scalar_intro rt st roots 1#64 (.hints .opaqueHint)
        (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos2) 0#32 pad ⋆
          bytes buf bs ⋆ R) m2 LkDecScalarVal.rhOpaque (by unfold sfCursorMem; framecalc using hm2)
      refine hk 1#64 pos2 0#32 st' (bagSingle 1#64) m2 hpos2 hp' (by framecalc using hm')
        fun _ => ⟨rfl, rfl, .opaqueHint, ?_, hden'⟩
      dsimp only [univDecHints, bind, Option.bind]; rw [hu8Eq]; dsimp only; rw [hu32Eq]; rfl
    · rw [ite_eq_right h0]
      by_cases h1 : hk32 = 1#32
      · rw [ite_eq_left h1]; subst h1
        obtain ⟨st', hp', hden', hm'⟩ := M.scalar_intro rt st roots 3#64 (.hints .abbrevHint)
          (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos2) 0#32 pad ⋆
            bytes buf bs ⋆ R) m2 LkDecScalarVal.rhAbbrev
            (by unfold sfCursorMem; framecalc using hm2)
        refine hk 3#64 pos2 0#32 st' (bagSingle 3#64) m2 hpos2 hp' (by framecalc using hm')
          fun _ => ⟨rfl, rfl, .abbrevHint, ?_, hden'⟩
        dsimp only [univDecHints, bind, Option.bind]; rw [hu8Eq]; dsimp only; rw [hu32Eq]; rfl
      · rw [ite_eq_right h1]
        by_cases h2 : hk32 = 2#32
        · rw [ite_eq_left h2]; subst h2
          refine ⟨st, roots,
            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos2) 0#32 pad ⋆
            bytes buf bs ⋆ R, by unfold sfCursorMem; framecalc using hm2,
            fun stO exO mO hpO hmO => ?_, fun o st3 m3 hoNe hp3 hdenO hm3 => ?_⟩
          · dsimp only; rw [ite_eq_left rfl]; unfold sfCursorMem at hmO
            refine ⟨0#32, _, by framecalc using hmO, fun m4 hm4 => ?_⟩
            exact hk 0#64 pos2 2#32 stO exO m4 hpos2 hpO
              (by unfold sfCursorMem; framecalc using hm4) (fun h => absurd rfl h)
          · dsimp only; rw [ite_eq_right hoNe]
            refine hk o pos2 0#32 st3 (bagSingle o) m3 hpos2 hp3 (by framecalc using hm3)
              fun _ => ⟨rfl, rfl, .regularHint hh32, ?_, hdenO⟩
            dsimp only [univDecHints, bind, Option.bind]; rw [hu8Eq]; dsimp only; rw [hu32Eq]
            dsimp only; simp
        · rw [ite_eq_right h2]
          intro m3 hm3
          exact hk 0#64 pos2 1#32 st bagEmpty m3 hpos2 (DecodeModel.PreservesRoots.refl _ _)
            (by rw [bagAdd_empty_left]; unfold sfCursorMem; framecalc using hm3)
            (fun h => absurd rfl h)

/-- Universal `∀ bs : List UInt8` soundness contract for `lk_sf_dec_cval(rt, c, tbl)`. -/
@[expose] def univDecCvalSpec (M : DecodeModel) : Spec [i64, i64, i64] [i64] :=
  fun (rt, c, tbl, ()) m Q _ =>
    ∃ (buf : BitVec 64) (bs : List UInt8) (pos : Nat) (pad : BitVec 32)
      (st : M.St) (np nn lp nl ep ne : BitVec 64)
      (nps eps : List (BitVec 64)) (nvs : Array LkName) (evs : Array LkExpr)
      (roots : Bag) (R : Mem 64 → Prop),
      pos ≤ bs.length ∧ bs.length < 2 ^ 64 ∧
      nn.toNat * 8 < 2 ^ 64 ∧ ne.toNat * 8 < 2 ^ 64 ∧
      nps.length = nn.toNat ∧ nvs.size = nn.toNat ∧
      eps.length = ne.toNat ∧ evs.size = ne.toNat ∧
      TableDen M st nps nvs LkDecVal.name ∧ TableDen M st eps evs LkDecVal.expr ∧
      (∀ q, 0 < bagOfNzList nps q → 0 < roots q) ∧
      (∀ q, 0 < bagOfNzList eps q → 0 < roots q) ∧
      (M.inv rt st roots ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
        bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
        array64 np nps ⋆ array64 ep eps ⋆ R) m ∧
      ∀ (cv : BitVec 64) (pos' : Nat) (err' : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
        pos' ≤ bs.length → M.PreservesRoots st st' roots →
        (M.inv rt st' (bagAdd extra roots) ⋆
          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
          bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
          array64 np nps ⋆ array64 ep eps ⋆ R) m' →
        (cv ≠ 0#64 → err' = 0#32 ∧ extra = bagSingle cv ∧
          ∃ cvM, univDecCval nvs evs (bs.drop pos) = some (cvM, bs.drop pos') ∧
            M.den st' cv (.cval cvM)) →
        Q (cv, ()) m'

theorem univDecCvalSpec_mono (M : DecodeModel) : SfSpecMono (univDecCvalSpec M) := by
  rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, roots, R,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hk⟩ imp
  exact ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, roots, R,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm,
    fun cv pos' err' st' ex m' a b c d => imp _ _ (hk cv pos' err' st' ex m' a b c d)⟩

theorem lk_sf_dec_cval_univ_wp (M : DecodeModel) (Γ : Env)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hIdx : Γ.Has "lk_sf_dec_idx_list" (univDecIdxListSpec M))
    (hB : DecodeBaseSpecs M Γ) :
    ∀ xs m Q X, univDecCvalSpec M xs m Q X →
      Func.wp Γ lk_sf_dec_cval.body xs m Q X := by
  dsimp [lk_sf_dec_cval]
  rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q X
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, roots, R,
     hpos, hfit, hfitN, hfitE, hlenN, hszN, hlenE, hszE, htdN, htdE, hsubN, hsubE, hm, hk⟩
  unfold Func.wp lk_sf_dec_cval_body
  let Ftbl := lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆ array64 ep eps ⋆ R
  refine sf_wp_call_m hU32 univCurU32Spec_mono
    ⟨buf, bs, pos, 0#32, pad, M.inv rt st roots ⋆ Ftbl, hpos, hfit,
      by dsimp only [Ftbl]; framecalc using hm, fun ni32 pos1 err1 m1 hpos1 hm1 herr1 hu32n => ?_⟩
    (fun _ _ h => h)
  let ni : BitVec 64 := ni32.setWidth 64
  have hniNat : ni.toNat = ni32.toNat := by
    dsimp only [ni]
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans ni32.isLt (by decide))]
  unfold sfCursorMem at hm1
  obtain ⟨Rnn, hm1Nn⟩ : ∃ Rnn, (cell64 (tbl + 8#64) nn ⋆ Rnn) m1 := by
    dsimp only [Ftbl] at hm1; unfold lkSfDecTablesMem at hm1; exact ⟨_, by framecalc using hm1⟩
  by_cases hbad1 : err1 ≠ 0#32 ∨ nn.ule ni = true
  · sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
      have hFail : _J () m1 := by
        apply hJ; sym => fsteps; ftactic =>
          exact hk 0#64 pos1 1#32 st bagEmpty _ hpos1 (DecodeModel.PreservesRoots.refl _ _)
            (by rw [bagAdd_empty_left]; dsimp only [Ftbl] at *; unfold sfCursorMem; framecalc)
            (fun h => absurd rfl h)
      clear hJ
      rcases hbad1 with he1 | hge
      · sym => fsteps
      · by_cases he1 : err1 ≠ 0#32; · sym => fsteps
        have he10 : err1 = 0#32 := Classical.not_not.mp he1; subst he10; sym => fsteps
  · have ⟨he1n, hgen⟩ := not_or.mp hbad1
    have he10 : err1 = 0#32 := Classical.not_not.mp he1n; subst he10
    have hgeF : nn.ule ni = false := Bool.eq_false_iff.mpr hgen
    have hniLt : ni.toNat < nps.length := by
      have : ¬ nn.toNat ≤ ni.toNat := by simpa [BitVec.ule, decide_eq_true_eq] using hgeF
      omega
    have ⟨_, hu32nEq⟩ := hu32n rfl
    obtain ⟨Rnp, hm1Np⟩ : ∃ Rnp, (cell (t := i32) (c + 24#64) 0#32 ⋆ cell64 tbl np ⋆
        cell64 (tbl + 8#64) nn ⋆ Rnp) m1 := by
      dsimp only [Ftbl] at hm1; unfold lkSfDecTablesMem at hm1; exact ⟨_, by framecalc using hm1⟩
    have hKeep1 : ∃ _ : Unit, (M.inv rt st roots ⋆ sfCursorMem c buf (BitVec.ofNat 64 bs.length)
        (BitVec.ofNat 64 pos1) 0#32 pad ⋆ bytes buf bs ⋆
        lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆ array64 ep eps ⋆ R) m1 :=
      ⟨(), by dsimp only [Ftbl] at hm1; unfold sfCursorMem; framecalc using hm1⟩
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩; clear hm1 hm1Nn
      sym => fsteps; ftactic =>
        rcases hKeep1 with ⟨_, hm1⟩; clear hm1Np
        refine sf_wp_call_m hIdx (univDecIdxListSpec_mono M) ?_ (fun _ _ h => h)
        refine ⟨LkName, LkDecVal.name, LkDecVal.nameList, buf, bs, pos1, 0#32, pad, st, nps, nvs,
          roots, lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 ep eps ⋆ R,
          LkDecScalarVal.nameListNil, LkDecListConsStep.name, hpos1, hfit, hlenN, by omega, hfitN,
          htdN, hsubN, by framecalc using hm1,
          fun lps pos2 err2 st2 ex2 m2 hpos2 hp2 hm2 hlpsOk => ?_⟩
        by_cases hlps0 : lps = 0#64
        · subst hlps0
          sym => fsteps; ftactic =>
            exact hk 0#64 pos2 err2 st2 ex2 m2 hpos2 hp2 (by framecalc using hm2)
              (fun h => absurd rfl h)
        · obtain ⟨_, he20, hex2, lpsM, hlpsDec, hdenLps⟩ := hlpsOk hlps0
          subst he20; subst hex2
          sym => fsteps; ftactic =>
            refine sf_wp_call_m hU32 univCurU32Spec_mono
              ⟨buf, bs, pos2, 0#32, pad,
                M.inv rt st2 (bagAdd (bagSingle lps) roots) ⋆ Ftbl, hpos2, hfit,
                by dsimp only [Ftbl]; framecalc using hm2,
                fun ti32 pos3 err3 m3 hpos3 hm3 herr3 hu32t => ?_⟩ (fun _ _ h => h)
            let ti : BitVec 64 := ti32.setWidth 64
            have htiNat : ti.toNat = ti32.toNat := by
              dsimp only [ti]; rw [BitVec.toNat_setWidth,
                Nat.mod_eq_of_lt (Nat.lt_trans ti32.isLt (by decide))]
            unfold sfCursorMem at hm3
            obtain ⟨Rne, hm3Ne⟩ : ∃ Rne, (cell64 (tbl + 40#64) ne ⋆ Rne) m3 := by
              dsimp only [Ftbl] at hm3; unfold lkSfDecTablesMem at hm3
              exact ⟨_, by framecalc using hm3⟩
            by_cases hbad2 : err3 ≠ 0#32 ∨ ne.ule ti = true
            · sym => fsteps_nogrp; ftactic =>
                rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
                have hFail : _J () m3 := by
                  apply hJ; sym => fsteps; ftactic =>
                    refine sf_wp_call_m hB.hDec (lkDecObjSpec_mono M)
                      ⟨st2, roots,
                        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos3)
                          err3 pad ⋆ bytes buf bs ⋆ Ftbl,
                        by unfold sfCursorMem; framecalc using hm3,
                        fun _ stD exD mD hpD hmD => ?_⟩ (fun _ _ h => h)
                    unfold sfCursorMem at hmD
                    sym => fsteps; ftactic =>
                      exact hk 0#64 pos3 1#32 stD exD _ hpos3 (hp2.trans hpD)
                        (by dsimp only [Ftbl] at *; unfold sfCursorMem; framecalc)
                        (fun h => absurd rfl h)
                clear hJ
                rcases hbad2 with he3 | hge
                · sym => fsteps
                · by_cases he3 : err3 ≠ 0#32; · sym => fsteps
                  have he30 : err3 = 0#32 := Classical.not_not.mp he3; subst he30; sym => fsteps
            · have ⟨he3n, hgen2⟩ := not_or.mp hbad2
              have he30 : err3 = 0#32 := Classical.not_not.mp he3n; subst he30
              have hgeF2 : ne.ule ti = false := Bool.eq_false_iff.mpr hgen2
              have htiLt : ti.toNat < eps.length := by
                have : ¬ ne.toNat ≤ ti.toNat := by simpa [BitVec.ule, decide_eq_true_eq] using hgeF2
                omega
              have ⟨_, hu32tEq⟩ := hu32t rfl
              obtain ⟨Rnm, hm3Nm⟩ := tbl_name_cell_at hniLt (by omega) (m := m3)
                (by dsimp only [Ftbl] at hm3; framecalc using hm3)
              obtain ⟨Rchk3, hm3Chk⟩ : ∃ Rchk3, (cell (t := i32) (c + 24#64) 0#32 ⋆
                  cell64 (tbl + 40#64) ne ⋆ cell64 tbl np ⋆ cell64 (np + ni * 8#64)
                    (nps[ni.toNat]'hniLt) ⋆ Rchk3) m3 := by
                have hc := univ_array64_cell_at hniLt (by omega)
                  (R := M.inv rt st2 (bagAdd (bagSingle lps) roots) ⋆ cell64 c buf ⋆
                    cell64 (c + 8#64) (BitVec.ofNat 64 bs.length) ⋆
                    cell64 (c + 16#64) (BitVec.ofNat 64 pos3) ⋆ cell (t := i32) (c + 24#64) 0#32 ⋆
                    cell (t := i32) (c + 28#64) pad ⋆ bytes buf bs ⋆
                    lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 ep eps ⋆ R) (m := m3)
                  (by dsimp only [Ftbl] at hm3; framecalc using hm3)
                rw [← sfBv64MulEq ni 8 (by decide) (by omega)] at hc
                unfold lkSfDecTablesMem at hc; exact ⟨_, by framecalc using hc⟩
              clear hm3Nm
              have hdenN0 := htdN.2.1 ni.toNat (by omega) hniLt
              have hdenE0 := htdE.2.1 ti.toNat (by omega) htiLt
              have hnmPosR : 0 < roots (nps[ni.toNat]'hniLt) :=
                hsubN _ (bagOfNzList_pos_of_getElem hniLt (M.den_ne_zero st _ _ hdenN0))
              have htyPosR : 0 < roots (eps[ti.toNat]'htiLt) :=
                hsubE _ (bagOfNzList_pos_of_getElem htiLt (M.den_ne_zero st _ _ hdenE0))
              have hnmPos2 : 0 < bagAdd (bagSingle lps) roots (nps[ni.toNat]'hniLt) :=
                bagAdd_pos_right hnmPosR
              have hKeepChk3 : ∃ _ : Unit, (cell (t := i32) (c + 24#64) 0#32 ⋆
                  cell64 (tbl + 40#64) ne ⋆ cell64 tbl np ⋆ cell64 (np + ni * 8#64)
                    (nps[ni.toNat]'hniLt) ⋆ Rchk3) m3 := ⟨(), hm3Chk⟩
              have hKeep3 : ∃ _ : Unit, (M.inv rt st2 (bagAdd (bagSingle lps) roots) ⋆
                  (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos3)
                    0#32 pad ⋆ bytes buf bs ⋆ Ftbl)) m3 :=
                ⟨(), by unfold sfCursorMem; framecalc using hm3⟩
              clear hm3Chk; sym => fsteps_nogrp; ftactic =>
                rintro ⟨_J1, ⟨⟩⟩ ⟨_, _⟩; clear hm3 hm3Ne; rcases hKeepChk3 with ⟨_, hm3Chk⟩
                sym => fsteps; ftactic =>
                  rcases hKeep3 with ⟨_, hm3⟩; clear hm3Chk
                  refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                  refine ⟨rt, st2, bagAdd (bagSingle lps) roots, _, hnmPos2, hm3,
                    fun st4 m4 hp4 hm4 => ?_⟩
                  clear hm3
                  obtain ⟨Rty, hm4Ty⟩ := tbl_expr_cell_at htiLt (by omega) (m := m4)
                    (by dsimp only [Ftbl] at hm4; framecalc using hm4)
                  have htyPos4 : 0 < bagAdd (bagSingle (nps[ni.toNat]'hniLt))
                      (bagAdd (bagSingle lps) roots) (eps[ti.toNat]'htiLt) :=
                    bagAdd_pos_right (bagAdd_pos_right htyPosR)
                  have hKeep4 : ∃ _ : Unit, (M.inv rt st4 (bagAdd (bagSingle (nps[ni.toNat]'hniLt))
                      (bagAdd (bagSingle lps) roots)) ⋆
                      (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos3)
                        0#32 pad ⋆ bytes buf bs ⋆ Ftbl)) m4 := ⟨(), hm4⟩
                  clear hm4; sym => fsteps; ftactic =>
                    rcases hKeep4 with ⟨_, hm4⟩; clear hm4Ty
                    refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                    refine ⟨rt, st4, bagAdd (bagSingle (nps[ni.toNat]'hniLt))
                        (bagAdd (bagSingle lps) roots), _, htyPos4, hm4,
                      fun st5 m5 hp5 hm5 => ?_⟩
                    clear hm4
                    have hp25 : M.PreservesRoots st st5 roots :=
                      (hp2.trans (DecodeModel.PreservesRoots.of_add_right hp4)).trans
                        (DecodeModel.PreservesRoots.of_add_right
                          (DecodeModel.PreservesRoots.of_add_right hp5))
                    have hdenNm5 := hp5.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                      (hp4.1 _ _ hnmPos2 (hp2.1 _ _ hnmPosR hdenN0))
                    have hdenLps5 :=
                      hp5.1 _ _ (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))
                      (hp4.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hdenLps)
                    have hdenTy5 := hp5.1 _ _ htyPos4
                      (hp4.1 _ _ (bagAdd_pos_right htyPosR) (hp2.1 _ _ htyPosR hdenE0))
                    have hbag3 : bagAdd (bagSingle (eps[ti.toNat]'htiLt))
                        (bagAdd (bagSingle (nps[ni.toNat]'hniLt)) (bagAdd (bagSingle lps) roots)) =
                        bagAdd (bagSingle (nps[ni.toNat]'hniLt)) (bagAdd (bagSingle lps)
                          (bagAdd (bagSingle (eps[ti.toNat]'htiLt)) roots)) := by
                      funext q; dsimp only [bagAdd]; omega
                    dsimp only [Arg.val] at hm5; rw [hbag3] at hm5
                    obtain ⟨Rnm5, hm5Nm⟩ := tbl_name_cell_at hniLt (by omega) (m := m5)
                      (by dsimp only [Ftbl] at hm5; framecalc using hm5)
                    obtain ⟨Rty5, hm5Ty⟩ := tbl_expr_cell_at htiLt (by omega) (m := m5)
                      (by dsimp only [Ftbl] at hm5; framecalc using hm5)
                    have hKeepTy5 : ∃ _ : Unit, (cell64 (tbl + 32#64) ep ⋆
                        cell64 (ep + ti * 8#64) (eps[ti.toNat]'htiLt) ⋆ Rty5) m5 := ⟨(), hm5Ty⟩
                    have hKeep5 : ∃ _ : Unit,
                        (M.inv rt st5 (bagAdd (bagSingle (nps[ni.toNat]'hniLt))
                        (bagAdd (bagSingle lps) (bagAdd (bagSingle (eps[ti.toNat]'htiLt)) roots))) ⋆
                        (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos3)
                          0#32 pad ⋆ bytes buf bs ⋆ Ftbl)) m5 := ⟨(), hm5⟩
                    clear hm5 hm5Ty; sym => fsteps; ftactic =>
                      clear hm5Nm; rcases hKeepTy5 with ⟨_, hm5Ty⟩
                      sym => fsteps; ftactic =>
                        rcases hKeep5 with ⟨_, hm5⟩; clear hm5Ty
                        refine sf_wp_call_m hB.hCvalMk (lkCtor3ObjSpec_mono M _) ?_ (fun _ _ h => h)
                        refine ⟨st5, roots, .name (nvs[ni.toNat]'(by omega)), .nameList lpsM,
                          .expr (evs[ti.toNat]'(by omega)),
                          .cval ⟨nvs[ni.toNat]'(by omega), lpsM, evs[ti.toNat]'(by omega)⟩,
                          _, ⟨_, _, _, rfl, rfl, rfl, rfl⟩, hdenNm5, hdenLps5, hdenTy5, hm5,
                          fun stO exO mO hpO hmO => by
                            unfold sfCursorMem at hmO; sym => fsteps; ftactic =>
                              exact hk 0#64 pos3 2#32 stO exO _ hpos3 (hp25.trans hpO)
                                (by dsimp only [Ftbl] at *; unfold sfCursorMem; framecalc)
                                (fun h => absurd rfl h),
                          fun cv st6 m6 hcvNe hp6 hdenCv hm6 => by
                            sym => fsteps; ftactic =>
                              refine hk cv pos3 0#32 st6 (bagSingle cv) m6 hpos3 (hp25.trans hp6)
                                (by dsimp only [Ftbl] at hm6; framecalc using hm6)
                                fun _ => ⟨rfl, rfl, ⟨nvs[ni.toNat]'(by omega), lpsM,
                                  evs[ti.toNat]'(by omega)⟩, ?_, hdenCv⟩
                              dsimp only [univDecCval, bind, Option.bind]
                              rw [hu32nEq]; dsimp only
                              rw [← hniNat, Array.getElem?_eq_getElem (by omega)]; dsimp only
                              rw [hlpsDec]; dsimp only; rw [hu32tEq]; dsimp only
                              rw [← htiNat, Array.getElem?_eq_getElem (by omega)]⟩

/-! ## 3. Universal `∀ bs` InductiveType Decoder (`lk_sf_dec_indtype`) -/

@[expose] def univDecIndtypeSpec (M : DecodeModel) : Spec [i64, i64, i64] [i64] :=
  fun (rt, c, tbl, ()) m Q _ =>
    rt ≠ 0#64 ∧
    ∃ (buf : BitVec 64) (bs : List UInt8) (pos : Nat) (pad : BitVec 32)
      (st : M.St) (np nn lp nl ep ne : BitVec 64)
      (nps eps : List (BitVec 64)) (nvs : Array LkName) (evs : Array LkExpr)
      (roots : Bag) (R : Mem 64 → Prop),
      pos ≤ bs.length ∧ bs.length < 2 ^ 64 ∧
      nn.toNat * 8 < 2 ^ 64 ∧ ne.toNat * 8 < 2 ^ 64 ∧
      nps.length = nn.toNat ∧ nvs.size = nn.toNat ∧
      eps.length = ne.toNat ∧ evs.size = ne.toNat ∧
      TableDen M st nps nvs LkDecVal.name ∧ TableDen M st eps evs LkDecVal.expr ∧
      (∀ q, 0 < bagOfNzList nps q → 0 < roots q) ∧
      (∀ q, 0 < bagOfNzList eps q → 0 < roots q) ∧
      (M.inv rt st roots ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
        bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
        array64 np nps ⋆ array64 ep eps ⋆ R) m ∧
      ∀ (it : BitVec 64) (pos' : Nat) (err' : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
        pos' ≤ bs.length → M.PreservesRoots st st' roots →
        (M.inv rt st' (bagAdd extra roots) ⋆
          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
          bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
          array64 np nps ⋆ array64 ep eps ⋆ R) m' →
        (it ≠ 0#64 → err' = 0#32 ∧ extra = bagSingle it ∧
          ∃ itM, univDecIndType nvs evs (bs.drop pos) = some (itM, bs.drop pos') ∧
            M.den st' it (.indType itM)) →
        Q (it, ()) m'

theorem univDecIndtypeSpec_mono (M : DecodeModel) : SfSpecMono (univDecIndtypeSpec M) := by
  rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨hrt, buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, roots, R,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hk⟩ imp
  exact ⟨hrt, buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, roots, R,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm,
    fun it pos' err' st' ex m' a b c d => imp _ _ (hk it pos' err' st' ex m' a b c d)⟩

private theorem univDecCtorsAux_concat (names : Array LkName) (exprs : Array LkExpr) :
    ∀ (k1 k2 : Nat) (bs0 bs1 bs2 : List UInt8) (c1 c2 : List LkConstructor),
      univDecCtorsAux names exprs k1 bs0 = some (c1, bs1) →
      univDecCtorsAux names exprs k2 bs1 = some (c2, bs2) →
      univDecCtorsAux names exprs (k1 + k2) bs0 = some (c1 ++ c2, bs2)
  | 0, k2, bs0, bs1, bs2, c1, c2, h1, h2 => by
    simp only [univDecCtorsAux, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩; simpa using h2
  | k1 + 1, k2, bs0, bs1, bs2, c1, c2, h1, h2 => by
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega]
    dsimp only [univDecCtorsAux, bind, Option.bind] at h1 ⊢
    cases hu1 : univDecU32 bs0 with
    | none => rw [hu1] at h1; cases h1
    | some p1 =>
      rw [hu1] at h1; dsimp only at h1 ⊢
      cases hu2 : univDecU32 p1.2 with
      | none => rw [hu2] at h1; cases h1
      | some p2 =>
        rw [hu2] at h1; dsimp only at h1 ⊢
        cases hgn : names[p1.1]? with
        | none => rw [hgn] at h1; cases h1
        | some cnm =>
          rw [hgn] at h1; dsimp only at h1 ⊢
          cases hge : exprs[p2.1]? with
          | none => rw [hge] at h1; cases h1
          | some cty =>
            rw [hge] at h1; dsimp only at h1 ⊢
            cases hr : univDecCtorsAux names exprs k1 p2.2 with
            | none => rw [hr] at h1; cases h1
            | some p3 =>
              rw [hr] at h1; dsimp only at h1
              simp only [Option.some.injEq, Prod.mk.injEq] at h1
              rcases h1 with ⟨rfl, rfl⟩
              rw [univDecCtorsAux_concat names exprs k1 k2 p2.2 p3.2 bs2 p3.1 c2 hr h2]; rfl

theorem tableDen_extract_clear {M : DecodeModel} {α : Type} {stK st' : M.St}
    {cpK : List (BitVec 64)} {vals : Array α} {mk : α → LkDecVal} {roots : Bag} {k : Nat}
    (hkPos : 0 < k) (hkLe : k ≤ vals.size) (hlenK : cpK.length = vals.size)
    (htdK : TableDen M stK cpK (vals.extract 0 k) mk)
    (hp' : M.PreservesRoots stK st' (bagAdd (bagOfNzList (cpK.set (k - 1) 0#64)) roots)) :
    TableDen M st' (cpK.set (k - 1) 0#64) (vals.extract 0 (k - 1)) mk := by
  refine ⟨by simp [hlenK]; omega, fun j hj _ => ?_, fun j hj hge => ?_⟩
  · have hjLt : j < k - 1 := by simp at hj; omega
    have h1 : M.den stK (cpK[j]'(by omega)) (mk (vals[j]'(by omega))) := by
      have := htdK.2.1 j (by simp; omega) (by omega); simpa [Array.getElem_extract] using this
    have hposJ : 0 < bagOfNzList (cpK.set (k - 1) 0#64) (cpK[j]'(by omega)) := by
      have := bagOfNzList_pos_of_getElem (xs := cpK.set (k - 1) 0#64) (i := j)
        (by simp; omega) (by rw [List.getElem_set_ne (by omega)]; exact M.den_ne_zero stK _ _ h1)
      rwa [List.getElem_set_ne (by omega)] at this
    simp only [List.getElem_set_ne (by omega : k - 1 ≠ j), Array.getElem_extract, Nat.zero_add]
    exact hp'.1 _ _ (bagAdd_pos_left hposJ) h1
  · simp only [List.length_set] at hj
    have hjGe : k - 1 ≤ j := by simp at hge; omega
    by_cases hje : j = k - 1
    · subst hje; simp
    · rw [List.getElem_set_ne (by omega : k - 1 ≠ j)]
      exact htdK.2.2 j hj (by simp; omega)

private def decIndtypeLoopInv (M : DecodeModel) (rt c buf carr nc : BitVec 64)
    (bs : List UInt8) (pos3 : Nat) (pad : BitVec 32) (st : M.St) (tokA : M.RawTok)
    (nvs : Array LkName) (evs : Array LkExpr) (roots : Bag) (Ftbl : Mem 64 → Prop)
    (i : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ (stL : M.St) (posL : Nat) (cptrs : List (BitVec 64)) (cvals : Array LkConstructor),
    i.toNat ≤ nc.toNat ∧ posL ≤ bs.length ∧ cptrs.length = nc.toNat ∧ cvals.size = i.toNat ∧
    M.PreservesRoots st stL roots ∧ M.rawLive stL carr (nc.toNat * 8) tokA ∧
    M.den stL 1#64 (.ctorList []) ∧ TableDen M stL cptrs cvals LkDecVal.ctorDecl ∧
    univDecCtorsAux nvs evs i.toNat (bs.drop pos3) = some (cvals.toList, bs.drop posL) ∧
    (M.inv rt stL (bagAdd (bagOfNzList cptrs) (bagAdd (bagSingle 1#64) roots)) ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posL) 0#32 pad ⋆
      bytes buf bs ⋆ array64 carr cptrs ⋆ M.rawSlack carr (nc.toNat * 8) tokA ⋆ Ftbl) ml

private theorem decIndtypeLoopInv_step {M : DecodeModel} {rt c buf carr nc i cd : BitVec 64}
    {bs : List UInt8} {pos3 posL posA posB : Nat} {pad : BitVec 32} {st stL st3 : M.St}
    {tokA : M.RawTok} {nvs : Array LkName} {evs : Array LkExpr} {roots : Bag}
    {Ftbl : Mem 64 → Prop} {cptrs : List (BitVec 64)} {cvals : Array LkConstructor}
    {cni32 cti32 : BitVec 32} {m4 : Mem 64}
    (hilt : i.toNat < nc.toNat) (hncLe : nc.toNat ≤ 256) (hposB : posB ≤ bs.length)
    (hlenC : cptrs.length = nc.toNat) (hszC : cvals.size = i.toNat)
    (hpL : M.PreservesRoots st stL roots) (hliveL : M.rawLive stL carr (nc.toNat * 8) tokA)
    (hdenNilL : M.den stL 1#64 (.ctorList []))
    (htdC : TableDen M stL cptrs cvals LkDecVal.ctorDecl)
    (hdecC : univDecCtorsAux nvs evs i.toNat (bs.drop pos3) = some (cvals.toList, bs.drop posL))
    (hcniSz : cni32.toNat < nvs.size) (hctiSz : cti32.toNat < evs.size)
    (huc1Eq : univDecU32 (bs.drop posL) = some (cni32.toNat, bs.drop posA))
    (huc2Eq : univDecU32 (bs.drop posA) = some (cti32.toNat, bs.drop posB))
    (hcdNe : cd ≠ 0#64)
    (hpL3 : M.PreservesRoots stL st3 (bagAdd (bagOfNzList cptrs) (bagAdd (bagSingle 1#64) roots)))
    (hdenCd : M.den st3 cd (.ctorDecl ⟨nvs[cni32.toNat]'hcniSz, evs[cti32.toNat]'hctiSz⟩))
    (hset : (array64 carr (cptrs.set i.toNat cd) ⋆
      (M.inv rt st3 (bagAdd (bagSingle cd)
        (bagAdd (bagOfNzList cptrs) (bagAdd (bagSingle 1#64) roots))) ⋆
       sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posB) 0#32 pad ⋆
       bytes buf bs ⋆ M.rawSlack carr (nc.toNat * 8) tokA ⋆ Ftbl)) m4) :
    decIndtypeLoopInv M rt c buf carr nc bs pos3 pad st tokA nvs evs roots Ftbl (i + 1#64) m4 := by
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hiLt : i.toNat < cptrs.length := by omega
  have hbagEq := bagOfNzList_set_zero hiLt (htdC.2.2 i.toNat hiLt (by omega)) hcdNe
  have htdNext : TableDen M st3 (cptrs.set i.toNat cd)
      (cvals.push ⟨nvs[cni32.toNat]'hcniSz, evs[cti32.toNat]'hctiSz⟩) LkDecVal.ctorDecl := by
    rw [← hszC]
    exact (htdC.preserve (fun _ hq => bagAdd_pos_left hq) hpL3.1).push (by omega) hdenCd
  have hdec1 : univDecCtorsAux nvs evs 1 (bs.drop posL) =
      some ([⟨nvs[cni32.toNat]'hcniSz, evs[cti32.toNat]'hctiSz⟩], bs.drop posB) := by
    dsimp only [univDecCtorsAux, bind, Option.bind]
    rw [huc1Eq]; dsimp only; rw [huc2Eq]; dsimp only
    rw [Array.getElem?_eq_getElem hcniSz]; dsimp only; rw [Array.getElem?_eq_getElem hctiSz]
  have hdecN := univDecCtorsAux_concat nvs evs i.toNat 1 (bs.drop pos3) (bs.drop posL)
    (bs.drop posB) cvals.toList [⟨nvs[cni32.toNat]'hcniSz, evs[cti32.toNat]'hctiSz⟩] hdecC hdec1
  rw [← Array.toList_push] at hdecN
  refine ⟨st3, posB, cptrs.set i.toNat cd,
    cvals.push ⟨nvs[cni32.toNat]'hcniSz, evs[cti32.toNat]'hctiSz⟩,
    by rw [hi1]; omega, hposB, by simp [hlenC], by simp [hszC, hi1],
    hpL.trans (DecodeModel.PreservesRoots.of_add_right
      (DecodeModel.PreservesRoots.of_add_right hpL3)),
    hpL3.2 carr _ tokA hliveL,
    hpL3.1 1#64 _ (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos 1#64))) hdenNilL,
    htdNext, by rw [hi1]; exact hdecN, ?_⟩
  rw [hbagEq]; rw [← bagAdd_assoc] at hset; framecalc using hset

private def decIndtypeRevInv (M : DecodeModel) (rt c buf carr nc : BitVec 64)
    (bs : List UInt8) (posL : Nat) (pad : BitVec 32) (st : M.St) (tokA : M.RawTok)
    (cvals : Array LkConstructor) (roots : Bag) (Ftbl : Mem 64 → Prop)
    (p : BitVec 64 × BitVec 64) (ml2 : Mem 64) : Prop :=
  ∃ (stK : M.St) (cpK : List (BitVec 64)),
    p.1.toNat ≤ nc.toNat ∧ cpK.length = nc.toNat ∧ M.PreservesRoots st stK roots ∧
    M.rawLive stK carr (nc.toNat * 8) tokA ∧
    TableDen M stK cpK (cvals.extract 0 p.1.toNat) LkDecVal.ctorDecl ∧
    M.den stK p.2 (.ctorList (cvals.toList.drop p.1.toNat)) ∧
    (M.inv rt stK (bagAdd (bagSingle p.2) (bagAdd (bagOfNzList cpK) roots)) ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posL) 0#32 pad ⋆
      bytes buf bs ⋆ array64 carr cpK ⋆ M.rawSlack carr (nc.toNat * 8) tokA ⋆ Ftbl) ml2

theorem free_obj_array_err_cps {M : DecodeModel} {rt arr n : BitVec 64} {st stF : M.St}
    {ptrs : List (BitVec 64)} {tokA : M.RawTok} {exF roots : Bag} {Frame : Mem 64 → Prop}
    {Q_ret : Mem 64 → Prop} {mF : Mem 64}
    (hrt : rt ≠ 0#64) (harrNe : arr ≠ 0#64) (hpos : 0 < n.toNat) (hfit : n.toNat * 8 < 2 ^ 64)
    (hlen : ptrs.length = n.toNat) (hlive : M.rawLive stF arr (n.toNat * 8) tokA)
    (hneA : ∀ q sz tk, M.rawLive st q sz tk → q ≠ arr)
    (hp : M.PreservesRoots st stF roots)
    (hmF : (M.inv rt stF (bagAdd (bagOfNzList ptrs) (bagAdd exF roots)) ⋆
      array64 arr ptrs ⋆ M.rawSlack arr (n.toNat * 8) tokA ⋆ Frame) mF)
    (hk : ∀ stG exG mG, M.PreservesRoots st stG roots →
      (M.inv rt stG (bagAdd exG roots) ⋆ Frame) mG → Q_ret mG) :
    sfCps (univFreeObjArraySpec M) (rt, arr, n, ()) (fun () mG => Q_ret mG) mF := by
  have hpack := optRawArray64_pack_pos (xs := ptrs) (by omega) harrNe (by rw [hlen]; exact hlive)
    (m := mF) (R := M.inv rt stF (bagAdd (bagOfNzList ptrs) (bagAdd exF roots)) ⋆ Frame)
    (by rw [hlen]; framecalc using hmF)
  refine ⟨hrt, hfit, stF, ptrs, some tokA, bagAdd exF roots, Frame, hlen,
    by framecalc using hpack, fun stG exG mG hpG _ hmG => ?_⟩
  rw [← bagAdd_assoc] at hmG
  exact hk stG (bagAdd exG exF) mG
    ⟨fun q v hq hd => hpG.1 q v (bagAdd_pos_right hq) (hp.1 q v hq hd),
     fun q sz tk hl => hpG.2 q sz tk (hneA q sz tk hl) (hp.2 q sz tk hl)⟩ hmG

private theorem decIndtypeRevInv_step {M : DecodeModel} {rt c buf carr nc k cts' : BitVec 64}
    {bs : List UInt8} {posL : Nat} {pad : BitVec 32} {st stK st' : M.St} {tokA : M.RawTok}
    {cvals : Array LkConstructor} {roots : Bag} {Ftbl : Mem 64 → Prop} {cpK : List (BitVec 64)}
    {m' : Mem 64}
    (hkPos : 0 < k.toNat) (hkle : k.toNat ≤ nc.toNat) (hlenK : cpK.length = nc.toNat)
    (hszC : cvals.size = nc.toNat) (hpK : M.PreservesRoots st stK roots)
    (hliveK : M.rawLive stK carr (nc.toNat * 8) tokA)
    (htdK : TableDen M stK cpK (cvals.extract 0 k.toNat) LkDecVal.ctorDecl)
    (hp' : M.PreservesRoots stK st' (bagAdd (bagOfNzList (cpK.set (k - 1#64).toNat 0#64)) roots))
    (hden' : M.den st' cts' (.ctorList ((cvals[(k - 1#64).toNat]'(by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ k.toNat; omega)];
        change k.toNat - 1 < cvals.size; omega)) :: cvals.toList.drop k.toNat)))
    (hm' : (M.inv rt st' (bagAdd (bagSingle cts')
        (bagAdd (bagOfNzList (cpK.set (k - 1#64).toNat 0#64)) roots)) ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posL) 0#32 pad ⋆
      bytes buf bs ⋆ array64 carr (cpK.set (k - 1#64).toNat 0#64) ⋆
      M.rawSlack carr (nc.toNat * 8) tokA ⋆ Ftbl) m') :
    decIndtypeRevInv M rt c buf carr nc bs posL pad st tokA cvals roots Ftbl
      (k - 1#64, cts') m' := by
  have hk1Nat : (k - 1#64).toNat = k.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ k.toNat; omega)]; rfl
  have hdropEq : cvals.toList.drop (k - 1#64).toNat =
      (cvals[(k - 1#64).toNat]'(by omega)) :: cvals.toList.drop k.toNat := by
    have h1 := List.drop_eq_getElem_cons (l := cvals.toList) (i := (k - 1#64).toNat)
      (by simp [hszC]; omega)
    rw [show (k - 1#64).toNat + 1 = k.toNat by omega] at h1; simpa using h1
  have htdNext : TableDen M st' (cpK.set (k - 1#64).toNat 0#64)
      (cvals.extract 0 (k - 1#64).toNat) LkDecVal.ctorDecl := by
    rw [hk1Nat]; exact tableDen_extract_clear hkPos (by omega) (by omega) htdK
      (by rw [← hk1Nat]; exact hp')
  exact ⟨st', cpK.set (k - 1#64).toNat 0#64, by rw [hk1Nat]; omega, by simp [hlenK],
    hpK.trans (DecodeModel.PreservesRoots.of_add_right hp'), hp'.2 carr _ tokA hliveK,
    htdNext, by rw [hdropEq]; exact hden', hm'⟩

private theorem decIndtypeRevInv_init {M : DecodeModel} {rt c buf carr nc : BitVec 64}
    {bs : List UInt8} {posL : Nat} {pad : BitVec 32} {st stL : M.St} {tokA : M.RawTok}
    {cptrs : List (BitVec 64)} {cvals : Array LkConstructor} {roots : Bag}
    {Ftbl : Mem 64 → Prop} {ml : Mem 64}
    (hlenC : cptrs.length = nc.toNat) (hszC : cvals.size = nc.toNat)
    (hpL : M.PreservesRoots st stL roots) (hliveL : M.rawLive stL carr (nc.toNat * 8) tokA)
    (hdenNilL : M.den stL 1#64 (.ctorList []))
    (htdC : TableDen M stL cptrs cvals LkDecVal.ctorDecl)
    (hml : (M.inv rt stL (bagAdd (bagOfNzList cptrs) (bagAdd (bagSingle 1#64) roots)) ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posL) 0#32 pad ⋆
      bytes buf bs ⋆ array64 carr cptrs ⋆ M.rawSlack carr (nc.toNat * 8) tokA ⋆ Ftbl) ml) :
    decIndtypeRevInv M rt c buf carr nc bs posL pad st tokA cvals roots Ftbl (nc, 1#64) ml := by
  refine ⟨stL, cptrs, Nat.le_refl _, hlenC, hpL, hliveL, ?_, ?_, ?_⟩
  · rw [← hszC, Array.extract_eq_self_of_le (Nat.le_refl _)]; exact htdC
  · rw [List.drop_eq_nil_of_le (by simp [hszC])]; exact hdenNilL
  · have hb : bagAdd (bagOfNzList cptrs) (bagAdd (bagSingle 1#64) roots) =
        bagAdd (bagSingle 1#64) (bagAdd (bagOfNzList cptrs) roots) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb] at hml; exact hml

private theorem decIndtypeRevDone_cps {M : DecodeModel} {rt carr nc cts : BitVec 64}
    {st stK : M.St} {tokA : M.RawTok} {cpK : List (BitVec 64)} {cvals : Array LkConstructor}
    {roots : Bag} {Frame : Mem 64 → Prop} {Q_ret : Mem 64 → Prop} {ml2 : Mem 64}
    (hfit : nc.toNat * 8 < 2 ^ 64) (hlenK : cpK.length = nc.toNat)
    (hpK : M.PreservesRoots st stK roots) (hliveK : M.rawLive stK carr (nc.toNat * 8) tokA)
    (hneA : ∀ q sz tk, M.rawLive st q sz tk → q ≠ carr)
    (htdK : TableDen M stK cpK (cvals.extract 0 0) LkDecVal.ctorDecl)
    (hdenCtK : M.den stK cts (.ctorList (cvals.toList.drop 0)))
    (hml2 : (M.inv rt stK (bagAdd (bagSingle cts) (bagAdd (bagOfNzList cpK) roots)) ⋆
      array64 carr cpK ⋆ M.rawSlack carr (nc.toNat * 8) tokA ⋆ Frame) ml2)
    (hk : ∀ stF mF, M.PreservesRoots st stF roots → M.den stF cts (.ctorList cvals.toList) →
      (M.inv rt stF (bagAdd (bagSingle cts) roots) ⋆ Frame) mF → Q_ret mF) :
    sfCps (mheapFreeObjSpec M) (rt, carr, ()) (fun () mF => Q_ret mF) ml2 := by
  have hcpEq : cpK = List.replicate nc.toNat 0#64 :=
    List.ext_getElem (by simp [hlenK]) fun j hj _ => by simp [htdK.2.2 j hj (by simp)]
  rw [hcpEq, bagOfNzList_replicate_zero, bagAdd_empty_left] at hml2
  have hreg := univ_array64_to_region (base := carr) (xs := List.replicate nc.toNat 0#64)
    (by simp; omega) (R := M.inv rt stK (bagAdd (bagSingle cts) roots) ⋆
      M.rawSlack carr (nc.toNat * 8) tokA ⋆ Frame) (m := ml2) (by framecalc using hml2)
  rw [List.length_replicate] at hreg
  refine ⟨stK, bagAdd (bagSingle cts) roots, nc.toNat * 8, tokA, Frame, hliveK,
    by framecalc using hreg, fun stF mF hpF hmF => ?_⟩
  exact hk stF mF
    ⟨fun q v hq hd => hpF.1 q v (bagAdd_pos_right hq) (hpK.1 q v hq hd),
     fun q sz tk hl => hpF.2 q sz tk (hneA q sz tk hl) (hpK.2 q sz tk hl)⟩
    (hpF.1 cts _ (bagAdd_pos_left (bagSingle_pos cts)) (by simpa using hdenCtK)) hmF

private theorem decIndtype_finish_dec (nvs : Array LkName) (evs : Array LkExpr) (bs : List UInt8)
    (pos pos1 pos2 pos3 posC : Nat) (ni32 ti32 nc32 : BitVec 32) (csM : List LkConstructor)
    (hniSz : ni32.toNat < nvs.size) (htiSz : ti32.toNat < evs.size) (hncLe : nc32.toNat ≤ 256)
    (hu1 : univDecU32 (bs.drop pos) = some (ni32.toNat, bs.drop pos1))
    (hu2 : univDecU32 (bs.drop pos1) = some (ti32.toNat, bs.drop pos2))
    (hu3 : univDecU32 (bs.drop pos2) = some (nc32.toNat, bs.drop pos3))
    (hdecCs : univDecCtorsAux nvs evs nc32.toNat (bs.drop pos3) = some (csM, bs.drop posC)) :
    univDecIndType nvs evs (bs.drop pos) =
      some ({ name := nvs[ni32.toNat]'hniSz, type := evs[ti32.toNat]'htiSz, ctors := csM },
        bs.drop posC) := by
  dsimp only [univDecIndType, bind, Option.bind]
  rw [hu1]; dsimp only; rw [hu2]; dsimp only; rw [hu3]; dsimp only
  rw [ite_eq_right (by omega : ¬ nc32.toNat > 256)]
  rw [Array.getElem?_eq_getElem hniSz]; dsimp only; rw [Array.getElem?_eq_getElem htiSz]
  dsimp only; rw [hdecCs]

theorem bagAdd_swap2 (a b c : Bag) : bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) := by
  funext q; dsimp only [bagAdd]; omega

theorem bagAdd_swap3 (a b c d : Bag) :
    bagAdd a (bagAdd b (bagAdd c d)) = bagAdd b (bagAdd a (bagAdd c d)) := by
  funext q; dsimp only [bagAdd]; omega

theorem tbl_chk_name_cell_at {c tbl np nn lp nl ep ne u : BitVec 64} {nps : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hu : u.toNat < nps.length) (hfit : nps.length * 8 < 2 ^ 64)
    (hm : (cell (t := i32) (c + 24#64) 0#32 ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
      array64 np nps ⋆ R) m) :
    ∃ R', (cell (t := i32) (c + 24#64) 0#32 ⋆ cell64 (tbl + 8#64) nn ⋆
      cell64 (tbl + 40#64) ne ⋆ cell64 tbl np ⋆
        cell64 (np + u * 8#64) (nps[u.toNat]'hu) ⋆ R') m := by
  have hc := univ_array64_cell_at hu (by omega)
    (R := cell (t := i32) (c + 24#64) 0#32 ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ R)
    (m := m) (by framecalc using hm)
  rw [← sfBv64MulEq u 8 (by decide) (by omega)] at hc
  unfold lkSfDecTablesMem at hc; exact ⟨_, by framecalc using hc⟩

end

private structure IndtypeCtx (M : DecodeModel) (rt c tbl : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) where
  hrt : rt ≠ 0#64
  buf : BitVec 64
  bs : List UInt8
  pos : Nat
  pad : BitVec 32
  st : M.St
  np : BitVec 64
  nn : BitVec 64
  lp : BitVec 64
  nl : BitVec 64
  ep : BitVec 64
  ne : BitVec 64
  nps : List (BitVec 64)
  eps : List (BitVec 64)
  nvs : Array LkName
  evs : Array LkExpr
  roots : Bag
  R : Mem 64 → Prop
  hpos : pos ≤ bs.length
  hfit : bs.length < 2 ^ 64
  hfitN : nn.toNat * 8 < 2 ^ 64
  hfitE : ne.toNat * 8 < 2 ^ 64
  hlenN : nps.length = nn.toNat
  hszN : nvs.size = nn.toNat
  hlenE : eps.length = ne.toNat
  hszE : evs.size = ne.toNat
  htdN : TableDen M st nps nvs LkDecVal.name
  htdE : TableDen M st eps evs LkDecVal.expr
  hsubN : ∀ q, 0 < bagOfNzList nps q → 0 < roots q
  hsubE : ∀ q, 0 < bagOfNzList eps q → 0 < roots q
  hm : (M.inv rt st roots ⋆
    sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
    bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
    array64 np nps ⋆ array64 ep eps ⋆ R) m
  hk : ∀ (it : BitVec 64) (pos' : Nat) (err' : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
    pos' ≤ bs.length → M.PreservesRoots st st' roots →
    (M.inv rt st' (bagAdd extra roots) ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
      bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
      array64 np nps ⋆ array64 ep eps ⋆ R) m' →
    (it ≠ 0#64 → err' = 0#32 ∧ extra = bagSingle it ∧
      ∃ itM, univDecIndType nvs evs (bs.drop pos) = some (itM, bs.drop pos') ∧
        M.den st' it (.indType itM)) →
    Q (it, ()) m'

private def IndtypeCtx.Ftbl {M : DecodeModel} {rt c tbl m Q}
    (E : IndtypeCtx M rt c tbl m Q) : Mem 64 → Prop :=
  lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆ array64 E.np E.nps ⋆ array64 E.ep E.eps ⋆ E.R

private def IndtypeCtx.sfCur {M : DecodeModel} {rt c tbl m Q}
    (E : IndtypeCtx M rt c tbl m Q) (p : Nat) (e : BitVec 32) : Mem 64 → Prop :=
  sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 p) e E.pad ⋆
    bytes E.buf E.bs ⋆ E.Ftbl

private def indtypeHasPosCtors (nn ne : Nat) (bs : List UInt8) : Prop :=
  ∃ ni ti nc r1 r2 r3,
    univDecU32 bs = some (ni, r1) ∧ univDecU32 r1 = some (ti, r2) ∧
    univDecU32 r2 = some (nc, r3) ∧ ni < nn ∧ ti < ne ∧ 0 < nc ∧ nc ≤ 256

private theorem univDecU32_len_ge {bs : List UInt8} {n : Nat} {rem : List UInt8}
    (h : univDecU32 bs = some (n, rem)) : 4 ≤ bs.length := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> simp [univDecU32] at h ⊢

private theorem indtypeHasPosCtors_len12 {bs : List UInt8} {pos niM tiM ncM : Nat}
    {r1 r2 r3 : List UInt8}
    (hdu1 : univDecU32 (bs.drop pos) = some (niM, r1))
    (hdu2 : univDecU32 r1 = some (tiM, r2))
    (hdu3 : univDecU32 r2 = some (ncM, r3)) : pos + 12 ≤ bs.length := by
  have h1 := univDecU32_len_ge hdu1
  have hr1 : r1 = bs.drop (pos + 4) := by
    have := univDecU32_of_drop (bs := bs) (pos := pos) (by simp at h1; omega)
    rw [hdu1] at this; exact (Prod.mk.inj (Option.some.inj this)).2
  rw [hr1] at hdu2; have h2 := univDecU32_len_ge hdu2
  have hr2 : r2 = bs.drop (pos + 8) := by
    have := univDecU32_of_drop (bs := bs) (pos := pos + 4) (by simp at h2; omega)
    rw [hdu2] at this; exact (Prod.mk.inj (Option.some.inj this)).2
  rw [hr2] at hdu3; have h3 := univDecU32_len_ge hdu3; simp at h3; omega

private theorem dec_indtype_bad_or_zero_wp {M : DecodeModel} {Γ : Env}
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec) (hB : DecodeBaseSpecs M Γ)
    {rt c tbl : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (E : IndtypeCtx M rt c tbl m Q)
    (hnp : ¬ indtypeHasPosCtors E.nn.toNat E.ne.toNat (E.bs.drop E.pos)) :
    Func.wp Γ lk_sf_dec_indtype.body (rt, c, tbl, ()) m Q X := by
  dsimp [lk_sf_dec_indtype]; unfold Func.wp lk_sf_dec_indtype_body
  refine sf_wp_call_m hU32 univCurU32Spec_mono
    ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, E.hpos, E.hfit,
      by have hm0 := E.hm; dsimp only [IndtypeCtx.Ftbl]; framecalc using hm0,
      fun ni32 pos1 err1 m1 hpos1 hm1 herr1 hu1 => ?_⟩ (fun _ _ h => h)
  sym => fsteps; ftactic =>
    refine sf_wp_call_m hU32 univCurU32Spec_mono
      ⟨E.buf, E.bs, pos1, err1, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit, hm1,
        fun ti32 pos2 err2 m2 hpos2 hm2 herr2 hu2 => ?_⟩ (fun _ _ h => h)
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hU32 univCurU32Spec_mono
        ⟨E.buf, E.bs, pos2, err2, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos2, E.hfit, hm2,
          fun nc32 pos3 err3 m3 hpos3 hm3 herr3 hu3 => ?_⟩ (fun _ _ h => h)
      clear hm1 hm2
      let ni : BitVec 64 := ni32.setWidth 64; let ti : BitVec 64 := ti32.setWidth 64
      let nc : BitVec 64 := nc32.setWidth 64
      have hniNat : ni.toNat = ni32.toNat := bv64_setWidth32_toNat ni32
      have htiNat : ti.toNat = ti32.toNat := bv64_setWidth32_toNat ti32
      have hncNat : nc.toNat = nc32.toNat := bv64_setWidth32_toNat nc32
      unfold sfCursorMem at hm3
      obtain ⟨R3, hm3Chk⟩ : ∃ R3, (cell (t := i32) (c + 24#64) err3 ⋆
          cell64 (tbl + 8#64) E.nn ⋆ cell64 (tbl + 40#64) E.ne ⋆ R3) m3 := by
        dsimp only [IndtypeCtx.Ftbl] at hm3; unfold lkSfDecTablesMem at hm3
        exact ⟨_, by framecalc using hm3⟩
      by_cases hbad : err3 ≠ 0#32 ∨ E.nn.ule ni = true ∨ E.ne.ule ti = true ∨
          (256#64 : BitVec 64).ult nc = true
      · sym => fsteps_nogrp; ftactic =>
          rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
          have hFail : _J () m3 := by
            clear hm3Chk; apply hJ; sym => fsteps; ftactic =>
              exact E.hk 0#64 pos3 1#32 E.st bagEmpty _ hpos3 (DecodeModel.PreservesRoots.refl _ _)
                (by rw [bagAdd_empty_left]; dsimp only [IndtypeCtx.Ftbl] at *
                    unfold sfCursorMem; framecalc) (fun h => absurd rfl h)
          clear hJ hm3; rcases hbad with he3 | h1 | h2 | h3
          · sym => fsteps
          · by_cases he3 : err3 ≠ 0#32; · sym => fsteps
            · have := Classical.not_not.mp he3; subst this; sym => fsteps
          · by_cases he3 : err3 ≠ 0#32; · sym => fsteps
            · have := Classical.not_not.mp he3; subst this
              by_cases h1 : E.nn.ule ni = true; · sym => fsteps
              · have h1f := Bool.eq_false_iff.mpr h1; sym => fsteps
          · by_cases he3 : err3 ≠ 0#32; · sym => fsteps
            · have := Classical.not_not.mp he3; subst this
              by_cases h1 : E.nn.ule ni = true; · sym => fsteps
              · have h1f := Bool.eq_false_iff.mpr h1
                by_cases h2 : E.ne.ule ti = true; · sym => fsteps
                · have h2f := Bool.eq_false_iff.mpr h2; sym => fsteps
      · have ⟨he3n, hr1⟩ := not_or.mp hbad; have ⟨h1n, hr2⟩ := not_or.mp hr1
        have ⟨h2n, h3n⟩ := not_or.mp hr2
        have he30 : err3 = 0#32 := Classical.not_not.mp he3n; subst he30
        have h1f := Bool.eq_false_iff.mpr h1n; have h2f := Bool.eq_false_iff.mpr h2n
        have h3f := Bool.eq_false_iff.mpr h3n
        have ⟨he20, _⟩ := herr3.mp rfl; have ⟨he10, _⟩ := herr2.mp he20
        have ⟨_, hu1Eq⟩ := hu1 he10; have ⟨_, hu2Eq⟩ := hu2 he20; have ⟨_, hu3Eq⟩ := hu3 rfl
        have hniLt : ni.toNat < E.nps.length := by
          have := bv64_lt_of_ule_false h1f; have := E.hlenN; omega
        have htiLt : ti.toNat < E.eps.length := by
          have := bv64_lt_of_ule_false h2f; have := E.hlenE; omega
        have hniSz : ni.toNat < E.nvs.size := by have := E.hlenN; have := E.hszN; omega
        have htiSz : ti.toNat < E.evs.size := by have := E.hlenE; have := E.hszE; omega
        have hncLe : nc.toNat ≤ 256 := by
          have : ¬ 256 < nc.toNat := by simpa [BitVec.ult, decide_eq_true_eq] using h3f
          omega
        have hnc0 : nc = 0#64 := BitVec.eq_of_toNat_eq (by
          change nc.toNat = 0; by_cases hz : nc.toNat = 0; · exact hz
          exact False.elim (hnp ⟨ni32.toNat, ti32.toNat, nc32.toNat, _, _, _, hu1Eq, hu2Eq, hu3Eq,
            by have := E.hlenN; omega, by have := E.hlenE; omega, by omega, by omega⟩))
        have hgt0 : (0#64 : BitVec 64).ult nc = false := by rw [hnc0]; rfl
        have hKeep3 : ∃ _ : Unit, (M.inv rt E.st E.roots ⋆ E.sfCur pos3 0#32) m3 :=
          ⟨(), by dsimp only [IndtypeCtx.sfCur]; unfold sfCursorMem; framecalc using hm3⟩
        clear hm3; sym => fsteps_nogrp; ftactic =>
          rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩; sym => fsteps; ftactic =>
            rcases hKeep3 with ⟨_, hm3⟩; clear hm3Chk
            refine sf_wp_call_scalar hB.hListNil ?_
            obtain ⟨st0, hp0, hdenNil, hm0⟩ := M.scalar_intro rt E.st E.roots 1#64 (.ctorList [])
              (E.sfCur pos3 0#32) m3 LkDecScalarVal.ctorListNil hm3
            clear hm3; sym => fsteps_nogrp; ftactic =>
              rintro ⟨_Jct, ⟨⟩⟩ ⟨hJct, _⟩; dsimp only [Blocks.get] at hJct
              have hDone : _Jct (1#64, ()) m3 := by
                apply hJct; clear hJct
                let itM : LkInductiveType :=
                  { name := E.nvs[ni.toNat]'hniSz, type := E.evs[ti.toNat]'htiSz, ctors := [] }
                have hdenN0 := E.htdN.2.1 ni.toNat hniSz hniLt
                have hdenE0 := E.htdE.2.1 ti.toNat htiSz htiLt
                have hnmPosR : 0 < E.roots (E.nps[ni.toNat]'hniLt) :=
                  E.hsubN _ (bagOfNzList_pos_of_getElem hniLt (M.den_ne_zero E.st _ _ hdenN0))
                have htyPosR : 0 < E.roots (E.eps[ti.toNat]'htiLt) :=
                  E.hsubE _ (bagOfNzList_pos_of_getElem htiLt (M.den_ne_zero E.st _ _ hdenE0))
                obtain ⟨Rnm, hm0Nm⟩ := tbl_name_cell_at hniLt (by rw [E.hlenN]; exact E.hfitN)
                  (m := m3)
                  (by dsimp only [IndtypeCtx.sfCur, IndtypeCtx.Ftbl] at hm0; framecalc using hm0)
                have hKeep0 : ∃ _ : Unit, _ := ⟨(), hm0⟩; clear hm0; sym => fsteps; ftactic =>
                  rcases hKeep0 with ⟨_, hm0⟩; clear hm0Nm
                  refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                  refine ⟨rt, st0, bagAdd (bagSingle 1#64) E.roots, _, bagAdd_pos_right hnmPosR,
                    hm0, fun st4 m4 hp4 hm4 => ?_⟩
                  clear hm0
                  obtain ⟨Rty, hm4Ty⟩ := tbl_expr_cell_at htiLt (by rw [E.hlenE]; exact E.hfitE)
                    (m := m4)
                    (by dsimp only [IndtypeCtx.sfCur, IndtypeCtx.Ftbl] at hm4; framecalc using hm4)
                  have hKeep4 : ∃ _ : Unit, _ := ⟨(), hm4⟩; clear hm4; sym => fsteps; ftactic =>
                    rcases hKeep4 with ⟨_, hm4⟩; clear hm4Ty
                    refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                    refine ⟨rt, st4, bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                        (bagAdd (bagSingle 1#64) E.roots), _,
                      bagAdd_pos_right (bagAdd_pos_right htyPosR), hm4, fun st5 m5 hp5 hm5 => ?_⟩
                    clear hm4
                    have hp05 : M.PreservesRoots E.st st5 E.roots :=
                      (DecodeModel.PreservesRoots.trans hp0
                        (DecodeModel.PreservesRoots.of_add_right hp4)).trans
                        (DecodeModel.PreservesRoots.of_add_right
                          (DecodeModel.PreservesRoots.of_add_right hp5))
                    dsimp only [Arg.val] at hm5; rw [bagAdd_swap3] at hm5
                    obtain ⟨Rnm5, hm5Nm⟩ := tbl_name_cell_at hniLt (by rw [E.hlenN]; exact E.hfitN)
                      (m := m5)
                      (by dsimp only [IndtypeCtx.sfCur, IndtypeCtx.Ftbl] at hm5
                          framecalc using hm5)
                    obtain ⟨Rty5, hm5Ty⟩ := tbl_expr_cell_at htiLt (by rw [E.hlenE]; exact E.hfitE)
                      (m := m5)
                      (by dsimp only [IndtypeCtx.sfCur, IndtypeCtx.Ftbl] at hm5
                          framecalc using hm5)
                    have hKeepTy5 : ∃ _ : Unit, _ := ⟨(), hm5Ty⟩
                    have hKeep5 : ∃ _ : Unit, _ := ⟨(), hm5⟩
                    clear hm5 hm5Ty; sym => fsteps; ftactic =>
                      clear hm5Nm; rcases hKeepTy5 with ⟨_, hm5Ty⟩; sym => fsteps; ftactic =>
                        rcases hKeep5 with ⟨_, hm5⟩; clear hm5Ty
                        refine sf_wp_call_m hB.hIndtypeMk (lkCtor3ObjSpec_mono M _) ?_
                          (fun _ _ h => h)
                        refine ⟨st5, E.roots, .name (E.nvs[ni.toNat]'hniSz),
                          .expr (E.evs[ti.toNat]'htiSz), .ctorList [], .indType itM, _,
                          ⟨_, _, _, rfl, rfl, rfl, rfl⟩,
                          hp5.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                            (hp4.1 _ _ (bagAdd_pos_right hnmPosR) (hp0.1 _ _ hnmPosR hdenN0)),
                          hp5.1 _ _ (bagAdd_pos_right (bagAdd_pos_right htyPosR))
                            (hp4.1 _ _ (bagAdd_pos_right htyPosR) (hp0.1 _ _ htyPosR hdenE0)),
                          hp5.1 _ _ (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))
                            (hp4.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hdenNil), hm5,
                          fun stO exO mO hpO hmO => by
                            dsimp only [IndtypeCtx.sfCur] at hmO; unfold sfCursorMem at hmO
                            sym => fsteps; ftactic =>
                              exact E.hk 0#64 pos3 2#32 stO exO _ hpos3 (hp05.trans hpO)
                                (by dsimp only [IndtypeCtx.Ftbl] at *
                                    unfold sfCursorMem; framecalc)
                                (fun h => absurd rfl h),
                          fun it st6 m6 hitNe hp6 hdenIt hm6 => by
                            sym => fsteps; ftactic =>
                              refine E.hk it pos3 0#32 st6 (bagSingle it) m6 hpos3 (hp05.trans hp6)
                                (by dsimp only [IndtypeCtx.sfCur, IndtypeCtx.Ftbl] at hm6
                                    framecalc using hm6)
                                fun _ => ⟨rfl, rfl, itM, ?_, hdenIt⟩
                              have hd := decIndtype_finish_dec E.nvs E.evs E.bs E.pos pos1 pos2 pos3
                                pos3 ni32 ti32 nc32 [] (by omega) (by omega) (by omega) hu1Eq hu2Eq
                                hu3Eq (by have : nc32.toNat = 0 := by rw [← hncNat, hnc0]; rfl
                                          rw [this]; rfl)
                              simpa [itM, hniNat, htiNat] using hd⟩
              clear hJct; sym => fsteps

private theorem dec_indtype_free_fail_cps {M : DecodeModel} {rt c tbl carr nc : BitVec 64}
    {m : Mem 64} {Q : Post [i64]} (E : IndtypeCtx M rt c tbl m Q) {st0 stL stF : M.St}
    {tokA : M.RawTok} {cptrs : List (BitVec 64)} {posF : Nat} {errF : BitVec 32} {exF : Bag}
    {mF : Mem 64} (hcarrNe : carr ≠ 0#64) (hncPos : 0 < nc.toNat) (hfitC : nc.toNat * 8 < 2 ^ 64)
    (hlenC : cptrs.length = nc.toNat) (hposF : posF ≤ E.bs.length)
    (hp0 : M.PreservesRoots E.st st0 E.roots) (hpL : M.PreservesRoots E.st stL E.roots)
    (hliveL : M.rawLive stL carr (nc.toNat * 8) tokA)
    (hneA : ∀ q sz tk, M.rawLive st0 q sz tk → q ≠ carr)
    (hpF : M.PreservesRoots stL stF (bagAdd (bagOfNzList cptrs) (bagAdd (bagSingle 1#64) E.roots)))
    (hmF : (M.inv rt stF (bagAdd exF (bagAdd (bagOfNzList cptrs) (bagAdd (bagSingle 1#64) E.roots)))
      ⋆ E.sfCur posF errF ⋆ array64 carr cptrs ⋆ M.rawSlack carr (nc.toNat * 8) tokA) mF) :
    sfCps (univFreeObjArraySpec M) (rt, carr, nc, ()) (fun () mG => Q (0#64, ()) mG) mF :=
  free_obj_array_err_cps (exF := bagAdd exF (bagSingle 1#64)) (Frame := E.sfCur posF errF)
    E.hrt hcarrNe hncPos hfitC hlenC (hpF.2 carr _ tokA hliveL)
    (fun q sz tk hl => hneA q sz tk (hp0.2 q sz tk hl))
    (hpL.trans (DecodeModel.PreservesRoots.of_add_right
      (DecodeModel.PreservesRoots.of_add_right hpF)))
    (by have hb : bagAdd exF (bagAdd (bagOfNzList cptrs) (bagAdd (bagSingle 1#64) E.roots)) =
          bagAdd (bagOfNzList cptrs) (bagAdd (bagAdd exF (bagSingle 1#64)) E.roots) := by
          funext q; dsimp only [bagAdd]; omega
        rw [hb] at hmF; framecalc using hmF)
    fun stG exG mG hpG hmG => E.hk 0#64 posF errF stG exG mG hposF hpG
      (by dsimp only [IndtypeCtx.sfCur, IndtypeCtx.Ftbl] at hmG; framecalc using hmG)
      (fun h => absurd rfl h)

private theorem dec_indtype_pos_wp {M : DecodeModel} {Γ : Env}
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hAllocZ : Γ.Has "lk_sf_alloc_zero_u64s" (univAllocZeroU64sSpec M))
    (hFreeArr : Γ.Has "lk_sf_free_obj_array" (univFreeObjArraySpec M))
    (hB : DecodeBaseSpecs M Γ)
    {rt c tbl : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (E : IndtypeCtx M rt c tbl m Q)
    (hposC : indtypeHasPosCtors E.nn.toNat E.ne.toNat (E.bs.drop E.pos)) :
    Func.wp Γ lk_sf_dec_indtype.body (rt, c, tbl, ()) m Q X := by
  rcases hposC with ⟨niM, tiM, ncM, r1, r2, r3, hdu1, hdu2, hdu3, hniM, htiM, hncMpos, hncMle⟩
  have hlen12 : E.pos + 12 ≤ E.bs.length := indtypeHasPosCtors_len12 hdu1 hdu2 hdu3
  dsimp [lk_sf_dec_indtype]; unfold Func.wp lk_sf_dec_indtype_body
  refine sf_wp_call_m hU32 univCurU32Spec_mono
    ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, E.hpos, E.hfit,
      by have hm0 := E.hm; dsimp only [IndtypeCtx.Ftbl]; framecalc using hm0,
      fun ni32 pos1 err1 m1 hpos1 hm1 herr1 hu1 => ?_⟩ (fun _ _ h => h)
  have he10 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩; subst he10
  obtain ⟨hpos1Eq, hu1Eq⟩ := hu1 rfl
  sym => fsteps; ftactic =>
    refine sf_wp_call_m hU32 univCurU32Spec_mono
      ⟨E.buf, E.bs, pos1, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit, hm1,
        fun ti32 pos2 err2 m2 hpos2 hm2 herr2 hu2 => ?_⟩ (fun _ _ h => h)
    have he20 : err2 = 0#32 := herr2.mpr ⟨rfl, by omega⟩; subst he20
    obtain ⟨hpos2Eq, hu2Eq⟩ := hu2 rfl
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hU32 univCurU32Spec_mono
        ⟨E.buf, E.bs, pos2, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos2, E.hfit, hm2,
          fun nc32 pos3 err3 m3 hpos3 hm3 herr3 hu3 => ?_⟩ (fun _ _ h => h)
      have he30 : err3 = 0#32 := herr3.mpr ⟨rfl, by omega⟩; subst he30
      obtain ⟨hpos3Eq, hu3Eq⟩ := hu3 rfl
      clear hm1 hm2
      rw [hu1Eq] at hdu1; rcases Prod.mk.inj (Option.some.inj hdu1) with ⟨hniEq, hr1Eq⟩
      rw [← hr1Eq, hu2Eq] at hdu2; rcases Prod.mk.inj (Option.some.inj hdu2) with ⟨htiEq, hr2Eq⟩
      rw [← hr2Eq, hu3Eq] at hdu3; rcases Prod.mk.inj (Option.some.inj hdu3) with ⟨hncEq, _⟩
      let ni : BitVec 64 := ni32.setWidth 64; let ti : BitVec 64 := ti32.setWidth 64
      let nc : BitVec 64 := nc32.setWidth 64
      have hniNat : ni.toNat = ni32.toNat := bv64_setWidth32_toNat ni32
      have htiNat : ti.toNat = ti32.toNat := bv64_setWidth32_toNat ti32
      have hncNat : nc.toNat = nc32.toNat := bv64_setWidth32_toNat nc32
      have hln := E.hlenN; have hsn := E.hszN; have hle := E.hlenE; have hse := E.hszE
      have hniLt : ni.toNat < E.nps.length := (by omega)
      have htiLt : ti.toNat < E.eps.length := (by omega)
      have ⟨hniSz, htiSz⟩ : ni.toNat < E.nvs.size ∧ ti.toNat < E.evs.size := by omega
      have hncPos : 0 < nc.toNat := (by omega); have hncLe : nc.toNat ≤ 256 := by omega
      have h1f : E.nn.ule ni = false := by unfold BitVec.ule; exact decide_eq_false (by omega)
      have h2f : E.ne.ule ti = false := by unfold BitVec.ule; exact decide_eq_false (by omega)
      have h3f : (256#64 : BitVec 64).ult nc = false := by
        have h256 : (256#64 : BitVec 64).toNat = 256 := rfl
        unfold BitVec.ult; exact decide_eq_false (by omega)
      have hgt0 : (0#64 : BitVec 64).ult nc = true := by
        unfold BitVec.ult; exact decide_eq_true hncPos
      unfold sfCursorMem at hm3
      obtain ⟨R3, hm3Chk⟩ : ∃ R3, (cell (t := i32) (c + 24#64) 0#32 ⋆
          cell64 (tbl + 8#64) E.nn ⋆ cell64 (tbl + 40#64) E.ne ⋆ R3) m3 := by
        dsimp only [IndtypeCtx.Ftbl] at hm3; unfold lkSfDecTablesMem at hm3
        exact ⟨_, by framecalc using hm3⟩
      have hKeep3 : ∃ _ : Unit, (M.inv rt E.st E.roots ⋆ E.sfCur pos3 0#32) m3 :=
        ⟨(), by dsimp only [IndtypeCtx.sfCur]; unfold sfCursorMem; framecalc using hm3⟩
      clear hm3; sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩; sym => fsteps; ftactic =>
          rcases hKeep3 with ⟨_, hm3⟩; clear hm3Chk
          refine sf_wp_call_scalar hB.hListNil ?_
          obtain ⟨st0, hp0, hdenNil, hm0⟩ := M.scalar_intro rt E.st E.roots 1#64 (.ctorList [])
            (E.sfCur pos3 0#32) m3 LkDecScalarVal.ctorListNil hm3
          clear hm3; sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Jct, ⟨⟩⟩ ⟨hJct, _⟩; dsimp only [Blocks.get] at hJct
            have hAfterCt (ctors : BitVec 64) (csM : List LkConstructor) (posC : Nat)
                (stC : M.St) (mC : Mem 64) (hposC : posC ≤ E.bs.length)
                (hpC : M.PreservesRoots E.st stC E.roots) (hdenCt : M.den stC ctors (.ctorList csM))
                (hdecCs : univDecCtorsAux E.nvs E.evs nc.toNat (E.bs.drop pos3) =
                  some (csM, E.bs.drop posC))
                (hmC : (M.inv rt stC (bagAdd (bagSingle ctors) E.roots) ⋆ E.sfCur posC 0#32) mC) :
                _Jct (ctors, ()) mC := by
              apply hJct; clear hJct
              let itM : LkInductiveType :=
                { name := E.nvs[ni.toNat]'hniSz, type := E.evs[ti.toNat]'htiSz, ctors := csM }
              have hdenN0 := E.htdN.2.1 ni.toNat hniSz hniLt
              have hdenE0 := E.htdE.2.1 ti.toNat htiSz htiLt
              have hnmPosR : 0 < E.roots (E.nps[ni.toNat]'hniLt) :=
                E.hsubN _ (bagOfNzList_pos_of_getElem hniLt (M.den_ne_zero E.st _ _ hdenN0))
              have htyPosR : 0 < E.roots (E.eps[ti.toNat]'htiLt) :=
                E.hsubE _ (bagOfNzList_pos_of_getElem htiLt (M.den_ne_zero E.st _ _ hdenE0))
              obtain ⟨Rnm, hmCNm⟩ := tbl_name_cell_at hniLt (by rw [E.hlenN]; exact E.hfitN)
                (m := mC)
                (by dsimp only [IndtypeCtx.sfCur, IndtypeCtx.Ftbl] at hmC; framecalc using hmC)
              have hKeepC : ∃ _ : Unit, _ := ⟨(), hmC⟩; clear hmC; sym => fsteps; ftactic =>
                rcases hKeepC with ⟨_, hmC⟩; clear hmCNm
                refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                refine ⟨rt, stC, bagAdd (bagSingle ctors) E.roots, _, bagAdd_pos_right hnmPosR,
                  hmC, fun st4 m4 hp4 hm4 => ?_⟩
                clear hmC
                obtain ⟨Rty, hm4Ty⟩ := tbl_expr_cell_at htiLt (by rw [E.hlenE]; exact E.hfitE)
                  (m := m4)
                  (by dsimp only [IndtypeCtx.sfCur, IndtypeCtx.Ftbl] at hm4; framecalc using hm4)
                have hKeep4 : ∃ _ : Unit, _ := ⟨(), hm4⟩; clear hm4; sym => fsteps; ftactic =>
                  rcases hKeep4 with ⟨_, hm4⟩; clear hm4Ty
                  refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                  refine ⟨rt, st4, bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                      (bagAdd (bagSingle ctors) E.roots), _,
                    bagAdd_pos_right (bagAdd_pos_right htyPosR), hm4, fun st5 m5 hp5 hm5 => ?_⟩
                  clear hm4
                  have hpC5 : M.PreservesRoots E.st st5 E.roots :=
                    (hpC.trans (DecodeModel.PreservesRoots.of_add_right hp4)).trans
                      (DecodeModel.PreservesRoots.of_add_right
                        (DecodeModel.PreservesRoots.of_add_right hp5))
                  dsimp only [Arg.val] at hm5; rw [bagAdd_swap3] at hm5
                  obtain ⟨Rnm5, hm5Nm⟩ := tbl_name_cell_at hniLt (by rw [E.hlenN]; exact E.hfitN)
                    (m := m5)
                    (by dsimp only [IndtypeCtx.sfCur, IndtypeCtx.Ftbl] at hm5; framecalc using hm5)
                  obtain ⟨Rty5, hm5Ty⟩ := tbl_expr_cell_at htiLt (by rw [E.hlenE]; exact E.hfitE)
                    (m := m5)
                    (by dsimp only [IndtypeCtx.sfCur, IndtypeCtx.Ftbl] at hm5; framecalc using hm5)
                  have hKeepTy5 : ∃ _ : Unit, _ := ⟨(), hm5Ty⟩
                  have hKeep5 : ∃ _ : Unit, _ := ⟨(), hm5⟩
                  clear hm5 hm5Ty; sym => fsteps; ftactic =>
                    clear hm5Nm; rcases hKeepTy5 with ⟨_, hm5Ty⟩; sym => fsteps; ftactic =>
                      rcases hKeep5 with ⟨_, hm5⟩; clear hm5Ty
                      refine sf_wp_call_m hB.hIndtypeMk (lkCtor3ObjSpec_mono M _) ?_
                        (fun _ _ h => h)
                      refine ⟨st5, E.roots, .name (E.nvs[ni.toNat]'hniSz),
                        .expr (E.evs[ti.toNat]'htiSz), .ctorList csM, .indType itM, _,
                        ⟨_, _, _, rfl, rfl, rfl, rfl⟩,
                        hp5.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                          (hp4.1 _ _ (bagAdd_pos_right hnmPosR) (hpC.1 _ _ hnmPosR hdenN0)),
                        hp5.1 _ _ (bagAdd_pos_right (bagAdd_pos_right htyPosR))
                          (hp4.1 _ _ (bagAdd_pos_right htyPosR) (hpC.1 _ _ htyPosR hdenE0)),
                        hp5.1 _ _ (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))
                          (hp4.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hdenCt), hm5,
                        fun stO exO mO hpO hmO => by
                          dsimp only [IndtypeCtx.sfCur] at hmO; unfold sfCursorMem at hmO
                          sym => fsteps; ftactic =>
                            exact E.hk 0#64 posC 2#32 stO exO _ hposC (hpC5.trans hpO)
                              (by dsimp only [IndtypeCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
                              (fun h => absurd rfl h),
                        fun it st6 m6 hitNe hp6 hdenIt hm6 => by
                          sym => fsteps; ftactic =>
                            refine E.hk it posC 0#32 st6 (bagSingle it) m6 hposC (hpC5.trans hp6)
                              (by dsimp only [IndtypeCtx.sfCur, IndtypeCtx.Ftbl] at hm6
                                  framecalc using hm6)
                              fun _ => ⟨rfl, rfl, itM, ?_, hdenIt⟩
                            have hd := decIndtype_finish_dec E.nvs E.evs E.bs E.pos pos1 pos2 pos3
                              posC ni32 ti32 nc32 csM (by omega) (by omega) (by omega) hu1Eq hu2Eq
                              hu3Eq (by simpa [hncNat] using hdecCs)
                            simpa [itM, hniNat, htiNat] using hd⟩
            clear hJct; sym => fsteps; ftactic =>
              refine sf_wp_call_m hAllocZ (univAllocZeroU64sSpec_mono M) ?_ (fun _ _ h => h)
              refine ⟨by dsimp only [Arg.val, Prod.fst]; change nc.toNat * 8 < 2 ^ 64; omega,
                st0, bagAdd (bagSingle 1#64) E.roots, E.sfCur pos3 0#32, hm0,
                fun stO mO hpO hmO => by
                  clear hAfterCt; dsimp only [IndtypeCtx.sfCur] at hmO; unfold sfCursorMem at hmO
                  sym => fsteps; ftactic =>
                    exact E.hk 0#64 pos3 2#32 stO (bagSingle 1#64) _ hpos3
                      (DecodeModel.PreservesRoots.trans hp0
                        (DecodeModel.PreservesRoots.of_add_right hpO))
                      (by dsimp only [IndtypeCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
                      (fun h => absurd rfl h),
                fun carr stA tokA mA hncNe hcarrNe hpA hliveA hneA hmA => ?_⟩
              dsimp only [Arg.val, Prod.fst] at hliveA hmA
              change M.rawLive stA carr (nc.toNat * 8) tokA at hliveA
              change (M.inv rt stA (bagAdd (bagSingle 1#64) E.roots) ⋆
                optRawArray64 M stA carr (List.replicate nc.toNat 0#64) (some tokA) ⋆
                E.sfCur pos3 0#32) mA at hmA
              obtain ⟨tA, htokEq, _, _, hmArr⟩ := optRawArray64_unpack_pos (m := mA)
                (xs := List.replicate nc.toNat 0#64) (by rw [List.length_replicate]; exact hncPos)
                (R := M.inv rt stA (bagAdd (bagSingle 1#64) E.roots) ⋆ E.sfCur pos3 0#32)
                (by framecalc using hmA)
              cases htokEq
              have hp0A : M.PreservesRoots E.st stA E.roots :=
                DecodeModel.PreservesRoots.trans hp0 (DecodeModel.PreservesRoots.of_add_right hpA)
              have hdenNilA := hpA.1 1#64 _ (bagAdd_pos_left (bagSingle_pos 1#64)) hdenNil
              sym => fsteps_nogrp; ftactic =>
                refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
                  (fun i => (i, ())) (fun i => nc.toNat - i.toNat)
                  (decIndtypeLoopInv M rt c E.buf carr nc E.bs pos3 E.pad E.st tokA E.nvs E.evs
                    E.roots E.Ftbl)
                  (fun _L hL => by
                    dsimp only [wp, vals, Arg.val]
                    refine hL 0#64 mA ⟨stA, pos3, List.replicate nc.toNat 0#64, #[],
                      Nat.zero_le _, hpos3, List.length_replicate, rfl, hp0A, hliveA, hdenNilA,
                      TableDen.init M stA nc.toNat LkDecVal.ctorDecl, rfl, ?_⟩
                    rw [bagOfNzList_replicate_zero, bagAdd_empty_left]
                    rw [List.length_replicate] at hmArr; dsimp only [IndtypeCtx.sfCur] at hmArr
                    framecalc using hmArr)
                  fun _L i ml ⟨stL, posL, cptrs, cvals, hile, hposL, hlenC, hszC, hpL, hliveL,
                      hdenNilL, htdC, hdecC, hml⟩ ih => ?_
                dsimp only [Blocks.get] at hml ⊢
                let restC := bagAdd (bagSingle 1#64) E.roots
                let curC := bagAdd (bagOfNzList cptrs) restC
                by_cases hilt : i.toNat < nc.toNat
                · have hult : i.ult nc = true := by simp [BitVec.ult, hilt]
                  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) :=
                    sfBv64MulEq i 8 (by decide) (by omega)
                  have hFreeFail (posF : Nat) (errF : BitVec 32) (stF : M.St) (exF : Bag)
                      (mF : Mem 64) (hposF : posF ≤ E.bs.length)
                      (hpF : M.PreservesRoots stL stF curC)
                      (hmF : (M.inv rt stF (bagAdd exF curC) ⋆ E.sfCur posF errF ⋆
                        array64 carr cptrs ⋆ M.rawSlack carr (nc.toNat * 8) tokA) mF) :
                      sfCps (univFreeObjArraySpec M) (rt, carr, nc, ())
                        (fun () mG => Q (0#64, ()) mG) mF :=
                    dec_indtype_free_fail_cps E hcarrNe hncPos (by omega) hlenC hposF hp0 hpL
                      hliveL hneA hpF hmF
                  sym => fsteps; ftactic =>
                    refine sf_wp_call_m hU32 univCurU32Spec_mono
                      ⟨E.buf, E.bs, posL, 0#32, E.pad, M.inv rt stL curC ⋆ array64 carr cptrs ⋆
                        M.rawSlack carr (nc.toNat * 8) tokA ⋆ E.Ftbl, hposL, E.hfit,
                        by framecalc using hml, fun cni32 posA errA mA hposA hmA herrA huc1 => ?_⟩
                      (fun _ _ h => h)
                    clear hml; sym => fsteps; ftactic =>
                      refine sf_wp_call_m hU32 univCurU32Spec_mono
                        ⟨E.buf, E.bs, posA, errA, E.pad, M.inv rt stL curC ⋆ array64 carr cptrs ⋆
                          M.rawSlack carr (nc.toNat * 8) tokA ⋆ E.Ftbl, hposA, E.hfit, hmA,
                          fun cti32 posB errB mB hposB hmB herrB huc2 => ?_⟩ (fun _ _ h => h)
                      clear hmA
                      let cni : BitVec 64 := cni32.setWidth 64
                      let cti : BitVec 64 := cti32.setWidth 64
                      have hcniNat : cni.toNat = cni32.toNat := bv64_setWidth32_toNat cni32
                      have hctiNat : cti.toNat = cti32.toNat := bv64_setWidth32_toNat cti32
                      unfold sfCursorMem at hmB
                      by_cases hbadC : errB ≠ 0#32 ∨ E.nn.ule cni = true ∨ E.ne.ule cti = true
                      · clear ih hAfterCt
                        obtain ⟨Rbad, hmB3⟩ : ∃ Rbad, (cell (t := i32) (c + 24#64) errB ⋆
                            cell64 (tbl + 8#64) E.nn ⋆ cell64 (tbl + 40#64) E.ne ⋆ Rbad) mB := by
                          dsimp only [IndtypeCtx.Ftbl] at hmB; unfold lkSfDecTablesMem at hmB
                          exact ⟨_, by framecalc using hmB⟩
                        sym => fsteps_nogrp; ftactic =>
                          rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
                          have hFail : _J () mB := by
                            clear hmB3; apply hJ; sym => fsteps; ftactic =>
                              refine sf_wp_call_m hFreeArr (univFreeObjArraySpec_mono M) ?_
                                (fun () mG (hq : Q (0#64, ()) mG) => by sym => fsteps)
                              exact hFreeFail posB 1#32 stL bagEmpty _ hposB
                                (DecodeModel.PreservesRoots.refl _ _)
                                (by rw [bagAdd_empty_left]; dsimp only [IndtypeCtx.sfCur]
                                    unfold sfCursorMem; framecalc)
                          clear hJ hmB
                          by_cases heB : errB ≠ 0#32; · sym => fsteps
                          have := Classical.not_not.mp heB; subst this
                          by_cases h1 : E.nn.ule cni = true; · sym => fsteps
                          have h1f := Bool.eq_false_iff.mpr h1
                          have h2 : E.ne.ule cti = true := by
                            rcases hbadC with h | h | h
                            · exact absurd rfl h
                            · exact absurd h h1
                            · exact h
                          sym => fsteps
                      · have ⟨heBn, hrestC⟩ := not_or.mp hbadC; have ⟨h1n, h2n⟩ := not_or.mp hrestC
                        have heB0 : errB = 0#32 := Classical.not_not.mp heBn; subst heB0
                        have h1f := Bool.eq_false_iff.mpr h1n; have h2f := Bool.eq_false_iff.mpr h2n
                        have ⟨heA0, _⟩ := herrB.mp rfl
                        have ⟨_, huc1Eq⟩ := huc1 heA0; have ⟨_, huc2Eq⟩ := huc2 rfl
                        have hln := E.hlenN; have hsn := E.hszN
                        have hle := E.hlenE; have hse := E.hszE
                        have hcniLt : cni.toNat < E.nps.length := by
                          have := bv64_lt_of_ule_false h1f; omega
                        have hctiLt : cti.toNat < E.eps.length := by
                          have := bv64_lt_of_ule_false h2f; omega
                        have hcniSz : cni.toNat < E.nvs.size := by omega
                        have hctiSz : cti.toNat < E.evs.size := by omega
                        have hdenCN0 := E.htdN.2.1 cni.toNat hcniSz hcniLt
                        have hdenCE0 := E.htdE.2.1 cti.toNat hctiSz hctiLt
                        have hcnPosR : 0 < E.roots (E.nps[cni.toNat]'hcniLt) := E.hsubN _
                          (bagOfNzList_pos_of_getElem hcniLt (M.den_ne_zero E.st _ _ hdenCN0))
                        have hctPosR : 0 < E.roots (E.eps[cti.toNat]'hctiLt) := E.hsubE _
                          (bagOfNzList_pos_of_getElem hctiLt (M.den_ne_zero E.st _ _ hdenCE0))
                        have hcnPosC : 0 < curC (E.nps[cni.toNat]'hcniLt) :=
                          bagAdd_pos_right (bagAdd_pos_right hcnPosR)
                        obtain ⟨RchkB, hmBChk⟩ := tbl_chk_name_cell_at hcniLt
                          (by rw [E.hlenN]; exact E.hfitN) (m := mB)
                          (by dsimp only [IndtypeCtx.Ftbl] at hmB; framecalc using hmB)
                        have hKeepChkB : ∃ _ : Unit, _ := ⟨(), hmBChk⟩
                        have hKeepB : ∃ _ : Unit, (M.inv rt stL curC ⋆ E.sfCur posB 0#32 ⋆
                            array64 carr cptrs ⋆ M.rawSlack carr (nc.toNat * 8) tokA) mB :=
                          ⟨(), by dsimp only [IndtypeCtx.sfCur]; unfold sfCursorMem
                                  framecalc using hmB⟩
                        clear hmBChk; sym => fsteps_nogrp; ftactic =>
                          rintro ⟨_J1, ⟨⟩⟩ ⟨_, _⟩; clear hmB; rcases hKeepChkB with ⟨_, hmBChk⟩
                          sym => fsteps; ftactic =>
                            rcases hKeepB with ⟨_, hmB⟩; clear hmBChk
                            refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                            refine ⟨rt, stL, curC, _, hcnPosC, by framecalc using hmB,
                              fun st1 m1 hp1 hm1 => ?_⟩
                            clear hmB
                            obtain ⟨Rct, hm1Ct⟩ := tbl_expr_cell_at hctiLt
                              (by rw [E.hlenE]; exact E.hfitE) (m := m1)
                              (by dsimp only [IndtypeCtx.sfCur, IndtypeCtx.Ftbl] at hm1
                                  framecalc using hm1)
                            have hctPos1 : 0 < bagAdd (bagSingle (E.nps[cni.toNat]'hcniLt))
                                curC (E.eps[cti.toNat]'hctiLt) :=
                              bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hctPosR))
                            have hKeep1 : ∃ _ : Unit, _ := ⟨(), hm1⟩; clear hm1
                            sym => fsteps; ftactic =>
                              rcases hKeep1 with ⟨_, hm1⟩; clear hm1Ct
                              refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                              refine ⟨rt, st1, bagAdd (bagSingle (E.nps[cni.toNat]'hcniLt)) curC,
                                _, hctPos1, hm1, fun st2 m2 hp2 hm2 => ?_⟩
                              clear hm1
                              have hpL2 : M.PreservesRoots stL st2 curC :=
                                hp1.trans (DecodeModel.PreservesRoots.of_add_right hp2)
                              dsimp only [Arg.val] at hm2; rw [bagAdd_swap2] at hm2
                              obtain ⟨Rcn2, hm2Cn⟩ := tbl_name_cell_at hcniLt
                                (by rw [E.hlenN]; exact E.hfitN) (m := m2)
                                (by dsimp only [IndtypeCtx.sfCur, IndtypeCtx.Ftbl] at hm2
                                    framecalc using hm2)
                              obtain ⟨Rct2, hm2Ct⟩ := tbl_expr_cell_at hctiLt
                                (by rw [E.hlenE]; exact E.hfitE) (m := m2)
                                (by dsimp only [IndtypeCtx.sfCur, IndtypeCtx.Ftbl] at hm2
                                    framecalc using hm2)
                              have hKeepCt2 : ∃ _ : Unit, _ := ⟨(), hm2Ct⟩
                              have hKeep2 : ∃ _ : Unit, _ := ⟨(), hm2⟩
                              clear hm2 hm2Ct; sym => fsteps; ftactic =>
                                clear hm2Cn; rcases hKeepCt2 with ⟨_, hm2Ct⟩
                                sym => fsteps; ftactic =>
                                  rcases hKeep2 with ⟨_, hm2⟩; clear hm2Ct
                                  refine sf_wp_call_m hB.hCtorDeclMk (lkCtor2ObjSpec_mono M _)
                                    ?_ (fun _ _ h => h)
                                  refine ⟨st2, curC, .name (E.nvs[cni.toNat]'hcniSz),
                                    .expr (E.evs[cti.toNat]'hctiSz),
                                    .ctorDecl ⟨E.nvs[cni.toNat]'hcniSz, E.evs[cti.toNat]'hctiSz⟩,
                                    _, ⟨_, _, rfl, rfl, rfl⟩,
                                    hp2.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                                      (hp1.1 _ _ hcnPosC (hpL.1 _ _ hcnPosR hdenCN0)),
                                    hp2.1 _ _ hctPos1
                                      (hp1.1 _ _ (bagAdd_pos_right (bagAdd_pos_right hctPosR))
                                        (hpL.1 _ _ hctPosR hdenCE0)), hm2,
                                    fun stO exO mO hpO hmO => by
                                      clear ih hAfterCt; dsimp only [IndtypeCtx.sfCur] at hmO
                                      unfold sfCursorMem at hmO; sym => fsteps; ftactic =>
                                        refine sf_wp_call_m hFreeArr (univFreeObjArraySpec_mono M)
                                          ?_ (fun () mG (hq : Q (0#64, ()) mG) => by sym => fsteps)
                                        exact hFreeFail posB 2#32 stO exO _ hposB (hpL2.trans hpO)
                                          (by dsimp only [IndtypeCtx.sfCur]; unfold sfCursorMem
                                              framecalc),
                                    fun cd st3 m3 hcdNe hp3 hdenCd hm3 => ?_⟩
                                  have hiLt : i.toNat < cptrs.length := by omega
                                  have hcell := univ_array64_cell_at hiLt (by omega)
                                    (R := M.inv rt st3 (bagAdd (bagSingle cd) curC) ⋆
                                      E.sfCur posB 0#32 ⋆ M.rawSlack carr (nc.toNat * 8) tokA)
                                    (m := m3) (by framecalc using hm3)
                                  rw [← hm8] at hcell
                                  have hNext : ∃ _ : Unit, ∀ y my,
                                      nc.toNat - y.toNat < nc.toNat - i.toNat →
                                      decIndtypeLoopInv M rt c E.buf carr nc E.bs pos3 E.pad E.st
                                        tokA E.nvs E.evs E.roots E.Ftbl y my → _L (y, ()) my :=
                                    ⟨(), ih⟩
                                  clear ih hm2 hm3 hFreeFail
                                  sym => fsteps_nogrp; ftactic =>
                                    rename_i m4 hm4; rcases hNext with ⟨_, hNext⟩
                                    have hset := univ_array64_set_at hiLt (v := cd) (by omega)
                                      (R := M.inv rt st3 (bagAdd (bagSingle cd) curC) ⋆
                                        sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length)
                                          (BitVec.ofNat 64 posB) 0#32 E.pad ⋆ bytes E.buf E.bs ⋆
                                        M.rawSlack carr (nc.toNat * 8) tokA ⋆ E.Ftbl)
                                      (m := m4)
                                      (by dsimp only [IndtypeCtx.sfCur] at hm4; rw [← hm8]
                                          framecalc using hm4)
                                    refine hNext (i + 1#64) m4 (by rw [hi1]; omega)
                                      (decIndtypeLoopInv_step hilt hncLe hposB hlenC hszC hpL
                                        hliveL hdenNilL htdC hdecC (by omega) (by omega) huc1Eq
                                        huc2Eq hcdNe (hpL2.trans hp3)
                                        (by simpa [hcniNat, hctiNat] using hdenCd) hset)
                · have hult : i.ult nc = false := by simp [BitVec.ult, hilt]
                  have hiEq : i.toNat = nc.toNat := by omega
                  rw [hiEq] at hszC hdecC; clear ih
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_while_record_mem (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
                      (fun p => (p.2, p.1, ())) (fun p => p.1.toNat)
                      (decIndtypeRevInv M rt c E.buf carr nc E.bs posL E.pad E.st tokA cvals
                        E.roots E.Ftbl)
                      (fun _L2 hL2 => hL2 (nc, 1#64) ml
                        (decIndtypeRevInv_init hlenC hszC hpL hliveL hdenNilL htdC hml))
                      fun _L2 ⟨k, cts⟩ ml2 ⟨stK, cpK, hkle, hlenK, hpK, hliveK, htdK, hdenCtK,
                          hml2⟩ ih2 => ?_
                    dsimp only [Blocks.get, Prod.fst, Prod.snd] at hkle htdK hdenCtK hml2 ⊢
                    by_cases hkPos : 0 < k.toNat
                    · have hgt : (0#64 : BitVec 64).ult k = true := by
                        unfold BitVec.ult; exact decide_eq_true hkPos
                      let k1 : BitVec 64 := k - 1#64
                      have hk1Nat : k1.toNat = k.toNat - 1 := by
                        dsimp only [k1]; rw [BitVec.toNat_sub_of_le
                          (by rw [BitVec.le_def]; change 1 ≤ k.toNat; omega)]; rfl
                      have hk1Lt : k1.toNat < cpK.length := by omega
                      have hm8k : k1 * 8#64 = BitVec.ofNat 64 (k1.toNat * 8) :=
                        sfBv64MulEq k1 8 (by decide) (by omega)
                      have hcellK := univ_array64_cell_at hk1Lt (by omega)
                        (R := M.inv rt stK (bagAdd (bagSingle cts) (bagAdd (bagOfNzList cpK)
                          E.roots)) ⋆ E.sfCur posL 0#32 ⋆ M.rawSlack carr (nc.toNat * 8) tokA)
                        (m := ml2) (by dsimp only [IndtypeCtx.sfCur]; framecalc using hml2)
                      rw [← hm8k] at hcellK
                      have hdenCdK : M.den stK (cpK[k1.toNat]'hk1Lt)
                          (.ctorDecl (cvals[k1.toNat]'(by omega))) := by
                        have h1 := htdK.2.1 k1.toNat (by simp [hszC]; omega) hk1Lt
                        simpa [Array.getElem_extract] using h1
                      have hbagClr := bagOfNzList_clear_nz hk1Lt (M.den_ne_zero stK _ _ hdenCdK)
                      clear hml2; sym => fsteps; ftactic =>
                        rename_i ml3 hml3
                        have hsetZ := univ_array64_set_at hk1Lt (v := 0#64) (by omega)
                          (R := M.inv rt stK (bagAdd (bagSingle cts) (bagAdd (bagOfNzList cpK)
                            E.roots)) ⋆ E.sfCur posL 0#32 ⋆ M.rawSlack carr (nc.toNat * 8) tokA)
                          (m := ml3) (by rw [← hm8k]; framecalc using hml3)
                        have hbagCons : bagAdd (bagSingle cts) (bagAdd (bagOfNzList cpK) E.roots) =
                            bagAdd (bagSingle (cpK[k1.toNat]'hk1Lt)) (bagAdd (bagSingle cts)
                              (bagAdd (bagOfNzList (cpK.set k1.toNat 0#64)) E.roots)) := by
                          rw [hbagClr]; funext q; dsimp only [bagAdd]; omega
                        rw [hbagCons] at hsetZ
                        refine sf_wp_call_m hB.hListCons (lkCtor2ObjSpec_mono M _) ?_
                          (fun _ _ h => h)
                        refine ⟨stK, bagAdd (bagOfNzList (cpK.set k1.toNat 0#64)) E.roots,
                          .ctorDecl (cvals[k1.toNat]'(by omega)),
                          .ctorList (cvals.toList.drop k.toNat),
                          .ctorList ((cvals[k1.toNat]'(by omega)) :: cvals.toList.drop k.toNat),
                          E.sfCur posL 0#32 ⋆ array64 carr (cpK.set k1.toNat 0#64) ⋆
                          M.rawSlack carr (nc.toNat * 8) tokA, LkDecListConsStep.ctor _ _,
                          hdenCdK, hdenCtK, by framecalc using hsetZ,
                          fun stO exO mO hpO hmO => by
                            clear ih2 hAfterCt; dsimp only [IndtypeCtx.sfCur] at hmO
                            unfold sfCursorMem at hmO; sym => fsteps; ftactic =>
                              rename_i mE pk pk_h _ hmE; subst pk_h
                              refine sf_wp_call_m hFreeArr (univFreeObjArraySpec_mono M) ?_
                                (fun () mG (hq : Q (0#64, ()) mG) => by sym => fsteps)
                              exact free_obj_array_err_cps (ptrs := cpK.set k1.toNat 0#64)
                                (exF := exO) (Frame := E.sfCur posL 2#32) E.hrt hcarrNe hncPos
                                (by change nc.toNat * 8 < 2 ^ 64; omega) (by simp [hlenK, nc])
                                (hpO.2 carr _ tokA hliveK)
                                (fun q sz tk hl => hneA q sz tk (hp0.2 q sz tk hl))
                                (hpK.trans (DecodeModel.PreservesRoots.of_add_right hpO))
                                (by rw [bagAdd_swap2] at hmE; dsimp only [IndtypeCtx.sfCur]
                                    unfold sfCursorMem; framecalc using hmE)
                                fun stG exG mG hpG hmG => E.hk 0#64 posL 2#32 stG exG mG hposL
                                  hpG (by dsimp only [IndtypeCtx.sfCur, IndtypeCtx.Ftbl] at hmG
                                          framecalc using hmG) (fun h => absurd rfl h),
                          fun cts' st' m' hcts' hp' hden' hm' => by
                            have hnext := ih2 (k1, cts') m' (by dsimp only; omega)
                              (decIndtypeRevInv_step hkPos hkle hlenK hszC hpK hliveK htdK
                                hp' hden' (by dsimp only [IndtypeCtx.sfCur] at hm'
                                              framecalc using hm'))
                            clear ih2; sym => fsteps⟩
                    · have hk0 : k = 0#64 := BitVec.eq_of_toNat_eq (by change k.toNat = 0; omega)
                      subst hk0; clear ih2; sym => fsteps; ftactic =>
                        refine sf_wp_call_m hB.hFree (mheapFreeObjSpec_mono M) ?_
                          (fun _ _ h => h)
                        exact decIndtypeRevDone_cps (Frame := E.sfCur posL 0#32) (by omega) hlenK
                          hpK hliveK (fun q sz tk hl => hneA q sz tk (hp0.2 q sz tk hl)) htdK
                          hdenCtK (by dsimp only [IndtypeCtx.sfCur]; framecalc using hml2)
                          fun stF mF hpAll hdenF hmF => by
                            have hgo := hAfterCt cts cvals.toList posL stF mF hposL hpAll
                              hdenF hdecC hmF
                            clear hAfterCt; sym => fsteps

public section

theorem lk_sf_dec_indtype_univ_wp (M : DecodeModel) (Γ : Env)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hAllocZ : Γ.Has "lk_sf_alloc_zero_u64s" (univAllocZeroU64sSpec M))
    (hFreeArr : Γ.Has "lk_sf_free_obj_array" (univFreeObjArraySpec M))
    (hB : DecodeBaseSpecs M Γ) :
    ∀ xs m Q X, univDecIndtypeSpec M xs m Q X →
      Func.wp Γ lk_sf_dec_indtype.body xs m Q X := by
  rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q X
    ⟨hrt, buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, roots, R,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hk⟩
  let E : IndtypeCtx M rt c tbl m Q :=
    ⟨hrt, buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, roots, R,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hk⟩
  by_cases hposC : indtypeHasPosCtors nn.toNat ne.toNat (bs.drop pos)
  · exact dec_indtype_pos_wp hU32 hAllocZ hFreeArr hB E hposC
  · exact dec_indtype_bad_or_zero_wp hU32 hB E hposC

end

#assert_std3 univDecNatLimbsExprSpec
#assert_std3 univDecNatLimbsExprSpec_mono
#assert_std3 lk_sf_dec_nat_limbs_expr_univ_wp
#assert_std3 univDecHintsSpec
#assert_std3 univDecHintsSpec_mono
#assert_std3 lk_sf_dec_hints_univ_wp
#assert_std3 univDecCvalSpec
#assert_std3 univDecCvalSpec_mono
#assert_std3 lk_sf_dec_cval_univ_wp
#assert_std3 univDecIndtypeSpec
#assert_std3 univDecIndtypeSpec_mono
#assert_std3 tableDen_extract_clear
#assert_std3 free_obj_array_err_cps
#assert_std3 bagAdd_swap2
#assert_std3 bagAdd_swap3
#assert_std3 tbl_chk_name_cell_at
#assert_std3 lk_sf_dec_indtype_univ_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp3
