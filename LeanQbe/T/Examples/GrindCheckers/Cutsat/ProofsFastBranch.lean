/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.Spec
import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsCommon
import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsFastLoad
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers

/-!
# Mode 0 WP Proofs: `lia_branch_fast` & `lia_unsat_fast` (`GrindCheckers.Cutsat.ProofsFastBranch`)

Complete FrameCalc WP soundness proofs (`<= std3`, zero `sorry`, `set_option framecalc.check true`)
for Mode 0 (`i64`) branch-and-bound split and refutation/pop rules, unified onto
`RuleSemantics` (`GrindScalarCoeff.i64`), `FastLayout`, and `fast_zero_and_accum_terms_wp`:
- `lia_branch_fast_wp` (`OP_BRANCH`)
- `lia_unsat_fast_wp` (`OP_UNSAT`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC

private theorem fbr_sep_r4 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ R))) m) : (A ⋆ B ⋆ C ⋆ R) m := sep_cast h (by ac_rfl)

private theorem fbr_sep_r5 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem fbr_sep_mfb_c_cmfb {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ C ⋆ D ⋆ (A ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem fbr_sep_cmfb_cf_mb {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m) : (A ⋆ C ⋆ (B ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem fbr_sep_cf_mb_cmfb {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ C ⋆ (B ⋆ D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem fbr_sep_cf_mb_mfb_c {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ C ⋆ (B ⋆ D ⋆ R)) m) : (B ⋆ C ⋆ D ⋆ (A ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem fbr_sep_cmfb_mb_cr {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m) : (B ⋆ C ⋆ D ⋆ (A ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem fbr_sep_mb_cr_cmfb {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ C ⋆ D ⋆ (A ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

/-! ## 1. Signed `BitVec 64` Contradiction Bridge via `RuleSemantics.signedInt` -/

private theorem bv64_unsat_pos (c : BitVec 64) (hne0 : c ≠ 0#64) (hmsb : c >>> 63#64 = 0#64) :
    0 < c.toInt := by
  have hneMin : c ≠ 0x8000000000000000#64 := fun h => by subst h; revert hmsb; decide
  have ⟨_, hint⟩ := bv64_toSignedInt c hneMin
  rw [hint]; simp only [hmsb, ne_eq, not_true_eq_false, decide_false, ↓reduceIte]
  exact signedInt_pos (bv64_pos_of_ne0 hne0)

private theorem bv64_unsat_ne0 (c : BitVec 64) (hneMin : c ≠ 0x8000000000000000#64)
    (hne0 : c ≠ 0#64) : c.toInt ≠ 0 := by
  have ⟨_, hint⟩ := bv64_toSignedInt c hneMin
  rw [hint]
  refine signedInt_ne_zero _ ?_
  by_cases h : (c >>> 63#64) ≠ 0#64
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    have hlt := c.isLt; have hp := bv64_pos_of_ne0 hne0
    rw [BitVec.toNat_sub]; change 0 < (2 ^ 64 - c.toNat + 0) % 2 ^ 64; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; exact bv64_pos_of_ne0 hne0

private theorem bv64_unsat_not_dvd (c d : BitVec 64) (hneMin : c ≠ 0x8000000000000000#64)
    (hmod : (if (c >>> 63#64) ≠ 0#64 then 0#64 - c else c) % d ≠ 0#64) :
    ¬ (Int.ofNat d.toNat ∣ c.toInt) := by
  have ⟨_, hint⟩ := bv64_toSignedInt c hneMin
  rw [hint]
  refine signedInt_not_dvd_of_mod_ne _ fun h0 =>
    hmod (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_umod]; exact h0))

/-! ## 2. `lia_branch_fast` BStack-Push Sub-WP & Main Proof -/

private c0_subexpr! fastBranchPushSub from lia_branch_fast_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF]

private theorem lia_branch_fast_push_bstack {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mPtr facts bstack : BitVec 64} {ms fs0 fsJ bs : List (BitVec 64)} {R : Mem 64 → Prop}
    {mJ : Mem 64} (L : FastLayout)
    {nVarsBv nfBv spBv strBv cVal dstBv offEnd : BitVec 64}
    (hmsLen : ms.length = 8) (hnvEq : nVarsBv.toNat = L.nVars)
    (hnfLt : L.nFacts < L.maxFacts) (hspLt : L.sp < L.maxDepth)
    (hnfBv : nfBv = ms.getD 1 0#64) (hspBv : spBv = ms.getD 3 0#64)
    (hstrBv : strBv = ms.getD 5 0#64)
    (hspVal : L.sp = (ms.getD 3 0#64).toNat) (hstrVal : L.stride = (ms.getD 5 0#64).toNat)
    (hdstEq : dstBv.toNat = L.nFacts * L.stride)
    (hfsLen : fsJ.length = fs0.length) (hfs0Len : fs0.length = L.maxFacts * L.stride)
    (hbsLen : bs.length = L.maxDepth * (L.stride + 1))
    (hmJ : (array64 mPtr ms ⋆ array64 facts fsJ ⋆ array64 bstack bs ⋆ R) mJ)
    (hDone : ∀ (ms' bs' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 8 → bs'.length = bs.length →
      (array64 mPtr ms' ⋆ array64 facts fsJ ⋆ array64 bstack bs' ⋆ R) m' →
      ms' = ((ms.set 1 (ms.getD 1 0#64 + 1#64)).set 3 (ms.getD 3 0#64 + 1#64)).set 6 offEnd →
      (∀ idx, idx < L.sp →
        decodeFastFrame bs' L.nVars L.stride idx = decodeFastFrame bs L.nVars L.stride idx) →
      bs'.getD (L.sp * (L.stride + 1)) 0#64 = ms.getD 1 0#64 →
      bs'.getD (L.sp * (L.stride + 1) + 1) 0#64 = 0#64 →
      bs'.getD (L.sp * (L.stride + 1) + 3) 0#64 = 0#64 - cVal + 1#64 →
      (∀ u, u < L.nVars → bs'.getD (L.sp * (L.stride + 1) + 4 + u) 0#64 =
        0#64 - fsJ.getD (L.nFacts * L.stride + 3 + u) 0#64) →
      Q (1#64, ()) m') :
    wp Γ Q X (fastBranchPushSub mPtr facts bstack nVarsBv nfBv spBv strBv cVal dstBv offEnd)
      mJ := by
  have := L.hnvLe; have := L.hstrEq; have := L.maxFacts_stride_lt
  have hdstBnd : L.nFacts * L.stride + L.stride ≤ fsJ.length :=
    hfsLen ▸ hfs0Len ▸ mul_step_le (k := L.stride) hnfLt
  have ⟨_, _, hbbaseBnd, hbbaseLt⟩ := L.bstack_base_bounds spBv strBv bs.length
    (by rw [hspBv, ← hspVal]; exact hspLt) (by rw [hstrBv, ← hstrVal]) hbsLen
  have hspN : spBv.toNat = L.sp := by rw [hspBv, ← hspVal]
  have hspStr : spBv.toNat + spBv.toNat * strBv.toNat = L.sp * (L.stride + 1) := by
    rw [hspVal, ← hspBv, hstrVal, ← hstrBv, Nat.mul_succ, Nat.add_comm]
  delta fastBranchPushSub
  sym =>
    fsteps_nogrp
    · tactic =>
        rename_i mb1 bs1 bs1Eq hbs1 hmb1 mb2 bs2 bs2Eq hbs2 hmb2
          mb3 bs3 bs3Eq hbs3 hmb3 mb4 bs4 bs4Eq hbs4 hmb4
        have hbs4Len : bs4.length = bs.length := hbs4.trans (hbs3.trans (hbs2.trans hbs1))
        have hbs4Eq : bs4 = (((bs.set (L.sp * (L.stride + 1)) nfBv).set
            (L.sp * (L.stride + 1) + 1) 0#64).set (L.sp * (L.stride + 1) + 2) 0#64).set
            (L.sp * (L.stride + 1) + 3) (0#64 - cVal + 1#64) := by
          rw [bs4Eq, bs3Eq, bs2Eq, bs1Eq, hspStr]
        have hbs4Pre : ∀ idx, idx < L.sp →
            decodeFastFrame bs4 L.nVars L.stride idx = decodeFastFrame bs L.nVars L.stride idx :=
          fun idx hidx => by
            rw [hbs4Eq,
              decodeFastFrame_set_ge _ _ _ L.sp _ _ L.hstrEq (Nat.le_add_right _ 3) idx hidx,
              decodeFastFrame_set_ge _ _ _ L.sp _ _ L.hstrEq (Nat.le_add_right _ 2) idx hidx,
              decodeFastFrame_set_ge _ _ _ L.sp _ _ L.hstrEq (Nat.le_add_right _ 1) idx hidx,
              decodeFastFrame_set_ge _ _ _ L.sp _ _ L.hstrEq (Nat.le_refl _) idx hidx]
        have hbs4Hdr : bs4.getD (L.sp * (L.stride + 1)) 0#64 = ms.getD 1 0#64 ∧
            bs4.getD (L.sp * (L.stride + 1) + 1) 0#64 = 0#64 ∧
            bs4.getD (L.sp * (L.stride + 1) + 3) 0#64 = 0#64 - cVal + 1#64 := by
          rw [hbs4Eq, hnfBv]; rw [hspN] at hbbaseBnd
          refine ⟨?_, ?_, ?_⟩
          · rw [getD0_set_ne _ _ _ _ (by omega), getD0_set_ne _ _ _ _ (by omega),
              getD0_set_ne _ _ _ _ (by omega), getD0_set_self _ _ _ (by omega)]
          · rw [getD0_set_ne _ _ _ _ (by omega), getD0_set_ne _ _ _ _ (by omega),
              getD0_set_self _ _ _ (by simp; omega)]
          · rw [getD0_set_self _ _ _ (by simp; omega)]
        let I_v2 : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨v2, ()⟩ m2 =>
          ∃ bs2 : List (BitVec 64), bs2.length = bs.length ∧
            (array64 mPtr ms ⋆ array64 facts fsJ ⋆ array64 bstack bs2 ⋆ R) m2 ∧
            v2.toNat ≤ L.nVars ∧
            (∀ idx, idx < L.sp →
              decodeFastFrame bs2 L.nVars L.stride idx = decodeFastFrame bs L.nVars L.stride idx) ∧
            bs2.getD (L.sp * (L.stride + 1)) 0#64 = ms.getD 1 0#64 ∧
            bs2.getD (L.sp * (L.stride + 1) + 1) 0#64 = 0#64 ∧
            bs2.getD (L.sp * (L.stride + 1) + 3) 0#64 = 0#64 - cVal + 1#64 ∧
            ∀ u, u < v2.toNat → bs2.getD (L.sp * (L.stride + 1) + 4 + u) 0#64 =
              0#64 - fsJ.getD (L.nFacts * L.stride + 3 + u) 0#64
        have hmb4' : (array64 mPtr ms ⋆ array64 facts fsJ ⋆ array64 bstack bs4 ⋆ R) mb4 :=
          fbr_sep_r4 hmb4
        clear hmJ hmb1 hmb2 hmb3 hmb4 hbs1 hbs2 hbs3 hbs4 bs1Eq bs2Eq bs3Eq bs4Eq hbs4Eq
        refine wp_while_record_mem id (fun p => L.nVars - p.1.toNat) I_v2
          (fun J2 hJ2 => hJ2 (0#64, ()) mb4
            ⟨bs4, hbs4Len, hmb4', Nat.zero_le _, hbs4Pre, hbs4Hdr.1, hbs4Hdr.2.1,
              hbs4Hdr.2.2, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
        rintro J2 ⟨v2, ⟨⟩⟩ m2 ⟨bs2, hbs2Len, hm2, hv2Le, hB2Pre, hB2n, hB2k, hB2c, hB2neg⟩ h2Rec
        dsimp only [Blocks.get, id_eq]
        refine wp_ult_jnz (fun hv2Lt0 => ?_) (fun hv2Ge => ?_)
        · have hv2Lt : v2.toNat < L.nVars := hnvEq ▸ (by dsimp only at hv2Lt0; exact hv2Lt0)
          have hbd2 : spBv.toNat + v2.toNat + spBv.toNat * strBv.toNat + 4 =
              L.sp * (L.stride + 1) + 4 + v2.toNat := by
            rw [Nat.add_right_comm spBv.toNat v2.toNat (spBv.toNat * strBv.toNat), hspStr]; omega
          have hv21 : (v2 + 1).toNat = v2.toNat + 1 := bv64_add1_toNat v2 (by wnf_omega)
          clear hmb4' hbs4Pre hbs4Hdr hbs4Len
          sym =>
            fsteps
            · tactic => rw [hv21]; wnf_omega
            · tactic =>
                rename_i m' bs' bs'Eq hbs' hm'
                have hget : fsJ[dstBv.toNat + v2.toNat + 3]'(by wnf_omega) =
                    fsJ[L.nFacts * L.stride + 3 + v2.toNat]'(by wnf_omega) := by congr 1; wnf_omega
                have hbs'Eq : bs' = bs2.set (L.sp * (L.stride + 1) + 4 + v2.toNat)
                    (0#64 - fsJ.getD (L.nFacts * L.stride + 3 + v2.toNat) 0#64) := by
                  rw [bs'Eq, hbd2, hget, getD0_eq_getElem fsJ _ (by wnf_omega)]
                refine ⟨bs', hbs'.trans hbs2Len, fbr_sep_r4 hm', hv21 ▸ hv2Lt, ?_, ?_, ?_, ?_, ?_⟩
                · intro idx hidx
                  rw [hbs'Eq, decodeFastFrame_set_ge _ _ _ L.sp _ _ L.hstrEq (by omega) idx hidx]
                  exact hB2Pre idx hidx
                · rw [hbs'Eq, getD0_set_ne _ _ _ _ (by omega)]; exact hB2n
                · rw [hbs'Eq, getD0_set_ne _ _ _ _ (by omega)]; exact hB2k
                · rw [hbs'Eq, getD0_set_ne _ _ _ _ (by omega)]; exact hB2c
                · intro u hu; rw [hv21] at hu; rw [hbs'Eq]; rw [hspN] at hbbaseBnd
                  by_cases heq : u = v2.toNat
                  · subst heq; rw [getD0_set_self _ _ _ (by wnf_omega)]
                  · rw [getD0_set_ne _ _ _ _ (by omega)]; exact hB2neg u (by omega)
        · have hv2Eq : v2.toNat = L.nVars :=
            Nat.le_antisymm hv2Le (hnvEq ▸ (by dsimp only at hv2Ge; exact hv2Ge))
          clear hmb4' hbs4Pre hbs4Hdr hbs4Len
          sym =>
            fsteps
            · tactic =>
                rename_i mm1 mp1 mp1Eq hmp1 hmm1 mm2 mp2 mp2Eq hmp2 hmm2 mm3 mp3 mp3Eq hmp3 hmm3
                exact hDone mp3 bs2 mm3 (hmp3.trans (hmp2.trans (hmp1.trans hmsLen))) hbs2Len
                  (fbr_sep_r4 hmm3) (by rw [mp3Eq, mp2Eq, mp1Eq, hnfBv, hspBv])
                  hB2Pre hB2n hB2k hB2c (hv2Eq ▸ hB2neg)

/-- WP soundness of `lia_branch_fast`. -/
public theorem lia_branch_fast_wp (Γ : Env) :
    ∀ xs m Q X, liaBranchFastSpec xs m Q X → Func.wp Γ lia_branch_fast_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, bstack, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, bs, R, hcwords, hcsLt, hmsLen, hnvLe, hmfLe, hmdLe, hmfPos, _hmdPos,
      hnfLe, hspLe, hstrEq, hfsLen, hbsLen, hoffLe, hm, hQ⟩
  let L : FastLayout :=
    { nVars := (ms.getD 0 0#64).toNat, nFacts := (ms.getD 1 0#64).toNat
      maxFacts := (ms.getD 2 0#64).toNat, sp := (ms.getD 3 0#64).toNat
      maxDepth := (ms.getD 4 0#64).toNat, stride := (ms.getD 5 0#64).toNat
      hnvLe, hmfLe, hmdLe, hmf1 := hmfPos, hnfLe, hspLe, hstrEq }
  let off0 := (ms.getD 6 0#64).toNat
  obtain ⟨hms0, _, hms1, hms2, hms3, hms4, hms5, hms6, _⟩ := fast_meta_idx ms hmsLen
  have hFail0 : ∀ (fs' bs' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length → bs'.length = bs.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ array64 bstack bs' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun fs' bs' m' hfl hbl hm' =>
      hQ 0#64 ms fs' bs' m' (Or.inl rfl) hmsLen hfl hbl hm' (fun h => absurd h (by decide))
  unfold Func.wp lia_branch_fast_body
  sym =>
    fsteps_nogrp
    · tactic => exact hFail0 fs bs m rfl rfl hm
    · tactic => exact hFail0 fs bs m rfl rfl hm
    · tactic => exact hFail0 fs bs m rfl rfl hm
    · tactic => exact hFail0 fs bs m rfl rfl hm
    · tactic => exact hFail0 fs bs m rfl rfl hm
    · tactic => exact hFail0 fs bs m rfl rfl hm
    · tactic => exact hFail0 fs bs m rfl rfl hm
    · tactic =>
        rename_i hcNf hcSp hcOff hcC0 hcC1 hcK
        have hm6Lt : 6 < ms.length := hmsLen ▸ (by decide : 6 < 8)
        have hnfLt : L.nFacts < L.maxFacts := by
          rw [hms1, hms2] at hcNf; dsimp only [L]; wnf_omega
        have hspLt : L.sp < L.maxDepth := by
          rw [hms3, hms4] at hcSp; dsimp only [L]; wnf_omega
        have hoffLt58 : off0 < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hcsLt
        have hoff2 : off0 + 2 ≤ cs.length := by wnf_omega
        let cVal := cs[off0]'(by omega); let kVal := cs[off0 + 1]'(by omega)
        have hms6Nat : (ms[6]'hm6Lt).toNat = off0 := congrArg BitVec.toNat hms6
        have hcIdx : ∀ h, cs[(ms[6]'hm6Lt).toNat]'h = cVal := fun _ => by congr 1
        have hkIdx : ∀ h, cs[(ms[6]'hm6Lt).toNat + 1]'h = kVal := fun _ => by congr 1; omega
        have hcNeMin : cVal ≠ 0x8000000000000000#64 := by rw [← hcIdx (by omega)]; exact hcC0
        have hcNeMin1 : cVal ≠ 0x8000000000000001#64 := by rw [← hcIdx (by omega)]; exact hcC1
        have hkLe : kVal.toNat ≤ 0x0fffffff := by rw [hkIdx (by omega)] at hcK; wnf_omega
        have hoffEnd : off0 + 2 + 2 * kVal.toNat ≤ cs.length := by
          have hovf : ¬ cwords.toNat <
              ((ms[6]'hm6Lt).toNat + BitVec.toNat (2 : BitVec 64) +
                BitVec.toNat (2 : BitVec 64) * (cs[(ms[6]'hm6Lt).toNat + 1]'(by
                  omega)).toNat) % 2 ^ 64 := by assumption
          rw [hkIdx (by omega), hms6Nat] at hovf
          change ¬ cwords.toNat < (off0 + 2 + 2 * kVal.toNat) % 2 ^ 64 at hovf
          have hbd : 2 ^ 58 + 2 + 2 * 0x0fffffff < 2 ^ 64 := by decide
          rw [Nat.mod_eq_of_lt (by omega), hcwords] at hovf
          exact Nat.le_of_not_lt hovf
        have ⟨hdstEq, hdstBnd, _, _, _, _⟩ := L.fact_base_bounds (ms[1]'(by omega))
          (ms[5]'(by omega)) fs.length (by rw [hms1]; exact hnfLt) (by rw [hms5]) hfsLen
        have hms1Nat : (ms[1]'(by omega)).toNat = L.nFacts := congrArg BitVec.toNat hms1
        rw [hms1Nat] at hdstEq hdstBnd
        simp only [hcIdx, hkIdx]
        clear hcIdx hkIdx hcNf hcSp hcC0 hcC1 hcK hc
        generalize hdstV : ms[1]'(by omega) * ms[5]'(by omega) = dstBv at hdstEq ⊢
        sym =>
          fsteps_nogrp
          · tactic =>
              rename_i m1 fs1 fs1Eq hfs1 hm1 m2 fs2 fs2Eq hfs2 hm2 m3 fs3 fs3Eq hfs3 hm3
              have hfs3Len : fs3.length = fs.length := hfs3.trans (hfs2.trans hfs1)
              have hfs3Eq : fs3 = ((fs.set (L.nFacts * L.stride) 0#64).set
                  (L.nFacts * L.stride + 1) 0#64).set (L.nFacts * L.stride + 2) cVal := by
                rw [fs3Eq, fs2Eq, fs1Eq, hdstEq]
              have hfs3Pre : ∀ idx, idx < L.nFacts →
                  decodeFastFact fs3 L.nVars L.stride idx =
                    decodeFastFact fs L.nVars L.stride idx := fun idx hidx => by
                rw [hfs3Eq,
                  decodeFastFact_set_ge _ _ _ L.nFacts _ _ L.hstrEq (Nat.le_add_right _ 2) idx hidx,
                  decodeFastFact_set_ge _ _ _ L.nFacts _ _ L.hstrEq (Nat.le_add_right _ 1) idx hidx,
                  decodeFastFact_set_ge _ _ _ L.nFacts _ _ L.hstrEq (Nat.le_refl _) idx hidx]
              have hfs3Hdr : fs3.getD (L.nFacts * L.stride) 0#64 = 0#64 ∧
                  fs3.getD (L.nFacts * L.stride + 2) 0#64 = cVal := by
                have := L.hstrEq; rw [hfs3Eq]
                exact ⟨by rw [getD0_set_ne _ _ _ _ (by omega), getD0_set_ne _ _ _ _ (by omega),
                    getD0_set_self _ _ _ (by omega)],
                  getD0_set_self _ _ _ (by simp; omega)⟩
              refine fast_zero_and_accum_terms_wp
                (bufPtr := cert) (facts := facts) (R := array64 mPtr ms ⋆ array64 bstack bs ⋆ R)
                (bufWs := cs) (fs0 := fs) (fs3 := fs3) (m3 := m3)
                (idx := L.nFacts) (offStart := off0 + 2)
                (nvBv := ms[0]'(by omega)) (nTerms := kVal)
                (offInit := ms[6]'hm6Lt + 2#64) (baseBv := dstBv)
                (by rw [hms0]) L.hnvLe L.hstrEq hcsLt
                (by rw [hms6]; exact bv64_add_k_toNat _ 2 (by omega))
                hoffEnd hdstEq hdstBnd hfs3Len hfs3Pre (fbr_sep_cmfb_cf_mb hm3)
                (fun fs' m' hfl hm' => hFail0 fs' bs m' hfl rfl (fbr_sep_cf_mb_cmfb hm')) ?_
              intro offEnd _tEnd fsJ mJ hfsJLen hmJ hoffEndEq hJPre hJk _hJd hJc hJNe _ _
              rw [hfs3Hdr.1] at hJk; rw [hfs3Hdr.2] at hJc
              refine lia_branch_fast_push_bstack L
                (R := array64 cert cs ⋆ R) (ms := ms) (fs0 := fs) (fsJ := fsJ) (bs := bs)
                (nVarsBv := ms[0]'(by omega)) (nfBv := ms[1]'(by omega))
                (spBv := ms[3]'(by omega)) (strBv := ms[5]'(by omega))
                (cVal := cVal) (dstBv := dstBv) (offEnd := offEnd)
                hmsLen (by rw [hms0]) hnfLt hspLt hms1 hms3 hms5 rfl rfl hdstEq
                hfsJLen hfsLen hbsLen (fbr_sep_cf_mb_mfb_c hmJ) ?_
              intro mp3 bs2 mm3 hmp3Len hbs2Len hmm3 hmp3Eq hB2Pre hB2n hB2k hB2c hB2neg
              refine hQ 1#64 mp3 fsJ bs2 mm3 (Or.inr rfl) hmp3Len hfsJLen hbs2Len
                (fbr_sep_mfb_c_cmfb hmm3) fun _ => ?_
              have hCfg : FastMetaSameCfg ms mp3 := by
                rw [hmp3Eq]
                refine ⟨by simp [hmsLen], ?_, ?_, ?_, ?_⟩ <;>
                  rw [getD0_set_ne _ _ _ _ (by decide), getD0_set_ne _ _ _ _ (by decide),
                    getD0_set_ne _ _ _ _ (by decide)]
              have hmp1 : (mp3.getD 1 0#64).toNat = L.nFacts + 1 := by
                rw [hmp3Eq, getD0_set_ne _ _ _ _ (by decide), getD0_set_ne _ _ _ _ (by decide),
                  getD0_set_self _ _ _ (by omega)]
                exact bv64_add1_toNat (ms.getD 1 0#64) (by dsimp only [L] at hnfLt; omega)
              have hmp3s : (mp3.getD 3 0#64).toNat = L.sp + 1 := by
                rw [hmp3Eq, getD0_set_ne _ _ _ _ (by decide),
                  getD0_set_self _ _ _ (by simp [hmsLen])]
                exact bv64_add1_toNat (ms.getD 3 0#64) (by dsimp only [L] at hspLt; omega)
              have hmp6 : (mp3.getD 6 0#64).toNat = offEnd.toNat := by
                rw [hmp3Eq, getD0_set_self _ _ _ (by simp [hmsLen])]
              refine ⟨hCfg, hmp1, hnfLt, hmp3s, hspLt, by omega, by omega,
                L.coeff.bstackLtMax_push bs bs2 L.nFacts L.sp hnfLt hB2Pre
                  (by dsimp only [FastLayout.coeff, GrindScalarCoeff.i64]; rw [hB2n]), ?_⟩
              intro ctx hInv
              rw [GrindScalarCoeff.fastSemInv_iff] at hInv ⊢
              rw [hCfg.2.1, hCfg.2.2.1, hCfg.2.2.2.1, hCfg.2.2.2.2, hmp1, hmp3s]
              refine L.coeff.branch_rule_sem ctx fs fsJ bs bs2 L.nFacts L.sp hnfLt hspLt
                hJPre hB2Pre (fun _ _ => trivial) (fun _ _ => trivial)
                (by unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFact
                    dsimp only; rw [hJk]; rfl)
                (by unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFrame
                    dsimp only; rw [hB2n])
                (by unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFrame
                    dsimp only; rw [hB2k]; rfl)
                (by unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFrame decodeFastFact
                    dsimp only; rw [hB2c, hJc]; exact bv64_neg_add_one_toInt cVal hcNeMin hcNeMin1)
                (by unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFrame
                    simp only [List.length_map, List.length_range])
                (fun u hu => by
                  have hu' : u < L.nVars := hu
                  unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFrame decodeFastFact
                  dsimp only
                  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_map, List.getElem?_map, List.getElem?_range hu',
                    Option.map_some, Option.map_some, Option.getD_some, Option.getD_some,
                    hB2neg u hu']
                  exact bv64_neg_toInt _ (hJNe u hu'))
                hInv

/-! ## 3. `lia_unsat_fast` Pop Sub-WP & Main Proof -/

private c0_subexpr! fastUnsatPopSub from lia_unsat_fast_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF]

private theorem lia_unsat_fast_pop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mPtr facts bstack : BitVec 64} {ms mp1 fs bs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m1 : Mem 64} (L : FastLayout) {idN : Nat} {spBv strBv : BitVec 64}
    (hmp1Len : mp1.length = 8) (hspPos : 0 < L.sp) (hidLt : idN < L.nFacts)
    (hspBv : spBv = ms.getD 3 0#64) (hspVal : L.sp = (ms.getD 3 0#64).toNat)
    (hstrBv : strBv = ms.getD 5 0#64) (hstrVal : L.stride = (ms.getD 5 0#64).toNat)
    (hfsLen : fs.length = L.maxFacts * L.stride)
    (hbsLen : bs.length = L.maxDepth * (L.stride + 1))
    (hBsBnd : L.coeff.BStackLtMax bs L.sp)
    (hContra : ∀ ctx, ¬ (L.coeff.decodeFact fs idN).holds ctx)
    (hm1 : (array64 mPtr mp1 ⋆ array64 facts fs ⋆ array64 bstack bs ⋆ R) m1)
    (hDone : ∀ (savedNBv : BitVec 64) (mp3 fsC : List (BitVec 64)) (m3 : Mem 64),
      savedNBv.toNat < L.maxFacts → mp3.length = 8 → fsC.length = fs.length →
      (array64 mPtr mp3 ⋆ array64 facts fsC ⋆ array64 bstack bs ⋆ R) m3 →
      mp3 = (mp1.set 1 (savedNBv + 1#64)).set 3 (spBv - 1#64) →
      (∀ ctx, L.coeff.SemInv ctx fs L.nFacts bs L.sp →
        L.coeff.SemInv ctx fsC (savedNBv.toNat + 1) bs (L.sp - 1)) →
      Q (1#64, ()) m3) :
    wp Γ Q X (fastUnsatPopSub mPtr facts bstack spBv strBv) m1 := by
  have := L.hspLe; have := L.hnvLe; have := L.hstrEq
  have hnspEq : (spBv - 1#64).toNat = L.sp - 1 := by
    rw [bv64_sub1_toNat (by rw [hspBv, ← hspVal]; exact hspPos), hspBv, ← hspVal]
  have ⟨_, _, hbbBnd, _⟩ := L.bstack_base_bounds (spBv - 1#64) strBv bs.length
    (by omega) (by rw [hstrBv, ← hstrVal]) hbsLen
  have hspN : spBv.toNat = L.sp := by rw [hspBv, ← hspVal]
  have hstrN : strBv.toNat = L.stride := by rw [hstrBv, ← hstrVal]
  have hbbIdx : spBv.toNat + spBv.toNat * strBv.toNat - (strBv.toNat + 1) =
      (L.sp - 1) * (L.stride + 1) := by
    rw [hspN, hstrN]
    cases h : L.sp with
    | zero => omega
    | succ k => simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ, Nat.add_assoc]; omega
  delta fastUnsatPopSub
  sym =>
    fsteps_nogrp
    · tactic =>
        rw [hnspEq] at hbbBnd
        let savedNBv := bs[(L.sp - 1) * (L.stride + 1)]'(Nat.lt_of_lt_of_le
          (Nat.lt_add_of_pos_right (Nat.succ_pos L.stride)) hbbBnd)
        have hsnLt : savedNBv.toNat < L.maxFacts := by
          have h := hBsBnd (L.sp - 1) (by omega)
          dsimp only [FastLayout.coeff, GrindScalarCoeff.i64] at h
          rwa [getD0_eq_getElem bs _ (by omega)] at h
        have ⟨hdstEq, hdstBnd, hdstLt, _, _, _⟩ := L.fact_base_bounds savedNBv strBv fs.length
          hsnLt (by rw [hstrBv, ← hstrVal]) hfsLen
        have hsnEq : ∀ h, bs[spBv.toNat + spBv.toNat * strBv.toNat - (strBv.toNat + 1)]'h =
            savedNBv := fun _ => by simp only [hbbIdx]; rfl
        simp only [hsnEq]; clear hsnEq
        generalize hdstV : savedNBv * strBv = dstBv at hdstEq ⊢
        let I_c : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨j, ()⟩ mC =>
          ∃ fsC : List (BitVec 64), fsC.length = fs.length ∧
            (array64 mPtr mp1 ⋆ array64 facts fsC ⋆ array64 bstack bs ⋆ R) mC ∧
            j.toNat ≤ L.stride ∧
            (∀ idx, idx < savedNBv.toNat →
              decodeFastFact fsC L.nVars L.stride idx = decodeFastFact fs L.nVars L.stride idx) ∧
            ∀ k, k < j.toNat →
              fsC.getD (savedNBv.toNat * L.stride + k) 0#64 =
                bs.getD ((L.sp - 1) * (L.stride + 1) + 1 + k) 0#64
        refine wp_while_record_mem id (fun p => L.stride - p.1.toNat) I_c
          (fun Jc hJc => hJc (0#64, ()) m1
            ⟨fs, rfl, hm1, Nat.zero_le _, fun _ _ => rfl,
              fun _ hk => absurd hk (Nat.not_lt_zero _)⟩) ?_
        rintro Jc ⟨j, ⟨⟩⟩ mC ⟨fsC, hfsCLen, hmC, hjLe, hCPre, hCCopy⟩ hCRec
        dsimp only [Blocks.get, id_eq]
        refine wp_ult_jnz (fun hjLt0 => ?_) (fun hjGe => ?_)
        · have hjLt : j.toNat < L.stride := by dsimp only at hjLt0; rwa [hstrN] at hjLt0
          have hbj : spBv.toNat + j.toNat + spBv.toNat * strBv.toNat - strBv.toNat =
              (L.sp - 1) * (L.stride + 1) + 1 + j.toNat := by
            rw [hspN, hstrN]
            cases h : L.sp with
            | zero => omega
            | succ k => simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]; omega
          have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by wnf_omega)
          clear hm1
          sym =>
            fsteps
            · tactic => rw [hj1]; wnf_omega
            · tactic =>
                rename_i m' fs' fs'Eq hfs' hm'
                have hbGet : bs[spBv.toNat + j.toNat + spBv.toNat * strBv.toNat - strBv.toNat]'(by
                    rw [hbj]; omega) =
                    bs.getD ((L.sp - 1) * (L.stride + 1) + 1 + j.toNat) 0#64 := by
                  rw [getD0_eq_getElem bs _ (by omega)]; congr 1
                have hfs'Eq : fs' = fsC.set (savedNBv.toNat * L.stride + j.toNat)
                    (bs.getD ((L.sp - 1) * (L.stride + 1) + 1 + j.toNat) 0#64) := by
                  rw [fs'Eq, hdstEq, hbGet]
                refine ⟨fs', hfs'.trans hfsCLen, fbr_sep_r4 hm', hj1 ▸ hjLt, ?_, ?_⟩
                · intro idx hidx
                  rw [hfs'Eq, decodeFastFact_set_ge _ _ _ savedNBv.toNat _ _ L.hstrEq
                    (Nat.le_add_right _ _) idx hidx]
                  exact hCPre idx hidx
                · intro k hk; rw [hj1] at hk; rw [hfs'Eq]
                  by_cases heq : k = j.toNat
                  · subst heq; rw [getD0_set_self _ _ _ (by wnf_omega)]
                  · rw [getD0_set_ne _ _ _ _ (by omega)]; exact hCCopy k (by omega)
        · have hjEq : j.toNat = L.stride :=
            Nat.le_antisymm hjLe (by dsimp only at hjGe; rwa [hstrN] at hjGe)
          clear hm1
          sym =>
            fsteps
            · tactic =>
                rename_i mm2 mp2 mp2Eq hmp2 hmm2 mm3 mp3 mp3Eq hmp3 hmm3
                refine hDone savedNBv mp3 fsC mm3 hsnLt (hmp3.trans (hmp2.trans hmp1Len)) hfsCLen
                  (fbr_sep_r4 hmm3) (by rw [mp3Eq, mp2Eq]) fun ctx hInv => ?_
                refine L.coeff.unsat_pop_sem ctx fs fsC bs L.nFacts L.sp idN savedNBv.toNat
                  hspPos L.hspLe hidLt L.hnfLe hsnLt
                  (by unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFrame; dsimp only
                      rw [getD0_eq_getElem bs _ (by omega)])
                  (hContra ctx) hCPre ?_ (fun _ _ => trivial) hInv
                unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFact decodeFastFrame
                dsimp only
                have h0 := hCCopy 0 (by omega); simp only [Nat.add_zero] at h0
                rw [h0, hCCopy 1 (by omega), hCCopy 2 (by omega)]; congr 1
                refine List.map_congr_left fun u hu => ?_
                have huN : u < L.nVars := List.mem_range.mp hu
                exact congrArg BitVec.toInt (by
                  rw [show savedNBv.toNat * L.stride + 3 + u =
                        savedNBv.toNat * L.stride + (3 + u) by omega,
                    show (L.sp - 1) * (L.stride + 1) + 4 + u =
                        (L.sp - 1) * (L.stride + 1) + 1 + (3 + u) by omega]
                  exact hCCopy (3 + u) (hjEq ▸ by omega))

/-- WP soundness of `lia_unsat_fast`. -/
public theorem lia_unsat_fast_wp (Γ : Env) :
    ∀ xs m Q X, liaUnsatFastSpec xs m Q X → Func.wp Γ lia_unsat_fast_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, bstack, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, bs, R, hcwords, hcsLt, hmsLen, hnvLe, hmfLe, hmdLe, hmfPos, _hmdPos,
      hnfLe, hspLe, hstrEq, hfsLen, hbsLen, hoffLe, hBsBnd, hm, hQ⟩
  let L : FastLayout :=
    { nVars := (ms.getD 0 0#64).toNat, nFacts := (ms.getD 1 0#64).toNat
      maxFacts := (ms.getD 2 0#64).toNat, sp := (ms.getD 3 0#64).toNat
      maxDepth := (ms.getD 4 0#64).toNat, stride := (ms.getD 5 0#64).toNat
      hnvLe, hmfLe, hmdLe, hmf1 := hmfPos, hnfLe, hspLe, hstrEq }
  let off0 := (ms.getD 6 0#64).toNat
  obtain ⟨hms0, _, hms1, _, hms3, _, hms5, hms6, _⟩ := fast_meta_idx ms hmsLen
  have hFail0 : ∀ (ms' fs' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 8 → fs'.length = fs.length →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 bstack bs ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun ms' fs' m' hml hfl hm' =>
      hQ 0#64 ms' fs' m' (Or.inl rfl) hml hfl hm'
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  unfold Func.wp lia_unsat_fast_body
  sym =>
    fsteps_nogrp
    · tactic => exact hFail0 ms fs m hmsLen rfl hm
    · tactic => exact hFail0 ms fs m hmsLen rfl hm
    · tactic =>
        have hm6Lt : 6 < ms.length := hmsLen ▸ (by decide : 6 < 8)
        have hoffLt58 : off0 < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hcsLt
        have hoff1 : off0 + 1 ≤ cs.length := by wnf_omega
        let idBv := cs[off0]'(by omega)
        have hms6Nat : (ms[6]'hm6Lt).toNat = off0 := congrArg BitVec.toNat hms6
        have hcsId : ∀ h, cs[(ms[6]'hm6Lt).toNat]'h = idBv := fun _ => by congr 1
        have hidLt : idBv.toNat < L.nFacts := by
          have hms1' : ms[1]'(by omega) = ms.getD 1 0#64 := hms1
          rw [hcsId (by omega), hms1'] at hc; dsimp only [L]; wnf_omega
        have ⟨hbaseEq, hbaseBnd, hbaseLt, _, _, _⟩ := L.fact_base_bounds idBv (ms[5]'(by omega))
          fs.length (Nat.lt_of_lt_of_le hidLt L.hnfLe) (by rw [hms5]) hfsLen
        simp only [hcsId]; clear hc hcsId
        generalize hbaseV : idBv * ms[5]'(by omega) = baseBv at hbaseEq ⊢
        sym =>
          fsteps_nogrp
          · tactic => exact hFail0 ms fs m hmsLen rfl hm
          · tactic =>
              have := L.hstrEq
              let kind := fs[idBv.toNat * L.stride]'(by omega)
              let div := fs[idBv.toNat * L.stride + 1]'(by omega)
              let cVal := fs[idBv.toNat * L.stride + 2]'(by omega)
              have hcNeMin : cVal ≠ 0x8000000000000000#64 := by
                dsimp only [cVal]; simp only [hbaseEq] at hc; exact hc
              have hkM : ∀ h, fs[baseBv.toNat]'h = kind := fun _ => by simp only [hbaseEq]; rfl
              have hdM : ∀ h, fs[baseBv.toNat + 1]'h = div := fun _ => by simp only [hbaseEq]; rfl
              have hcM : ∀ h, fs[baseBv.toNat + 2]'h = cVal := fun _ => by simp only [hbaseEq]; rfl
              simp only [hkM, hdM, hcM]; clear hkM hdM hcM hc
              let I_v : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨v, ()⟩ mV =>
                mV = m ∧ v.toNat ≤ L.nVars ∧
                ∀ u, u < v.toNat → fs.getD (idBv.toNat * L.stride + 3 + u) 0#64 = 0#64
              refine wp_while_record_mem id (fun p => L.nVars - p.1.toNat) I_v
                (fun Jv hJv => hJv (0#64, ()) m
                  ⟨rfl, Nat.zero_le _, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
              rintro Jv ⟨v, ⟨⟩⟩ mV ⟨rfl, hvLe, hVZero⟩ hVRec
              dsimp only [Blocks.get, id_eq]
              refine wp_ult_jnz (fun hvLt0 => ?_) (fun hvGe => ?_)
              · have hvLt : v.toNat < L.nVars := by dsimp only at hvLt0; rwa [hms0] at hvLt0
                have hv1 : (v + 1).toNat = v.toNat + 1 :=
                  bv64_add1_toNat v (by dsimp [L] at *; omega)
                sym =>
                  fsteps
                  · tactic => exact hFail0 ms fs mV hmsLen rfl hm
                  · tactic => rw [hv1]; exact Nat.sub_lt_sub_left hvLt (Nat.lt_succ_self _)
                  · tactic =>
                      have h0 : fs[idBv.toNat * L.stride + 3 + v.toNat]'(by omega) = 0#64 := by
                        have hget : fs[baseBv.toNat + v.toNat + 3]'(by wnf_omega) =
                            fs[idBv.toNat * L.stride + 3 + v.toNat]'(by omega) := by
                          congr 1; wnf_omega
                        rwa [hget] at hc
                      refine ⟨rfl, hv1 ▸ hvLt, fun u hu => ?_⟩
                      rw [hv1] at hu
                      by_cases heq : u = v.toNat
                      · subst heq; rw [getD0_eq_getElem fs _ (by omega)]; exact h0
                      · exact hVZero u (by omega)
              · have hvEq : v.toNat = L.nVars :=
                  Nat.le_antisymm hvLe (by dsimp only at hvGe; rwa [hms0] at hvGe)
                have hZeroD : ∀ u, u < L.coeff.nVars →
                    (L.coeff.decodeFact fs idBv.toNat).coeffs.getD u 0 = 0 := fun u hu => by
                  have hu' : u < L.nVars := hu
                  unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFact; dsimp only
                  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu',
                    Option.map_some, Option.getD_some, hVZero u (hvEq ▸ hu')]
                  rfl
                have hFK : (L.coeff.decodeFact fs idBv.toNat).kind = kind.toNat := by
                  unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFact; dsimp only
                  rw [getD0_eq_getElem fs _ (by omega)]
                have hFD : (L.coeff.decodeFact fs idBv.toNat).div = Int.ofNat div.toNat := by
                  unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFact; dsimp only
                  rw [getD0_eq_getElem fs _ (by omega)]
                have hFC : (L.coeff.decodeFact fs idBv.toNat).const = cVal.toInt := by
                  unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFact; dsimp only
                  rw [getD0_eq_getElem fs _ (by omega)]
                refine gc_wp_join_tup _ _ (fun _ mJ => mJ = mV ∧
                  ∀ ctx, ¬ (L.coeff.decodeFact fs idBv.toNat).holds ctx) ?_ ?_
                · rintro ⟨⟩ mJ ⟨rfl, hContra⟩
                  clear hVZero hvLe hvGe hvEq hZeroD hFK hFD hFC hVRec Jv v
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        rename_i m1 mp1 mp1Eq hmp1 hm1
                        have hsp0 : L.sp = 0 := by
                          have h : ms[3]'(by omega) = 0#64 := by assumption
                          rw [hms3] at h; dsimp only [L]; rw [h]; rfl
                        refine hQ 2#64 mp1 fs m1 (Or.inr (Or.inr rfl)) (hmp1.trans hmsLen) rfl
                          (fbr_sep_r5 hm1) (fun h => absurd h (by decide)) fun _ ctx hInv => ?_
                        rw [GrindScalarCoeff.fastSemInv_iff] at hInv
                        exact L.coeff.unsat_root_sem ctx fs bs L.nFacts idBv.toNat hidLt L.hnfLe
                          (hContra ctx) (hsp0 ▸ hInv)
                    · tactic =>
                        rename_i m1 mp1 mp1Eq hmp1 hm1
                        have hspPos : 0 < L.sp := by
                          have h : ms[3]'(by omega) ≠ 0#64 := by assumption
                          rw [hms3] at h; exact bv64_pos_of_ne0 h
                        refine lia_unsat_fast_pop L
                          (R := array64 cert cs ⋆ R) (ms := ms) (mp1 := mp1) (m1 := m1)
                          (spBv := ms[3]'(by omega)) (strBv := ms[5]'(by omega))
                          (hmp1.trans hmsLen) hspPos hidLt hms3 rfl hms5 rfl hfsLen hbsLen
                          hBsBnd hContra (fbr_sep_cmfb_mb_cr hm1) ?_
                        intro savedNBv mp3 fsC m3 hsnLt hmp3Len hfsCLen hm3 hmp3Eq hPopSem
                        have hmp3Eq' : mp3 = ((ms.set 6 (ms.getD 6 0#64 + 1#64)).set
                            1 (savedNBv + 1#64)).set 3 (ms.getD 3 0#64 - 1#64) := by
                          rw [hmp3Eq, mp1Eq, hms6, hms3]
                        refine hQ 1#64 mp3 fsC m3 (Or.inr (Or.inl rfl)) hmp3Len hfsCLen
                          (fbr_sep_mb_cr_cmfb hm3) (fun _ => ?_) (fun h => absurd h (by decide))
                        have hCfg : FastMetaSameCfg ms mp3 := by
                          rw [hmp3Eq']
                          refine ⟨by simp [hmsLen], ?_, ?_, ?_, ?_⟩ <;>
                            rw [getD0_set_ne _ _ _ _ (by decide), getD0_set_ne _ _ _ _ (by decide),
                              getD0_set_ne _ _ _ _ (by decide)]
                        have hmp1' : (mp3.getD 1 0#64).toNat = savedNBv.toNat + 1 := by
                          rw [hmp3Eq', getD0_set_ne _ _ _ _ (by decide),
                            getD0_set_self _ _ _ (by simp [hmsLen])]
                          exact bv64_add1_toNat savedNBv (by dsimp only [L] at hsnLt; omega)
                        have hmp3' : (mp3.getD 3 0#64).toNat = L.sp - 1 := by
                          rw [hmp3Eq', getD0_set_self _ _ _ (by simp [hmsLen])]
                          exact bv64_sub1_toNat hspPos
                        have hmp6' : (mp3.getD 6 0#64).toNat = off0 + 1 := by
                          rw [hmp3Eq', getD0_set_ne _ _ _ _ (by decide),
                            getD0_set_ne _ _ _ _ (by decide), getD0_set_self _ _ _ (by omega)]
                          exact bv64_add1_toNat (ms.getD 6 0#64) (by omega)
                        refine ⟨hCfg, ?_, ?_, by omega, by omega, fun ctx hInv => ?_⟩
                        · dsimp only [L] at hmp1' hsnLt; omega
                        · dsimp only [L] at hmp3' hspPos; omega
                        · rw [GrindScalarCoeff.fastSemInv_iff] at hInv ⊢
                          rw [hCfg.2.1, hCfg.2.2.1, hCfg.2.2.2.1, hCfg.2.2.2.2, hmp1', hmp3']
                          exact hPopSem ctx hInv
                · intro Jend hJend
                  clear hVZero hvLe hvGe hvEq hVRec Jv v
                  have hFail1 := hFail0 ms fs mV hmsLen rfl hm
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hFail1
                    · tactic => exact hFail1
                    · tactic =>
                        have hk0 : kind = 0#64 := by assumption
                        refine hJend () mV ⟨rfl, L.coeff.unsat_fact_contra fs idBv.toNat hZeroD
                          (Or.inl ⟨by rw [hFK, hk0]; rfl,
                            hFC ▸ bv64_unsat_pos cVal (by assumption) (by assumption)⟩)⟩
                    · tactic =>
                        refine gc_wp_join_tup _ _ (fun _ mJ => mJ = mV ∧
                          ∀ ctx, ¬ (L.coeff.decodeFact fs idBv.toNat).holds ctx)
                          (fun _ mJ ⟨hmJ, hC⟩ => hmJ ▸ hJend () mV ⟨rfl, hC⟩) ?_
                        intro Jend1 hJend1
                        sym =>
                          fsteps_nogrp
                          · tactic => exact hFail1
                          · tactic =>
                              have hk1 : kind = 1#64 := by assumption
                              exact hJend1 () mV ⟨rfl, L.coeff.unsat_fact_contra fs idBv.toNat
                                hZeroD (Or.inr (Or.inl ⟨by rw [hFK, hk1]; rfl,
                                  hFC ▸ bv64_unsat_ne0 cVal hcNeMin (by assumption)⟩))⟩
                          · tactic => exact hFail1
                          · tactic =>
                              have hk2 : kind = 2#64 := by assumption
                              have hdPos := bv64_pos_of_ne0 (by assumption : div ≠ 0#64)
                              refine gc_wp_join_tup _ _ (fun ⟨cm, ()⟩ m1 => m1 = mV ∧
                                cm = if (cVal >>> 63#64) ≠ 0#64 then 0#64 - cVal else cVal) ?_ ?_
                              · rintro ⟨cm, ⟨⟩⟩ m1 ⟨rfl, hcm⟩
                                sym =>
                                  fsteps
                                  · tactic => exact hFail1
                                  · tactic =>
                                      have hremNe : cm % div ≠ 0#64 := by assumption
                                      rw [hcm] at hremNe
                                      exact hJend1 () m1 ⟨rfl,
                                        L.coeff.unsat_fact_contra fs idBv.toNat hZeroD
                                          (Or.inr (Or.inr ⟨by rw [hFK, hk2]; rfl,
                                            hFD ▸ Int.ofNat_lt.mpr hdPos,
                                            hFD ▸ hFC ▸ bv64_unsat_not_dvd cVal div hcNeMin
                                              hremNe⟩))⟩
                              · intro Jcm hJcm
                                sym =>
                                  fsteps
                                  · tactic =>
                                      have hne : cVal >>> 63#64 ≠ 0#64 := by assumption
                                      exact hJcm (0#64 - cVal, ()) mV
                                        ⟨rfl, (ite_eq_left (fun h => absurd h hne)).symm⟩
                                  · tactic =>
                                      have heq : cVal >>> 63#64 = 0#64 := by assumption
                                      exact hJcm (cVal, ()) mV
                                        ⟨rfl, (ite_eq_right (fun h => absurd heq h)).symm⟩
                          · tactic => exact hFail1

end LeanQbe.T.Examples.GrindCheckers.Cutsat
