/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyRing
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMulInf
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyDivHelpers
public import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation

/-!
# FrameCalc WP Proofs for FLINT `pseudo_rem` & `divexact` (`Flint/Proofs/FmpzPolyDiv.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `20` (`fmpz_poly_pseudo_rem`) and `21` (`fmpz_poly_divexact`), preserving
read-only operand capacities & domains (`Cap` + `Spec/Poly.lean` dual mode).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. `fmpz_poly_pseudo_rem` (`20`) -/

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {va : Arg Val i64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p va.val)) :
    wp Γ Q X (.store (t := i64) va (Arg.var p) k) m := ⟨hok, hk⟩

private theorem dv_ofNat64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
private theorem dv_8le64 {n : Nat} (h : n < 2 ^ 58) : 8 * n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide))
private theorem dv_8lt64 {n : Nat} (h : n < 2 ^ 58) : 8 * n < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)

private theorem dv_align8_8n {n : Nat} (hpos : 1 ≤ n) (hlt : n < 2 ^ 58)
    (hN : (BitVec.ofNat 64 n).toNat = n) :
    (((if (BitVec.ofNat 64 n * 8#64).toNat = 0 then 8
      else (BitVec.ofNat 64 n * 8#64).toNat) + 7) / 8) * 8 = 8 * n := by
  have hb : (BitVec.ofNat 64 n * 8#64).toNat = 8 * n := by
    rw [BitVec.toNat_mul, hN, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm,
      Nat.mod_eq_of_lt (dv_8lt64 hlt)]
  rw [hb]; simp only [Nat.ne_of_gt (Nat.mul_pos (by decide : 0 < 8) hpos), ↓reduceIte]
  rw [Nat.mul_add_div (by decide : 0 < 8), show 7 / 8 = 0 from rfl, Nat.add_zero, Nat.mul_comm]

private theorem nat_sub_pred_eq {a b : Nat} (hb : 0 < b) (hba : b ≤ a) :
    a - b + 1 = a - (b - 1) :=
  Nat.eq_sub_of_add_eq (by
    rw [Nat.add_assoc, Nat.add_comm 1 (b - 1), Nat.sub_add_cancel hb, Nat.sub_add_cancel hba])

/-- `fmpz_poly_pseudo_rem(ctx, r, a, b) -> {0, 1}` preserving `a, b`'s capacities & domains. -/
theorem fmpz_poly_pseudo_rem_cap_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hSubOom : Γ.Has "bi_sub" biSubOomSpec)
    (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec) :
    ∀ xs m Q X, fmpzPolyPseudoRemCapSpec xs m Q X →
      Func.wp Γ fmpz_poly_pseudo_rem.body xs m Q X := by
  rintro ⟨ctx, r, a, b, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, A, B, alloc, allocA, allocB, dRes, dA, dB,
    R, hwf, harWf, hm, hQ⟩
  have ⟨hRdA0, hRdB0⟩ := fmpzPolyBinCapPre_reads (fperm% hm)
  rcases hRdA0 with ⟨_, _, _, hnormA, _, hAle0, hltA0, _, _, hldLA0, _, _⟩
  rcases hRdB0 with ⟨_, _, _, hnormB, _, hBle0, hltB0, _, _, hldLB0, _, _⟩
  have hALt58 : A.length < 2 ^ 58 := Nat.lt_of_le_of_lt hAle0 hltA0
  have hBLt58 : B.length < 2 ^ 58 := Nat.lt_of_le_of_lt hBle0 hltB0
  have hALt64 : A.length < 2 ^ 64 := Nat.lt_trans hALt58 (by decide)
  have hBLt64 : B.length < 2 ^ 64 := Nat.lt_trans hBLt58 (by decide)
  have hA8Le := dv_8le64 hALt58; have hANat := dv_ofNat64 hALt64; have hBNat := dv_ofNat64 hBLt64
  dsimp only [Func.wp, fmpz_poly_pseudo_rem, fmpz_poly_pseudo_rem_body]
  fsteps_straight; refine wp_ld hldLB0 ?_; fbranch hB0 hBnz
  · fsteps_straight; exact (hQ 0#64 st ar alloc dRes m (Or.inl rfl) hwf (PoolState.Extends.refl st)
      harWf (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
      (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl (binCap_fail_m hm)
  · have hBne : B ≠ [] := fun h => hBnz (by rw [h]; rfl)
    have hBpos : 1 ≤ B.length := by cases B with | nil => exact absurd rfl hBne | cons _ _ => simp
    fsteps_straight; refine wp_ld hldLA0 ?_; fbranch hltAB hgeAB
    · rw [hANat, hBNat] at hltAB
      obtain ⟨hneqAB, habEq⟩ := binCap_ab_ne_of_len_lt hltAB (fperm% hm)
      obtain ⟨hldAr, hUpre⟩ := binCap_lt_set_unpack hltAB hm
      have hminEq : min A.length (B.length - 1) = A.length :=
        Nat.min_eq_left (Nat.le_sub_one_of_lt hltAB)
      have hspecA : zPolyPseudoRemSpec A A B := by
        have hAeq : zPolyNormalise A = A := hnormA.symm
        refine ⟨by rwa [← hnormB], hnormA, Or.inr (by rwa [← hnormB]), ⟨[], ?_⟩⟩
        rw [hAeq, ← hnormB]; simp only [hltAB, ↓reduceIte, polyIntPow, zPolyScale_one, hAeq]
        rw [zPolyZero_mul, zPolyZero_add, hAeq]
      fsteps_straight; refine wp_ld hldAr ?_; fsteps_straight
      refine wp_call_spec hSet ⟨st, ar, A, alloc, allocA, dRes, dA, _, hwf, harWf, hUpre, ?_⟩
      dsimp only; intro rc ar1 alloc1 dRes1 m1 hrc har1 hExt1 hCons1 hNoRe; constructor
      · intro h1 hm1; fsteps_straight
        exact (hQ rc st ar1 alloc1 dRes1 m1 hrc hwf (PoolState.Extends.refl st) har1 hExt1 hCons1
          (by rw [hminEq]; exact hNoRe)).1 h1 A hspecA
          (binCap_lt_set_repack_post hltAB hneqAB habEq hm1)
      · intro h0 hm1; fsteps_straight
        exact (hQ rc st ar1 alloc1 dRes1 m1 hrc hwf (PoolState.Extends.refl st) har1 hExt1 hCons1
          (by rw [hminEq]; exact hNoRe)).2 h0 (binCap_lt_set_repack_fail hneqAB habEq hm1)
    · rw [hANat, hBNat] at hgeAB; have hApos : 1 ≤ A.length := Nat.le_trans hBpos hgeAB
      obtain ⟨hldAr, hldPool, hldTop, hmFrm⟩ := binCap_ctx_enter hm
      have halEq := dv_align8_8n hApos hALt58 hANat
      fsteps_straight; refine wp_ld hldAr ?_; fsteps_straight; refine wp_ld hldPool ?_
      fsteps_straight; refine wp_ld hldTop ?_; fsteps_straight
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar.clearRetired, _, ArenaState.Wf.clearRetired harWf, hmFrm, ?_⟩
      dsimp only; intro w m1 hAllocRes; fbranch hw0 hwNz
      · rcases hAllocRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
        · fsteps_straight; exact (hQ 0#64 st ar alloc dRes m1 (Or.inl rfl) hwf
            (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
            (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
            (prem_alloc_fail_m hm1)
        · exact absurd hw0 hne
      · rcases hAllocRes with ⟨h0, _⟩ | ⟨hwEq, _, halLe, hwfF, _, hm1⟩
        · exact absurd h0 hwNz
        rw [show (8 : BitVec 64) = 8#64 from rfl, halEq] at halLe hwfF hm1
        obtain ⟨wInit, hwInitLen, hm1Arr⟩ :=
          region_to_array64_sep (n := A.length) hA8Le (fperm% hm1)
        let arF := ar.clearRetired.bump (8 * A.length)
        have htopF : ar.top ≤ arF.top := Nat.le_add_right ar.top _
        have hArDom : ∀ k, inRange w (8 * A.length) k ∨ arF.retired k ↔
            inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k := fun k => by
          dsimp only [arF, ArenaState.bump, ArenaState.clearRetired] at hwEq ⊢
          rw [hwEq, Nat.add_sub_cancel_left]; simp
        let Pf : PoolState → Mem 64 → Prop := fun s =>
          cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena arF ⋆
          MemDom ar.retired ⋆ FmpzPolyBinCapPre s r a b A B alloc allocA allocB dRes dA dB ⋆ R
        have hPfMono : ∀ {s1 s2 m'}, s1.Extends s2 → Pf s1 m' → Pf s2 m' := fun hE h => by
          dsimp only [Pf] at h ⊢
          fsep_apply [fmpzPolyBinCapPre_mono hE] at h
          exact fperm% h
        have hRelFail : ∀ (stF : PoolState) (wWs : List (BitVec 64)) (mF : Mem 64),
            stF.Wf → st.Extends stF → wWs.length = A.length →
            (BiPool.At pool stF ⋆ array64 w wWs ⋆ Pf stF) mF → storeOk mF i64 (arena + 8#64) ∧
            Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) :=
          fun stF wWs mF hwfF' hExtF' hlenF hmF =>
            let ⟨hstTop, hpostF⟩ := prem_release_fail_m (ar := ar) (arF := arF) (mF := mF) hwfF
              rfl rfl htopF hlenF hA8Le hArDom (fperm% [Pf] hmF)
            ⟨hstTop, (hQ 0#64 stF ar alloc dRes _ (Or.inl rfl) hwfF' hExtF' harWf
              (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
              (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl hpostF⟩
        fsteps_straight; refine poly_copy_a_to_w_wp (m1 := m1) hALt58 hwInitLen (fperm% hm1Arr) ?_
        intro i0 wWs ml _ hwLen hdenW hml
        obtain ⟨cB, lb, hldCB, hldLb, hdLb⟩ := binCap_read_lead_b hnormB hBne hBLt58 (fperm% hml)
        let totN := A.length - B.length + 1
        have htotLeA : totN ≤ A.length := by
          dsimp only [totN]; rw [nat_sub_pred_eq hBpos hgeAB]; exact Nat.sub_le _ _
        have htotNat :
            (BitVec.ofNat 64 A.length - BitVec.ofNat 64 B.length + 1#64).toNat = totN := by
          have hs : (BitVec.ofNat 64 A.length - BitVec.ofNat 64 B.length).toNat =
              A.length - B.length := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hANat, hBNat]; exact hgeAB),
              hANat, hBNat]
          rw [BitVec.toNat_add, hs, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt htotLeA hALt64)]
        fsteps_straight; refine wp_ld hldCB ?_; fsteps_straight; refine wp_ld hldLb ?_
        fsteps_straight; refine wp_loop_vars3 (t1 := i64) (t2 := i64) (t3 := i64)
          (fun _ _ cur => cur.toNat) (fun _ steps cur m2 =>
            ∃ (st2 : PoolState) (wWs2 : List (BitVec 64)) (wZs2 : List Int) (Q2 : FmpzPoly),
              st2.Wf ∧ st.Extends st2 ∧ B.length - 1 ≤ cur.toNat ∧ cur.toNat ≤ A.length ∧
              steps.toNat ≤ A.length - cur.toNat ∧ wWs2.length = A.length ∧
              wZs2.length = A.length ∧ BigIntListDenotes st2 wWs2 wZs2 ∧
              (∀ k, cur.toNat ≤ k → k < A.length → wZs2.getD k 0 = 0) ∧
              zPolyScale (polyIntPow (zPolyLead B) steps.toNat) A =
                zPolyAdd (zPolyMul Q2 B) (zPolyNormalise wZs2) ∧
              (BiPool.At pool st2 ⋆ array64 w wWs2 ⋆ Pf st2) m2) ?_ ?_
        · rintro _ _ steps cur m2 hBack2 ⟨st2, wWs2, wZs2, Q2, hwf2, hExt2, hcurLo, hcurHi,
            hstLe, hwLen2, hzLen2, hden2, hhi2, hrel2, hm2⟩; dsimp only [Blocks.get_here]
          fbranch hcurGe hcurLt
          · rw [hBNat] at hcurGe; have hcurPos := Nat.lt_of_lt_of_le hBpos hcurGe
            have hcur1 := bv64_sub1_nat (x := cur) hcurPos
            have hcur1LtA := Nat.lt_of_lt_of_le (Nat.sub_lt hcurPos Nat.one_pos) hcurHi
            have hcur1LtW : (cur - 1#64).toNat < wWs2.length := by rwa [hcur1, hwLen2]
            have hcur1LtZ := hzLen2 ▸ hcur1LtA
            have hldC := array64_load_idx (a := w) hcur1LtW (fperm% hm2)
            have hdC : BigInt.Denotes st2 (wWs2[(cur - 1#64).toNat]'hcur1LtW)
                (wZs2.getD (cur.toNat - 1) 0) := by
              rw [list_getD_lt hcur1LtZ]
              simpa [hcur1] using BigIntListDenotes.getElem hden2 (cur - 1#64).toNat hcur1LtW
                (hcur1 ▸ hcur1LtZ)
            fsteps_straight; refine wp_ld hldC ?_; fsteps_straight
            refine wp_join_vars2 (t1 := i64) (t2 := i64) (fun _ steps3 m3 =>
              ∃ (st3 : PoolState) (wWs3 : List (BitVec 64)) (wZs3 : List Int) (Q3 : FmpzPoly),
                st3.Wf ∧ st.Extends st3 ∧ steps3.toNat ≤ A.length - (cur.toNat - 1) ∧
                wWs3.length = A.length ∧ wZs3.length = A.length ∧ BigIntListDenotes st3 wWs3 wZs3 ∧
                (∀ k, cur.toNat - 1 ≤ k → k < A.length → wZs3.getD k 0 = 0) ∧
                zPolyScale (polyIntPow (zPolyLead B) steps3.toNat) A =
                  zPolyAdd (zPolyMul Q3 B) (zPolyNormalise wZs3) ∧
                (BiPool.At pool st3 ⋆ array64 w wWs3 ⋆ Pf st3) m3) ?_ ?_
            · rintro _ i3 steps3 m3 ⟨st3, wWs3, wZs3, Q3, hwf3, hExt3, hstLe3, hwLen3, hzLen3,
                hden3, hhi3, hrel3, hm3⟩; dsimp only [Blocks.get_here]; fsteps_straight
              exact hBack2 i3 steps3 (cur - 1#64) m3 (hcur1 ▸ Nat.sub_lt hcurPos Nat.one_pos)
                ⟨st3, wWs3, wZs3, Q3, hwf3, hExt3, hcur1.symm ▸ Nat.sub_le_sub_right hcurGe 1,
                 hcur1 ▸ Nat.le_of_lt hcur1LtA, by rwa [hcur1], hwLen3, hzLen3, hden3,
                 by rwa [hcur1], hrel3, hm3⟩
            · intro Jc hJc; fbranch hcNz hc0
              · have hshNat : (cur - BitVec.ofNat 64 B.length).toNat = cur.toNat - B.length := by
                  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hBNat]; exact hcurGe), hBNat]
                fsteps_straight; refine poly_scale_buf_loop_wp (P := Pf) hMulOom hwf2
                  (by rw [hshNat, hwLen2]; exact Nat.le_trans (Nat.sub_le _ _) hcurHi)
                  (hwLen2.trans hzLen2.symm) hden2 (BigInt.Denotes.mono hExt2 hdLb) hPfMono hm2
                  (fun stF wWsF mF hwfF' hExt2F hlF hmF =>
                    hRelFail stF wWsF mF hwfF' (PoolState.Extends.trans hExt2 hExt2F)
                      (hlF.trans hwLen2) hmF) ?_
                intro iS st3 wWs3 wZs3 m3 hiS hwf3 hExt23 hwLen3 hzLen3 hden3 hinv3 hm3
                simp only [hshNat] at hiS hinv3; have hExt3 := PoolState.Extends.trans hExt2 hExt23
                fsteps_straight; refine wp_loop_vars1 (fun i => (cur.toNat - 1) - i.toNat)
                  (fun i m4 => ∃ (st4 : PoolState) (wWs4 : List (BitVec 64)) (wZs4 : List Int),
                    st4.Wf ∧ st.Extends st4 ∧ st2.Extends st4 ∧ cur.toNat - B.length ≤ i.toNat ∧
                    i.toNat ≤ cur.toNat - 1 ∧ wWs4.length = A.length ∧ wZs4.length = A.length ∧
                    BigIntListDenotes st4 wWs4 wZs4 ∧ (∀ k, k < A.length → wZs4.getD k 0 =
                      if k < cur.toNat - B.length then wZs2.getD k 0 * zPolyLead B
                      else if k < i.toNat then wZs2.getD k 0 * zPolyLead B -
                        wZs2.getD (cur.toNat - 1) 0 * B.getD (k - (cur.toNat - B.length)) 0
                      else wZs2.getD k 0) ∧
                    (BiPool.At pool st4 ⋆ array64 w wWs4 ⋆ Pf st4) m4) ?_ ?_
                · rintro _ i m4 hBack4 ⟨st4, wWs4, wZs4, hwf4, hExt4, hExt24, hgeSh, hleC1, hwLen4,
                    hzLen4, hden4, hinv4, hm4⟩; dsimp only [Blocks.get_here]
                  have hiLtA := Nat.lt_of_le_of_lt hleC1 hcur1LtA
                  have hi1Nat := bv64_add1_nat (x := i) (n := A.length) hiLtA hALt64
                  fbranch hilt4 hige4
                  · rw [show (1 : BitVec 64) = 1#64 from rfl, hi1Nat] at hilt4
                    have hiLtW := hwLen4 ▸ hiLtA; have hiLtZ := hzLen4 ▸ hiLtA
                    have hldWi := array64_load_idx (a := w) hiLtW (fperm% hm4)
                    have hdWi : BigInt.Denotes st4 (wWs4[i.toNat]'hiLtW)
                        (wZs2.getD i.toNat 0) := by
                      have h1 := BigIntListDenotes.getElem hden4 i.toNat hiLtW hiLtZ
                      have h2 := hinv4 i.toNat hiLtA; rw [list_getD_lt hiLtZ] at h2
                      simp only [Nat.not_lt.mpr hgeSh, Nat.lt_irrefl, ↓reduceIte] at h2
                      rwa [← h2]
                    fsteps_straight
                    refine wp_join_vars1 (t1 := i64) (fun t1 m5 =>
                      ∃ st5 : PoolState, st5.Wf ∧ st.Extends st5 ∧ st4.Extends st5 ∧
                        (t1 = 0#64 ∨ BigInt.Denotes st5 t1 (wZs2.getD i.toNat 0 * zPolyLead B)) ∧
                        (BiPool.At pool st5 ⋆ array64 w wWs4 ⋆ Pf st5) m5) ?_ ?_
                    · rintro _ t1 m5 ⟨st5, hwf5, hExt5, hExt45, ht1Res, hm5⟩
                      dsimp only [Blocks.get_here]; fbranch ht10 ht1Nz
                      · obtain ⟨hstF, hQF⟩ := hRelFail st5 wWs4 m5 hwf5 hExt5 hwLen4 hm5
                        fsteps_straight; refine wp_st hstF ?_; dsimp only [Arg.val]
                        fsteps_straight; exact hQF
                      · have ht1Den : BigInt.Denotes st5 t1 (wZs2.getD i.toNat 0 * zPolyLead B) :=
                          ht1Res.elim (fun h0 => absurd h0 ht1Nz) id
                        have hishNat : (i - (cur - BitVec.ofNat 64 B.length)).toNat =
                            i.toNat - (cur.toNat - B.length) := by
                          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hshNat]; exact hgeSh),
                            hshNat]
                        have hishLtB : i.toNat - (cur.toNat - B.length) < B.length :=
                          Nat.sub_lt_left_of_lt_add hgeSh
                            (by rw [Nat.sub_add_cancel hcurGe]; exact Nat.lt_of_succ_lt hilt4)
                        obtain ⟨cB5, vB5, hldCB5, hldBi, hdBi0⟩ := binCap_read_b
                          (j := i - (cur - BitVec.ofNat 64 B.length))
                          (by rw [hishNat]; exact hishLtB) (fperm% [Pf] hm5)
                        have hdBi : BigInt.Denotes st5 vB5
                            (B.getD (i.toNat - (cur.toNat - B.length)) 0) := by
                          rw [list_getD_lt hishLtB]; simpa [hishNat] using hdBi0
                        fsteps_straight; refine wp_ld hldCB5 ?_; fsteps_straight
                        refine wp_ld hldBi ?_; fsteps_straight
                        refine wp_join_vars1 (t1 := i64) (fun t2 m6 =>
                          ∃ st6 : PoolState, st6.Wf ∧ st.Extends st6 ∧ st5.Extends st6 ∧
                            (t2 = 0#64 ∨ BigInt.Denotes st6 t2 (wZs2.getD (cur.toNat - 1) 0 *
                              B.getD (i.toNat - (cur.toNat - B.length)) 0)) ∧
                            (BiPool.At pool st6 ⋆ array64 w wWs4 ⋆ Pf st6) m6) ?_ ?_
                        · rintro _ t2 m6 ⟨st6, hwf6, hExt6, hExt56, ht2Res, hm6⟩
                          dsimp only [Blocks.get_here]; fbranch ht20 ht2Nz
                          · obtain ⟨hstF, hQF⟩ := hRelFail st6 wWs4 m6 hwf6 hExt6 hwLen4 hm6
                            fsteps_straight; refine wp_st hstF ?_; dsimp only [Arg.val]
                            fsteps_straight; exact hQF
                          · have ht2Den := ht2Res.elim (fun h0 => absurd h0 ht2Nz) id
                            fsteps_straight; refine wp_call_spec hSubOom ?_
                            dsimp only [vals, Arg.val]
                            refine ⟨st6, wZs2.getD i.toNat 0 * zPolyLead B,
                              wZs2.getD (cur.toNat - 1) 0 *
                                B.getD (i.toNat - (cur.toNat - B.length)) 0,
                              array64 w wWs4 ⋆ Pf st6, hwf6, BigInt.Denotes.mono hExt56 ht1Den,
                              ht2Den, fperm% hm6, ?_⟩
                            dsimp only; intro diff st7 m7 hwf7 hExt67 hdRes7 hm7
                            have hExt07 := PoolState.Extends.trans hExt6 hExt67
                            fsep_apply [hPfMono hExt67] at hm7
                            fbranch hd0 hdNz
                            · obtain ⟨hstF, hQF⟩ :=
                                hRelFail st7 wWs4 m7 hwf7 hExt07 hwLen4 (fperm% hm7)
                              fsteps_straight; refine wp_st hstF ?_; dsimp only [Arg.val]
                              fsteps_straight; exact hQF
                            · have hdiffDen := hdRes7.elim (fun h0 => absurd h0 hdNz) id
                              obtain ⟨hstOk, hm8⟩ :=
                                array64_store_idx (i := i) (v := diff) hiLtW (fperm% hm7)
                              have hExt47 := PoolState.Extends.trans hExt45
                                (PoolState.Extends.trans hExt56 hExt67)
                              have hi1LeC1 := Nat.le_sub_one_of_lt hilt4
                              fsteps_straight; refine wp_st hstOk ?_; dsimp only [Arg.val]
                              fsteps_straight
                              exact hBack4 (i + 1#64) _
                                (hi1Nat ▸ Nat.sub_lt_sub_left
                                  (Nat.lt_of_succ_le hi1LeC1) (Nat.lt_succ_self _))
                                ⟨st7, wWs4.set i.toNat diff, wZs4.set i.toNat
                                  (wZs2.getD i.toNat 0 * zPolyLead B - wZs2.getD (cur.toNat - 1) 0 *
                                    B.getD (i.toNat - (cur.toNat - B.length)) 0),
                                hwf7, hExt07, PoolState.Extends.trans hExt24 hExt47,
                                hi1Nat ▸ Nat.le_succ_of_le hgeSh, hi1Nat ▸ hi1LeC1,
                                by simp [hwLen4], by simp [hzLen4],
                                div_set_denotes hExt47 (hwLen4.trans hzLen4.symm) hden4 hdiffDen,
                                hi1Nat ▸ prem_loop2_set_inv hgeSh hzLen4 hinv4, fperm% hm8⟩
                        · intro Jt2 hJt2; fbranch hbi0 hbiNz
                          · have hB0 := (BigInt.Denotes.eq_one_iff hdBi).mp hbi0
                            fsteps_straight
                            exact hJt2 1#64 m5 ⟨st5, hwf5, hExt5, PoolState.Extends.refl st5,
                              Or.inr (by rw [hB0, Int.mul_zero]; exact BigInt.Denotes.zero st5),
                              hm5⟩
                          · fsteps_straight; refine wp_call_spec hMulOom ?_
                            dsimp only [vals, Arg.val]
                            refine ⟨st5, wZs2.getD (cur.toNat - 1) 0,
                              B.getD (i.toNat - (cur.toNat - B.length)) 0, array64 w wWs4 ⋆ Pf st5,
                              hwf5, BigInt.Denotes.mono (PoolState.Extends.trans hExt24 hExt45) hdC,
                              hdBi, fperm% hm5, ?_⟩
                            dsimp only; intro t2 st6 m6 hwf6 hExt56 ht2Res hm6
                            fsep_apply [hPfMono hExt56] at hm6
                            fsteps_straight
                            exact hJt2 t2 m6 ⟨st6, hwf6, PoolState.Extends.trans hExt5 hExt56,
                              hExt56, ht2Res, fperm% hm6⟩
                    · intro Jt1 hJt1; fsteps_straight; refine wp_ld hldWi ?_; fbranch hwi0 hwiNz
                      · have hw0z := (BigInt.Denotes.eq_one_iff hdWi).mp hwi0; fsteps_straight
                        exact hJt1 1#64 m4 ⟨st4, hwf4, hExt4, PoolState.Extends.refl st4,
                          Or.inr (by rw [hw0z, Int.zero_mul]; exact BigInt.Denotes.zero st4), hm4⟩
                      · fsteps_straight; refine wp_ld hldWi ?_; fsteps_straight
                        refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
                        refine ⟨st4, wZs2.getD i.toNat 0, zPolyLead B,
                          array64 w wWs4 ⋆ Pf st4, hwf4, hdWi, BigInt.Denotes.mono hExt4 hdLb,
                          fperm% hm4, ?_⟩
                        dsimp only; intro t1 st5 m5 hwf5 hExt45 ht1Res hm5
                        fsep_apply [hPfMono hExt45] at hm5
                        fsteps_straight
                        exact hJt1 t1 m5 ⟨st5, hwf5, PoolState.Extends.trans hExt4 hExt45,
                          hExt45, ht1Res, fperm% hm5⟩
                  · rw [show (1 : BitVec 64) = 1#64 from rfl, hi1Nat] at hige4
                    rw [Nat.le_antisymm hleC1 (Nat.sub_le_of_le_add hige4)] at hinv4
                    obtain ⟨hstZ, hm5⟩ := array64_store_idx (i := cur - 1#64) (v := 1#64)
                      (by rw [hcur1, hwLen4]; exact hcur1LtA) (fperm% hm4)
                    have hnew5 := prem_step_end_inv hBpos hcurGe hzLen4 hhi2 hinv4
                    obtain ⟨Q3, hrel3⟩ := pseudoRem_step_poly_inv hnormB hBne hcurGe hzLen2
                      (by simp [hzLen4]) hcurHi hhi2 hrel2 hnew5
                    have hst1 := bv64_add1_nat (x := steps) (n := A.length)
                      (Nat.lt_of_le_of_lt hstLe
                        (Nat.sub_lt (Nat.lt_of_lt_of_le hcurPos hcurHi) hcurPos)) hALt64
                    fsteps_straight; refine wp_st hstZ ?_; dsimp only [Arg.val]; fsteps_straight
                    exact hJc i (steps + 1#64) _ ⟨st4, wWs4.set (cur.toNat - 1) 1#64,
                      wZs4.set (cur.toNat - 1) 0, Q3, hwf4, hExt4,
                      nat_sub_pred_eq hcurPos hcurHi ▸ hst1.symm ▸ Nat.add_le_add_right hstLe 1,
                      by simp [hwLen4], by simp [hzLen4],
                      div_set_denotes (PoolState.Extends.refl st4) (hwLen4.trans hzLen4.symm)
                        hden4 (BigInt.Denotes.zero st4),
                      fun k hk1 hk2 => by
                        rw [hnew5 k hk2]
                        simp only [Nat.not_lt.mpr (Nat.le_trans (Nat.sub_le_sub_left hBpos _) hk1),
                          Nat.not_lt.mpr (Nat.le_add_of_sub_le hk1), ↓reduceIte],
                      hst1 ▸ hrel3, hcur1 ▸ fperm% hm5⟩
                · intro J4 hJ4; fsteps_straight
                  exact hJ4 iS m3 ⟨st3, wWs3, wZs3, hwf3, hExt3, hExt23, Nat.le_of_eq hiS.symm,
                    hiS ▸ Nat.sub_le_sub_left hBpos _, hwLen3.trans hwLen2, hzLen3.trans hzLen2,
                    hden3, fun k hk => by
                      rw [hinv3 k (hzLen2 ▸ hk), hiS]
                      by_cases h : k < cur.toNat - B.length <;> simp [h], hm3⟩
              · have hcZero := (BigInt.Denotes.eq_one_iff hdC).mp hc0; fsteps_straight
                exact hJc _ steps m2 ⟨st2, wWs2, wZs2, Q2, hwf2, hExt2,
                  Nat.le_trans hstLe (Nat.sub_le_sub_left (Nat.sub_le _ 1) _), hwLen2, hzLen2,
                  hden2, fun k hk1 hk2 => if h : k = cur.toNat - 1 then h ▸ hcZero
                    else hhi2 k (Nat.sub_add_cancel hcurPos ▸
                      Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk1 (Ne.symm h))) hk2, hrel2, hm2⟩
          · rw [hBNat] at hcurLt
            rw [Nat.le_antisymm (Nat.le_sub_one_of_lt hcurLt) hcurLo] at hhi2 hstLe
            fsteps_straight
            have hlastB : (BitVec.ofNat 64 B.length - 1#64).toNat = B.length - 1 := by
              rw [bv64_sub1_nat (by rw [hBNat]; exact hBpos), hBNat]
            have hB1LeA : B.length - 1 ≤ A.length := Nat.le_trans (Nat.sub_le _ _) hgeAB
            refine poly_trim_loop_wp
              (by rw [show (1 : BitVec 64) = 1#64 from rfl, hlastB, hwLen2]; exact hB1LeA)
              (hwLen2.trans hzLen2.symm) hden2
              (by rw [show (1 : BitVec 64) = 1#64 from rfl, hlastB, hzLen2]; exact hhi2)
              (fperm% hm2) ?_
            intro rl hrlLe hrlZ hdone; rw [show (1 : BitVec 64) = 1#64 from rfl, hlastB] at hrlLe
            have hrlLeA := Nat.le_trans hrlLe hB1LeA; have hrlLeZ := hzLen2.symm ▸ hrlLeA
            have hnormW := zPolyNormalise_eq_take hrlLeZ hrlZ hdone
            refine wp_join_vars1 (t1 := i64) (fun _ m4 =>
              ∃ (st4 : PoolState) (wWs4 : List (BitVec 64)) (P : FmpzPoly),
                st4.Wf ∧ st.Extends st4 ∧ wWs4.length = A.length ∧ P.length = rl.toNat ∧
                zPolyPseudoRemSpec P A B ∧ BigIntListDenotes st4 (wWs4.take rl.toNat) P ∧
                (BiPool.At pool st4 ⋆ array64 w wWs4 ⋆ Pf st4) m4) ?_ ?_
            · rintro _ _ m4 ⟨st4, wWs4, P, hwf4, hExt4, hwLen4, hPlen, hPspec, hdenP, hm4⟩
              dsimp only [Blocks.get_here, Pf] at hm4 ⊢
              fsep_apply [fmpzPolyBinCapPre_to_res] at hm4
              refine poly_copy_or_steal_wp (hwLen4.symm ▸ hrlLeA) (fperm% hm4) ?_ ?_
              · intro cR nR wsC mc hfitAl hlenC hltR htkC hdRes hmc
                obtain ⟨hstLen, hstTop, hpostC⟩ := prem_copy_finish_m (ar := ar) (arF := arF)
                  (mc := mc) hwfF rfl rfl htopF hwLen4 hA8Le hlenC hltR hfitAl hPlen
                  hPspec.2.1 htkC hdenP hdRes hArDom (fperm% hmc)
                exact ⟨hstLen, hstTop, (hQ 1#64 st4 ar alloc dRes _ (Or.inr rfl) hwf4 hExt4 harWf
                  (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
                  (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl P hPspec hpostC⟩
              · intro cR nR wsR hltAlN hlenR hltR hdRes hflatR
                obtain ⟨hst1, hst2, hst3, hpostS⟩ := prem_steal_finish_m (ar := ar) (m4 := m4)
                  hwLen4 hlenR hltR hALt58 hrlLeA hPlen hPspec.2.1 hdenP (fperm% hflatR)
                exact ⟨hst1, hst2, hst3, (hQ 1#64 st4 _ A.length _ _ (Or.inr rfl) hwf4 hExt4
                  (ArenaState.Wf.retire
                    (ArenaState.Wf.bump harWf halLe (Nat.mul_mod_right 8 A.length)))
                  (ArenaState.Extends.trans (ArenaState.Extends.bump ar _)
                    (ArenaState.Extends.retire _ _)) (prem_steal_conserves hdRes hwEq)
                  (fun h => absurd (Nat.le_trans hrlLe (Nat.min_eq_right hB1LeA ▸ h))
                    (Nat.not_le_of_gt hltAlN))).1 rfl P hPspec hpostS⟩
            · intro Jsc hJsc
              have hstLeTot : steps.toNat ≤ totN := by
                dsimp only [totN]; rwa [nat_sub_pred_eq hBpos hgeAB]
              have hNoScale : rl.toNat = 0 ∨ steps.toNat = totN →
                  ∃ (st4 : PoolState) (wWs4 : List (BitVec 64)) (P : FmpzPoly),
                    st4.Wf ∧ st.Extends st4 ∧ wWs4.length = A.length ∧ P.length = rl.toNat ∧
                    zPolyPseudoRemSpec P A B ∧ BigIntListDenotes st4 (wWs4.take rl.toNat) P ∧
                    (BiPool.At pool st4 ⋆ array64 w wWs4 ⋆ Pf st4) m2 := fun hskip => by
                rcases hskip with hrl0 | hstEq
                · obtain ⟨Qfin, hQfin⟩ := pseudoRem_final_scale_inv
                    (tot := A.length - B.length + 1) hstLeTot hrel2
                  rw [show zPolyNormalise wZs2 = [] by rw [hnormW, hrl0]; rfl,
                    show zPolyScale (polyIntPow (zPolyLead B)
                      (A.length - B.length + 1 - steps.toNat)) [] = [] from rfl] at hQfin
                  refine ⟨st2, wWs2, [], hwf2, hExt2, hwLen2, by simp [hrl0],
                    ⟨by rwa [← hnormB], rfl, Or.inl rfl, ⟨Qfin, ?_⟩⟩,
                    by rw [hrl0]; simp [BigIntListDenotes], hm2⟩
                  rw [← hnormA, ← hnormB]; simp only [Nat.not_lt.mpr hgeAB, ↓reduceIte]; exact hQfin
                · have htkLen := List.length_take_of_le hrlLeZ
                  refine ⟨st2, wWs2, wZs2.take rl.toNat, hwf2, hExt2, hwLen2, htkLen,
                    ⟨by rwa [← hnormB], hnormW ▸ zPolyIsNormal_normalise _,
                      Or.inr (by rw [← hnormB, htkLen]
                                 exact Nat.lt_of_le_of_lt hrlLe (Nat.sub_lt hBpos Nat.one_pos)),
                      ⟨Q2, ?_⟩⟩, BigIntListDenotes.take rl.toNat hden2, hm2⟩
                  rw [← hnormA, ← hnormB]; simp only [Nat.not_lt.mpr hgeAB, ↓reduceIte]
                  dsimp only [totN] at hstEq; rw [← hstEq, ← hnormW]; exact hrel2
              fbranch hrlGt0 hrlLe0
              · have hrlPos : 0 < rl.toNat := by simpa using hrlGt0
                fbranch hstLt hstGe
                · rw [show (1 : BitVec 64) = 1#64 from rfl, htotNat] at hstLt
                  have hnzW := hdone.resolve_left (Nat.ne_of_gt hrlPos)
                  have hdiffNat : (BitVec.ofNat 64 A.length - BitVec.ofNat 64 B.length +
                      1#64 - steps).toNat = totN - steps.toNat := by
                    rw [BitVec.toNat_sub_of_le
                      (by rw [BitVec.le_def, htotNat]; exact Nat.le_of_lt hstLt), htotNat]
                  fsteps_straight; refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
                  refine ⟨st2, zPolyLead B,
                    array64 w wWs2 ⋆ Pf st2, hwf2, BigInt.Denotes.mono hExt2 hdLb, fperm% hm2, ?_⟩
                  dsimp only; intro mult st3 m3 hwf3 hExt23 hmRes hm3
                  have hExt03 := PoolState.Extends.trans hExt2 hExt23
                  fsep_apply [hPfMono hExt23] at hm3
                  fbranch hm0 hmNz
                  · obtain ⟨hstF, hQF⟩ := hRelFail st3 wWs2 m3 hwf3 hExt03 hwLen2 (fperm% hm3)
                    fsteps_straight; refine wp_st hstF ?_; dsimp only [Arg.val]
                    fsteps_straight; exact hQF
                  · have hmDen : BigInt.Denotes st3 mult
                        (polyIntPow (zPolyLead B) (totN - steps.toNat)) := by
                      rcases hmRes with h0 | hd; · exact absurd h0 hmNz
                      try rw [show (1 : BitVec 64) = 1#64 from rfl] at hd
                      rwa [hdiffNat] at hd
                    let mVal := polyIntPow (zPolyLead B) (totN - steps.toNat)
                    let P := (wZs2.take rl.toNat).map fun x => x * mVal
                    obtain ⟨hPlen, hPspec⟩ := prem_scaled_spec hnormA hnormB hBne hgeAB hrlPos hrlLe
                      hB1LeA hzLen2 (Nat.le_of_lt hstLt) hnormW hnzW hrel2
                    fsteps_straight
                    refine poly_scale_buf_loop_wp (P := Pf) hMulOom hwf3 (hwLen2.symm ▸ hrlLeA)
                      (hwLen2.trans hzLen2.symm) (BigIntListDenotes.mono hExt23 hden2) hmDen hPfMono
                      (fperm% hm3) (fun stF wWsF mF hwfF' hExt3F hlF hmF =>
                        hRelFail stF wWsF mF hwfF' (PoolState.Extends.trans hExt03 hExt3F)
                          (hlF.trans hwLen2) hmF) ?_
                    intro iF st4 wWs4 wZs4 m4 _ hwf4 hExt34 hwLen4 hzLen4 hden4 hinv4 hm4
                    have hrlLeZ4 : rl.toNat ≤ wZs4.length := (hzLen4.trans hzLen2) ▸ hrlLeA
                    have htkEq : wZs4.take rl.toNat = P := by
                      apply List.ext_getElem (by
                        simp only [P, List.length_map, List.length_take_of_le hrlLeZ4,
                          List.length_take_of_le hrlLeZ])
                      intro k hk1 _
                      have hkR : k < rl.toNat := (List.length_take_of_le hrlLeZ4) ▸ hk1
                      have h1 := hinv4 k (hzLen2.symm ▸ Nat.lt_of_lt_of_le hkR hrlLeA)
                      rw [list_getD_lt (Nat.lt_of_lt_of_le hkR hrlLeZ4),
                        list_getD_lt (Nat.lt_of_lt_of_le hkR hrlLeZ)] at h1
                      simp only [List.getElem_take, P, List.getElem_map]; simpa [hkR] using h1
                    fsteps_straight
                    exact hJsc iF m4 ⟨st4, wWs4, P, hwf4, PoolState.Extends.trans hExt03 hExt34,
                      hwLen4.trans hwLen2, hPlen, hPspec,
                      htkEq ▸ BigIntListDenotes.take rl.toNat hden4, hm4⟩
                · rw [show (1 : BitVec 64) = 1#64 from rfl, htotNat] at hstGe; fsteps_straight
                  exact hJsc _ m2 (hNoScale (Or.inr (Nat.le_antisymm hstLeTot hstGe)))
              · fsteps_straight
                exact hJsc _ m2 (hNoScale (Or.inl (Nat.eq_zero_of_le_zero hrlLe0)))
        · intro J2 hJ2; fsteps_straight
          refine hJ2 i0 0#64 (BitVec.ofNat 64 A.length) ml ⟨st, wWs, A, [], hwf,
            PoolState.Extends.refl st, hANat.symm ▸ Nat.le_trans (Nat.sub_le _ _) hgeAB,
            by rw [hANat]; exact Nat.le_refl _,
            by change 0 ≤ _; exact Nat.zero_le _, hwLen, rfl, hdenW,
            fun k h1 h2 => by rw [hANat] at h1; exact absurd h1 (Nat.not_le_of_gt h2),
            ?_, fperm% [Pf] hml⟩
          have hAeq : zPolyNormalise A = A := hnormA.symm
          simp only [zPolyZero_mul, zPolyZero_add,
            show polyIntPow (zPolyLead B) (0#64).toNat = 1 from rfl, zPolyScale_one, hAeq]

theorem fmpz_poly_pseudo_rem_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hSubOom : Γ.Has "bi_sub" biSubOomSpec)
    (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec) :
    ∀ xs m Q X, fmpzPolyPseudoRemSpec xs m Q X →
      Func.wp Γ fmpz_poly_pseudo_rem.body xs m Q X := by
  rintro ⟨ctx, r, a, b, ⟨⟩⟩ m Q X ⟨st, ar, A, B, alloc, dRes, R, hwf, harWf, hm, hQ⟩
  obtain ⟨pool, arena, hptrs⟩ := flintPolyCtxAt_to_ptrs (fperm% hm)
  obtain ⟨allocA, allocB, dA, dB, hcap⟩ := fmpzPolyBinCapPre_of_binPre (fperm% hptrs)
  refine fmpz_poly_pseudo_rem_cap_wp Γ hSet hAlloc hMulOom hSubOom hPow (ctx, r, a, b, ()) m Q X
    ⟨pool, arena, st, ar, A, B, alloc, allocA, allocB, dRes, dA, dB, R, hwf, harWf,
      fperm% hcap, ?_⟩
  intro rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hExtAr hCons hNoRe
  constructor
  · intro h1 P hP hm'
    unfold FmpzPolyBinCapPost at hm'
    fsep_apply [flintPolyCtxPtrs_to_at, fmpzPolyBinCapRest_to_binRest] at hm'
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hExtAr hCons hNoRe).1 h1 P hP
      (fperm% [FmpzPolyBinPost] hm')
  · intro h0 hm'
    unfold FmpzPolyBinCapFail at hm'
    fsep_apply [flintPolyCtxPtrs_to_at, fmpzPolyBinCapRest_to_binRest] at hm'
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hExtAr hCons hNoRe).2 h0
      (fperm% [FmpzPolyBinFail] hm')

theorem fmpz_poly_pseudo_rem_full_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hSubOom : Γ.Has "bi_sub" biSubOomSpec)
    (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec) :
    ∀ xs m Q X, fmpzPolyPseudoRemFullSpec xs m Q X →
      Func.wp Γ fmpz_poly_pseudo_rem.body xs m Q X :=
  Spec.impl_or (fmpz_poly_pseudo_rem_wp Γ hSet hAlloc hMulOom hSubOom hPow)
    (fmpz_poly_pseudo_rem_cap_wp Γ hSet hAlloc hMulOom hSubOom hPow)

/-! ## 2. `fmpz_poly_divexact` (`21`) -/

/-- `fmpz_poly_divexact(ctx, q, a, b) -> {0, 1}` preserving `a, b`'s capacities & domains. -/
theorem fmpz_poly_divexact_cap_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hSubOom : Γ.Has "bi_sub" biSubOomSpec) :
    ∀ xs m Q X, fmpzPolyDivexactCapSpec xs m Q X →
      Func.wp Γ fmpz_poly_divexact.body xs m Q X := by
  rintro ⟨ctx, q, a, b, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, A, B, alloc, allocA, allocB, dRes, dA, dB,
    R, hwf, harWf, hm, hQ⟩
  have ⟨hRdA0, hRdB0⟩ := fmpzPolyBinCapPre_reads (fperm% hm)
  rcases hRdA0 with ⟨_, _, _, hnormA, _, hAle0, hltA0, _, _, hldLA0, _, _⟩
  rcases hRdB0 with ⟨_, _, _, hnormB, _, hBle0, hltB0, _, _, hldLB0, _, _⟩
  have hALt58 : A.length < 2 ^ 58 := Nat.lt_of_le_of_lt hAle0 hltA0
  have hBLt58 : B.length < 2 ^ 58 := Nat.lt_of_le_of_lt hBle0 hltB0
  have hALt64 : A.length < 2 ^ 64 := Nat.lt_trans hALt58 (by decide)
  have hBLt64 : B.length < 2 ^ 64 := Nat.lt_trans hBLt58 (by decide)
  have hA8Le := dv_8le64 hALt58; have hANat := dv_ofNat64 hALt64; have hBNat := dv_ofNat64 hBLt64
  have hFail0 : Q (0#64, ()) m := (hQ 0#64 st ar alloc dRes m (Or.inl rfl) hwf
    (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
    (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl (binCap_fail_m hm)
  dsimp only [Func.wp, fmpz_poly_divexact, fmpz_poly_divexact_body]
  fsteps_straight; refine wp_ld hldLB0 ?_; fbranch hB0 hBnz
  · fsteps_straight; exact hFail0
  · have hBne : B ≠ [] := fun h => hBnz (by rw [h]; rfl)
    have hBpos : 1 ≤ B.length := by cases B with | nil => exact absurd rfl hBne | cons _ _ => simp
    fsteps_straight; refine wp_ld hldLA0 ?_; fbranch hA0 hAnz
    · have hAeq : A = [] := List.eq_nil_of_length_eq_zero
        (by have := congrArg BitVec.toNat hA0; rwa [hANat] at this)
      fsep_apply [fmpzPolyBinCapPre_to_res] at hm
      obtain ⟨hst, hm1⟩ := store_zero_poly_withDom (st := st) (fperm% hm)
      fsteps_straight; refine wp_st hst ?_; dsimp only [Arg.val]; fsteps_straight
      exact (hQ 1#64 st ar alloc dRes _ (Or.inr rfl) hwf (PoolState.Extends.refl st) harWf
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
        (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl [] hBne (by rw [hAeq]; rfl)
        (fperm% [FmpzPolyBinCapPost] hm1)
    · have hAne : A ≠ [] := fun h => hAnz (by rw [h]; rfl)
      fbranch hltAB hgeAB
      · fsteps_straight; exact hFail0
      · rw [hANat, hBNat] at hgeAB; have hApos : 1 ≤ A.length := Nat.le_trans hBpos hgeAB
        let lenQN := A.length - B.length + 1; have hlenQPos : 1 ≤ lenQN := Nat.le_add_left 1 _
        have hlenQLeA : lenQN ≤ A.length := by
          dsimp only [lenQN]; rw [nat_sub_pred_eq hBpos hgeAB]; exact Nat.sub_le _ _
        have hlenQLt58 : lenQN < 2 ^ 58 := Nat.lt_of_le_of_lt hlenQLeA hALt58
        have hlenQLt64 : lenQN < 2 ^ 64 := Nat.lt_trans hlenQLt58 (by decide)
        have hlenQ8Le := dv_8le64 hlenQLt58; have hlenQNat := dv_ofNat64 hlenQLt64
        have hlenQBv : BitVec.ofNat 64 A.length - BitVec.ofNat 64 B.length + 1#64 =
            BitVec.ofNat 64 lenQN := by
          apply BitVec.eq_of_toNat_eq
          have hs : (BitVec.ofNat 64 A.length - BitVec.ofNat 64 B.length).toNat =
              A.length - B.length := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hANat, hBNat]; exact hgeAB),
              hANat, hBNat]
          rw [BitVec.toNat_add, hs, show (1#64 : BitVec 64).toNat = 1 from rfl,
            hlenQNat, Nat.mod_eq_of_lt hlenQLt64]
        obtain ⟨hldAr, hldPool, hldTop, hmFrm⟩ := binCap_ctx_enter hm
        have halA := dv_align8_8n hApos hALt58 hANat
        fsteps_straight; refine wp_ld hldAr ?_; fsteps_straight; refine wp_ld hldPool ?_
        fsteps_straight; refine wp_ld hldTop ?_; fsteps_straight
        try rw [show (1 : BitVec 64) = 1#64 from rfl]
        rw [hlenQBv]; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨ar.clearRetired, _, ArenaState.Wf.clearRetired harWf, hmFrm, ?_⟩
        dsimp only; intro w m1 hResW; rw [show (8 : BitVec 64) = 8#64 from rfl, halA] at hResW
        let Rctx := MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
          BiPool.At pool st ⋆ FmpzPolyBinCapPre st q a b A B alloc allocA allocB dRes dA dB ⋆ R
        obtain ⟨hwf1, hbuf1, hcap1, htop1, hcov1, hm1⟩ := divexact_alloc_step (arena := arena)
          (ar := ar) (arPrev := ar.clearRetired) (dPrev := fun _ => False) (p := w)
          (nBytes := 8 * A.length) (R := Rctx) (m := m1)
          (ArenaState.Wf.clearRetired harWf) rfl rfl (Nat.le_refl _) hA8Le
          (by intro k; simp [ArenaState.clearRetired, inRange])
          (by rcases hResW with ⟨rfl, h⟩ | ⟨e1, e2, e3, e4, e5, h⟩
              · exact Or.inl ⟨rfl, by rw [memDom_empty]; exact fperm% [Rctx] h⟩
              · exact Or.inr ⟨e1, e2, e3, e4, e5,
                  by rw [memDom_empty]; exact fperm% [Rctx] h⟩)
        let dW : BitVec 64 → Prop := if w = 0#64 then fun _ => False else inRange w (8 * A.length)
        let ar1 := if w = 0#64 then ar.clearRetired else ar.clearRetired.bump (8 * A.length)
        rw [memDom_empty] at hm1
        fsteps_straight
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨ar1, _, hwf1, fperm% hm1, ?_⟩
        dsimp only; intro qbuf m2 hResQ
        rw [show (8 : BitVec 64) = 8#64 from rfl,
          dv_align8_8n hlenQPos hlenQLt58 hlenQNat] at hResQ
        obtain ⟨hwf2, hbuf2, hcap2, htop2, hcov2, hm2⟩ := divexact_alloc_step (arena := arena)
          (ar := ar) (arPrev := ar1) (dPrev := dW) (p := qbuf) (nBytes := 8 * lenQN) (R := Rctx)
          (m := m2) hwf1 hbuf1 hcap1 htop1 hlenQ8Le
          (by intro k; have h := hcov1 k; simp only [false_or] at h; exact h)
          (by rcases hResQ with ⟨rfl, h⟩ | ⟨e1, e2, e3, e4, e5, h⟩
              · exact Or.inl ⟨rfl, fperm% [Rctx] h⟩
              · exact Or.inr ⟨e1, e2, e3, e4, e5, fperm% [Rctx] h⟩)
        let dQ : BitVec 64 → Prop :=
          if qbuf = 0#64 then fun _ => False else inRange qbuf (8 * lenQN)
        let ar2 := if qbuf = 0#64 then ar1 else ar1.bump (8 * lenQN)
        fsteps_straight
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨ar2, _, hwf2, fperm% hm2, ?_⟩
        dsimp only; intro remSlot m3 hResR
        rw [show (8 : BitVec 64) = 8#64 from rfl, show (((if (8#64 : BitVec 64).toNat = 0 then 8
            else (8#64 : BitVec 64).toNat) + 7) / 8) * 8 = 8 from by decide] at hResR
        obtain ⟨hwf3, hbuf3, hcap3, htop3, hcov3, hm3⟩ := divexact_alloc_step (arena := arena)
          (ar := ar) (arPrev := ar2) (dPrev := fun k => dW k ∨ dQ k) (p := remSlot) (nBytes := 8)
          (R := Rctx) (m := m3) hwf2 hbuf2 hcap2 htop2 (by decide) hcov2
          (by rcases hResR with ⟨rfl, h⟩ | ⟨e1, e2, e3, e4, e5, h⟩
              · exact Or.inl ⟨rfl, by
                  fsep_apply [memDom_merge (D1 := dW) (D2 := dQ)] at h; exact fperm% [Rctx] h⟩
              · exact Or.inr ⟨e1, e2, e3, e4, e5, by
                  fsep_apply [memDom_merge (D1 := dW) (D2 := dQ)] at h; exact fperm% [Rctx] h⟩)
        let dRem : BitVec 64 → Prop := if remSlot = 0#64 then fun _ => False else inRange remSlot 8
        let ar3 := if remSlot = 0#64 then ar2 else ar2.bump 8
        refine wp_join0_same True ?_ ?_
        · intro _ _; dsimp only [Blocks.get_here]
          fsep_apply [memDom_merge (D1 := fun k => dW k ∨ dQ k) (D2 := dRem)] at hm3
          obtain ⟨hstTop, m4⟩ := arena_release_frame (ar0 := ar) (arF := ar3)
            (dDead := fun k => (dW k ∨ dQ k) ∨ dRem k) hwf3 hbuf3 hcap3 htop3 hcov3 (fperm% hm3)
          fsteps_straight; refine wp_st hstTop ?_; dsimp only [Arg.val]; fsteps_straight
          exact (hQ 0#64 st ar alloc dRes _ (Or.inl rfl) hwf
            (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
            (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
            (binCap_fail_m (fperm% [FlintPolyCtxPtrs] m4))
        · intro Jnull hJnull; fbranch hw0 hwNe0
          · fsteps_straight; exact hJnull trivial
          · fbranch hq0 hqNe0
            · fsteps_straight; exact hJnull trivial
            · fbranch hr0 hrNe0
              · fsteps_straight; exact hJnull trivial
              · have hwNe0 : w ≠ 0#64 := hwNe0
                have hqNe0 : qbuf ≠ 0#64 := hqNe0; have hrNe0 : remSlot ≠ 0#64 := hrNe0
                have hm3Sep : (FlintArenaAt arena ar3 ⋆ region w (8 * A.length) ⋆
                    region qbuf (8 * lenQN) ⋆ region remSlot 8 ⋆ MemDom ar.retired ⋆
                    cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                    FmpzPolyBinCapPre st q a b A B alloc allocA allocB dRes dA dB ⋆ R) m3 := by
                  have hm3U : (FlintArenaAt arena ar3 ⋆ MemDom dW ⋆ MemDom dQ ⋆ MemDom dRem ⋆
                      MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                      BiPool.At pool st ⋆
                      FmpzPolyBinCapPre st q a b A B alloc allocA allocB dRes dA dB ⋆ R) m3 := by
                    rcases hResR with ⟨rfl, _⟩ | ⟨_, _, _, _, _, h⟩; · exact absurd rfl hrNe0
                    simp only [dRem, ar3, hrNe0, ↓reduceIte]
                    rw [region_eq_memDom (by decide)] at h; exact fperm% h
                  simp only [dW, dQ, dRem, hwNe0, hqNe0, hrNe0, ↓reduceIte] at hm3U
                  rw [← region_eq_memDom hA8Le, ← region_eq_memDom hlenQ8Le,
                    ← region_eq_memDom (by decide)] at hm3U; exact fperm% hm3U
                obtain ⟨wInit, hwInitLen, hm3a⟩ := region_to_array64_sep (a := w) (n := A.length)
                  hA8Le (fperm% hm3Sep)
                obtain ⟨qInit, hqInitLen, hm3b⟩ := region_to_array64_sep (a := qbuf) (n := lenQN)
                  hlenQ8Le (fperm% hm3a)
                obtain ⟨remInit, hm3c⟩ : ∃ v, (cell64 remSlot v ⋆
                    (FlintArenaAt arena ar3 ⋆ array64 w wInit ⋆ array64 qbuf qInit ⋆
                     MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                     BiPool.At pool st ⋆
                     FmpzPolyBinCapPre st q a b A B alloc allocA allocB dRes dA dB ⋆ R)) m3 := by
                  rcases sep_iff.mp (fperm% hm3b : (region remSlot 8 ⋆ _) m3) with
                    ⟨m1', m2', hu, hd, hr, hR⟩
                  obtain ⟨v, hv⟩ := region_to_cell64 hr
                  exact ⟨v, fperm% (sep_iff.mpr ⟨m1', m2', hu, hd, hv, hR⟩)⟩
                have hcovAll : ∀ k, ((inRange w (8 * A.length) k ∨ inRange qbuf (8 * lenQN) k ∨
                    inRange remSlot 8 k) ∨ ar3.retired k) ↔
                    inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) k := fun k => by
                  have h := hcov3 k
                  simp only [dW, dQ, ar3, hwNe0, hqNe0, hrNe0, ↓reduceIte, or_assoc] at h ⊢; exact h
                have hretEmpty : ar3.retired = fun _ => False := by
                  dsimp [ar3, ar2, ar1]
                  simp [hwNe0, hqNe0, hrNe0, ArenaState.bump, ArenaState.clearRetired]
                have hRelFail : ∀ (stF : PoolState) (wWs qWs : List (BitVec 64)) (rV : BitVec 64)
                    (mF : Mem 64), stF.Wf → st.Extends stF →
                    wWs.length = A.length → qWs.length = lenQN →
                    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
                     FlintArenaAt arena ar3 ⋆ array64 w wWs ⋆ array64 qbuf qWs ⋆
                     cell64 remSlot rV ⋆ MemDom ar.retired ⋆
                     FmpzPolyBinCapPre stF q a b A B alloc allocA allocB dRes dA dB ⋆ R) mF →
                    storeOk mF i64 (arena + 8#64) ∧
                    Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) :=
                  fun stF wWs qWs _ _ hwfF hExtF hlW hlQ hmF =>
                    let ⟨hstTop, hpostF⟩ := divexact_release3_fail_m hwf3 hbuf3 hcap3 htop3 hlW
                      hlQ hA8Le hlenQ8Le hcovAll hmF
                    ⟨hstTop, (hQ 0#64 stF ar alloc dRes _ (Or.inl rfl) hwfF hExtF harWf
                      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
                      (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl hpostF⟩
                fsteps_straight
                refine poly_copy_a_to_w_wp (m1 := m3) hALt58 hwInitLen (fperm% hm3c) ?_
                intro _ wWs ml _ hwLen hdenW hml
                obtain ⟨cB, lb, hldCB, hldLb, hdLb⟩ :=
                  binCap_read_lead_b hnormB hBne hBLt58 (fperm% hml)
                fsteps_straight; refine wp_ld hldCB ?_; fsteps_straight; refine wp_ld hldLb ?_
                fsteps_straight; refine wp_loop_vars1 (fun k => k.toNat)
                  (fun k m4 => ∃ (st4 : PoolState) (wWs4 qWs4 : List (BitVec 64))
                    (wZs4 qZs4 : List Int) (rV : BitVec 64),
                    st4.Wf ∧ st.Extends st4 ∧ k.toNat ≤ lenQN ∧ wWs4.length = A.length ∧
                    wZs4.length = A.length ∧ qWs4.length = lenQN ∧ qZs4.length = lenQN ∧
                    BigIntListDenotes st4 wWs4 wZs4 ∧
                    BigIntListDenotes st4 (qWs4.drop k.toNat) (qZs4.drop k.toNat) ∧
                    (∀ t, k.toNat + B.length - 1 ≤ t → t < A.length → wZs4.getD t 0 = 0) ∧
                    A = zPolyAdd (zPolyMul (zPolyShift k.toNat (qZs4.drop k.toNat)) B)
                      (zPolyNormalise wZs4) ∧
                    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆
                     FlintArenaAt arena ar3 ⋆ array64 w wWs4 ⋆ array64 qbuf qWs4 ⋆
                     cell64 remSlot rV ⋆ MemDom ar.retired ⋆
                     FmpzPolyBinCapPre st4 q a b A B alloc allocA allocB dRes dA dB ⋆ R) m4) ?_ ?_
                · rintro _ k m4 hBackK ⟨st4, wWs4, qWs4, wZs4, qZs4, rV, hwf4, hExt4, hkle,
                    hwLen4, hzLen4, hqLen4, hqzLen4, hdenW4, hdenQ4, hhi4, hrel4, hm4⟩
                  dsimp only [Blocks.get_here]
                  fbranch hkPos hk0
                  · have hkGt : 0 < k.toNat := by simpa using hkPos
                    have hkSub := bv64_sub1_nat (x := k) hkGt
                    let idxC := k - 1#64 + BitVec.ofNat 64 B.length - 1#64
                    have hk1LtQ : k.toNat - 1 < lenQN :=
                      Nat.lt_of_lt_of_le (Nat.sub_lt hkGt Nat.one_pos) hkle
                    have hsumLeA : k.toNat - 1 + B.length ≤ A.length := by
                      have := Nat.add_le_add_right (Nat.le_sub_one_of_lt hk1LtQ) B.length
                      dsimp only [lenQN] at this
                      rwa [Nat.add_sub_cancel, Nat.sub_add_cancel hgeAB] at this
                    have hidxLtA : k.toNat - 1 + B.length - 1 < A.length :=
                      Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.add_pos_right _ hBpos) Nat.one_pos)
                        hsumLeA
                    have hidxNat : idxC.toNat = k.toNat - 1 + B.length - 1 := by
                      have ha : (k - 1#64 + BitVec.ofNat 64 B.length).toNat =
                          k.toNat - 1 + B.length := by
                        rw [BitVec.toNat_add, hkSub, hBNat,
                          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hsumLeA hALt64)]
                      dsimp only [idxC]
                      rw [bv64_sub1_nat (by rw [ha]; exact Nat.add_pos_right _ hBpos), ha]
                    have hidxW : idxC.toNat < wWs4.length := by rw [hidxNat, hwLen4]; exact hidxLtA
                    have hidxZ : k.toNat - 1 + B.length - 1 < wZs4.length := hzLen4 ▸ hidxLtA
                    have hldC : loadVal m4 i64 (w + idxC * 8#64) = some (wWs4[idxC.toNat]'hidxW) :=
                      array64_load_idx hidxW (fperm% hm4)
                    have hdC : BigInt.Denotes st4 (wWs4[idxC.toNat]'hidxW)
                        (wZs4[k.toNat - 1 + B.length - 1]'hidxZ) := by
                      simpa [hidxNat] using BigIntListDenotes.getElem hdenW4
                        (k.toNat - 1 + B.length - 1) (hwLen4 ▸ hidxLtA) hidxZ
                    fsteps_straight; refine wp_ld hldC ?_; fsteps_straight
                    refine wp_join0 (fun mNext => ∃ (stN : PoolState) (wWsN qWsN : List (BitVec 64))
                      (wZsN qZsN : List Int) (rVN : BitVec 64),
                      stN.Wf ∧ st.Extends stN ∧ wWsN.length = A.length ∧ wZsN.length = A.length ∧
                      qWsN.length = lenQN ∧ qZsN.length = lenQN ∧ BigIntListDenotes stN wWsN wZsN ∧
                      BigIntListDenotes stN (qWsN.drop (k.toNat - 1)) (qZsN.drop (k.toNat - 1)) ∧
                      (∀ t, k.toNat - 1 + B.length - 1 ≤ t → t < A.length → wZsN.getD t 0 = 0) ∧
                      A = zPolyAdd (zPolyMul (zPolyShift (k.toNat - 1)
                        (qZsN.drop (k.toNat - 1))) B) (zPolyNormalise wZsN) ∧
                      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stN ⋆
                       FlintArenaAt arena ar3 ⋆ array64 w wWsN ⋆ array64 qbuf qWsN ⋆
                       cell64 remSlot rVN ⋆ MemDom ar.retired ⋆
                       FmpzPolyBinCapPre stN q a b A B alloc allocA allocB dRes dA dB ⋆ R) mNext)
                      ?_ ?_
                    · rintro _ mNext ⟨stN, wWsN, qWsN, wZsN, qZsN, rVN, hwfN, hExtN, hwLN, hzLN,
                        hqLN, hqzLN, hdenWN, hdenQN, hhiN, hrelN, hmN⟩
                      dsimp only [Blocks.get_here]; fsteps_straight
                      exact hBackK (k - 1#64) mNext
                        (by rw [hkSub]; exact Nat.sub_lt hkGt Nat.one_pos)
                        ⟨stN, wWsN, qWsN, wZsN, qZsN, rVN, hwfN, hExtN,
                         by rw [hkSub]; exact Nat.le_of_lt hk1LtQ, hwLN, hzLN, hqLN, hqzLN, hdenWN,
                         by rwa [hkSub], by rwa [hkSub], by rwa [hkSub], hmN⟩
                    · intro Jk1 hJk1
                      have hk1Plus1 : k.toNat - 1 + 1 = k.toNat := Nat.sub_add_cancel hkGt
                      have hk1AddB : k.toNat - 1 + B.length = k.toNat + B.length - 1 :=
                        (Nat.sub_add_comm hkGt).symm
                      have hk1LtQW : (k - 1#64).toNat < qWs4.length := by
                        rw [hkSub, hqLen4]; exact hk1LtQ
                      have hk1LtQZ : k.toNat - 1 < qZs4.length := hqzLen4 ▸ hk1LtQ
                      fbranch hc0 hcNz
                      · have hcZero : wZs4.getD (k.toNat - 1 + B.length - 1) 0 = 0 := by
                          rw [list_getD_lt hidxZ]; exact (BigInt.Denotes.eq_one_iff hdC).mp hc0
                        obtain ⟨hstQ, hm5⟩ := array64_store_idx (a := qbuf) (i := k - 1#64)
                          (v := 1#64) hk1LtQW (fperm% hm4)
                        obtain ⟨hhi5, hrel5⟩ := divexact_step_poly_inv (k := k.toNat - 1) (qv := 0)
                          hnormB hBne hk1LtQ hgeAB hzLen4 hzLen4 hqzLen4
                          (by rwa [hk1AddB]) (by rw [hcZero, Int.zero_mul])
                          (by rwa [hk1Plus1]) (fun t _ => by simp)
                        fsteps_straight; refine wp_st hstQ ?_; dsimp only [Arg.val]; fsteps_straight
                        exact hJk1 _ ⟨st4, wWs4, qWs4.set (k.toNat - 1) 1#64, wZs4,
                          qZs4.set (k.toNat - 1) 0, rV, hwf4, hExt4, hwLen4, hzLen4,
                          by rw [List.length_set, hqLen4], by rw [List.length_set, hqzLen4], hdenW4,
                          div_drop_set_denotes (PoolState.Extends.refl st4) hkGt (hqLen4 ▸ hkle)
                            (hqLen4.trans hqzLen4.symm) hdenQ4 (BigInt.Denotes.zero st4),
                          hhi5, hrel5, by rw [← hkSub]; exact fperm% hm5⟩
                      · fsteps_straight; refine wp_call_spec hDivOom ?_; dsimp only [vals, Arg.val]
                        refine ⟨st4, wZs4[k.toNat - 1 + B.length - 1]'hidxZ, zPolyLead B, rV, _,
                          hwf4, hdC, BigInt.Denotes.mono hExt4 hdLb,
                          by unfold optCell64; simp only [hrNe0, ↓reduceIte]; exact fperm% hm4, ?_⟩
                        dsimp only; intro qv rh st5 m5 hwf5 hExt45 hdivRes hm5
                        have hExt05 := PoolState.Extends.trans hExt4 hExt45
                        unfold optCell64 at hm5; simp only [hrNe0, ↓reduceIte] at hm5
                        fsep_apply [fmpzPolyBinCapPre_mono hExt45] at hm5
                        have hldRem := loadVal_cell64 (a := remSlot) (v := rh) (fperm% hm5)
                        refine wp_join0_same True ?_ ?_
                        · intro _ _; dsimp only [Blocks.get_here]
                          obtain ⟨hstF, hQF⟩ :=
                            hRelFail st5 wWs4 qWs4 rh m5 hwf5 hExt05 hwLen4 hqLen4 (fperm% hm5)
                          fsteps_straight; refine wp_st hstF ?_; dsimp only [Arg.val]
                          fsteps_straight; exact hQF
                        · intro Jbd hJbd; fbranch hqv0 hqvNe
                          · fsteps_straight; exact hJbd trivial
                          · fsteps_straight; refine wp_ld hldRem ?_; fbranch hrBad hrEq1
                            · fsteps_straight; exact hJbd trivial
                            · rcases hdivRes with h0 | ⟨_, hqvDen, hdr⟩; · exact absurd h0 hqvNe
                              have hrDen := (hdr hrNe0).2
                              have hrem0 := (BigInt.Denotes.eq_one_iff hrDen).mp hrEq1
                              let qvZ := (wZs4[k.toNat - 1 + B.length - 1]'hidxZ).ediv (zPolyLead B)
                              have hdivExact : wZs4.getD (k.toNat - 1 + B.length - 1) 0 =
                                  qvZ * zPolyLead B := by
                                rw [list_getD_lt hidxZ, Int.mul_comm]
                                exact (int_mul_comm_ediv_cancel hrem0).symm
                              obtain ⟨hstQ, hm6⟩ := array64_store_idx (a := qbuf) (i := k - 1#64)
                                (v := qv) hk1LtQW (fperm% hm5)
                              let qWs5 := qWs4.set (k.toNat - 1) qv
                              let qZs5 := qZs4.set (k.toNat - 1) qvZ
                              fsteps_straight; refine wp_st hstQ ?_; dsimp only [Arg.val]
                              fsteps_straight
                              refine divexact_inner_j_wp hMulOom hSubOom
                                (R := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                                  FlintArenaAt arena ar3 ⋆ array64 qbuf qWs5 ⋆ cell64 remSlot rh ⋆
                                  MemDom ar.retired ⋆ R)
                                hwf5 (by rw [hkSub]; exact hsumLeA) hALt58 hwLen4 hzLen4
                                (BigIntListDenotes.mono hExt45 hdenW4) hqvDen
                                (by dsimp only [qWs5]; rw [← hkSub]; exact fperm% hm6)
                                (fun stF wWsF mF hwfF hExt5F hlF hmF =>
                                  hRelFail stF wWsF qWs5 rh mF hwfF
                                    (PoolState.Extends.trans hExt05 hExt5F) hlF
                                    (by dsimp only [qWs5]; rw [List.length_set, hqLen4])
                                    (fperm% hmF)) ?_
                              intro st6 wWs6 wZs6 m6 hwf6 hExt56 hwLen6 hzLen6 hdenW6 hinv6 hm6
                              rw [hkSub] at hinv6
                              obtain ⟨hhi6, hrel6⟩ := divexact_step_poly_inv (k := k.toNat - 1)
                                (qv := qvZ) hnormB hBne hk1LtQ hgeAB hzLen4 hzLen6 hqzLen4
                                (by rwa [hk1AddB]) hdivExact (by rwa [hk1Plus1]) hinv6
                              fsteps_straight
                              exact hJk1 m6 ⟨st6, wWs6, qWs5, wZs6, qZs5, rh, hwf6,
                                PoolState.Extends.trans hExt05 hExt56, hwLen6, hzLen6,
                                by dsimp only [qWs5]; rw [List.length_set, hqLen4],
                                by dsimp only [qZs5]; rw [List.length_set, hqzLen4], hdenW6,
                                div_drop_set_denotes (PoolState.Extends.trans hExt45 hExt56)
                                  hkGt (hqLen4 ▸ hkle) (hqLen4.trans hqzLen4.symm) hdenQ4
                                  (BigInt.Denotes.mono hExt56 hqvDen),
                                hhi6, hrel6, fperm% hm6⟩
                  · have hk0N : k.toNat = 0 := Nat.eq_zero_of_le_zero hk0
                    simp only [hk0N, List.drop_zero] at hdenQ4 hrel4
                    rw [show zPolyShift 0 qZs4 = qZs4 from rfl] at hrel4
                    rw [hk0N, Nat.zero_add] at hhi4
                    fsteps_straight
                    refine wp_loop_vars1 (fun i => (B.length - 1) - i.toNat)
                      (fun i m5 => m4 = m5 ∧ i.toNat ≤ B.length - 1 ∧
                        ∀ t, t < i.toNat → wZs4.getD t 0 = 0) ?_ ?_
                    · rintro _ i m5 hBackZ ⟨rfl, hile5, hloZ⟩; dsimp only [Blocks.get_here]
                      have hiLtB : i.toNat < B.length :=
                        Nat.lt_of_le_of_lt hile5 (Nat.sub_lt hBpos Nat.one_pos)
                      have hi1Nat := bv64_add1_nat (x := i) (n := B.length) hiLtB hBLt64
                      fbranch hilt5 hige5
                      · rw [hi1Nat, hBNat] at hilt5
                        have hiLtA : i.toNat < A.length := Nat.lt_of_lt_of_le hiLtB hgeAB
                        have hiLtW : i.toNat < wWs4.length := hwLen4.symm ▸ hiLtA
                        have hiLtZ : i.toNat < wZs4.length := hzLen4.symm ▸ hiLtA
                        have hldWi := array64_load_idx hiLtW (fperm% hm4)
                        have hdWi := BigIntListDenotes.getElem hdenW4 i.toNat hiLtW hiLtZ
                        fsteps_straight; refine wp_ld hldWi ?_
                        fbranch hnzW hzW
                        · obtain ⟨hstF, hQF⟩ :=
                            hRelFail st4 wWs4 qWs4 rV m4 hwf4 hExt4 hwLen4 hqLen4 (fperm% hm4)
                          fsteps_straight; refine wp_st hstF ?_; dsimp only [Arg.val]
                          fsteps_straight; exact hQF
                        · have hzI := (BigInt.Denotes.eq_one_iff hdWi).mp hzW
                          have hiLeB1 : i.toNat + 1 ≤ B.length - 1 := Nat.le_sub_one_of_lt hilt5
                          fsteps_straight
                          refine hBackZ (i + 1#64) m4
                            (hi1Nat ▸ Nat.sub_lt_sub_left (Nat.lt_of_succ_le hiLeB1)
                              (Nat.lt_succ_self _))
                            ⟨rfl, hi1Nat ▸ hiLeB1, fun t ht => ?_⟩
                          rw [hi1Nat] at ht
                          by_cases hte : t = i.toNat
                          · subst hte; rw [list_getD_lt hiLtZ]; exact hzI
                          · exact hloZ t (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ht) hte)
                      · rw [hi1Nat, hBNat] at hige5
                        have hiEqB1 : i.toNat = B.length - 1 :=
                          Nat.le_antisymm hile5 (Nat.sub_le_of_le_add hige5)
                        have hWAll0 : zPolyNormalise wZs4 = [] := by
                          apply zPolyNormalise_eq_take (Nat.zero_le _) _ (Or.inl rfl)
                          intro t _ ht; rw [hzLen4] at ht
                          by_cases h1 : t < B.length - 1
                          · exact hloZ t (hiEqB1.symm ▸ h1)
                          · exact hhi4 t (Nat.not_lt.mp h1) ht
                        rw [hWAll0, zPolyAdd_zero, ← zPolyMul_normalise_left,
                          (zPolyIsNormal_mulI _ _).symm] at hrel4
                        fsteps_straight
                        refine poly_trim_loop_wp
                          (by rw [hlenQNat, hqLen4]; exact Nat.le_refl _)
                          (hqLen4.trans hqzLen4.symm) hdenQ4
                          (fun _ h1 h2 => by
                            rw [hlenQNat] at h1; rw [hqzLen4] at h2
                            exact absurd h1 (Nat.not_le_of_gt h2))
                          (fperm% hm4) ?_
                        intro ql hqlLe hqlZ hdone; rw [hlenQNat] at hqlLe
                        have hqlLeZ : ql.toNat ≤ qZs4.length := hqzLen4.symm ▸ hqlLe
                        let Qp := zPolyNormalise qZs4
                        have hQpEq : Qp = qZs4.take ql.toNat :=
                          zPolyNormalise_eq_take hqlLeZ hqlZ hdone
                        have hQpLen : Qp.length = ql.toNat := by
                          rw [hQpEq, List.length_take_of_le hqlLeZ]
                        fsep_apply [fmpzPolyBinCapPre_to_res] at hm4
                        refine poly_copy_or_steal_wp (srcWs := qWs4) (by rw [hqLen4]; exact hqlLe)
                          (fperm% hm4) ?_ ?_
                        · intro cR nR wsC mc hfitAl hlenC hltR htkC hdRes hmc
                          obtain ⟨hstLen, hstTop, hpostC⟩ := divexact_copy3_finish_m (ar := ar)
                            (ar3 := ar3) (mc := mc) hwf3 hbuf3 hcap3 htop3 hwLen4 hqLen4 hA8Le
                            hlenQ8Le hlenC hltR hfitAl hQpLen (zPolyIsNormal_normalise qZs4) htkC
                            (by rw [hQpEq]; exact BigIntListDenotes.take ql.toNat hdenQ4) hdRes
                            hcovAll (fperm% hmc)
                          exact ⟨hstLen, hstTop, (hQ 1#64 st4 ar alloc dRes _ (Or.inr rfl) hwf4
                            hExt4 harWf (ArenaState.Extends.refl ar)
                            (ArenaState.Conserves.refl ar dRes)
                            (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl Qp hBne hrel4.symm hpostC⟩
                        · intro cR nR wsR hltAlN hlenR hltR hdRes hflatR
                          obtain ⟨hst1, hst2, hst3, har'Wf, har'Ext, har'Cons, hpostS⟩ :=
                            divexact_steal3_finish_m (ar := ar) (ar3 := ar3) (m4 := m4) hwf3 hbuf3
                              hcap3 htop3 hretEmpty hwLen4 hqLen4 hlenR hltR hALt58 hlenQLt58
                              hqlLe hQpLen (zPolyIsNormal_normalise qZs4)
                              (by rw [hQpEq]; exact BigIntListDenotes.take ql.toNat hdenQ4) hdRes
                              hcovAll (fperm% hflatR)
                          exact ⟨hst1, hst2, hst3, (hQ 1#64 st4 _ lenQN _ _ (Or.inr rfl) hwf4 hExt4
                            har'Wf har'Ext har'Cons (fun h => by
                              simp only [hAne, ↓reduceIte] at h
                              exact absurd (Nat.le_trans hqlLe h)
                                (Nat.not_le_of_gt hltAlN))).1 rfl Qp hBne
                            hrel4.symm hpostS⟩
                    · intro Jz hJz; fsteps_straight
                      exact hJz 0#64 m4 ⟨rfl, Nat.zero_le _,
                        fun _ h => absurd h (Nat.not_lt_zero _)⟩
                · intro Jk hJk; fsteps_straight
                  refine hJk (BitVec.ofNat 64 lenQN) ml
                    ⟨st, wWs, qInit, A, List.replicate lenQN 0, remInit, hwf,
                     PoolState.Extends.refl st, by rw [hlenQNat]; exact Nat.le_refl _,
                     hwLen, rfl, hqInitLen, by simp, hdenW,
                     by rw [hlenQNat, List.drop_of_length_le (Nat.le_of_eq hqInitLen),
                          List.drop_of_length_le (by simp)]; trivial,
                     fun t h1 h2 => by
                       rw [hlenQNat] at h1
                       have hAlen : A.length ≤ t := by
                         dsimp only [lenQN] at h1
                         rwa [Nat.add_right_comm, Nat.sub_add_cancel hgeAB,
                           Nat.add_sub_cancel] at h1
                       exact absurd hAlen (Nat.not_le_of_gt h2),
                     ?_, fperm% hml⟩
                  rw [hlenQNat, List.drop_of_length_le (by simp), ← zPolyMul_normalise_left,
                    zPolyShift_nil_norm, zPolyZero_mul, zPolyZero_add, hnormA.symm, hnormA.symm]

theorem fmpz_poly_divexact_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hSubOom : Γ.Has "bi_sub" biSubOomSpec) :
    ∀ xs m Q X, fmpzPolyDivexactSpec xs m Q X →
      Func.wp Γ fmpz_poly_divexact.body xs m Q X := by
  rintro ⟨ctx, q, a, b, ⟨⟩⟩ m Q X ⟨st, ar, A, B, alloc, dRes, R, hwf, harWf, hm, hQ⟩
  obtain ⟨pool, arena, hptrs⟩ := flintPolyCtxAt_to_ptrs (fperm% hm)
  obtain ⟨allocA, allocB, dA, dB, hcap⟩ := fmpzPolyBinCapPre_of_binPre (fperm% hptrs)
  refine fmpz_poly_divexact_cap_wp Γ hAlloc hDivOom hMulOom hSubOom (ctx, q, a, b, ()) m Q X
    ⟨pool, arena, st, ar, A, B, alloc, allocA, allocB, dRes, dA, dB, R, hwf, harWf,
      fperm% hcap, ?_⟩
  dsimp only; intro rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hExtAr hCons hNoRe
  constructor
  · intro h1 Qp hBne hmul hm'
    unfold FmpzPolyBinCapPost at hm'
    fsep_apply [flintPolyCtxPtrs_to_at, fmpzPolyBinCapRest_to_binRest] at hm'
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hExtAr hCons hNoRe).1 h1 Qp hBne hmul
      (fperm% [FmpzPolyBinPost] hm')
  · intro h0 hm'
    unfold FmpzPolyBinCapFail at hm'
    fsep_apply [flintPolyCtxPtrs_to_at, fmpzPolyBinCapRest_to_binRest] at hm'
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hExtAr hCons hNoRe).2 h0
      (fperm% [FmpzPolyBinFail] hm')

theorem fmpz_poly_divexact_full_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hSubOom : Γ.Has "bi_sub" biSubOomSpec) :
    ∀ xs m Q X, fmpzPolyDivexactFullSpec xs m Q X →
      Func.wp Γ fmpz_poly_divexact.body xs m Q X :=
  Spec.impl_or (fmpz_poly_divexact_wp Γ hAlloc hDivOom hMulOom hSubOom)
    (fmpz_poly_divexact_cap_wp Γ hAlloc hDivOom hMulOom hSubOom)

end

end LeanQbe.T.Examples.Flint.Proofs
