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
import Init.Omega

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

set_option maxHeartbeats 800000 in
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
  have ⟨hRdA0, hRdB0⟩ := fmpzPolyBinCapPre_reads (by framecalc using hm :
    (FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆ _) m)
  rcases hRdA0 with ⟨_, _, _, hnormA, _, hAle0, hltA0, _, _, hldLA0, _, _⟩
  rcases hRdB0 with ⟨_, _, _, hnormB, _, hBle0, hltB0, _, _, hldLB0, _, _⟩
  have hANat : (BitVec.ofNat 64 A.length).toNat = A.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hBNat : (BitVec.ofNat 64 B.length).toNat = B.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpz_poly_pseudo_rem, fmpz_poly_pseudo_rem_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 B.length, hldLB0, ?_⟩
  fbranch hB0 hBnz
  · exact (hQ 0#64 st ar alloc dRes m (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
      (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl (binCap_fail_m hm)
  · have hBne : B ≠ [] := fun h => hBnz (by rw [h]; rfl)
    have hBpos : 1 ≤ B.length := by cases B with | nil => exact absurd rfl hBne | cons _ _ => simp
    refine ⟨BitVec.ofNat 64 A.length, hldLA0, ?_⟩; fbranch hltAB hgeAB
    · rw [hANat, hBNat] at hltAB
      obtain ⟨hneqAB, habEq⟩ := binCap_ab_ne_of_len_lt hltAB (by framecalc using hm :
        (FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆ _) m)
      obtain ⟨hldAr, hUpre⟩ := binCap_lt_set_unpack hltAB hm
      have hminEq : min A.length (B.length - 1) = A.length := by omega
      have hspecA : zPolyPseudoRemSpec A A B := by
        have hAeq : zPolyNormalise A = A := hnormA.symm
        refine ⟨by rwa [← hnormB], hnormA, Or.inr (by rwa [← hnormB]), ⟨[], ?_⟩⟩
        rw [hAeq, ← hnormB]; simp only [hltAB, ↓reduceIte, polyIntPow, zPolyScale_one, hAeq]
        rw [zPolyZero_mul, zPolyZero_add, hAeq]
      refine ⟨arena, hldAr, ?_⟩; refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ar, A, alloc, allocA, dRes, dA, _, hwf, harWf, hUpre, ?_⟩
      dsimp only; intro rc ar1 alloc1 dRes1 m1 hrc har1 hExt1 hCons1 hNoRe; constructor
      · intro h1 hm1; wp_unfold
        exact (hQ rc st ar1 alloc1 dRes1 m1 hrc hwf (PoolState.Extends.refl st) har1 hExt1 hCons1
          (by rw [hminEq]; exact hNoRe)).1 h1 A hspecA
          (binCap_lt_set_repack_post hltAB hneqAB habEq hm1)
      · intro h0 hm1; wp_unfold
        exact (hQ rc st ar1 alloc1 dRes1 m1 hrc hwf (PoolState.Extends.refl st) har1 hExt1 hCons1
          (by rw [hminEq]; exact hNoRe)).2 h0 (binCap_lt_set_repack_fail hneqAB habEq hm1)
    · rw [hANat, hBNat] at hgeAB
      obtain ⟨hldAr, hldPool, hldTop, hmFrm⟩ := binCap_ctx_enter hm
      have halEq : (((if (BitVec.ofNat 64 A.length * 8#64).toNat = 0 then 8
          else (BitVec.ofNat 64 A.length * 8#64).toNat) + 7) / 8) * 8 = 8 * A.length := by
        have hb : (BitVec.ofNat 64 A.length * 8#64).toNat = 8 * A.length := by
          rw [BitVec.toNat_mul, hANat, show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        rw [hb]; split <;> omega
      refine ⟨arena, hldAr, pool, hldPool, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar.clearRetired, _, ArenaState.Wf.clearRetired harWf, hmFrm, ?_⟩
      dsimp only; intro w m1 hAllocRes; fbranch hw0 hwNz
      · rcases hAllocRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
        · exact (hQ 0#64 st ar alloc dRes m1 (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
            (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
            (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl (prem_alloc_fail_m hm1)
        · exact absurd hw0 hne
      · rcases hAllocRes with ⟨h0, _⟩ | ⟨hwEq, _, halLe, hwfF, _, hm1⟩
        · exact absurd h0 hwNz
        rw [show (8 : BitVec 64) = 8#64 from rfl, halEq] at halLe hwfF hm1
        obtain ⟨wInit, hwInitLen, hm1Arr⟩ := region_to_array64_sep (n := A.length) (by omega)
          (by framecalc using hm1 : (region w (8 * A.length) ⋆ _) m1)
        let arF := ar.clearRetired.bump (8 * A.length)
        have hArDom : ∀ k, inRange w (8 * A.length) k ∨ arF.retired k ↔
            inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k := fun k => by
          dsimp only [arF, ArenaState.bump, ArenaState.clearRetired] at hwEq ⊢
          rw [hwEq, Nat.add_sub_cancel_left]; simp
        let Pf : PoolState → Mem 64 → Prop := fun s =>
          cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena arF ⋆
          MemDom ar.retired ⋆ FmpzPolyBinCapPre s r a b A B alloc allocA allocB dRes dA dB ⋆ R
        have hPfMono : ∀ {s1 s2 m'}, s1.Extends s2 → Pf s1 m' → Pf s2 m' := by
          intro s1 s2 m' hE h; dsimp only [Pf] at h ⊢
          have h' := sep_mono (P' := FmpzPolyBinCapPre s2 r a b A B alloc allocA allocB dRes dA dB)
            (fun _ => fmpzPolyBinCapPre_mono hE)
            (by framecalc using h : (FmpzPolyBinCapPre s1 r a b A B alloc allocA allocB
              dRes dA dB ⋆ _) m')
          framecalc using h'
        have hRelFail : ∀ (stF : PoolState) (wWs : List (BitVec 64)) (mF : Mem 64),
            stF.Wf → st.Extends stF → wWs.length = A.length →
            (BiPool.At pool stF ⋆ array64 w wWs ⋆ Pf stF) mF →
            storeOk mF i64 (arena + 8#64) ∧
            Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
          intro stF wWs mF hwfF' hExtF' hlenF hmF
          obtain ⟨hstTop, hpostF⟩ := prem_release_fail_m (ar := ar) (arF := arF) (mF := mF) hwfF
            rfl rfl (by dsimp [arF, ArenaState.bump, ArenaState.clearRetired]; omega) hlenF
            (by omega) hArDom (by dsimp only [Pf] at hmF; framecalc using hmF : (_ ⋆ R) mF)
          exact ⟨hstTop, (hQ 0#64 stF ar alloc dRes _ (Or.inl rfl) hwfF' hExtF' harWf
            (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
            (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl hpostF⟩
        refine poly_copy_a_to_w_wp (m1 := m1) (by omega) hwInitLen
          (by framecalc using hm1Arr : (array64 w wInit ⋆
            FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆ _) m1) ?_
        intro i0 wWs ml _ hwLen hdenW hml
        obtain ⟨cB, lb, hldCB, hldLb, hdLb⟩ := binCap_read_lead_b hnormB hBne (by omega)
          (by framecalc using hml :
            (FmpzPolyBinCapPre st r a b A B alloc allocA allocB dRes dA dB ⋆ _) ml)
        let totN := A.length - B.length + 1
        have htotNat : (BitVec.ofNat 64 A.length - BitVec.ofNat 64 B.length + 1#64).toNat =
            totN := by
          have hs : (BitVec.ofNat 64 A.length - BitVec.ofNat 64 B.length).toNat =
              A.length - B.length := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hANat, hBNat]; exact hgeAB),
              hANat, hBNat]
          rw [BitVec.toNat_add, hs, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        refine ⟨cB, hldCB, lb, hldLb, ?_⟩; wp_unfold
        -- Main reduction loop `while (cur >= lenB)`
        refine wp_loop_vars3 (t1 := i64) (t2 := i64) (t3 := i64) (fun _ _ cur => cur.toNat)
          (fun _ steps cur m2 =>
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
          · rw [hBNat] at hcurGe
            have hcur1 := bv64_sub1_nat (x := cur) (by omega)
            have hldC : loadVal m2 i64 (w + (cur - 1#64) * 8#64) =
                some (wWs2[(cur - 1#64).toNat]'(by omega)) :=
              array64_load_idx (by omega) (by framecalc using hm2)
            have hdC : BigInt.Denotes st2 (wWs2[(cur - 1#64).toNat]'(by omega))
                (wZs2.getD (cur.toNat - 1) 0) := by
              rw [list_getD_lt (by omega)]
              simpa [hcur1] using BigIntListDenotes.getElem hden2 (cur - 1#64).toNat
                (by omega) (by omega)
            refine ⟨wWs2[(cur - 1#64).toNat]'(by omega), hldC, ?_⟩
            refine wp_join_vars2 (t1 := i64) (t2 := i64) (fun _ steps3 m3 =>
              ∃ (st3 : PoolState) (wWs3 : List (BitVec 64)) (wZs3 : List Int) (Q3 : FmpzPoly),
                st3.Wf ∧ st.Extends st3 ∧ steps3.toNat ≤ A.length - (cur.toNat - 1) ∧
                wWs3.length = A.length ∧ wZs3.length = A.length ∧ BigIntListDenotes st3 wWs3 wZs3 ∧
                (∀ k, cur.toNat - 1 ≤ k → k < A.length → wZs3.getD k 0 = 0) ∧
                zPolyScale (polyIntPow (zPolyLead B) steps3.toNat) A =
                  zPolyAdd (zPolyMul Q3 B) (zPolyNormalise wZs3) ∧
                (BiPool.At pool st3 ⋆ array64 w wWs3 ⋆ Pf st3) m3) ?_ ?_
            · rintro _ i3 steps3 m3 ⟨st3, wWs3, wZs3, Q3, hwf3, hExt3, hstLe3, hwLen3, hzLen3,
                hden3, hhi3, hrel3, hm3⟩; dsimp only [Blocks.get_here]; wp_unfold
              exact hBack2 i3 steps3 (cur - 1#64) m3 (by omega) ⟨st3, wWs3, wZs3, Q3, hwf3, hExt3,
                by omega, by omega, by rwa [hcur1], hwLen3, hzLen3, hden3, by rwa [hcur1],
                hrel3, hm3⟩
            · intro Jc hJc; fbranch hcNz hc0
              · have hshNat : (cur - BitVec.ofNat 64 B.length).toNat = cur.toNat - B.length := by
                  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hBNat]; exact hcurGe), hBNat]
                refine poly_scale_buf_loop_wp (P := Pf) hMulOom hwf2
                  (by dsimp only [Arg.val, lift2]; rw [hshNat]; omega) (by omega)
                  hden2 (BigInt.Denotes.mono hExt2 hdLb) hPfMono hm2
                  (fun stF wWsF mF hwfF' hExt2F hlF hmF =>
                    hRelFail stF wWsF mF hwfF' (PoolState.Extends.trans hExt2 hExt2F) (by omega)
                      hmF) ?_
                intro iS st3 wWs3 wZs3 m3 hiS hwf3 hExt23 hwLen3 hzLen3 hden3 hinv3 hm3
                simp only [Arg.val, lift2, hshNat] at hiS hinv3
                have hExt3 := PoolState.Extends.trans hExt2 hExt23
                -- Inner loop 2: `i + 1 < cur`
                refine wp_loop_vars1 (fun i => (cur.toNat - 1) - i.toNat)
                  (fun i m4 => ∃ (st4 : PoolState) (wWs4 : List (BitVec 64)) (wZs4 : List Int),
                    st4.Wf ∧ st.Extends st4 ∧ st2.Extends st4 ∧ cur.toNat - B.length ≤ i.toNat ∧
                    i.toNat ≤ cur.toNat - 1 ∧ wWs4.length = A.length ∧ wZs4.length = A.length ∧
                    BigIntListDenotes st4 wWs4 wZs4 ∧
                    (∀ k, k < A.length → wZs4.getD k 0 =
                      if k < cur.toNat - B.length then wZs2.getD k 0 * zPolyLead B
                      else if k < i.toNat then
                        wZs2.getD k 0 * zPolyLead B - wZs2.getD (cur.toNat - 1) 0 *
                          B.getD (k - (cur.toNat - B.length)) 0
                      else wZs2.getD k 0) ∧
                    (BiPool.At pool st4 ⋆ array64 w wWs4 ⋆ Pf st4) m4) ?_ ?_
                · rintro _ i m4 hBack4 ⟨st4, wWs4, wZs4, hwf4, hExt4, hExt24, hgeSh, hleC1, hwLen4,
                    hzLen4, hden4, hinv4, hm4⟩; dsimp only [Blocks.get_here]
                  have hi1Nat := bv64_add1_nat (x := i) (n := A.length) (by omega) (by omega)
                  fbranch hilt4 hige4
                  · rw [show (1 : BitVec 64) = 1#64 from rfl, hi1Nat] at hilt4
                    have hldWi : loadVal m4 i64 (w + i * 8#64) =
                        some (wWs4[i.toNat]'(by omega)) :=
                      array64_load_idx (by omega) (by framecalc using hm4)
                    have hdWi : BigInt.Denotes st4 (wWs4[i.toNat]'(by omega))
                        (wZs2.getD i.toNat 0) := by
                      have h1 := BigIntListDenotes.getElem hden4 i.toNat (by omega) (by omega)
                      have h2 := hinv4 i.toNat (by omega); rw [list_getD_lt (by omega)] at h2
                      simp only [show ¬ i.toNat < cur.toNat - B.length by omega,
                        Nat.lt_irrefl, ↓reduceIte] at h2; rwa [← h2]
                    refine wp_join_vars1 (t1 := i64) (fun t1 m5 =>
                      ∃ st5 : PoolState, st5.Wf ∧ st.Extends st5 ∧ st4.Extends st5 ∧
                        (t1 = 0#64 ∨ BigInt.Denotes st5 t1 (wZs2.getD i.toNat 0 * zPolyLead B)) ∧
                        (BiPool.At pool st5 ⋆ array64 w wWs4 ⋆ Pf st5) m5) ?_ ?_
                    · rintro _ t1 m5 ⟨st5, hwf5, hExt5, hExt45, ht1Res, hm5⟩
                      dsimp only [Blocks.get_here]
                      fbranch ht10 ht1Nz
                      · exact hRelFail st5 wWs4 m5 hwf5 hExt5 hwLen4 hm5
                      · have ht1Den : BigInt.Denotes st5 t1 (wZs2.getD i.toNat 0 * zPolyLead B) :=
                          by rcases ht1Res with h0 | hd
                             · exact absurd h0 ht1Nz
                             · exact hd
                        have hishNat : (i - (cur - BitVec.ofNat 64 B.length)).toNat =
                            i.toNat - (cur.toNat - B.length) := by
                          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hshNat]; exact hgeSh),
                            hshNat]
                        obtain ⟨cB5, vB5, hldCB5, hldBi, hdBi0⟩ := binCap_read_b
                          (j := i - (cur - BitVec.ofNat 64 B.length)) (by rw [hishNat]; omega)
                          (by dsimp only [Pf] at hm5; framecalc using hm5 :
                            (FmpzPolyBinCapPre st5 r a b A B alloc allocA allocB dRes dA dB ⋆ _) m5)
                        have hdBi : BigInt.Denotes st5 vB5
                            (B.getD (i.toNat - (cur.toNat - B.length)) 0) := by
                          rw [list_getD_lt (by omega)]; simpa [hishNat] using hdBi0
                        refine ⟨cB5, hldCB5, vB5, hldBi, ?_⟩
                        refine wp_join_vars1 (t1 := i64) (fun t2 m6 =>
                          ∃ st6 : PoolState, st6.Wf ∧ st.Extends st6 ∧ st5.Extends st6 ∧
                            (t2 = 0#64 ∨ BigInt.Denotes st6 t2 (wZs2.getD (cur.toNat - 1) 0 *
                              B.getD (i.toNat - (cur.toNat - B.length)) 0)) ∧
                            (BiPool.At pool st6 ⋆ array64 w wWs4 ⋆ Pf st6) m6) ?_ ?_
                        · rintro _ t2 m6 ⟨st6, hwf6, hExt6, hExt56, ht2Res, hm6⟩
                          dsimp only [Blocks.get_here]
                          fbranch ht20 ht2Nz
                          · exact hRelFail st6 wWs4 m6 hwf6 hExt6 hwLen4 hm6
                          · have ht2Den : BigInt.Denotes st6 t2 (wZs2.getD (cur.toNat - 1) 0 *
                                B.getD (i.toNat - (cur.toNat - B.length)) 0) := by
                              rcases ht2Res with h0 | hd
                              · exact absurd h0 ht2Nz
                              · exact hd
                            refine wp_call_spec hSubOom ?_; dsimp only [vals, Arg.val]
                            refine ⟨st6, wZs2.getD i.toNat 0 * zPolyLead B,
                              wZs2.getD (cur.toNat - 1) 0 *
                                B.getD (i.toNat - (cur.toNat - B.length)) 0,
                              array64 w wWs4 ⋆ Pf st6, hwf6, BigInt.Denotes.mono hExt56 ht1Den,
                              ht2Den, by framecalc using hm6, ?_⟩
                            dsimp only; intro diff st7 m7 hwf7 hExt67 hdRes7 hm7
                            have hExt07 := PoolState.Extends.trans hExt6 hExt67
                            have hm7' := sep_mono (P' := Pf st7) (fun _ => hPfMono hExt67)
                              (by framecalc using hm7 : (Pf st6 ⋆ _) m7)
                            fbranch hd0 hdNz
                            · exact hRelFail st7 wWs4 m7 hwf7 hExt07 hwLen4
                                (by framecalc using hm7')
                            · have hdiffDen : BigInt.Denotes st7 diff
                                  (wZs2.getD i.toNat 0 * zPolyLead B - wZs2.getD (cur.toNat - 1) 0 *
                                    B.getD (i.toNat - (cur.toNat - B.length)) 0) := by
                                rcases hdRes7 with h0 | hd
                                · exact absurd h0 hdNz
                                · exact hd
                              obtain ⟨hstOk, hm8⟩ := array64_store_idx (i := i) (v := diff)
                                (by omega) (by framecalc using hm7' :
                                  (array64 w wWs4 ⋆ (BiPool.At pool st7 ⋆ Pf st7)) m7)
                              have hExt47 := PoolState.Extends.trans hExt45
                                (PoolState.Extends.trans hExt56 hExt67)
                              refine ⟨hstOk, ?_⟩; dsimp only [Arg.val, lift2]
                              exact hBack4 (i + 1#64) _ (by omega) ⟨st7, wWs4.set i.toNat diff,
                                wZs4.set i.toNat (wZs2.getD i.toNat 0 * zPolyLead B -
                                  wZs2.getD (cur.toNat - 1) 0 *
                                    B.getD (i.toNat - (cur.toNat - B.length)) 0),
                                hwf7, hExt07, PoolState.Extends.trans hExt24 hExt47, by omega,
                                by omega, by simp [hwLen4], by simp [hzLen4],
                                div_set_denotes hExt47 (by omega) hden4 hdiffDen,
                                by rw [hi1Nat]; exact prem_loop2_set_inv hgeSh hzLen4 hinv4,
                                by framecalc using hm8⟩
                        · intro Jt2 hJt2; fbranch hbi0 hbiNz
                          · have hB0 : B.getD (i.toNat - (cur.toNat - B.length)) 0 = 0 :=
                              (BigInt.Denotes.eq_one_iff hdBi).mp hbi0
                            exact hJt2 1#64 m5 ⟨st5, hwf5, hExt5, PoolState.Extends.refl st5,
                              Or.inr (by rw [hB0, Int.mul_zero]; exact BigInt.Denotes.zero st5),
                              hm5⟩
                          · refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
                            refine ⟨st5, wZs2.getD (cur.toNat - 1) 0,
                              B.getD (i.toNat - (cur.toNat - B.length)) 0, array64 w wWs4 ⋆ Pf st5,
                              hwf5, BigInt.Denotes.mono (PoolState.Extends.trans hExt24 hExt45) hdC,
                              hdBi, by framecalc using hm5, ?_⟩
                            dsimp only; intro t2 st6 m6 hwf6 hExt56 ht2Res hm6
                            have hm6' := sep_mono (P' := Pf st6) (fun _ => hPfMono hExt56)
                              (by framecalc using hm6 : (Pf st5 ⋆ _) m6)
                            exact hJt2 t2 m6 ⟨st6, hwf6, PoolState.Extends.trans hExt5 hExt56,
                              hExt56, ht2Res, by framecalc using hm6'⟩
                    · intro Jt1 hJt1; wp_unfold; refine ⟨wWs4[i.toNat]'(by omega), hldWi, ?_⟩
                      fbranch hwi0 hwiNz
                      · have hw0z : wZs2.getD i.toNat 0 = 0 :=
                          (BigInt.Denotes.eq_one_iff hdWi).mp hwi0
                        exact hJt1 1#64 m4 ⟨st4, hwf4, hExt4, PoolState.Extends.refl st4,
                          Or.inr (by rw [hw0z, Int.zero_mul]; exact BigInt.Denotes.zero st4), hm4⟩
                      · refine ⟨wWs4[i.toNat]'(by omega), hldWi, ?_⟩
                        refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
                        refine ⟨st4, wZs2.getD i.toNat 0, zPolyLead B, array64 w wWs4 ⋆ Pf st4,
                          hwf4, hdWi, BigInt.Denotes.mono hExt4 hdLb, by framecalc using hm4, ?_⟩
                        dsimp only; intro t1 st5 m5 hwf5 hExt45 ht1Res hm5
                        have hm5' := sep_mono (P' := Pf st5) (fun _ => hPfMono hExt45)
                          (by framecalc using hm5 : (Pf st4 ⋆ _) m5)
                        exact hJt1 t1 m5 ⟨st5, hwf5, PoolState.Extends.trans hExt4 hExt45,
                          hExt45, ht1Res, by framecalc using hm5'⟩
                  · rw [show (1 : BitVec 64) = 1#64 from rfl, hi1Nat] at hige4
                    have hiC1 : i.toNat = cur.toNat - 1 := by omega
                    rw [hiC1] at hinv4
                    obtain ⟨hstZ, hm5⟩ := array64_store_idx (i := cur - 1#64) (v := 1#64)
                      (by rw [hcur1]; omega)
                      (by framecalc using hm4 : (array64 w wWs4 ⋆ (BiPool.At pool st4 ⋆ Pf st4)) m4)
                    have hnew5 := prem_step_end_inv hBpos hcurGe hzLen4 hhi2 hinv4
                    obtain ⟨Q3, hrel3⟩ := pseudoRem_step_poly_inv hnormB hBne hcurGe hzLen2
                      (by simp [hzLen4]) hcurHi hhi2 hrel2 hnew5
                    have hst1 := bv64_add1_nat (x := steps) (n := A.length) (by omega) (by omega)
                    refine ⟨hstZ, ?_⟩; dsimp only [Arg.val, lift2]
                    exact hJc i (steps + 1#64) _ ⟨st4, wWs4.set (cur.toNat - 1) 1#64,
                      wZs4.set (cur.toNat - 1) 0, Q3, hwf4, hExt4, by omega, by simp [hwLen4],
                      by simp [hzLen4], div_set_denotes (PoolState.Extends.refl st4) (by omega)
                        hden4 (BigInt.Denotes.zero st4),
                      fun k hk1 hk2 => by
                        rw [hnew5 k hk2]
                        simp [show ¬ k < cur.toNat - B.length by omega,
                          show ¬ k + 1 < cur.toNat by omega],
                      by rw [hst1]; exact hrel3, by rw [← hcur1]; framecalc using hm5⟩
                · intro J4 hJ4; wp_unfold
                  exact hJ4 iS m3 ⟨st3, wWs3, wZs3, hwf3, hExt3, hExt23, by omega, by omega,
                    by omega, by omega, hden3,
                    fun k hk => by rw [hinv3 k (by omega), hiS]; split <;> simp, hm3⟩
              · have hcZero : wZs2.getD (cur.toNat - 1) 0 = 0 :=
                  (BigInt.Denotes.eq_one_iff hdC).mp hc0
                exact hJc _ steps m2 ⟨st2, wWs2, wZs2, Q2, hwf2, hExt2, by omega, hwLen2, hzLen2,
                  hden2, fun k hk1 hk2 => if h : k = cur.toNat - 1 then h ▸ hcZero
                    else hhi2 k (by omega) hk2, hrel2, hm2⟩
          · rw [hBNat] at hcurLt; have hcurEnd : cur.toNat = B.length - 1 := by omega
            rw [hcurEnd] at hhi2 hstLe; wp_unfold
            have hlastB : (BitVec.ofNat 64 B.length - 1#64).toNat = B.length - 1 := by
              rw [bv64_sub1_nat (by omega), hBNat]
            -- Trim `rlen` via shared `poly_trim_loop_wp`
            refine poly_trim_loop_wp (by rw [show (1 : BitVec 64) = 1#64 from rfl, hlastB]; omega)
              (by omega) hden2
              (by rw [show (1 : BitVec 64) = 1#64 from rfl, hlastB, hzLen2]; exact hhi2)
              (by framecalc using hm2) ?_
            intro rl hrlLe hrlZ hdone; rw [show (1 : BitVec 64) = 1#64 from rfl, hlastB] at hrlLe
            have hnormW : zPolyNormalise wZs2 = wZs2.take rl.toNat :=
              zPolyNormalise_eq_take (by omega) hrlZ hdone
            refine wp_join_vars1 (t1 := i64) (fun _ m4 =>
              ∃ (st4 : PoolState) (wWs4 : List (BitVec 64)) (P : FmpzPoly),
                st4.Wf ∧ st.Extends st4 ∧ wWs4.length = A.length ∧ P.length = rl.toNat ∧
                zPolyPseudoRemSpec P A B ∧ BigIntListDenotes st4 (wWs4.take rl.toNat) P ∧
                (BiPool.At pool st4 ⋆ array64 w wWs4 ⋆ Pf st4) m4) ?_ ?_
            · rintro _ _ m4 ⟨st4, wWs4, P, hwf4, hExt4, hwLen4, hPlen, hPspec, hdenP, hm4⟩
              dsimp only [Blocks.get_here]
              have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap r alloc) dRes ⋆
                  FmpzPolyBinCapRest st4 r a b A B allocA allocB dA dB)
                (fun _ => fmpzPolyBinCapPre_to_res)
                (by dsimp only [Pf] at hm4; framecalc using hm4 :
                  (FmpzPolyBinCapPre st4 r a b A B alloc allocA allocB dRes dA dB ⋆ _) m4)
              refine poly_copy_or_steal_wp (by omega)
                (by framecalc using hmRes :
                  (WithDom (FmpzPolySlotCap r alloc) dRes ⋆ array64 w wWs4 ⋆ _) m4) ?_ ?_
              · intro cR nR wsC mc hfitAl hlenC hltR htkC hdRes hmc
                have htopF : ar.top ≤ arF.top := by
                  dsimp [arF, ArenaState.bump, ArenaState.clearRetired]; omega
                obtain ⟨hstLen, hstTop, hpostC⟩ := prem_copy_finish_m (ar := ar) (arF := arF)
                  (mc := mc) hwfF rfl rfl htopF hwLen4 (by omega) hlenC hltR hfitAl hPlen
                  hPspec.2.1 htkC hdenP hdRes hArDom (by framecalc using hmc : (_ ⋆ R) mc)
                exact ⟨hstLen, hstTop, (hQ 1#64 st4 ar alloc dRes _ (Or.inr rfl) hwf4 hExt4 harWf
                  (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
                  (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl P hPspec hpostC⟩
              · intro cR nR wsR hltAlN hlenR hltR hdRes hflatR
                obtain ⟨hst1, hst2, hst3, hpostS⟩ := prem_steal_finish_m (ar := ar) (m4 := m4)
                  hwLen4 hlenR hltR (by omega) (by omega) hPlen hPspec.2.1 hdenP
                  (by framecalc using hflatR : (_ ⋆ R) m4)
                exact ⟨hst1, hst2, hst3, (hQ 1#64 st4 _ A.length _ _ (Or.inr rfl) hwf4 hExt4
                  (ArenaState.Wf.retire (ArenaState.Wf.bump harWf halLe (by omega)))
                  (ArenaState.Extends.trans (ArenaState.Extends.bump ar _)
                    (ArenaState.Extends.retire _ _))
                  (prem_steal_conserves hdRes hwEq) (fun h => by omega)).1 rfl P hPspec hpostS⟩
            · intro Jsc hJsc
              have hNoScale : rl.toNat = 0 ∨ steps.toNat = totN →
                  ∃ (st4 : PoolState) (wWs4 : List (BitVec 64)) (P : FmpzPoly),
                    st4.Wf ∧ st.Extends st4 ∧ wWs4.length = A.length ∧ P.length = rl.toNat ∧
                    zPolyPseudoRemSpec P A B ∧ BigIntListDenotes st4 (wWs4.take rl.toNat) P ∧
                    (BiPool.At pool st4 ⋆ array64 w wWs4 ⋆ Pf st4) m2 := by
                intro hskip
                rcases hskip with hrl0 | hstEq
                · have hW0 : zPolyNormalise wZs2 = [] := by rw [hnormW, hrl0]; rfl
                  obtain ⟨Qfin, hQfin⟩ := pseudoRem_final_scale_inv
                    (tot := A.length - B.length + 1) (by omega) hrel2
                  rw [hW0, show zPolyScale (polyIntPow (zPolyLead B)
                    (A.length - B.length + 1 - steps.toNat)) [] = [] from rfl] at hQfin
                  have hPspec : zPolyPseudoRemSpec [] A B := by
                    refine ⟨by rwa [← hnormB], rfl, Or.inl rfl, ⟨Qfin, ?_⟩⟩
                    rw [← hnormA, ← hnormB]
                    simp only [show ¬ A.length < B.length by omega, ↓reduceIte]; exact hQfin
                  exact ⟨st2, wWs2, [], hwf2, hExt2, hwLen2, by simp [hrl0], hPspec,
                    by rw [hrl0]; simp [BigIntListDenotes], hm2⟩
                · have hPspec : zPolyPseudoRemSpec (wZs2.take rl.toNat) A B := by
                    refine ⟨by rwa [← hnormB], by rw [← hnormW]; exact zPolyIsNormal_normalise _,
                      Or.inr (by rw [← hnormB]; simp; omega), ⟨Q2, ?_⟩⟩
                    rw [← hnormA, ← hnormB]
                    simp only [show ¬ A.length < B.length by omega, ↓reduceIte]
                    dsimp only [totN] at hstEq; rw [← hstEq, ← hnormW]; exact hrel2
                  exact ⟨st2, wWs2, wZs2.take rl.toNat, hwf2, hExt2, hwLen2, by simp; omega,
                    hPspec, BigIntListDenotes.take rl.toNat hden2, hm2⟩
              fbranch hrlGt0 hrlLe0
              · have hrlPos : 0 < rl.toNat := by simpa using hrlGt0
                fbranch hstLt hstGe
                · rw [show (1 : BitVec 64) = 1#64 from rfl, htotNat] at hstLt
                  have hnzW : wZs2.getD (rl.toNat - 1) 0 ≠ 0 := hdone.resolve_left (by omega)
                  have hdiffNat : (BitVec.ofNat 64 A.length - BitVec.ofNat 64 B.length +
                      1#64 - steps).toNat = totN - steps.toNat := by
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, htotNat]; omega), htotNat]
                  refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
                  refine ⟨st2, zPolyLead B, array64 w wWs2 ⋆ Pf st2, hwf2,
                    BigInt.Denotes.mono hExt2 hdLb, by framecalc using hm2, ?_⟩
                  dsimp only; intro mult st3 m3 hwf3 hExt23 hmRes hm3
                  have hExt03 := PoolState.Extends.trans hExt2 hExt23
                  have hm3' := sep_mono (P' := Pf st3) (fun _ => hPfMono hExt23)
                    (by framecalc using hm3 : (Pf st2 ⋆ _) m3)
                  fbranch hm0 hmNz
                  · exact hRelFail st3 wWs2 m3 hwf3 hExt03 hwLen2 (by framecalc using hm3')
                  · have hmDen : BigInt.Denotes st3 mult
                        (polyIntPow (zPolyLead B) (totN - steps.toNat)) := by
                      rcases hmRes with h0 | hd
                      · exact absurd h0 hmNz
                      · dsimp only [Arg.val, lift2] at hd
                        rwa [show (1 : BitVec 64) = 1#64 from rfl, hdiffNat] at hd
                    let mVal := polyIntPow (zPolyLead B) (totN - steps.toNat)
                    let P := (wZs2.take rl.toNat).map fun x => x * mVal
                    obtain ⟨hPlen, hPspec⟩ := prem_scaled_spec hnormA hnormB hBne hgeAB hrlPos hrlLe
                      (by omega) hzLen2 (by omega) hnormW hnzW hrel2
                    refine poly_scale_buf_loop_wp (P := Pf) hMulOom hwf3 (by omega) (by omega)
                      (BigIntListDenotes.mono hExt23 hden2) hmDen hPfMono (by framecalc using hm3')
                      (fun stF wWsF mF hwfF' hExt3F hlF hmF =>
                        hRelFail stF wWsF mF hwfF' (PoolState.Extends.trans hExt03 hExt3F)
                          (by omega) hmF) ?_
                    intro iF st4 wWs4 wZs4 m4 _ hwf4 hExt34 hwLen4 hzLen4 hden4 hinv4 hm4
                    have htkEq : wZs4.take rl.toNat = P := by
                      apply List.ext_getElem (by simp [P]; omega); intro k hk1 _
                      have hkR : k < rl.toNat := by simp at hk1; omega
                      have h1 := hinv4 k (by omega)
                      rw [list_getD_lt (by omega), list_getD_lt (by omega)] at h1
                      simp only [List.getElem_take, P, List.getElem_map]; simpa [hkR] using h1
                    exact hJsc iF m4 ⟨st4, wWs4, P, hwf4, PoolState.Extends.trans hExt03 hExt34,
                      by omega, hPlen, hPspec, htkEq ▸ BigIntListDenotes.take rl.toNat hden4, hm4⟩
                · rw [show (1 : BitVec 64) = 1#64 from rfl, htotNat] at hstGe
                  exact hJsc _ m2 (hNoScale (Or.inr (by omega)))
              · exact hJsc _ m2 (hNoScale (Or.inl (by
                  rw [show (0 : BitVec 64).toNat = 0 from rfl] at hrlLe0; omega)))
        · intro J2 hJ2; wp_unfold
          refine hJ2 i0 0#64 (BitVec.ofNat 64 A.length) ml ⟨st, wWs, A, [], hwf,
            PoolState.Extends.refl st, by omega, by rw [hANat]; exact Nat.le_refl _,
            by change 0 ≤ _; exact Nat.zero_le _, hwLen, rfl, hdenW,
            fun k h1 h2 => by rw [hANat] at h1; omega, ?_, by dsimp only [Pf]; framecalc using hml⟩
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
  obtain ⟨pool, arena, hptrs⟩ := flintPolyCtxAt_to_ptrs
    (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  obtain ⟨allocA, allocB, dA, dB, hcap⟩ := fmpzPolyBinCapPre_of_binPre
    (by framecalc using hptrs : (FmpzPolyBinPre st r a b A B alloc dRes ⋆ _) m)
  refine fmpz_poly_pseudo_rem_cap_wp Γ hSet hAlloc hMulOom hSubOom hPow (ctx, r, a, b, ()) m Q X
    ⟨pool, arena, st, ar, A, B, alloc, allocA, allocB, dRes, dA, dB, R, hwf, harWf,
      by framecalc using hcap, ?_⟩
  intro rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hExtAr hCons hNoRe
  constructor
  · intro h1 P hP hm'
    have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have h2 := sep_mono (P' := FmpzPolyBinRest st' r a b A B)
      (fun _ => fmpzPolyBinCapRest_to_binRest)
      (by unfold FmpzPolyBinCapPost at h1'; framecalc using h1' :
        (FmpzPolyBinCapRest st' r a b A B allocA allocB dA dB ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hExtAr hCons hNoRe).1 h1 P hP
      (by unfold FmpzPolyBinPost; framecalc using h2)
  · intro h0 hm'
    have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have h2 := sep_mono (P' := FmpzPolyBinRest st' r a b A B)
      (fun _ => fmpzPolyBinCapRest_to_binRest)
      (by unfold FmpzPolyBinCapFail at h1'; framecalc using h1' :
        (FmpzPolyBinCapRest st' r a b A B allocA allocB dA dB ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hExtAr hCons hNoRe).2 h0
      (by unfold FmpzPolyBinFail; framecalc using h2)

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

set_option maxHeartbeats 800000 in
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
  have ⟨hRdA0, hRdB0⟩ := fmpzPolyBinCapPre_reads (by framecalc using hm :
    (FmpzPolyBinCapPre st q a b A B alloc allocA allocB dRes dA dB ⋆ _) m)
  rcases hRdA0 with ⟨_, _, _, hnormA, _, hAle0, hltA0, _, _, hldLA0, _, _⟩
  rcases hRdB0 with ⟨_, _, _, hnormB, _, hBle0, hltB0, _, _, hldLB0, _, _⟩
  have hANat : (BitVec.ofNat 64 A.length).toNat = A.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hBNat : (BitVec.ofNat 64 B.length).toNat = B.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpz_poly_divexact, fmpz_poly_divexact_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 B.length, hldLB0, ?_⟩; fbranch hB0 hBnz
  · exact (hQ 0#64 st ar alloc dRes m (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
      (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl (binCap_fail_m hm)
  · have hBne : B ≠ [] := fun h => hBnz (by rw [h]; rfl)
    have hBpos : 1 ≤ B.length := by cases B with | nil => exact absurd rfl hBne | cons _ _ => simp
    refine ⟨BitVec.ofNat 64 A.length, hldLA0, ?_⟩; fbranch hA0 hAnz
    · have hAeq : A = [] := List.eq_nil_of_length_eq_zero
        (by have := congrArg BitVec.toNat hA0; rwa [hANat] at this)
      have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap q alloc) dRes ⋆
          FmpzPolyBinCapRest st q a b A B allocA allocB dA dB)
        (fun _ => fmpzPolyBinCapPre_to_res)
        (by framecalc using hm :
          (FmpzPolyBinCapPre st q a b A B alloc allocA allocB dRes dA dB ⋆ _) m)
      obtain ⟨hst, hm1⟩ := store_zero_poly_withDom (st := st)
        (by framecalc using hmRes : (WithDom (FmpzPolySlotCap q alloc) dRes ⋆ _) m)
      exact ⟨hst, (hQ 1#64 st ar alloc dRes _ (Or.inr rfl) hwf (PoolState.Extends.refl st) harWf
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
        (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl [] hBne (by rw [hAeq]; rfl)
        (by unfold FmpzPolyBinCapPost; framecalc using hm1)⟩
    · have hAne : A ≠ [] := fun h => hAnz (by rw [h]; rfl)
      fbranch hltAB hgeAB
      · exact (hQ 0#64 st ar alloc dRes m (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
          (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl (binCap_fail_m hm)
      · rw [hANat, hBNat] at hgeAB
        let lenQN := A.length - B.length + 1
        have hlenQBv : BitVec.ofNat 64 A.length - BitVec.ofNat 64 B.length + 1#64 =
            BitVec.ofNat 64 lenQN := by
          apply BitVec.eq_of_toNat_eq
          have hs : (BitVec.ofNat 64 A.length - BitVec.ofNat 64 B.length).toNat =
              A.length - B.length := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hANat, hBNat]; exact hgeAB),
              hANat, hBNat]
          rw [BitVec.toNat_add, hs, show (1#64 : BitVec 64).toNat = 1 from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hlenQNat : (BitVec.ofNat 64 lenQN).toNat = lenQN := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        obtain ⟨hldAr, hldPool, hldTop, hmFrm⟩ := binCap_ctx_enter hm
        have halA : (((if (BitVec.ofNat 64 A.length * 8#64).toNat = 0 then 8
            else (BitVec.ofNat 64 A.length * 8#64).toNat) + 7) / 8) * 8 = 8 * A.length := by
          have hb : (BitVec.ofNat 64 A.length * 8#64).toNat = 8 * A.length := by
            rw [BitVec.toNat_mul, hANat, show (8#64 : BitVec 64).toNat = 8 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
          rw [hb]; split <;> omega
        refine ⟨arena, hldAr, pool, hldPool, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
        rw [show (1 : BitVec 64) = 1#64 from rfl, hlenQBv]
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨ar.clearRetired, _, ArenaState.Wf.clearRetired harWf, hmFrm, ?_⟩
        dsimp only; intro w m1 hResW; rw [show (8 : BitVec 64) = 8#64 from rfl, halA] at hResW
        let Rctx := MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
          BiPool.At pool st ⋆ FmpzPolyBinCapPre st q a b A B alloc allocA allocB dRes dA dB ⋆ R
        obtain ⟨hwf1, hbuf1, hcap1, htop1, hcov1, hm1⟩ := divexact_alloc_step (arena := arena)
          (ar := ar) (arPrev := ar.clearRetired) (dPrev := fun _ => False) (p := w)
          (nBytes := 8 * A.length) (R := Rctx) (m := m1)
          (ArenaState.Wf.clearRetired harWf) rfl rfl (Nat.le_refl _) (by omega)
          (by intro k; simp [ArenaState.clearRetired, inRange])
          (by rcases hResW with ⟨rfl, h⟩ | ⟨e1, e2, e3, e4, e5, h⟩
              · exact Or.inl ⟨rfl, by rw [memDom_empty]; dsimp only [Rctx]; framecalc using h⟩
              · exact Or.inr ⟨e1, e2, e3, e4, e5,
                  by rw [memDom_empty]; dsimp only [Rctx]; framecalc using h⟩)
        let dW : BitVec 64 → Prop := if w = 0#64 then fun _ => False else inRange w (8 * A.length)
        let ar1 := if w = 0#64 then ar.clearRetired else ar.clearRetired.bump (8 * A.length)
        rw [memDom_empty] at hm1
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨ar1, _, hwf1, by framecalc using hm1, ?_⟩
        dsimp only; intro qbuf m2 hResQ
        dsimp only [Arg.val, lift2] at hResQ
        have hqN : (BitVec.ofNat 64 lenQN * 8).toNat = 8 * lenQN := by
          rw [BitVec.toNat_mul, hlenQNat, show (8 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        simp only [hqN, show 8 * lenQN ≠ 0 by omega, ↓reduceIte,
          show (8 * lenQN + 7) / 8 * 8 = 8 * lenQN by omega] at hResQ
        obtain ⟨hwf2, hbuf2, hcap2, htop2, hcov2, hm2⟩ := divexact_alloc_step (arena := arena)
          (ar := ar) (arPrev := ar1) (dPrev := dW) (p := qbuf) (nBytes := 8 * lenQN) (R := Rctx)
          (m := m2) hwf1 hbuf1 hcap1 htop1 (by omega) (by intro k; have h := hcov1 k; grind)
          (by rcases hResQ with ⟨rfl, h⟩ | ⟨e1, e2, e3, e4, e5, h⟩
              · exact Or.inl ⟨rfl, by dsimp only [Rctx] at h ⊢; framecalc using h⟩
              · exact Or.inr ⟨e1, e2, e3, e4, e5, by dsimp only [Rctx] at h ⊢; framecalc using h⟩)
        let dQ : BitVec 64 → Prop :=
          if qbuf = 0#64 then fun _ => False else inRange qbuf (8 * lenQN)
        let ar2 := if qbuf = 0#64 then ar1 else ar1.bump (8 * lenQN)
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨ar2, _, hwf2, by framecalc using hm2, ?_⟩
        dsimp only; intro remSlot m3 hResR
        rw [show (8 : BitVec 64) = 8#64 from rfl, show (((if (8#64 : BitVec 64).toNat = 0 then 8
            else (8#64 : BitVec 64).toNat) + 7) / 8) * 8 = 8 from by decide] at hResR
        obtain ⟨hwf3, hbuf3, hcap3, htop3, hcov3, hm3⟩ := divexact_alloc_step (arena := arena)
          (ar := ar) (arPrev := ar2) (dPrev := fun k => dW k ∨ dQ k) (p := remSlot) (nBytes := 8)
          (R := Rctx) (m := m3) hwf2 hbuf2 hcap2 htop2 (by decide) hcov2
          (by rcases hResR with ⟨rfl, h⟩ | ⟨e1, e2, e3, e4, e5, h⟩
              · exact Or.inl ⟨rfl, by
                  have hm' := memDom_merge (by framecalc using h : (MemDom dW ⋆ MemDom dQ ⋆ _) m3)
                  dsimp only [Rctx] at hm' ⊢; framecalc using hm'⟩
              · exact Or.inr ⟨e1, e2, e3, e4, e5, by
                  have hm' := memDom_merge (by framecalc using h : (MemDom dW ⋆ MemDom dQ ⋆ _) m3)
                  dsimp only [Rctx] at hm' ⊢; framecalc using hm'⟩)
        let dRem : BitVec 64 → Prop := if remSlot = 0#64 then fun _ => False else inRange remSlot 8
        let ar3 := if remSlot = 0#64 then ar2 else ar2.bump 8
        refine wp_join0_same True ?_ ?_
        · intro _ _; dsimp only [Blocks.get_here]
          have hm3M := memDom_merge (by framecalc using hm3 :
            (MemDom (fun k => dW k ∨ dQ k) ⋆ MemDom dRem ⋆ _) m3)
          obtain ⟨hstTop, m4⟩ := arena_release_frame (ar0 := ar) (arF := ar3)
            (dDead := fun k => (dW k ∨ dQ k) ∨ dRem k) hwf3 hbuf3 hcap3 htop3 hcov3
            (by framecalc using hm3M :
              (FlintArenaAt arena ar3 ⋆ MemDom (fun k => (dW k ∨ dQ k) ∨ dRem k) ⋆
               MemDom ar.retired ⋆ (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                BiPool.At pool st ⋆
                FmpzPolyBinCapPre st q a b A B alloc allocA allocB dRes dA dB ⋆ R)) m3)
          wp_unfold; exact ⟨hstTop, (hQ 0#64 st ar alloc dRes _ (Or.inl rfl) hwf
            (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
            (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
            (binCap_fail_m (by unfold FlintPolyCtxPtrs; framecalc using m4))⟩
        · intro Jnull hJnull
          fbranch hw0 hwNe0
          · exact hJnull trivial
          · fbranch hq0 hqNe0
            · exact hJnull trivial
            · fbranch hr0 hrNe0
              · exact hJnull trivial
              · have hwNe : w ≠ 0#64 := hwNe0
                have hqNe : qbuf ≠ 0#64 := hqNe0
                have hrNe : remSlot ≠ 0#64 := hrNe0
                have hm3Sep : (FlintArenaAt arena ar3 ⋆ region w (8 * A.length) ⋆
                    region qbuf (8 * lenQN) ⋆ region remSlot 8 ⋆ MemDom ar.retired ⋆
                    cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                    FmpzPolyBinCapPre st q a b A B alloc allocA allocB dRes dA dB ⋆ R) m3 := by
                  have hm3U : (FlintArenaAt arena ar3 ⋆ MemDom dW ⋆ MemDom dQ ⋆ MemDom dRem ⋆
                      MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                      BiPool.At pool st ⋆
                      FmpzPolyBinCapPre st q a b A B alloc allocA allocB dRes dA dB ⋆ R) m3 := by
                    rcases hResR with ⟨rfl, _⟩ | ⟨_, _, _, _, _, h⟩
                    · exact absurd rfl hrNe
                    · simp only [dRem, ar3, hrNe, ↓reduceIte]
                      rw [region_eq_memDom (by decide)] at h; framecalc using h
                  simp only [dW, dQ, dRem, hwNe, hqNe, hrNe, ↓reduceIte] at hm3U
                  rw [← region_eq_memDom (by omega), ← region_eq_memDom (by omega),
                    ← region_eq_memDom (by decide)] at hm3U; framecalc using hm3U
                obtain ⟨wInit, hwInitLen, hm3a⟩ := region_to_array64_sep (n := A.length) (by omega)
                  (by framecalc using hm3Sep : (region w (8 * A.length) ⋆ _) m3)
                obtain ⟨qInit, hqInitLen, hm3b⟩ := region_to_array64_sep (n := lenQN) (by omega)
                  (by framecalc using hm3a : (region qbuf (8 * lenQN) ⋆ _) m3)
                obtain ⟨remInit, hm3c⟩ : ∃ v, (cell64 remSlot v ⋆
                    (FlintArenaAt arena ar3 ⋆ array64 w wInit ⋆ array64 qbuf qInit ⋆
                     MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                     BiPool.At pool st ⋆
                     FmpzPolyBinCapPre st q a b A B alloc allocA allocB dRes dA dB ⋆ R)) m3 := by
                  rcases sep_iff.mp (by framecalc using hm3b : (region remSlot 8 ⋆ _) m3) with
                    ⟨m1', m2', hu, hd, hr, hR⟩
                  obtain ⟨v, hv⟩ := region_to_cell64 hr
                  have htmp : (cell64 remSlot v ⋆ _) m3 := sep_iff.mpr ⟨m1', m2', hu, hd, hv, hR⟩
                  exact ⟨v, by framecalc using htmp⟩
                have hcovAll : ∀ k, ((inRange w (8 * A.length) k ∨ inRange qbuf (8 * lenQN) k ∨
                    inRange remSlot 8 k) ∨ ar3.retired k) ↔
                    inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) k := by
                  intro k; have h := hcov3 k; simp only [dW, dQ, hwNe, hqNe, hrNe,
                    ↓reduceIte] at h; grind
                have hretEmpty : ar3.retired = fun _ => False := by
                  dsimp [ar3, ar2, ar1]; simp [hwNe, hqNe, hrNe, ArenaState.bump,
                    ArenaState.clearRetired]
                have hRelFail : ∀ (stF : PoolState) (wWs qWs : List (BitVec 64)) (rV : BitVec 64)
                    (mF : Mem 64), stF.Wf → st.Extends stF →
                    wWs.length = A.length → qWs.length = lenQN →
                    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
                     FlintArenaAt arena ar3 ⋆ array64 w wWs ⋆ array64 qbuf qWs ⋆
                     cell64 remSlot rV ⋆ MemDom ar.retired ⋆
                     FmpzPolyBinCapPre stF q a b A B alloc allocA allocB dRes dA dB ⋆ R) mF →
                    storeOk mF i64 (arena + 8#64) ∧
                    Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
                  intro stF wWs qWs rV mF hwfF hExtF hlW hlQ hmF
                  obtain ⟨hstTop, hpostF⟩ := divexact_release3_fail_m hwf3 hbuf3 hcap3 htop3 hlW
                    hlQ (by omega) (by omega) hcovAll hmF
                  exact ⟨hstTop, (hQ 0#64 stF ar alloc dRes _ (Or.inl rfl) hwfF hExtF harWf
                    (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
                    (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl hpostF⟩
                refine poly_copy_a_to_w_wp (m1 := m3) (by omega) hwInitLen
                  (by framecalc using hm3c : (array64 w wInit ⋆
                    FmpzPolyBinCapPre st q a b A B alloc allocA allocB dRes dA dB ⋆ _) m3) ?_
                intro _ wWs ml _ hwLen hdenW hml
                obtain ⟨cB, lb, hldCB, hldLb, hdLb⟩ := binCap_read_lead_b hnormB hBne (by omega)
                  (by framecalc using hml :
                    (FmpzPolyBinCapPre st q a b A B alloc allocA allocB dRes dA dB ⋆ _) ml)
                have hlbNz : zPolyLead B ≠ 0 := by
                  rw [zPolyLead_eq_getD hnormB hBne]; exact zPolyIsNormal_last_ne_zero hnormB hBne
                refine ⟨cB, hldCB, lb, hldLb, ?_⟩
                refine wp_loop_vars1 (fun k => k.toNat)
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
                    have hkSub := bv64_sub1_nat (x := k) (by omega)
                    let idxC := k - 1#64 + BitVec.ofNat 64 B.length - 1#64
                    have hidxNat : idxC.toNat = k.toNat - 1 + B.length - 1 := by
                      have ha : (k - 1#64 + BitVec.ofNat 64 B.length).toNat =
                          k.toNat - 1 + B.length := by
                        rw [BitVec.toNat_add, hkSub, hBNat, Nat.mod_eq_of_lt (by omega)]
                      dsimp only [idxC]; rw [bv64_sub1_nat (by omega), ha]
                    have hldC : loadVal m4 i64 (w + idxC * 8#64) =
                        some (wWs4[idxC.toNat]'(by omega)) :=
                      array64_load_idx (by omega) (by framecalc using hm4)
                    have hdC : BigInt.Denotes st4 (wWs4[idxC.toNat]'(by omega))
                        (wZs4[k.toNat - 1 + B.length - 1]'(by omega)) := by
                      simpa [hidxNat] using BigIntListDenotes.getElem hdenW4
                        (k.toNat - 1 + B.length - 1) (by omega) (by omega)
                    refine ⟨wWs4[idxC.toNat]'(by omega), hldC, ?_⟩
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
                      dsimp only [Blocks.get_here]; wp_unfold
                      exact hBackK (k - 1#64) mNext (by omega) ⟨stN, wWsN, qWsN, wZsN, qZsN, rVN,
                        hwfN, hExtN, by omega, hwLN, hzLN, hqLN, hqzLN, hdenWN, by rwa [hkSub],
                        by rwa [hkSub], by rwa [hkSub], hmN⟩
                    · intro Jk1 hJk1
                      fbranch hc0 hcNz
                      · have hcZero : wZs4.getD (k.toNat - 1 + B.length - 1) 0 = 0 := by
                          rw [list_getD_lt (by omega)]; exact (BigInt.Denotes.eq_one_iff hdC).mp hc0
                        obtain ⟨hstQ, hm5⟩ := array64_store_idx (i := k - 1#64) (v := 1#64)
                          (by rw [hkSub]; omega)
                          (by framecalc using hm4 : (array64 qbuf qWs4 ⋆ _) m4)
                        obtain ⟨hhi5, hrel5⟩ := divexact_step_poly_inv (k := k.toNat - 1) (qv := 0)
                          hnormB hBne (by omega) hgeAB hzLen4 hzLen4 hqzLen4
                          (by simpa [show k.toNat - 1 + B.length = k.toNat + B.length - 1 by omega]
                              using hhi4) (by rw [hcZero, Int.zero_mul])
                          (by simpa [show k.toNat - 1 + 1 = k.toNat by omega] using hrel4)
                          (fun t _ => by simp)
                        refine ⟨hstQ, ?_⟩; dsimp only [Arg.val, lift2]
                        exact hJk1 _ ⟨st4, wWs4, qWs4.set (k.toNat - 1) 1#64, wZs4,
                          qZs4.set (k.toNat - 1) 0, rV, hwf4, hExt4, hwLen4, hzLen4,
                          by simp [hqLen4], by simp [hqzLen4], hdenW4,
                          div_drop_set_denotes (PoolState.Extends.refl st4) (by omega) (by omega)
                            (by omega) hdenQ4 (BigInt.Denotes.zero st4),
                          hhi5, hrel5, by rw [← hkSub]; framecalc using hm5⟩
                      · refine wp_call_spec hDivOom ?_; dsimp only [vals, Arg.val]
                        refine ⟨st4, wZs4[k.toNat - 1 + B.length - 1]'(by omega), zPolyLead B, rV,
                          _, hwf4, hdC, BigInt.Denotes.mono hExt4 hdLb,
                          by unfold optCell64; simp only [hrNe, ↓reduceIte]; framecalc using hm4,
                          ?_⟩
                        dsimp only; intro qv rh st5 m5 hwf5 hExt45 hdivRes hm5
                        have hExt05 := PoolState.Extends.trans hExt4 hExt45
                        unfold optCell64 at hm5; simp only [hrNe, ↓reduceIte] at hm5
                        have hm5' := sep_mono
                          (P' := FmpzPolyBinCapPre st5 q a b A B alloc allocA allocB dRes dA dB)
                          (fun _ => fmpzPolyBinCapPre_mono hExt45)
                          (by framecalc using hm5 :
                            (FmpzPolyBinCapPre st4 q a b A B alloc allocA allocB dRes dA dB ⋆ _) m5)
                        have hldRem : loadVal m5 i64 remSlot = some rh :=
                          loadVal_cell64 (by framecalc using hm5')
                        refine wp_join0_same True ?_ ?_
                        · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
                          exact hRelFail st5 wWs4 qWs4 rh m5 hwf5 hExt05 hwLen4 hqLen4
                            (by framecalc using hm5')
                        · intro Jbd hJbd
                          fbranch hqv0 hqvNe
                          · exact hJbd trivial
                          · refine ⟨rh, hldRem, ?_⟩
                            fbranch hrBad hrEq1
                            · exact hJbd trivial
                            · have ⟨hqvDen, hrDen⟩ :
                                  BigInt.Denotes st5 qv
                                    ((wZs4[k.toNat - 1 + B.length - 1]'(by omega)).ediv
                                      (zPolyLead B)) ∧
                                  BigInt.Denotes st5 rh
                                    ((wZs4[k.toNat - 1 + B.length - 1]'(by omega)).emod
                                      (zPolyLead B)) := by
                                rcases hdivRes with h0 | ⟨_, hdq, hdr⟩
                                · exact absurd h0 hqvNe
                                · exact ⟨hdq, (hdr hrNe).2⟩
                              have hrem0 : (wZs4[k.toNat - 1 + B.length - 1]'(by omega)).emod
                                  (zPolyLead B) = 0 := (BigInt.Denotes.eq_one_iff hrDen).mp hrEq1
                              let qvZ := (wZs4[k.toNat - 1 + B.length - 1]'(by omega)).ediv
                                (zPolyLead B)
                              have hdivExact : wZs4.getD (k.toNat - 1 + B.length - 1) 0 =
                                  qvZ * zPolyLead B := by
                                rw [list_getD_lt (by omega), Int.mul_comm]
                                exact (int_mul_comm_ediv_cancel hrem0).symm
                              obtain ⟨hstQ, hm6⟩ := array64_store_idx (i := k - 1#64) (v := qv)
                                (by rw [hkSub]; omega)
                                (by framecalc using hm5' : (array64 qbuf qWs4 ⋆ _) m5)
                              let qWs5 := qWs4.set (k.toNat - 1) qv
                              let qZs5 := qZs4.set (k.toNat - 1) qvZ
                              refine ⟨hstQ, ?_⟩; dsimp only [Arg.val, lift2]
                              refine divexact_inner_j_wp hMulOom hSubOom
                                (R := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                                  FlintArenaAt arena ar3 ⋆ array64 qbuf qWs5 ⋆ cell64 remSlot rh ⋆
                                  MemDom ar.retired ⋆ R)
                                hwf5 (by rw [hkSub]; omega) (by omega) hwLen4 hzLen4
                                (BigIntListDenotes.mono hExt45 hdenW4) hqvDen
                                (by dsimp only [qWs5]; rw [← hkSub]; framecalc using hm6)
                                (fun stF wWsF mF hwfF hExt5F hlF hmF =>
                                  hRelFail stF wWsF qWs5 rh mF hwfF
                                    (PoolState.Extends.trans hExt05 hExt5F) hlF
                                    (by simp [qWs5, hqLen4]) (by framecalc using hmF)) ?_
                              intro st6 wWs6 wZs6 m6 hwf6 hExt56 hwLen6 hzLen6 hdenW6 hinv6 hm6
                              rw [hkSub] at hinv6
                              obtain ⟨hhi6, hrel6⟩ := divexact_step_poly_inv (k := k.toNat - 1)
                                (qv := qvZ) hnormB hBne (by omega) hgeAB hzLen4 hzLen6 hqzLen4
                                (by simpa [show k.toNat - 1 + B.length = k.toNat + B.length - 1
                                      by omega] using hhi4) hdivExact
                                (by simpa [show k.toNat - 1 + 1 = k.toNat by omega] using hrel4)
                                hinv6
                              exact hJk1 m6 ⟨st6, wWs6, qWs5, wZs6, qZs5, rh, hwf6,
                                PoolState.Extends.trans hExt05 hExt56, hwLen6, hzLen6,
                                by simp [qWs5, hqLen4], by simp [qZs5, hqzLen4], hdenW6,
                                div_drop_set_denotes (PoolState.Extends.trans hExt45 hExt56)
                                  (by omega) (by omega) (by omega) hdenQ4
                                  (BigInt.Denotes.mono hExt56 hqvDen),
                                hhi6, hrel6, by framecalc using hm6⟩
                  · have hk0N : k.toNat = 0 := by
                      rw [show (0 : BitVec 64).toNat = 0 from rfl] at hk0; omega
                    simp only [hk0N, List.drop_zero] at hdenQ4 hrel4
                    rw [show zPolyShift 0 qZs4 = qZs4 from rfl] at hrel4
                    rw [hk0N, Nat.zero_add] at hhi4
                    -- Remainder zero check loop `i + 1 < lenB`
                    refine wp_loop_vars1 (fun i => (B.length - 1) - i.toNat)
                      (fun i m5 => m4 = m5 ∧ i.toNat ≤ B.length - 1 ∧
                        ∀ t, t < i.toNat → wZs4.getD t 0 = 0) ?_ ?_
                    · rintro _ i m5 hBackZ ⟨rfl, hile5, hloZ⟩; dsimp only [Blocks.get_here]
                      have hi1Nat := bv64_add1_nat (x := i) (n := B.length) (by omega) (by omega)
                      fbranch hilt5 hige5
                      · rw [hi1Nat, hBNat] at hilt5
                        have hldWi : loadVal m4 i64 (w + i * 8#64) =
                            some (wWs4[i.toNat]'(by omega)) :=
                          array64_load_idx (by omega) (by framecalc using hm4)
                        have hdWi : BigInt.Denotes st4 (wWs4[i.toNat]'(by omega))
                            (wZs4[i.toNat]'(by omega)) :=
                          BigIntListDenotes.getElem hdenW4 i.toNat (by omega) (by omega)
                        refine ⟨wWs4[i.toNat]'(by omega), hldWi, ?_⟩
                        fbranch hnzW hzW
                        · exact hRelFail st4 wWs4 qWs4 rV m4 hwf4 hExt4 hwLen4 hqLen4
                            (by framecalc using hm4)
                        · have hzI : wZs4[i.toNat]'(by omega) = 0 :=
                            (BigInt.Denotes.eq_one_iff hdWi).mp hzW
                          refine hBackZ (i + 1#64) m4 (by omega) ⟨rfl, by omega, fun t ht => ?_⟩
                          rw [hi1Nat] at ht
                          by_cases hte : t = i.toNat
                          · subst hte; rw [list_getD_lt (by omega)]; exact hzI
                          · exact hloZ t (by omega)
                      · rw [hi1Nat, hBNat] at hige5
                        have hWAll0 : zPolyNormalise wZs4 = [] := by
                          apply zPolyNormalise_eq_take (Nat.zero_le _) _ (Or.inl rfl)
                          intro t _ ht; rw [hzLen4] at ht
                          by_cases h1 : t < B.length - 1
                          · exact hloZ t (by omega)
                          · exact hhi4 t (by omega) ht
                        rw [hWAll0, zPolyAdd_zero, ← zPolyMul_normalise_left,
                          (zPolyIsNormal_mulI _ _).symm] at hrel4
                        -- Trim `qlen` via shared `poly_trim_loop_wp`
                        refine poly_trim_loop_wp (by rw [hlenQNat]; omega) (by omega) hdenQ4
                          (fun _ h1 h2 => by rw [hlenQNat] at h1; omega)
                          (by framecalc using hm4) ?_
                        intro ql hqlLe hqlZ hdone; rw [hlenQNat] at hqlLe
                        let Qp := zPolyNormalise qZs4
                        have hQpEq : Qp = qZs4.take ql.toNat :=
                          zPolyNormalise_eq_take (by omega) hqlZ hdone
                        have hQpLen : Qp.length = ql.toNat := by
                          rw [hQpEq, List.length_take_of_le (by omega)]
                        have hmRes := sep_mono
                          (P' := WithDom (FmpzPolySlotCap q alloc) dRes ⋆
                            FmpzPolyBinCapRest st4 q a b A B allocA allocB dA dB)
                          (fun _ => fmpzPolyBinCapPre_to_res)
                          (by framecalc using hm4 :
                            (FmpzPolyBinCapPre st4 q a b A B alloc allocA allocB
                              dRes dA dB ⋆ _) m4)
                        refine poly_copy_or_steal_wp (srcWs := qWs4) (by rw [hqLen4]; exact hqlLe)
                          (by framecalc using hmRes :
                            (WithDom (FmpzPolySlotCap q alloc) dRes ⋆ array64 qbuf qWs4 ⋆ _) m4)
                          ?_ ?_
                        · intro cR nR wsC mc hfitAl hlenC hltR htkC hdRes hmc
                          obtain ⟨hstLen, hstTop, hpostC⟩ := divexact_copy3_finish_m (ar := ar)
                            (ar3 := ar3) (mc := mc) hwf3 hbuf3 hcap3 htop3 hwLen4 hqLen4 (by omega)
                            (by omega) hlenC hltR hfitAl hQpLen (zPolyIsNormal_normalise qZs4) htkC
                            (by rw [hQpEq]; exact BigIntListDenotes.take ql.toNat hdenQ4) hdRes
                            hcovAll (by framecalc using hmc : (_ ⋆ R) mc)
                          exact ⟨hstLen, hstTop, (hQ 1#64 st4 ar alloc dRes _ (Or.inr rfl) hwf4
                            hExt4 harWf (ArenaState.Extends.refl ar)
                            (ArenaState.Conserves.refl ar dRes)
                            (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl Qp hBne hrel4.symm hpostC⟩
                        · intro cR nR wsR hltAlN hlenR hltR hdRes hflatR
                          obtain ⟨hst1, hst2, hst3, har'Wf, har'Ext, har'Cons, hpostS⟩ :=
                            divexact_steal3_finish_m (ar := ar) (ar3 := ar3) (m4 := m4) hwf3 hbuf3
                              hcap3 htop3 hretEmpty hwLen4 hqLen4 hlenR hltR (by omega) (by omega)
                              hqlLe hQpLen (zPolyIsNormal_normalise qZs4)
                              (by rw [hQpEq]; exact BigIntListDenotes.take ql.toNat hdenQ4) hdRes
                              hcovAll (by framecalc using hflatR : (_ ⋆ R) m4)
                          exact ⟨hst1, hst2, hst3, (hQ 1#64 st4 _ lenQN _ _ (Or.inr rfl) hwf4 hExt4
                            har'Wf har'Ext har'Cons (fun h => by
                              exfalso; split at h
                              · exact hAne ‹_›
                              · dsimp only [lenQN] at hqlLe hltAlN; omega)).1 rfl Qp hBne
                            hrel4.symm hpostS⟩
                    · intro Jz hJz; wp_unfold
                      exact hJz 0#64 m4 ⟨rfl, Nat.zero_le _,
                        fun _ h => absurd h (Nat.not_lt_zero _)⟩
                · intro Jk hJk; wp_unfold
                  refine hJk (BitVec.ofNat 64 lenQN) ml
                    ⟨st, wWs, qInit, A, List.replicate lenQN 0, remInit, hwf,
                     PoolState.Extends.refl st, by rw [hlenQNat]; exact Nat.le_refl _,
                     hwLen, rfl, hqInitLen, by simp, hdenW,
                     by rw [hlenQNat, List.drop_of_length_le (l := qInit) (by omega),
                          List.drop_of_length_le (by simp)]; trivial,
                     fun t h1 h2 => by rw [hlenQNat] at h1; omega, ?_, by framecalc using hml⟩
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
  obtain ⟨pool, arena, hptrs⟩ := flintPolyCtxAt_to_ptrs
    (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  obtain ⟨allocA, allocB, dA, dB, hcap⟩ := fmpzPolyBinCapPre_of_binPre
    (by framecalc using hptrs : (FmpzPolyBinPre st q a b A B alloc dRes ⋆ _) m)
  refine fmpz_poly_divexact_cap_wp Γ hAlloc hDivOom hMulOom hSubOom (ctx, q, a, b, ()) m Q X
    ⟨pool, arena, st, ar, A, B, alloc, allocA, allocB, dRes, dA, dB, R, hwf, harWf,
      by framecalc using hcap, ?_⟩
  dsimp only; intro rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hExtAr hCons hNoRe
  constructor
  · intro h1 Qp hBne hmul hm'
    have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have h2 := sep_mono (P' := FmpzPolyBinRest st' q a b A B)
      (fun _ => fmpzPolyBinCapRest_to_binRest)
      (by unfold FmpzPolyBinCapPost at h1'; framecalc using h1' :
        (FmpzPolyBinCapRest st' q a b A B allocA allocB dA dB ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hExtAr hCons hNoRe).1 h1 Qp hBne hmul
      (by unfold FmpzPolyBinPost; framecalc using h2)
  · intro h0 hm'
    have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have h2 := sep_mono (P' := FmpzPolyBinRest st' q a b A B)
      (fun _ => fmpzPolyBinCapRest_to_binRest)
      (by unfold FmpzPolyBinCapFail at h1'; framecalc using h1' :
        (FmpzPolyBinCapRest st' q a b A B allocA allocB dA dB ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hExtAr hCons hNoRe).2 h0
      (by unfold FmpzPolyBinFail; framecalc using h2)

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
