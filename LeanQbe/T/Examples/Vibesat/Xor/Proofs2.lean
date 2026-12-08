/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Xor.ProofsBase
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `Vibesat.Xor.Proofs2`: FrameCalc WP Proofs for `vxg2_toggle_sources` & `vxg2_step_base_xor`

Proves `Func.wp` (`set_option framecalc.check true`, `<= std3`, `0` sorry) for the sparse
`mrk`-toggle accumulator `vxg2_toggle_sources` and subsumption-tolerant (`k <= 6`) XOR extractor
`vxg2_step_base_xor` of `vxg2HostMod`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Xor

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Vibesat.Ref

/-! ## 1. `vxg2_toggle_sources` WP Proof -/

public theorem vxg2_toggle_sources_wp (Γ : Env)
    (hClear : Γ.Has "vxg2_clear_marks" vxg2ClearMarksSpec) :
    ∀ xs m Q X, vxg2ToggleSourcesSpec xs m Q X →
      Func.wp Γ vxg2_toggle_sources_body xs m Q X := by
  rintro ⟨cert, spos, nSrcs, work, nXors, ⟨⟩⟩ mem Q X
    ⟨certs, outWs, offsWs, valsWs, poolWs, mrkWs, tqWs, tmpWs, nv, F0, R,
      hm, hlens, hnv, hsposLen, hcert60, hpool, hmrkZ, hQ⟩
  have hmrk0 : ∀ v < nv, mrkWs.getD v 0#32 = 0#32 ∨ mrkWs.getD v 0#32 = 1#32 :=
    fun v hv => Or.inl (hmrkZ v hv)
  unfold Func.wp vxg2_toggle_sources_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i32, i64, i64])
        (fun (xorRhs, tcnt, i, ()) ml =>
          ∃ mrkL tqL : List (BitVec 32),
            mrkL.length = 16384 ∧ tqL.length = 16384 ∧
            i.toNat ≤ nSrcs.toNat ∧ tcnt.toNat ≤ 16384 ∧ xorRhs.toNat ≤ 1 ∧
            (∀ v < nv, mrkL.getD v 0#32 = 0#32 ∨ mrkL.getD v 0#32 = 1#32) ∧
            (∀ q < tcnt.toNat, (tqL.getD q 0#32).toNat < nv) ∧
            (∀ v < nv, mrkL.getD v 0#32 ≠ 0#32 → ∃ q < tcnt.toNat, (tqL.getD q 0#32).toNat = v) ∧
            (∀ α : Nat → Bool, ClausesSat α F0 → xorMrk32Sum mrkL α nv = (xorRhs != 0#32)) ∧
            (array (t := i32) cert certs ⋆
              Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkL tqL tmpWs ⋆ R) ml)
        (fun (_, _, i, ()) _ => nSrcs.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (xorRhs, tcnt, i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨mrkWs, tqWs, hlens.2.2.2.2.1, hlens.2.2.2.2.2.1,
              Nat.zero_le _, Nat.zero_le _, by decide, hmrk0,
              fun _ h => by simp at h, fun v hv hne => absurd (hmrkZ v hv) hne,
              fun α _ => xorMrk32Sum_zero α hmrkZ, hm⟩
      · rcases hi with ⟨mrkL, tqL, hmrkL, htqL, hiLe, htcntLe, hrhs01,
          hmrk01, htqBnd, hcov, hsum, hml⟩
        by_cases hiLt : i.toNat < nSrcs.toNat
        · have hidxC : ((spos + i) * 4#64).toNat / 4 = spos.toNat + i.toNat :=
            idx32_add_bv_x spos i (by omega)
          have hloadC : ((spos + i) * 4#64).toNat / 4 < certs.length := by rw [hidxC]; omega
          let srcBv := BitVec.setWidth 64 (certs[((spos + i) * 4#64).toNat / 4]'hloadC)
          by_cases hsrcBad : nXors.toNat ≤ srcBv.toNat
          · sym =>
              fsteps_nogrp
              ftactic =>
                exact vxg2_clear_marks_ret_wp hClear hmrkL htqL hnv htcntLe htqBnd hcov
                  (by unfold Vxg2WorkSlices at hml; framecalc using hml) fun mrk' m' hL hZ hm' =>
                    hQ 0xFFFFFFFFFFFFFFFF#64 mrk' tqL m' hL htqL
                      (by unfold Vxg2WorkSlices; framecalc using hm')
                      (fun _ => hZ) (fun h => absurd rfl h)
          · have hsrcLt : srcBv.toNat < nXors.toNat := by omega
            have hrow := hpool.2 srcBv.toNat hsrcLt
            have hpoolL := hlens.2.2.2.1
            have hrbaseNat : (srcBv * 8#64).toNat = 8 * srcBv.toNat :=
              bv64_mul8_x srcBv (by have := hpool.1; omega)
            have hidxP0 : ((srcBv * 8#64 + 0#64) * 4#64).toNat / 4 = 8 * srcBv.toNat := by
              rw [idx32_add_bv_x _ 0#64 (by
                  rw [hrbaseNat]; change 8 * srcBv.toNat + 0 < 2 ^ 60; have := hpool.1; omega),
                hrbaseNat]; change 8 * srcBv.toNat + 0 = _; omega
            have hidxP1 : ((srcBv * 8#64 + 1#64) * 4#64).toNat / 4 = 8 * srcBv.toNat + 1 := by
              rw [idx32_add_bv_x _ 1#64 (by
                  rw [hrbaseNat]; change 8 * srcBv.toNat + 1 < 2 ^ 60; have := hpool.1; omega),
                hrbaseNat]; rfl
            have hloadP0 : ((srcBv * 8#64 + 0#64) * 4#64).toNat / 4 < poolWs.length := by
              rw [hidxP0]; have := hpool.1; omega
            have hloadP1 : ((srcBv * 8#64 + 1#64) * 4#64).toNat / 4 < poolWs.length := by
              rw [hidxP1]; have := hpool.1; omega
            unfold Vxg2WorkSlices at hml
            sym =>
              fsteps_nogrp
              ftactic =>
                let bkBv :=
                  BitVec.setWidth 64 (poolWs[((srcBv * 8#64 + 0#64) * 4#64).toNat / 4]'hloadP0)
                let rhsRow := poolWs[((srcBv * 8#64 + 1#64) * 4#64).toNat / 4]'hloadP1
                have hbkEq : bkBv.toNat = (poolWs.getD (8 * srcBv.toNat) 0#32).toNat := by
                  dsimp only [bkBv]
                  rw [bv_setWidth64_toNat_x,
                    getElem_idx_eq_getD_x poolWs hloadP0 (by have := hpool.1; omega) hidxP0]
                have hrhsRowEq : rhsRow = poolWs.getD (8 * srcBv.toNat + 1) 0#32 :=
                  getElem_idx_eq_getD_x poolWs hloadP1 (by have := hpool.1; omega) hidxP1
                have hbkLe6 : bkBv.toNat ≤ 6 := by rw [hbkEq]; exact hrow.1
                have hrhsRow01 : rhsRow.toNat ≤ 1 := by rw [hrhsRowEq]; exact hrow.2.1
                have hnewRhs01 : (xorRhs ^^^ rhsRow).toNat ≤ 1 := xor_u32_01_le1 hrhs01 hrhsRow01
                refine wp_loop_inv (ts := [i64, i64])
                  (fun (tcntT, t, ()) mlT =>
                    ∃ mrkT tqT : List (BitVec 32),
                      mrkT.length = 16384 ∧ tqT.length = 16384 ∧
                      t.toNat ≤ bkBv.toNat ∧ tcntT.toNat ≤ 16384 ∧
                      (∀ v < nv, mrkT.getD v 0#32 = 0#32 ∨ mrkT.getD v 0#32 = 1#32) ∧
                      (∀ q < tcntT.toNat, (tqT.getD q 0#32).toNat < nv) ∧
                      (∀ v < nv, mrkT.getD v 0#32 ≠ 0#32 →
                        ∃ q < tcntT.toNat, (tqT.getD q 0#32).toNat = v) ∧
                      (∀ α : Nat → Bool, ClausesSat α F0 →
                        xorMrk32Sum mrkT α nv =
                          ((xorRhs != 0#32) !=
                            xorEvalVars α
                              ((slice32 poolWs (8 * srcBv.toNat + 2) t.toNat).map BitVec.toNat))) ∧
                      (array (t := i32) cert certs ⋆
                        Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkT tqT tmpWs ⋆ R) mlT)
                  (fun (_, t, ()) _ => bkBv.toNat - t.toNat)
                  (fun Jt hJt => ?_) (fun Jt (tcntT, t, ()) mlT ht ihT => ?_)
                · sym =>
                    fsteps
                    tactic =>
                      exact ⟨mrkL, tqL, hmrkL, htqL, Nat.zero_le _, htcntLe, hmrk01, htqBnd, hcov,
                        fun α hα => by simp [slice32, hsum α hα],
                        by unfold Vxg2WorkSlices; framecalc using hml⟩
                · rcases ht with ⟨mrkT, tqT, hmrkTL, htqTL, htLe, htcntTL, hmrkT01, htqTBnd,
                    hcovT, hsumT, hmlT⟩
                  by_cases htLt : t.toNat < bkBv.toNat
                  · have hidxPt : ((srcBv * 8#64 + 2#64 + t) * 4#64).toNat / 4 =
                        8 * srcBv.toNat + 2 + t.toNat := by
                      rw [idx32_add3_bv_x _ 2#64 t (by
                          rw [hrbaseNat]
                          change 8 * srcBv.toNat + 2 + t.toNat < 2 ^ 60
                          have := hpool.1; omega),
                        hrbaseNat]; rfl
                    have hloadPt :
                        ((srcBv * 8#64 + 2#64 + t) * 4#64).toNat / 4 < poolWs.length := by
                      rw [hidxPt]; have := hpool.1; omega
                    have hbvLt : (poolWs.getD (8 * srcBv.toNat + 2 + t.toNat) 0#32).toNat < nv := by
                      have hmem : (poolWs.getD (8 * srcBv.toNat + 2 + t.toNat) 0#32).toNat ∈
                          (decodePoolRow poolWs srcBv.toNat).vars := by
                        unfold decodePoolRow; dsimp only
                        have htl : t.toNat < (slice32 poolWs (8 * srcBv.toNat + 2)
                            (poolWs.getD (8 * srcBv.toNat) 0#32).toNat).length := by
                          simp only [slice32, List.length_take, List.length_drop, hpoolL]
                          have := hpool.1; omega
                        have hget1 := slice32_getElem_x poolWs (8 * srcBv.toNat + 2)
                          (poolWs.getD (8 * srcBv.toNat) 0#32).toNat t.toNat htl
                        rw [getElem_eq_getD_u32_x poolWs _ (by have := hpool.1; omega)] at hget1
                        rw [← hget1]; exact List.mem_map_of_mem (List.getElem_mem htl)
                      exact hrow.2.2.1 _ hmem
                    have hbvEq :
                        (poolWs[((srcBv * 8#64 + 2#64 + t) * 4#64).toNat / 4]'hloadPt).toNat =
                        (poolWs.getD (8 * srcBv.toNat + 2 + t.toNat) 0#32).toNat := by
                      rw [getElem_idx_eq_getD_x poolWs hloadPt (by have := hpool.1; omega) hidxPt]
                    have hmrkBv01 := hmrkT01 _ hbvLt
                    unfold Vxg2WorkSlices at hmlT
                    sym =>
                      fsteps
                      · ftactic =>
                          exact vxg2_clear_marks_ret_wp hClear hmrkTL htqTL hnv
                            htcntTL htqTBnd hcovT
                            (by framecalc using hmlT) fun mrk' m' hL hZ hm' =>
                              hQ 0xFFFFFFFFFFFFFFFF#64 mrk' tqT m' hL htqTL
                                (by unfold Vxg2WorkSlices; framecalc using hm')
                                (fun _ => hZ) (fun h => absurd rfl h)
                      · ftactic =>
                          exact vxg2_clear_marks_ret_wp hClear hmrkTL htqTL hnv
                            htcntTL htqTBnd hcovT
                            (by framecalc using hmlT) fun mrk' m' hL hZ hm' =>
                              hQ 0xFFFFFFFFFFFFFFFF#64 mrk' tqT m' hL htqTL
                                (by unfold Vxg2WorkSlices; framecalc using hm')
                                (fun _ => hZ) (fun h => absurd rfl h)
                      · tactic =>
                          have ht1 : (t + 1).toNat = t.toNat + 1 :=
                            bv64_add_x t 1 (by show t.toNat + 1 < 2 ^ 64; omega)
                          omega
                      · tactic =>
                          rename_i htcntLt _ pkM hpkMeq hpkML _ _ pkQ hpkQeq hpkQL hm1
                          change ¬ 16384 ≤ tcntT.toNat at htcntLt
                          have ht1 : (t + 1).toNat = t.toNat + 1 :=
                            bv64_add_x t 1 (by show t.toNat + 1 < 2 ^ 64; omega)
                          have htc1 : (tcntT + 1).toNat = tcntT.toNat + 1 :=
                            bv64_add_x tcntT 1 (by show tcntT.toNat + 1 < 2 ^ 64; omega)
                          have htcIdx : (tcntT * 4#64).toNat / 4 = tcntT.toNat :=
                            idx32_bv_x tcntT (by omega)
                          let bv32 := poolWs.getD (8 * srcBv.toNat + 2 + t.toNat) 0#32
                          have hbv32Eq :
                              poolWs[((srcBv * 8#64 + 2#64 + t) * 4#64).toNat / 4]'hloadPt = bv32 :=
                            getElem_idx_eq_getD_x poolWs hloadPt (by have := hpool.1; omega) hidxPt
                          dsimp only [srcBv] at hbv32Eq
                          have hpkM' :
                              pkM = mrkT.set bv32.toNat (mrkT.getD bv32.toNat 0#32 ^^^ 1#32) := by
                            rw [hpkMeq, getElem_eq_getD_u32_x mrkT _ (by rw [hbvEq]; omega),
                              hbv32Eq]
                          have hpkQ' : pkQ = tqT.set tcntT.toNat bv32 := by
                            rw [hpkQeq, htcIdx, hbv32Eq]
                          refine ⟨pkM, pkQ, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_,
                            by unfold Vxg2WorkSlices; framecalc using hm1⟩
                          · intro v hv; rw [hpkM']
                            by_cases hvb : v = bv32.toNat
                            · subst hvb; rw [getD_set_self_x _ _ _ _ (by omega)]
                              rcases hmrkBv01 with h0 | h1
                              · rw [h0]; exact Or.inr (by decide)
                              · rw [h1]; exact Or.inl (by decide)
                            · rw [getD_set_ne_x _ _ _ (Ne.symm hvb)]; exact hmrkT01 v hv
                          · intro q hq; rw [htc1] at hq; rw [hpkQ']
                            by_cases hqt : q = tcntT.toNat
                            · subst hqt; rw [getD_set_self_x _ _ _ _ (by omega)]; exact hbvLt
                            · rw [getD_set_ne_x _ _ _ (Ne.symm hqt)]; exact htqTBnd q (by omega)
                          · intro v hv hne; rw [hpkM'] at hne
                            by_cases hvb : v = bv32.toNat
                            · subst hvb
                              exact ⟨tcntT.toNat, by omega,
                                by rw [hpkQ', getD_set_self_x _ _ _ _ (by omega)]⟩
                            · rw [getD_set_ne_x _ _ _ (Ne.symm hvb)] at hne
                              obtain ⟨q, hq, hqv⟩ := hcovT v hv hne
                              exact ⟨q, by omega,
                                by rw [hpkQ', getD_set_ne_x _ _ _ (by omega)]; exact hqv⟩
                          · intro α hα
                            rw [hpkM', xorMrk32Sum_toggle α hbvLt (by omega) hmrkBv01, hsumT α hα,
                              ht1, slice32_snoc_x poolWs (8 * srcBv.toNat + 2) t.toNat
                                (by have := hpool.1; omega),
                              List.map_append, List.map_cons, List.map_nil, xorEvalVars_snoc,
                              getElem_eq_getD_u32_x poolWs _ (by have := hpool.1; omega)]
                            cases (xorRhs != 0#32) <;> cases xorEvalVars α _ <;>
                              cases α bv32.toNat <;> rfl
                  · sym =>
                      fsteps
                      · tactic =>
                          have hi1 : (i + 1).toNat = i.toNat + 1 :=
                            bv64_add_x i 1 (by show i.toNat + 1 < 2 ^ 64; omega)
                          omega
                      · tactic =>
                          have hi1 : (i + 1).toNat = i.toNat + 1 :=
                            bv64_add_x i 1 (by show i.toNat + 1 < 2 ^ 64; omega)
                          have htEq : t.toNat = bkBv.toNat := by omega
                          refine ⟨mrkT, tqT, hmrkTL, htqTL, by omega, htcntTL, hnewRhs01,
                            hmrkT01, htqTBnd, hcovT, fun α hα => ?_, hmlT⟩
                          rw [hsumT α hα, htEq, hbkEq]
                          have hent := hrow.2.2.2 α hα
                          unfold decodePoolRow at hent; dsimp only at hent
                          rw [hent, ← hrhsRowEq, xor_u32_01_bne hrhs01 hrhsRow01]
        · sym =>
            fsteps
            tactic =>
              obtain ⟨hne, hshr, hand⟩ := pack_tcnt_rhs tcnt xorRhs htcntLe hrhs01
              exact hQ ((tcnt <<< (1 : BitVec 64)) ||| BitVec.setWidth 64 xorRhs) mrkL tqL ml
                hmrkL htqL hml (fun h => absurd h hne)
                (fun _ => by
                  dsimp only; rw [hshr, hand]; exact ⟨htcntLe, hmrk01, htqBnd, hcov, hsum⟩)

/-! ## 2. `vxg2_step_base_xor` WP Proof -/

public theorem popcnt_and1_eq_rhs_xor1_iff {k m : Nat} {rhs : BitVec 32}
    (hk : k ≤ 6) (hm : m < 2 ^ k) (hr : rhs.toNat ≤ 1) :
    (vxg2Popcnt32 (BitVec.ofNat 32 m) &&& 1#32) = (rhs ^^^ 1#32) ↔
      maskParity k m = !(rhs != 0#32) := by
  rw [← vxg2Popcnt32_and1_eq_maskParity hk hm]
  have hand : (vxg2Popcnt32 (BitVec.ofNat 32 m) &&& 1#32).toNat ≤ 1 := by
    rw [BitVec.toNat_and, show (1#32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rcases bv32_eq_0_or_1_x hand with h0 | h1 <;> rcases bv32_eq_0_or_1_x hr with rfl | rfl
  · rw [h0]; decide
  · rw [h0]; decide
  · rw [h1]; decide
  · rw [h1]; decide

private structure Vxg2BaseCtx (Γ : Env) (cnf cert work nXors : BitVec 64)
    (cs certs outWs offsWs valsWs poolWs mrkWs tqWs tmpWs : List (BitVec 32))
    (nv : Nat) (F0 Facc : List (List Nat)) (R : Mem 64 → Prop)
    (Q : Post [i64]) (X : XPost) : Prop where
  hPop : Γ.Has "vxg2_popcnt32" vxg2Popcnt32Spec
  hMask : Γ.Has "vxg2_expected_mask64" vxg2ExpectedMask64Spec
  hSub : Γ.Has "vxg2_check_subsumed_slot" vxg2CheckSubsumedSlotSpec
  hApp : Γ.Has "vxg2_append_clause" vxg2AppendClauseSpec
  hlens : Vxg2SliceLens outWs offsWs valsWs poolWs mrkWs tqWs tmpWs
  hdecCs : Cnf1Decoded cs nv F0
  hscan : ScanClausesRel cs (2 * nv) 4 (cs.getD 3 0#32).toNat
    (offsWs.take (cs.getD 2 0#32).toNat) F0
  hdecOut : Cnf1Decoded outWs nv Facc
  hinv : Vxg2StreamInv nv F0 Facc
  hvals : ValsSound F0 (2 * nv) valsWs
  hpool : PoolRowsOk F0 nv nXors.toNat poolWs
  hQ : ∀ (r : BitVec 64) (outWs' valsWs' poolWs' tmpWs' : List (BitVec 32)) (mem' : Mem 64),
    Vxg2SliceLens outWs' offsWs valsWs' poolWs' mrkWs tqWs tmpWs' →
    (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
    ValsSound F0 (2 * nv) valsWs' →
    (∃ Facc', Cnf1Decoded outWs' nv Facc' ∧ Vxg2StreamInv nv F0 Facc') →
    (r = 1#64 → PoolRowsOk F0 nv (nXors.toNat + 1) poolWs') →
    (r = 2#64 → ¬SatExists F0) →
    (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vxg2WorkSlices work outWs' offsWs valsWs' poolWs' mrkWs tqWs tmpWs' ⋆ R) mem' →
    Q (r, ()) mem'

private def vxg2BaseUnitTailExpr (work vptr : BitVec 64) (kBv rhsBv : BitVec 32) :
    Expr Val Cont [i64] :=
  .group (fun _ => Blocks.cons (fun (_ : Tup Val []) => .ret (Arg.imm 1, ())) Blocks.nil) fun Js =>
    .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 .bool (by decide),
            args := (Arg.var kBv, Arg.imm 1, ()) } fun p =>
      .jnz (Arg.var p.fst)
        (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.imm 0, Arg.imm 4, ()) } fun p =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var vptr, Arg.var p.fst, ()) } fun p =>
            .load i32 (Arg.var p.fst) fun ld =>
              .let_ { sig := [i32, i32], code := OpCode.shl i32,
                      args := (Arg.var ld, Arg.imm 1, ()) } fun p =>
                .let_ { sig := [i32, i32], code := OpCode.xor i32,
                        args := (Arg.var rhsBv, Arg.imm 1, ()) } fun p_1 =>
                  .let_ { sig := [i32, i32], code := OpCode.or i32,
                          args := (Arg.var p.fst, Arg.var p_1.fst, ()) } fun p_u =>
                    .let_ { sig := [i32, i32], code := OpCode.xor i32,
                            args := (Arg.var p_u.fst, Arg.imm 1, ()) } fun p_2 =>
                      .let_ { sig := [i32], code := OpCode.zext 32 64,
                              args := (Arg.var p_2.fst, ()) } fun p_3 =>
                        .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var p_3.fst, Arg.imm 4, ()) } fun p_4 =>
                          .let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var (work + 131072#64), Arg.var p_4.fst, ()) }
                            fun p_5 =>
                            .load i32 (Arg.var p_5.fst) fun ld_v =>
                              .let_
                                { sig := [i32, i32],
                                  code := OpCode.cmp CmpOp.ne i32 .bool (by decide),
                                  args := (Arg.var ld_v, Arg.imm 0, ()) }
                                fun p_6 =>
                                .jnz (Arg.var p_6.fst) (.ret (Arg.imm 2, ()))
                                  (.let_
                                    { sig := [i32], code := OpCode.zext 32 64,
                                      args := (Arg.var p_u.fst, ()) }
                                    fun p_7 =>
                                    .let_
                                      { sig := [i64, i64], code := OpCode.mul i64,
                                        args := (Arg.var p_7.fst, Arg.imm 4, ()) }
                                      fun p_8 =>
                                      .let_
                                        { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var (work + 131072#64),
                                            Arg.var p_8.fst, ()) }
                                        fun p_9 =>
                                        .store (t := i32) (Arg.imm 1) (Arg.var p_9.fst)
                                          (.let_
                                            { sig := [i64, i64], code := OpCode.mul i64,
                                              args := (Arg.imm 0, Arg.imm 4, ()) }
                                            fun p_10 =>
                                            .let_
                                              { sig := [i64, i64], code := OpCode.add i64,
                                                args := (Arg.var (work + 393216#64),
                                                  Arg.var p_10.fst, ()) }
                                              fun p_11 =>
                                              .store (Arg.var p_u.fst) (Arg.var p_11.fst)
                                                (.call (as := [i64, i64, i64]) (bs := [i64])
                                                  "vxg2_append_clause"
                                                  (Arg.var work, Arg.var (work + 393216#64),
                                                    Arg.imm 1, ())
                                                  fun _ => .jump Js.fst ()))))
        (.jump Js.fst ())

private theorem vxg2_base_xor_unit_tail_wp {Γ : Env}
    {cnf cert cpos work nXors : BitVec 64} {kBv rhsBv : BitVec 32}
    {cs certs vws outWs offsWs valsWs poolWs poolW mrkWs tqWs tmpWs : List (BitVec 32)}
    {nv : Nat} {F0 Facc : List (List Nat)} {R : Mem 64 → Prop} {ml3 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hctx : Vxg2BaseCtx Γ cnf cert work nXors cs certs outWs offsWs valsWs poolWs mrkWs tqWs tmpWs
      nv F0 Facc R Q X)
    (hnv8192 : nv ≤ 8192) (hrhsBvNat : rhsBv.toNat ≤ 1)
    (hkVws : kBv.toNat ≤ vws.length) (hv0LtPre : (vws.getD 0 0#32).toNat < nv)
    (hpoolWL : poolW.length = 16384)
    (hpoolOk1 : PoolRowsOk F0 nv (nXors.toNat + 1) poolW)
    (hrowEnt : XorRowEntailed F0 ⟨(vws.take kBv.toNat).map BitVec.toNat, rhsBv != 0#32⟩)
    (hmMerge : ∀ outX valsX poolX tmpX mX,
      (array (t := i32) (cert + cpos * 4#64 + 12#64) vws ⋆
        array (t := i32) cert (certs.take (cpos.toNat + 3)) ⋆
        array (t := i32) cnf cs ⋆
        Vxg2WorkSlices work outX offsWs valsX poolX mrkWs tqWs tmpX ⋆ R) mX →
      (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        Vxg2WorkSlices work outX offsWs valsX poolX mrkWs tqWs tmpX ⋆ R) mX)
    (hml3Full : (array (t := i32) (cert + cpos * 4#64 + 12#64) vws ⋆
      array (t := i32) cert (certs.take (cpos.toNat + 3)) ⋆
      array (t := i32) cnf cs ⋆
      Vxg2WorkSlices work outWs offsWs valsWs poolW mrkWs tqWs tmpWs ⋆ R) ml3) :
    wp Γ Q X (vxg2BaseUnitTailExpr work (cert + cpos * 4#64 + 12#64) kBv rhsBv) ml3 := by
  unfold vxg2BaseUnitTailExpr
  by_cases hkEq1 : kBv = 1#32
  · have hk1Nat : kBv.toNat = 1 := by rw [hkEq1]; rfl
    have hv0In : 0 < vws.length := by omega
    have hvarList1 : (vws.take kBv.toNat).map BitVec.toNat = [(vws.getD 0 0#32).toNat] := by
      rw [hk1Nat]
      cases hvws : vws with
      | nil => simp [hvws] at hv0In
      | cons x xs => simp
    rw [hvarList1] at hrowEnt
    have huEnt := unit_entailed_of_xorRow hrowEnt
    let ulitBv := ((vws[0]'hv0In) <<< (1 : BitVec 32)) ||| (rhsBv ^^^ 1#32)
    have hulitNat : ulitBv.toNat = mkLit (vws.getD 0 0#32).toNat (rhsBv != 0#32) := by
      dsimp only [ulitBv]; rw [getElem_eq_getD_u32_x vws 0 hv0In]
      exact bv32_lit_mkLit _ rhsBv (by omega) hrhsBvNat
    have hulitLt : ulitBv.toNat < 2 * nv := by
      rw [hulitNat]; unfold mkLit; split <;> omega
    have hulitNegLt : (ulitBv ^^^ 1#32).toNat < 2 * nv := by
      rw [bv32_xor1_toNat_x]; exact xor1_lt_even hulitLt (by omega)
    have hv0Load : (0 * 4#64).toNat / 4 < vws.length := by simp [hv0In]
    have hulitNegLoad :
        (BitVec.setWidth 64 (ulitBv ^^^ 1#32) * 4#64).toNat / 4 < valsWs.length := by
      rw [idx32_bv_x _ (by rw [bv_setWidth64_toNat_x]; omega),
        bv_setWidth64_toNat_x, hctx.hlens.2.2.1]; omega
    have hulitLoad :
        (BitVec.setWidth 64 ulitBv * 4#64).toNat / 4 < valsWs.length := by
      rw [idx32_bv_x _ (by rw [bv_setWidth64_toNat_x]; omega),
        bv_setWidth64_toNat_x, hctx.hlens.2.2.1]; omega
    have htmp0Load : (0 * 4#64).toNat / 4 < tmpWs.length := by
      rw [hctx.hlens.2.2.2.2.2.2]; decide
    unfold Vxg2WorkSlices at hml3Full
    sym =>
      fsteps
      · tactic =>
          have hnegNz : valsWs.getD (ulitBv.toNat ^^^ 1) 0#32 ≠ 0#32 := by
            have h1 := hc
            have hidxEq :
                (((vws[0]'hv0In) <<< (1 : Val i32) ||| (rhsBv ^^^ (1 : Val i32))) ^^^
                  (1 : Val i32)) = (ulitBv ^^^ 1#32) := rfl
            change valsWs[(((vws[0]'hv0In) <<< (1 : Val i32) |||
              (rhsBv ^^^ (1 : Val i32))) ^^^ (1 : Val i32)).toNat]'_ ≠ 0#32 at h1
            have hlt : (ulitBv ^^^ 1#32).toNat < valsWs.length := by
              rw [hctx.hlens.2.2.1]; omega
            rw [getElem_eq_getD_u32_x valsWs _ (by simpa only [hidxEq] using hlt)] at h1
            simpa only [hidxEq, bv32_xor1_toNat_x] using h1
          exact hctx.hQ 2#64 outWs valsWs poolW tmpWs ml3
            ⟨hctx.hlens.1, hctx.hlens.2.1, hctx.hlens.2.2.1, hpoolWL,
              hctx.hlens.2.2.2.2.1, hctx.hlens.2.2.2.2.2.1, hctx.hlens.2.2.2.2.2.2⟩
            (Or.inr (Or.inr rfl)) hctx.hvals ⟨Facc, hctx.hdecOut, hctx.hinv⟩
            (fun h => absurd h (by decide))
            (fun _ => unsat_of_conflicting_vals hctx.hvals hulitLt
              (by rw [hulitNat]; exact huEnt) hnegNz)
            (hmMerge outWs valsWs poolW tmpWs ml3
              (by unfold Vxg2WorkSlices; framecalc using hml3Full))
      · ftactic =>
          rename_i _ vals1 hvals1Eq hvals1L _ _ tmp1 htmp1Eq htmp1L hmU
          have hvals1L16 : vals1.length = 16384 := by rw [hvals1L, hctx.hlens.2.2.1]
          have htmp1L16 : tmp1.length = 16384 := by rw [htmp1L, hctx.hlens.2.2.2.2.2.2]
          have hvals1Snd : ValsSound F0 (2 * nv) vals1 := by
            rw [hvals1Eq]
            refine valsSound_set hctx.hvals fun α hα => ?_
            change litEval α ulitBv.toNat = true
            rw [hulitNat]
            exact huEnt α hα
          have htmp1Tk : (tmp1.take 1).map BitVec.toNat = [ulitBv.toNat] := by
            have h0 : (tmpWs.set 0 ulitBv).take 1 = [ulitBv] := by
              cases htw : tmpWs with
              | nil => have := hctx.hlens.2.2.2.2.2.2; simp [htw] at this
              | cons _ _ => simp
            rw [htmp1Eq, show (0 : Nat) / 4 = 0 from rfl]
            change ((tmpWs.set 0 ulitBv).take 1).map BitVec.toNat = [ulitBv.toNat]
            rw [h0]; rfl
          refine wp_call_of_spec _ _ (hctx.hApp (work, work + 393216#64, 1#64, ())
            _ _ X ⟨outWs, tmp1, nv, F0, Facc,
              array (t := i32) (cert + cpos * 4#64 + 12#64) vws ⋆
                array (t := i32) cert (certs.take (cpos.toNat + 3)) ⋆
                array (t := i32) cnf cs ⋆
                array (t := i32) (work + 65536#64) offsWs ⋆
                array (t := i32) (work + 131072#64) vals1 ⋆
                array (t := i32) (work + 196608#64) poolW ⋆
                array (t := i32) (work + 262144#64) mrkWs ⋆
                array (t := i32) (work + 327680#64) tqWs ⋆ R,
              by framecalc using hmU, hctx.hlens.1,
              by rw [htmp1L16]; decide, by rw [htmp1L16]; decide,
              hctx.hdecOut, hctx.hinv,
              by rw [show (1#64).toNat = 1 from rfl, htmp1Tk]; simp [hulitLt],
              by intro α hα; rw [show (1#64).toNat = 1 from rfl, htmp1Tk]
                 exact ⟨ulitBv.toNat, List.mem_singleton_self _,
                   by rw [hulitNat]; exact huEnt α hα⟩, ?_⟩)
          intro _ out1 mE hout1L _ hinvE hmE
          sym =>
            fsteps
            tactic =>
              exact hctx.hQ 1#64 out1 vals1 poolW tmp1 mE
                ⟨hout1L, hctx.hlens.2.1, hvals1L16, hpoolWL,
                  hctx.hlens.2.2.2.2.1, hctx.hlens.2.2.2.2.2.1, htmp1L16⟩
                (Or.inr (Or.inl rfl)) hvals1Snd hinvE (fun _ => hpoolOk1)
                (fun h => absurd h (by decide))
                (hmMerge out1 vals1 poolW tmp1 mE
                  (by unfold Vxg2WorkSlices; framecalc using hmE))
  · sym =>
      fsteps
      tactic =>
        exact hctx.hQ 1#64 outWs valsWs poolW tmpWs ml3
          ⟨hctx.hlens.1, hctx.hlens.2.1, hctx.hlens.2.2.1, hpoolWL,
            hctx.hlens.2.2.2.2.1, hctx.hlens.2.2.2.2.2.1, hctx.hlens.2.2.2.2.2.2⟩
          (Or.inr (Or.inl rfl)) hctx.hvals ⟨Facc, hctx.hdecOut, hctx.hinv⟩
          (fun _ => hpoolOk1) (fun h => absurd h (by decide))
          (hmMerge outWs valsWs poolW tmpWs ml3 hml3Full)

private def vxg2BasePoolLoopExpr (work vptr rbase : BitVec 64) (kBv rhsBv : BitVec 32) :
    Expr Val Cont [i64] :=
  .group
    (fun Js =>
      Blocks.cons
        (fun (p_9 : Tup Val [i64]) =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 .bool (by decide),
                  args := (Arg.var p_9.fst, Arg.imm 6, ()) } fun p_10 =>
            .jnz (Arg.var p_10.fst)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var rbase, Arg.imm 2, ()) } fun p =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p.fst, Arg.var p_9.fst, ()) } fun p =>
                  .let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                    .let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (work + 196608#64), Arg.var p.fst, ()) } fun p_dst =>
                      .group
                        (fun _ =>
                          Blocks.cons
                            (fun (p_11 : Tup Val [i32]) =>
                              .store (Arg.var p_11.fst) (Arg.var p_dst.fst)
                                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var p_9.fst, Arg.imm 1, ()) } fun p_w =>
                                  .jump Js.fst (Arg.var p_w.fst, ())))
                            Blocks.nil)
                        fun Js_1 =>
                          .let_ { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var kBv, ()) } fun p_k =>
                            .let_
                              { sig := [i64, i64],
                                code := OpCode.cmp CmpOp.ult i64 .bool (by decide),
                                args := (Arg.var p_9.fst, Arg.var p_k.fst, ()) }
                              fun p_c =>
                              .jnz (Arg.var p_c.fst)
                                (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                         args := (Arg.var p_9.fst, Arg.imm 4, ()) } fun p =>
                                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var vptr, Arg.var p.fst, ()) } fun p =>
                                    .load i32 (Arg.var p.fst) fun ld =>
                                      .jump Js_1.fst (Arg.var ld, ()))
                                (.jump Js_1.fst (Arg.imm 0, ())))
              (vxg2BaseUnitTailExpr work vptr kBv rhsBv))
        Blocks.nil)
    fun Js => .jump Js.fst (Arg.imm 0, ())

private theorem vxg2_base_xor_pool_loop_wp {Γ : Env}
    {cnf cert cpos work nXors : BitVec 64} {kBv rhsBv : BitVec 32}
    {cs certs vws outWs offsWs valsWs poolWs pool1 mrkWs tqWs tmpWs : List (BitVec 32)}
    {nv : Nat} {F0 Facc : List (List Nat)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hctx : Vxg2BaseCtx Γ cnf cert work nXors cs certs outWs offsWs valsWs poolWs mrkWs tqWs tmpWs
      nv F0 Facc R Q X)
    (hnv8192 : nv ≤ 8192) (hnxLt : nXors.toNat < 2048)
    (hkBv6 : kBv.toNat ≤ 6) (hrhsBvNat : rhsBv.toNat ≤ 1)
    (hkVws : kBv.toNat ≤ vws.length)
    (hv0LtPre : (vws.getD 0 0#32).toNat < nv)
    (hvwsBnd : ∀ v ∈ (vws.take kBv.toNat).map BitVec.toNat, v < nv)
    (hrowEnt : XorRowEntailed F0 ⟨(vws.take kBv.toNat).map BitVec.toNat, rhsBv != 0#32⟩)
    (hpoolL : poolWs.length = 16384) (hpool1L16 : pool1.length = 16384)
    (hpool1Pre : ∀ i < 8 * nXors.toNat, pool1.getD i 0#32 = poolWs.getD i 0#32)
    (hpool1_0 : pool1.getD (8 * nXors.toNat) 0#32 = kBv)
    (hpool1_1 : pool1.getD (8 * nXors.toNat + 1) 0#32 = rhsBv)
    (hmMerge : ∀ outX valsX poolX tmpX mX,
      (array (t := i32) (cert + cpos * 4#64 + 12#64) vws ⋆
        array (t := i32) cert (certs.take (cpos.toNat + 3)) ⋆
        array (t := i32) cnf cs ⋆
        Vxg2WorkSlices work outX offsWs valsX poolX mrkWs tqWs tmpX ⋆ R) mX →
      (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        Vxg2WorkSlices work outX offsWs valsX poolX mrkWs tqWs tmpX ⋆ R) mX)
    (hmP1 : (array (t := i32) (cert + cpos * 4#64 + 12#64) vws ⋆
      array (t := i32) (work + 196608#64) pool1 ⋆
      (array (t := i32) cert (certs.take (cpos.toNat + 3)) ⋆ array (t := i32) cnf cs ⋆
        array (t := i32) work outWs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
        array (t := i32) (work + 131072#64) valsWs ⋆
        array (t := i32) (work + 262144#64) mrkWs ⋆
        array (t := i32) (work + 327680#64) tqWs ⋆
        array (t := i32) (work + 393216#64) tmpWs ⋆ R)) m1) :
    wp Γ Q X
      (vxg2BasePoolLoopExpr work (cert + cpos * 4#64 + 12#64) (nXors * 8#64) kBv rhsBv) m1 := by
  unfold vxg2BasePoolLoopExpr
  have hrbaseNat : (nXors * 8#64).toNat = 8 * nXors.toNat := bv64_mul8_x nXors (by omega)
  generalize hRpool :
    (array (t := i32) cert (certs.take (cpos.toNat + 3)) ⋆ array (t := i32) cnf cs ⋆
      array (t := i32) work outWs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
      array (t := i32) (work + 131072#64) valsWs ⋆
      array (t := i32) (work + 262144#64) mrkWs ⋆
      array (t := i32) (work + 327680#64) tqWs ⋆
      array (t := i32) (work + 393216#64) tmpWs ⋆ R) = R_pool at hmP1
  refine wp_loop_inv (ts := [i64])
    (fun (w, ()) ml3 =>
      ∃ poolW : List (BitVec 32),
        poolW.length = 16384 ∧ w.toNat ≤ 6 ∧
        (∀ i < 8 * nXors.toNat, poolW.getD i 0#32 = poolWs.getD i 0#32) ∧
        poolW.getD (8 * nXors.toNat) 0#32 = kBv ∧
        poolW.getD (8 * nXors.toNat + 1) 0#32 = rhsBv ∧
        (∀ t < min w.toNat kBv.toNat,
          poolW.getD (8 * nXors.toNat + 2 + t) 0#32 = vws.getD t 0#32) ∧
        (array (t := i32) (cert + cpos * 4#64 + 12#64) vws ⋆
          array (t := i32) (work + 196608#64) poolW ⋆ R_pool) ml3)
    (fun (w, ()) _ => 6 - w.toNat)
    (fun J3 hJ3 => ?_) (fun J3 (w, ()) ml3 h3 ih3 => ?_)
  · sym =>
      fsteps
      tactic =>
        exact ⟨pool1, hpool1L16, Nat.zero_le _, hpool1Pre, hpool1_0,
          hpool1_1, fun _ h => by simp at h, hmP1⟩
  · clear pool1 hpool1L16 hpool1Pre hpool1_0 hpool1_1 hmP1
    rcases h3 with ⟨poolW, hpoolWL, hwLe, hpreW, h0W, h1W, hvsW, hml3⟩
    dsimp only [Blocks.get]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hwLt : w.toNat < 6 := ‹_›
          have hidxPw : ((nXors * 8#64 + 2#64 + w) * 4#64).toNat / 4 =
              8 * nXors.toNat + 2 + w.toNat := by
            rw [idx32_add3_bv_x _ 2#64 w
              (by rw [hrbaseNat]; change 8 * nXors.toNat + 2 + w.toNat < 2 ^ 60; omega),
              hrbaseNat]; rfl
          have hstW : ((nXors * 8#64 + 2#64 + w) * 4#64).toNat / 4 < poolW.length := by omega
          have hw1 : (w + 1 : BitVec 64).toNat = w.toNat + 1 :=
            bv64_add_x w 1 (by show w.toNat + 1 < 2 ^ 64; omega)
          by_cases hwk : w.toNat < kBv.toNat
          · have hwkCond : w.toNat < (BitVec.setWidth 64 kBv).toNat := by
              rwa [bv_setWidth64_toNat_x]
            have hwVws : w.toNat < vws.length := Nat.lt_of_lt_of_le hwk hkVws
            have hloadV : (w * 4#64).toNat / 4 < vws.length := by
              rw [idx32_bv_x w (by omega)]; exact hwVws
            sym =>
              fsteps
              · tactic => omega
              · tactic =>
                  rename_i _ pkP hpkPeq hpkPL hmPw
                  refine ⟨pkP, by omega, by omega,
                    fun i hi => by
                      rw [hpkPeq, hidxPw, getD_set_ne_x _ _ _ (by omega)]; exact hpreW i hi,
                    by rw [hpkPeq, hidxPw, getD_set_ne_x _ _ _ (by omega)]; exact h0W,
                    by rw [hpkPeq, hidxPw, getD_set_ne_x _ _ _ (by omega)]; exact h1W,
                    fun t ht => by
                      rw [hw1] at ht; rw [hpkPeq, hidxPw]
                      by_cases htw : t = w.toNat
                      · subst htw; rw [getD_set_self_x _ _ _ _ (by omega)]
                        exact getElem_idx_eq_getD_x vws hloadV hwVws (idx32_bv_x w (by omega))
                      · rw [getD_set_ne_x _ _ _ (by omega)]; exact hvsW t (by omega),
                    by framecalc using hmPw⟩
          · have hwkNotCond : ¬ w.toNat < (BitVec.setWidth 64 kBv).toNat := by
              rwa [bv_setWidth64_toNat_x]
            sym =>
              fsteps
              · tactic => omega
              · tactic =>
                  rename_i _ pkP hpkPeq hpkPL hmPw
                  refine ⟨pkP, by omega, by omega,
                    fun i hi => by
                      rw [hpkPeq, hidxPw, getD_set_ne_x _ _ _ (by omega)]; exact hpreW i hi,
                    by rw [hpkPeq, hidxPw, getD_set_ne_x _ _ _ (by omega)]; exact h0W,
                    by rw [hpkPeq, hidxPw, getD_set_ne_x _ _ _ (by omega)]; exact h1W,
                    fun t ht => by
                      rw [hw1] at ht; rw [hpkPeq, hidxPw, getD_set_ne_x _ _ _ (by omega)]
                      exact hvsW t (by omega),
                    by framecalc using hmPw⟩
      · tactic =>
          have hwLt : ¬ w.toNat < 6 := ‹_›
          have hwEq6 : w.toNat = 6 := by omega
          have hpoolOk1 : PoolRowsOk F0 nv (nXors.toNat + 1) poolW :=
            poolRowsOk_snoc hctx.hpool hnxLt hkBv6 hrhsBvNat
              (List.length_take_of_le hkVws) hpoolL hpoolWL
              hpreW (by
                rw [h0W]; apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt kBv.isLt])
              h1W (fun t ht => by
                have htkLt : t < (vws.take kBv.toNat).length := by
                  rw [List.length_take_of_le hkVws]; exact ht
                have htVws : t < vws.length := Nat.lt_of_lt_of_le ht hkVws
                rw [hvsW t (by omega), ← getElem_eq_getD_u32_x vws t htVws,
                  ← getElem_eq_getD_u32_x (vws.take kBv.toNat) t htkLt,
                  List.getElem_take])
              hvwsBnd hrowEnt
          subst hRpool
          have hml3Full : (array (t := i32) (cert + cpos * 4#64 + 12#64) vws ⋆
              array (t := i32) cert (certs.take (cpos.toNat + 3)) ⋆
              array (t := i32) cnf cs ⋆
              Vxg2WorkSlices work outWs offsWs valsWs poolW mrkWs tqWs tmpWs ⋆ R) ml3 := by
            unfold Vxg2WorkSlices; framecalc using hml3
          exact vxg2_base_xor_unit_tail_wp hctx hnv8192 hrhsBvNat hkVws hv0LtPre
            hpoolWL hpoolOk1 hrowEnt hmMerge hml3Full

private def vxg2BaseMaskTailExpr (work vptr nXors gotMask expMask : BitVec 64)
    (kBv rhsBv : BitVec 32) : Expr Val Cont [i64] :=
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool (by decide),
          args := (Arg.var gotMask, Arg.var expMask, ()) } fun p =>
    .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ()))
      (.let_ { sig := [i64, i64], code := OpCode.mul i64,
               args := (Arg.var nXors, Arg.imm 8, ()) } fun p =>
        .let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p.fst, Arg.imm 0, ()) } fun p_1 =>
          .let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_1.fst, Arg.imm 4, ()) } fun p_2 =>
            .let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (work + 196608#64), Arg.var p_2.fst, ()) } fun p_3 =>
              .store (t := i32) (Arg.var kBv) (Arg.var p_3.fst)
                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_4 =>
                  .let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p_4.fst, Arg.imm 4, ()) } fun p_5 =>
                    .let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (work + 196608#64), Arg.var p_5.fst, ()) } fun p_6 =>
                      .store (t := i32) (Arg.var rhsBv) (Arg.var p_6.fst)
                        (vxg2BasePoolLoopExpr work vptr p.fst kBv rhsBv)))

private theorem vxg2_base_xor_mask_tail_wp {Γ : Env}
    {cnf cert cpos work nXors gotMask : BitVec 64} {kBv rhsBv : BitVec 32}
    {cs certs outWs offsWs valsWs poolWs mrkWs tqWs tmpWs : List (BitVec 32)}
    {nv : Nat} {F0 Facc : List (List Nat)} {R : Mem 64 → Prop} {ml2 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hctx : Vxg2BaseCtx Γ cnf cert work nXors cs certs outWs offsWs valsWs poolWs mrkWs tqWs tmpWs
      nv F0 Facc R Q X)
    (hret0 : Q (0#64, ()) ml2)
    (hnv8192 : nv ≤ 8192) (hnxLt : nXors.toNat < 2048)
    (hkBv6 : kBv.toNat ≤ 6) (hrhsBvNat : rhsBv.toNat ≤ 1)
    (hcpos3 : cpos.toNat + 3 ≤ certs.length)
    (hvptrEq : cert + cpos * 4#64 + 12#64 = cert + BitVec.ofNat 64 (4 * (cpos.toNat + 3)))
    (hallVarLt : ∀ j < kBv.toNat, (certs.getD (cpos.toNat + 3 + j) 0#32).toNat < nv)
    (hkVws : kBv.toNat ≤ (certs.drop (cpos.toNat + 3)).length)
    (hk1 : 1 ≤ kBv.toNat)
    (hgotOk : ∀ j < 2 ^ kBv.toNat, gotMask.getLsbD j = true →
      ∀ α : Nat → Bool, ClausesSat α F0 →
        ClauseSat α (xorMaskClause ((certs.drop (cpos.toNat + 3)).take kBv.toNat |>.map
          BitVec.toNat) j))
    (hm : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkWs tqWs tmpWs ⋆ R) ml2) :
    wp Γ Q X (vxg2BaseMaskTailExpr work (cert + cpos * 4#64 + 12#64) nXors gotMask
      (parityMask64 kBv.toNat (rhsBv != 0#32)) kBv rhsBv) ml2 := by
  unfold vxg2BaseMaskTailExpr
  let vws := certs.drop (cpos.toNat + 3)
  let varList := (vws.take kBv.toNat).map BitVec.toNat
  have hvwsL : vws.length = certs.length - (cpos.toNat + 3) := List.length_drop
  have hkVws' : kBv.toNat ≤ vws.length := hkVws
  have hvarListL : varList.length = kBv.toNat := by simp [varList, hkVws']
  have hvwsGet : ∀ j < vws.length, vws.getD j 0#32 = certs.getD (cpos.toNat + 3 + j) 0#32 := by
    intro j hj
    rw [← getElem_eq_getD_u32_x vws j hj, ← getElem_eq_getD_u32_x certs _ (by omega)]
    exact List.getElem_drop
  have hrbaseNat : (nXors * 8#64).toNat = 8 * nXors.toNat := bv64_mul8_x nXors (by omega)
  have hidxP0 : ((nXors * 8#64 + 0#64) * 4#64).toNat / 4 = 8 * nXors.toNat := by
    rw [idx32_add_bv_x _ 0#64 (by rw [hrbaseNat]; change 8 * nXors.toNat + 0 < 2 ^ 60; omega),
      hrbaseNat]; change 8 * nXors.toNat + 0 = _; omega
  have hidxP1 : ((nXors * 8#64 + 1#64) * 4#64).toNat / 4 = 8 * nXors.toNat + 1 := by
    rw [idx32_add_bv_x _ 1#64 (by rw [hrbaseNat]; change 8 * nXors.toNat + 1 < 2 ^ 60; omega),
      hrbaseNat]; rfl
  have hpoolL := hctx.hlens.2.2.2.1
  have hst0 : ((nXors * 8#64 + 0#64) * 4#64).toNat / 4 < poolWs.length := by omega
  have hst1 : ((nXors * 8#64 + 1#64) * 4#64).toNat / 4 < poolWs.length := by omega
  have hv0LtPre : (vws.getD 0 0#32).toNat < nv := by
    rw [hvwsGet 0 (by omega)]; exact hallVarLt 0 (by omega)
  have hvwsBnd : ∀ v ∈ (vws.take kBv.toNat).map BitVec.toNat, v < nv := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
    rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
    simp only [List.length_take, hvwsL] at ht
    rw [List.getElem_take, getElem_eq_getD_u32_x vws t (by omega), hvwsGet t (by omega)]
    exact hallVarLt t (by omega)
  have hmSplit : (array (t := i32) (cert + cpos * 4#64 + 12#64) vws ⋆
      (array (t := i32) cert (certs.take (cpos.toNat + 3)) ⋆
        array (t := i32) cnf cs ⋆
        Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkWs tqWs tmpWs ⋆ R)) ml2 := by
    have hm' := hm
    rw [array32_split_at cert certs (off := cpos.toNat + 3) hcpos3, ← hvptrEq] at hm'
    framecalc using hm'
  have hmMerge : ∀ outX valsX poolX tmpX mX,
      (array (t := i32) (cert + cpos * 4#64 + 12#64) vws ⋆
        array (t := i32) cert (certs.take (cpos.toNat + 3)) ⋆
        array (t := i32) cnf cs ⋆
        Vxg2WorkSlices work outX offsWs valsX poolX mrkWs tqWs tmpX ⋆ R) mX →
      (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        Vxg2WorkSlices work outX offsWs valsX poolX mrkWs tqWs tmpX ⋆ R) mX := by
    intro outX valsX poolX tmpX mX hmX
    have hsp := (array32_split_at cert certs hcpos3).symm
    have hmX' : ((array (t := i32) cert (certs.take (cpos.toNat + 3)) ⋆
        array (t := i32) (cert + BitVec.ofNat 64 (4 * (cpos.toNat + 3)))
          (certs.drop (cpos.toNat + 3))) ⋆
        (array (t := i32) cnf cs ⋆
          Vxg2WorkSlices work outX offsWs valsX poolX mrkWs tqWs tmpX ⋆ R)) mX := by
      rw [← hvptrEq]; framecalc using hmX
    rw [hsp] at hmX'; framecalc using hmX'
  unfold Vxg2WorkSlices at hmSplit
  have hmPoolPre : (array (t := i32) (cert + cpos * 4#64 + 12#64) vws ⋆
      array (t := i32) (work + 196608#64) poolWs ⋆
      (array (t := i32) cert (certs.take (cpos.toNat + 3)) ⋆
        array (t := i32) cnf cs ⋆
        array (t := i32) work outWs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
        array (t := i32) (work + 131072#64) valsWs ⋆
        array (t := i32) (work + 262144#64) mrkWs ⋆
        array (t := i32) (work + 327680#64) tqWs ⋆
        array (t := i32) (work + 393216#64) tmpWs ⋆ R)) ml2 := by
    framecalc using hmSplit
  clear hmSplit hm
  generalize hRpool :
    (array (t := i32) cert (certs.take (cpos.toNat + 3)) ⋆
      array (t := i32) cnf cs ⋆
      array (t := i32) work outWs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
      array (t := i32) (work + 131072#64) valsWs ⋆
      array (t := i32) (work + 262144#64) mrkWs ⋆
      array (t := i32) (work + 327680#64) tqWs ⋆
      array (t := i32) (work + 393216#64) tmpWs ⋆ R) = R_pool at hmPoolPre
  sym =>
    fsteps_nogrp
    ftactic =>
      have hgotEq : gotMask = parityMask64 kBv.toNat (rhsBv != 0#32) := ‹_›
      have hpm : (gotMask &&& parityMask64 kBv.toNat (rhsBv != 0#32)) =
          parityMask64 kBv.toNat (rhsBv != 0#32) := by
        rw [hgotEq]; apply BitVec.eq_of_toNat_eq; simp
      have hrowEnt : XorRowEntailed F0 ⟨varList, rhsBv != 0#32⟩ :=
        xorRowEntailed_of_subsumed_parityMask64 (by rw [hvarListL]; omega)
          (by rw [hvarListL]; omega) (by rw [hvarListL]; exact hpm)
          (by rw [hvarListL]; exact hgotOk)
      rename_i _ pool0 hpool0Eq hpool0L hm0 _ pool1 hpool1Eq hpool1L hmP1
      have hpool1L16 : pool1.length = 16384 := by omega
      have hpool1Pre : ∀ i < 8 * nXors.toNat, pool1.getD i 0#32 = poolWs.getD i 0#32 := by
        intro i hi; rw [hpool1Eq, hidxP1, getD_set_ne_x _ _ _ (by omega),
          hpool0Eq, hidxP0, getD_set_ne_x _ _ _ (by omega)]
      have hpool1_0 : pool1.getD (8 * nXors.toNat) 0#32 = kBv := by
        rw [hpool1Eq, hidxP1, getD_set_ne_x _ _ _ (by omega),
          hpool0Eq, hidxP0, getD_set_self_x _ _ _ _ (by omega)]
      have hpool1_1 : pool1.getD (8 * nXors.toNat + 1) 0#32 = rhsBv := by
        rw [hpool1Eq, hidxP1, getD_set_self_x _ _ _ _ (by omega)]
      subst hRpool
      refine vxg2_base_xor_pool_loop_wp hctx hnv8192 hnxLt hkBv6 hrhsBvNat
        hkVws hv0LtPre hvwsBnd hrowEnt hpoolL hpool1L16
        hpool1Pre hpool1_0 hpool1_1 hmMerge ?_
      framecalc using hmP1

public theorem vxg2_step_base_xor_wp (Γ : Env)
    (hPop : Γ.Has "vxg2_popcnt32" vxg2Popcnt32Spec)
    (hMask : Γ.Has "vxg2_expected_mask64" vxg2ExpectedMask64Spec)
    (hSub : Γ.Has "vxg2_check_subsumed_slot" vxg2CheckSubsumedSlotSpec)
    (hApp : Γ.Has "vxg2_append_clause" vxg2AppendClauseSpec) :
    ∀ xs m Q X, vxg2StepBaseXorSpec xs m Q X →
      Func.wp Γ vxg2_step_base_xor_body xs m Q X := by
  rintro ⟨cnf, cert, cpos, work, nXors, ⟨⟩⟩ mem Q X
    ⟨cs, certs, outWs, offsWs, valsWs, poolWs, mrkWs, tqWs, tmpWs, nv, F0, Facc, R,
      hm, hlens, hnvEq, hnv8192, hcs16384, hdecCs, hscan, hdecOut, hinv, hvals, hpool,
      hcpos3, hcert60, hk1, hk6, hcertFit, hQ⟩
  have hcs4 : 4 ≤ cs.length := hdecCs.1
  have hret0 : Q (0#64, ()) mem :=
    hQ 0#64 outWs valsWs poolWs tmpWs mem hlens (Or.inl rfl) hvals ⟨Facc, hdecOut, hinv⟩
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm
  have hctx : Vxg2BaseCtx Γ cnf cert work nXors cs certs outWs offsWs valsWs poolWs mrkWs tqWs tmpWs
      nv F0 Facc R Q X :=
    ⟨hPop, hMask, hSub, hApp, hlens, hdecCs, hscan, hdecOut, hinv, hvals, hpool, hQ⟩
  clear hPop hMask hSub hApp hlens hdecCs hscan hdecOut hinv hvals hpool hQ
  have hidx1 : ((cpos + 1#64) * 4#64).toNat / 4 = cpos.toNat + 1 :=
    idx32_add_bv_x cpos 1#64 (by show cpos.toNat + 1 < 2 ^ 60; omega)
  have hidx2 : ((cpos + 2#64) * 4#64).toNat / 4 = cpos.toNat + 2 :=
    idx32_add_bv_x cpos 2#64 (by show cpos.toNat + 2 < 2 ^ 60; omega)
  have hload1 : ((cpos + 1#64) * 4#64).toNat / 4 < certs.length := by rw [hidx1]; omega
  have hload2 : ((cpos + 2#64) * 4#64).toNat / 4 < certs.length := by rw [hidx2]; omega
  have hkEq : certs[((cpos + 1#64) * 4#64).toNat / 4]'hload1 = certs.getD (cpos.toNat + 1) 0#32 :=
    getElem_idx_eq_getD_x certs hload1 (by omega) hidx1
  have hrEq : certs[((cpos + 2#64) * 4#64).toNat / 4]'hload2 = certs.getD (cpos.toNat + 2) 0#32 :=
    getElem_idx_eq_getD_x certs hload2 (by omega) hidx2
  unfold Func.wp vxg2_step_base_xor_body
  sym =>
    fsteps
    ftactic =>
      have hrhsLe1 : (certs.getD (cpos.toNat + 2) 0#32).toNat ≤ 1 := by
        have h1 : ¬ (1 : BitVec 32).toNat <
            certs[(cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat := ‹_›
        have h2N :
            (cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cpos.toNat + 2 := by omega
        simp only [getElem_eq_getD_u32_x, h2N, show (1 : BitVec 32).toNat = 1 from rfl] at h1
        omega
      have hnxLt : nXors.toNat < 2048 := by
        have h1 : ¬ (2048 : BitVec 64).toNat ≤ nXors.toNat := hc
        change ¬ 2048 ≤ nXors.toNat at h1; omega
      clear hc
      generalize certs[((cpos + 1#64) * 4#64).toNat / 4]'hload1 = kBv at hkEq ⊢
      generalize certs[((cpos + 2#64) * 4#64).toNat / 4]'hload2 = rhsBv at hrEq ⊢
      have hkBvNat : kBv.toNat = (certs.getD (cpos.toNat + 1) 0#32).toNat := by rw [hkEq]
      have hrhsBvNat : rhsBv.toNat ≤ 1 := by rw [hrEq]; exact hrhsLe1
      have hkBv1 : 1 ≤ kBv.toNat := by rw [hkBvNat]; exact hk1
      have hkBv6 : kBv.toNat ≤ 6 := by rw [hkBvNat]; exact hk6
      have h2kPos : 1 ≤ 2 ^ (kBv.toNat - 1) := Nat.one_le_two_pow
      have hcertFitK : cpos.toNat + 3 + kBv.toNat + 2 ^ (kBv.toNat - 1) ≤ certs.length := by
        rw [hkBvNat]; exact hcertFit
      have hvptrEq :
          cert + cpos * 4#64 + 12#64 = cert + BitVec.ofNat 64 (4 * (cpos.toNat + 3)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        change (cpos.toNat * (4 % 2 ^ 64) % 2 ^ 64 + 12) % 2 ^ 64 = (4 * (cpos.toNat + 3)) % 2 ^ 64
        omega
      let vws := certs.drop (cpos.toNat + 3)
      have hvwsL : vws.length = certs.length - (cpos.toNat + 3) := List.length_drop
      have hkVws : kBv.toNat ≤ vws.length := by rw [hvwsL]; omega
      have hvwsGet : ∀ j < vws.length, vws.getD j 0#32 = certs.getD (cpos.toNat + 3 + j) 0#32 := by
        intro j hj
        rw [← getElem_eq_getD_u32_x vws j hj, ← getElem_eq_getD_u32_x certs _ (by omega)]
        exact List.getElem_drop
      -- Loop 1: check `vptr[t] < nv`
      refine wp_loop_inv (ts := [i32, i64])
        (fun (_, t, ()) ml1 => ml1 = mem ∧ t.toNat ≤ kBv.toNat ∧
          ∀ j < t.toNat, (certs.getD (cpos.toNat + 3 + j) 0#32).toNat < nv)
        (fun (_, t, ()) _ => kBv.toNat - t.toNat)
        (fun J1 hJ1 => ?_) (fun J1 (prevV, t, ()) ml1 h1 ih1 => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h⟩
      · rcases h1 with ⟨rfl, htLe, hvarLt⟩
        by_cases htLt : t.toNat < kBv.toNat
        · have htCond : t.toNat < kBv.toNat % 2 ^ 64 := by
            rw [bv32_toNat_mod64_x]; exact htLt
          have ht1 : (t + 1).toNat = t.toNat + 1 :=
            bv64_add_x t 1 (by show t.toNat + 1 < 2 ^ 64; omega)
          have hloadVt : (cpos * 4#64 + 12#64 + t * 4#64).toNat / 4 < certs.length := by
            have hmul :
                (cpos * 4#64 + 12#64 + t * 4#64).toNat = 4 * (cpos.toNat + 3 + t.toNat) := by
              rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul]
              change ((cpos.toNat * (4 % 2 ^ 64) % 2 ^ 64 + 12) % 2 ^ 64 +
                t.toNat * (4 % 2 ^ 64) % 2 ^ 64) % 2 ^ 64 = 4 * (cpos.toNat + 3 + t.toNat)
              omega
            rw [hmul]; omega
          sym =>
            fsteps
            all_goals
              tactic =>
                first
                | exact hret0
                | omega
                | (have hvtLt : ¬ (cs[4 / 4]'(by omega)).toNat % 2 ^ 64 ≤
                      certs[(cpos.toNat * (4 % 2 ^ 64) % 2 ^ 64 +
                        t.toNat * (4 % 2 ^ 64) % 2 ^ 64 + 12) / 4].toNat % 2 ^ 64 := ‹_›
                   have htN : (cpos.toNat * (4 % 2 ^ 64) % 2 ^ 64 +
                       t.toNat * (4 % 2 ^ 64) % 2 ^ 64 + 12) / 4 =
                       cpos.toNat + 3 + t.toNat := by omega
                   simp only [getElem_eq_getD_u32_x, bv32_toNat_mod64_x, htN] at hvtLt
                   rw [show (4 : Nat) / 4 = 1 from rfl, ← hnvEq] at hvtLt
                   refine ⟨rfl, by omega, fun j hj => ?_⟩
                   rw [ht1] at hj
                   by_cases hjt : j = t.toNat
                   · subst hjt; omega
                   · exact hvarLt j (by omega))
        · have htNotCond : ¬ t.toNat < kBv.toNat % 2 ^ 64 := by
            rw [bv32_toNat_mod64_x]; exact htLt
          have htEq : t.toNat = kBv.toNat := by omega
          have hallVarLt : ∀ j < kBv.toNat, (certs.getD (cpos.toNat + 3 + j) 0#32).toNat < nv :=
            htEq ▸ hvarLt
          let varList := (vws.take kBv.toNat).map BitVec.toNat
          have hvarListL : varList.length = kBv.toNat := by simp [varList, hvwsL]; omega
          have hscanB := scanClausesRel_bounds hcs4 hctx.hscan
          have h2kLe64 : 2 ^ kBv.toNat ≤ 64 :=
            Nat.pow_le_pow_right (by decide : 0 < 2) hkBv6
          have hlim2 : ((1#32 : BitVec 32) <<< (kBv.toNat % 32)).toNat = 2 ^ kBv.toNat := by
            rw [Nat.mod_eq_of_lt (by omega : kBv.toNat < 32), BitVec.toNat_shiftLeft,
              show (1#32).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
              Nat.mod_eq_of_lt (by omega)]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_loop_inv (ts := [i64, i64, i32])
                (fun (evIdx, gotMask, m, ()) ml2 =>
                  ml2 = ml1 ∧ m.toNat ≤ 2 ^ kBv.toNat ∧
                  (∃ c0 : Nat, evIdx.toNat + c0 =
                    parityCountBefore kBv.toNat (rhsBv != 0#32) m.toNat) ∧
                  ∀ j < 2 ^ kBv.toNat, gotMask.getLsbD j = true →
                    ∀ α : Nat → Bool, ClausesSat α F0 → ClauseSat α (xorMaskClause varList j))
                (fun (_, _, m, ()) _ => 2 ^ kBv.toNat - m.toNat)
                (fun J2 hJ2 => ?_) (fun J2 (evIdx, gotMask, m, ()) ml2 h2 ih2 => ?_)
              · sym =>
                  fsteps
                  tactic =>
                    exact ⟨rfl, Nat.zero_le _,
                      ⟨parityCountBefore kBv.toNat (rhsBv != 0#32) 0, Nat.zero_add _⟩,
                      fun j _ hbit => by
                        have hz : (0 : BitVec 64).getLsbD j = false := BitVec.getLsbD_zero
                        rw [hz] at hbit; nomatch hbit⟩
              · rcases h2 with ⟨rfl, hmLe, hevEq, hgotOk⟩
                dsimp only [Blocks.get]
                sym =>
                  fsteps
                  · ftactic =>
                      have hmLt : m.toNat < 2 ^ kBv.toNat := by
                        have hlt : m.toNat < ((1#32 : BitVec 32) <<< (kBv.toNat % 32)).toNat :=
                          ‹_›
                        rwa [hlim2] at hlt
                      refine wp_call_of_spec _ _ (hctx.hPop (m, ()) ml2 _ X ?_)
                      unfold vxg2Popcnt32Spec; dsimp only
                      have hm1 : (m + 1#32).toNat = m.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      have hm1' : (m + 1 : BitVec 32).toNat = m.toNat + 1 := hm1
                      have hmOf : BitVec.ofNat 32 m.toNat = m := by
                        apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m.isLt]
                      have hpopIff : (vxg2Popcnt32 m &&& 1#32) = (rhsBv ^^^ 1#32) ↔
                          maskParity kBv.toNat m.toNat = !(rhsBv != 0#32) := by
                        simpa only [hmOf] using popcnt_and1_eq_rhs_xor1_iff hkBv6 hmLt hrhsBvNat
                      generalize hvpop : vxg2Popcnt32 m = popVal at hpopIff ⊢
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hpar : (popVal &&& 1#32) = (rhsBv ^^^ 1#32) := ‹_›
                            have hmp : maskParity kBv.toNat m.toNat = !(rhsBv != 0#32) :=
                              hpopIff.mp hpar
                            have hevLt : evIdx.toNat < 2 ^ (kBv.toNat - 1) := by
                              rcases hevEq with ⟨c0, hc0⟩
                              have hpLt := parityCountBefore_lt hkBv1 hkBv6 hmLt hmp
                              omega
                            have hidxEv :
                                ((cpos + 3#64 + BitVec.setWidth 64 kBv + evIdx) * 4#64).toNat / 4 =
                                cpos.toNat + 3 + kBv.toNat + evIdx.toNat := by
                              have hc3 : (cpos + 3#64).toNat = cpos.toNat + 3 :=
                                bv64_add_x cpos 3#64 (by show cpos.toNat + 3 < 2 ^ 64; omega)
                              have ha : (cpos + 3#64 + BitVec.setWidth 64 kBv).toNat =
                                  cpos.toNat + 3 + kBv.toNat := by
                                rw [bv64_add_x _ _ (by rw [hc3, bv_setWidth64_toNat_x]; omega),
                                  hc3, bv_setWidth64_toNat_x]
                              rw [idx32_add_bv_x _ evIdx (by rw [ha]; omega), ha]
                            have hloadEv :
                                ((cpos + 3#64 + BitVec.setWidth 64 kBv + evIdx) * 4#64).toNat / 4 <
                                certs.length := by rw [hidxEv]; omega
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  let ciRaw :=
                                    certs[((cpos + 3#64 + BitVec.setWidth 64 kBv + evIdx) *
                                      4#64).toNat / 4]'hloadEv
                                  have hciLt : ciRaw.toNat < (cs.getD 2 0#32).toNat := by
                                    dsimp only [ciRaw]
                                    have h1 := hc
                                    simp only [getElem_eq_getD_u32_x, bv32_toNat_mod64_x] at h1 ⊢
                                    have hlt := Nat.lt_of_not_le h1
                                    have hEq :
                                        (certs.getD
                                          (((cpos + 3#64 + BitVec.setWidth 64 kBv + evIdx) *
                                            4#64).toNat / 4) 0#32).toNat =
                                        (certs.getD
                                          (((cpos.toNat + 3 + kBv.toNat) % 2 ^ 64 +
                                            evIdx.toNat) % 2 ^ 64 * (4 % 2 ^ 64) %
                                            2 ^ 64 / 4) 0#32).toNat :=
                                      congrArg (fun idx => (certs.getD idx 0#32).toNat)
                                        (by rw [hidxEv]; omega)
                                    have hEq2 :
                                        (certs.getD
                                          ((cpos.toNat + 3 + kBv.toNat + evIdx.toNat) % 2 ^ 64 *
                                            (4 % 2 ^ 64) % 2 ^ 64 / 4) 0#32).toNat =
                                        (certs.getD
                                          (((cpos + 3#64 + BitVec.setWidth 64 kBv + evIdx) *
                                            4#64).toNat / 4) 0#32).toNat :=
                                      congrArg (fun idx => (certs.getD idx 0#32).toNat)
                                        (by rw [hidxEv]; omega)
                                    simp only [Nat.reduceDiv] at hlt
                                    omega
                                  have hnClsLe : (cs.getD 2 0#32).toNat ≤ 16384 := by
                                    obtain ⟨_, _, _, _, htot4, htotLe, offsD, hoffsDL, hscanD⟩ :=
                                      hctx.hdecCs
                                    have hdB := scanClausesRel_bounds
                                      (by rw [List.length_take]; omega) hscanD
                                    have htkL := hscanB.2.2.1
                                    rw [List.length_take, hctx.hlens.2.1] at htkL; omega
                                  have hciOffLt : ciRaw.toNat < offsWs.length := by
                                    rw [hctx.hlens.2.1]; omega
                                  have hloadOffRaw :
                                      (BitVec.setWidth 64 ciRaw * 4#64).toNat / 4 <
                                      offsWs.length := by
                                    rw [idx32_bv_x _ (by rw [bv_setWidth64_toNat_x]; omega),
                                      bv_setWidth64_toNat_x]
                                    exact hciOffLt
                                  have hciTk :
                                      ciRaw.toNat < (offsWs.take (cs.getD 2 0#32).toNat).length :=
                                    by rw [List.length_take, hctx.hlens.2.1]; omega
                                  have hlk := scanClausesRel_lookup hctx.hscan hciTk
                                  rw [List.getElem_take] at hlk
                                  unfold Vxg2WorkSlices at hm
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      let offBv := BitVec.setWidth 64 (offsWs[ciRaw.toNat]'hciOffLt)
                                      have hmSplit :
                                          (array (t := i32) (cert + cpos * 4#64 + 12#64) vws ⋆
                                            (array (t := i32) cert (certs.take (cpos.toNat + 3)) ⋆
                                              array (t := i32) cnf cs ⋆
                                              array (t := i32) work outWs ⋆
                                              array (t := i32) (work + 65536#64) offsWs ⋆
                                              array (t := i32) (work + 131072#64) valsWs ⋆
                                              array (t := i32) (work + 196608#64) poolWs ⋆
                                              array (t := i32) (work + 262144#64) mrkWs ⋆
                                              array (t := i32) (work + 327680#64) tqWs ⋆
                                              array (t := i32) (work + 393216#64) tmpWs ⋆ R))
                                            ml2 := by
                                        have hm' := hm
                                        rw [array32_split_at cert certs
                                          (off := cpos.toNat + 3) hcpos3, ← hvptrEq] at hm'
                                        framecalc using hm'
                                      refine wp_call_of_spec _ _ (hctx.hSub
                                        (cnf, offBv, work + 131072#64, cert + cpos * 4#64 + 12#64,
                                          kBv, m, ()) ml2 _ X
                                        ⟨cs, valsWs, vws, nv,
                                          array (t := i32) cert (certs.take (cpos.toNat + 3)) ⋆
                                            array (t := i32) work outWs ⋆
                                            array (t := i32) (work + 65536#64) offsWs ⋆
                                            array (t := i32) (work + 196608#64) poolWs ⋆
                                            array (t := i32) (work + 262144#64) mrkWs ⋆
                                            array (t := i32) (work + 327680#64) tqWs ⋆
                                            array (t := i32) (work + 393216#64) tmpWs ⋆ R,
                                          by framecalc using hmSplit,
                                          by dsimp only [offBv]; rw [bv_setWidth64_toNat_x]
                                             exact hlk.2.2.1,
                                          by dsimp only [offBv]; rw [bv_setWidth64_toNat_x]
                                             exact hlk.2.2.2.2.1,
                                          by dsimp only [offBv]; rw [bv_setWidth64_toNat_x]
                                             exact hscanB.2.2.2 _ hlk.2.2.2.2.2.1,
                                          hkBv6, by simp [hvwsL]; omega, hmLt,
                                          fun t ht => by
                                            rw [hvwsGet t (by omega)]; exact hallVarLt t ht,
                                          by rw [hctx.hlens.2.2.1]; omega,
                                          by omega, by rw [hctx.hlens.2.2.1]; decide, by omega, ?_⟩)
                                      intro rSub hrSub01 hsubOk
                                      sym =>
                                        fsteps
                                        · tactic => rw [hm1']; omega
                                        · tactic =>
                                            have hrSub1 : rSub = 1#64 := by
                                              rcases hrSub01 with rfl | rfl <;>
                                                first | contradiction | rfl
                                            have hsub := hsubOk hrSub1
                                            dsimp only [offBv] at hsub
                                            rw [bv_setWidth64_toNat_x] at hsub
                                            have hclEnt :=
                                              clauseSat_xorMask_of_subsumes hctx.hvals
                                                hlk.2.2.2.2.2.1
                                                (hscanB.2.2.2 _ hlk.2.2.2.2.2.1) hsub
                                            have hev1 : (evIdx + 1 : BitVec 64).toNat =
                                                evIdx.toNat + 1 :=
                                              bv64_add_x evIdx 1
                                                (by show evIdx.toNat + 1 < 2 ^ 64; omega)
                                            refine ⟨rfl, by rw [hm1']; omega, ?_,
                                              fun j hj hbit => ?_⟩
                                            · rcases hevEq with ⟨c0, hc0⟩
                                              refine ⟨c0, ?_⟩
                                              rw [hev1, hm1', parityCountBefore_succ, hmp,
                                                beq_self_eq_true]
                                              simp only [↓reduceIte]; omega
                                            · have hshEq :
                                                  ((1 : BitVec 64) <<<
                                                    ((BitVec.setWidth 64 m).toNat % 64)) =
                                                  (1#64 <<< BitVec.ofNat 64 m.toNat) := by
                                                apply BitVec.eq_of_toNat_eq
                                                change ((1#64) <<<
                                                    ((BitVec.setWidth 64 m).toNat % 64)).toNat =
                                                  ((1#64) <<< (BitVec.ofNat 64 m.toNat).toNat).toNat
                                                rw [bv_setWidth64_toNat_x, BitVec.toNat_ofNat,
                                                  Nat.mod_eq_of_lt (by omega : m.toNat < 64),
                                                  Nat.mod_eq_of_lt (by omega : m.toNat < 2 ^ 64)]
                                              rw [hshEq, bit64_or_shl_getLsbD gotMask
                                                (by omega) (by omega)] at hbit
                                              rcases Bool.or_eq_true_iff.mp hbit with hprev | hcur
                                              · exact hgotOk j hj hprev
                                              · have hjm := beq_iff_eq.mp hcur; subst hjm
                                                exact hclEnt
                        · tactic => rw [hm1']; omega
                        · tactic =>
                            have hpar : ¬ (popVal &&& 1#32) = (rhsBv ^^^ 1#32) := ‹_›
                            refine ⟨rfl, by rw [hm1']; omega, ?_, hgotOk⟩
                            rcases hevEq with ⟨c0, hc0⟩
                            refine ⟨c0, ?_⟩
                            have hmpNe :
                                (maskParity kBv.toNat m.toNat == !(rhsBv != 0#32)) = false := by
                              apply beq_false_of_ne; intro hmp
                              exact hpar (hpopIff.mpr hmp)
                            rw [hm1', parityCountBefore_succ, hmpNe]
                            simp only [Bool.false_eq_true, ↓reduceIte]; omega
                  · ftactic =>
                      refine wp_call_of_spec _ _ (hctx.hMask (kBv, rhsBv, ()) ml2 _ X ?_)
                      unfold vxg2ExpectedMask64Spec; dsimp only
                      exact vxg2_base_xor_mask_tail_wp hctx hret0 hnv8192 hnxLt hkBv6 hrhsBvNat
                        hcpos3 hvptrEq hallVarLt hkVws hkBv1 hgotOk hm

end LeanQbe.T.Examples.Vibesat.Xor
