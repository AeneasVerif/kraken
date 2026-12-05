/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_gates
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_count_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_and_clause
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_try_xor_ite
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_xor_k
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractGatesHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractGatesHelpers2
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractGatesSteps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractGatesSteps2
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractGatesSteps3
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_congruence_extract_gates`
(`Proofs.Congruence.kissat_congruence_extract_gates`)

Certifies `Src.Congruence.kissat_congruence_extract_gates` against canonical
`Spec.Congruence.congExtractGatesSpec` (`0` `FullMem`, `0` `Proof.*`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private theorem eg_hdr_set_res_sz_id (h : FullHdr) : h.set_res_sz h.res_sz = h := by
  cases h; rfl

public theorem kissat_congruence_extract_gates_wp {Γ : Env}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hCountBins : Γ.Has "kissat_congruence_count_binaries" congCountBinsSpec)
    (hExtAnd : Γ.Has "kissat_congruence_extract_and_clause" congExtractAndClauseSpec)
    (hTryXorIte : Γ.Has "kissat_congruence_try_xor_ite" congTryXorIteSpec)
    (hExtractXorK : Γ.Has "kissat_congruence_extract_xor_k" congExtractXorKSpec) :
    ∀ a m Q X, congExtractGatesSpec a m Q X →
      Func.wp Γ kissat_congruence_extract_gates_body a m Q X := by
  rintro ⟨hp, g_start, g_cap, tick_lim, ⟨⟩⟩ m0 Q X
    ⟨F0, F_cur, h, vs, R, hdb, hcb, hlen, har_inv, har_nd, hwat, hval, hext, hmk, hlvl0, hdnz,
      hgs, hgcap, hseq0, hm0, hQ⟩
  have hmx := hdb.max_vars_lt; have hcv_le := hdb.cur_vars_le
  unfold dimacsBound at hmx
  have inv0 : EgInv F0 F_cur h vs :=
    ⟨hdb, hcb, hlen, har_inv, har_nd, hwat, hval, hext, hmk, hlvl0, hdnz⟩
  unfold Func.wp kissat_congruence_extract_gates_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine eg_call_countBins hCountBins inv0 hm0 fun ws1' m1 _hws1' inv1 hm1 => ?_
      dsimp only at hm1 ⊢
      sym =>
        fsteps_nogrp
        ftactic =>
          dsimp only at hm1 ⊢
          have hnl : (h.cur_vars <<< (1 : BitVec 64)).toNat = 2 * h.cur_vars.toNat := by
            change (h.cur_vars <<< (1 : Nat)).toNat = _
            rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one,
              Nat.mod_eq_of_lt (by omega)]
            omega
          refine eg_init_wp inv1 hgs hgcap hnl hseq0 hm1
            fun vs2 p_sz m2 inv2 ha2 hv2 hwv2 hws2 _hws12 _hws22 _hrr2 hht2 hlim2 hseq2
              _hpref2 hm2 => ?_
          let rhs : Expr Val Cont [i64] := egPass0Expr hp tick_lim g_cap p_sz.1 p_sz.2.1 h.cur_vars
            h.arena h.values h.tarjan_reach h.scratch_buf fun (_, (_, (tk0, ()))) =>
              egPass1Expr hp g_start g_cap tick_lim h.arena h.work_stk1 h.work_stk2
                h.red_refs h.values h.cur_vars h.red_cap tk0 fun (gl1, (tk1, (wn, ()))) =>
              egPass2Expr hp g_cap tick_lim h.arena h.work_stk1 h.work_stk2 h.red_refs h.values
                h.cur_vars gl1 tk1 wn fun (gl2, (tk2, ())) =>
              egPass3Expr hp g_cap tick_lim p_sz.1 h.arena h.work_stk2 h.values h.cur_vars
                gl2 tk2
          have hpass : wp Γ Q X rhs m2 := by
            refine eg_pass0_wp hNext inv2 hgs hgcap rfl hht2 hlim2 hseq2 hm2
              fun ht_cnt p0 tk0 vs0 m0' inv0' ha0 hv0 hwv0 hws0
                _hws10 _hrr0 _hpref0 hht0 hseq0' hm0' => ?_
            have hm0'' : (Eq ((h.set_res_sz h.res_sz).At hp) ⋆
                ArrSet h congExtractGatesArrs vs0 ⋆ R) m0' := by
              rwa [eg_hdr_set_res_sz_id]
            dsimp only
            refine eg_pass1_wp hNext hExtAnd inv0'
              (ha0.trans ha2) (hv0.trans hv2) (hwv0.trans hwv2) (hws0.trans hws2)
              hgs hgcap hht0 hseq0' hm0''
              fun gl1 tk1 wn rsz1 vs' m' inv' ha' hv' hwv' hws' hlo1 hhi1 hwn_le hrr'
                hht1 hseq' hm' => ?_
            dsimp only
            refine eg_pass2_wp hExtAnd inv' ha' hv' hwv' hws' hlo1 hhi1 hgcap hwn_le hrr'
              hht1 hseq' hm'
              fun gl2 tk2 rsz2 vs'' m'' inv'' ha'' hv'' hwv'' hws'' hlo2 hhi2 hht2'
                hseq2' hm'' => ?_
            dsimp only
            exact eg_pass3_wp hNext hTryXorIte hExtractXorK inv'' ha'' hv'' hwv'' hws''
              hlo2 hhi2 hgcap hht2' hseq2' hm'' hQ
          refine (congrArg (fun e : Expr Val Cont [i64] => wp Γ Q X e m2) ?_).mpr hpass
          rfl

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
