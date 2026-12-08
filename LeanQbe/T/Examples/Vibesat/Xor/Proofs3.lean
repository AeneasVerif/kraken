/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Xor.ProofsCert
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `Vibesat.Xor.Proofs3`: FrameCalc WP Proofs for `vxg2_verify_and_apply`, `vxg2_gauss_bytes`
& `ModuleOk vxg2HostEnv vxg2HostMod`

Completes the FrameCalc WP verification (`set_option framecalc.check true`, `<= std3`, `0` sorry)
of all 15 C0 functions of `vxg2HostMod`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Xor

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Vibesat.Ref

/-! ## 1. Pure & Spatial Helpers for `vxg2_verify_and_apply` and `vxg2_gauss_bytes` -/

@[simp] private theorem bv32_toNat_mod_2pow64_p3 (x : BitVec 32) :
    x.toNat % 18446744073709551616 = x.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

private theorem toNat_mod4_of_and3_u32_x (w : BitVec 32) (h : w &&& 3#32 = 0#32) :
    w.toNat % 4 = 0 := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (3#32).toNat = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h1
  exact h1

private theorem toNat_shr2_u32_x (w : BitVec 32) :
    (w >>> (2 : BitVec 32)).toNat = w.toNat / 4 := by
  change (w >>> (2 : BitVec 32).toNat).toNat = w.toNat / 4
  rw [BitVec.toNat_ushiftRight, show (2 : BitVec 32).toNat = 2 from rfl,
    Nat.shiftRight_eq_div_pow]

private theorem region_split_at_x {a b : BitVec 64} {n m1 m2 : Nat}
    (hn : n = m1 + m2) (hb : a + BitVec.ofNat 64 m1 = b) (hfit : m1 + m2 ≤ 2 ^ 64) :
    region a n = (region a m1 ⋆ region b m2) := by
  subst hn hb; exact region_split hfit

private theorem region_merge_eq_p3 {a : BitVec 64} {n m1 m2 : Nat}
    (hn : n = m1 + m2) (hfit : m1 + m2 ≤ 2 ^ 64) :
    (region a m1 ⋆ region (a + BitVec.ofNat 64 m1) m2) = region a n := by
  subst hn; exact (region_split hfit).symm

private theorem array16384_to_region_x {a : BitVec 64} {ws : List (BitVec 32)}
    (hl : ws.length = 16384) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) a ws ⋆ R) m) :
    (region a 65536 ⋆ R) m := by
  refine sep_mono (fun _ ha => ?_) hm
  have hr := array_to_region (t := i32) (by rw [hl]; decide) ha
  simpa [Ty.bytes, Ty.size, i32, hl] using hr

private theorem idx32_cpos_add1 (cpos : BitVec 64) (h : cpos.toNat + 1 < 2 ^ 60) :
    ((cpos + 1#64) * 4#64).toNat / 4 = cpos.toNat + 1 :=
  idx32_add_bv_x cpos 1#64 h

private theorem idx32_cpos_add2 (cpos : BitVec 64) (h : cpos.toNat + 2 < 2 ^ 60) :
    ((cpos + 2#64) * 4#64).toNat / 4 = cpos.toNat + 2 :=
  idx32_add_bv_x cpos 2#64 h

private theorem need_fit_aux {len cpos : Nat} {k32 : BitVec 32}
    (hlen : len < 2 ^ 32) (hcpos : cpos + 4 ≤ len) (hk1 : 1 ≤ k32.toNat) (hk6 : k32.toNat ≤ 6)
    (h : ¬ (2 ^ 64 - cpos + len) % 2 ^ 64 <
      ((3 : BitVec 64).toNat + k32.toNat +
        ((1 : BitVec 64) <<<
          ((2 ^ 32 - (1 : BitVec 32).toNat + k32.toNat) % 2 ^ 32 % 2 ^ 64 % 64)).toNat) % 2 ^ 64) :
    cpos + 3 + k32.toNat + 2 ^ (k32.toNat - 1) ≤ len := by
  have hshAmt : (2 ^ 32 - (1 : BitVec 32).toNat + k32.toNat) % 2 ^ 32 % 2 ^ 64 % 64 =
      k32.toNat - 1 := by
    change (2 ^ 32 - 1 + k32.toNat) % 2 ^ 32 % 2 ^ 64 % 64 = k32.toNat - 1; omega
  have h2powLe : 2 ^ (k32.toNat - 1) ≤ 32 :=
    Nat.pow_le_pow_right (by decide) (by omega : k32.toNat - 1 ≤ 5)
  have h1sh : ((1 : BitVec 64) <<< (k32.toNat - 1)).toNat = 2 ^ (k32.toNat - 1) := by
    rw [BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  rw [hshAmt, h1sh, show (3 : BitVec 64).toNat = 3 from rfl] at h
  omega

private theorem comb_fit_aux {len cpos ns ok : Nat}
    (hlen : len < 2 ^ 32) (hcpos : cpos + 5 ≤ len) (hns : ns < 2 ^ 32) (hok : ok ≤ 6)
    (h : ¬ (2 ^ 64 - cpos + len) % 2 ^ 64 < (5 + ns + ok) % 2 ^ 64) :
    cpos + 5 + ns + ok ≤ len := by omega

private theorem cert_fit_aux {len cpos ns nr : Nat}
    (hlen : len < 2 ^ 32) (hcpos : cpos + 4 ≤ len) (hns : ns < 2 ^ 32) (hnr : nr ≤ 64)
    (h : ¬ (2 ^ 64 - cpos + len) % 2 ^ 64 < (4 + ns + nr % 2 ^ 64 * 2) % 2 ^ 64) :
    cpos + 4 + ns + 2 * nr ≤ len := by omega

private theorem cpos_step_setup1_x {cwords cpos : BitVec 64} {certs : List (BitVec 32)}
    (hcwords : cwords.toNat = certs.length) (hcert32 : certs.length < 2 ^ 32)
    (hcposLt : cpos.toNat < certs.length)
    (hremCond : ¬ (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 < (4 : BitVec 64).toNat) :
    cpos.toNat + 4 ≤ certs.length ∧
    ∃ hld1 : ((cpos + 1#64) * 4#64).toNat / 4 < certs.length,
      certs[((cpos + 1#64) * 4#64).toNat / 4]'hld1 = certs.getD (cpos.toNat + 1) 0#32 := by
  have hrem4 : cpos.toNat + 4 ≤ certs.length := by
    rw [hcwords, show (4 : BitVec 64).toNat = 4 from rfl] at hremCond; omega
  have hidx1 := idx32_cpos_add1 cpos (by omega)
  have hld1 : ((cpos + 1#64) * 4#64).toNat / 4 < certs.length := by rw [hidx1]; omega
  exact ⟨hrem4, hld1, getElem_idx_eq_getD_x certs hld1 (by omega) hidx1⟩

private theorem cpos_step_setup2_x {cwords cpos : BitVec 64} {certs : List (BitVec 32)}
    (hcwords : cwords.toNat = certs.length) (hcert32 : certs.length < 2 ^ 32)
    (hcposLt : cpos.toNat < certs.length) (k : Nat) (hk : k = 4 ∨ k = 5)
    (hremCond : ¬ (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 < (BitVec.ofNat 64 k).toNat) :
    cpos.toNat + k ≤ certs.length ∧
    ∃ hld1 : ((cpos + 1#64) * 4#64).toNat / 4 < certs.length,
    ∃ hld2 : ((cpos + 2#64) * 4#64).toNat / 4 < certs.length,
      certs[((cpos + 1#64) * 4#64).toNat / 4]'hld1 = certs.getD (cpos.toNat + 1) 0#32 ∧
      certs[((cpos + 2#64) * 4#64).toNat / 4]'hld2 = certs.getD (cpos.toNat + 2) 0#32 := by
  have hkNat : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrem : cpos.toNat + k ≤ certs.length := by rw [hcwords, hkNat] at hremCond; omega
  have h1 := idx32_cpos_add1 cpos (by omega)
  have h2 := idx32_cpos_add2 cpos (by omega)
  have hld1 : ((cpos + 1#64) * 4#64).toNat / 4 < certs.length := by rw [h1]; omega
  have hld2 : ((cpos + 2#64) * 4#64).toNat / 4 < certs.length := by rw [h2]; omega
  exact ⟨hrem, hld1, hld2, getElem_idx_eq_getD_x certs hld1 (by omega) h1,
    getElem_idx_eq_getD_x certs hld2 (by omega) h2⟩

private theorem base_branch_bounds_x {cwords cpos : BitVec 64} {certs : List (BitVec 32)}
    (hcwords : cwords.toNat = certs.length) (hcert32 : certs.length < 2 ^ 32)
    (hrem4 : cpos.toNat + 4 ≤ certs.length)
    {hlt1 : (cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 < certs.length}
    (hk1Cond :
      ¬ certs[(cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat <
        (1 : BitVec 32).toNat)
    (hk6Cond :
      ¬ (6 : BitVec 32).toNat <
        certs[(cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat)
    (hneedCond :
      ¬ (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 <
        ((3 : BitVec 64).toNat +
          certs[(cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat +
          ((1 : BitVec 64) <<<
            ((2 ^ 32 - (1 : BitVec 32).toNat +
              certs[(cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat) %
              2 ^ 32 % 2 ^ 64 % 64)).toNat) % 2 ^ 64) :
    1 ≤ (certs.getD (cpos.toNat + 1) 0#32).toNat ∧
    (certs.getD (cpos.toNat + 1) 0#32).toNat ≤ 6 ∧
    cpos.toNat + 3 + (certs.getD (cpos.toNat + 1) 0#32).toNat +
      2 ^ ((certs.getD (cpos.toNat + 1) 0#32).toNat - 1) ≤ certs.length := by
  have h1N : (cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cpos.toNat + 1 := by omega
  simp only [getElem_eq_getD_u32_x, h1N, hcwords] at hk1Cond hk6Cond hneedCond
  have hk1 : 1 ≤ (certs.getD (cpos.toNat + 1) 0#32).toNat := by
    have h1 := show (1 : BitVec 32).toNat = 1 from rfl; omega
  have hk6 : (certs.getD (cpos.toNat + 1) 0#32).toNat ≤ 6 := by
    have h6 := show (6 : BitVec 32).toNat = 6 from rfl; omega
  exact ⟨hk1, hk6, need_fit_aux hcert32 hrem4 hk1 hk6 hneedCond⟩

private theorem comb_branch_bounds_x {cwords cpos : BitVec 64} {certs : List (BitVec 32)}
    (hcwords : cwords.toNat = certs.length) (hcert32 : certs.length < 2 ^ 32)
    (hrem5 : cpos.toNat + 5 ≤ certs.length)
    {hlt1 : (cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 < certs.length}
    {hlt2 : (cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 < certs.length}
    (hokCond :
      ¬ (6 : BitVec 64).toNat <
        certs[(cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64)
    (hcombCond :
      ¬ (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 <
        ((5 : BitVec 64).toNat +
          certs[(cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat +
          certs[(cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat) % 2 ^ 64) :
    cpos.toNat + 5 + (certs.getD (cpos.toNat + 1) 0#32).toNat +
      (certs.getD (cpos.toNat + 2) 0#32).toNat ≤ certs.length := by
  have h1N : (cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cpos.toNat + 1 := by omega
  have h2N : (cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cpos.toNat + 2 := by omega
  simp only [getElem_eq_getD_u32_x, bv32_toNat_mod64_x, h1N, h2N, hcwords] at hokCond hcombCond
  have houtK6 : (certs.getD (cpos.toNat + 2) 0#32).toNat ≤ 6 := by
    have h6 := show (6 : BitVec 64).toNat = 6 from rfl; omega
  exact comb_fit_aux hcert32 hrem5 (certs.getD (cpos.toNat + 1) 0#32).isLt houtK6 hcombCond

private theorem cert_branch_bounds_x {cwords cpos : BitVec 64} {certs : List (BitVec 32)}
    (hcwords : cwords.toNat = certs.length) (hcert32 : certs.length < 2 ^ 32)
    (hrem4 : cpos.toNat + 4 ≤ certs.length)
    {hlt1 : (cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 < certs.length}
    {hlt2 : (cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 < certs.length}
    (hrvCond :
      ¬ (64 : BitVec 64).toNat <
        certs[(cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64)
    (hcertCond :
      ¬ (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 <
        ((4 : BitVec 64).toNat +
          certs[(cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat +
          certs[(cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat %
            2 ^ 64 * (2 : BitVec 64).toNat) % 2 ^ 64) :
    cpos.toNat + 4 + (certs.getD (cpos.toNat + 1) 0#32).toNat +
      2 * (certs.getD (cpos.toNat + 2) 0#32).toNat ≤ certs.length := by
  have h1N : (cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cpos.toNat + 1 := by omega
  have h2N : (cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cpos.toNat + 2 := by omega
  simp only [getElem_eq_getD_u32_x, bv32_toNat_mod64_x, h2N] at hrvCond
  simp only [getElem_eq_getD_u32_x, h1N, h2N, hcwords] at hcertCond
  have hnRv64 : (certs.getD (cpos.toNat + 2) 0#32).toNat ≤ 64 := by
    have h64 := show (64 : BitVec 64).toNat = 64 from rfl; omega
  exact cert_fit_aux hcert32 hrem4 (certs.getD (cpos.toNat + 1) 0#32).isLt hnRv64 hcertCond

private theorem wp_vxg2_st_dispatch {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {st : Val i64} {k : Expr Val Cont [i64]}
    (hst : st = 0#64 ∨ st = 1#64 ∨ st = 2#64)
    (hret1 : Q (1#64, ()) m)
    (hret20 : st = 2#64 → Q (20#64, ()) m)
    (hok : st = 1#64 → wp Γ Q X k m) :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool (by decide),
               args := (Arg.var st, Arg.imm 0, ()) } fun p1 =>
        .jnz (Arg.var p1.fst) (.ret (Arg.imm 1, ()))
          (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool (by decide),
                   args := (Arg.var st, Arg.imm 2, ()) } fun p2 =>
            .jnz (Arg.var p2.fst) (.ret (Arg.imm 20, ())) k)) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hret1
    · tactic => exact hret20 ‹_›
    · tactic =>
        have hne0 : st ≠ 0#64 := ‹_›
        have hne2 : st ≠ 2#64 := ‹_›
        rcases hst with rfl | rfl | rfl
        · exact absurd rfl hne0
        · exact hok rfl
        · exact absurd rfl hne2

/-! ## 2. `vxg2_verify_and_apply` WP Proof -/

private structure Vxg2VerifyCtx (Γ : Env) (cnf cert cwords work : BitVec 64)
    (cs certs offsWs : List (BitVec 32))
    (nv0 : Nat) (F0 : List (List Nat)) (R : Mem 64 → Prop) (Q : Post [i64]) (X : XPost) : Prop where
  hCopy : Γ.Has "vxg2_copy_u32" vxg2CopySpec
  hZero : Γ.Has "vxg2_zero_u32" vxg2ZeroSpec
  hBcp : Γ.Has "vxg2_check_bcp_clause" vxg2CheckBcpClauseSpec
  hApp : Γ.Has "vxg2_append_clause" vxg2AppendClauseSpec
  hBase : Γ.Has "vxg2_step_base_xor" vxg2StepBaseXorSpec
  hComb : Γ.Has "vxg2_step_xor_comb" vxg2StepXorCombSpec
  hCert : Γ.Has "vxg2_cert_gauss_clause" vxg2CertGaussClauseSpec
  hoffsL : offsWs.length = 16384
  hcwords : cwords.toNat = certs.length
  hcert32 : certs.length < 2 ^ 32
  hcs16384 : cs.length ≤ 16384
  hnv8192 : nv0 ≤ 8192
  hdec : Cnf1Decoded cs nv0 F0
  hscan : ScanClausesRel cs (2 * nv0) 4 (cs.getD 3 0#32).toNat
    (offsWs.take (cs.getD 2 0#32).toNat) F0
  hQ : ∀ (r : BitVec 64) (outWs' valsWs' poolWs' mrkWs' tqWs' tmpWs' : List (BitVec 32))
    (mem' : Mem 64),
    Vxg2SliceLens outWs' offsWs valsWs' poolWs' mrkWs' tqWs' tmpWs' →
    (r = 1#64 ∨ r = 20#64) →
    (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vxg2WorkSlices work outWs' offsWs valsWs' poolWs' mrkWs' tqWs' tmpWs' ⋆ R) mem' →
    (r = 20#64 → ¬SatExists F0) →
    (r = 1#64 → ∃ outCls, Cnf1Decoded outWs' nv0 outCls ∧
      (SatExists outCls ↔ SatExists F0)) →
    Q (r, ()) mem'

private def vxg2BcpApplyTailExpr (work cpos nXors rBcp : Val i64) (ulitBv : Val i32)
    (Jstep : Cont [i64, i64]) : Expr Val Cont [i64] :=
  .let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool (by decide),
      args := (Arg.var rBcp, Arg.imm 0, ()) } fun p =>
    .jnz (Arg.var p.fst) (.ret (Arg.imm 1, ()))
      (.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 .bool (by decide),
          args := (Arg.var ulitBv, Arg.imm 4294967295, ()) } fun p =>
        .jnz (Arg.var p.fst) (.ret (Arg.imm 20, ()))
          (.let_
            { sig := [i32, i32], code := OpCode.xor i32,
              args := (Arg.var ulitBv, Arg.imm 1, ()) } fun p =>
            .let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
              .let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                .let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (work + 131072#64), Arg.var p.fst, ()) } fun p =>
                  .load i32 (Arg.var p.fst) fun ld =>
                    .let_
                      { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 .bool (by decide),
                        args := (Arg.var ld, Arg.imm 0, ()) } fun p =>
                      .jnz (Arg.var p.fst) (.ret (Arg.imm 20, ()))
                        (.let_
                          { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var ulitBv, ()) } fun p =>
                          .let_
                            { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                            .let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var (work + 131072#64), Arg.var p.fst, ()) } fun p =>
                              .store (t := i32) (Arg.imm 1) (Arg.var p.fst)
                                (.let_
                                  { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.imm 0, Arg.imm 4, ()) } fun p =>
                                  .let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var (work + 393216#64), Arg.var p.fst, ()) }
                                    fun p =>
                                      .store (t := i32) (Arg.var ulitBv) (Arg.var p.fst)
                                        (.call (as := [i64, i64, i64]) (bs := [i64])
                                          "vxg2_append_clause"
                                          (Arg.var work, Arg.var (work + 393216#64),
                                            Arg.imm 1, ()) fun _ =>
                                          .let_
                                            { sig := [i64, i64], code := OpCode.add i64,
                                              args := (Arg.var cpos, Arg.imm 3, ()) } fun p =>
                                            .jump Jstep (Arg.var nXors, Arg.var p.fst, ()))))))

private theorem vxg2_bcp_apply_tail_wp {Γ : Env}
    {cnf cert cwords work cpos nXors rBcp : BitVec 64} {ulitBv cOff32 : BitVec 32}
    {cs certs outL offsWs valsL poolL mrkL tqL tmpL : List (BitVec 32)}
    {nv0 : Nat} {F0 Facc : List (List Nat)} {R : Mem 64 → Prop} {ml : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jstep : Cont [i64, i64]}
    (hctx : Vxg2VerifyCtx Γ cnf cert cwords work cs certs offsWs nv0 F0 R Q X)
    (hlL : Vxg2SliceLens outL offsWs valsL poolL mrkL tqL tmpL)
    (hdecL : Cnf1Decoded outL nv0 Facc) (hinvL : Vxg2StreamInv nv0 F0 Facc)
    (hvalsL : ValsSound F0 (2 * nv0) valsL)
    (hret1Cur : Q (1#64, ()) ml)
    (hulitCase : ulitBv = 0xFFFFFFFF#32 ∨ ulitBv.toNat < 2 * nv0)
    (hcMem : decodeClauseAt cs cOff32.toNat ∈ F0)
    (hcBnd : ∀ l ∈ decodeClauseAt cs cOff32.toNat, l < 2 * nv0)
    (hrBcp01 : rBcp = 0#64 ∨ rBcp = 1#64)
    (hrBcpOk : rBcp = 1#64 → ∀ l ∈ decodeClauseAt cs cOff32.toNat,
      l = ulitBv.toNat ∨ valsL.getD (l ^^^ 1) 0#32 ≠ 0#32)
    (hml : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vxg2WorkSlices work outL offsWs valsL poolL mrkL tqL tmpL ⋆ R) ml)
    (hNext : ∀ out1 vals1 tmp1 Facc1 mBcp2,
      out1.length = 16384 → vals1.length = 16384 → tmp1.length = 16384 →
      Cnf1Decoded out1 nv0 Facc1 → Vxg2StreamInv nv0 F0 Facc1 →
      ValsSound F0 (2 * nv0) vals1 →
      (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        Vxg2WorkSlices work out1 offsWs vals1 poolL mrkL tqL tmp1 ⋆ R) mBcp2 →
      Jstep (nXors, cpos + 3#64, ()) mBcp2) :
    wp Γ Q X (vxg2BcpApplyTailExpr work cpos nXors rBcp ulitBv Jstep) ml := by
  unfold vxg2BcpApplyTailExpr
  have hnv8192 := hctx.hnv8192
  sym =>
    fsteps_nogrp
    · tactic =>
        have hother := hrBcpOk (hrBcp01.elim (fun h => absurd h ‹_›) id)
        have hulF : ulitBv = 0xFFFFFFFF#32 := ‹_›
        have hunsat : ¬SatExists F0 := by
          refine unsat_of_bcp_conflict hvalsL hcMem hcBnd fun l hl => ?_
          rcases hother l hl with heqU | hnz
          · have hlt := hcBnd l hl; rw [hulF] at heqU
            change l = 4294967295 at heqU; omega
          · exact hnz
        exact hctx.hQ 20#64 outL valsL poolL mrkL tqL tmpL ml hlL (Or.inr rfl) hml
          (fun _ => hunsat) (fun h => absurd h (by decide))
    · ftactic =>
        have hother := hrBcpOk (hrBcp01.elim (fun h => absurd h ‹_›) id)
        have hulNe : ulitBv ≠ 0xFFFFFFFF#32 := ‹_›
        have hulLt : ulitBv.toNat < 2 * nv0 := by
          rcases hulitCase with heq | hlt
          · exact absurd heq hulNe
          · exact hlt
        have huEnt := bcp_unit_entailed hvalsL hcMem hcBnd hother
        have hulNegLt : (ulitBv ^^^ 1#32).toNat < 2 * nv0 := by
          rw [bv32_xor1_toNat_x]; exact xor1_lt_even hulLt (by omega)
        have hldNeg : (BitVec.setWidth 64 (ulitBv ^^^ 1#32) * 4#64).toNat / 4 <
            valsL.length := by
          rw [idx32_bv_x _ (by rw [bv_setWidth64_toNat_x]; omega),
            bv_setWidth64_toNat_x, hlL.2.2.1]; omega
        have hstUl : (BitVec.setWidth 64 ulitBv * 4#64).toNat / 4 < valsL.length := by
          rw [idx32_bv_x _ (by rw [bv_setWidth64_toNat_x]; omega),
            bv_setWidth64_toNat_x, hlL.2.2.1]; omega
        have hstTmp0 : (0 * 4#64).toNat / 4 < tmpL.length := by
          rw [hlL.2.2.2.2.2.2]; decide
        unfold Vxg2WorkSlices at hml
        have hmBcpPre : (array (t := i32) (work + 131072#64) valsL ⋆
            array (t := i32) (work + 393216#64) tmpL ⋆
            (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
              array (t := i32) work outL ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
              array (t := i32) (work + 196608#64) poolL ⋆
              array (t := i32) (work + 262144#64) mrkL ⋆
              array (t := i32) (work + 327680#64) tqL ⋆ R)) ml := by
          framecalc using hml
        clear hml
        sym =>
          fsteps_nogrp
          · tactic =>
              have hnegNz : valsL.getD (ulitBv.toNat ^^^ 1) 0#32 ≠ 0#32 := by
                have h1 := hc
                simp only [getElem_eq_getD_u32_x, bv32_xor1_toNat_x] at h1
                exact h1
              exact hctx.hQ 20#64 outL valsL poolL mrkL tqL tmpL ml hlL (Or.inr rfl)
                (by unfold Vxg2WorkSlices; framecalc using hmBcpPre)
                (fun _ => unsat_of_conflicting_vals hvalsL hulLt huEnt hnegNz)
                (fun h => absurd h (by decide))
          · ftactic =>
              rename_i _ vals1 hvals1Eq hvals1L _ _ tmp1 htmp1Eq htmp1L hmBcp1
              have hvals1L16 : vals1.length = 16384 := hvals1L.trans hlL.2.2.1
              have htmp1L16 : tmp1.length = 16384 := htmp1L.trans hlL.2.2.2.2.2.2
              have hvals1Snd : ValsSound F0 (2 * nv0) vals1 := by
                rw [hvals1Eq]; exact valsSound_set hvalsL huEnt
              have htmp1Tk : (tmp1.take 1).map BitVec.toNat = [ulitBv.toNat] := by
                have h0 : (tmpL.set 0 ulitBv).take 1 = [ulitBv] := by
                  cases htw : tmpL with
                  | nil => have := hlL.2.2.2.2.2.2; simp [htw] at this
                  | cons _ _ => simp
                rw [htmp1Eq, show (0 : Nat) / 4 = 0 from rfl]
                change ((tmpL.set 0 ulitBv).take 1).map BitVec.toNat = [ulitBv.toNat]
                rw [h0]; rfl
              refine wp_call_of_spec _ _ (hctx.hApp
                (work, work + 393216#64, 1#64, ()) _ _ X
                ⟨outL, tmp1, nv0, F0, Facc,
                  array (t := i32) (work + 131072#64) vals1 ⋆
                    array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
                    array (t := i32) (work + 65536#64) offsWs ⋆
                    array (t := i32) (work + 196608#64) poolL ⋆
                    array (t := i32) (work + 262144#64) mrkL ⋆
                    array (t := i32) (work + 327680#64) tqL ⋆ R,
                  by framecalc using hmBcp1, hlL.1,
                  by rw [htmp1L16]; decide, by rw [htmp1L16]; decide,
                  hdecL, hinvL,
                  by rw [show (1#64).toNat = 1 from rfl, htmp1Tk]; simp [hulLt],
                  by intro α hα; rw [show (1#64).toNat = 1 from rfl, htmp1Tk]
                     exact ⟨ulitBv.toNat, List.mem_singleton_self _, huEnt α hα⟩, ?_⟩)
              intro _ out1 mBcp2 hout1L _ ⟨Facc1, hdec1, hinv1⟩ hmBcp2
              sym =>
                fsteps
                tactic =>
                  exact hNext out1 vals1 tmp1 Facc1 mBcp2 hout1L hvals1L16 htmp1L16
                    hdec1 hinv1 hvals1Snd (by unfold Vxg2WorkSlices; framecalc using hmBcp2)

private theorem vxg2_bcp_lookup {Γ : Env}
    {cnf cert cwords work : BitVec 64} {cs certs offsWs : List (BitVec 32)}
    {nv0 : Nat} {F0 : List (List Nat)} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hctx : Vxg2VerifyCtx Γ cnf cert cwords work cs certs offsWs nv0 F0 R Q X)
    (hnClsTkL : (offsWs.take (cs.getD 2 0#32).toNat).length = (cs.getD 2 0#32).toNat)
    (ci32 : BitVec 32) (hciLt : ci32.toNat < (cs.getD 2 0#32).toNat) :
    ∃ hciOffs : ci32.toNat < offsWs.length,
      (BitVec.setWidth 64 ci32 * 4#64).toNat / 4 < offsWs.length ∧
      (offsWs[ci32.toNat]'hciOffs).toNat < cs.length ∧
      (offsWs[ci32.toNat]'hciOffs).toNat + 1 +
        (cs.getD (offsWs[ci32.toNat]'hciOffs).toNat 0#32).toNat ≤ cs.length ∧
      decodeClauseAt cs (offsWs[ci32.toNat]'hciOffs).toNat ∈ F0 ∧
      ∀ l ∈ decodeClauseAt cs (offsWs[ci32.toNat]'hciOffs).toNat, l < 2 * nv0 := by
  have hciTk : ci32.toNat < (offsWs.take (cs.getD 2 0#32).toNat).length := by
    rw [hnClsTkL]; exact hciLt
  have hlenTk : (offsWs.take (cs.getD 2 0#32).toNat).length ≤ offsWs.length := by
    rw [List.length_take]; exact Nat.min_le_right _ _
  have hciOffs : ci32.toNat < offsWs.length := by omega
  have hidxCi : (BitVec.setWidth 64 ci32 * 4#64).toNat / 4 = ci32.toNat := by
    rw [idx32_bv_x _ (by rw [bv_setWidth64_toNat_x]; omega), bv_setWidth64_toNat_x]
  have hldOffs : (BitVec.setWidth 64 ci32 * 4#64).toNat / 4 < offsWs.length := by
    rw [hidxCi]; exact hciOffs
  have hlk := scanClausesRel_lookup hctx.hscan hciTk
  have htkElem : (offsWs.take (cs.getD 2 0#32).toNat)[ci32.toNat]'hciTk =
      offsWs[ci32.toNat]'hciOffs := List.getElem_take
  dsimp only at hlk; rw [htkElem] at hlk
  have hcBnd : ∀ l ∈ decodeClauseAt cs (offsWs[ci32.toNat]'hciOffs).toNat, l < 2 * nv0 :=
    (scanClausesRel_bounds hctx.hdec.1 hctx.hscan).2.2.2 _ hlk.2.2.2.2.2.1
  exact ⟨hciOffs, hldOffs, hlk.2.2.1, hlk.2.2.2.2.1, hlk.2.2.2.2.2.1, hcBnd⟩

private theorem vxg2_call_bcp_step_wp {Γ : Env}
    {cnf cert cwords work cpos nXors : BitVec 64} {cOff32 ulitBv : BitVec 32}
    {cs certs outL offsWs valsL poolL mrkL tqL tmpL : List (BitVec 32)}
    {nv0 : Nat} {F0 Facc : List (List Nat)} {R : Mem 64 → Prop} {ml : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jstep : Cont [i64, i64]}
    (hctx : Vxg2VerifyCtx Γ cnf cert cwords work cs certs offsWs nv0 F0 R Q X)
    (hlL : Vxg2SliceLens outL offsWs valsL poolL mrkL tqL tmpL)
    (hdecL : Cnf1Decoded outL nv0 Facc) (hinvL : Vxg2StreamInv nv0 F0 Facc)
    (hvalsL : ValsSound F0 (2 * nv0) valsL)
    (hret1Cur : Q (1#64, ()) ml)
    (hulitCase : ulitBv = 0xFFFFFFFF#32 ∨ ulitBv.toNat < 2 * nv0)
    (hcLtCs : cOff32.toNat < cs.length)
    (hcPlus : cOff32.toNat + 1 + (cs.getD cOff32.toNat 0#32).toNat ≤ cs.length)
    (hcMem : decodeClauseAt cs cOff32.toNat ∈ F0)
    (hcBnd : ∀ l ∈ decodeClauseAt cs cOff32.toNat, l < 2 * nv0)
    (hpoolL : PoolRowsOk F0 nv0 nXors.toNat poolL)
    (hmrkLZ : ∀ v < nv0, mrkL.getD v 0#32 = 0#32)
    (hml : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      array (t := i32) work outL ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
      array (t := i32) (work + 131072#64) valsL ⋆
      array (t := i32) (work + 196608#64) poolL ⋆
      array (t := i32) (work + 262144#64) mrkL ⋆
      array (t := i32) (work + 327680#64) tqL ⋆
      array (t := i32) (work + 393216#64) tmpL ⋆ R) ml)
    (hJstep : ∀ (nXors' cpos' : BitVec 64) ml',
      (∃ (outN valsN poolN mrkN tqN tmpN : List (BitVec 32)) (FaccN : List (List Nat)),
        Vxg2SliceLens outN offsWs valsN poolN mrkN tqN tmpN ∧
        Cnf1Decoded outN nv0 FaccN ∧ Vxg2StreamInv nv0 F0 FaccN ∧
        ValsSound F0 (2 * nv0) valsN ∧ PoolRowsOk F0 nv0 nXors'.toNat poolN ∧
        (∀ v < nv0, mrkN.getD v 0#32 = 0#32) ∧
        (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
          Vxg2WorkSlices work outN offsWs valsN poolN mrkN tqN tmpN ⋆ R) ml') →
      Jstep (nXors', cpos', ()) ml') :
    wp Γ Q X
      (.call (as := [i64, i64, i32, i64]) (bs := [i64]) "vxg2_check_bcp_clause"
        (Arg.var cnf, Arg.var (BitVec.setWidth 64 cOff32), Arg.var ulitBv,
          Arg.var (work + 131072#64), ())
        fun r => vxg2BcpApplyTailExpr work cpos nXors r.fst ulitBv Jstep) ml := by
  have hnv8192 := hctx.hnv8192
  have hcOffNat := bv_setWidth64_toNat_x cOff32
  refine wp_call_of_spec _ _ (hctx.hBcp
    (cnf, BitVec.setWidth 64 cOff32, ulitBv, work + 131072#64, ()) ml _ X
    ⟨cs, valsL, nv0,
      array (t := i32) cert certs ⋆ array (t := i32) work outL ⋆
        array (t := i32) (work + 65536#64) offsWs ⋆
        array (t := i32) (work + 196608#64) poolL ⋆
        array (t := i32) (work + 262144#64) mrkL ⋆
        array (t := i32) (work + 327680#64) tqL ⋆
        array (t := i32) (work + 393216#64) tmpL ⋆ R,
      by framecalc using hml, by rw [hcOffNat]; exact hcLtCs,
      by rw [hcOffNat]; exact hcPlus, by rw [hcOffNat]; exact hcBnd,
      by rw [hlL.2.2.1]; omega, by have := hctx.hcs16384; omega,
      by rw [hlL.2.2.1]; decide, ?_⟩)
  intro rBcp hrBcp01 hrBcpOk
  exact vxg2_bcp_apply_tail_wp hctx hlL hdecL hinvL hvalsL hret1Cur hulitCase hcMem hcBnd hrBcp01
    (fun h1 => by have h0 := hrBcpOk h1; rwa [hcOffNat] at h0)
    (by unfold Vxg2WorkSlices; framecalc using hml)
    fun out1 vals1 tmp1 Facc1 mBcp2 hout1L hvals1L htmp1L hdec1 hinv1 hvals1Snd hmBcp2 =>
      hJstep nXors (cpos + 3#64) mBcp2
        ⟨out1, vals1, poolL, mrkL, tqL, tmp1, Facc1,
          ⟨hout1L, hlL.2.1, hvals1L, hlL.2.2.2.1, hlL.2.2.2.2.1, hlL.2.2.2.2.2.1, htmp1L⟩,
          hdec1, hinv1, hvals1Snd, hpoolL, hmrkLZ, hmBcp2⟩

private theorem vxg2_call_base_step_wp {Γ : Env}
    {cnf cert cwords work cpos nXors : BitVec 64}
    {cs certs outL offsWs valsL poolL mrkL tqL tmpL : List (BitVec 32)}
    {nv0 : Nat} {F0 Facc : List (List Nat)} {R : Mem 64 → Prop} {ml : Mem 64}
    {Q : Post [i64]} {X : XPost} {k_jump : Expr Val Cont [i64]}
    (hctx : Vxg2VerifyCtx Γ cnf cert cwords work cs certs offsWs nv0 F0 R Q X)
    (hlL : Vxg2SliceLens outL offsWs valsL poolL mrkL tqL tmpL)
    (hnv0Eq : (cs.getD 1 0#32).toNat = nv0)
    (hdecL : Cnf1Decoded outL nv0 Facc) (hinvL : Vxg2StreamInv nv0 F0 Facc)
    (hvalsL : ValsSound F0 (2 * nv0) valsL) (hpoolL : PoolRowsOk F0 nv0 nXors.toNat poolL)
    (hrem4 : cpos.toNat + 4 ≤ certs.length)
    (hk1 : 1 ≤ (certs.getD (cpos.toNat + 1) 0#32).toNat)
    (hk6 : (certs.getD (cpos.toNat + 1) 0#32).toNat ≤ 6)
    (hneedFit : cpos.toNat + 3 + (certs.getD (cpos.toNat + 1) 0#32).toNat +
      2 ^ ((certs.getD (cpos.toNat + 1) 0#32).toNat - 1) ≤ certs.length)
    (hml : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vxg2WorkSlices work outL offsWs valsL poolL mrkL tqL tmpL ⋆ R) ml)
    (hNext : ∀ out2 vals2 pool2 tmp2 Facc2 mBase,
      Vxg2SliceLens out2 offsWs vals2 pool2 mrkL tqL tmp2 →
      Cnf1Decoded out2 nv0 Facc2 → Vxg2StreamInv nv0 F0 Facc2 →
      ValsSound F0 (2 * nv0) vals2 → PoolRowsOk F0 nv0 (nXors + 1#64).toNat pool2 →
      (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        Vxg2WorkSlices work out2 offsWs vals2 pool2 mrkL tqL tmp2 ⋆ R) mBase →
      wp Γ Q X k_jump mBase) :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "vxg2_step_base_xor"
        (Arg.var cnf, Arg.var cert, Arg.var cpos, Arg.var work, Arg.var nXors, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool (by decide),
                args := (Arg.var p.fst, Arg.imm 0, ()) } fun p1 =>
          .jnz (Arg.var p1.fst) (.ret (Arg.imm 1, ()))
            (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool (by decide),
                     args := (Arg.var p.fst, Arg.imm 2, ()) } fun p2 =>
              .jnz (Arg.var p2.fst) (.ret (Arg.imm 20, ())) k_jump)) ml := by
  have hcert32 := hctx.hcert32
  refine wp_call_of_spec _ _ (hctx.hBase (cnf, cert, cpos, work, nXors, ()) ml _ X
    ⟨cs, certs, outL, offsWs, valsL, poolL, mrkL, tqL, tmpL, nv0, F0, Facc, R,
      hml, hlL, hnv0Eq.symm, hctx.hnv8192, hctx.hcs16384, hctx.hdec, hctx.hscan,
      hdecL, hinvL, hvalsL, hpoolL, by omega, by omega, hk1, hk6, hneedFit, ?_⟩)
  intro st out2 vals2 pool2 tmp2 mBase hl2 hst012 hvals2 ⟨Facc2, hdec2, hinv2⟩
    hpool2 hunsat2 hmBase
  refine wp_vxg2_st_dispatch hst012
    (hctx.hQ 1#64 out2 vals2 pool2 mrkL tqL tmp2 mBase hl2 (Or.inl rfl) hmBase
      (fun h => absurd h (by decide)) (fun _ => ⟨Facc2, hdec2, vxg2StreamInv_equisat hinv2⟩))
    (fun hst2 => hctx.hQ 20#64 out2 vals2 pool2 mrkL tqL tmp2 mBase hl2 (Or.inr rfl) hmBase
      (fun _ => hunsat2 hst2) (fun h => absurd h (by decide)))
    fun hst1 => ?_
  have hpoolOk1 := hpool2 hst1
  have hnx1 : (nXors + 1#64).toNat = nXors.toNat + 1 :=
    bv64_add_x nXors 1#64 (by have := hpoolOk1.1; show nXors.toNat + 1 < 2 ^ 64; omega)
  exact hNext out2 vals2 pool2 tmp2 Facc2 mBase hl2 hdec2 hinv2 hvals2
    (by rw [hnx1]; exact hpoolOk1) hmBase

private theorem vxg2_call_comb_step_wp {Γ : Env}
    {cnf cert cwords work cpos nXors nvBv : BitVec 64}
    {cs certs outL offsWs valsL poolL mrkL tqL tmpL : List (BitVec 32)}
    {nv0 : Nat} {F0 Facc : List (List Nat)} {R : Mem 64 → Prop} {ml : Mem 64}
    {Q : Post [i64]} {X : XPost} {k_jump : Expr Val Cont [i64]}
    (hctx : Vxg2VerifyCtx Γ cnf cert cwords work cs certs offsWs nv0 F0 R Q X)
    (hlL : Vxg2SliceLens outL offsWs valsL poolL mrkL tqL tmpL)
    (hnvBvNat : nvBv.toNat = nv0)
    (hdecL : Cnf1Decoded outL nv0 Facc) (hinvL : Vxg2StreamInv nv0 F0 Facc)
    (hvalsL : ValsSound F0 (2 * nv0) valsL) (hpoolL : PoolRowsOk F0 nv0 nXors.toNat poolL)
    (hmrkLZ : ∀ v < nv0, mrkL.getD v 0#32 = 0#32)
    (hrem5 : cpos.toNat + 5 ≤ certs.length)
    (hcombFit : cpos.toNat + 5 + (certs.getD (cpos.toNat + 1) 0#32).toNat +
      (certs.getD (cpos.toNat + 2) 0#32).toNat ≤ certs.length)
    (hml : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vxg2WorkSlices work outL offsWs valsL poolL mrkL tqL tmpL ⋆ R) ml)
    (hNext : ∀ out3 vals3 pool3 mrk3 tq3 tmp3 Facc3 mComb,
      Vxg2SliceLens out3 offsWs vals3 pool3 mrk3 tq3 tmp3 →
      Cnf1Decoded out3 nv0 Facc3 → Vxg2StreamInv nv0 F0 Facc3 →
      ValsSound F0 (2 * nv0) vals3 → PoolRowsOk F0 nv0 (nXors + 1#64).toNat pool3 →
      (∀ v < nv0, mrk3.getD v 0#32 = 0#32) →
      (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        Vxg2WorkSlices work out3 offsWs vals3 pool3 mrk3 tq3 tmp3 ⋆ R) mComb →
      wp Γ Q X k_jump mComb) :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "vxg2_step_xor_comb"
        (Arg.var cert, Arg.var cpos, Arg.var work, Arg.var nXors, Arg.var nvBv, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool (by decide),
                args := (Arg.var p.fst, Arg.imm 0, ()) } fun p1 =>
          .jnz (Arg.var p1.fst) (.ret (Arg.imm 1, ()))
            (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool (by decide),
                     args := (Arg.var p.fst, Arg.imm 2, ()) } fun p2 =>
              .jnz (Arg.var p2.fst) (.ret (Arg.imm 20, ())) k_jump)) ml := by
  have hcert32 := hctx.hcert32
  refine wp_call_of_spec _ _ (hctx.hComb (cert, cpos, work, nXors, nvBv, ()) ml _ X
    ⟨certs, outL, offsWs, valsL, poolL, mrkL, tqL, tmpL, F0, Facc, array (t := i32) cnf cs ⋆ R,
      by framecalc using hml, hlL, by rw [hnvBvNat]; exact hctx.hnv8192, hrem5, by omega, hcombFit,
      by rw [hnvBvNat]; exact hdecL, by rw [hnvBvNat]; exact hinvL,
      by rw [hnvBvNat]; exact hvalsL, by rw [hnvBvNat]; exact hpoolL,
      by rw [hnvBvNat]; exact hmrkLZ, ?_⟩)
  intro st out3 vals3 pool3 mrk3 tq3 tmp3 mComb hl3 hst012 hmrk3Z hvals3
    ⟨Facc3, hdec3, hinv3⟩ hpool3 hunsat3 hmComb
  rw [hnvBvNat] at hmrk3Z hvals3 hdec3 hinv3 hpool3
  have hmCombF : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vxg2WorkSlices work out3 offsWs vals3 pool3 mrk3 tq3 tmp3 ⋆ R) mComb := by
    framecalc using hmComb
  refine wp_vxg2_st_dispatch hst012
    (hctx.hQ 1#64 out3 vals3 pool3 mrk3 tq3 tmp3 mComb hl3 (Or.inl rfl) hmCombF
      (fun h => absurd h (by decide)) (fun _ => ⟨Facc3, hdec3, vxg2StreamInv_equisat hinv3⟩))
    (fun hst2 => hctx.hQ 20#64 out3 vals3 pool3 mrk3 tq3 tmp3 mComb hl3 (Or.inr rfl) hmCombF
      (fun _ => hunsat3 hst2) (fun h => absurd h (by decide)))
    fun hst1 => ?_
  have hpoolOk1 := hpool3 hst1
  have hnx1 : (nXors + 1#64).toNat = nXors.toNat + 1 :=
    bv64_add_x nXors 1#64 (by have := hpoolOk1.1; show nXors.toNat + 1 < 2 ^ 64; omega)
  exact hNext out3 vals3 pool3 mrk3 tq3 tmp3 Facc3 mComb hl3 hdec3 hinv3 hvals3
    (by rw [hnx1]; exact hpoolOk1) hmrk3Z hmCombF

private theorem vxg2_call_cert_step_wp {Γ : Env}
    {cnf cert cwords work cpos nXors nvBv : BitVec 64}
    {cs certs outL offsWs valsL poolL mrkL tqL tmpL : List (BitVec 32)}
    {nv0 : Nat} {F0 Facc : List (List Nat)} {R : Mem 64 → Prop} {ml : Mem 64}
    {Q : Post [i64]} {X : XPost} {k_jump : Expr Val Cont [i64]}
    (hctx : Vxg2VerifyCtx Γ cnf cert cwords work cs certs offsWs nv0 F0 R Q X)
    (hlL : Vxg2SliceLens outL offsWs valsL poolL mrkL tqL tmpL)
    (hnvBvNat : nvBv.toNat = nv0)
    (hdecL : Cnf1Decoded outL nv0 Facc) (hinvL : Vxg2StreamInv nv0 F0 Facc)
    (hvalsL : ValsSound F0 (2 * nv0) valsL) (hpoolL : PoolRowsOk F0 nv0 nXors.toNat poolL)
    (hmrkLZ : ∀ v < nv0, mrkL.getD v 0#32 = 0#32)
    (hrem4 : cpos.toNat + 4 ≤ certs.length)
    (hcertFit : cpos.toNat + 4 + (certs.getD (cpos.toNat + 1) 0#32).toNat +
      2 * (certs.getD (cpos.toNat + 2) 0#32).toNat ≤ certs.length)
    (hml : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vxg2WorkSlices work outL offsWs valsL poolL mrkL tqL tmpL ⋆ R) ml)
    (hNext : ∀ out4 vals4 mrk4 tq4 tmp4 Facc4 mCert,
      Vxg2SliceLens out4 offsWs vals4 poolL mrk4 tq4 tmp4 →
      Cnf1Decoded out4 nv0 Facc4 → Vxg2StreamInv nv0 F0 Facc4 →
      ValsSound F0 (2 * nv0) vals4 →
      (∀ v < nv0, mrk4.getD v 0#32 = 0#32) →
      (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        Vxg2WorkSlices work out4 offsWs vals4 poolL mrk4 tq4 tmp4 ⋆ R) mCert →
      wp Γ Q X k_jump mCert) :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "vxg2_cert_gauss_clause"
        (Arg.var cert, Arg.var cpos, Arg.var work, Arg.var nXors, Arg.var nvBv, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool (by decide),
                args := (Arg.var p.fst, Arg.imm 0, ()) } fun p1 =>
          .jnz (Arg.var p1.fst) (.ret (Arg.imm 1, ()))
            (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool (by decide),
                     args := (Arg.var p.fst, Arg.imm 2, ()) } fun p2 =>
              .jnz (Arg.var p2.fst) (.ret (Arg.imm 20, ())) k_jump)) ml := by
  have hcert32 := hctx.hcert32
  refine wp_call_of_spec _ _ (hctx.hCert (cert, cpos, work, nXors, nvBv, ()) ml _ X
    ⟨certs, outL, offsWs, valsL, poolL, mrkL, tqL, tmpL, F0, Facc, array (t := i32) cnf cs ⋆ R,
      by framecalc using hml, hlL, by rw [hnvBvNat]; exact hctx.hnv8192, hrem4, by omega, hcertFit,
      by rw [hnvBvNat]; exact hdecL, by rw [hnvBvNat]; exact hinvL,
      by rw [hnvBvNat]; exact hvalsL, by rw [hnvBvNat]; exact hpoolL,
      by rw [hnvBvNat]; exact hmrkLZ, ?_⟩)
  intro st out4 vals4 mrk4 tq4 tmp4 mCert hl4 hst012 hmrk4Z hvals4
    ⟨Facc4, hdec4, hinv4⟩ hunsat4 hmCert
  rw [hnvBvNat] at hmrk4Z hvals4 hdec4 hinv4
  have hmCertF : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vxg2WorkSlices work out4 offsWs vals4 poolL mrk4 tq4 tmp4 ⋆ R) mCert := by
    framecalc using hmCert
  refine wp_vxg2_st_dispatch hst012
    (hctx.hQ 1#64 out4 vals4 poolL mrk4 tq4 tmp4 mCert hl4 (Or.inl rfl) hmCertF
      (fun h => absurd h (by decide)) (fun _ => ⟨Facc4, hdec4, vxg2StreamInv_equisat hinv4⟩))
    (fun hst2 => hctx.hQ 20#64 out4 vals4 poolL mrk4 tq4 tmp4 mCert hl4 (Or.inr rfl) hmCertF
      (fun _ => hunsat4 hst2) (fun h => absurd h (by decide)))
    fun _ => hNext out4 vals4 mrk4 tq4 tmp4 Facc4 mCert hl4 hdec4 hinv4 hvals4 hmrk4Z hmCertF

public theorem vxg2_verify_and_apply_wp (Γ : Env)
    (hCopy : Γ.Has "vxg2_copy_u32" vxg2CopySpec)
    (hZero : Γ.Has "vxg2_zero_u32" vxg2ZeroSpec)
    (hBcp : Γ.Has "vxg2_check_bcp_clause" vxg2CheckBcpClauseSpec)
    (hApp : Γ.Has "vxg2_append_clause" vxg2AppendClauseSpec)
    (hBase : Γ.Has "vxg2_step_base_xor" vxg2StepBaseXorSpec)
    (hComb : Γ.Has "vxg2_step_xor_comb" vxg2StepXorCombSpec)
    (hCert : Γ.Has "vxg2_cert_gauss_clause" vxg2CertGaussClauseSpec) :
    ∀ xs m Q X, vxg2VerifyAndApplySpec xs m Q X →
      Func.wp Γ vxg2_verify_and_apply_body xs m Q X := by
  rintro ⟨cnf, cert, cwords, work, ⟨⟩⟩ mem Q X
    ⟨cs, certs, outWs, offsWs, valsWs, poolWs, mrkWs, tqWs, tmpWs,
      nv0, F0, R, hm, hlens, hcwords, hcert32, hcs16384, hnv8192, hdec, hscan, hQ⟩
  have hcs4 : 4 ≤ cs.length := hdec.1
  have hnv0Eq : (cs.getD 1 0#32).toNat = nv0 := hdec.2.2.1.symm
  have htotCs : (cs.getD 3 0#32).toNat ≤ cs.length := hdec.2.2.2.2.2.1
  have hnClsTkL : (offsWs.take (cs.getD 2 0#32).toNat).length = (cs.getD 2 0#32).toNat := by
    have hb1 := (scanClausesRel_bounds hcs4 hscan).2.2.1
    obtain ⟨offsD, hoffsDL, hscanD⟩ := hdec.2.2.2.2.2.2
    have hb2 := (scanClausesRel_bounds
      (by rw [List.length_take]; have := hdec.2.2.2.2.1; omega) hscanD).2.2.1
    omega
  have hnClsLe16 : (cs.getD 2 0#32).toNat ≤ 16384 := by
    have h1 := hnClsTkL; rw [List.length_take, hlens.2.1] at h1; omega
  have hctx : Vxg2VerifyCtx Γ cnf cert cwords work cs certs offsWs nv0 F0 R Q X :=
    ⟨hCopy, hZero, hBcp, hApp, hBase, hComb, hCert,
     hlens.2.1, hcwords, hcert32, hcs16384, hnv8192, hdec, hscan, hQ⟩
  clear hCopy hZero hBcp hApp hBase hComb hCert hcwords hcert32 hcs16384 hnv8192 hdec hscan hQ
  unfold Func.wp vxg2_verify_and_apply_body
  sym =>
    fsteps_nogrp
    ftactic =>
      generalize hnv32 : cs[4 / 4]'(by omega) = nv32 at ⊢
      generalize hnCls32 : cs[8 / 4]'(by omega) = nCls32 at ⊢
      generalize htotW32 : cs[12 / 4]'(by omega) = totW32 at ⊢
      have hnv32Nat : nv32.toNat = nv0 := by
        rw [← hnv32, getElem_eq_getD_u32_x cs 1 (by omega), hnv0Eq]
      have hnCls32Nat : nCls32.toNat = (cs.getD 2 0#32).toNat := by
        rw [← hnCls32, getElem_eq_getD_u32_x cs 2 (by omega)]
      have htotW32Nat : totW32.toNat = (cs.getD 3 0#32).toNat := by
        rw [← htotW32, getElem_eq_getD_u32_x cs 3 (by omega)]
      let nvBv := BitVec.setWidth 64 nv32; let nClsBv := BitVec.setWidth 64 nCls32
      let totWBv := BitVec.setWidth 64 totW32
      have hnvBvNat : nvBv.toNat = nv0 := by
        dsimp only [nvBv]; rw [bv_setWidth64_toNat_x, hnv32Nat]
      have hnClsBvNat : nClsBv.toNat = (cs.getD 2 0#32).toNat := by
        dsimp only [nClsBv]; rw [bv_setWidth64_toNat_x, hnCls32Nat]
      have htotWBvNat : totWBv.toNat = (cs.getD 3 0#32).toNat := by
        dsimp only [totWBv]; rw [bv_setWidth64_toNat_x, htotW32Nat]
      clear hnv32 hnCls32 htotW32
      have htotLeOut : totWBv.toNat ≤ outWs.length := by
        rw [htotWBvNat, hlens.1]; have := hctx.hcs16384; omega
      have htotLeCs : totWBv.toNat ≤ cs.length := by rw [htotWBvNat]; exact htotCs
      refine wp_call_of_spec _ _ (hctx.hCopy (work, cnf, totWBv, ()) mem _ X
        ⟨outWs, cs, array (t := i32) cert certs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
          array (t := i32) (work + 131072#64) valsWs ⋆ array (t := i32) (work + 196608#64) poolWs ⋆
          array (t := i32) (work + 262144#64) mrkWs ⋆ array (t := i32) (work + 327680#64) tqWs ⋆
          array (t := i32) (work + 393216#64) tmpWs ⋆ R,
          by unfold Vxg2WorkSlices at hm; framecalc using hm, htotLeOut, htotLeCs,
          by rw [hlens.1]; decide, by have := hctx.hcs16384; omega, ?_⟩)
      intro out0 m0 hout0L htk0 hdrop0 hm0; clear hm hdrop0
      have hout0L16 : out0.length = 16384 := hout0L.trans hlens.1
      rw [htotWBvNat] at htk0
      have hdec0 : Cnf1Decoded out0 nv0 F0 :=
        cnf1Decoded_of_copy_x hctx.hdec hout0L16 hctx.hcs16384 htk0
      have hm0w : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
          Vxg2WorkSlices work out0 offsWs valsWs poolWs mrkWs tqWs tmpWs ⋆ R) m0 := by
        unfold Vxg2WorkSlices; framecalc using hm0
      have retInit1 : Q (1#64, ()) m0 :=
        hctx.hQ 1#64 out0 valsWs poolWs mrkWs tqWs tmpWs m0
          ⟨hout0L16, hlens.2.1, hlens.2.2.1, hlens.2.2.2.1,
            hlens.2.2.2.2.1, hlens.2.2.2.2.2.1, hlens.2.2.2.2.2.2⟩
          (Or.inl rfl) hm0w (fun h => absurd h (by decide)) (fun _ => ⟨F0, hdec0, Iff.rfl⟩)
      have hcwords := hctx.hcwords; clear hm0 htotLeOut htotLeCs hout0L htk0
      sym =>
        fsteps_nogrp
        ftactic =>
            have hc4 : 4 ≤ certs.length := by
              have h1 : ¬ cwords.toNat < (4 : BitVec 64).toNat := ‹_›
              change ¬ cwords.toNat < 4 at h1; omega
            clear retInit1
            generalize certs[8 / 4]'(by omega) = nSteps32 at ⊢
            have h2nvNat : (nvBv * 2#64).toNat = 2 * nv0 := by
              rw [bv64_mul2_x nvBv (by rw [hnvBvNat]; have := hctx.hnv8192; omega), hnvBvNat]
            have h2nvLeVals : (nvBv * 2#64).toNat ≤ valsWs.length := by
              rw [h2nvNat, hlens.2.2.1]; have := hctx.hnv8192; omega
            have hnvLeMrk : nvBv.toNat ≤ mrkWs.length := by
              rw [hnvBvNat, hlens.2.2.2.2.1]; have := hctx.hnv8192; omega
            refine wp_call_of_spec _ _ (hctx.hZero (work + 131072#64, nvBv * 2#64, ()) m0 _ X
              ⟨valsWs, array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
                array (t := i32) work out0 ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
                array (t := i32) (work + 196608#64) poolWs ⋆
                array (t := i32) (work + 262144#64) mrkWs ⋆
                array (t := i32) (work + 327680#64) tqWs ⋆
                array (t := i32) (work + 393216#64) tmpWs ⋆ R,
                by unfold Vxg2WorkSlices at hm0w; framecalc using hm0w,
                h2nvLeVals, by rw [hlens.2.2.1]; decide, ?_⟩)
            intro vals0 m1 hvals0L hvals0Z hm1; clear hm0w
            refine wp_call_of_spec _ _ (hctx.hZero (work + 262144#64, nvBv, ()) m1 _ X
              ⟨mrkWs, array (t := i32) (work + 131072#64) vals0 ⋆
                array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
                array (t := i32) work out0 ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
                array (t := i32) (work + 196608#64) poolWs ⋆
                array (t := i32) (work + 327680#64) tqWs ⋆
                array (t := i32) (work + 393216#64) tmpWs ⋆ R,
                by framecalc using hm1, hnvLeMrk, by rw [hlens.2.2.2.2.1]; decide, ?_⟩)
            intro mrk0 m2 hmrk0L hmrk0Z hm2; clear hm1
            rw [h2nvNat] at hvals0Z; rw [hnvBvNat] at hmrk0Z
            have hvals0Snd : ValsSound F0 (2 * nv0) vals0 :=
              valsSound_zero F0 (2 * nv0) vals0 hvals0Z
            have hpool0Ok : PoolRowsOk F0 nv0 0 poolWs := ⟨by decide, fun _ h => by simp at h⟩
            have hinv0 : Vxg2StreamInv nv0 F0 F0 :=
              vxg2StreamInv_init (scanClausesRel_varsBounded hcs4 hctx.hscan)
            have hlInit : Vxg2SliceLens out0 offsWs vals0 poolWs mrk0 tqWs tmpWs :=
              ⟨hout0L16, hlens.2.1, hvals0L.trans hlens.2.2.1, hlens.2.2.2.1,
                hmrk0L.trans hlens.2.2.2.2.1, hlens.2.2.2.2.2.1, hlens.2.2.2.2.2.2⟩
            have hm2w : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
                Vxg2WorkSlices work out0 offsWs vals0 poolWs mrk0 tqWs tmpWs ⋆ R) m2 := by
              unfold Vxg2WorkSlices; framecalc using hm2
            clear hm2 hvals0Z hvals0L hmrk0L hout0L16 h2nvLeVals hnvLeMrk
            refine wp_loop_inv (ts := [i64, i64, i64])
              (fun (nXors, cpos, s, ()) ml =>
                ∃ (outL valsL poolL mrkL tqL tmpL : List (BitVec 32)) (Facc : List (List Nat)),
                  Vxg2SliceLens outL offsWs valsL poolL mrkL tqL tmpL ∧ s.toNat ≤ nSteps32.toNat ∧
                  Cnf1Decoded outL nv0 Facc ∧ Vxg2StreamInv nv0 F0 Facc ∧
                  ValsSound F0 (2 * nv0) valsL ∧ PoolRowsOk F0 nv0 nXors.toNat poolL ∧
                  (∀ v < nv0, mrkL.getD v 0#32 = 0#32) ∧
                  (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
                    Vxg2WorkSlices work outL offsWs valsL poolL mrkL tqL tmpL ⋆ R) ml)
              (fun (_, _, s, ()) _ => nSteps32.toNat - s.toNat)
              (fun Jloop hJloop => ?_)
              (fun Jloop (nXors, cpos, s, ()) ml hLoopInv ihLoop => ?_)
            · exact hJloop (0#64, 4#64, 0#64, ()) m2
                ⟨out0, vals0, poolWs, mrk0, tqWs, tmpWs, F0,
                  hlInit, Nat.zero_le _, hdec0, hinv0, hvals0Snd, hpool0Ok, hmrk0Z, hm2w⟩
            · clear hm2w hlInit hinv0 hpool0Ok hvals0Snd hmrk0Z hdec0 out0 vals0 mrk0
              rcases hLoopInv with ⟨outL, valsL, poolL, mrkL, tqL, tmpL, Facc,
                hlL, hsLe, hdecL, hinvL, hvalsL, hpoolL, hmrkLZ, hml⟩
              have hret1Cur : Q (1#64, ()) ml :=
                hctx.hQ 1#64 outL valsL poolL mrkL tqL tmpL ml hlL (Or.inl rfl) hml
                  (fun h => absurd h (by decide))
                  (fun _ => ⟨Facc, hdecL, vxg2StreamInv_equisat hinvL⟩)
              dsimp only [Blocks.get]
              have hcwords := hctx.hcwords
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hsLt : s.toNat < nSteps32.toNat := by
                    have h1 : s.toNat < nSteps32.toNat % 2 ^ 64 := ‹_›; omega
                  have hs1 : (s + 1 : BitVec 64).toNat = s.toNat + 1 :=
                    bv64_add_x s 1 (by show s.toNat + 1 < 2 ^ 64; omega)
                  have hcposLt : cpos.toNat < certs.length := by
                    have h1 : ¬ cwords.toNat ≤ cpos.toNat := ‹_›
                    rw [hcwords] at h1; omega
                  have hcert32 := hctx.hcert32; have hnv8192 := hctx.hnv8192
                  have hidxKind : (cpos * 4#64).toNat / 4 = cpos.toNat :=
                    idx32_bv_x cpos (by omega)
                  have hremNat : (cwords - cpos).toNat = certs.length - cpos.toNat := by
                    rw [bv64_sub_x cwords cpos (by omega), hcwords]
                  have hldKind : (cpos * 4#64).toNat / 4 < certs.length := by
                    rw [hidxKind]; exact hcposLt
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                        generalize certs[(cpos * 4#64).toNat / 4]'hldKind = kindBv at ⊢
                        refine wp_join_state
                          (fun st : Val i64 × Val i64 => (st.1, st.2, ()))
                          (fun (nXors', cpos') ml' =>
                            ∃ (outN valsN poolN mrkN tqN tmpN : List (BitVec 32))
                              (FaccN : List (List Nat)),
                              Vxg2SliceLens outN offsWs valsN poolN mrkN tqN tmpN ∧
                              Cnf1Decoded outN nv0 FaccN ∧ Vxg2StreamInv nv0 F0 FaccN ∧
                              ValsSound F0 (2 * nv0) valsN ∧
                              PoolRowsOk F0 nv0 nXors'.toNat poolN ∧
                              (∀ v < nv0, mrkN.getD v 0#32 = 0#32) ∧
                              (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
                                Vxg2WorkSlices work outN offsWs valsN poolN mrkN tqN tmpN ⋆
                                  R) ml')
                          (fun _ ⟨nXors', cpos'⟩ ml' hNext => ?_) (fun Jstep hJstep => ?_)
                        · simp only [Blocks.get_here]
                          rcases hNext with ⟨outN, valsN, poolN, mrkN, tqN, tmpN, FaccN,
                            hlN, hdecN, hinvN, hvalsN, hpoolN, hmrkNZ, hml'⟩
                          sym =>
                            fsteps
                            · tactic => rw [hs1]; omega
                            · tactic =>
                                exact ⟨outN, valsN, poolN, mrkN, tqN, tmpN, FaccN,
                                  hlN, by rw [hs1]; omega,
                                  hdecN, hinvN, hvalsN, hpoolN, hmrkNZ, hml'⟩
                        · sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hrem3 : cpos.toNat + 3 ≤ certs.length := by
                                  have h1 : ¬ (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 <
                                      BitVec.toNat 3 := ‹_›
                                  change ¬ (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 < 3 at h1
                                  rw [hcwords] at h1; omega
                                have hidx1 := idx32_cpos_add1 cpos (by omega)
                                have hidx2 := idx32_cpos_add2 cpos (by omega)
                                have hld1 : ((cpos + 1#64) * 4#64).toNat / 4 < certs.length :=
                                  by rw [hidx1]; omega
                                have hld2 : ((cpos + 2#64) * 4#64).toNat / 4 < certs.length :=
                                  by rw [hidx2]; omega
                                have hciLt :
                                    (certs[((cpos + 1#64) * 4#64).toNat / 4]'hld1).toNat <
                                      (cs.getD 2 0#32).toNat := by
                                  have h1 : ¬ nCls32.toNat % 2 ^ 64 ≤
                                      certs[(cpos.toNat + 1) % 2 ^ 64 *
                                        (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64 := hc
                                  have h1N : (cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) %
                                      2 ^ 64 / 4 = cpos.toNat + 1 := by omega
                                  simp only [getElem_eq_getD_u32_x, bv32_toNat_mod64_x,
                                    h1N, hnCls32Nat] at h1 ⊢
                                  rw [hidx1]; omega
                                clear hc
                                generalize certs[((cpos + 1#64) * 4#64).toNat / 4]'hld1 =
                                  ci32 at hciLt ⊢
                                generalize certs[((cpos + 2#64) * 4#64).toNat / 4]'hld2 =
                                  ulitBv at ⊢
                                refine wp_join_state0
                                  (fun (_ : Unit) m' => ml = m' ∧
                                    (ulitBv = 0xFFFFFFFF#32 ∨ ulitBv.toNat < 2 * nv0))
                                  (fun _ () _ ⟨hmEqB, hulitCase⟩ => ?_)
                                  (fun Jul hJul => ?_)
                                rotate_left
                                · sym =>
                                    fsteps_nogrp
                                    · tactic =>
                                        have hulLt : ulitBv.toNat < 2 * nv0 := by
                                          have h1 :
                                              ¬ nv32.toNat % 2 ^ 64 * BitVec.toNat 2 % 2 ^ 64 ≤
                                                ulitBv.toNat % 2 ^ 64 := ‹_›
                                          change ¬ nv32.toNat % 2 ^ 64 * 2 % 2 ^ 64 ≤
                                              ulitBv.toNat % 2 ^ 64 at h1
                                          rw [hnv32Nat] at h1; omega
                                        exact hJul () ml ⟨rfl, Or.inr hulLt⟩
                                    · tactic =>
                                        have heq : ulitBv = 0xFFFFFFFF#32 := ‹_›
                                        exact hJul () ml ⟨rfl, Or.inl heq⟩
                                · subst hmEqB; simp only [Blocks.get_here]
                                  obtain ⟨hciOffs, hldOffs, hcLtCs, hcPlus, hcMem, hcBnd⟩ :=
                                    vxg2_bcp_lookup hctx hnClsTkL ci32 hciLt
                                  unfold Vxg2WorkSlices at hml
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      generalize offsWs[ci32.toNat]'hciOffs = cOff32
                                        at hcLtCs hcPlus hcMem hcBnd ⊢
                                      exact vxg2_call_bcp_step_wp hctx hlL hdecL hinvL
                                        hvalsL hret1Cur hulitCase hcLtCs hcPlus hcMem
                                        hcBnd hpoolL hmrkLZ (by framecalc using hml)
                                        (fun nX' c' => hJstep (nX', c'))
                            · fstep
                              fsteps_nogrp
                              · ftactic =>
                                  obtain ⟨hrem4, hld1, hget1⟩ :=
                                    cpos_step_setup1_x hcwords hcert32 hcposLt ‹_›
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      obtain ⟨hk1, hk6, hneedFit⟩ :=
                                        base_branch_bounds_x hcwords hcert32 hrem4 ‹_› ‹_› hc
                                      generalize certs[((cpos + 1#64) * 4#64).toNat / 4]'hld1 =
                                        k32 at hget1 ⊢
                                      refine vxg2_call_base_step_wp hctx hlL hnv0Eq hdecL hinvL
                                        hvalsL hpoolL hrem4 hk1 hk6 hneedFit hml
                                        fun out2 vals2 pool2 tmp2 Facc2 mBase hl2 hdec2 hinv2
                                          hvals2 hpoolOk1 hmBase => ?_
                                      sym =>
                                        fsteps
                                        tactic =>
                                          exact hJstep (_, _) mBase ⟨out2, vals2, pool2, mrkL,
                                            tqL, tmp2, Facc2, hl2, hdec2, hinv2, hvals2,
                                            hpoolOk1, hmrkLZ, hmBase⟩
                              · fstep
                                fsteps_nogrp
                                · ftactic =>
                                    obtain ⟨hrem5, hld1, hld2, hget1, hget2⟩ :=
                                      cpos_step_setup2_x hcwords hcert32 hcposLt 5 (Or.inr rfl)
                                        ‹_›
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        have hcombFit :=
                                          comb_branch_bounds_x hcwords hcert32 hrem5 ‹_› hc
                                        generalize certs[((cpos + 1#64) * 4#64).toNat / 4]'hld1 =
                                          nSrcs32 at hget1 ⊢
                                        generalize certs[((cpos + 2#64) * 4#64).toNat / 4]'hld2 =
                                          outK32 at hget2 ⊢
                                        refine vxg2_call_comb_step_wp hctx hlL hnvBvNat hdecL
                                          hinvL hvalsL hpoolL hmrkLZ hrem5 hcombFit hml
                                          fun out3 vals3 pool3 mrk3 tq3 tmp3 Facc3 mComb hl3
                                            hdec3 hinv3 hvals3 hpoolOk1 hmrk3Z hmCombF => ?_
                                        sym =>
                                          fsteps
                                          tactic =>
                                            exact hJstep (_, _) mComb ⟨out3, vals3, pool3, mrk3,
                                              tq3, tmp3, Facc3, hl3, hdec3, hinv3, hvals3,
                                              hpoolOk1, hmrk3Z, hmCombF⟩
                                · ftactic =>
                                    obtain ⟨hrem4, hld1, hld2, hget1, hget2⟩ :=
                                      cpos_step_setup2_x hcwords hcert32 hcposLt 4 (Or.inl rfl)
                                        ‹_›
                                    have hcertFit :=
                                      cert_branch_bounds_x hcwords hcert32 hrem4 ‹_› hc
                                    generalize certs[((cpos + 1#64) * 4#64).toNat / 4]'hld1
                                      = nSrcs32 at hget1 ⊢
                                    generalize certs[((cpos + 2#64) * 4#64).toNat / 4]'hld2
                                      = nRv32 at hget2 ⊢
                                    refine vxg2_call_cert_step_wp hctx hlL hnvBvNat hdecL
                                      hinvL hvalsL hpoolL hmrkLZ hrem4 hcertFit hml
                                      fun out4 vals4 mrk4 tq4 tmp4 Facc4 mCert hl4 hdec4
                                        hinv4 hvals4 hmrk4Z hmCertF => ?_
                                    sym =>
                                      fsteps
                                      tactic =>
                                        exact hJstep (_, _) mCert ⟨out4, vals4, poolL, mrk4,
                                          tq4, tmp4, Facc4, hl4, hdec4, hinv4, hvals4,
                                          hpoolL, hmrk4Z, hmCertF⟩

/-! ## 3. `vxg2_gauss_bytes` WP Proof -/

private theorem carve_wasm_arena_x {work wcap : BitVec 64} {n : Nat}
    (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64)
    (hwcapLo : 524288 ≤ wcap.toNat) (hwcapHi : wcap.toNat ≤ n - 524288)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region (work + 458752#64) (n - 458752) ⋆ R) m) :
    ∃ v0 v1 v2 : BitVec 64,
      (cell64 (work + 458752#64) v0 ⋆
        cell64 (work + 458752#64 + 8#64) v1 ⋆
        cell64 (work + 458752#64 + 16#64) v2 ⋆
        region (work + 458776#64) 65512 ⋆
        region (work + 524288#64) wcap.toNat ⋆
        region ((work + 524288#64) + wcap) (n - 524288 - wcap.toNat) ⋆ R) m := by
  rw [region_split_at_x (a := work + 458752#64) (m1 := 24) (m2 := n - 458776)
    (b := work + 458776#64) (by omega) (by rw [BitVec.add_assoc]; congr 1)
    (by omega)] at hm
  rw [region_split_at_x (a := work + 458776#64) (m1 := 65512) (m2 := n - 524288)
    (b := work + 524288#64) (by omega) (by rw [BitVec.add_assoc]; congr 1)
    (by omega)] at hm
  rw [region_split_at_x (a := work + 524288#64) (m1 := wcap.toNat) (m2 := n - 524288 - wcap.toNat)
    (b := (work + 524288#64) + wcap) (by omega)
    (by congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wcap.isLt])
    (by omega)] at hm
  have hm24 : (region (work + 458752#64) (8 * 3) ⋆
      (region (work + 458776#64) 65512 ⋆
        region (work + 524288#64) wcap.toNat ⋆
        region ((work + 524288#64) + wcap) (n - 524288 - wcap.toNat) ⋆ R)) m := by
    change (region (work + 458752#64) 24 ⋆ _) m; framecalc using hm
  have hmArr := sep_mono (fun _ hr => region_to_array64 3 (by decide) hr) hm24
  rw [sep_ex_l] at hmArr
  obtain ⟨vs, hmArr⟩ := hmArr
  rw [sep_pure_l] at hmArr
  obtain ⟨hvlen, hmArr⟩ := hmArr
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> simp at hvlen
  simp only [array64_cons, array64_nil, sep_emp] at hmArr
  have ha8 : (work + 458752#64) + (8 : BitVec 64) + (8 : BitVec 64) =
      (work + 458752#64) + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha8, show ((8 : BitVec 64) : BitVec 64) = 8#64 from rfl] at hmArr
  exact ⟨v0, v1, v2, by framecalc using hmArr⟩

private theorem uncarve_wasm_arena_x {work wcap v0 v1 v2 : BitVec 64} {n : Nat}
    (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64)
    (_hwcapLo : 524288 ≤ wcap.toNat) (hwcapHi : wcap.toNat ≤ n - 524288)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 (work + 458752#64) v0 ⋆
      cell64 (work + 458752#64 + 8#64) v1 ⋆
      cell64 (work + 458752#64 + 16#64) v2 ⋆
      region (work + 458776#64) 65512 ⋆
      region (work + 524288#64) wcap.toNat ⋆
      region ((work + 524288#64) + wcap) (n - 524288 - wcap.toNat) ⋆ R) m) :
    (region (work + 458752#64) (n - 458752) ⋆ R) m := by
  have h24 : (array64 (work + 458752#64) [v0, v1, v2] ⋆
      (region (work + 458776#64) 65512 ⋆
        region (work + 524288#64) wcap.toNat ⋆
        region ((work + 524288#64) + wcap) (n - 524288 - wcap.toNat) ⋆ R)) m := by
    simp only [array64_cons, array64_nil, sep_emp]
    have ha8 : (work + 458752#64) + (8 : BitVec 64) + (8 : BitVec 64) =
        (work + 458752#64) + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha8, show ((8 : BitVec 64) : BitVec 64) = 8#64 from rfl]
    framecalc using hm
  have hr24 := sep_mono (fun _ ha => array64_to_region (by simp) ha) h24
  change (region (work + 458752#64) 24 ⋆ _) m at hr24
  have hwcapBv : wcap = BitVec.ofNat 64 wcap.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wcap.isLt]
  have hm3 : ((region (work + 524288#64) wcap.toNat ⋆
      region ((work + 524288#64) + BitVec.ofNat 64 wcap.toNat) (n - 524288 - wcap.toNat)) ⋆
      (region (work + 458752#64) 24 ⋆ region (work + 458776#64) 65512 ⋆ R)) m := by
    rw [← hwcapBv]; framecalc using hr24
  rw [region_merge_eq_p3 (n := n - 524288) (by omega) (by omega)] at hm3
  have hm2 : ((region (work + 458776#64) 65512 ⋆
      region ((work + 458776#64) + BitVec.ofNat 64 65512) (n - 524288)) ⋆
      (region (work + 458752#64) 24 ⋆ R)) m := by
    have ha2 : (work + 458776#64) + BitVec.ofNat 64 65512 = work + 524288#64 := by
      rw [BitVec.add_assoc]; congr 1
    rw [ha2]; framecalc using hm3
  rw [region_merge_eq_p3 (n := n - 458776) (by omega) (by omega)] at hm2
  have hm1 : ((region (work + 458752#64) 24 ⋆
      region ((work + 458752#64) + BitVec.ofNat 64 24) (n - 458776)) ⋆ R) m := by
    have ha1 : (work + 458752#64) + BitVec.ofNat 64 24 = work + 458776#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [ha1]; framecalc using hm2
  rwa [region_merge_eq_p3 (n := n - 458752) (by omega) (by omega)] at hm1

private theorem uncarve_cert_and_work_tail_x
    {outWork inCnf in2 wcap memBase memLen' : BitVec 64}
    {n cwordsNat : Nat}
    {inWs certWs outF offs1 valsF poolF mrkF tqF tmpF : List (BitVec 32)}
    {bs1 bs2 : List UInt8} {R : Mem 64 → Prop} {m5 : Mem 64}
    (hn : 1048576 ≤ n) (hfitW : n ≤ 2 ^ 64)
    (hwcapLo : 524288 ≤ wcap.toNat) (hwcapHi : wcap.toNat ≤ n - 524288)
    (hmemBase : memBase = outWork + 524288#64)
    (hcwFit : 81920 + 4 * cwordsNat ≤ wcap.toNat)
    (hcertWsL : certWs.length = cwordsNat)
    (hinWsFit : 4 * inWs.length ≤ 2 ^ 64) (hinBytes : bytesOf (t := i32) inWs = bs1)
    (hlensF : Vxg2SliceLens outF offs1 valsF poolF mrkF tqF tmpF)
    (hm5 : (array (t := i32) inCnf inWs ⋆ array (t := i32) (memBase + 81920#64) certWs ⋆
      Vxg2WorkSlices outWork outF offs1 valsF poolF mrkF tqF tmpF ⋆
      (region memBase 81920 ⋆
        region ((memBase + 81920#64) + BitVec.ofNat 64 (4 * cwordsNat))
          (wcap.toNat - 81920 - 4 * cwordsNat) ⋆
        cell64 (outWork + 458752#64) memBase ⋆
        cell64 ((outWork + 458752#64) + 8#64) memLen' ⋆
        cell64 ((outWork + 458752#64) + 16#64) wcap ⋆
        region (outWork + 458776#64) 65512 ⋆
        region (memBase + wcap) (n - 524288 - wcap.toNat) ⋆
        bytes in2 bs2 ⋆ R)) m5) :
    (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ array (t := i32) outWork outF ⋆
      region (outWork + 65536#64) (n - 65536) ⋆ R) m5 := by
  subst hmemBase
  let mb := outWork + 524288#64
  have hm5' : (array (t := i32) (mb + 81920#64) certWs ⋆
      (region mb 81920 ⋆
        region ((mb + 81920#64) + BitVec.ofNat 64 (4 * cwordsNat))
          (wcap.toNat - 81920 - 4 * cwordsNat) ⋆
        cell64 (outWork + 458752#64) mb ⋆ cell64 ((outWork + 458752#64) + 8#64) memLen' ⋆
        cell64 ((outWork + 458752#64) + 16#64) wcap ⋆ region (outWork + 458776#64) 65512 ⋆
        region (mb + wcap) (n - 524288 - wcap.toNat) ⋆
        Vxg2WorkSlices outWork outF offs1 valsF poolF mrkF tqF tmpF ⋆
        array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)) m5 := by framecalc using hm5
  have hmCertReg : (region (mb + 81920#64) (4 * cwordsNat) ⋆
      (region mb 81920 ⋆
        region ((mb + 81920#64) + BitVec.ofNat 64 (4 * cwordsNat))
          (wcap.toNat - 81920 - 4 * cwordsNat) ⋆
        cell64 (outWork + 458752#64) mb ⋆ cell64 ((outWork + 458752#64) + 8#64) memLen' ⋆
        cell64 ((outWork + 458752#64) + 16#64) wcap ⋆ region (outWork + 458776#64) 65512 ⋆
        region (mb + wcap) (n - 524288 - wcap.toNat) ⋆
        Vxg2WorkSlices outWork outF offs1 valsF poolF mrkF tqF tmpF ⋆
        array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)) m5 := by
    refine sep_mono (fun _ ha => ?_) hm5'
    have := wcap.isLt
    have hr := array_to_region (t := i32) (by change 4 * certWs.length ≤ 2 ^ 64; omega) ha
    simpa [Ty.bytes, Ty.size, i32, hcertWsL] using hr
  have hcMerge1 : ((region (mb + 81920#64) (4 * cwordsNat) ⋆
      region ((mb + 81920#64) + BitVec.ofNat 64 (4 * cwordsNat))
        (wcap.toNat - 81920 - 4 * cwordsNat)) ⋆
      (region mb 81920 ⋆
        cell64 (outWork + 458752#64) mb ⋆ cell64 ((outWork + 458752#64) + 8#64) memLen' ⋆
        cell64 ((outWork + 458752#64) + 16#64) wcap ⋆ region (outWork + 458776#64) 65512 ⋆
        region (mb + wcap) (n - 524288 - wcap.toNat) ⋆
        Vxg2WorkSlices outWork outF offs1 valsF poolF mrkF tqF tmpF ⋆
        array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)) m5 := by framecalc using hmCertReg
  rw [region_merge_eq_p3 (n := wcap.toNat - 81920) (by omega) (by omega)] at hcMerge1
  have hcMerge2 : ((region mb 81920 ⋆ region (mb + BitVec.ofNat 64 81920) (wcap.toNat - 81920)) ⋆
      (cell64 (outWork + 458752#64) mb ⋆ cell64 ((outWork + 458752#64) + 8#64) memLen' ⋆
        cell64 ((outWork + 458752#64) + 16#64) wcap ⋆ region (outWork + 458776#64) 65512 ⋆
        region (mb + wcap) (n - 524288 - wcap.toNat) ⋆
        Vxg2WorkSlices outWork outF offs1 valsF poolF mrkF tqF tmpF ⋆
        array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)) m5 := by framecalc using hcMerge1
  rw [region_merge_eq_p3 (n := wcap.toNat) (by omega) (by omega)] at hcMerge2
  have hmUncarve5 := uncarve_wasm_arena_x (work := outWork) (wcap := wcap)
    (v0 := mb) (v1 := memLen') (v2 := wcap) (n := n) (m := m5) hn hfitW hwcapLo hwcapHi
    (R := Vxg2WorkSlices outWork outF offs1 valsF poolF mrkF tqF tmpF ⋆
      array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R) (by framecalc using hcMerge2)
  have hmTail5 := collapse_vxg2_work_tail (work := outWork) (n := n) (m := m5) hn hfitW hlensF
    (R := array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R) (by framecalc using hmUncarve5)
  rw [array32_eq_bytes_x inCnf inWs hinWsFit, hinBytes] at hmTail5
  framecalc using hmTail5

private theorem collapse_out_and_tail_x {outWork inCnf in2 : BitVec 64} {n : Nat}
    {outF : List (BitVec 32)} {bs1 bs2 : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : 1048576 ≤ n) (hfitW : n ≤ 2 ^ 64) (houtL : outF.length = 16384)
    (hm : (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ array (t := i32) outWork outF ⋆
      region (outWork + 65536#64) (n - 65536) ⋆ R) m) :
    (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ region outWork n ⋆ R) m := by
  have h1 := array16384_to_region_x (m := m) houtL
    (R := region (outWork + 65536#64) (n - 65536) ⋆ bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ R)
    (by framecalc using hm)
  have h2 : ((region outWork 65536 ⋆ region (outWork + BitVec.ofNat 64 65536) (n - 65536)) ⋆
      (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ R)) m := by
    change ((region outWork 65536 ⋆ region (outWork + 65536#64) (n - 65536)) ⋆ _) m
    framecalc using h1
  rw [region_merge_eq_p3 (n := n) (by omega) (by omega)] at h2
  framecalc using h2

public theorem vxg2_gauss_bytes_wp (Γ : Env)
    (hScan : Γ.Has "vxg2_scan_clauses" vxg2ScanClausesSpec)
    (hCopy : Γ.Has "vxg2_copy_u32" vxg2CopySpec)
    (hWasm : Γ.Has "vibesat_wasm_vxg2" vxg2WasmExternSpec)
    (hVer : Γ.Has "vxg2_verify_and_apply" vxg2VerifyAndApplySpec) :
    ∀ xs m Q X, vxg2GaussBytesSpec xs m Q X →
      Func.wp Γ vxg2_gauss_bytes_body xs m Q X := by
  rintro ⟨inCnf, len1, in2, len2, outWork, n, ⟨⟩⟩ mem Q X
    ⟨bs1, bs2, R, hm, hlen1, hlen2, hfit1, hfit2, hfitW, hQ⟩
  have ret0 : ∀ m', (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ region outWork n.toNat ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) (fun _ => hm')
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  unfold Func.wp vxg2_gauss_bytes_body
  by_cases halign : len1 &&& 3#64 ≠ 0#64
  · sym =>
      fsteps_nogrp
      tactic => exact ret0 mem hm
  have halign0 : len1 &&& 3#64 = 0#64 := Classical.not_not.mp halign
  have hmod4 := toNat_mod4_of_and3_x len1 halign0
  have hshr2 := toNat_shr2_x len1
  obtain ⟨inWs, hinWsLen, hinBytes⟩ :=
    LeanQbe.T.FC.exists_words32 (len1 >>> (2 : BitVec 64)).toNat bs1 (by omega)
  sym =>
    fsteps_nogrp
    · tactic => exact ret0 mem hm
    · tactic => exact ret0 mem hm
    · tactic => exact ret0 mem hm
    · ftactic =>
        have hlen1Ge16 : ¬ len1.toNat < (16 : BitVec 64).toNat := ‹_›
        have hlen1Le64k : ¬ (65536 : BitVec 64).toNat < len1.toNat := ‹_›
        have hnGe1M : ¬ n.toNat < (1048576 : BitVec 64).toNat := hc
        change ¬ len1.toNat < 16 at hlen1Ge16
        change ¬ 65536 < len1.toNat at hlen1Le64k
        change ¬ n.toNat < 1048576 at hnGe1M
        have hinWsBnd : 4 ≤ inWs.length ∧ inWs.length ≤ 16384 := by omega
        obtain ⟨out0, offs0, vals0, pool0, mrk0, tq0, tmp0, hlens0, hmCarved⟩ :=
          carve_vxg2_work (work := outWork) (n := n.toNat) (m := mem) (by omega) (by omega)
            (R := bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ R) (by framecalc using hm)
        rw [← hinBytes, ← array32_eq_bytes_x inCnf inWs (by omega)] at hmCarved
        refine wp_call_of_spec _ _ (hScan
          (inCnf, len1 >>> (2 : BitVec 64), outWork + 65536#64, 16384#64, ()) mem _ X
          ⟨inWs, offs0,
            array (t := i32) outWork out0 ⋆ array (t := i32) (outWork + 131072#64) vals0 ⋆
              array (t := i32) (outWork + 196608#64) pool0 ⋆
              array (t := i32) (outWork + 262144#64) mrk0 ⋆
              array (t := i32) (outWork + 327680#64) tq0 ⋆
              array (t := i32) (outWork + 393216#64) tmp0 ⋆
              region (outWork + 458752#64) (n.toNat - 458752) ⋆ bytes in2 bs2 ⋆ R,
            by unfold Vxg2WorkSlices at hmCarved; framecalc using hmCarved,
            hinWsLen.symm, hlens0.2.1.symm,
            by omega, by rw [hlens0.2.1]; decide, ?_⟩)
        intro rScan offs1 m1 hoffs1L hrScan01 hm1 hscanOk
        sym =>
          fsteps_nogrp
          · tactic =>
              have hlens1 : Vxg2SliceLens out0 offs1 vals0 pool0 mrk0 tq0 tmp0 :=
                ⟨hlens0.1, hoffs1L.trans hlens0.2.1, hlens0.2.2.1, hlens0.2.2.2.1,
                  hlens0.2.2.2.2.1, hlens0.2.2.2.2.2.1, hlens0.2.2.2.2.2.2⟩
              have hmReg := collapse_vxg2_work_all (n := n.toNat) (m := m1) (by omega) (by omega)
                hlens1 (R := array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)
                (by unfold Vxg2WorkSlices; framecalc using hm1)
              rw [array32_eq_bytes_x inCnf inWs (by omega), hinBytes] at hmReg
              exact ret0 m1 (by framecalc using hmReg)
          · ftactic =>
              have hrScan1 : rScan = 1#64 := by
                rcases hrScan01 with rfl | rfl; exact absurd rfl hc; rfl
              obtain ⟨_, hmagic, hnv8192, hnclsCap, htot4, htotCs, htotCap, inCls, hscanRel⟩ :=
                hscanOk hrScan1
              let inNv := (inWs.getD 1 0#32).toNat
              have hinDec : Cnf1Decoded inWs inNv inCls :=
                ⟨by omega, hmagic, rfl, by dsimp [inNv]; omega, htot4,
                  by omega, offs1.take (inWs.getD 2 0#32).toNat,
                  List.length_take_of_le (by rw [hoffs1L, hlens0.2.1]; exact hnclsCap),
                  scanClausesRel_take_self htotCs hscanRel⟩
              let totWBv := BitVec.setWidth 64 (inWs[3]'(by omega))
              have htotWBvNat : totWBv.toNat = (inWs.getD 3 0#32).toNat := by
                dsimp only [totWBv]
                rw [bv_setWidth64_toNat_x, getElem_eq_getD_u32_x inWs 3 (by omega)]
              have htotOut : totWBv.toNat ≤ out0.length := by
                rw [htotWBvNat, hlens0.1]; omega
              have htotIn : totWBv.toNat ≤ inWs.length := by
                rw [htotWBvNat]; exact htotCs
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_call_of_spec _ _ (hCopy (outWork, inCnf, totWBv, ()) m1 _ X
                    ⟨out0, inWs,
                      array (t := i32) (outWork + 65536#64) offs1 ⋆
                        array (t := i32) (outWork + 131072#64) vals0 ⋆
                        array (t := i32) (outWork + 196608#64) pool0 ⋆
                        array (t := i32) (outWork + 262144#64) mrk0 ⋆
                        array (t := i32) (outWork + 327680#64) tq0 ⋆
                        array (t := i32) (outWork + 393216#64) tmp0 ⋆
                        region (outWork + 458752#64) (n.toNat - 458752) ⋆ bytes in2 bs2 ⋆ R,
                      by framecalc using hm1, htotOut, htotIn,
                      by rw [hlens0.1]; decide, by omega, ?_⟩)
                  intro out1 m2 hout1L htk1 _ hm2
                  have hout1L16 : out1.length = 16384 := hout1L.trans hlens0.1
                  rw [htotWBvNat] at htk1
                  have hout1Dec : Cnf1Decoded out1 inNv inCls :=
                    cnf1Decoded_of_copy_x hinDec hout1L16 (by omega) htk1
                  have hlens2 : Vxg2SliceLens out1 offs1 vals0 pool0 mrk0 tq0 tmp0 :=
                    ⟨hout1L16, hoffs1L.trans hlens0.2.1, hlens0.2.2.1, hlens0.2.2.2.1,
                      hlens0.2.2.2.2.1, hlens0.2.2.2.2.2.1, hlens0.2.2.2.2.2.2⟩
                  have retFallback1 : ∀ mF,
                      (Vxg2WorkSlices outWork out1 offs1 vals0 pool0 mrk0 tq0 tmp0 ⋆
                        region (outWork + 458752#64) (n.toNat - 458752) ⋆
                        (array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)) mF →
                      Q (1#64, ()) mF := fun mF hmF => by
                    have htail := collapse_vxg2_work_tail (by omega) (by omega) hlens2 hmF
                    rw [array32_eq_bytes_x inCnf inWs (by omega), hinBytes] at htail
                    exact hQ 1#64 mF (Or.inr (Or.inl rfl))
                      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                      (fun _ => ⟨by omega, inWs, out1, inNv, inCls, inCls,
                        hinBytes, hout1L16, hinDec, hout1Dec, Iff.rfl, by framecalc using htail⟩)
                  let wcap := (n - 524288#64) &&& (~~~65535#64)
                  by_cases hwcapBad : wcap.toNat < 524288 ∨ 33554432 < wcap.toNat
                  · rcases hwcapBad with hwLt | hwGt
                    · sym =>
                        fsteps_nogrp
                        tactic =>
                          exact retFallback1 m2 (by unfold Vxg2WorkSlices; framecalc using hm2)
                    · by_cases hwLt : wcap.toNat < 524288
                      · exact False.elim (by omega)
                      · sym =>
                          fsteps_nogrp
                          tactic =>
                            exact retFallback1 m2 (by unfold Vxg2WorkSlices; framecalc using hm2)
                  · have hwcapLo0 : ¬ wcap.toNat < 524288 := fun h => hwcapBad (Or.inl h)
                    have hwcapHi0 : ¬ 33554432 < wcap.toNat := fun h => hwcapBad (Or.inr h)
                    have hwcapBnd :
                        ¬ wcap.toNat < (524288 : BitVec 64).toNat ∧
                        ¬ (33554432 : BitVec 64).toNat < wcap.toNat :=
                      ⟨hwcapLo0, hwcapHi0⟩
                    rcases hwcapBnd with ⟨hwcapLoB, hwcapHiB⟩
                    have hwcapLe : wcap.toNat ≤ n.toNat - 524288 := by
                      dsimp only [wcap]
                      have hsub : (n - 524288#64).toNat = n.toNat - 524288 :=
                        bv64_sub_x n 524288#64 (by show 524288 ≤ n.toNat; omega)
                      rw [BitVec.toNat_and, hsub]; exact Nat.and_le_left
                    obtain ⟨v0, v1, v2, hmArena⟩ :=
                      carve_wasm_arena_x (work := outWork) (wcap := wcap) (n := n.toNat)
                        (m := m2) (by omega) (by omega) (by omega) hwcapLe
                        (R := Vxg2WorkSlices outWork out1 offs1 vals0 pool0 mrk0 tq0 tmp0 ⋆
                          array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)
                        (by unfold Vxg2WorkSlices; framecalc using hm2)
                    let vmCtx := outWork + 458752#64
                    let memBase := outWork + 524288#64
                    rw [region_split_at_x (a := memBase) (m1 := 16384)
                        (m2 := 65536 + (wcap.toNat - 81920))
                        (b := memBase + 16384#64) (by omega) rfl (by omega),
                      region_split_at_x (a := memBase + 16384#64) (m1 := 65536)
                        (m2 := wcap.toNat - 81920)
                        (b := memBase + 81920#64) (by omega)
                        (by rw [BitVec.add_assoc]; congr 1) (by omega)] at hmArena
                    have hmWin64 : (region (memBase + 16384#64) (4 * 16384) ⋆
                        (cell64 vmCtx v0 ⋆ cell64 (vmCtx + 8#64) v1 ⋆
                          cell64 (vmCtx + 16#64) v2 ⋆
                          region (outWork + 458776#64) 65512 ⋆
                          region memBase 16384 ⋆
                          region (memBase + 81920#64) (wcap.toNat - 81920) ⋆
                          region (memBase + wcap) (n.toNat - 524288 - wcap.toNat) ⋆
                          Vxg2WorkSlices outWork out1 offs1 vals0 pool0 mrk0 tq0 tmp0 ⋆
                          array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)) m2 := by
                      change (region (memBase + 16384#64) 65536 ⋆ _) m2
                      framecalc using hmArena
                    have hmWinArr := sep_mono
                      (fun _ hr => region_to_array_bits (b := 4) (memBase + 16384#64) 16384
                        (by decide) hr) hmWin64
                    rw [sep_ex_l] at hmWinArr
                    obtain ⟨wIn0, hmWinArr⟩ := hmWinArr
                    rw [sep_pure_l] at hmWinArr
                    obtain ⟨hwIn0L, hmWinArr⟩ := hmWinArr
                    have htotWin : totWBv.toNat ≤ wIn0.length := by rw [hwIn0L]; omega
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i hm2c
                        refine wp_call_of_spec _ _ (hCopy
                          (memBase + 16384#64, inCnf, totWBv, ()) _ _ X
                          ⟨wIn0, inWs,
                            region memBase 16384 ⋆
                              region (memBase + 81920#64) (wcap.toNat - 81920) ⋆
                              cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) wcap ⋆
                              cell64 (vmCtx + 16#64) wcap ⋆
                              region (outWork + 458776#64) 65512 ⋆
                              region (memBase + wcap) (n.toNat - 524288 - wcap.toNat) ⋆
                              Vxg2WorkSlices outWork out1 offs1 vals0 pool0 mrk0 tq0 tmp0 ⋆
                              bytes in2 bs2 ⋆ R,
                            by framecalc using hm2c, htotWin, htotIn,
                            by rw [hwIn0L]; decide, by omega, ?_⟩)
                        intro wIn1 m3 hwIn1L _ _ hm3
                        have hwInReg := array16384_to_region_x (a := memBase + 16384#64)
                          (m := m3) (hwIn1L.trans hwIn0L)
                          (R := region memBase 16384 ⋆
                            region (memBase + 81920#64) (wcap.toNat - 81920) ⋆
                            cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) wcap ⋆
                            cell64 (vmCtx + 16#64) wcap ⋆
                            region (outWork + 458776#64) 65512 ⋆
                            region (memBase + wcap) (n.toNat - 524288 - wcap.toNat) ⋆
                            Vxg2WorkSlices outWork out1 offs1 vals0 pool0 mrk0 tq0 tmp0 ⋆
                            array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)
                          (by framecalc using hm3)
                        have haWrest : (memBase + 16384#64) + BitVec.ofNat 64 65536 =
                            memBase + 81920#64 := by rw [BitVec.add_assoc]; congr 1
                        have hwMerge1 : ((region (memBase + 16384#64) 65536 ⋆
                            region ((memBase + 16384#64) + BitVec.ofNat 64 65536)
                              (wcap.toNat - 81920)) ⋆
                            (region memBase 16384 ⋆
                              cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) wcap ⋆
                              cell64 (vmCtx + 16#64) wcap ⋆
                              region (outWork + 458776#64) 65512 ⋆
                              region (memBase + wcap) (n.toNat - 524288 - wcap.toNat) ⋆
                              Vxg2WorkSlices outWork out1 offs1 vals0 pool0 mrk0 tq0 tmp0 ⋆
                              array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)) m3 := by
                          rw [haWrest]; framecalc using hwInReg
                        rw [region_merge_eq_p3 (n := wcap.toNat - 16384) (by omega)
                          (by omega)] at hwMerge1
                        have hwMerge2 : ((region memBase 16384 ⋆
                            region (memBase + BitVec.ofNat 64 16384) (wcap.toNat - 16384)) ⋆
                            (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) wcap ⋆
                              cell64 (vmCtx + 16#64) wcap ⋆
                              region (outWork + 458776#64) 65512 ⋆
                              region (memBase + wcap) (n.toNat - 524288 - wcap.toNat) ⋆
                              Vxg2WorkSlices outWork out1 offs1 vals0 pool0 mrk0 tq0 tmp0 ⋆
                              array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)) m3 := by
                          framecalc using hwMerge1
                        rw [region_merge_eq_p3 (n := wcap.toNat) (by omega) (by omega)]
                          at hwMerge2
                        let R_host : Mem 64 → Prop :=
                          region (outWork + 458776#64) 65512 ⋆
                            region (memBase + wcap) (n.toNat - 524288 - wcap.toNat) ⋆
                            Vxg2WorkSlices outWork out1 offs1 vals0 pool0 mrk0 tq0 tmp0 ⋆
                            array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R
                        have hWmem3 : WasmMemInv true vmCtx memBase wcap wcap R_host m3 := by
                          unfold WasmMemInv; simp only [↓reduceIte]
                          refine ⟨Nat.le_refl _, ?_⟩
                          change (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) wcap ⋆
                            cell64 (vmCtx + 16#64) wcap ⋆ region memBase wcap.toNat ⋆
                            R_host) m3
                          dsimp only [R_host]; framecalc using hwMerge2
                        refine wp_call_of_spec _ _ (hWasm
                          (vmCtx, 80000000#64, 16384#32, 81920#32, 131072#32, ()) m3 _ X
                          ⟨memBase, wcap, wcap, R_host, hWmem3, ?_⟩)
                        rintro ⟨wSt, wRem, wLen, ⟨⟩⟩ m4 ⟨_, _, memLen', _, hWmem4⟩
                        clear hm hmCarved hm1 hm2 hmArena hmWin64 hmWinArr hm2c hm3
                          hwInReg hwMerge1 hwMerge2 hWmem3
                        unfold WasmMemInv at hWmem4; simp only [↓reduceIte] at hWmem4
                        rcases hWmem4 with ⟨_, hFrame4⟩
                        change (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
                          cell64 (vmCtx + 16#64) wcap ⋆ region memBase wcap.toNat ⋆
                          R_host) m4 at hFrame4
                        have retWasmFallback : Q (1#64, ()) m4 := by
                          have hF4 := hFrame4
                          dsimp only [R_host] at hF4
                          have hmUncarve := uncarve_wasm_arena_x (work := outWork)
                            (wcap := wcap) (v0 := memBase) (v1 := memLen') (v2 := wcap)
                            (n := n.toNat) (m := m4) (by omega) (by omega) (by omega) hwcapLe
                            (R := Vxg2WorkSlices outWork out1 offs1 vals0 pool0 mrk0
                                tq0 tmp0 ⋆
                              array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)
                            (by framecalc using hF4)
                          exact retFallback1 m4 (by framecalc using hmUncarve)
                        by_cases hwAlign : wLen &&& 3#32 ≠ 0#32
                        · sym =>
                            fsteps
                            · tactic => exact retWasmFallback
                            · tactic => exact retWasmFallback
                            · tactic => exact retWasmFallback
                            · tactic => exact retWasmFallback
                        have hwAlign0 : wLen &&& 3#32 = 0#32 := Classical.not_not.mp hwAlign
                        have hwMod4 := toNat_mod4_of_and3_u32_x wLen hwAlign0
                        have hwShr2 := toNat_shr2_u32_x wLen
                        sym =>
                          fsteps
                          · tactic => exact retWasmFallback
                          · tactic => exact retWasmFallback
                          · tactic => exact retWasmFallback
                          · ftactic =>
                              have hwGe16 : ¬ wLen.toNat < (16 : BitVec 32).toNat := ‹_›
                              have hwLe128k : ¬ (131072 : BitVec 32).toNat < wLen.toNat := ‹_›
                              change ¬ wLen.toNat < 16 at hwGe16
                              change ¬ 131072 < wLen.toNat at hwLe128k
                              let cwordsNat := (wLen >>> (2 : BitVec 32)).toNat
                              have hcw4 : 4 * cwordsNat = wLen.toNat := by
                                dsimp only [cwordsNat]; omega
                              dsimp only [R_host] at hFrame4
                              rw [region_split_at_x (a := memBase) (m1 := 81920)
                                  (m2 := 4 * cwordsNat + (wcap.toNat - 81920 - 4 * cwordsNat))
                                  (b := memBase + 81920#64) (by omega) rfl (by omega),
                                region_split_at_x (a := memBase + 81920#64) (m1 := 4 * cwordsNat)
                                  (m2 := wcap.toNat - 81920 - 4 * cwordsNat)
                                  (b := (memBase + 81920#64) + BitVec.ofNat 64 (4 * cwordsNat))
                                  (by omega) rfl (by omega)] at hFrame4
                              have hmCertPre : (region (memBase + 81920#64) (4 * cwordsNat) ⋆
                                  (region memBase 81920 ⋆
                                    region ((memBase + 81920#64) +
                                      BitVec.ofNat 64 (4 * cwordsNat))
                                      (wcap.toNat - 81920 - 4 * cwordsNat) ⋆
                                    cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
                                    cell64 (vmCtx + 16#64) wcap ⋆
                                    region (outWork + 458776#64) 65512 ⋆
                                    region (memBase + wcap) (n.toNat - 524288 - wcap.toNat) ⋆
                                    Vxg2WorkSlices outWork out1 offs1 vals0 pool0 mrk0
                                      tq0 tmp0 ⋆
                                    array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)) m4 := by
                                framecalc using hFrame4
                              have hmCertArr := sep_mono
                                (fun _ hr => region_to_array_bits (b := 4)
                                  (memBase + 81920#64) cwordsNat (by omega) hr) hmCertPre
                              rw [sep_ex_l] at hmCertArr
                              obtain ⟨certWs, hmCertArr⟩ := hmCertArr
                              rw [sep_pure_l] at hmCertArr
                              obtain ⟨hcertWsL, hmCertArr⟩ := hmCertArr
                              refine wp_call_of_spec _ _ (hVer
                                (inCnf, memBase + 81920#64,
                                  BitVec.setWidth 64 (wLen >>> (2 : BitVec 32)),
                                  outWork, ()) m4 _ X
                                ⟨inWs, certWs, out1, offs1, vals0, pool0, mrk0, tq0, tmp0,
                                  inNv, inCls,
                                  region memBase 81920 ⋆
                                    region ((memBase + 81920#64) +
                                      BitVec.ofNat 64 (4 * cwordsNat))
                                      (wcap.toNat - 81920 - 4 * cwordsNat) ⋆
                                    cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
                                    cell64 (vmCtx + 16#64) wcap ⋆
                                    region (outWork + 458776#64) 65512 ⋆
                                    region (memBase + wcap) (n.toNat - 524288 - wcap.toNat) ⋆
                                    bytes in2 bs2 ⋆ R,
                                  by framecalc using hmCertArr, hlens2,
                                  by rw [bv_setWidth64_toNat_x, hcertWsL],
                                  by omega, hinWsBnd.2, hnv8192,
                                  hinDec, hscanRel, ?_⟩)
                              intro rVer outF valsF poolF mrkF tqF tmpF m5 hlensF hrVer hm5
                                hunsat20 hequisat1
                              have hmFinal := uncarve_cert_and_work_tail_x (by omega) (by omega)
                                (by omega) hwcapLe rfl (by omega) hcertWsL (by omega) hinBytes
                                hlensF hm5
                              sym =>
                                fsteps
                                tactic =>
                                  rcases hrVer with rfl | rfl
                                  · obtain ⟨outCls, houtDecF, heqF⟩ := hequisat1 rfl
                                    exact hQ 1#64 m5 (Or.inr (Or.inl rfl))
                                      (fun h => absurd h (by decide))
                                      (fun h => absurd h (by decide))
                                      (fun _ => ⟨by omega, inWs, outF, inNv, inCls, outCls,
                                        hinBytes, hlensF.1, hinDec, houtDecF, heqF, hmFinal⟩)
                                  · have hmFull := collapse_out_and_tail_x (by omega) (by omega)
                                      hlensF.1 hmFinal
                                    exact hQ 20#64 m5 (Or.inr (Or.inr rfl))
                                      (fun h => absurd h (by decide))
                                      (fun _ => ⟨by omega, inWs, inNv, inCls,
                                        hinBytes, hinDec, hunsat20 rfl, hmFull⟩)
                                      (fun h => absurd h (by decide))

/-! ## 4. Open Host Environment & `ModuleOk vxg2HostEnv vxg2HostMod` -/

@[expose] public def vxg2HostEnv : Env
  | "vibesat_wasm_vxg2",
      [.bits 64, .bits 64, .bits 32, .bits 32, .bits 32],
      [.bits 32, .bits 64, .bits 32] => vxg2WasmExternSpec
  | "vxg2_popcnt32", [.bits 32], [.bits 32] => vxg2Popcnt32Spec
  | "vxg2_expected_mask64", [.bits 32, .bits 32], [.bits 64] => vxg2ExpectedMask64Spec
  | "vxg2_copy_u32", [.bits 64, .bits 64, .bits 64], [.bits 64] => vxg2CopySpec
  | "vxg2_zero_u32", [.bits 64, .bits 64], [.bits 64] => vxg2ZeroSpec
  | "vxg2_clear_marks", [.bits 64, .bits 64, .bits 64], [.bits 64] => vxg2ClearMarksSpec
  | "vxg2_append_clause", [.bits 64, .bits 64, .bits 64], [.bits 64] => vxg2AppendClauseSpec
  | "vxg2_scan_clauses", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vxg2ScanClausesSpec
  | "vxg2_check_bcp_clause", [.bits 64, .bits 64, .bits 32, .bits 64], [.bits 64] =>
      vxg2CheckBcpClauseSpec
  | "vxg2_check_subsumed_slot",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 32, .bits 32], [.bits 64] =>
      vxg2CheckSubsumedSlotSpec
  | "vxg2_step_base_xor",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vxg2StepBaseXorSpec
  | "vxg2_toggle_sources",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vxg2ToggleSourcesSpec
  | "vxg2_step_xor_comb",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vxg2StepXorCombSpec
  | "vxg2_cert_gauss_clause",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vxg2CertGaussClauseSpec
  | "vxg2_verify_and_apply",
      [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vxg2VerifyAndApplySpec
  | "vxg2_gauss_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vxg2GaussBytesSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem vxg2HostMod_acyclic : vxg2HostMod.checkAcyclic = true := by t_kernel_rfl

public theorem vxg2HostMod_ok : ModuleOk vxg2HostEnv vxg2HostMod := by
  refine Module.moduleOk_of_checkAcyclic vxg2HostMod_acyclic (fun fn hfn => ?_)
    (fun fn hfn => ?_)
  · simp only [vxg2HostMod, vxg2_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact vxg2_popcnt32_wf
    · exact vxg2_expected_mask64_wf
    · exact vxg2_copy_u32_wf
    · exact vxg2_zero_u32_wf
    · exact vxg2_clear_marks_wf
    · exact vxg2_append_clause_wf
    · exact vxg2_scan_clauses_wf
    · exact vxg2_check_bcp_clause_wf
    · exact vxg2_check_subsumed_slot_wf
    · exact vxg2_step_base_xor_wf
    · exact vxg2_toggle_sources_wf
    · exact vxg2_step_xor_comb_wf
    · exact vxg2_cert_gauss_clause_wf
    · exact vxg2_verify_and_apply_wf
    · exact vxg2_gauss_bytes_wf
  · simp only [vxg2HostMod, vxg2_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact vxg2_popcnt32_wp vxg2HostEnv
    · exact vxg2_expected_mask64_wp vxg2HostEnv
    · exact vxg2_copy_u32_wp vxg2HostEnv
    · exact vxg2_zero_u32_wp vxg2HostEnv
    · exact vxg2_clear_marks_wp vxg2HostEnv
    · exact vxg2_append_clause_wp vxg2HostEnv
    · exact vxg2_scan_clauses_wp vxg2HostEnv
    · exact vxg2_check_bcp_clause_wp vxg2HostEnv
    · exact vxg2_check_subsumed_slot_wp vxg2HostEnv
    · exact vxg2_step_base_xor_wp vxg2HostEnv
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact vxg2_toggle_sources_wp vxg2HostEnv (fun _ _ _ _ h => h)
    · exact vxg2_step_xor_comb_wp vxg2HostEnv
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact vxg2_cert_gauss_clause_wp vxg2HostEnv
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact vxg2_verify_and_apply_wp vxg2HostEnv
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact vxg2_gauss_bytes_wp vxg2HostEnv
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)

end LeanQbe.T.Examples.Vibesat.Xor
