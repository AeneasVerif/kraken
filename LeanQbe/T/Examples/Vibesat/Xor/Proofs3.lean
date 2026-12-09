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
open LeanQbe.T.Examples.Vibesat.Common
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Vibesat.Ref

/-! ## 1. Pure & Dispatch Helpers for `vxg2_verify_and_apply` -/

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

private theorem cpos_step_setup2_x {cwords cpos : BitVec 64} {certs : List (BitVec 32)}
    (hcwords : cwords.toNat = certs.length) (hcert32 : certs.length < 2 ^ 32)
    (hcposLt : cpos.toNat < certs.length) (k : Nat) (hk : k = 4 ∨ k = 5)
    (hremCond : ¬ (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 < (BitVec.ofNat 64 k).toNat) :
    cpos.toNat + k ≤ certs.length ∧
    ∃ (hld1 : ((cpos + 1#64) * 4#64).toNat / 4 < certs.length)
      (hld2 : ((cpos + 2#64) * 4#64).toNat / 4 < certs.length),
      certs[((cpos + 1#64) * 4#64).toNat / 4]'hld1 = certs.getD (cpos.toNat + 1) 0#32 ∧
      certs[((cpos + 2#64) * 4#64).toNat / 4]'hld2 = certs.getD (cpos.toNat + 2) 0#32 := by
  have hk64 : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hcwords, hk64] at hremCond
  have hrem : cpos.toNat + k ≤ certs.length := by omega
  have h1 : ((cpos + 1#64) * 4#64).toNat / 4 = cpos.toNat + 1 :=
    idx32_add_bv_x cpos 1#64 (by change cpos.toNat + 1 < 2 ^ 60; omega)
  have h2 : ((cpos + 2#64) * 4#64).toNat / 4 = cpos.toNat + 2 :=
    idx32_add_bv_x cpos 2#64 (by change cpos.toNat + 2 < 2 ^ 60; omega)
  exact ⟨hrem, by rw [h1]; omega, by rw [h2]; omega,
    getElem_idx_eq_getD_x certs _ (by omega) h1, getElem_idx_eq_getD_x certs _ (by omega) h2⟩

private theorem base_branch_bounds_x {cwords cpos : BitVec 64} {certs : List (BitVec 32)}
    (hcwords : cwords.toNat = certs.length) (hcert32 : certs.length < 2 ^ 32)
    (hrem4 : cpos.toNat + 4 ≤ certs.length)
    {hlt1 : (cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 < certs.length}
    (hk1Cond : ¬ certs[(cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat <
      (1 : BitVec 32).toNat)
    (hk6Cond : ¬ (6 : BitVec 32).toNat <
      certs[(cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat)
    (hneedCond : ¬ (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 <
      ((3 : BitVec 64).toNat + certs[(cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat +
        ((1 : BitVec 64) <<< ((2 ^ 32 - (1 : BitVec 32).toNat +
          certs[(cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat) %
          2 ^ 32 % 2 ^ 64 % 64)).toNat) % 2 ^ 64) :
    1 ≤ (certs.getD (cpos.toNat + 1) 0#32).toNat ∧ (certs.getD (cpos.toNat + 1) 0#32).toNat ≤ 6 ∧
    cpos.toNat + 3 + (certs.getD (cpos.toNat + 1) 0#32).toNat +
      2 ^ ((certs.getD (cpos.toNat + 1) 0#32).toNat - 1) ≤ certs.length := by
  simp only [getElem_eq_getD_u32_x,
    (by omega : (cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cpos.toNat + 1),
    hcwords] at hk1Cond hk6Cond hneedCond
  have hk1 : 1 ≤ (certs.getD (cpos.toNat + 1) 0#32).toNat :=
    by change ¬ _ < 1 at hk1Cond; omega
  have hk6 : (certs.getD (cpos.toNat + 1) 0#32).toNat ≤ 6 :=
    by change ¬ 6 < _ at hk6Cond; omega
  exact ⟨hk1, hk6, need_fit_aux hcert32 hrem4 hk1 hk6 hneedCond⟩

private theorem comb_branch_bounds_x {cwords cpos : BitVec 64} {certs : List (BitVec 32)}
    (hcwords : cwords.toNat = certs.length) (hcert32 : certs.length < 2 ^ 32)
    (hrem5 : cpos.toNat + 5 ≤ certs.length)
    {hlt1 : (cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 < certs.length}
    {hlt2 : (cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 < certs.length}
    (hokCond : ¬ (6 : BitVec 64).toNat <
      certs[(cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64)
    (hcombCond : ¬ (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 <
      ((5 : BitVec 64).toNat + certs[(cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat +
        certs[(cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat) % 2 ^ 64) :
    cpos.toNat + 5 + (certs.getD (cpos.toNat + 1) 0#32).toNat +
      (certs.getD (cpos.toNat + 2) 0#32).toNat ≤ certs.length := by
  simp only [getElem_eq_getD_u32_x, bv32_toNat_mod64_x,
    (by omega : (cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cpos.toNat + 1),
    (by omega : (cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cpos.toNat + 2),
    hcwords, show (5 : BitVec 64).toNat = 5 from rfl,
    show (6 : BitVec 64).toNat = 6 from rfl] at hokCond hcombCond
  have := (certs.getD (cpos.toNat + 1) 0#32).isLt; omega

private theorem cert_branch_bounds_x {cwords cpos : BitVec 64} {certs : List (BitVec 32)}
    (hcwords : cwords.toNat = certs.length) (hcert32 : certs.length < 2 ^ 32)
    (hrem4 : cpos.toNat + 4 ≤ certs.length)
    {hlt1 : (cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 < certs.length}
    {hlt2 : (cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 < certs.length}
    (hrvCond : ¬ (64 : BitVec 64).toNat <
      certs[(cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64)
    (hcertCond : ¬ (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 <
      ((4 : BitVec 64).toNat + certs[(cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat +
        certs[(cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat %
          2 ^ 64 * (2 : BitVec 64).toNat) % 2 ^ 64) :
    cpos.toNat + 4 + (certs.getD (cpos.toNat + 1) 0#32).toNat +
      2 * (certs.getD (cpos.toNat + 2) 0#32).toNat ≤ certs.length := by
  simp only [getElem_eq_getD_u32_x, bv32_toNat_mod64_x,
    (by omega : (cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cpos.toNat + 1),
    (by omega : (cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cpos.toNat + 2),
    hcwords, show (2 : BitVec 64).toNat = 2 from rfl, show (4 : BitVec 64).toNat = 4 from rfl,
    show (64 : BitVec 64).toNat = 64 from rfl] at hrvCond hcertCond
  have := (certs.getD (cpos.toNat + 1) 0#32).isLt; omega

private abbrev vxg2StDispatchTail (st : Val i64) (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool (by decide),
          args := (Arg.var st, Arg.imm 0, ()) } fun p1 =>
    .jnz (Arg.var p1.fst) (.ret (Arg.imm 1, ()))
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool (by decide),
               args := (Arg.var st, Arg.imm 2, ()) } fun p2 =>
        .jnz (Arg.var p2.fst) (.ret (Arg.imm 20, ())) k)

private theorem wp_vxg2_st_dispatch {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {st : Val i64} {k : Expr Val Cont [i64]}
    (hst : st = 0#64 ∨ st = 1#64 ∨ st = 2#64) (hret1 : Q (1#64, ()) m)
    (hret20 : st = 2#64 → Q (20#64, ()) m) (hok : st = 1#64 → wp Γ Q X k m) :
    wp Γ Q X (vxg2StDispatchTail st k) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hret1
    · tactic => exact hret20 ‹_›
    · tactic =>
        have hne0 : st ≠ 0#64 := ‹_›; have hne2 : st ≠ 2#64 := ‹_›
        rcases hst with rfl | rfl | rfl
        · exact absurd rfl hne0
        · exact hok rfl
        · exact absurd rfl hne2

/-! ## 2. `vxg2_verify_and_apply` WP Proof -/

private structure Vxg2VerifyCtx (Γ : Env) (cnf cert cwords work : BitVec 64)
    (cs certs offsWs : List (BitVec 32)) (nv0 : Nat) (F0 : List (List Nat))
    (R : Mem 64 → Prop) (Q : Post [i64]) (X : XPost) : Prop where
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
    Vxg2SliceLens outWs' offsWs valsWs' poolWs' mrkWs' tqWs' tmpWs' → (r = 1#64 ∨ r = 20#64) →
    (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vxg2WorkSlices work outWs' offsWs valsWs' poolWs' mrkWs' tqWs' tmpWs' ⋆ R) mem' →
    (r = 20#64 → ¬SatExists F0) →
    (r = 1#64 → ∃ outCls, Cnf1Decoded outWs' nv0 outCls ∧ (SatExists outCls ↔ SatExists F0)) →
    Q (r, ()) mem'

private theorem vxg2_bcp_lookup {Γ : Env} {cnf cert cwords work : BitVec 64}
    {cs certs offsWs : List (BitVec 32)} {nv0 : Nat} {F0 : List (List Nat)}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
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
  have hlk := scanClausesRel_lookup hctx.hscan hciTk
  dsimp only at hlk; rw [show (offsWs.take (cs.getD 2 0#32).toNat)[ci32.toNat]'hciTk =
    offsWs[ci32.toNat]'hciOffs from List.getElem_take] at hlk
  exact ⟨hciOffs,
    by rw [idx32_bv_x _ (by rw [bv_setWidth64_toNat_x]; omega), bv_setWidth64_toNat_x]
       exact hciOffs,
    hlk.2.2.1, hlk.2.2.2.2.1, hlk.2.2.2.2.2.1,
    (scanClausesRel_bounds hctx.hdec.1 hctx.hscan).2.2.2 _ hlk.2.2.2.2.2.1⟩

private def vxg2BcpApplyTailExpr (work cpos nXors rBcp : Val i64) (ulitBv : Val i32)
    (Jstep : Cont [i64, i64]) : Expr Val Cont [i64] :=
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool (by decide),
          args := (Arg.var rBcp, Arg.imm 0, ()) } fun p =>
    .jnz (Arg.var p.fst) (.ret (Arg.imm 1, ()))
      (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 .bool (by decide),
               args := (Arg.var ulitBv, Arg.imm 4294967295, ()) } fun p =>
        .jnz (Arg.var p.fst) (.ret (Arg.imm 20, ()))
          (.let_ { sig := [i32, i32], code := OpCode.xor i32,
                   args := (Arg.var ulitBv, Arg.imm 1, ()) } fun p =>
            .let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
              .let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var (work + 131072#64), Arg.var p.fst, ()) } fun p =>
                  .load i32 (Arg.var p.fst) fun ld =>
                    .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 .bool (by decide),
                            args := (Arg.var ld, Arg.imm 0, ()) } fun p =>
                      .jnz (Arg.var p.fst) (.ret (Arg.imm 20, ()))
                        (.let_ { sig := [i32], code := OpCode.zext 32 64,
                                 args := (Arg.var ulitBv, ()) } fun p =>
                          .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                            .let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var (work + 131072#64), Arg.var p.fst, ()) }
                              fun p =>
                              .store (t := i32) (Arg.imm 1) (Arg.var p.fst)
                                (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                         args := (Arg.imm 0, Arg.imm 4, ()) } fun p =>
                                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var (work + 393216#64), Arg.var p.fst, ()) }
                                    fun p =>
                                      .store (t := i32) (Arg.var ulitBv) (Arg.var p.fst)
                                        (.call (as := [i64, i64, i64]) (bs := [i64])
                                          "vxg2_append_clause"
                                          (Arg.var work, Arg.var (work + 393216#64),
                                            Arg.imm 1, ()) fun _ =>
                                          .let_ { sig := [i64, i64], code := OpCode.add i64,
                                                  args := (Arg.var cpos, Arg.imm 3, ()) } fun p =>
                                            .jump Jstep (Arg.var nXors, Arg.var p.fst, ()))))))

private theorem vxg2_call_bcp_step_wp {Γ : Env}
    {cnf cert cwords work cpos nXors : BitVec 64} {cOff32 ulitBv : BitVec 32}
    {cs certs outL offsWs valsL poolL mrkL tqL tmpL : List (BitVec 32)}
    {nv0 : Nat} {F0 Facc : List (List Nat)} {R : Mem 64 → Prop} {ml : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jstep : Cont [i64, i64]}
    (hctx : Vxg2VerifyCtx Γ cnf cert cwords work cs certs offsWs nv0 F0 R Q X)
    (hlL : Vxg2SliceLens outL offsWs valsL poolL mrkL tqL tmpL)
    (hdecL : Cnf1Decoded outL nv0 Facc) (hinvL : Vxg2StreamInv nv0 F0 Facc)
    (hvalsL : ValsSound F0 (2 * nv0) valsL) (hpoolL : PoolRowsOk F0 nv0 nXors.toNat poolL)
    (hmrkLZ : ∀ v < nv0, mrkL.getD v 0#32 = 0#32) (hret1Cur : Q (1#64, ()) ml)
    (hulitCase : ulitBv = 0xFFFFFFFF#32 ∨ ulitBv.toNat < 2 * nv0)
    (hcLtCs : cOff32.toNat < cs.length)
    (hcPlus : cOff32.toNat + 1 + (cs.getD cOff32.toNat 0#32).toNat ≤ cs.length)
    (hcMem : decodeClauseAt cs cOff32.toNat ∈ F0)
    (hcBnd : ∀ l ∈ decodeClauseAt cs cOff32.toNat, l < 2 * nv0)
    (hmlW : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vxg2WorkSlices work outL offsWs valsL poolL mrkL tqL tmpL ⋆ R) ml)
    (hJstep : ∀ (st : Val i64 × Val i64) ml',
      (∃ (outN valsN poolN mrkN tqN tmpN : List (BitVec 32)) (FaccN : List (List Nat)),
        Vxg2SliceLens outN offsWs valsN poolN mrkN tqN tmpN ∧
        Cnf1Decoded outN nv0 FaccN ∧ Vxg2StreamInv nv0 F0 FaccN ∧
        ValsSound F0 (2 * nv0) valsN ∧ PoolRowsOk F0 nv0 st.1.toNat poolN ∧
        (∀ v < nv0, mrkN.getD v 0#32 = 0#32) ∧
        (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
          Vxg2WorkSlices work outN offsWs valsN poolN mrkN tqN tmpN ⋆ R) ml') →
      Jstep (st.1, st.2, ()) ml') :
    wp Γ Q X (.call (as := [i64, i64, i32, i64]) (bs := [i64]) "vxg2_check_bcp_clause"
      (Arg.var cnf, Arg.var (BitVec.setWidth 64 cOff32), Arg.var ulitBv,
        Arg.var (work + 131072#64), ())
      fun r => vxg2BcpApplyTailExpr work cpos nXors r.fst ulitBv Jstep) ml := by
  have hnv8192 := hctx.hnv8192
  have hcOffNat := bv_setWidth64_toNat_x cOff32
  have hml := hmlW; unfold Vxg2WorkSlices WasmCnfWorkSlices at hml
  refine wp_call_of_spec _ _ (hctx.hBcp
    (cnf, BitVec.setWidth 64 cOff32, ulitBv, work + 131072#64, ()) ml _ X
    ⟨cs, valsL, nv0,
      array (t := i32) cert certs ⋆ array (t := i32) work outL ⋆
        array (t := i32) (work + 65536#64) offsWs ⋆ array (t := i32) (work + 196608#64) poolL ⋆
        array (t := i32) (work + 262144#64) mrkL ⋆ array (t := i32) (work + 327680#64) tqL ⋆
        array (t := i32) (work + 393216#64) tmpL ⋆ R,
      by framecalc using hml, by rw [hcOffNat]; exact hcLtCs,
      by rw [hcOffNat]; exact hcPlus, by rw [hcOffNat]; exact hcBnd,
      by rw [hlL.2.2.1]; omega, by have := hctx.hcs16384; omega,
      by rw [hlL.2.2.1]; decide, ?_⟩)
  intro rBcp hrBcp01 hrBcpOk
  unfold vxg2BcpApplyTailExpr
  sym =>
    fsteps_nogrp
    · tactic =>
        have hother := hrBcpOk (hrBcp01.elim (fun h => absurd h ‹_›) id)
        rw [hcOffNat] at hother
        have hulF : ulitBv = 0xFFFFFFFF#32 := ‹_›
        refine hctx.hQ 20#64 outL valsL poolL mrkL tqL tmpL ml hlL (Or.inr rfl) hmlW
          (fun _ => unsat_of_bcp_conflict hvalsL hcMem hcBnd fun l hl =>
            (hother l hl).elim (fun heqU => by
              have := hcBnd l hl; rw [hulF] at heqU
              change l = 4294967295 at heqU; omega) id)
          (fun h => absurd h (by decide))
    · ftactic =>
        have hother := hrBcpOk (hrBcp01.elim (fun h => absurd h ‹_›) id)
        rw [hcOffNat] at hother
        have hulLt : ulitBv.toNat < 2 * nv0 := hulitCase.elim (fun h => absurd h ‹_›) id
        have huEnt := bcp_unit_entailed hvalsL hcMem hcBnd hother
        have hulNegLt : (ulitBv ^^^ 1#32).toNat < 2 * nv0 := by
          rw [bv32_xor1_toNat_x]; exact xor1_lt_even hulLt (by omega)
        have hldNeg : (BitVec.setWidth 64 (ulitBv ^^^ 1#32) * 4#64).toNat / 4 < valsL.length := by
          rw [idx32_bv_x _ (by rw [bv_setWidth64_toNat_x]; omega),
            bv_setWidth64_toNat_x, hlL.2.2.1]; omega
        have hstUl : (BitVec.setWidth 64 ulitBv * 4#64).toNat / 4 < valsL.length := by
          rw [idx32_bv_x _ (by rw [bv_setWidth64_toNat_x]; omega),
            bv_setWidth64_toNat_x, hlL.2.2.1]; omega
        have hstTmp0 : (0 * 4#64).toNat / 4 < tmpL.length := by rw [hlL.2.2.2.2.2.2]; decide
        have hmBcpPre : (array (t := i32) (work + 131072#64) valsL ⋆
            array (t := i32) (work + 393216#64) tmpL ⋆
            (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆ array (t := i32) work outL ⋆
              array (t := i32) (work + 65536#64) offsWs ⋆
              array (t := i32) (work + 196608#64) poolL ⋆
              array (t := i32) (work + 262144#64) mrkL ⋆
              array (t := i32) (work + 327680#64) tqL ⋆ R)) ml := by framecalc using hml
        clear hml
        sym =>
          fsteps_nogrp
          · tactic =>
              have h1 := hc
              simp only [getElem_eq_getD_u32_x, bv32_xor1_toNat_x] at h1
              exact hctx.hQ 20#64 outL valsL poolL mrkL tqL tmpL ml hlL (Or.inr rfl) hmlW
                (fun _ => unsat_of_conflicting_vals hvalsL hulLt huEnt h1)
                (fun h => absurd h (by decide))
          · ftactic =>
              rename_i _ vals1 hvals1Eq hvals1L _ _ tmp1 htmp1Eq htmp1L hmBcp1
              have hvals1L16 := hvals1L.trans hlL.2.2.1
              have htmp1L16 := htmp1L.trans hlL.2.2.2.2.2.2
              have htmp1Tk : (tmp1.take 1).map BitVec.toNat = [ulitBv.toNat] := by
                have h0 : (tmpL.set 0 ulitBv).take 1 = [ulitBv] := by
                  cases htw : tmpL with
                  | nil => have := hlL.2.2.2.2.2.2; simp [htw] at this
                  | cons _ _ => simp
                rw [htmp1Eq, show (0 : Nat) / 4 = 0 from rfl]
                change ((tmpL.set 0 ulitBv).take 1).map BitVec.toNat = _; rw [h0]; rfl
              refine wp_call_of_spec _ _ (hctx.hApp (work, work + 393216#64, 1#64, ()) _ _ X
                ⟨outL, tmp1, nv0, F0, Facc,
                  array (t := i32) (work + 131072#64) vals1 ⋆ array (t := i32) cnf cs ⋆
                    array (t := i32) cert certs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
                    array (t := i32) (work + 196608#64) poolL ⋆
                    array (t := i32) (work + 262144#64) mrkL ⋆
                    array (t := i32) (work + 327680#64) tqL ⋆ R,
                  by framecalc using hmBcp1, hlL.1,
                  by rw [htmp1L16]; decide, by rw [htmp1L16]; decide, hdecL, hinvL,
                  by rw [show (1#64).toNat = 1 from rfl, htmp1Tk]; simp [hulLt],
                  by intro α hα; rw [show (1#64).toNat = 1 from rfl, htmp1Tk]
                     exact ⟨ulitBv.toNat, List.mem_singleton_self _, huEnt α hα⟩, ?_⟩)
              intro _ out1 mBcp2 hout1L _ ⟨Facc1, hdec1, hinv1⟩ hmBcp2
              sym => fsteps; tactic =>
                exact hJstep (nXors, cpos + 3#64) mBcp2
                  ⟨out1, vals1, poolL, mrkL, tqL, tmp1, Facc1,
                    ⟨hout1L, hlL.2.1, hvals1L16, hlL.2.2.2.1,
                      hlL.2.2.2.2.1, hlL.2.2.2.2.2.1, htmp1L16⟩,
                    hdec1, hinv1, hvals1Eq ▸ valsSound_set hvalsL huEnt, hpoolL, hmrkLZ,
                    by unfold Vxg2WorkSlices WasmCnfWorkSlices; framecalc using hmBcp2⟩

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
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "vxg2_step_base_xor"
      (Arg.var cnf, Arg.var cert, Arg.var cpos, Arg.var work, Arg.var nXors, ()) fun p =>
      vxg2StDispatchTail p.fst k_jump) ml := by
  have := hctx.hcert32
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
  have hnx1 := bv64_add_x nXors 1#64 (by have := hpoolOk1.1; show nXors.toNat + 1 < 2 ^ 64; omega)
  exact hNext out2 vals2 pool2 tmp2 Facc2 mBase hl2 hdec2 hinv2 hvals2
    (by rw [hnx1]; exact hpoolOk1) hmBase

private theorem vxg2_call_comb_step_wp {Γ : Env}
    {cnf cert cwords work cpos nXors nvBv : BitVec 64}
    {cs certs outL offsWs valsL poolL mrkL tqL tmpL : List (BitVec 32)}
    {nv0 : Nat} {F0 Facc : List (List Nat)} {R : Mem 64 → Prop} {ml : Mem 64}
    {Q : Post [i64]} {X : XPost} {k_jump : Expr Val Cont [i64]}
    (hctx : Vxg2VerifyCtx Γ cnf cert cwords work cs certs offsWs nv0 F0 R Q X)
    (hlL : Vxg2SliceLens outL offsWs valsL poolL mrkL tqL tmpL) (hnvBvNat : nvBv.toNat = nv0)
    (hdecL : Cnf1Decoded outL nv0 Facc) (hinvL : Vxg2StreamInv nv0 F0 Facc)
    (hvalsL : ValsSound F0 (2 * nv0) valsL) (hpoolL : PoolRowsOk F0 nv0 nXors.toNat poolL)
    (hmrkLZ : ∀ v < nv0, mrkL.getD v 0#32 = 0#32) (hrem5 : cpos.toNat + 5 ≤ certs.length)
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
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "vxg2_step_xor_comb"
      (Arg.var cert, Arg.var cpos, Arg.var work, Arg.var nXors, Arg.var nvBv, ()) fun p =>
      vxg2StDispatchTail p.fst k_jump) ml := by
  have := hctx.hcert32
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
  have hnx1 := bv64_add_x nXors 1#64 (by have := hpoolOk1.1; show nXors.toNat + 1 < 2 ^ 64; omega)
  exact hNext out3 vals3 pool3 mrk3 tq3 tmp3 Facc3 mComb hl3 hdec3 hinv3 hvals3
    (by rw [hnx1]; exact hpoolOk1) hmrk3Z hmCombF

private theorem vxg2_call_cert_step_wp {Γ : Env}
    {cnf cert cwords work cpos nXors nvBv : BitVec 64}
    {cs certs outL offsWs valsL poolL mrkL tqL tmpL : List (BitVec 32)}
    {nv0 : Nat} {F0 Facc : List (List Nat)} {R : Mem 64 → Prop} {ml : Mem 64}
    {Q : Post [i64]} {X : XPost} {k_jump : Expr Val Cont [i64]}
    (hctx : Vxg2VerifyCtx Γ cnf cert cwords work cs certs offsWs nv0 F0 R Q X)
    (hlL : Vxg2SliceLens outL offsWs valsL poolL mrkL tqL tmpL) (hnvBvNat : nvBv.toNat = nv0)
    (hdecL : Cnf1Decoded outL nv0 Facc) (hinvL : Vxg2StreamInv nv0 F0 Facc)
    (hvalsL : ValsSound F0 (2 * nv0) valsL) (hpoolL : PoolRowsOk F0 nv0 nXors.toNat poolL)
    (hmrkLZ : ∀ v < nv0, mrkL.getD v 0#32 = 0#32) (hrem4 : cpos.toNat + 4 ≤ certs.length)
    (hcertFit : cpos.toNat + 4 + (certs.getD (cpos.toNat + 1) 0#32).toNat +
      2 * (certs.getD (cpos.toNat + 2) 0#32).toNat ≤ certs.length)
    (hml : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vxg2WorkSlices work outL offsWs valsL poolL mrkL tqL tmpL ⋆ R) ml)
    (hNext : ∀ out4 vals4 mrk4 tq4 tmp4 Facc4 mCert,
      Vxg2SliceLens out4 offsWs vals4 poolL mrk4 tq4 tmp4 →
      Cnf1Decoded out4 nv0 Facc4 → Vxg2StreamInv nv0 F0 Facc4 →
      ValsSound F0 (2 * nv0) vals4 → (∀ v < nv0, mrk4.getD v 0#32 = 0#32) →
      (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        Vxg2WorkSlices work out4 offsWs vals4 poolL mrk4 tq4 tmp4 ⋆ R) mCert →
      wp Γ Q X k_jump mCert) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "vxg2_cert_gauss_clause"
      (Arg.var cert, Arg.var cpos, Arg.var work, Arg.var nXors, Arg.var nvBv, ()) fun p =>
      vxg2StDispatchTail p.fst k_jump) ml := by
  have := hctx.hcert32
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
  exact wp_vxg2_st_dispatch hst012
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
  obtain ⟨hcs4, hnv0Eq, _, htotCs, _, hnClsTkL, hnvBvNat, hnClsBvNat, htotWBvNat⟩ :=
    Common.cnf1_hdr_bvs hlens.2.1 hdec hscan
  have hctx : Vxg2VerifyCtx Γ cnf cert cwords work cs certs offsWs nv0 F0 R Q X :=
    ⟨hCopy, hZero, hBcp, hApp, hBase, hComb, hCert,
     hlens.2.1, hcwords, hcert32, hcs16384, hnv8192, hdec, hscan, hQ⟩
  clear hCopy hZero hBcp hApp hBase hComb hCert hcwords hcert32 hcs16384 hnv8192 hQ
  unfold Func.wp vxg2_verify_and_apply_body
  sym =>
    fsteps_nogrp; ftactic =>
      generalize hnv32 : cs[4 / 4]'(by omega) = nv32 at hnvBvNat ⊢
      generalize hnCls32 : cs[8 / 4]'(by omega) = nCls32 at hnClsBvNat ⊢
      generalize htotW32 : cs[12 / 4]'(by omega) = totW32 at htotWBvNat ⊢
      let nvBv := BitVec.setWidth 64 nv32; let totWBv := BitVec.setWidth 64 totW32
      change nvBv.toNat = nv0 at hnvBvNat
      change totWBv.toNat = (cs.getD 3 0#32).toNat at htotWBvNat
      have hnv32Nat : nv32.toNat = nv0 := by rw [← bv_setWidth64_toNat_x, hnvBvNat]
      have hnCls32Nat : nCls32.toNat = (cs.getD 2 0#32).toNat := by
        rw [← bv_setWidth64_toNat_x, hnClsBvNat]
      clear hnv32 hnCls32 htotW32
      refine wp_call_of_spec _ _ (hctx.hCopy (work, cnf, totWBv, ()) mem _ X
        ⟨outWs, cs, array (t := i32) cert certs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
          array (t := i32) (work + 131072#64) valsWs ⋆ array (t := i32) (work + 196608#64) poolWs ⋆
          array (t := i32) (work + 262144#64) mrkWs ⋆ array (t := i32) (work + 327680#64) tqWs ⋆
          array (t := i32) (work + 393216#64) tmpWs ⋆ R,
          by unfold Vxg2WorkSlices WasmCnfWorkSlices at hm; framecalc using hm,
          by rw [htotWBvNat, hlens.1]; have := hctx.hcs16384; omega,
          by rw [htotWBvNat]; exact htotCs,
          by rw [hlens.1]; decide, by have := hctx.hcs16384; omega, ?_⟩)
      intro out0 m0 hout0L htk0 hdrop0 hm0; clear hm hdrop0
      have hout0L16 : out0.length = 16384 := hout0L.trans hlens.1
      rw [htotWBvNat] at htk0
      have hdec0 := cnf1Decoded_of_copy_x hctx.hdec hout0L16 hctx.hcs16384 htk0
      have hm0w : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
          Vxg2WorkSlices work out0 offsWs valsWs poolWs mrkWs tqWs tmpWs ⋆ R) m0 := by
        unfold Vxg2WorkSlices WasmCnfWorkSlices; framecalc using hm0
      have retInit1 : Q (1#64, ()) m0 :=
        hctx.hQ 1#64 out0 valsWs poolWs mrkWs tqWs tmpWs m0 ⟨hout0L16, hlens.2⟩ (Or.inl rfl)
          hm0w (fun h => absurd h (by decide)) (fun _ => ⟨F0, hdec0, Iff.rfl⟩)
      have hcwords := hctx.hcwords; clear hm0 hout0L htk0
      sym =>
        fsteps_nogrp; ftactic =>
          have hc4 : 4 ≤ certs.length := by
            have h1 : ¬ cwords.toNat < 4 := ‹¬ cwords.toNat < (4 : BitVec 64).toNat›; omega
          clear retInit1
          generalize certs[8 / 4]'(by omega) = nSteps32 at ⊢
          have h2nvNat : (nvBv * 2#64).toNat = 2 * nv0 := by
            rw [bv64_mul2_x nvBv (by rw [hnvBvNat]; have := hctx.hnv8192; omega), hnvBvNat]
          refine wp_call_of_spec _ _ (hctx.hZero (work + 131072#64, nvBv * 2#64, ()) m0 _ X
            ⟨valsWs, array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
              array (t := i32) work out0 ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
              array (t := i32) (work + 196608#64) poolWs ⋆
              array (t := i32) (work + 262144#64) mrkWs ⋆
              array (t := i32) (work + 327680#64) tqWs ⋆
              array (t := i32) (work + 393216#64) tmpWs ⋆ R,
              by unfold Vxg2WorkSlices WasmCnfWorkSlices at hm0w; framecalc using hm0w,
              by rw [h2nvNat, hlens.2.2.1]; have := hctx.hnv8192; omega,
              by rw [hlens.2.2.1]; decide, ?_⟩)
          intro vals0 m1 hvals0L hvals0Z hm1; clear hm0w
          refine wp_call_of_spec _ _ (hctx.hZero (work + 262144#64, nvBv, ()) m1 _ X
            ⟨mrkWs, array (t := i32) (work + 131072#64) vals0 ⋆
              array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
              array (t := i32) work out0 ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
              array (t := i32) (work + 196608#64) poolWs ⋆
              array (t := i32) (work + 327680#64) tqWs ⋆
              array (t := i32) (work + 393216#64) tmpWs ⋆ R,
              by framecalc using hm1,
              by rw [hnvBvNat, hlens.2.2.2.2.1]; have := hctx.hnv8192; omega,
              by rw [hlens.2.2.2.2.1]; decide, ?_⟩)
          intro mrk0 m2 hmrk0L hmrk0Z hm2; clear hm1
          rw [h2nvNat] at hvals0Z; rw [hnvBvNat] at hmrk0Z
          have hlInit : Vxg2SliceLens out0 offsWs vals0 poolWs mrk0 tqWs tmpWs :=
            ⟨hout0L16, hlens.2.1, hvals0L.trans hlens.2.2.1, hlens.2.2.2.1,
              hmrk0L.trans hlens.2.2.2.2.1, hlens.2.2.2.2.2⟩
          have hm2w : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
              Vxg2WorkSlices work out0 offsWs vals0 poolWs mrk0 tqWs tmpWs ⋆ R) m2 := by
            unfold Vxg2WorkSlices WasmCnfWorkSlices; framecalc using hm2
          clear hm2 hvals0L hmrk0L hout0L16
          refine wp_loop_inv (ts := [i64, i64, i64])
            (fun (nXors, _, s, ()) ml =>
              ∃ (outL valsL poolL mrkL tqL tmpL : List (BitVec 32)) (Facc : List (List Nat)),
                Vxg2SliceLens outL offsWs valsL poolL mrkL tqL tmpL ∧ s.toNat ≤ nSteps32.toNat ∧
                Cnf1Decoded outL nv0 Facc ∧ Vxg2StreamInv nv0 F0 Facc ∧
                ValsSound F0 (2 * nv0) valsL ∧ PoolRowsOk F0 nv0 nXors.toNat poolL ∧
                (∀ v < nv0, mrkL.getD v 0#32 = 0#32) ∧
                (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
                  Vxg2WorkSlices work outL offsWs valsL poolL mrkL tqL tmpL ⋆ R) ml)
            (fun (_, _, s, ()) _ => nSteps32.toNat - s.toNat)
            (fun Jloop hJloop => hJloop (0#64, 4#64, 0#64, ()) m2
              ⟨out0, vals0, poolWs, mrk0, tqWs, tmpWs, F0, hlInit, Nat.zero_le _, hdec0,
                vxg2StreamInv_init (scanClausesRel_varsBounded hcs4 hctx.hscan),
                valsSound_zero F0 (2 * nv0) vals0 hvals0Z,
                ⟨by decide, fun _ h => by simp at h⟩, hmrk0Z, hm2w⟩)
            (fun Jloop (nXors, cpos, s, ()) ml hLoopInv _ => ?_)
          clear hm2w hlInit hvals0Z hmrk0Z hdec0 out0 vals0 mrk0
          rcases hLoopInv with ⟨outL, valsL, poolL, mrkL, tqL, tmpL, Facc,
            hlL, hsLe, hdecL, hinvL, hvalsL, hpoolL, hmrkLZ, hml⟩
          have hret1Cur : Q (1#64, ()) ml :=
            hctx.hQ 1#64 outL valsL poolL mrkL tqL tmpL ml hlL (Or.inl rfl) hml
              (fun h => absurd h (by decide))
              (fun _ => ⟨Facc, hdecL, vxg2StreamInv_equisat hinvL⟩)
          dsimp only [Blocks.get]
          have hcwords := hctx.hcwords
          sym =>
            fsteps_nogrp; ftactic =>
              have hsLt : s.toNat < nSteps32.toNat := by
                have h1 : s.toNat < nSteps32.toNat % 2 ^ 64 := ‹_›; omega
              have hs1 : (s + 1 : BitVec 64).toNat = s.toNat + 1 :=
                bv64_add_x s 1 (by show s.toNat + 1 < 2 ^ 64; omega)
              have hcposLt : cpos.toNat < certs.length := by
                have h1 : ¬ cwords.toNat ≤ cpos.toNat := ‹_›; omega
              have hcert32 := hctx.hcert32; have hnv8192 := hctx.hnv8192
              have hidxKind := idx32_bv_x cpos (by omega)
              have hldKind : (cpos * 4#64).toNat / 4 < certs.length := by
                rw [hidxKind]; exact hcposLt
              sym =>
                fsteps_nogrp; ftactic =>
                  generalize certs[(cpos * 4#64).toNat / 4]'hldKind = kindBv at ⊢
                  refine wp_join_state
                    (fun st : Val i64 × Val i64 => (st.1, st.2, ()))
                    (fun (nXors', _) ml' =>
                      ∃ (outN valsN poolN mrkN tqN tmpN : List (BitVec 32))
                        (FaccN : List (List Nat)),
                        Vxg2SliceLens outN offsWs valsN poolN mrkN tqN tmpN ∧
                        Cnf1Decoded outN nv0 FaccN ∧ Vxg2StreamInv nv0 F0 FaccN ∧
                        ValsSound F0 (2 * nv0) valsN ∧ PoolRowsOk F0 nv0 nXors'.toNat poolN ∧
                        (∀ v < nv0, mrkN.getD v 0#32 = 0#32) ∧
                        (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
                          Vxg2WorkSlices work outN offsWs valsN poolN mrkN tqN tmpN ⋆ R) ml')
                    (fun _ ⟨nXors', _⟩ ml' ⟨outN, valsN, poolN, mrkN, tqN, tmpN, FaccN,
                        hlN, hdecN, hinvN, hvalsN, hpoolN, hmrkNZ, hml'⟩ => by
                      simp only [Blocks.get_here]
                      sym =>
                        fsteps
                        · tactic => rw [hs1]; omega
                        · tactic =>
                            exact ⟨outN, valsN, poolN, mrkN, tqN, tmpN, FaccN,
                              hlN, by rw [hs1]; omega, hdecN, hinvN, hvalsN, hpoolN, hmrkNZ, hml'⟩)
                    (fun Jstep hJstep => ?_)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hrem3 : cpos.toNat + 3 ≤ certs.length := by
                          have h1 :=
                            ‹¬ (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 < BitVec.toNat 3›
                          change ¬ (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 < 3 at h1
                          omega
                        have hidx1 : ((cpos + 1#64) * 4#64).toNat / 4 = cpos.toNat + 1 :=
                          idx32_add_bv_x cpos 1#64 (by change cpos.toNat + 1 < 2 ^ 60; omega)
                        have hidx2 : ((cpos + 2#64) * 4#64).toNat / 4 = cpos.toNat + 2 :=
                          idx32_add_bv_x cpos 2#64 (by change cpos.toNat + 2 < 2 ^ 60; omega)
                        have hld1 : ((cpos + 1#64) * 4#64).toNat / 4 < certs.length := by
                          rw [hidx1]; omega
                        have hld2 : ((cpos + 2#64) * 4#64).toNat / 4 < certs.length := by
                          rw [hidx2]; omega
                        have hciLt : (certs[((cpos + 1#64) * 4#64).toNat / 4]'hld1).toNat <
                            (cs.getD 2 0#32).toNat := by
                          have h1 := hc
                          simp only [getElem_eq_getD_u32_x, bv32_toNat_mod64_x,
                            (by omega : (cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                              cpos.toNat + 1), hnCls32Nat] at h1 ⊢
                          rw [hidx1]; omega
                        clear hc
                        generalize certs[((cpos + 1#64) * 4#64).toNat / 4]'hld1 = ci32 at hciLt ⊢
                        generalize certs[((cpos + 2#64) * 4#64).toNat / 4]'hld2 = ulitBv at ⊢
                        refine wp_join_state0
                          (fun (_ : Unit) m' => ml = m' ∧
                            (ulitBv = 0xFFFFFFFF#32 ∨ ulitBv.toNat < 2 * nv0))
                          (fun _ () _ ⟨hmEqB, hulitCase⟩ => ?_) (fun Jul hJul => ?_)
                        rotate_left
                        · sym =>
                            fsteps_nogrp
                            · tactic =>
                                have h1 :=
                                  ‹¬ nv32.toNat % 2 ^ 64 * BitVec.toNat 2 % 2 ^ 64 ≤
                                    ulitBv.toNat % 2 ^ 64›
                                change ¬ nv32.toNat % 2 ^ 64 * 2 % 2 ^ 64 ≤
                                  ulitBv.toNat % 2 ^ 64 at h1
                                rw [bv32_toNat_mod64_x, bv32_toNat_mod64_x, hnv32Nat] at h1
                                exact hJul () ml ⟨rfl, Or.inr (by omega)⟩
                            · tactic => exact hJul () ml ⟨rfl, Or.inl ‹_›⟩
                        · subst hmEqB; simp only [Blocks.get_here]
                          obtain ⟨hciOffs, hldOffs, hcLtCs, hcPlus, hcMem, hcBnd⟩ :=
                            vxg2_bcp_lookup hctx hnClsTkL ci32 hciLt
                          unfold Vxg2WorkSlices WasmCnfWorkSlices at hml
                          sym =>
                            fsteps_nogrp; ftactic =>
                              generalize offsWs[ci32.toNat]'hciOffs = cOff32
                                at hcLtCs hcPlus hcMem hcBnd ⊢
                              exact vxg2_call_bcp_step_wp hctx hlL hdecL hinvL hvalsL hpoolL
                                hmrkLZ hret1Cur hulitCase hcLtCs hcPlus hcMem hcBnd
                                (by unfold Vxg2WorkSlices WasmCnfWorkSlices; framecalc using hml)
                                hJstep
                    · fstep; fsteps_nogrp
                      · ftactic =>
                          obtain ⟨hrem4, hld1, _, hget1, _⟩ :=
                            cpos_step_setup2_x hcwords hcert32 hcposLt 4 (Or.inl rfl) ‹_›
                          sym =>
                            fsteps_nogrp; ftactic =>
                              obtain ⟨hk1, hk6, hneedFit⟩ :=
                                base_branch_bounds_x hcwords hcert32 hrem4 ‹_› ‹_› hc
                              generalize certs[((cpos + 1#64) * 4#64).toNat / 4]'hld1 = k32
                                at hget1 ⊢
                              refine vxg2_call_base_step_wp hctx hlL hnv0Eq hdecL hinvL hvalsL
                                hpoolL hrem4 hk1 hk6 hneedFit hml
                                fun out2 vals2 pool2 tmp2 Facc2 mBase hl2 hdec2 hinv2 hvals2
                                  hpoolOk1 hmBase => ?_
                              sym => fsteps; tactic =>
                                exact hJstep (_, _) mBase ⟨out2, vals2, pool2, mrkL, tqL, tmp2,
                                  Facc2, hl2, hdec2, hinv2, hvals2, hpoolOk1, hmrkLZ, hmBase⟩
                      · fstep; fsteps_nogrp
                        · ftactic =>
                            obtain ⟨hrem5, hld1, hld2, hget1, hget2⟩ :=
                              cpos_step_setup2_x hcwords hcert32 hcposLt 5 (Or.inr rfl) ‹_›
                            sym =>
                              fsteps_nogrp; ftactic =>
                                have hcombFit := comb_branch_bounds_x hcwords hcert32 hrem5 ‹_› hc
                                generalize certs[((cpos + 1#64) * 4#64).toNat / 4]'hld1 = nSrcs32
                                  at hget1 ⊢
                                generalize certs[((cpos + 2#64) * 4#64).toNat / 4]'hld2 = outK32
                                  at hget2 ⊢
                                refine vxg2_call_comb_step_wp hctx hlL hnvBvNat hdecL hinvL hvalsL
                                  hpoolL hmrkLZ hrem5 hcombFit hml
                                  fun out3 vals3 pool3 mrk3 tq3 tmp3 Facc3 mComb hl3 hdec3 hinv3
                                    hvals3 hpoolOk1 hmrk3Z hmCombF => ?_
                                sym => fsteps; tactic =>
                                  exact hJstep (_, _) mComb ⟨out3, vals3, pool3, mrk3, tq3, tmp3,
                                    Facc3, hl3, hdec3, hinv3, hvals3, hpoolOk1, hmrk3Z, hmCombF⟩
                        · ftactic =>
                            obtain ⟨hrem4, hld1, hld2, hget1, hget2⟩ :=
                              cpos_step_setup2_x hcwords hcert32 hcposLt 4 (Or.inl rfl) ‹_›
                            have hcertFit := cert_branch_bounds_x hcwords hcert32 hrem4 ‹_› hc
                            generalize certs[((cpos + 1#64) * 4#64).toNat / 4]'hld1 = nSrcs32
                              at hget1 ⊢
                            generalize certs[((cpos + 2#64) * 4#64).toNat / 4]'hld2 = nRv32
                              at hget2 ⊢
                            refine vxg2_call_cert_step_wp hctx hlL hnvBvNat hdecL hinvL hvalsL
                              hpoolL hmrkLZ hrem4 hcertFit hml
                              fun out4 vals4 mrk4 tq4 tmp4 Facc4 mCert hl4 hdec4 hinv4 hvals4
                                hmrk4Z hmCertF => ?_
                            sym => fsteps; tactic =>
                              exact hJstep (_, _) mCert ⟨out4, vals4, poolL, mrk4, tq4, tmp4,
                                Facc4, hl4, hdec4, hinv4, hvals4, hpoolL, hmrk4Z, hmCertF⟩

/-! ## 3. `vxg2_gauss_bytes` WP Proof & `ModuleOk vxg2HostEnv vxg2HostMod` -/

public theorem vxg2_gauss_bytes_wp (Γ : Env)
    (hScan : Γ.Has "vxg2_scan_clauses" vxg2ScanClausesSpec)
    (hCopy : Γ.Has "vxg2_copy_u32" vxg2CopySpec)
    (hWasm : Γ.Has "vibesat_wasm_vxg2" vxg2WasmExternSpec)
    (hVer : Γ.Has "vxg2_verify_and_apply" vxg2VerifyAndApplySpec) :
    ∀ xs m Q X, vxg2GaussBytesSpec xs m Q X →
      Func.wp Γ vxg2_gauss_bytes_body xs m Q X := by
  rintro xs mem Q X ⟨bs1, bs2, R, hm, hlen1, _, hfit1, _, hfitW, hQ⟩
  refine wasm_cnf_bytes_driver_wp
    (TailAt := fun (ic, crt, cw, ow, ()) e₂ =>
      e₂ = .call (as := [i64, i64, i64, i64]) (bs := [i64]) "vxg2_verify_and_apply"
        (Arg.var ic, Arg.var crt, Arg.var cw, Arg.var ow, ()) fun r => .ret (Arg.var r.fst, ()))
    (fun hxs => by
      subst hxs; unfold vxg2_gauss_bytes_body wasm_cnf_bytes_driver_body
      prove_wasm_cnf_driver_rel; rfl)
    hScan hCopy hWasm hm hlen1 hfit1 hfitW
    (fun m' hm' => hQ 0#64 m' (Or.inl rfl) (fun _ => hm')
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))
    (fun mF inWs out1 inNv inCls hn1M hinBytes hout1L hinDec hout1Dec hmTail =>
      hQ 1#64 mF (Or.inr (Or.inl rfl))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun _ => ⟨hn1M, inWs, out1, inNv, inCls, inCls,
          hinBytes, hout1L, hinDec, hout1Dec, Iff.rfl, hmTail⟩))
    (fun htail ctx => by
      subst htail
      refine wp_call_of_spec _ _ (hVer _ _ _ X
        ⟨ctx.inWs, ctx.certWs, ctx.out1, ctx.offs1, ctx.s2, ctx.s3, ctx.s4, ctx.s5, ctx.s6,
          ctx.inNv, ctx.inCls, ctx.R_tail, ctx.hm4, ctx.hlens2, ctx.hcwords, ctx.hcert32,
          ctx.hinWsLe, ctx.hnv8192, ctx.hinDec, ctx.hscanRel, ?_⟩)
      intro rVer outF valsF poolF mrkF tqF tmpF m5 hlensF hrVer hm5 hunsat20 hequisat1
      rcases hrVer with rfl | rfl
      · obtain ⟨outCls, houtDecF, heqF⟩ := hequisat1 rfl
        exact hQ 1#64 m5 (Or.inr (Or.inl rfl))
          (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          (fun _ => ⟨ctx.hn1M, ctx.inWs, outF, ctx.inNv, ctx.inCls, outCls,
            ctx.hinBytes, hlensF.1, ctx.hinDec, houtDecF, heqF, ctx.finishOut hlensF hm5⟩)
      · exact hQ 20#64 m5 (Or.inr (Or.inr rfl)) (fun h => absurd h (by decide))
          (fun _ => ⟨ctx.hn1M, ctx.inWs, ctx.inNv, ctx.inCls,
            ctx.hinBytes, ctx.hinDec, hunsat20 rfl, ctx.finishFull hlensF hm5⟩)
          (fun h => absurd h (by decide)))

@[expose] public def vxg2HostEnv : Env
  | "vibesat_wasm_vxg2",
      [.bits 64, .bits 64, .bits 32, .bits 32, .bits 32], [.bits 32, .bits 64, .bits 32] =>
      vxg2WasmExternSpec
  | "vxg2_popcnt32", [.bits 32], [.bits 32] => vxg2Popcnt32Spec
  | "vxg2_expected_mask64", [.bits 32, .bits 32], [.bits 64] => vxg2ExpectedMask64Spec
  | "vxg2_copy_u32", [.bits 64, .bits 64, .bits 64], [.bits 64] => vxg2CopySpec
  | "vxg2_zero_u32", [.bits 64, .bits 64], [.bits 64] => vxg2ZeroSpec
  | "vxg2_clear_marks", [.bits 64, .bits 64, .bits 64], [.bits 64] => vxg2ClearMarksSpec
  | "vxg2_append_clause", [.bits 64, .bits 64, .bits 64], [.bits 64] => vxg2AppendClauseSpec
  | "vxg2_scan_clauses", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => vxg2ScanClausesSpec
  | "vxg2_check_bcp_clause", [.bits 64, .bits 64, .bits 32, .bits 64], [.bits 64] =>
      vxg2CheckBcpClauseSpec
  | "vxg2_check_subsumed_slot",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 32, .bits 32], [.bits 64] =>
      vxg2CheckSubsumedSlotSpec
  | "vxg2_step_base_xor", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vxg2StepBaseXorSpec
  | "vxg2_toggle_sources", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vxg2ToggleSourcesSpec
  | "vxg2_step_xor_comb", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vxg2StepXorCombSpec
  | "vxg2_cert_gauss_clause", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vxg2CertGaussClauseSpec
  | "vxg2_verify_and_apply", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vxg2VerifyAndApplySpec
  | "vxg2_gauss_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vxg2GaussBytesSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem vxg2HostMod_acyclic : vxg2HostMod.checkAcyclic = true := by t_kernel_rfl

public theorem vxg2HostMod_ok : ModuleOk vxg2HostEnv vxg2HostMod := by
  have idHas : ∀ {f : Sym} {as bs : List Ty}, Env.Has vxg2HostEnv f (vxg2HostEnv f as bs) :=
    fun _ _ _ _ h => h
  refine Module.moduleOk_of_checkAcyclic vxg2HostMod_acyclic (fun fn hfn => ?_) (fun fn hfn => ?_)
  · simp only [vxg2HostMod, vxg2_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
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
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact vxg2_popcnt32_wp vxg2HostEnv
    · exact vxg2_expected_mask64_wp vxg2HostEnv
    · exact vxg2_copy_u32_wp vxg2HostEnv
    · exact vxg2_zero_u32_wp vxg2HostEnv
    · exact vxg2_clear_marks_wp vxg2HostEnv
    · exact vxg2_append_clause_wp vxg2HostEnv
    · exact vxg2_scan_clauses_wp vxg2HostEnv
    · exact vxg2_check_bcp_clause_wp vxg2HostEnv
    · exact vxg2_check_subsumed_slot_wp vxg2HostEnv
    · exact vxg2_step_base_xor_wp vxg2HostEnv idHas idHas idHas idHas
    · exact vxg2_toggle_sources_wp vxg2HostEnv idHas
    · exact vxg2_step_xor_comb_wp vxg2HostEnv idHas idHas idHas idHas
    · exact vxg2_cert_gauss_clause_wp vxg2HostEnv idHas idHas idHas
    · exact vxg2_verify_and_apply_wp vxg2HostEnv idHas idHas idHas idHas idHas idHas idHas
    · exact vxg2_gauss_bytes_wp vxg2HostEnv idHas idHas idHas idHas

end LeanQbe.T.Examples.Vibesat.Xor
