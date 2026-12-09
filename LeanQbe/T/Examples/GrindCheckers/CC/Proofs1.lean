/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CC.Program
public import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `GrindCheckers.CC.Proofs1`: FrameCalc WP Proofs for CC Primitives

Verifies (`set_option framecalc.check true`, `<= std3`) the 6 core array/UF/unlink functions:
`cc_init_arrays`, `cc_push_use`, `cc_build_uses`, `cc_find`, `cc_merge`, and `cc_sig_unlink`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CC

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC
export Common (idx32_nat idx32_bv idx32_add_bv setWidth64_toNat_32 bv64_add1_toNat)

/-! ## 1. Pure Array & `SoundUFRel` Helpers -/

public theorem cc_arg_val_var {t : Ty} (x : Val t) : Arg.val (.var x) = x := rfl
public theorem cc_arg_val_imm {t : Ty} (c : Val t) : Arg.val (.imm c) = c := rfl

public theorem idx32_mul_add_bv (c : Nat) (n i : BitVec 64) (hc : c < 2 ^ 16)
    (h : c * n.toNat + i.toNat < 2 ^ 60) :
    ((BitVec.ofNat 64 c * n + i) * 4#64).toNat / 4 = c * n.toNat + i.toNat := by
  have hcn : (BitVec.ofNat 64 c * n).toNat = c * n.toNat := by
    rw [BitVec.toNat_mul, toNat_ofNat_lt64 (by omega), Nat.mod_eq_of_lt (by omega)]
  have h1 := idx32_add_bv (BitVec.ofNat 64 c * n) i (by rw [hcn]; exact h)
  rwa [hcn] at h1

public theorem bv64_step_le {x n : BitVec 64} (hlt : x.toNat < n.toNat) (hn : n.toNat < 2 ^ 60) :
    (x + 1#64).toNat ≤ n.toNat := by
  change (x + 1).toNat ≤ n.toNat; rw [bv64_add1_toNat x (by omega)]; exact hlt

public theorem bv64_step_sub_lt {x n : BitVec 64} (hlt : x.toNat < n.toNat)
    (hn : n.toNat < 2 ^ 60) : n.toNat - (x + 1#64).toNat < n.toNat - x.toNat := by
  change n.toNat - (x + 1).toNat < n.toNat - x.toNat; rw [bv64_add1_toNat x (by omega)]; omega

public theorem bv64_setWidth32_toNat (x : BitVec 64) (hx : x.toNat < 2 ^ 32) :
    (BitVec.setWidth 32 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]

public theorem getD0_set_self (ws : List (BitVec 32)) (k : Nat) (v : BitVec 32)
    (hk : k < ws.length) : (ws.set k v).getD k 0#32 = v :=
  getD_set_self ws k v 0#32 hk

public theorem getD0_set_ne (ws : List (BitVec 32)) (k j : Nat) (v : BitVec 32) (hne : j ≠ k) :
    (ws.set k v).getD j 0#32 = ws.getD j 0#32 :=
  getD_set_ne ws k j v 0#32 hne

public theorem getD0_eq_getElem (ws : List (BitVec 32)) (k : Nat) (hk : k < ws.length) :
    ws.getD k 0#32 = ws[k] :=
  getD_eq_getElem ws k 0#32 hk

public theorem soundUF_set_bv {R : Nat → Nat → Prop} (_hR : EquivRel R) {n : Nat}
    {ws : List (BitVec 32)} (huf : SoundUFRel R n ws) {idx : Nat} {val : BitVec 32}
    (hidx : idx < n) (hval : val.toNat < n) (hrel : R idx val.toNat) :
    SoundUFRel R n (ws.set idx val) := by
  refine ⟨by simp [huf.1], fun i hi => ?_⟩
  by_cases heq : i = idx
  · subst heq
    rw [getD0_set_self _ _ _ (by have := huf.1; omega)]
    exact ⟨hval, hrel⟩
  · rw [getD0_set_ne _ _ _ _ heq]
    exact huf.2 i hi

public theorem soundUF_set_ge {R : Nat → Nat → Prop} {n : Nat}
    {ws : List (BitVec 32)} (huf : SoundUFRel R n ws) {idx : Nat} {val : BitVec 32}
    (hidx : n ≤ idx) : SoundUFRel R n (ws.set idx val) := by
  refine ⟨by simp [huf.1], fun i hi => ?_⟩
  rw [getD0_set_ne _ _ _ _ (by omega)]
  exact huf.2 i hi

/-! ## 2. WP Proofs (Primitives & Unlink) -/

/-- `cc_init_arrays` satisfies `initArraysSpec`. -/
public theorem cc_init_arrays_wp (Γ : Env) :
    ∀ xs m Q X, initArraysSpec xs m Q X → Func.wp Γ cc_init_arrays_body xs m Q X := by
  rintro ⟨work, n, cap, ⟨⟩⟩ mem Q X ⟨ws, F, hm, hn1, hcap1, hfit, hwlt, hQ⟩
  unfold Func.wp cc_init_arrays_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml => ∃ ws' : List (BitVec 32),
          ws'.length = ws.length ∧ i.toNat ≤ n.toNat ∧
          (∀ k < i.toNat, ws'.getD k 0#32 = BitVec.ofNat 32 k) ∧
          (array (t := i32) work ws' ⋆ F) ml)
        (fun (i, ()) _ => n.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨ws, rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩
      · rcases hi with ⟨ws', hwl, hile, hinit, hml⟩
        have hn60 : n.toNat < 2 ^ 60 := by omega
        clear hm
        sym =>
          fsteps
          · tactic => exact bv64_step_sub_lt ‹i.toNat < n.toNat› hn60
          · tactic =>
              rename_i pk4 hpkeq4 _ _ _ pk3 hpkeq3 _ _ _ pk2 hpkeq2 _ _ _ pk1 hpkeq1 _ _
                _ pk0 hpkeq0 _ _
              have hlt : i.toNat < n.toNat := ‹i.toNat < n.toNat›
              have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
              have hi60 : i.toNat < 2 ^ 60 := Nat.lt_trans hlt hn60
              have h0 : (i * 4#64).toNat / 4 = i.toNat := idx32_bv i hi60
              have h1 : ((n + i) * 4#64).toNat / 4 = n.toNat + i.toNat :=
                idx32_add_bv n i (by omega)
              have h2 : ((2#64 * n + i) * 4#64).toNat / 4 = 2 * n.toNat + i.toNat :=
                idx32_mul_add_bv 2 n i (by decide) (by omega)
              have h3 : ((4#64 * n + i) * 4#64).toNat / 4 = 4 * n.toNat + i.toNat :=
                idx32_mul_add_bv 4 n i (by decide) (by omega)
              have h4 : ((5#64 * n + i) * 4#64).toNat / 4 = 5 * n.toNat + i.toNat :=
                idx32_mul_add_bv 5 n i (by decide) (by omega)
              refine ⟨pk0, by simp [hpkeq0, hpkeq1, hpkeq2, hpkeq3, hpkeq4, hwl],
                hi1 ▸ hlt, ?_, by framecalc⟩
              intro k hk
              rw [hi1] at hk
              rw [hpkeq0, h4, getD0_set_ne _ _ _ _ (by omega),
                hpkeq1, h3, getD0_set_ne _ _ _ _ (by omega),
                hpkeq2, h2, getD0_set_ne _ _ _ _ (by omega),
                hpkeq3, h1, getD0_set_ne _ _ _ _ (by omega), hpkeq4, h0]
              by_cases hki : k = i.toNat
              · subst hki
                rw [getD0_set_self _ _ _ (by omega)]
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
              · rw [getD0_set_ne _ _ _ _ hki]; exact hinit k (by omega)
          · ftactic =>
              have hiEq : i.toNat = n.toNat := Nat.le_antisymm hile (Nat.le_of_not_lt hc)
              have hinitN : ∀ k < n.toNat, ws'.getD k 0#32 = BitVec.ofNat 32 k := hiEq ▸ hinit
              have hcap60 : cap.toNat < 2 ^ 60 := by omega
              clear hc hile hinit hiEq i ih J
              refine wp_loop_inv (ts := [i64])
                (fun (j, ()) ml2 => ∃ ws2 : List (BitVec 32),
                  ws2.length = ws.length ∧ j.toNat ≤ cap.toNat ∧
                  (∀ k < n.toNat, ws2.getD k 0#32 = BitVec.ofNat 32 k) ∧
                  (array (t := i32) work ws2 ⋆ F) ml2)
                (fun (j, ()) _ => cap.toNat - j.toNat)
                (fun J2 hJ2 => ?_) (fun J2 (j, ()) ml2 hj ih2 => ?_)
              · sym =>
                  fsteps
                  tactic => exact ⟨ws', hwl, Nat.zero_le _, hinitN, hml⟩
              · rcases hj with ⟨ws2, hwl2, hjle, hinit2, hml2⟩
                clear hml hinitN hwl
                sym =>
                  fsteps
                  · tactic => exact bv64_step_sub_lt hc hcap60
                  · tactic =>
                      rename_i _ pk hpkeq _ _
                      have hjEq : ((10#64 * n + j) * 4#64).toNat / 4 =
                          10 * n.toNat + j.toNat := idx32_mul_add_bv 10 n j (by decide) (by omega)
                      refine ⟨pk, by simp [hpkeq, hwl2], bv64_step_le hc hcap60, ?_, by framecalc⟩
                      intro k hk
                      rw [hpkeq, hjEq, getD0_set_ne _ _ _ _ (by omega)]
                      exact hinit2 k hk
                  · tactic => exact hQ ws2 ml2 hwl2 hinit2 hml2

/-- `cc_push_use` satisfies `pushUseSpec`. -/
public theorem cc_push_use_wp (Γ : Env) :
    ∀ xs m Q X, pushUseSpec xs m Q X → Func.wp Γ cc_push_use_body xs m Q X := by
  rintro ⟨work, n, child, pnode, edgeCnt, ⟨⟩⟩ mem Q X ⟨ws, F, hm, hwlen, hwlt, hec, hQ⟩
  unfold Func.wp cc_push_use_body
  sym =>
    fsteps
    · tactic =>
        rename_i pk2 hpkeq2 _ _ _ pk1 hpkeq1 _ _ _ pk0 hpkeq0 _ _
        have h2lt : child.toNat < n.toNat := by omega
        have h6 := idx32_mul_add_bv 6 n edgeCnt (by decide) (by omega)
        have h8 := idx32_mul_add_bv 8 n edgeCnt (by decide) (by omega)
        have h2 := idx32_mul_add_bv 2 n child (by decide) (by omega)
        have hec1 : (edgeCnt + 1#64).toNat ≤ 2 * n.toNat := by
          have hlt : edgeCnt.toNat < 2 * n.toNat := by
            have h2n : (BitVec.toNat (2 : BitVec 64) * n.toNat) % 2 ^ 64 = 2 * n.toNat := by
              rw [show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
            have := ‹edgeCnt.toNat < BitVec.toNat (2 : BitVec 64) * n.toNat % 2 ^ 64›
            rwa [h2n] at this
          change (edgeCnt + 1).toNat ≤ 2 * n.toNat; rw [bv64_add1_toNat edgeCnt (by omega)]; omega
        refine hQ (edgeCnt + 1#64) pk0 _ (by simp [hpkeq0, hpkeq1, hpkeq2]) hec1 ?_ (by framecalc)
        intro k hk
        rw [hpkeq0, h2, getD0_set_ne _ _ _ _ (by omega),
          hpkeq1, h8, getD0_set_ne _ _ _ _ (by omega),
          hpkeq2, h6, getD0_set_ne _ _ _ _ (by omega)]
    · tactic => exact hQ edgeCnt ws mem rfl hec (fun _ _ => rfl) hm
    · tactic => exact hQ edgeCnt ws mem rfl hec (fun _ _ => rfl) hm

/-- `cc_build_uses` satisfies `buildUsesSpec`. -/
public theorem cc_build_uses_wp (Γ : Env)
    (hPush : ∀ args m Q X,
      pushUseSpec args m Q X → Γ "cc_push_use" [i64, i64, i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, buildUsesSpec xs m Q X → Func.wp Γ cc_build_uses_body xs m Q X := by
  rintro ⟨prob, work, n, ⟨⟩⟩ mem Q X ⟨ps, ws, F, hm, hpslen, hpslt, hwslen, hwslt, hQ⟩
  have hn60 : n.toNat < 2 ^ 60 := by omega
  unfold Func.wp cc_build_uses_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (edgeCnt, i, ()) ml => ∃ ws' : List (BitVec 32),
          ws'.length = ws.length ∧ i.toNat ≤ n.toNat ∧ edgeCnt.toNat ≤ 2 * n.toNat ∧
          (∀ k < n.toNat, ws'.getD k 0#32 = ws.getD k 0#32) ∧
          (array (t := i32) prob ps ⋆ array (t := i32) work ws' ⋆ F) ml)
        (fun (_, i, ()) _ => n.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (edgeCnt, i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨ws, rfl, Nat.zero_le _, Nat.zero_le _, fun _ _ => rfl, hm⟩
      · rcases hi with ⟨ws', hwl, hile, hec, hpres, hml⟩
        clear hm
        sym =>
          fsteps
          · ftactic =>
              have hiLt : i.toNat < n.toNat := ‹i.toNat < n.toNat›
              apply wp_call_of_spec
              dsimp only [vals, Tup.map]; simp only [cc_arg_val_var]
              apply hPush
              refine ⟨ws', array (t := i32) prob ps ⋆ F, by framecalc using hml,
                hwl ▸ hwslen, hwl ▸ hwslt, hec, fun ec1 ws1 m1 hwl1 hec1 hpr1 hm1 => ?_⟩
              have hpres1 : ∀ k < n.toNat, ws1.getD k 0#32 = ws.getD k 0#32 :=
                fun k hk => (hpr1 k hk).trans (hpres k hk)
              have hwl1' := hwl1.trans hwl
              clear hml hpres hpr1 hwl1 hec
              sym =>
                fsteps
                · ftactic =>
                    apply wp_call_of_spec
                    dsimp only [vals, Tup.map]; simp only [cc_arg_val_var]
                    apply hPush
                    refine ⟨ws1, array (t := i32) prob ps ⋆ F, by framecalc using hm1,
                      hwl1' ▸ hwslen, hwl1' ▸ hwslt, hec1, fun ec2 ws2 m2 hwl2 hec2 hpr2 hm2 => ?_⟩
                    clear hm1 hec1
                    sym =>
                      fsteps
                      · tactic => exact bv64_step_sub_lt hiLt hn60
                      · tactic =>
                          exact ⟨ws2, hwl2.trans hwl1', bv64_step_le hiLt hn60, hec2,
                            fun k hk => (hpr2 k hk).trans (hpres1 k hk), by framecalc using hm2⟩
                · tactic => exact bv64_step_sub_lt hiLt hn60
                · tactic =>
                    exact ⟨ws1, hwl1', bv64_step_le hiLt hn60, hec1, hpres1, by framecalc using hm1⟩
                · tactic => exact bv64_step_sub_lt hiLt hn60
                · tactic =>
                    exact ⟨ws1, hwl1', bv64_step_le hiLt hn60, hec1, hpres1, by framecalc using hm1⟩
          · tactic => exact bv64_step_sub_lt ‹i.toNat < n.toNat› hn60
          · tactic => exact ⟨ws', hwl, bv64_step_le ‹i.toNat < n.toNat› hn60, hec, hpres, hml⟩
          · tactic => exact hQ ws' ml hwl hpres hml

/-- `cc_find` satisfies `findSpec`. -/
public theorem cc_find_wp (Γ : Env) :
    ∀ xs m Q X, findSpec xs m Q X → Func.wp Γ cc_find_body xs m Q X := by
  rintro ⟨parent, x, n, ⟨⟩⟩ mem Q X ⟨ws, R, F, hm, hR, hnle, hwslt, hxlt, huf, hQ⟩
  have hn60 : n.toNat < 2 ^ 60 := Nat.lt_of_le_of_lt hnle hwslt
  unfold Func.wp cc_find_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (cur, steps, ()) ml => ∃ ws' : List (BitVec 32),
          ws'.length = ws.length ∧
          (∀ k, n.toNat ≤ k → ws'.getD k 0#32 = ws.getD k 0#32) ∧
          cur.toNat < n.toNat ∧ steps.toNat ≤ n.toNat ∧
          R x.toNat cur.toNat ∧
          SoundUFRel R n.toNat ws' ∧
          (array (t := i32) parent ws' ⋆ F) ml)
        (fun (_, steps, ()) _ => n.toNat - steps.toNat)
        (fun J hJ => ?_) (fun J (cur, steps, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨ws, rfl, fun _ _ => rfl, hxlt, Nat.zero_le _, hR.1 _, huf, hm⟩
      · rcases hi with ⟨ws', hwl, hpres, hcur, hst, hRx, huf', hml⟩
        have hcur60 : cur.toNat < 2 ^ 60 := Nat.lt_trans hcur hn60
        have hp_prop := huf'.2 cur.toNat hcur
        have hp_lt : (ws'.getD cur.toNat 0#32).toNat < n.toNat := hp_prop.1
        have hp60 : (ws'.getD cur.toNat 0#32).toNat < 2 ^ 60 := Nat.lt_trans hp_lt hn60
        have hidx : (cur * 4#64).toNat / 4 = cur.toNat := idx32_bv cur hcur60
        have hp_w : ws'[(cur * 4#64).toNat / 4]'(by rw [hidx]; omega) =
            ws'.getD cur.toNat 0#32 := by
          simp only [hidx]; exact (getD0_eq_getElem ws' cur.toNat (by omega)).symm
        clear hm
        sym =>
          fsteps
          · tactic => exact hQ cur ws' ml hwl hpres hcur hRx huf' hml
          · tactic =>
              have hgp_prop := huf'.2 (ws'.getD cur.toNat 0#32).toNat hp_lt
              have hidxp : BitVec.toNat (ws'[(cur * 4#64).toNat / 4]'(by rw [hidx]; omega)) =
                  (ws'.getD cur.toNat 0#32).toNat := by rw [hp_w]
              have helem :
                  ws'[BitVec.toNat (ws'[(cur * 4#64).toNat / 4]'(by rw [hidx]; omega))]'(by
                    rw [hidxp]; omega) =
                  ws'.getD (ws'.getD cur.toNat 0#32).toNat 0#32 := by
                rw [← getD0_eq_getElem ws' _ (by rw [hidxp]; omega), hidxp]
              have hgp_lt : (BitVec.setWidth 64
                  (ws'[BitVec.toNat (ws'[(cur * 4#64).toNat / 4]'(by rw [hidx]; omega))]'(by
                    rw [hidxp]; omega))).toNat < n.toNat := by
                rw [helem, setWidth64_toNat_32]; exact hgp_prop.1
              simp only [idx32_nat cur.toNat hcur60] at hc
              rw [Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))] at hc
              rw [setWidth64_toNat_32] at hgp_lt; simp only [hidx] at hgp_lt
              exact absurd hgp_lt (Nat.not_lt_of_ge hc)
          · tactic => exact bv64_step_sub_lt ‹steps.toNat < n.toNat› hn60
          · tactic =>
              rename_i pk hpkeq _ _
              have hstLt : steps.toNat < n.toNat := ‹steps.toNat < n.toNat›
              have hgp_prop := huf'.2 (ws'.getD cur.toNat 0#32).toNat hp_lt
              let gp := ws'.getD (ws'.getD cur.toNat 0#32).toNat 0#32
              have hp_cur : ws'[cur.toNat]'(by omega) = ws'.getD cur.toNat 0#32 :=
                (getD0_eq_getElem ws' cur.toNat (by omega)).symm
              have hgp_eq : ws'[(ws'.getD cur.toNat 0#32).toNat]'(by omega) = gp :=
                (getD0_eq_getElem ws' (ws'.getD cur.toNat 0#32).toNat (by omega)).symm
              have h32_gp : BitVec.setWidth 32 (BitVec.setWidth 64 gp) = gp := by
                apply BitVec.eq_of_toNat_eq; simp
              have hpkeq' : pk = ws'.set cur.toNat gp := by
                rw [hpkeq]; simp only [hidx, hp_cur, hgp_eq, h32_gp]
              have hRcur_gp : R cur.toNat gp.toNat := hR.2.2 _ _ _ hp_prop.2 hgp_prop.2
              have hR_x_gp : R x.toNat gp.toNat := hR.2.2 _ _ _ hRx hRcur_gp
              refine ⟨pk, by simp [hpkeq', hwl], ?_, ?_, bv64_step_le hstLt hn60, ?_, ?_,
                by framecalc⟩
              · intro k hk; rw [hpkeq', getD0_set_ne _ _ _ _ (by omega)]; exact hpres k hk
              · rw [setWidth64_toNat_32]; simp only [hidx, hp_cur, hgp_eq]; exact hgp_prop.1
              · rw [setWidth64_toNat_32]; simp only [hidx, hp_cur, hgp_eq]; exact hR_x_gp
              · rw [hpkeq']; exact soundUF_set_bv hR huf' hcur hgp_prop.1 hRcur_gp
          · tactic => exact hQ cur ws' ml hwl hpres hcur hRx huf' hml

/-- `cc_merge` satisfies `mergeSpec`. -/
public theorem cc_merge_wp (Γ : Env)
    (hFind : ∀ args m Q X, findSpec args m Q X → Γ "cc_find" [i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, mergeSpec xs m Q X → Func.wp Γ cc_merge_body xs m Q X := by
  rintro ⟨work, n, u, v, wlTail, ⟨⟩⟩ mem Q X
    ⟨ws, R, F, hm, hR, hn1, hn32, hw4, hwlt, hu, hv, hwl, hRuv, huf, hQ⟩
  unfold Func.wp cc_merge_body
  apply wp_call_of_spec; dsimp only [vals, Tup.map]; simp only [cc_arg_val_var]
  apply hFind
  refine ⟨ws, R, F, hm, hR, by omega, hwlt, hu, huf,
    fun ru ws1 m1 hwl1 _ hru hRru huf1 hm1 => ?_⟩
  apply wp_call_of_spec; dsimp only [vals, Tup.map]; simp only [cc_arg_val_var]
  apply hFind
  refine ⟨ws1, R, F, hm1, hR, by omega, hwl1 ▸ hwlt, hv, huf1,
    fun rv ws2 m2 hwl2 _ hrv hRrv huf2 hm2 => ?_⟩
  have hRru_rv : R ru.toNat rv.toNat :=
    hR.2.2 _ _ _ (hR.2.1 _ _ hRru) (hR.2.2 _ _ _ hRuv hRrv)
  have hRrv_ru : R rv.toNat ru.toNat := hR.2.1 _ _ hRru_rv
  have hwl12 : ws2.length = ws.length := hwl2.trans hwl1
  have hn60 : n.toNat < 2 ^ 60 := by omega
  have hMerge2 : ∀ (ch pr : BitVec 64) (szVal : BitVec 32) (hch : ch.toNat < n.toNat)
      (hpr : pr.toNat < n.toNat) (hRcp : R ch.toNat pr.toNat),
      SoundUFRel R n.toNat
        ((ws2.set ((ch * 4#64).toNat / 4) (BitVec.setWidth 32 pr)).set
          (((n + pr) * 4#64).toNat / 4) szVal) := by
    intro ch pr szVal hch hpr hRcp
    have hidx := idx32_bv ch (Nat.lt_trans hch hn60)
    have hnp := idx32_add_bv n pr (by omega)
    apply soundUF_set_ge _ (by rw [hnp]; exact Nat.le_add_right _ _)
    rw [hidx]
    exact soundUF_set_bv hR huf2 hch (bv64_setWidth32_toNat pr (Nat.lt_trans hpr hn32) ▸ hpr)
      (bv64_setWidth32_toNat pr (Nat.lt_trans hpr hn32) ▸ hRcp)
  have hMerge3 : ∀ (ch pr : BitVec 64) (szVal wlVal : BitVec 32) (hch : ch.toNat < n.toNat)
      (hpr : pr.toNat < n.toNat) (hRcp : R ch.toNat pr.toNat),
      SoundUFRel R n.toNat
        (((ws2.set ((ch * 4#64).toNat / 4) (BitVec.setWidth 32 pr)).set
          (((n + pr) * 4#64).toNat / 4) szVal).set (((3#64 * n + wlTail) * 4#64).toNat / 4)
            wlVal) := by
    intro ch pr szVal wlVal hch hpr hRcp
    have h3w := idx32_mul_add_bv 3 n wlTail (by decide) (by omega)
    exact soundUF_set_ge (hMerge2 ch pr szVal hch hpr hRcp) (by rw [h3w]; omega)
  clear hm hm1 huf huf1 hRru hRrv hRuv hu hv hwl1 hwl2
  sym =>
    fsteps
    · tactic => exact hQ wlTail ws2 m2 hwl12 hwl huf2 hm2
    · tactic =>
        rename_i pk2 hpkeq2 _ _ _ pk1 hpkeq1 _ _ _ pk0 hpkeq0 _ _
        refine hQ (wlTail + 1#64) pk0 _ (by simp [hpkeq0, hpkeq1, hpkeq2, hwl12])
          (bv64_step_le ‹wlTail.toNat < n.toNat› hn60) ?_ (by framecalc)
        rw [hpkeq0, hpkeq1, hpkeq2]; exact hMerge3 rv ru _ _ hrv hru hRrv_ru
    · tactic =>
        rename_i pk1 hpkeq1 _ _ _ pk0 hpkeq0 _ _
        refine hQ wlTail pk0 _ (by simp [hpkeq0, hpkeq1, hwl12]) hwl ?_ (by framecalc)
        rw [hpkeq0, hpkeq1]; exact hMerge2 rv ru _ hrv hru hRrv_ru
    · tactic =>
        rename_i pk2 hpkeq2 _ _ _ pk1 hpkeq1 _ _ _ pk0 hpkeq0 _ _
        refine hQ (wlTail + 1#64) pk0 _ (by simp [hpkeq0, hpkeq1, hpkeq2, hwl12])
          (bv64_step_le ‹wlTail.toNat < n.toNat› hn60) ?_ (by framecalc)
        rw [hpkeq0, hpkeq1, hpkeq2]; exact hMerge3 ru rv _ _ hru hrv hRru_rv
    · tactic =>
        rename_i pk1 hpkeq1 _ _ _ pk0 hpkeq0 _ _
        refine hQ wlTail pk0 _ (by simp [hpkeq0, hpkeq1, hwl12]) hwl ?_ (by framecalc)
        rw [hpkeq0, hpkeq1]; exact hMerge2 ru rv _ hru hrv hRru_rv

/-- `cc_sig_unlink` satisfies `sigUnlinkSpec`. -/
public theorem cc_sig_unlink_wp (Γ : Env) :
    ∀ xs m Q X, sigUnlinkSpec xs m Q X → Func.wp Γ cc_sig_unlink_body xs m Q X := by
  rintro ⟨work, n, cap, u, ⟨⟩⟩ mem Q X ⟨ws, F, hm, hn1, hcap1, hfit, hwlt, hu, hQ⟩
  have hn60 : n.toNat < 2 ^ 60 := by omega
  have h4u := idx32_mul_add_bv 4 n u (by decide) (by omega)
  have h5u := idx32_mul_add_bv 5 n u (by decide) (by omega)
  unfold Func.wp cc_sig_unlink_body
  sym =>
    fsteps_nogrp
    · tactic => exact hQ ws mem rfl (fun _ _ => rfl) hm
    · tactic =>
        rename_i pk2 hpkeq2 _ _ _ pk1 hpkeq1 _ _ _ pk0 hpkeq0 _ _
        let bVal := BitVec.setWidth 64
          (ws[((4#64 * n + u) * 4#64).toNat / 4]'(by rw [h4u]; omega))
        have hbLt : bVal.toNat < cap.toNat := by
          have hb := ‹¬ cap.toNat ≤ (ws[(4 % 2 ^ 64 * n.toNat + u.toNat) % 2 ^ 64 *
            (4 % 2 ^ 64) % 2 ^ 64 / 4]'_).toNat % 2 ^ 64›
          have h4n : (4 % 2 ^ 64 * n.toNat + u.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
              4 * n.toNat + u.toNat := by omega
          have heq : ws[((4#64 * n + u) * 4#64).toNat / 4]'(by rw [h4u]; omega) =
              ws[(4 % 2 ^ 64 * n.toNat + u.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                rw [h4n]; omega) := by congr 1; rw [h4u, h4n]
          dsimp only [bVal]; rw [setWidth64_toNat_32, heq]
          rw [Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))] at hb
          exact Nat.lt_of_not_le hb
        have h10b := idx32_mul_add_bv 10 n bVal (by decide) (by omega)
        refine hQ pk0 _ (by simp [hpkeq0, hpkeq1, hpkeq2]) ?_ (by framecalc)
        intro k hk
        rw [hpkeq0, h5u, getD0_set_ne _ _ _ _ (by omega),
          hpkeq1, h10b, getD0_set_ne _ _ _ _ (by omega),
          hpkeq2, h4u, getD0_set_ne _ _ _ _ (by omega)]
    · ftactic =>
        rename_i m0 pk0 hpkeq0 _ _
        have hpk0Pres : ∀ k < n.toNat, pk0.getD k 0#32 = ws.getD k 0#32 := by
          intro k hk; rw [hpkeq0, h4u, getD0_set_ne _ _ _ _ (by omega)]
        have hml0 : (array (t := i32) work pk0 ⋆ F) m0 := by framecalc
        have hpk0L : pk0.length = ws.length := by simp [hpkeq0]
        clear hm hpkeq0
        refine wp_loop_inv (ts := [i64, i64])
          (fun (cur, steps, ()) ml => ∃ ws' : List (BitVec 32),
            ws'.length = ws.length ∧ steps.toNat ≤ n.toNat ∧
            (∀ k < n.toNat, ws'.getD k 0#32 = ws.getD k 0#32) ∧
            (array (t := i32) work ws' ⋆ F) ml)
          (fun (_, steps, ()) _ => n.toNat - steps.toNat)
          (fun J hJ => ?_) (fun J (cur, steps, ()) ml hi ih => ?_)
        · exact hJ _ _ ⟨pk0, hpk0L, Nat.zero_le _, hpk0Pres, hml0⟩
        · rcases hi with ⟨ws', hwl, hst, hpres, hml⟩
          clear hml0 hpk0Pres hpk0L
          apply wp_join_group (ts := [])
            (fun _ m' => ∃ ws1 : List (BitVec 32), ws1.length = ws.length ∧
              (∀ k < n.toNat, ws1.getD k 0#32 = ws.getD k 0#32) ∧
              (array (t := i32) work ws1 ⋆ F) m')
          · intro _ _ m1 hm1
            rcases hm1 with ⟨ws1, hwl1, hpres1, hm1'⟩
            clear hml hpres hwl
            sym =>
              fsteps
              tactic =>
                rename_i pk1 hpkeq1 _ _
                refine hQ pk1 _ (by simp [hpkeq1, hwl1]) ?_ (by framecalc)
                intro k hk; rw [hpkeq1, h5u, getD0_set_ne _ _ _ _ (by omega)]; exact hpres1 k hk
          · intro J1 hJ1
            sym =>
              fsteps
              · tactic =>
                  rename_i pk1 hpkeq1 _ _ _ pk0' hpkeq0' _ _
                  have h5c := idx32_mul_add_bv 5 n cur (by decide) (by omega)
                  refine hQ pk0' _ (by simp [hpkeq0', hpkeq1, hwl]) ?_ (by framecalc)
                  intro k hk
                  rw [hpkeq0', h5u, getD0_set_ne _ _ _ _ (by omega),
                    hpkeq1, h5c, getD0_set_ne _ _ _ _ (by omega)]
                  exact hpres k hk
              · tactic => exact bv64_step_sub_lt ‹steps.toNat < n.toNat› hn60
              · tactic =>
                  exact ⟨ws', hwl, bv64_step_le ‹steps.toNat < n.toNat› hn60, hpres, hml⟩
              · tactic => exact ⟨ws', hwl, hpres, hml⟩
              · tactic => exact ⟨ws', hwl, hpres, hml⟩

end LeanQbe.T.Examples.GrindCheckers.CC
