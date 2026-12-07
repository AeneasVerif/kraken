/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CC.Program
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.CC.Proofs1`: FrameCalc WP Proofs for CC Primitives

Verifies (`set_option framecalc.check true`, `<= std3`) the 6 core array/UF/unlink functions:
`cc_init_arrays`, `cc_push_use`, `cc_build_uses`, `cc_find`, `cc_merge`, and `cc_sig_unlink`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CC

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-! ## 1. Pure Array & `SoundUFRel` Helpers -/

public theorem idx32_nat (i : Nat) (h : i < 2 ^ 60) :
    i * (4 % 2 ^ 64) % 2 ^ 64 / 4 = i := by
  omega

public theorem idx32_bv (i : BitVec 64) (h : i.toNat < 2 ^ 60) :
    (i * 4#64).toNat / 4 = i.toNat := by
  bv_omega

public theorem getD0_set_self (ws : List (BitVec 32)) (k : Nat) (v : BitVec 32)
    (hk : k < ws.length) :
    (ws.set k v).getD k 0#32 = v := by
  simp [List.getD_eq_getElem?_getD, hk]

public theorem getD0_set_ne (ws : List (BitVec 32)) (k j : Nat) (v : BitVec 32) (hne : j ≠ k) :
    (ws.set k v).getD j 0#32 = ws.getD j 0#32 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

public theorem getD0_eq_getElem (ws : List (BitVec 32)) (k : Nat) (hk : k < ws.length) :
    ws.getD k 0#32 = ws[k] := by
  simp [List.getD_eq_getElem?_getD, hk]

public theorem setWidth64_toNat_32 (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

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
        sym =>
          fsteps
          · tactic => bv_omega
          · tactic =>
              rename_i hlt _ pk4 hpkeq4 _ _ _ pk3 hpkeq3 _ _ _ pk2 hpkeq2 _ _ _ pk1 hpkeq1 _ _
                _ pk0 hpkeq0 _ _
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              have hi60 : i.toNat < 2 ^ 60 := by omega
              have h0 : (i * 4#64).toNat / 4 = i.toNat := idx32_bv i hi60
              have h1 : ((n + i) * 4#64).toNat / 4 = n.toNat + i.toNat := by bv_omega
              have h2 : ((2#64 * n + i) * 4#64).toNat / 4 = 2 * n.toNat + i.toNat := by bv_omega
              have h3 : ((4#64 * n + i) * 4#64).toNat / 4 = 4 * n.toNat + i.toNat := by bv_omega
              have h4 : ((5#64 * n + i) * 4#64).toNat / 4 = 5 * n.toNat + i.toNat := by bv_omega
              refine ⟨pk0, by simp [hpkeq0, hpkeq1, hpkeq2, hpkeq3, hpkeq4, hwl], by omega, ?_,
                by framecalc⟩
              intro k hk
              rw [hi1] at hk
              rw [hpkeq0, h4, getD0_set_ne _ _ _ _ (by omega),
                hpkeq1, h3, getD0_set_ne _ _ _ _ (by omega),
                hpkeq2, h2, getD0_set_ne _ _ _ _ (by omega),
                hpkeq3, h1, getD0_set_ne _ _ _ _ (by omega), hpkeq4, h0]
              by_cases hki : k = i.toNat
              · subst hki
                rw [getD0_set_self _ _ _ (by omega)]
                apply BitVec.eq_of_toNat_eq
                simp [BitVec.toNat_setWidth]
              · rw [getD0_set_ne _ _ _ _ hki]
                exact hinit k (by omega)
          · ftactic =>
              have hiEq : i.toNat = n.toNat := by omega
              refine wp_loop_inv (ts := [i64])
                (fun (j, ()) ml2 => ∃ ws2 : List (BitVec 32),
                  ws2.length = ws.length ∧ j.toNat ≤ cap.toNat ∧
                  (∀ k < n.toNat, ws2.getD k 0#32 = BitVec.ofNat 32 k) ∧
                  (array (t := i32) work ws2 ⋆ F) ml2)
                (fun (j, ()) _ => cap.toNat - j.toNat)
                (fun J2 hJ2 => ?_) (fun J2 (j, ()) ml2 hj ih2 => ?_)
              · sym =>
                  fsteps
                  tactic => exact ⟨ws', hwl, Nat.zero_le _, hiEq ▸ hinit, hml⟩
              · rcases hj with ⟨ws2, hwl2, hjle, hinit2, hml2⟩
                sym =>
                  fsteps
                  · tactic => bv_omega
                  · tactic =>
                      rename_i _ pk hpkeq _ _
                      have hjEq : ((10#64 * n + j) * 4#64).toNat / 4 =
                          10 * n.toNat + j.toNat := by bv_omega
                      refine ⟨pk, by simp [hpkeq, hwl2], by bv_omega, ?_, by framecalc⟩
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
        have h6 : ((6#64 * n + edgeCnt) * 4#64).toNat / 4 = 6 * n.toNat + edgeCnt.toNat := by
          bv_omega
        have h8 : ((8#64 * n + edgeCnt) * 4#64).toNat / 4 = 8 * n.toNat + edgeCnt.toNat := by
          bv_omega
        have h2 : ((2#64 * n + child) * 4#64).toNat / 4 = 2 * n.toNat + child.toNat := by
          bv_omega
        refine hQ (edgeCnt + 1#64) pk0 _ (by simp [hpkeq0, hpkeq1, hpkeq2]) (by bv_omega) ?_
          (by framecalc)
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
        sym =>
          fsteps
          · ftactic =>
              apply wp_call_of_spec
              dsimp only [vals, Arg.val]
              apply hPush
              refine ⟨ws', array (t := i32) prob ps ⋆ F, by framecalc using hml,
                by omega, by omega, hec, fun ec1 ws1 m1 hwl1 hec1 hpr1 hm1 => ?_⟩
              have hpres1 : ∀ k < n.toNat, ws1.getD k 0#32 = ws.getD k 0#32 :=
                fun k hk => (hpr1 k hk).trans (hpres k hk)
              sym =>
                fsteps
                · ftactic =>
                    apply wp_call_of_spec
                    dsimp only [vals, Arg.val]
                    apply hPush
                    refine ⟨ws1, array (t := i32) prob ps ⋆ F, by framecalc using hm1,
                      by omega, by omega, hec1, fun ec2 ws2 m2 hwl2 hec2 hpr2 hm2 => ?_⟩
                    sym =>
                      fsteps
                      · tactic => bv_omega
                      · tactic =>
                          exact ⟨ws2, (hwl2.trans hwl1).trans hwl, by bv_omega, hec2,
                            fun k hk => (hpr2 k hk).trans (hpres1 k hk),
                            by framecalc using hm2⟩
                · tactic => bv_omega
                · tactic =>
                    exact ⟨ws1, hwl1.trans hwl, by bv_omega, hec1, hpres1, by framecalc using hm1⟩
                · tactic => bv_omega
                · tactic =>
                    exact ⟨ws1, hwl1.trans hwl, by bv_omega, hec1, hpres1, by framecalc using hm1⟩
          · tactic => bv_omega
          · tactic =>
              exact ⟨ws', hwl, by bv_omega, hec, hpres, hml⟩
          · tactic => exact hQ ws' ml hwl hpres hml

/-- `cc_find` satisfies `findSpec`. -/
public theorem cc_find_wp (Γ : Env) :
    ∀ xs m Q X, findSpec xs m Q X → Func.wp Γ cc_find_body xs m Q X := by
  rintro ⟨parent, x, n, ⟨⟩⟩ mem Q X ⟨ws, R, F, hm, hR, hnle, hwslt, hxlt, huf, hQ⟩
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
        have hcur60 : cur.toNat < 2 ^ 60 := by omega
        have hp_prop := huf'.2 cur.toNat hcur
        have hp_lt : (ws'.getD cur.toNat 0#32).toNat < n.toNat := hp_prop.1
        have hp60 : (ws'.getD cur.toNat 0#32).toNat < 2 ^ 60 := by omega
        have hidx : (cur * 4#64).toNat / 4 = cur.toNat := idx32_bv cur hcur60
        have hpEq : ws'.getD cur.toNat 0#32 =
            ws'[(cur * 4#64).toNat / 4]'(by rw [hidx]; omega) := by
          simp only [hidx]
          exact getD0_eq_getElem ws' cur.toNat (by omega)
        have hp_w : ws'[(cur * 4#64).toNat / 4]'(by rw [hidx]; omega) =
            ws'.getD cur.toNat 0#32 := hpEq.symm
        sym =>
          fsteps
          · tactic => exact hQ cur ws' ml hwl hpres hcur hRx huf' hml
          · tactic =>
              have hgp_prop := huf'.2 (ws'.getD cur.toNat 0#32).toNat hp_lt
              have hidxp : BitVec.toNat (ws'[(cur * 4#64).toNat / 4]'(by rw [hidx]; omega)) =
                  (ws'.getD cur.toNat 0#32).toNat := by
                rw [hp_w]
              have helem :
                  ws'[BitVec.toNat (ws'[(cur * 4#64).toNat / 4]'(by rw [hidx]; omega))]'(by
                    rw [hidxp]; omega) =
                  ws'.getD (ws'.getD cur.toNat 0#32).toNat 0#32 := by
                rw [← getD0_eq_getElem ws' _ (by rw [hidxp]; omega), hidxp]
              have hgp_lt : (BitVec.setWidth 64
                  (ws'[BitVec.toNat (ws'[(cur * 4#64).toNat / 4]'(by rw [hidx]; omega))]'(by
                    rw [hidxp]; omega))).toNat < n.toNat := by
                rw [helem, setWidth64_toNat_32]
                exact hgp_prop.1
              bv_omega
          · tactic => bv_omega
          · tactic =>
              rename_i pk hpkeq _ _
              have hgp_prop := huf'.2 (ws'.getD cur.toNat 0#32).toNat hp_lt
              let gp := ws'.getD (ws'.getD cur.toNat 0#32).toNat 0#32
              have hp_cur : ws'[cur.toNat]'(by omega) = ws'.getD cur.toNat 0#32 :=
                (getD0_eq_getElem ws' cur.toNat (by omega)).symm
              have hgp_eq : ws'[(ws'.getD cur.toNat 0#32).toNat]'(by omega) = gp :=
                (getD0_eq_getElem ws' (ws'.getD cur.toNat 0#32).toNat (by omega)).symm
              have h32_gp : BitVec.setWidth 32 (BitVec.setWidth 64 gp) = gp := by
                apply BitVec.eq_of_toNat_eq
                simp
              have hpkeq' : pk = ws'.set cur.toNat gp := by
                rw [hpkeq]
                simp only [hidx, hp_cur, hgp_eq, h32_gp]
              have hRcur_gp : R cur.toNat gp.toNat := hR.2.2 _ _ _ hp_prop.2 hgp_prop.2
              have hR_x_gp : R x.toNat gp.toNat := hR.2.2 _ _ _ hRx hRcur_gp
              refine ⟨pk, by simp [hpkeq', hwl], ?_, ?_, by bv_omega, ?_, ?_, by framecalc⟩
              · intro k hk
                rw [hpkeq', getD0_set_ne _ _ _ _ (by omega)]
                exact hpres k hk
              · rw [setWidth64_toNat_32]
                simp only [hidx, hp_cur, hgp_eq]
                exact hgp_prop.1
              · rw [setWidth64_toNat_32]
                simp only [hidx, hp_cur, hgp_eq]
                exact hR_x_gp
              · rw [hpkeq']
                exact soundUF_set_bv hR huf' hcur hgp_prop.1 hRcur_gp
          · tactic => exact hQ cur ws' ml hwl hpres hcur hRx huf' hml

/-- `cc_merge` satisfies `mergeSpec`. -/
public theorem cc_merge_wp (Γ : Env)
    (hFind : ∀ args m Q X, findSpec args m Q X → Γ "cc_find" [i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, mergeSpec xs m Q X → Func.wp Γ cc_merge_body xs m Q X := by
  rintro ⟨work, n, u, v, wlTail, ⟨⟩⟩ mem Q X
    ⟨ws, R, F, hm, hR, hn1, hn32, hw4, hwlt, hu, hv, hwl, hRuv, huf, hQ⟩
  unfold Func.wp cc_merge_body
  apply wp_call_of_spec
  dsimp only [vals, Arg.val]
  apply hFind
  refine ⟨ws, R, F, hm, hR, by omega, hwlt, hu, huf,
    fun ru ws1 m1 hwl1 _ hru hRru huf1 hm1 => ?_⟩
  apply wp_call_of_spec
  dsimp only [vals, Arg.val]
  apply hFind
  refine ⟨ws1, R, F, hm1, hR, by omega, by omega, hv, huf1,
    fun rv ws2 m2 hwl2 _ hrv hRrv huf2 hm2 => ?_⟩
  have hRru_rv : R ru.toNat rv.toNat :=
    hR.2.2 _ _ _ (hR.2.1 _ _ hRru) (hR.2.2 _ _ _ hRuv hRrv)
  have hRrv_ru : R rv.toNat ru.toNat := hR.2.1 _ _ hRru_rv
  have hru60 : ru.toNat < 2 ^ 60 := by omega
  have hrv60 : rv.toNat < 2 ^ 60 := by omega
  have hwlt2 : ws2.length < 2 ^ 60 := by omega
  have hwl60 : wlTail.toNat < 2 ^ 60 := by omega
  have hn60 : n.toNat < 2 ^ 60 := by omega
  sym =>
    fsteps
    · tactic => exact hQ wlTail ws2 m2 (hwl2.trans hwl1) hwl huf2 hm2
    · tactic =>
        rename_i pk2 hpkeq2 _ _ _ pk1 hpkeq1 _ _ _ pk0 hpkeq0 _ _
        have hidx : (rv * 4#64).toNat / 4 = rv.toNat := idx32_bv rv hrv60
        have h3w : ((3#64 * n + wlTail) * 4#64).toNat / 4 = 3 * n.toNat + wlTail.toNat := by
          bv_omega
        have hnu : ((n + ru) * 4#64).toNat / 4 = n.toNat + ru.toNat := by bv_omega
        refine hQ (wlTail + 1#64) pk0 _ (by simp [hpkeq0, hpkeq1, hpkeq2, hwl2, hwl1])
          (by bv_omega) ?_ (by framecalc)
        rw [hpkeq0]
        apply soundUF_set_ge _ (by rw [h3w]; omega)
        rw [hpkeq1]
        apply soundUF_set_ge _ (by rw [hnu]; omega)
        rw [hpkeq2, hidx]
        exact soundUF_set_bv hR huf2 hrv
          (by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hru)
          (by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hRrv_ru)
    · tactic =>
        rename_i pk1 hpkeq1 _ _ _ pk0 hpkeq0 _ _
        have hidx : (rv * 4#64).toNat / 4 = rv.toNat := idx32_bv rv hrv60
        have hnu : ((n + ru) * 4#64).toNat / 4 = n.toNat + ru.toNat := by bv_omega
        refine hQ wlTail pk0 _ (by simp [hpkeq0, hpkeq1, hwl2, hwl1]) hwl ?_ (by framecalc)
        rw [hpkeq0]
        apply soundUF_set_ge _ (by rw [hnu]; omega)
        rw [hpkeq1, hidx]
        exact soundUF_set_bv hR huf2 hrv
          (by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hru)
          (by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hRrv_ru)
    · tactic =>
        rename_i pk2 hpkeq2 _ _ _ pk1 hpkeq1 _ _ _ pk0 hpkeq0 _ _
        have hidx : (ru * 4#64).toNat / 4 = ru.toNat := idx32_bv ru hru60
        have h3w : ((3#64 * n + wlTail) * 4#64).toNat / 4 = 3 * n.toNat + wlTail.toNat := by
          bv_omega
        have hnv : ((n + rv) * 4#64).toNat / 4 = n.toNat + rv.toNat := by bv_omega
        refine hQ (wlTail + 1#64) pk0 _ (by simp [hpkeq0, hpkeq1, hpkeq2, hwl2, hwl1])
          (by bv_omega) ?_ (by framecalc)
        rw [hpkeq0]
        apply soundUF_set_ge _ (by rw [h3w]; omega)
        rw [hpkeq1]
        apply soundUF_set_ge _ (by rw [hnv]; omega)
        rw [hpkeq2, hidx]
        exact soundUF_set_bv hR huf2 hru
          (by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hrv)
          (by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hRru_rv)
    · tactic =>
        rename_i pk1 hpkeq1 _ _ _ pk0 hpkeq0 _ _
        have hidx : (ru * 4#64).toNat / 4 = ru.toNat := idx32_bv ru hru60
        have hnv : ((n + rv) * 4#64).toNat / 4 = n.toNat + rv.toNat := by bv_omega
        refine hQ wlTail pk0 _ (by simp [hpkeq0, hpkeq1, hwl2, hwl1]) hwl ?_ (by framecalc)
        rw [hpkeq0]
        apply soundUF_set_ge _ (by rw [hnv]; omega)
        rw [hpkeq1, hidx]
        exact soundUF_set_bv hR huf2 hru
          (by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hrv)
          (by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hRru_rv)

/-- `cc_sig_unlink` satisfies `sigUnlinkSpec`. -/
public theorem cc_sig_unlink_wp (Γ : Env) :
    ∀ xs m Q X, sigUnlinkSpec xs m Q X → Func.wp Γ cc_sig_unlink_body xs m Q X := by
  rintro ⟨work, n, cap, u, ⟨⟩⟩ mem Q X ⟨ws, F, hm, hn1, hcap1, hfit, hwlt, hu, hQ⟩
  have hn60 : n.toNat < 2 ^ 60 := by omega
  have hu60 : u.toNat < 2 ^ 60 := by omega
  have h4u : ((4#64 * n + u) * 4#64).toNat / 4 = 4 * n.toNat + u.toNat := by bv_omega
  have h5u : ((5#64 * n + u) * 4#64).toNat / 4 = 5 * n.toNat + u.toNat := by bv_omega
  unfold Func.wp cc_sig_unlink_body
  sym =>
    fsteps_nogrp
    · tactic => exact hQ ws mem rfl (fun _ _ => rfl) hm
    · tactic =>
        rename_i pk2 hpkeq2 _ _ _ pk1 hpkeq1 _ _ _ pk0 hpkeq0 _ _
        let bVal := BitVec.setWidth 64
          (ws[((4#64 * n + u) * 4#64).toNat / 4]'(by rw [h4u]; omega))
        have hb60 : bVal.toNat < 2 ^ 60 := by
          rw [setWidth64_toNat_32]
          exact Nat.lt_trans (BitVec.isLt _) (by decide)
        have h10b : ((10#64 * n + bVal) * 4#64).toNat / 4 = 10 * n.toNat + bVal.toNat := by
          bv_omega
        refine hQ pk0 _ (by simp [hpkeq0, hpkeq1, hpkeq2]) ?_ (by framecalc)
        intro k hk
        rw [hpkeq0, h5u, getD0_set_ne _ _ _ _ (by omega),
          hpkeq1, h10b, getD0_set_ne _ _ _ _ (by omega),
          hpkeq2, h4u, getD0_set_ne _ _ _ _ (by omega)]
    · ftactic =>
        rename_i pk0 hpkeq0 _ _
        have hpk0Pres : ∀ k < n.toNat, pk0.getD k 0#32 = ws.getD k 0#32 := by
          intro k hk
          rw [hpkeq0, h4u, getD0_set_ne _ _ _ _ (by omega)]
        refine wp_loop_inv (ts := [i64, i64])
          (fun (cur, steps, ()) ml => ∃ ws' : List (BitVec 32),
            ws'.length = ws.length ∧ steps.toNat ≤ n.toNat ∧
            (∀ k < n.toNat, ws'.getD k 0#32 = ws.getD k 0#32) ∧
            (array (t := i32) work ws' ⋆ F) ml)
          (fun (_, steps, ()) _ => n.toNat - steps.toNat)
          (fun J hJ => ?_) (fun J (cur, steps, ()) ml hi ih => ?_)
        · exact hJ _ _ ⟨pk0, by simp [hpkeq0], Nat.zero_le _, hpk0Pres, by framecalc⟩
        · rcases hi with ⟨ws', hwl, hst, hpres, hml⟩
          apply wp_join_group (ts := [])
            (fun _ m' => ∃ ws1 : List (BitVec 32), ws1.length = ws.length ∧
              (∀ k < n.toNat, ws1.getD k 0#32 = ws.getD k 0#32) ∧
              (array (t := i32) work ws1 ⋆ F) m')
          · intro _ _ m1 hm1
            rcases hm1 with ⟨ws1, hwl1, hpres1, hm1'⟩
            sym =>
              fsteps
              tactic =>
                rename_i pk1 hpkeq1 _ _
                refine hQ pk1 _ (by simp [hpkeq1, hwl1]) ?_ (by framecalc)
                intro k hk
                rw [hpkeq1, h5u, getD0_set_ne _ _ _ _ (by omega)]
                exact hpres1 k hk
          · intro J1 hJ1
            sym =>
              fsteps
              · tactic =>
                  rename_i pk1 hpkeq1 _ _ _ pk0' hpkeq0' _ _
                  have hcur60 : cur.toNat < 2 ^ 60 := by omega
                  have h5c : ((5#64 * n + cur) * 4#64).toNat / 4 = 5 * n.toNat + cur.toNat := by
                    bv_omega
                  refine hQ pk0' _ (by simp [hpkeq0', hpkeq1, hwl]) ?_ (by framecalc)
                  intro k hk
                  rw [hpkeq0', h5u, getD0_set_ne _ _ _ _ (by omega),
                    hpkeq1, h5c, getD0_set_ne _ _ _ _ (by omega)]
                  exact hpres k hk
              · tactic => bv_omega
              · tactic => exact ⟨ws', hwl, by bv_omega, hpres, hml⟩
              · tactic => exact ⟨ws', hwl, hpres, hml⟩
              · tactic => exact ⟨ws', hwl, hpres, hml⟩

end LeanQbe.T.Examples.GrindCheckers.CC
