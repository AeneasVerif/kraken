/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proof.XorF2
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp0
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp1
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp2
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp3
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp4
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp5
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp6
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts4
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep

/-!
# Canonical WP Proofs for `vibesat_commit_vxg1` and `xorGaussCert` (`XorGaussWp7`)

Completes the Phase-4 commit verifier (`vibesat_commit_vxg1`), the top-level
`vibesat_xorgauss_wasm_fuel` / `vibesat_xorgauss_wasm` wrappers bridging `WasmVmFrame`
and `WasmPost`, and packages the full `18`-function segment certificate `xorGaussCert`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp7

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Spec.FullArenaTactics
open LeanQbe.T.Examples.Kissat.Proof.Spec.FullBvaFwdHelpers
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp0
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp1
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp2
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp3
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp4
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp5
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp6

/-! ## 1. Memory, State-Invariant, and XOR-Soundness Bridges -/

public theorem fullM6HdrMem_to_fullMem {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    (FullMem c s ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R)) m := by
  unfold FullM6HdrMem at hm; exact sep_cast hm (by ac_rfl)

public theorem fullMem_to_fullM6HdrMem {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullMem c s ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R)) m) :
    (FullM6HdrMem c ext s ⋆ R) m := by
  unfold FullM6HdrMem; exact sep_cast hm (by ac_rfl)

public theorem m6Wasm_to_full {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {wmem : List UInt8} {memBase : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m) :
    (FullMem c s ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ wasmMemBytes memBase wmem ⋆ R)) m := by
  unfold FullM6HdrMem at hm; exact sep_cast hm (by ac_rfl)

public theorem full_to_m6Wasm {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {wmem : List UInt8} {memBase : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullMem c s ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ wasmMemBytes memBase wmem ⋆ R)) m) :
    (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m := by
  unfold FullM6HdrMem; exact sep_cast hm (by ac_rfl)

public theorem bytes_to_region {base : BitVec 64} {wmem : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : wmem.length = n)
    (hm : (wasmMemBytes base wmem ⋆ R) m) : (region base n ⋆ R) m := by
  have hmem : ∀ x, wasmMemBytes base wmem x → region base n x := by
    intro x hx
    unfold wasmMemBytes bytes at hx
    exact ⟨wmem, hlen, hx.symm⟩
  exact sep_mono hmem hm

public theorem fullM6HdrInvW_set_inconsistent {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ext : List (BitVec 64)} {s : FullState}
    (hInv : FullM6HdrInvW c F0 F_cur ext s) (hu : (cnfOfClauses F_cur).Unsat) :
    FullM6HdrInv c F0 ext { s with core := { s.core with inconsistent := 1#64 } } := by
  refine FullM6HdrInv.mk_inv hInv.cfgOk hInv.extOk
    ⟨⟨⟨?_, hInv.sparseW.1.scratch_ok⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hok := hInv.sparseW.1.core_ok
    exact ⟨hok.vals_len, hok.lit_mark_len, hok.mrk_len, hok.flags_len, hok.lvl_len, hok.rsns_len,
      hok.trl_len, hok.trail_pos_len, hok.tmp_len_arr, hok.min_clr_len_arr, hok.frame_trail_len,
      hok.frame_dec_len, hok.wvec_len, hok.repr_len, hok.min_stk_len, hok.arena_len_arr,
      hok.wstk_len_arr, hok.cur_vars_ge, hok.cur_vars_le, hok.arena_len_le, hok.wlen_le,
      hok.trail_end_le, hok.propagated_le, hok.tmp_len_le, hok.min_clr_len_le⟩
  · exact ⟨F_cur, fullWitnessInv_set_inconsistent hInv.sparseW.2.1 hu⟩
  · exact hInv.sparseW.2.2.1
  · exact hInv.sparseW.2.2.2.1
  · exact hInv.sparseW.2.2.2.2.1
  · exact hInv.sparseW.2.2.2.2.2

private theorem fullM6HdrInvW_set_tmp {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ext : List (BitVec 64)} {s : FullState} {tmp' : List (BitVec 32)}
    (hInv : FullM6HdrInvW c F0 F_cur ext s) (hlen : tmp'.length = c.max_vars) :
    FullM6HdrInvW c F0 F_cur ext { s with core := { s.core with tmp := tmp' } } := by
  refine FullM6HdrInvW.mk_inv hInv.cfgOk hInv.extOk ⟨?_, ?_, hInv.sparseW.2.2⟩
  · have hok := hInv.sparseW.1.core_ok
    refine ⟨⟨hok.vals_len, hok.lit_mark_len, hok.mrk_len, hok.flags_len, hok.lvl_len, hok.rsns_len,
      hok.trl_len, hok.trail_pos_len, hlen, hok.min_clr_len_arr, hok.frame_trail_len,
      hok.frame_dec_len, hok.wvec_len, hok.repr_len, hok.min_stk_len, hok.arena_len_arr,
      hok.wstk_len_arr, hok.cur_vars_ge, hok.cur_vars_le, hok.arena_len_le, hok.wlen_le,
      hok.trail_end_le, hok.propagated_le, hok.tmp_len_le, hok.min_clr_len_le⟩,
      hInv.sparseW.1.scratch_ok⟩
  · exact FullBvaHeapHelpers.fullWitnessInv_with_core_aux hInv.sparseW.2.1

private theorem litToLiteral_xor_one {l : Nat} :
    litToLiteral (l ^^^ 1) = (litVar l, !(litToLiteral l).2) := by
  unfold litToLiteral litVar litSign
  have hx : l ^^^ 1 = if l % 2 = 0 then l + 1 else l - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one l with h0 | h1
      · simp only [h0, ↓reduceIte]
        have : (l + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, this]
      · simp only [h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        have : (l - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, this]
    | succ i =>
      have h1s : (1 : Nat).testBit (i + 1) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by
          have := Nat.one_le_two_pow (n := i)
          rw [Nat.pow_succ]; omega)]
        rfl
      rw [Nat.testBit_xor, h1s, Bool.xor_false]
      rcases Nat.mod_two_eq_zero_or_one l with h0 | h1
      · simp only [h0, ↓reduceIte]
        rw [Nat.testBit_succ, Nat.testBit_succ, show (l + 1) / 2 = l / 2 by omega]
      · simp only [h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        rw [Nat.testBit_succ, Nat.testBit_succ, show (l - 1) / 2 = l / 2 by omega]
  rcases Nat.mod_two_eq_zero_or_one l with h0 | h1
  · simp [hx, h0]; omega
  · simp [hx, h1, show (1 : Nat) ≠ 0 by decide]; omega

private theorem fcur_unsat_of_conflictOkW {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState}
    (hw : FullWitnessInv c F0 F_cur s.core) (hLev : s.core.cur_level = 0)
    (hConf : FullConflictOkW F_cur s) : (cnfOfClauses F_cur).Unsat := by
  refine CNF.unsat_iff_entails_clause_empty.mpr (CNF.entails_clause_def.mpr fun α hα => ?_)
  have hFalse : ∀ l < 2 * s.core.cur_vars, s.core.vals[l]?.getD 0#8 = 255#8 →
      ¬CNF.Clause.Sat α (cnfClause [l]) := by
    intro l hl hv hsat
    obtain ⟨i, hi, htrl⟩ := (hw.vals_false_iff l hl).mp hv
    have hli := hw.lvl_le i hi
    rw [hLev] at hli
    have hent := CNF.entails_clause_def.mp (hw.level0_sound i hi (Nat.le_zero.mp hli)) α hα
    rw [htrl] at hent
    rw [sat_cnfClause_singleton] at hent hsat
    have hlit := litToLiteral_xor_one (l := l)
    unfold litToLiteral at hlit
    simp only [Prod.mk.injEq] at hlit
    have heq : litVar (l ^^^ 1) = litVar l ∧ (!litSign (l ^^^ 1)) = !(!litSign l) := hlit
    rw [heq.1, heq.2] at hent
    simp_all
  rcases hConf with ⟨_, hl0, hl1, hv0, hv1, hent⟩ | ⟨_, href, hgarb, hlits⟩
  · have hc := CNF.entails_clause_def.mp hent α hα
    rw [clause_sat_cnfClause_iff] at hc
    obtain ⟨l, hl, hsat⟩ := hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact False.elim (hFalse _ hl0 hv0 (sat_cnfClause_singleton α _ |>.mpr hsat))
    · exact False.elim (hFalse _ hl1 hv1 (sat_cnfClause_singleton α _ |>.mpr hsat))
  · have hent := CNF.entails_clause_def.mp (hw.arena.entails _ href hgarb) α hα
    have hlt := hw.arena.lits_lt _ href hgarb
    rw [clause_sat_cnfClause_iff] at hent
    obtain ⟨l, hl, hsat⟩ := hent
    exact False.elim (hFalse l (hlt l hl) (hlits l hl) (sat_cnfClause_singleton α _ |>.mpr hsat))

private theorem pairwise_lt_len_le {xs : List Nat} {n : Nat}
    (hp : xs.Pairwise (· < ·)) (hlt : ∀ v ∈ xs, v < n) : xs.length ≤ n := by
  suffices ∀ lo (xs : List Nat), xs.Pairwise (· < ·) → (∀ v ∈ xs, lo ≤ v ∧ v < n) →
      xs.length ≤ n - lo by
    exact this 0 xs hp (fun v hv => ⟨Nat.zero_le _, hlt v hv⟩)
  intro lo xs hpx hbounds
  induction xs generalizing lo with
  | nil => simp
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hpx with ⟨hx, hpx'⟩
    have hlo : lo ≤ x := (hbounds x (by simp)).1
    have hxn : x < n := (hbounds x (by simp)).2
    have ih' := ih (x + 1) hpx'
      (fun v hv => ⟨by have := hx v hv; omega, (hbounds v (by simp [hv])).2⟩)
    simp; omega

private theorem fullM6HdrInvW_after_clause {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ext : List (BitVec 64)} {s s' : FullState}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hLen' : FullState.LengthsOk c s')
    (hWit' : FullWitnessInv c F0 F_cur s'.core)
    (hLitM : s'.core.lit_mark = s.core.lit_mark) (hMrk : s'.core.mrk = s.core.mrk)
    (hNodup' : FullArenaVarsNodup s')
    (hPres : FullExtScratchPres s s')
    (hSub : ∀ r, r ∈ fullArenaClauseRefs s → r ∈ fullArenaClauseRefs s')
    (hDense : s'.core.dense_mode = 0#64) :
    FullM6HdrInvW c F0 F_cur ext s' := by
  refine FullM6HdrInvW.mk_inv hInv.cfgOk hInv.extOk ⟨hLen', hWit', ?_, hNodup', ?_, hDense⟩
  · have hlm := hInv.sparseW.2.2.1
    exact ⟨fun v hv => by rw [hMrk]; exact hlm.1 v hv,
      fun l hl => by rw [hLitM]; exact hlm.2 l hl⟩
  · exact FullExtScratchOk.of_pres hInv.sparseW.2.2.2.2.1 hPres hSub

private theorem bv32_shl1_lor_bit (v b : BitVec 32) (hv : v.toNat < 2 ^ 30) (hb : b.toNat ≤ 1) :
    ((v <<< 1) ||| b).toNat = 2 * v.toNat + b.toNat := by
  have hb01 : b = 0#32 ∨ b = 1#32 := by
    by_cases h0 : b.toNat = 0
    · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h0))
    · exact Or.inr (BitVec.eq_of_toNat_eq (by simp; omega))
  have hshl : (v <<< 1).toNat = 2 * v.toNat := by
    rw [BitVec.toNat_shiftLeft]; simp; omega
  have hlor : (2 * v.toNat) ||| b.toNat = 2 * v.toNat + b.toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_or]
      rcases hb01 with rfl | rfl <;> simp [Nat.testBit_zero]
    | succ i =>
      have hbs : b.toNat.testBit (i + 1) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by
          have := Nat.one_le_two_pow (n := i); rw [Nat.pow_succ]; omega)]
        rfl
      rw [Nat.testBit_or, hbs, Bool.or_false]
      rcases hb01 with rfl | rfl
      · simp
      · rw [Nat.testBit_succ, Nat.testBit_succ, show (1#32).toNat = 1 from rfl,
          show (2 * v.toNat + 1) / 2 = v.toNat by omega,
          show (2 * v.toNat) / 2 = v.toNat by omega]
  rw [BitVec.toNat_or, hshl, hlor]

private theorem commitStep_outK1_sound {F_cur : List (List Nat)}
    {rhs : BitVec 8} {v0 : BitVec 32}
    (hrhs : rhs.toNat ≤ 1) (hv0 : v0.toNat < 2 ^ 30)
    (hxs : XorVarsSound (cnfOfClauses F_cur) [v0.toNat] (rhs == 1#8)) :
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [((v0 <<< 1) ||| (BitVec.ofNat 32 rhs.toNat ^^^ 1#32)).toNat]) := by
  have he := entails_unit_of_xorVarsSound hxs
  have hbit : (BitVec.ofNat 32 rhs.toNat ^^^ 1#32).toNat ≤ 1 := by
    by_cases h0 : rhs = 0#8
    · subst h0; simp
    · have h1 : rhs = 1#8 := BitVec.eq_of_toNat_eq (by
        have : rhs.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
        simp; omega)
      subst h1; simp
  rw [bv32_shl1_lor_bit v0 _ hv0 hbit]
  by_cases h0 : rhs = 0#8
  · subst h0; simpa [mkLit] using he
  · have h1 : rhs = 1#8 := BitVec.eq_of_toNat_eq (by
      have : rhs.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
      simp; omega)
    subst h1; simpa [mkLit] using he

private theorem commitStep_outK2_sound {F_cur : List (List Nat)}
    {v0 v1 : Nat} {rhs : BitVec 8}
    (hrhs : rhs.toNat ≤ 1) (hv0 : v0 < 2 ^ 30) (hv1 : v1 < 2 ^ 30)
    (hxs : XorVarsSound (cnfOfClauses F_cur) [v0, v1] (rhs == 1#8)) :
    let rBv : BitVec 32 := if rhs ≠ 0#8 then 0#32 else 1#32
    let rBv' : BitVec 32 := if rhs ≠ 0#8 then 1#32 else 0#32
    (cnfOfClauses F_cur).EntailsClause
        (cnfClause [((BitVec.ofNat 32 v0 <<< 1) ||| 0#32).toNat,
          ((BitVec.ofNat 32 v1 <<< 1) ||| rBv).toNat]) ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [((BitVec.ofNat 32 v0 <<< 1) ||| 1#32).toNat,
          ((BitVec.ofNat 32 v1 <<< 1) ||| rBv').toNat]) := by
  have hbins := entails_bins_of_xorVarsSound hxs
  have hv0' : (BitVec.ofNat 32 v0).toNat = v0 := Nat.mod_eq_of_lt (by omega)
  have hv1' : (BitVec.ofNat 32 v1).toNat = v1 := Nat.mod_eq_of_lt (by omega)
  rw [bv32_shl1_lor_bit _ 0#32 (by omega) (by decide),
    bv32_shl1_lor_bit _ 1#32 (by omega) (by decide), hv0']
  by_cases h0 : rhs = 0#8
  · subst h0
    dsimp only
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    rw [bv32_shl1_lor_bit (BitVec.ofNat 32 v1) 1#32 (by omega) (by decide),
      bv32_shl1_lor_bit (BitVec.ofNat 32 v1) 0#32 (by omega) (by decide), hv1']
    simpa [mkLit] using hbins
  · have h1 : rhs = 1#8 := BitVec.eq_of_toNat_eq (by
      have : rhs.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
      simp; omega)
    subst h1
    dsimp only
    simp only [ne_eq, BitVec.reduceEq, not_false_eq_true, ↓reduceIte]
    rw [bv32_shl1_lor_bit (BitVec.ofNat 32 v1) 0#32 (by omega) (by decide),
      bv32_shl1_lor_bit (BitVec.ofNat 32 v1) 1#32 (by omega) (by decide), hv1']
    simpa [mkLit] using And.intro hbins.2 hbins.1

private theorem commitStep_mask_clause_eq {ovs : List Nat} {m : BitVec 32}
    {tmp : List (BitVec 32)} {k : Nat}
    (hk : ovs.length = k) (hvs : ∀ v ∈ ovs, v < 2 ^ 30) (htake : k ≤ tmp.length)
    (hvals : ∀ j < k, tmp[j]?.getD 0#32 =
      ((BitVec.ofNat 32 (ovs[j]?.getD 0) <<< 1) ||| ((m >>> j) &&& 1#32))) :
    List.map BitVec.toNat (List.take k tmp) = xorMaskClause ovs m.toNat := by
  unfold xorMaskClause
  rw [hk]
  apply List.ext_getElem
  · simp [Nat.min_eq_left htake]
  · intro j hj1 hj2
    have hjk : j < k := by simp [Nat.min_eq_left htake] at hj1; exact hj1
    simp only [List.getElem_map, List.getElem_take, List.getElem_range]
    have htmpj : tmp[j] = tmp[j]?.getD 0#32 := by
      have hj_len : j < tmp.length := by omega
      simp [List.getElem?_eq_getElem hj_len]
    rw [htmpj, hvals j hjk]
    have hovj : ovs[j]?.getD 0 < 2 ^ 30 := hvs _ (by
      have hj_ovs : j < ovs.length := by omega
      rw [List.getElem?_eq_getElem hj_ovs]; exact List.getElem_mem hj_ovs)
    have hb_le : ((m >>> j) &&& 1#32).toNat ≤ 1 := by
      rw [BitVec.toNat_and]; simp [Nat.and_one_is_mod]; omega
    have hbv : (BitVec.ofNat 32 (ovs[j]?.getD 0)).toNat = ovs[j]?.getD 0 :=
      Nat.mod_eq_of_lt (by omega)
    rw [bv32_shl1_lor_bit _ _ (by omega) hb_le, hbv]
    have hbit : ((m >>> j) &&& 1#32).toNat = (m.toNat >>> j) % 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
      simp [Nat.and_one_is_mod]
    rw [hbit]
    unfold mkLit
    rcases Nat.mod_two_eq_zero_or_one (m.toNat >>> j) with h0 | h1
    · simp [h0]
    · simp [h1]

/-! ## 2. Sub-Proofs for `vibesat_commit_vxg1` -/

public theorem vg_commit_tail_wp {Γ : Env}
    (hDeps : Γ.Sat xorGaussDeps)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmem : List UInt8} {memBase : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s) (hLev : s.core.cur_level = 0)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (s' : FullState) (m' : Mem 64),
      FullM6HdrInv c F0 ext' s' → r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64 →
      s'.core.cur_level = 0 → s'.core.fuel.toNat ≤ s.core.fuel.toNat →
      (r = 20#64 → F0.Unsat) → (r = 10#64 → s'.scratch.extend_len ≤ c.extend_cap) →
      (FullM6HdrMem c ext' s' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons
          (fun (_ : Tup Val []) =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var c.hdr, Arg.imm 792, ())⟩ fun p =>
            Expr.load i64 (Arg.var p.fst) fun ld =>
            Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                (Arg.var ld, Arg.imm 0, ())⟩ fun p =>
            Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 10, ()))
              (Expr.ret (Arg.imm 1, ())))
          Blocks.nil)
        (fun Js =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var c.hdr, Arg.imm 152, ())⟩ fun p_6 =>
          Expr.load i64 (Arg.var p_6.fst) fun ld =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var c.hdr, Arg.imm 144, ())⟩ fun p_7 =>
          Expr.load i64 (Arg.var p_7.fst) fun ld_1 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
              (Arg.var ld, Arg.var ld_1, ())⟩ fun p_8 =>
          Expr.jnz (Arg.var p_8.fst)
            (Expr.call (as := [i64]) (bs := [i64]) "kissat_search_propagate"
                (Arg.var c.hdr, ()) fun p_9 =>
              Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                  (Arg.var p_9.fst, Arg.imm 1, ())⟩ fun p_10 =>
              Expr.jnz (Arg.var p_10.fst)
                (Expr.let_ ⟨OpCode.add i64, (Arg.var c.hdr, Arg.imm 1024, ())⟩ fun p =>
                  Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 20, ())))
                (Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                    (Arg.var p_9.fst, Arg.imm 2, ())⟩ fun p =>
                  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))
                    (Expr.jump Js.fst ())))
            (Expr.jump Js.fst ()))) m := by
  have hProp := Kissat.Proof.PropSearch.Spec.has_kissat_search_propagate (deps_sat_propSearch hDeps)
  refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mJ =>
      ∃ extJ sJ, FullM6HdrInv c F0 extJ sJ ∧ sJ.core.cur_level = 0 ∧
        sJ.core.fuel.toNat ≤ s.core.fuel.toNat ∧
        (FullM6HdrMem c extJ sJ ⋆ wasmMemBytes memBase wmem ⋆ R) mJ) ?_ ?_
  · intro _ _ mJ ⟨extJ, sJ, hInvJ, hLevJ, hFuelJ, hmJ⟩
    have hmJ' : (FullMem c sJ ⋆ (m6ExtMem (m6ExtAddr c.hdr) extJ ⋆
        wasmMemBytes memBase wmem ⋆ R)) mJ := by
      unfold FullM6HdrMem at hmJ; exact sep_cast hmJ (by ac_rfl)
    have hL := load_full_unassigned hmJ'
    c0_hfast
    · exact hk 10#64 extJ sJ mJ hInvJ (by simp) hLevJ hFuelJ (by simp)
        (fun _ => hInvJ.sparse.2.2.2.1.2) hmJ
    · exact hk 1#64 extJ sJ mJ hInvJ (by simp) hLevJ hFuelJ (by simp) (by simp) hmJ
  · intro J hJ
    have hm0 : (FullMem c s ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆
        wasmMemBytes memBase wmem ⋆ R)) m := by
      unfold FullM6HdrMem at hm; exact sep_cast hm (by ac_rfl)
    have hp := load_full_propagated hm0
    have ht := load_full_trail_end hm0
    c0_hfast
    · refine wp_call_of_spec (as := [i64]) (bs := [i64]) _ _ ?_
      refine hProp _ _ _ _ ⟨c, F0, F_cur, ext, s, wasmMemBytes memBase wmem ⋆ R,
        rfl, hInv.cfgOk, hInv.extOk, hInv.sparseW.1, hInv.sparseW.2.1, hInv.sparseW.2.2.2.1,
        hInv.sparseW.2.2.2.2.2, sep_cast hm (by ac_rfl), ?_⟩
      intro r ext' vals' flags' lvl' rsns' trl' tp' te' prop' unass' unfl' wvec' arena' wstk'
        wlen' wu' fuel' ctype' cref' c0' c1' oom' sc' m' s' hExtOk' hInit' hLen' hWit'
        hTrExt hRsns hPerm hProbePres hRedRefs hDelLen hSc0 hDel0 hFuelLe hrCases
        hr0 hr1 hr2 hNoCh hm'
      have hm'' : (FullM6HdrMem c ext' s' ⋆ wasmMemBytes memBase wmem ⋆ R) m' :=
        sep_cast hm' (by ac_rfl)
      have hNodup' : FullArenaVarsNodup s' := by
        intro ref href hgarb
        have href0 : ref ∈ fullArenaClauseRefsCore s.core := by
          simpa [fullArenaClauseRefs, hPerm.2.1] using href
        have hperm := hPerm.2.2 ref href0
        have hnd := hInv.sparseW.2.2.2.1 ref href0
          (by simpa [fullArenaClauseGarb, hperm.2.1] using hgarb)
        exact (hperm.2.2.map (· / 2)).nodup_iff.mpr hnd
      have hExtPres : FullExtScratchPres s s' := ⟨hProbePres.1.1, hProbePres.1.2⟩
      have hExtScr' : FullExtScratchOk c s' := FullExtScratchOk.of_pres hInv.sparseW.2.2.2.2.1
        hExtPres (fun ref href => by simpa [fullArenaClauseRefs, hPerm.2.1] using href)
      have hInvW' : FullM6HdrInvW c F0 F_cur ext' s' :=
        FullM6HdrInvW.mk_inv hInv.cfgOk hExtOk' ⟨hLen', hWit', hInv.sparseW.2.2.1, hNodup',
          hExtScr', hInv.sparseW.2.2.2.2.2⟩
      c0_hfast
      · have hConf : FullConflictOkW F_cur s' := (hr1 hc).2.2
        have hFcurU := fcur_unsat_of_conflictOkW hWit' hLev hConf
        have hF0U := level0_unsat_of_conflict_okW hWit' hLev hConf
        have hm'f : (FullMem c s' ⋆
            (m6ExtMem (m6ExtAddr c.hdr) ext' ⋆ wasmMemBytes memBase wmem ⋆ R)) m' := by
          unfold FullM6HdrMem at hm''; exact sep_cast hm'' (by ac_rfl)
        have hst := store_full_inconsistent 1#64 hm'f
        c0_hfast
        exact hk 20#64 ext' { s' with core := { s'.core with inconsistent := 1#64 } } m
          (fullM6HdrInvW_set_inconsistent hInvW' hFcurU) (by simp)
          hLev hFuelLe (fun _ => hF0U) (by simp)
          (by unfold FullM6HdrMem; exact sep_cast hm (by ac_rfl))
      · exact hk 0#64 ext' s' m' hInvW'.toInv (by simp) hLev hFuelLe (by simp) (by simp) hm''
      · exact hJ () m' ⟨ext', s', hInvW'.toInv, hLev, hFuelLe, hm''⟩
    · exact hJ () m ⟨ext, s, hInv.toInv, hLev, Nat.le_refl _, hm⟩

private theorem rdU16At_lt_65536 (wmem : List UInt8) (off : Nat) :
    (rdU16At wmem off).toNat < 65536 := by
  unfold rdU16At
  have h0 : (rdU8 wmem off).toNat < 256 := (rdU8 wmem off).toNat_lt
  have h1 : (rdU8 wmem (off + 1)).toNat < 256 := (rdU8 wmem (off + 1)).toNat_lt
  rw [BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

public theorem trunc16_rdU16At_toNat (wmem : List UInt8) (off : Nat) :
    (BitVec.setWidth 32 (BitVec.truncate 16 (rdU16At wmem off))).toNat =
      (rdU16At wmem off).toNat := by
  have hlt := rdU16At_lt_65536 wmem off
  change (BitVec.setWidth 32 (BitVec.setWidth 16 (rdU16At wmem off))).toNat =
    (rdU16At wmem off).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_add_u32_add_imm (base : BitVec 64) (u : BitVec 32) (k : Nat)
    (hk : u.toNat + k < 2 ^ 64) :
    base + BitVec.setWidth 64 u + BitVec.ofNat 64 k =
      base + BitVec.ofNat 64 (u.toNat + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt hk]

public theorem load_wmem_u32_at {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext : List (BitVec 64)} {s : FullState} {wmem : List UInt8}
    {R : Mem 64 → Prop} {memBase addr : BitVec 64} {off : Nat} {m : Mem 64}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hoff : off + 4 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (hAddr : addr = memBase + BitVec.ofNat 64 off)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m) :
    loadVal m i32 addr = some (rdU32At wmem off) := by
  rw [hAddr]
  exact load_wasmBytes_u32 hInv hoff hw64 hm

public theorem load_wmem_u16_at {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {wmem : List UInt8} {R : Mem 64 → Prop} {memBase addr : BitVec 64} {off : Nat} {m : Mem 64}
    (hoff : off + 2 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (hAddr : addr = memBase + BitVec.ofNat 64 off)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m) :
    loadVal m i16 addr = some (BitVec.truncate 16 (rdU16At wmem off)) := by
  rw [hAddr]
  have hmW : (wasmMemBytes memBase wmem ⋆ (FullM6HdrMem c ext s ⋆ R)) m := sep_cast hm (by ac_rfl)
  exact load_bytes_u16_deriv hoff (Nat.le_of_lt hw64) hmW

public theorem load_wmem_u8_at {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {wmem : List UInt8} {R : Mem 64 → Prop} {memBase addr : BitVec 64} {off : Nat} {m : Mem 64}
    (hoff : off < wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (hAddr : addr = memBase + BitVec.ofNat 64 off)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m) :
    loadVal m i8 addr = some (rdU8 wmem off).toBitVec := by
  rw [hAddr]
  have hmB : (bytes memBase wmem ⋆ (FullM6HdrMem c ext s ⋆ R)) m := by
    unfold wasmMemBytes at hm; exact sep_cast hm (by ac_rfl)
  simpa [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)] using
    (loadVal_bytes_u8_bv (off := BitVec.ofNat 64 off) (by simp; omega) (Nat.le_of_lt hw64) hmB)

private theorem maskParity_5_eq_of_lt {k m : Nat} (hk : k = 3 ∨ k = 4) (hm : m < 2 ^ k) :
    maskParity 5 m = maskParity k m := by
  have hfin : ∀ (k : Fin 5) (m : Fin 16), k.1 = 3 ∨ k.1 = 4 → m.1 < 2 ^ k.1 →
      maskParity 5 m.1 = maskParity k.1 m.1 := by decide
  rcases hk with rfl | rfl
  · exact hfin ⟨3, by omega⟩ ⟨m, by omega⟩ (Or.inl rfl) hm
  · exact hfin ⟨4, by omega⟩ ⟨m, by omega⟩ (Or.inr rfl) hm

private theorem fullM6HdrInvW_pres_arena {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ext : List (BitVec 64)} {s s' : FullState}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hLen' : s'.LengthsOk c) (hWit' : FullWitnessInv c F0 F_cur s'.core)
    (hArena : s'.core.arena = s.core.arena) (hAlen : s'.core.arena_len = s.core.arena_len)
    (hLm : s'.core.lit_mark = s.core.lit_mark) (hMrk : s'.core.mrk = s.core.mrk)
    (hPres : FullExtScratchPres s s') (hDense : s'.core.dense_mode = 0#64) :
    FullM6HdrInvW c F0 F_cur ext s' := by
  have hNodupS : FullArenaVarsNodup s := hInv.sparseW.2.2.2.1
  have hRefsEq : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    simp [fullArenaClauseRefs, fullArenaClauseRefsCore, hArena, hAlen]
  have hNodup' : FullArenaVarsNodup s' := by
    intro r hr hGarb
    rw [hRefsEq] at hr
    have hGarbS : fullArenaClauseGarb s r = false := by
      simpa [fullArenaClauseGarb, fullArenaClauseGarbCore, fullArenaHdrCore, hArena] using hGarb
    have hLitsEq : fullArenaClauseLits s' r = fullArenaClauseLits s r := by
      simp [fullArenaClauseLits, fullArenaClauseLitsCore, fullArenaClauseSizeCore, hArena]
    rw [hLitsEq]
    exact hNodupS r hr hGarbS
  exact fullM6HdrInvW_after_clause hInv hLen' hWit' hLm hMrk hNodup' hPres
    (fun r hr => hRefsEq ▸ hr) hDense

private theorem vg_commit_add_bin_step_wp {Γ : Env}
    (hHasB : Γ.Has "kissat_has_binary" fullHasBinSpec)
    (hAddB : Γ.Has "kissat_new_binary_clause" fullAddBinSpec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmem : List UInt8} {memBase : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {la lb : BitVec 32} {J : Cont []} {Q : Post [i64]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s) (hLev : s.core.cur_level = 0)
    (_hLa : la.toNat < 2 * s.core.cur_vars) (_hLb : lb.toNat < 2 * s.core.cur_vars)
    (hEnt : (cnfOfClauses F_cur).EntailsClause (cnfClause [la.toNat, lb.toNat]))
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hJ : ∀ s' m', FullM6HdrInvW c F0 F_cur ext s' → s'.core.cur_level = 0 →
      s'.core.cur_vars = s.core.cur_vars → s'.core.fuel.toNat ≤ s.core.fuel.toNat →
      (FullM6HdrMem c ext s' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → J () m')
    (hExit : ∀ (r : BitVec 64) s' m', FullM6HdrInv c F0 ext s' →
      r = 0#64 ∨ r = 20#64 → s'.core.cur_level = 0 → s'.core.fuel.toNat ≤ s.core.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (FullM6HdrMem c ext s' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_has_binary"
          (Arg.var c.hdr, Arg.var la, Arg.var lb, ()) fun p =>
        Expr.jnz (Arg.var p.fst) (Expr.jump J ())
          (Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause"
              (Arg.var c.hdr, Arg.var la, Arg.var lb, ()) fun p =>
            Expr.let_ (Op.mk (.cmp CmpOp.eq i64 Ty.bool rfl)
                (Arg.var p.fst, Arg.imm 20, ())) fun p_1 =>
              Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 20, ()))
                (Expr.let_ (Op.mk (.cmp CmpOp.eq i64 Ty.bool rfl)
                    (Arg.var p.fst, Arg.imm 2, ())) fun p =>
                  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) (Expr.jump J ())))) m := by
  refine vg_full_has_bin_step hHasB hInv hm fun ok _ => ?_
  c0_hfast
  · exact hJ s m hInv hLev rfl (Nat.le_refl _) hm
  · have hm0 := m6Wasm_to_full hm
    refine wp_call_of_spec (as := [i64, i32, i32]) (bs := [i64]) _ _ ?_
    refine hAddB _ _ _ _ ⟨c, F0, F_cur, s,
      (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ wasmMemBytes memBase wmem ⋆ R), rfl, hInv.sparseW.1,
      ⟨s.core.oom, fun _ => rfl, hInv.sparseW.2.1⟩, hLev, fun _ _ => hEnt, hm0, ?_⟩
    intro r _vals' _flags' _lvl' _rsns' _trl' _tp' _te' _unass' _unfl'
      _wvec' _wstk' _wlen' _wu' _nb' _oom' _inc' _phases' _wsort' m' _s'
      hLen' _hWitEx' hWitPres' hr h20 _h2 hm'
    have hWit' := hWitPres' hInv.sparseW.2.1
    dsimp only at hLen' hWit' hm' ⊢
    have hInv' : FullM6HdrInvW c F0 F_cur ext _ :=
      fullM6HdrInvW_pres_arena hInv hLen' hWit' rfl rfl rfl rfl ⟨rfl, rfl⟩ hInv.sparseW.2.2.2.2.2
    have hm'W := full_to_m6Wasm hm'
    c0_hfast
    · exact hExit 20#64 _ m' hInv'.toInv (Or.inr rfl) hLev (Nat.le_refl _)
        (fun _ => (h20 ‹_›).1) hm'W
    · exact hExit 0#64 _ m' hInv'.toInv (Or.inl rfl) hLev (Nat.le_refl _)
        (fun h => by cases h) hm'W
    · exact hJ _ m' hInv' hLev rfl (Nat.le_refl _) hm'W

public theorem vg_commit_case_unit_wp {Γ : Env}
    (hAddU : Γ.Has "kissat_assign_unit" fullAddUnitSpec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmem : List UInt8} {memBase ovAddr : BitVec 64} {R : Mem 64 → Prop}
    {ovOff : Nat} {rhs : BitVec 8} {m : Mem 64} {J : Cont []} {Q : Post [i64]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s) (_hLev : s.core.cur_level = 0)
    (hw64 : wmem.length < 2 ^ 64) (hOvBnd : ovOff + 4 ≤ wmem.length)
    (hOv : ovAddr = memBase + BitVec.ofNat 64 ovOff)
    (hRhs : rhs.toNat ≤ 1)
    (hVarLt : (rdU32At wmem ovOff).toNat < s.core.cur_vars)
    (hXs : XorVarsSound (cnfOfClauses F_cur) [(rdU32At wmem ovOff).toNat] (rhs == 1#8))
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hJ : ∀ s' m', FullM6HdrInvW c F0 F_cur ext s' → s'.core.cur_level = 0 →
      s'.core.cur_vars = s.core.cur_vars → s'.core.fuel.toNat ≤ s.core.fuel.toNat →
      (FullM6HdrMem c ext s' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → J () m')
    (hk20 : ∀ ext' s' m', FullM6HdrInv c F0 ext' s' → s'.core.cur_level = 0 →
      s'.core.fuel.toNat ≤ s.core.fuel.toNat → F0.Unsat →
      (FullM6HdrMem c ext' s' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → Q (20#64, ()) m') :
    wp Γ Q X
      (Expr.load i32 (Arg.var ovAddr) fun ld =>
        Expr.let_ (Op.mk (.shl i32) (Arg.var ld, Arg.imm 1, ())) fun p =>
          Expr.let_ (Op.mk (.xor i32)
              (Arg.var (BitVec.setWidth 32 rhs), Arg.imm 1, ())) fun p_1 =>
            Expr.let_ (Op.mk (.or i32) (Arg.var p.fst, Arg.var p_1.fst, ())) fun p =>
              Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
                  (Arg.var c.hdr, Arg.var p.fst, ()) fun p =>
                Expr.jnz (Arg.var p.fst) (Expr.jump J ())
                  (Expr.let_ (Op.mk (.add i64) (Arg.var c.hdr, Arg.imm 1024, ())) fun p =>
                    Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst)
                      (Expr.ret (Arg.imm 20, ())))) m := by
  rw [wp_load]
  refine ⟨rdU32At wmem ovOff, load_wmem_u32_at hInv hOvBnd hw64 hOv hm, ?_⟩
  c0_hfast_nogrp
  have hMaxV : c.max_vars < 2 * dimacsBound := c.hmaxv
  have hMaxV' : c.max_vars < 2 * 2 ^ 28 := by simpa [dimacsBound] using hMaxV
  have hVarsLe : s.core.cur_vars ≤ c.max_vars := hInv.sparseW.1.core_ok.cur_vars_le
  have hV30 : (rdU32At wmem ovOff).toNat < 2 ^ 30 := by omega
  have hBit : (BitVec.setWidth 32 rhs ^^^ 1#32).toNat ≤ 1 := by
    have hr01 : rhs = 0#8 ∨ rhs = 1#8 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hRhs with h0 | h1
      · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h0))
      · exact Or.inr (BitVec.eq_of_toNat_eq (by simpa using h1))
    rcases hr01 with rfl | rfl <;> decide
  let lit := (rdU32At wmem ovOff <<< 1) ||| (BitVec.setWidth 32 rhs ^^^ 1#32)
  have hLitToNat : lit.toNat =
      2 * (rdU32At wmem ovOff).toNat + (BitVec.setWidth 32 rhs ^^^ 1#32).toNat :=
    bv32_shl1_lor_bit _ _ hV30 hBit
  have hLitLt : lit.toNat < 2 * s.core.cur_vars := by omega
  have hEnt : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]) := by
    have hs := commitStep_outK1_sound hRhs hV30 hXs
    have hRhsBv : BitVec.ofNat 32 rhs.toNat = BitVec.setWidth 32 rhs := by
      apply BitVec.eq_of_toNat_eq; simp
    simpa [lit, hRhsBv] using hs
  have hm0 := m6Wasm_to_full hm
  refine wp_call_of_spec (as := [i64, i32]) (bs := [.bool]) _ _ ?_
  refine hAddU _ _ _ _ ⟨c, F0, F_cur, s,
    (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ wasmMemBytes memBase wmem ⋆ R), rfl, hInv.sparseW.1,
    ⟨s.core.oom, fun _ => rfl, hInv.sparseW.2.1⟩, fun _ => hEnt, hm0, ?_⟩
  intro ok _vals' _flags' _lvl' _rsns' _trl' _tp' _te' _prop' cl' _unass' _unfl' inc'
    _phases' _ta' _ba' _pt' _pb' _hp' _ps' _hl' _qsi' _qss' m' _s'
    hLen' _hWitEx' hWitPres' hCl' hFalse1 _hFalse2 hm'
  have hWit' := hWitPres' hInv.sparseW.2.1
  dsimp only at hLen' hWit' hm' ⊢
  have hInv' : FullM6HdrInvW c F0 F_cur ext _ :=
    fullM6HdrInvW_pres_arena hInv hLen' hWit' rfl rfl rfl rfl ⟨rfl, rfl⟩ hInv.sparseW.2.2.2.2.2
  c0_hfast
  · exact hJ _ _ hInv' hCl' rfl (Nat.le_refl _) (full_to_m6Wasm hm')
  · obtain ⟨hF0U, hIncNe⟩ := hFalse1 hLitLt ‹ok = false›
    have hFcurU : (cnfOfClauses F_cur).Unsat := hWit'.inconsistent_sound hIncNe
    exact hk20 ext _ _ (fullM6HdrInvW_set_inconsistent hInv' hFcurU) hCl' (Nat.le_refl _) hF0U
      (full_to_m6Wasm hm)

public theorem vg_commit_case_bin_wp {Γ : Env}
    (hHasB : Γ.Has "kissat_has_binary" fullHasBinSpec)
    (hAddB : Γ.Has "kissat_new_binary_clause" fullAddBinSpec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmem : List UInt8} {memBase ovAddr : BitVec 64} {R : Mem 64 → Prop}
    {ovOff : Nat} {rhs : BitVec 8} {m : Mem 64} {J : Cont []} {Q : Post [i64]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s) (hLev : s.core.cur_level = 0)
    (hw64 : wmem.length < 2 ^ 64) (hOvBnd : ovOff + 8 ≤ wmem.length)
    (hOv : ovAddr = memBase + BitVec.ofNat 64 ovOff)
    (hRhs : rhs.toNat ≤ 1)
    (hV0Lt : (rdU32At wmem ovOff).toNat < s.core.cur_vars)
    (hV1Lt : (rdU32At wmem (ovOff + 4)).toNat < s.core.cur_vars)
    (hXs : XorVarsSound (cnfOfClauses F_cur)
      [(rdU32At wmem ovOff).toNat, (rdU32At wmem (ovOff + 4)).toNat] (rhs == 1#8))
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hJ : ∀ s' m', FullM6HdrInvW c F0 F_cur ext s' → s'.core.cur_level = 0 →
      s'.core.cur_vars = s.core.cur_vars → s'.core.fuel.toNat ≤ s.core.fuel.toNat →
      (FullM6HdrMem c ext s' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → J () m')
    (hExit : ∀ (r : BitVec 64) s' m', FullM6HdrInv c F0 ext s' →
      r = 0#64 ∨ r = 20#64 → s'.core.cur_level = 0 → s'.core.fuel.toNat ≤ s.core.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (FullM6HdrMem c ext s' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X
      (Expr.load i32 (Arg.var ovAddr) fun ld =>
        Expr.let_ (Op.mk (.add i64) (Arg.var ovAddr, Arg.imm 4, ())) fun p =>
          Expr.load i32 (Arg.var p.fst) fun ld_1 =>
            Expr.let_ (Op.mk (.shl i32) (Arg.var ld, Arg.imm 1, ())) fun p =>
              Expr.let_ (Op.mk (.shl i32) (Arg.var ld_1, Arg.imm 1, ())) fun p_1 =>
                Expr.group (sig := [[i32]]) (fun _Js => Blocks.cons (fun (p_2 : Tup Val [i32]) =>
                  Expr.let_ (Op.mk (.or i32) (Arg.var p_1.fst, Arg.var p_2.fst, ())) fun p_3 =>
                  Expr.let_ (Op.mk (.shl i32) (Arg.var ld, Arg.imm 1, ())) fun p_4 =>
                  Expr.let_ (Op.mk (.or i32) (Arg.var p_4.fst, Arg.imm 1, ())) fun p_5 =>
                  Expr.let_ (Op.mk (.shl i32) (Arg.var ld_1, Arg.imm 1, ())) fun p_6 =>
                  Expr.group (sig := [[i32]]) (fun _Js => Blocks.cons (fun (p_7 : Tup Val [i32]) =>
                    Expr.let_ (Op.mk (.or i32) (Arg.var p_6.fst, Arg.var p_7.fst, ())) fun p_8 =>
                    Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _ =>
                      Expr.group (sig := [[]])
                        (fun _Js => Blocks.cons (fun _ => Expr.jump J ()) Blocks.nil) fun Js =>
                        Expr.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_has_binary"
                          (Arg.var c.hdr, Arg.var p_5.fst, Arg.var p_8.fst, ()) fun p =>
                          Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst ())
                            (Expr.call (as := [i64, i32, i32]) (bs := [i64])
                              "kissat_new_binary_clause"
                              (Arg.var c.hdr, Arg.var p_5.fst, Arg.var p_8.fst, ()) fun p =>
                              Expr.let_ (Op.mk (.cmp CmpOp.eq i64 Ty.bool rfl)
                                (Arg.var p.fst, Arg.imm 20, ())) fun p_9 =>
                                Expr.jnz (Arg.var p_9.fst) (Expr.ret (Arg.imm 20, ()))
                                  (Expr.let_ (Op.mk (.cmp CmpOp.eq i64 Ty.bool rfl)
                                    (Arg.var p.fst, Arg.imm 2, ())) fun p =>
                                    Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))
                                      (Expr.jump Js.fst ())))) Blocks.nil) fun Js =>
                      Expr.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_has_binary"
                        (Arg.var c.hdr, Arg.var p.fst, Arg.var p_3.fst, ()) fun p_9 =>
                        Expr.jnz (Arg.var p_9.fst) (Expr.jump Js.fst ())
                          (Expr.call (as := [i64, i32, i32]) (bs := [i64])
                            "kissat_new_binary_clause"
                            (Arg.var c.hdr, Arg.var p.fst, Arg.var p_3.fst, ()) fun p =>
                            Expr.let_ (Op.mk (.cmp CmpOp.eq i64 Ty.bool rfl)
                              (Arg.var p.fst, Arg.imm 20, ())) fun p_10 =>
                              Expr.jnz (Arg.var p_10.fst) (Expr.ret (Arg.imm 20, ()))
                                (Expr.let_ (Op.mk (.cmp CmpOp.eq i64 Ty.bool rfl)
                                  (Arg.var p.fst, Arg.imm 2, ())) fun p =>
                                  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))
                                    (Expr.jump Js.fst ())))) Blocks.nil) fun Js =>
                    Expr.let_ (Op.mk (.cmp CmpOp.ne i32 Ty.bool rfl)
                      (Arg.var (BitVec.setWidth 32 rhs), Arg.imm 0, ())) fun p =>
                      Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
                        (Expr.jump Js.fst (Arg.imm 0, ()))) Blocks.nil) fun Js =>
                  Expr.let_ (Op.mk (.cmp CmpOp.ne i32 Ty.bool rfl)
                    (Arg.var (BitVec.setWidth 32 rhs), Arg.imm 0, ())) fun p =>
                    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 0, ()))
                      (Expr.jump Js.fst (Arg.imm 1, ()))) m := by
  rw [wp_load]
  refine ⟨rdU32At wmem ovOff, load_wmem_u32_at hInv (by omega) hw64 hOv hm, ?_⟩
  c0_hfast_nogrp
  have hOv4 : ovAddr + 4 = memBase + BitVec.ofNat 64 (ovOff + 4) := by
    rw [hOv, BitVec.add_assoc, BitVec.ofNat_add]; rfl
  rw [wp_load]
  refine ⟨rdU32At wmem (ovOff + 4), load_wmem_u32_at hInv (by omega) hw64 hOv4 hm, ?_⟩
  c0_hfast_nogrp
  have hMaxV : c.max_vars < 2 * dimacsBound := c.hmaxv
  have hMaxV' : c.max_vars < 2 * 2 ^ 28 := by simpa [dimacsBound] using hMaxV
  have hVarsLe : s.core.cur_vars ≤ c.max_vars := hInv.sparseW.1.core_ok.cur_vars_le
  have hV0_30 : (rdU32At wmem ovOff).toNat < 2 ^ 30 := by omega
  have hV1_30 : (rdU32At wmem (ovOff + 4)).toNat < 2 ^ 30 := by omega
  have hSound := commitStep_outK2_sound hRhs hV0_30 hV1_30 hXs
  dsimp only at hSound
  have hv0Bv : BitVec.ofNat 32 (rdU32At wmem ovOff).toNat = rdU32At wmem ovOff :=
    BitVec.eq_of_toNat_eq (by simp)
  have hv1Bv : BitVec.ofNat 32 (rdU32At wmem (ovOff + 4)).toNat = rdU32At wmem (ovOff + 4) :=
    BitVec.eq_of_toNat_eq (by simp)
  let rBv1 : BitVec 32 := if rhs ≠ 0#8 then 0#32 else 1#32
  let rBv2 : BitVec 32 := if rhs ≠ 0#8 then 1#32 else 0#32
  have hrBv1Cases : rBv1 = 0#32 ∨ rBv1 = 1#32 := by dsimp [rBv1]; split <;> simp
  have hrBv2Cases : rBv2 = 0#32 ∨ rBv2 = 1#32 := by dsimp [rBv2]; split <;> simp
  have hrBv1Le : rBv1.toNat ≤ 1 := by
    dsimp [rBv1]; split <;> decide
  have hrBv2Le : rBv2.toNat ≤ 1 := by
    dsimp [rBv2]; split <;> decide
  refine wp_join_group (fun (p_2, ()) m_ => m = m_ ∧ p_2 = rBv1) ?_ fun Js1 hJs1 => ?_
  · rintro _ ⟨p2, ⟨⟩⟩ m_ ⟨rfl, rfl⟩
    c0_hfast_nogrp
    refine wp_join_group (fun (p_7, ()) m_ => m = m_ ∧ p_7 = rBv2) ?_ fun Js2 hJs2 => ?_
    · rintro _ ⟨p7, ⟨⟩⟩ m_ ⟨rfl, rfl⟩
      c0_hfast_nogrp
      refine wp_join_group (fun _ m1 => ∃ s1, FullM6HdrInvW c F0 F_cur ext s1 ∧
          s1.core.cur_level = 0 ∧ s1.core.cur_vars = s.core.cur_vars ∧
          s1.core.fuel.toNat ≤ s.core.fuel.toNat ∧
          (FullM6HdrMem c ext s1 ⋆ wasmMemBytes memBase wmem ⋆ R) m1) ?_ fun Js3 hJs3 => ?_
      · intro _ _ _ ⟨s1, hInv1, hLev1, hVars1, hFuel1, hm1⟩
        c0_hfast_nogrp
        refine wp_join_group (fun _ m2 => ∃ s2, FullM6HdrInvW c F0 F_cur ext s2 ∧
            s2.core.cur_level = 0 ∧ s2.core.cur_vars = s.core.cur_vars ∧
            s2.core.fuel.toNat ≤ s.core.fuel.toNat ∧
            (FullM6HdrMem c ext s2 ⋆ wasmMemBytes memBase wmem ⋆ R) m2) ?_ fun Js4 hJs4 => ?_
        · intro _ _ _ ⟨s2, hInv2, hLev2, hVars2, hFuel2, hm2⟩; c0_hfast
          exact hJ s2 _ hInv2 hLev2 hVars2 hFuel2 hm2
        · have hB2 : (cnfOfClauses F_cur).EntailsClause (cnfClause
              [((rdU32At wmem ovOff <<< 1 ||| 1#32).toNat),
               ((rdU32At wmem (ovOff + 4) <<< 1 ||| rBv2).toNat)]) := by
            simpa [rBv2, hv0Bv, hv1Bv] using hSound.2
          have hL2a : (rdU32At wmem ovOff <<< 1 ||| 1#32).toNat < 2 * s1.core.cur_vars := by
            rw [bv32_shl1_lor_bit _ 1#32 hV0_30 (by decide), hVars1]
            change 2 * (rdU32At wmem ovOff).toNat + 1 < 2 * s.core.cur_vars; omega
          have hL2b : (rdU32At wmem (ovOff + 4) <<< 1 ||| rBv2).toNat < 2 * s1.core.cur_vars := by
            have hsh := bv32_shl1_lor_bit (rdU32At wmem (ovOff + 4)) rBv2 hV1_30 hrBv2Le
            rw [hsh, hVars1]
            rcases hrBv2Cases with h0 | h1
            · rw [h0]; change 2 * (rdU32At wmem (ovOff + 4)).toNat + (0#32).toNat <
                2 * s.core.cur_vars; simp; omega
            · rw [h1]; change 2 * (rdU32At wmem (ovOff + 4)).toNat + (1#32).toNat <
                2 * s.core.cur_vars; simp; omega
          exact vg_commit_add_bin_step_wp hHasB hAddB hInv1 hLev1 hL2a hL2b hB2 hm1
            (fun s2 m2 hInv2 hLev2 hVars2 hFuel2 hm2 => hJs4 () m2 ⟨s2, hInv2, hLev2,
              hVars2.trans hVars1, Nat.le_trans hFuel2 hFuel1, hm2⟩)
            (fun r s2 m2 hInv2 hr hLev2 hFuel2 hU hm2 =>
              hExit r s2 m2 hInv2 hr hLev2 (Nat.le_trans hFuel2 hFuel1) hU hm2)
      · have hB1 : (cnfOfClauses F_cur).EntailsClause (cnfClause
            [((rdU32At wmem ovOff <<< 1).toNat),
             ((rdU32At wmem (ovOff + 4) <<< 1 ||| rBv1).toNat)]) := by
          have hs1 := hSound.1
          simpa [rBv1, hv0Bv, hv1Bv, BitVec.or_zero] using hs1
        have hL1a : (rdU32At wmem ovOff <<< 1).toNat < 2 * s.core.cur_vars := by
          have hsh := bv32_shl1_lor_bit (rdU32At wmem ovOff) 0#32 hV0_30 (by decide)
          rw [BitVec.or_zero] at hsh; rw [hsh]
          change 2 * (rdU32At wmem ovOff).toNat + (0#32).toNat < 2 * s.core.cur_vars; simp; omega
        have hL1b : (rdU32At wmem (ovOff + 4) <<< 1 ||| rBv1).toNat < 2 * s.core.cur_vars := by
          have hsh := bv32_shl1_lor_bit (rdU32At wmem (ovOff + 4)) rBv1 hV1_30 hrBv1Le
          rw [hsh]
          rcases hrBv1Cases with h0 | h1
          · rw [h0]; change 2 * (rdU32At wmem (ovOff + 4)).toNat + (0#32).toNat <
              2 * s.core.cur_vars; simp; omega
          · rw [h1]; change 2 * (rdU32At wmem (ovOff + 4)).toNat + (1#32).toNat <
              2 * s.core.cur_vars; simp; omega
        exact vg_commit_add_bin_step_wp hHasB hAddB hInv hLev hL1a hL1b hB1 hm
          (fun s1 m1 hInv1 hLev1 hVars1 hFuel1 hm1 =>
            hJs3 () m1 ⟨s1, hInv1, hLev1, hVars1, hFuel1, hm1⟩)
          (fun r s1 m1 hInv1 hr hLev1 hFuel1 hU hm1 => hExit r s1 m1 hInv1 hr hLev1 hFuel1 hU hm1)
    · c0_hfast
      · have hbw : (BitVec.setWidth 32 rhs : BitVec 32) ≠ 0#32 := by assumption
        have hne8 : rhs ≠ 0#8 := fun h0 => hbw (by rw [h0]; decide)
        exact hJs2 (1#32, ()) _ ⟨rfl, by simp [rBv2, hne8]⟩
      · have hbw : (BitVec.setWidth 32 rhs : BitVec 32) = 0#32 := by assumption
        have hrLt : rhs.toNat < 2 ^ 8 := rhs.isLt
        have hto := congrArg BitVec.toNat hbw
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hto
        have h0 : rhs = 0#8 := BitVec.eq_of_toNat_eq (by
          rw [Nat.mod_eq_of_lt (by omega : rhs.toNat < 2 ^ 32)] at hto; simp; omega)
        exact hJs2 (0#32, ()) _ ⟨rfl, by simp [rBv2, h0]⟩
  · c0_hfast
    · have hbw : (BitVec.setWidth 32 rhs : BitVec 32) ≠ 0#32 := by assumption
      have hne8 : rhs ≠ 0#8 := fun h0 => hbw (by rw [h0]; decide)
      exact hJs1 (0#32, ()) _ ⟨rfl, by simp [rBv1, hne8]⟩
    · have hbw : (BitVec.setWidth 32 rhs : BitVec 32) = 0#32 := by assumption
      have hrLt : rhs.toNat < 2 ^ 8 := rhs.isLt
      have hto := congrArg BitVec.toNat hbw
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hto
      have h0 : rhs = 0#8 := BitVec.eq_of_toNat_eq (by
        rw [Nat.mod_eq_of_lt (by omega : rhs.toNat < 2 ^ 32)] at hto; simp; omega)
      exact hJs1 (1#32, ()) _ ⟨rfl, by simp [rBv1, h0]⟩

private theorem vg_commit_write_tmp_loop_wp {Γ : Env}
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmem : List UInt8} {memBase ovAddr : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {ovOff outK : Nat} {ovs : List Nat} {m32 outK32 : BitVec 32}
    {cont : Expr Val Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hw64 : wmem.length < 2 ^ 64) (hOvBnd : ovOff + 4 * outK ≤ wmem.length)
    (hOv : ovAddr = memBase + BitVec.ofNat 64 ovOff)
    (hK34 : outK = 3 ∨ outK = 4) (hOutK32 : outK32 = BitVec.ofNat 32 outK)
    (hOvsLen : ovs.length = outK)
    (hOvsGet : ∀ j < outK, ovs[j]?.getD 0 = (rdU32At wmem (ovOff + 4 * j)).toNat)
    (hVars : ∀ v ∈ ovs, v < 2 ^ 30) (hTake : outK ≤ s.core.tmp.length)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hDone : ∀ s' m', FullM6HdrInvW c F0 F_cur ext s' → s'.core.cur_level = s.core.cur_level →
      s'.core.cur_vars = s.core.cur_vars → s'.core.fuel.toNat = s.core.fuel.toNat →
      s'.core.arena = s.core.arena → s'.core.arena_len = s.core.arena_len →
      s'.core.lit_mark = s.core.lit_mark → s'.core.mrk = s.core.mrk →
      s'.core.dense_mode = s.core.dense_mode →
      s'.scratch = s.scratch →
      (s'.core.tmp.take outK).map BitVec.toNat = xorMaskClause ovs m32.toNat →
      (FullM6HdrMem c ext s' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X
      (Expr.group (sig := [[i32]]) (fun Js_1 => Blocks.cons (fun (p_6 : Tup Val [i32]) =>
        Expr.let_ (Op.mk (.cmp CmpOp.ult i32 Ty.bool rfl)
            (Arg.var p_6.fst, Arg.var outK32, ())) fun p_7 =>
          Expr.jnz (Arg.var p_7.fst)
            (Expr.let_ (Op.mk (.zext 32 64) (Arg.var p_6.fst, ())) fun p_8 =>
             Expr.let_ (Op.mk (.mul i64) (Arg.var p_8.fst, Arg.imm 4, ())) fun p_9 =>
             Expr.let_ (Op.mk (.add i64) (Arg.var ovAddr, Arg.var p_9.fst, ())) fun p_10 =>
             Expr.load i32 (Arg.var p_10.fst) fun ld =>
             Expr.let_ (Op.mk (.zext 32 64) (Arg.var p_6.fst, ())) fun p_11 =>
             Expr.let_ (Op.mk (.mul i64) (Arg.var p_11.fst, Arg.imm 4, ())) fun p_12 =>
             Expr.let_ (Op.mk (.add i64) (Arg.var c.pTmp, Arg.var p_12.fst, ())) fun p_13 =>
             Expr.let_ (Op.mk (.shl i32) (Arg.var ld, Arg.imm 1, ())) fun p_14 =>
             Expr.let_ (Op.mk (.lshr i32) (Arg.var m32, Arg.var p_6.fst, ())) fun p =>
             Expr.let_ (Op.mk (.and i32) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
             Expr.let_ (Op.mk (.or i32) (Arg.var p_14.fst, Arg.var p.fst, ())) fun p =>
             Expr.store (t := i32) (Arg.var p.fst) (Arg.var p_13.fst)
               (Expr.let_ (Op.mk (.add i32) (Arg.var p_6.fst, Arg.imm 1, ())) fun p =>
                Expr.jump Js_1.fst (Arg.var p.fst, ())))
            cont) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ())) ) m := by
  have hMaxV : c.max_vars < 2 * dimacsBound := c.hmaxv
  have hMaxV' : c.max_vars < 2 * 2 ^ 28 := by simpa [dimacsBound] using hMaxV
  have hVarsLe : s.core.cur_vars ≤ c.max_vars := hInv.sparseW.1.core_ok.cur_vars_le
  have hTmpLenS : s.core.tmp.length = c.max_vars := hInv.sparseW.1.core_ok.tmp_len_arr
  have hTakeLe : outK ≤ s.core.tmp.length := hTake
  refine wp_while_state (ts := [i32]) (fun st : FullState × Nat => (BitVec.ofNat 32 st.2, ()))
    (fun st => outK - st.2)
    (fun st mCur =>
      FullM6HdrInvW c F0 F_cur ext st.1 ∧
      st.1.core.cur_level = s.core.cur_level ∧
      st.1.core.cur_vars = s.core.cur_vars ∧
      st.1.core.fuel.toNat = s.core.fuel.toNat ∧
      st.1.core.arena = s.core.arena ∧
      st.1.core.arena_len = s.core.arena_len ∧
      st.1.core.lit_mark = s.core.lit_mark ∧
      st.1.core.mrk = s.core.mrk ∧
      st.1.core.dense_mode = s.core.dense_mode ∧
      st.1.scratch = s.scratch ∧
      st.2 ≤ outK ∧
      st.1.core.tmp.length = s.core.tmp.length ∧
      (∀ j < st.2, st.1.core.tmp[j]?.getD 0#32 =
        ((BitVec.ofNat 32 (ovs[j]?.getD 0) <<< 1) ||| ((m32 >>> j) &&& 1#32))) ∧
      (FullM6HdrMem c ext st.1 ⋆ wasmMemBytes memBase wmem ⋆ R) mCur) ?_ ?_
  · intro Jk hJk
    c0_hfast
    exact hJk (s, 0) m ⟨hInv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Nat.zero_le _, rfl, fun _ h => by omega, hm⟩
  · rintro Jk ⟨sCur, k⟩ mCur
      ⟨hInvCur, hLevCur, hVarsCur, hFuelCur, hArenaCur, hAlenCur, hLmCur, hMrkCur,
        hDenseCur, hScrCur, hKLe, hTmpLenCur, hValsCur, hmCur⟩ hRec
    dsimp only at *
    rw [hOutK32]
    c0_hfast_nogrp
    · have hk32 : k < 2 ^ 32 := by omega
      have hOutK32Lt : outK < 2 ^ 32 := by omega
      have hKLt : k < outK := by
        have hC : k % 2 ^ 32 < outK % 2 ^ 32 := by assumption
        rw [Nat.mod_eq_of_lt hk32, Nat.mod_eq_of_lt hOutK32Lt] at hC
        exact hC
      have hOvKAddr : ovAddr + BitVec.setWidth 64 (BitVec.ofNat 32 k) * 4 =
          memBase + BitVec.ofNat 64 (ovOff + 4 * k) := by
        rw [hOv, BitVec.add_assoc, BitVec.ofNat_add]
        congr 1; apply BitVec.eq_of_toNat_eq
        simp [Nat.mul_comm]
      rw [wp_load]
      refine ⟨rdU32At wmem (ovOff + 4 * k),
        load_wmem_u32_at hInvCur (by omega) hw64 hOvKAddr hmCur, ?_⟩
      c0_hfast_nogrp
      have hkTmp : (BitVec.ofNat 32 k).toNat < sCur.core.tmp.length := by
        simp; omega
      have hmFull := m6Wasm_to_full hmCur
      c0_hfast
      have hIdx64 : (BitVec.setWidth 64 (BitVec.ofNat 32 k)).toNat = k := by simp
      have hMod32 : (BitVec.ofNat 32 k).toNat % 32 = k := by
        simp [Nat.mod_eq_of_lt (by omega : k < 32)]
      let vK : BitVec 32 :=
        rdU32At wmem (ovOff + 4 * k) <<< 1#32 ||| m32 >>> k &&& 1#32
      let sNext : FullState :=
        { sCur with core := { sCur.core with tmp := sCur.core.tmp.set k vK } }
      have hmNext : (FullM6HdrMem c ext sNext ⋆ wasmMemBytes memBase wmem ⋆ R) m := by
        have hm0 : (FullMem c sNext ⋆
            (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ wasmMemBytes memBase wmem ⋆ R)) m := by
          simpa [sNext, vK, hIdx64, hMod32] using hm
        exact full_to_m6Wasm hm0
      have hTmpNext : sNext.core.tmp.length = s.core.tmp.length := by
        simp [sNext, hTmpLenCur]
      have hInvNext : FullM6HdrInvW c F0 F_cur ext sNext :=
        fullM6HdrInvW_set_tmp hInvCur (by rw [← hTmpLenS]; exact hTmpNext)
      have hValsNext : ∀ j < k + 1,
          sNext.core.tmp[j]?.getD 0#32 =
            BitVec.ofNat 32 (ovs[j]?.getD 0) <<< 1 ||| m32 >>> j &&& 1#32 := by
        intro j hj
        by_cases hjk : j < k
        · simpa [sNext, List.getElem?_set_ne (by omega : k ≠ j)] using hValsCur j hjk
        · have hjeq : j = k := by omega
          rw [hjeq]
          have hkLen : k < sCur.core.tmp.length := by omega
          have hSet : sNext.core.tmp[k]? = some vK := by
            simp [sNext, hkLen]
          rw [hSet]
          simp only [Option.getD_some, vK]
          have hRd : rdU32At wmem (ovOff + 4 * k) = BitVec.ofNat 32 (ovs[k]?.getD 0) := by
            apply BitVec.eq_of_toNat_eq
            simp [hOvsGet k hKLt]
          rw [hRd]; rfl
      have hk1bv : BitVec.ofNat 32 k + 1 = BitVec.ofNat 32 (k + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 32)]
      rw [hk1bv]
      exact hRec (sNext, k + 1) _ (by omega) ⟨hInvNext, hLevCur, hVarsCur, hFuelCur, hArenaCur,
        hAlenCur, hLmCur, hMrkCur, hDenseCur, hScrCur, by omega, hTmpNext, hValsNext, hmNext⟩
    · have hOutK32Lt : outK < 2 ^ 32 := by omega
      have hk32 : k < 2 ^ 32 := by omega
      have hkGe : outK ≤ k := by
        have hNot : ¬ k % 2 ^ 32 < outK % 2 ^ 32 := by assumption
        rw [Nat.mod_eq_of_lt hk32, Nat.mod_eq_of_lt hOutK32Lt] at hNot; omega
      have hkEq : k = outK := by omega
      subst hkEq
      have hEq := commitStep_mask_clause_eq hOvsLen hVars (by omega) hValsCur
      exact hDone sCur mCur hInvCur hLevCur hVarsCur hFuelCur hArenaCur hAlenCur
        hLmCur hMrkCur hDenseCur hScrCur hEq hmCur

private theorem xorMaskClause_vars_eq {vs : List Nat} {mask : Nat} :
    (xorMaskClause vs mask).map (· / 2) = vs := by
  unfold xorMaskClause mkLit
  apply List.ext_getElem
  · simp
  · intro i hi1 hi
    simp only [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hi, Option.getD_some]
    split <;> omega

private theorem xorMaskClause_lits_lt {vs : List Nat} {mask n : Nat}
    (hv : ∀ v ∈ vs, v < n) : ∀ l ∈ xorMaskClause vs mask, l < 2 * n := by
  unfold xorMaskClause mkLit
  intro l hl
  simp only [List.mem_map, List.mem_range] at hl
  rcases hl with ⟨j, hj, rfl⟩
  have hvn : vs[j]?.getD 0 < n := by
    rw [List.getElem?_eq_getElem hj]
    exact hv _ (List.getElem_mem hj)
  split <;> omega

public theorem vg_commit_case_clause_loop_wp {Γ : Env}
    (hHasT : Γ.Has "kissat_has_ternary" fullHasTernarySpec)
    (hAddC : Γ.Has "kissat_new_clause" Kissat.Proof.Clause.Spec.fullAddClauseSpec)
    (hPop : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmem : List UInt8} {memBase ovAddr : BitVec 64} {R : Mem 64 → Prop}
    {ovOff outK : Nat} {ovs : List Nat} {rhs : BitVec 8}
    {outK32 limit32 rhs32 : BitVec 32} {m : Mem 64}
    {J : Cont []} {Q : Post [i64]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s) (hLev : s.core.cur_level = 0)
    (hw64 : wmem.length < 2 ^ 64) (hOvBnd : ovOff + 4 * outK ≤ wmem.length)
    (hOv : ovAddr = memBase + BitVec.ofNat 64 ovOff)
    (hK34 : outK = 3 ∨ outK = 4) (hRhs : rhs.toNat ≤ 1)
    (hOutK32 : outK32 = BitVec.ofNat 32 outK)
    (hLim32 : limit32 = 1#32 <<< (outK32.toNat % 32))
    (hRhs32 : rhs32 = BitVec.setWidth 32 rhs)
    (hOvsLen : ovs.length = outK)
    (hOvsGet : ∀ j < outK, ovs[j]?.getD 0 = (rdU32At wmem (ovOff + 4 * j)).toNat)
    (hPw : ovs.Pairwise (· < ·)) (hVars : ∀ v ∈ ovs, v < s.core.cur_vars)
    (hXs : XorVarsSound (cnfOfClauses F_cur) ovs (rhs == 1#8))
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hJ : ∀ s' m', FullM6HdrInvW c F0 F_cur ext s' → s'.core.cur_level = 0 →
      s'.core.cur_vars = s.core.cur_vars → s'.core.fuel.toNat ≤ s.core.fuel.toNat →
      (FullM6HdrMem c ext s' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → J () m')
    (hk1 : ∀ ext' s' m', FullM6HdrInv c F0 ext' s' → s'.core.cur_level = 0 →
      s'.core.fuel.toNat ≤ s.core.fuel.toNat →
      (FullM6HdrMem c ext' s' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun Js =>
          Blocks.cons
            (fun (p : Tup Val [i32]) =>
              Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                  (Arg.var p.fst, Arg.var limit32, ())⟩ fun p_1 =>
                Expr.jnz (Arg.var p_1.fst)
                  (Expr.group (sig := [[]])
                    (fun _Js_1 =>
                      Blocks.cons
                        (fun (_ : Tup Val []) =>
                          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
                          Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
                          Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p.fst, ())⟩ fun p =>
                          Expr.jump Js.fst (Arg.var p.fst, ()))
                        Blocks.nil)
                    fun Js =>
                    Expr.call (as := [i32]) (bs := [i32]) "vg_popcnt32" (Arg.var p.fst, ())
                      fun p_2 =>
                      Expr.let_ ⟨OpCode.and i32, (Arg.var p_2.fst, Arg.imm 1, ())⟩ fun p_3 =>
                      Expr.let_ ⟨OpCode.xor i32, (Arg.var rhs32, Arg.imm 1, ())⟩ fun p_4 =>
                      Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                          (Arg.var p_3.fst, Arg.var p_4.fst, ())⟩ fun p_5 =>
                        Expr.jnz (Arg.var p_5.fst)
                          (Expr.group (sig := [[i32]])
                            (fun Js_1 =>
                              Blocks.cons
                                (fun (p_6 : Tup Val [i32]) =>
                                  Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                                      (Arg.var p_6.fst, Arg.var outK32, ())⟩ fun p_7 =>
                                    Expr.jnz (Arg.var p_7.fst)
                                      (Expr.let_ ⟨OpCode.zext 32 64,
                                        (Arg.var p_6.fst, ())⟩ fun p_8 =>
                                      Expr.let_ ⟨OpCode.mul i64, (Arg.var p_8.fst, Arg.imm 4, ())⟩
                                        fun p_9 =>
                                      Expr.let_ ⟨OpCode.add i64,
                                        (Arg.var ovAddr, Arg.var p_9.fst, ())⟩
                                        fun p_10 =>
                                      Expr.load i32 (Arg.var p_10.fst) fun ld =>
                                      Expr.let_ ⟨OpCode.zext 32 64,
                                        (Arg.var p_6.fst, ())⟩ fun p_11 =>
                                      Expr.let_ ⟨OpCode.mul i64, (Arg.var p_11.fst, Arg.imm 4, ())⟩
                                        fun p_12 =>
                                      Expr.let_ ⟨OpCode.add i64,
                                        (Arg.var c.pTmp, Arg.var p_12.fst, ())⟩
                                        fun p_13 =>
                                      Expr.let_ ⟨OpCode.shl i32,
                                        (Arg.var ld, Arg.imm 1, ())⟩ fun p_14 =>
                                      Expr.let_ ⟨OpCode.lshr i32,
                                        (Arg.var p.fst, Arg.var p_6.fst, ())⟩
                                        fun p =>
                                      Expr.let_ ⟨OpCode.and i32,
                                        (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
                                      Expr.let_ ⟨OpCode.or i32,
                                        (Arg.var p_14.fst, Arg.var p.fst, ())⟩
                                        fun p =>
                                      Expr.store (t := i32) (Arg.var p.fst) (Arg.var p_13.fst)
                                        (Expr.let_ ⟨OpCode.add i32,
                                          (Arg.var p_6.fst, Arg.imm 1, ())⟩
                                          fun p => Expr.jump Js_1.fst (Arg.var p.fst, ())))
                                      (Expr.group (sig := [[.bool]])
                                        (fun _Js_2 =>
                                          Blocks.cons
                                            (fun (p : Tup Val [.bool]) =>
                                              Expr.group (sig := [[]])
                                                (fun _Js_3 =>
                                                  Blocks.cons
                                                    (fun (_ : Tup Val []) => Expr.jump Js.fst ())
                                                    Blocks.nil)
                                                fun Js =>
                                                Expr.jnz (Arg.var p.fst)
                                                  (Expr.jump Js.fst ())
                                                  (Expr.call (as := [i64, i32, i32, .bool])
                                                    (bs := [i64])
                                                    "kissat_new_clause"
                                                    (Arg.var c.hdr, Arg.var outK32, Arg.var outK32,
                                                      Arg.imm false, ())
                                                    fun p =>
                                                    Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                                        (Arg.var p.fst, Arg.imm 4294967295, ())⟩
                                                      fun p =>
                                                      Expr.jnz (Arg.var p.fst)
                                                        (Expr.ret (Arg.imm (t := i64) 1, ()))
                                                        (Expr.jump Js.fst ())))
                                            Blocks.nil)
                                        fun Js =>
                                        Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                                            (Arg.var outK32, Arg.imm 3, ())⟩ fun p =>
                                          Expr.jnz (Arg.var p.fst)
                                            (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p =>
                                            Expr.let_ ⟨OpCode.mul i64,
                                              (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
                                            Expr.let_ ⟨OpCode.add i64,
                                              (Arg.var c.pTmp, Arg.var p.fst, ())⟩
                                              fun p =>
                                            Expr.load i32 (Arg.var p.fst) fun ld =>
                                            Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p =>
                                            Expr.let_ ⟨OpCode.mul i64,
                                              (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
                                            Expr.let_ ⟨OpCode.add i64,
                                              (Arg.var c.pTmp, Arg.var p.fst, ())⟩
                                              fun p =>
                                            Expr.load i32 (Arg.var p.fst) fun ld_1 =>
                                            Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 2, ())⟩ fun p =>
                                            Expr.let_ ⟨OpCode.mul i64,
                                              (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
                                            Expr.let_ ⟨OpCode.add i64,
                                              (Arg.var c.pTmp, Arg.var p.fst, ())⟩
                                              fun p =>
                                            Expr.load i32 (Arg.var p.fst) fun ld_2 =>
                                            Expr.call (as := [i64, i32, i32, i32]) (bs := [.bool])
                                              "kissat_has_ternary"
                                              (Arg.var c.hdr, Arg.var ld, Arg.var ld_1,
                                                Arg.var ld_2, ())
                                              fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
                                            (Expr.jump Js.fst (Arg.imm false, ()))))
                                Blocks.nil)
                            fun Js => Expr.jump Js.fst (Arg.imm 0, ()))
                          (Expr.jump Js.fst ()))
                  (Expr.jump J ()))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ())) m := by
  have hMaxV : c.max_vars < 2 * Kissat.Ref.dimacsBound := c.hmaxv
  have hMaxV' : c.max_vars < 2 * 2 ^ 28 := by simpa [Kissat.Ref.dimacsBound] using hMaxV
  have hVarsLe : s.core.cur_vars ≤ c.max_vars := hInv.sparseW.1.core_ok.cur_vars_le
  have hTmpLenS : s.core.tmp.length = c.max_vars := hInv.sparseW.1.core_ok.tmp_len_arr
  have hTakeS : outK ≤ s.core.tmp.length := by
    have := pairwise_lt_len_le hPw hVars; rw [hOvsLen] at this; omega
  have hLimVal : limit32 = BitVec.ofNat 32 (2 ^ outK) := by
    rw [hLim32, hOutK32]; rcases hK34 with rfl | rfl <;> decide
  refine wp_while_state (ts := [i32]) (fun st : FullState × Nat => (BitVec.ofNat 32 st.2, ()))
    (fun st => 2 ^ outK - st.2)
    (fun st mCur =>
      FullM6HdrInvW c F0 F_cur ext st.1 ∧
      st.1.core.cur_level = 0 ∧
      st.1.core.cur_vars = s.core.cur_vars ∧
      st.1.core.fuel.toNat ≤ s.core.fuel.toNat ∧
      st.2 ≤ 2 ^ outK ∧
      (FullM6HdrMem c ext st.1 ⋆ wasmMemBytes memBase wmem ⋆ R) mCur) ?_ ?_
  · intro Jm hJm
    c0_hfast
    exact hJm (s, 0) m ⟨hInv, hLev, rfl, Nat.le_refl _, Nat.zero_le _, hm⟩
  · rintro Jm ⟨sCur, mIdx⟩ mCur ⟨hInvCur, hLevCur, hVarsCur, hFuelCur, hMLe, hmCur⟩ hRec
    dsimp only at *
    rw [hLimVal]
    c0_hfast_nogrp
    · have hmLt : mIdx < 2 ^ outK := by
        have h2k : 2 ^ outK ≤ 16 := by rcases hK34 with rfl | rfl <;> decide
        have hm32 : mIdx < 2 ^ 32 := by omega
        have hk32 : 2 ^ outK < 2 ^ 32 := by omega
        have hC : mIdx % 2 ^ 32 < (2 ^ outK) % 2 ^ 32 := by assumption
        rw [Nat.mod_eq_of_lt hm32, Nat.mod_eq_of_lt hk32] at hC
        exact hC
      have hmFin : mIdx < 32 := by
        have h2k : 2 ^ outK ≤ 16 := by rcases hK34 with rfl | rfl <;> decide
        omega
      refine wp_join_state (ts := []) (fun _ : Unit => ())
        (fun _ mJ =>
          ∃ sJ, FullM6HdrInvW c F0 F_cur ext sJ ∧ sJ.core.cur_level = 0 ∧
            sJ.core.cur_vars = s.core.cur_vars ∧ sJ.core.fuel.toNat ≤ s.core.fuel.toNat ∧
            (FullM6HdrMem c ext sJ ⋆ wasmMemBytes memBase wmem ⋆ R) mJ) ?_ ?_
      · intro _ _ mJ ⟨sJ, hInvJ, hLevJ, hVarsJ, hFuelJ, hmJ⟩
        c0_hfast
        have hm1 : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 mIdx) + 1) =
            BitVec.ofNat 32 (mIdx + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt (by omega : mIdx + 1 < 2 ^ 32)]
        rw [hm1]
        exact hRec (sJ, mIdx + 1) mJ (by omega) ⟨hInvJ, hLevJ, hVarsJ, hFuelJ, by omega, hmJ⟩
      · intro Js hJs
        refine wp_call_of_spec (as := [i32]) (bs := [i32]) _ _ ?_
        refine hPop _ _ _ _ ?_
        dsimp only [vgPopcnt32Spec]
        c0_hfast_nogrp
        · have hParEq : (swarPopcnt32 (BitVec.ofNat 32 mIdx) &&& 1#32 == 1#32) = !(rhs == 1#8) := by
            have hEq : swarPopcnt32 (BitVec.ofNat 32 mIdx) &&& 1 = rhs32 ^^^ 1 := by assumption
            rw [hRhs32] at hEq
            have h01 : rhs.toNat = 0 ∨ rhs.toNat = 1 := by omega
            rcases h01 with h0 | h1
            · have hr0 : rhs = 0#8 := BitVec.eq_of_toNat_eq (by simpa using h0)
              subst hr0
              have h1v : swarPopcnt32 (BitVec.ofNat 32 mIdx) &&& 1#32 = 1#32 := by
                simpa using hEq
              simp [h1v]
            · have hr1 : rhs = 1#8 := BitVec.eq_of_toNat_eq (by simpa using h1)
              subst hr1
              have h0v : swarPopcnt32 (BitVec.ofNat 32 mIdx) &&& 1#32 = 0#32 := by
                simpa using hEq
              simp [h0v]
          have hPar5 := swarPopcnt32_and1_eq_maskParity5 ⟨mIdx, hmFin⟩
          have hParK : maskParity ovs.length mIdx = !(rhs == 1#8) := by
            rw [hOvsLen, ← maskParity_5_eq_of_lt hK34 hmLt, ← hPar5, hParEq]
          have hm32ToNat : (BitVec.ofNat 32 mIdx).toNat = mIdx := by simp
          have hEnt : (cnfOfClauses F_cur).EntailsClause
              (cnfClause (xorMaskClause ovs mIdx)) :=
            entails_xorMaskClause_of_xorVarsSound hXs hParK
          have hVarsCur' : ∀ v ∈ ovs, v < 2 ^ 30 := fun v hv => by have := hVars v hv; omega
          have hTakeCur : outK ≤ sCur.core.tmp.length := by
            rw [hInvCur.sparseW.1.core_ok.tmp_len_arr, ← hTmpLenS]; exact hTakeS
          refine vg_commit_write_tmp_loop_wp hInvCur hw64 hOvBnd hOv hK34 hOutK32 hOvsLen
            hOvsGet hVarsCur' hTakeCur hmCur ?_
          intro sTmp mTmp hInvTmp hLevTmp hVarsTmp hFuelTmp _ _ _ _ _ _ hTmpMap hmTmp
          have hLevTmp0 : sTmp.core.cur_level = 0 := by omega
          have hVarsTmpEq : sTmp.core.cur_vars = s.core.cur_vars := by omega
          have hFuelTmpLe : sTmp.core.fuel.toNat ≤ s.core.fuel.toNat := by omega
          rw [hm32ToNat] at hTmpMap
          refine wp_join_state (ts := [.bool]) (fun b : Bool => (b, ()))
            (fun _ mB =>
              FullM6HdrInvW c F0 F_cur ext sTmp ∧
              (FullM6HdrMem c ext sTmp ⋆ wasmMemBytes memBase wmem ⋆ R) mB) ?_ ?_
          · intro found _ mB ⟨hInvB, hmB⟩
            refine wp_join_state (ts := []) (fun _ : Unit => ())
              (fun _ mJ =>
                ∃ sJ, FullM6HdrInvW c F0 F_cur ext sJ ∧ sJ.core.cur_level = 0 ∧
                  sJ.core.cur_vars = s.core.cur_vars ∧ sJ.core.fuel.toNat ≤ s.core.fuel.toNat ∧
                  (FullM6HdrMem c ext sJ ⋆ wasmMemBytes memBase wmem ⋆ R) mJ) ?_ ?_
            · intro _ _ mJ ⟨sJ, hInvJ, hLevJ, hVarsJ, hFuelJ, hmJ⟩
              c0_hfast
              exact hJs () mJ ⟨sJ, hInvJ, hLevJ, hVarsJ, hFuelJ, hmJ⟩
            · intro Js3 hJs3
              c0_hfast
              · exact hJs3 () mB ⟨sTmp, hInvB, hLevTmp0, hVarsTmpEq, hFuelTmpLe, hmB⟩
              · refine wp_call_of_spec (as := [i64, i32, i32, .bool]) (bs := [i64]) _ _ ?_
                have hLenK : outK32.toNat = outK := by rw [hOutK32]; simp
                have hTakeBnd : outK32.toNat ≤ c.max_vars := by
                  rw [hLenK, ← hTmpLenS]; exact hTakeS
                refine hAddC _ _ _ _ ⟨c, F0, F_cur, sTmp,
                  m6ExtMem (m6ExtAddr c.hdr) ext ⋆ wasmMemBytes memBase wmem ⋆ R,
                  rfl, hInvB.sparseW.1, hInvB.sparseW.2.1, hInvB.sparseW.2.2.2.2.2,
                  hTakeBnd, ?_, m6Wasm_to_full hmB, ?_⟩
                · intro _
                  dsimp only [Arg.val]; rw [hLenK]
                  refine ⟨?_, ?_, ?_⟩
                  · intro l hl
                    rw [hTmpMap] at hl
                    have := xorMaskClause_lits_lt hVars l hl
                    omega
                  · have hMapDiv : (List.take outK sTmp.core.tmp).map (fun x => x.toNat / 2) =
                        (xorMaskClause ovs mIdx).map (· / 2) := by
                      rw [← hTmpMap, List.map_map]; rfl
                    rw [hMapDiv, xorMaskClause_vars_eq]
                    exact hPw.imp (fun {a b} h => Nat.ne_of_lt h)
                  · rw [hTmpMap]; exact hEnt
                · have hNotLt2 : ¬ outK32.toNat < 2 := by omega
                  have hNotEq2 : ¬ outK32.toNat = 2 := by omega
                  simp only [Arg.val, hNotLt2, hNotEq2, ↓reduceIte]
                  intro r arena' alen' wvec' wstk' wlen' wusable' fred' ni' nr' wsort' m'
                    _ hLen' hWit' hSub hNodup' _ hm'
                  let s' : FullState := {
                    core := { sTmp.core with
                      arena_len := alen', wlen := wlen', wusable := wusable',
                      first_reducible := fred', num_irred := ni', num_redundant := nr',
                      wvec := wvec', arena := arena', wstk := wstk' },
                    scratch := { sTmp.scratch with wsort := wsort' } }
                  have hmW' := full_to_m6Wasm (R := R) (memBase := memBase) (wmem := wmem) hm'
                  have hInv' : FullM6HdrInvW c F0 F_cur ext s' :=
                    fullM6HdrInvW_after_clause hInvB hLen' hWit' rfl rfl
                      (hNodup' hInvB.sparseW.2.2.2.1)
                      (by unfold FullExtScratchPres ScratchModifies.extPres; simp [s'])
                      hSub hInvB.sparseW.2.2.2.2.2
                  c0_hfast
                  · exact hk1 ext s' m' hInv'.toInv hLevTmp0 hFuelTmpLe hmW'
                  · exact hJs3 () m' ⟨s', hInv', hLevTmp0, hVarsTmpEq, hFuelTmpLe, hmW'⟩
          · intro Js2 hJs2
            c0_hfast
            · have hK3 : outK = 3 := by
                have hc3 : outK32 = 3#32 := by assumption
                rw [hOutK32] at hc3
                have := congrArg BitVec.toNat hc3
                simp at this
                exact this
              have hmTmpFull := m6Wasm_to_full hmTmp
              have hLen3 : 3 ≤ sTmp.core.tmp.length := by
                rw [hInvTmp.sparseW.1.core_ok.tmp_len_arr, ← hTmpLenS]; omega
              have hLoad0 : loadVal mTmp i32 (c.pTmp + BitVec.ofNat 64 0 * 4) =
                  some sTmp.core.tmp[0] := by
                simpa using load_full_tmp (i := 0) (by omega) hmTmpFull
              have hLoad1 : loadVal mTmp i32 (c.pTmp + BitVec.ofNat 64 1 * 4) =
                  some sTmp.core.tmp[1] := by
                simpa using load_full_tmp (i := 1) (by omega) hmTmpFull
              rw [wp_load]; refine ⟨sTmp.core.tmp[0], hLoad0, ?_⟩
              c0_hfast
              rw [wp_load]; refine ⟨sTmp.core.tmp[1], hLoad1, ?_⟩
              c0_hfast
              dsimp only
              have hla : sTmp.core.tmp[0].toNat < 2 * sTmp.core.cur_vars := by
                have h0take : 0 < (List.take outK sTmp.core.tmp).length := by simp; omega
                have hMem0 : sTmp.core.tmp[0] ∈ List.take outK sTmp.core.tmp := by
                  simpa using List.getElem_mem h0take
                have h0mem : sTmp.core.tmp[0].toNat ∈
                    List.map BitVec.toNat (List.take outK sTmp.core.tmp) :=
                  List.mem_map.mpr ⟨sTmp.core.tmp[0], hMem0, rfl⟩
                rw [hTmpMap] at h0mem
                have := xorMaskClause_lits_lt hVars _ h0mem
                omega
              refine vg_full_has_ternary_step hHasT hInvTmp hLevTmp0 hla hmTmp ?_
              intro ok _
              c0_hfast
              exact hJs2 ok mTmp ⟨hInvTmp, hmTmp⟩
            · exact hJs2 false mTmp ⟨hInvTmp, hmTmp⟩
        · exact hJs () mCur ⟨sCur, hInvCur, hLevCur, hVarsCur, hFuelCur, hmCur⟩
    · have h2k : 2 ^ outK ≤ 16 := by rcases hK34 with rfl | rfl <;> decide
      have hm32 : mIdx < 2 ^ 32 := by omega
      have hk32 : 2 ^ outK < 2 ^ 32 := by omega
      have hNot : ¬ mIdx % 2 ^ 32 < (2 ^ outK) % 2 ^ 32 := by assumption
      rw [Nat.mod_eq_of_lt hm32, Nat.mod_eq_of_lt hk32] at hNot
      exact hJ sCur mCur hInvCur hLevCur hVarsCur hFuelCur hmCur


end LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp7
