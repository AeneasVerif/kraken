/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_popcnt32
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.CommitDeps
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_binary
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_ternary
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# Case-Branch & Tail WP Lemmas for `vibesat_commit_vxg1`
(`Proofs.XorGaussWasm.CommitCases`)

FrameCalc V2 sub-proofs for:
1. `vg_commit_tail_wp`: post-loop `kissat_search_propagate` and `unassigned == 0` check.
2. `vg_commit_case_unit_wp`: `out_k = 1` unit assignment via `prep_assignUnit_call`.
3. `vg_commit_case_bin_wp`: `out_k = 2` binary pair insertion via `prep_hasBinary_call` +
   `prep_addBin_call`.
4. `vg_commit_case_clause_loop_wp`: `out_k ∈ {3, 4}` XOR parity-clause loop via
   `vg_popcnt32`, `tmp_lits` write loop, `prep_hasTernary_call`, and `prep_newClause_call`.

Zero `Proof.*` imports, zero hub imports, zero `public section`, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

/-! ## 1. Post-Loop `kissat_search_propagate` Tail -/

c0_subexpr! vgCommitTailSub from Part2.vibesat_commit_vxg1_body at
  [letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, loadSkip 1, body 0, letSkip 1, jnzF]

public theorem vg_commit_tail_wp {Γ : Env}
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp memBase : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64),
      M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
      ArrLensOk h' preprocessArrs vs' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
      h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
      (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
      (SearchPrepMem hp h' ext' vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (vgCommitTailSub hp) m := by
  refine wp_join_group (fun (_ : Tup Val []) mJ =>
      ∃ hJ extJ vsJ, M6Geom hp extJ ∧ h.CfgEq hJ ∧ SearchHdrBounds hJ ∧
        ArrLensOk hJ preprocessArrs vsJ ∧ SearchSparseInvW F0 F_cur hJ vsJ ∧
        hJ.cur_level = 0#64 ∧ hJ.fuel.toNat ≤ h.fuel.toNat ∧
        (SearchPrepMem hp hJ extJ vsJ ⋆ wasmMemBytes memBase wmem ⋆ R) mJ) ?_ ?_
  · intro _ _ mJ ⟨hJ, extJ, vsJ, hm6J, hcJ, hbJ, hlJ, hswJ, hclJ, hflJ, hmJ⟩
    peel_blocks
    have hm0J := hmJ
    unfold SearchPrepMem FullHdr.At at hm0J
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hk 10#64 hJ extJ vsJ mJ hm6J hcJ hbJ hlJ (.inr (.inr (.inl rfl)))
            hclJ hflJ (fun hc => absurd hc (by decide)) (fun hc => absurd hc (by decide))
            (fun _ => hswJ.extend_len_le) hmJ
      · ftactic =>
          exact hk 1#64 hJ extJ vsJ mJ hm6J hcJ hbJ hlJ (.inr (.inl rfl))
            hclJ hflJ (fun hc => absurd hc (by decide)) (fun _ => ⟨⟨F_cur, hswJ⟩, hclJ⟩)
            (fun hc => absurd hc (by decide)) hmJ
  · intro J hJ
    have hm0 := hm
    unfold SearchPrepMem FullHdr.At at hm0
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_call_of_spec _ _ (hProp (hp, ()) m _ X
            ⟨F0, F_cur, h, ext, vs, wasmMemBytes memBase wmem ⋆ R,
              hx.geom, hx.bounds, hx.lens, hx.inv, (by fperm hm), ?_⟩)
          intro r h' ext' vs' m' hm6' hc' hb' hl' hw' _ hcl' hfl' _ _ hr' _ hr1 _ hm'
          have hcl0' : h'.cur_level = 0#64 := hcl'.trans hx.level0
          have hm'' : (SearchPrepMem hp h' ext' vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' := by
            fperm hm'
          have hm0'' := hm''
          unfold SearchPrepMem FullHdr.At at hm0''
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hr1eq : r = 1#64 := by assumption
                have ⟨_, _, hconfl⟩ := hr1 hr1eq
                have hF0U := level0_unsat_of_conflict hw' hcl0' hconfl
                have hinc := xgHdrInv_set_inconsistent_bounds
                  (F0 := F0) (F_cur := F_cur) (hp := hp) (h := h') (ext := ext') (vs := vs')
                  ⟨hm6', hb', hl', hw', hcl0'⟩
                exact hk 20#64 (h'.set_inconsistent 1#64) ext' vs' _ hm6'
                  (FullHdr.CfgEq.trans hc' hinc.1) hinc.2.1 hinc.2.2.1 (.inr (.inr (.inr rfl)))
                  hinc.2.2.2.1 (by rw [hinc.2.2.2.2]; exact hfl') (fun _ => hF0U)
                  (fun hc => absurd hc (by decide)) (fun hc => absurd hc (by decide))
                  (by
                    rw [← ArrSet.congr_hdr hinc.1,
                      show swpSchedRegion (h'.set_inconsistent 1#64) = swpSchedRegion h' from rfl]
                    fperm)
            · ftactic =>
                exact hk 0#64 h' ext' vs' m' hm6' hc' hb' hl' (.inl rfl) hcl0' hfl'
                  (fun hc => absurd hc (by decide)) (fun hc => absurd hc (by decide))
                  (fun hc => absurd hc (by decide)) hm''
            · ftactic =>
                exact ⟨h', ext', vs', hm6', hc', hb', hl', hw', hcl0', hfl', hm''⟩
      · ftactic =>
          exact ⟨h, ext, vs, hx.geom, rfl, hx.bounds, hx.lens, hx.inv, hx.level0,
            Nat.le_refl _, hm⟩

/-! ## 2. `out_k = 1` Unit Case -/

c0_subexpr! vgCommitUnitSub from Part2.vibesat_commit_vxg1_body at
  [letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, loadSkip 1, body 0,
   letSkip 1, jnzT, letSkip 3, loadSkip 1, letSkip 3, loadSkip 1,
   letSkip 2, loadSkip 1, letSkip 2, loadSkip 1, letSkip 2, loadSkip 1,
   letSkip 1, entry, letSkip 1, jnzT, letSkip 1, jnzT, letSkip 4, entry, letSkip 1, jnzT]

public theorem vg_commit_case_unit_wp {Γ : Env}
    (hAddU : Γ.Has "kissat_assign_unit" assignUnitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp memBase ovAddr : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem : List UInt8} {R : Mem 64 → Prop} {ovOff : Nat} {rhs : BitVec 8}
    {m : Mem 64} {J : Cont []} {Q : Post [i64]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hw64 : wmem.length < 2 ^ 64) (hOvBnd : ovOff + 4 ≤ wmem.length)
    (hOv : ovAddr = memBase + BitVec.ofNat 64 ovOff) (hRhs : rhs.toNat ≤ 1)
    (hVarLt : (rdU32At wmem ovOff).toNat < h.cur_vars.toNat)
    (hXs : XorVarsSound (cnfOfClauses F_cur) [(rdU32At wmem ovOff).toNat] (rhs == 1#8))
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hJ : ∀ h' vs' m', h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.fuel = h.fuel →
      XgHdrInv F0 F_cur hp h' ext vs' →
      (SearchPrepMem hp h' ext vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → J () m')
    (hk20 : ∀ h' ext' vs' m', h.CfgEq h' → SearchHdrBounds h' →
      ArrLensOk h' preprocessArrs vs' → h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat →
      M6Geom hp ext' → F0.Unsat →
      (SearchPrepMem hp h' ext' vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → Q (20#64, ()) m') :
    wp Γ Q X
      (vgCommitUnitSub hp (BitVec.setWidth 32 rhs) ovAddr (J, ())) m := by
  subst hOv
  have hMaxV : h.max_vars.toNat < 2 * dimacsBound := hx.bounds.dense.max_vars_lt
  have hMaxV' : h.max_vars.toNat < 2 * 2 ^ 28 := by simpa [dimacsBound] using hMaxV
  have hVarsLe : h.cur_vars.toNat ≤ h.max_vars.toNat := hx.bounds.dense.cur_vars_le
  have hV30 : (rdU32At wmem ovOff).toNat < 2 ^ 30 := by omega
  have hBit : (BitVec.setWidth 32 rhs ^^^ 1#32).toNat ≤ 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hRhs with h0 | h1
    · have : rhs = 0#8 := BitVec.eq_of_toNat_eq (by simpa using h0); subst this; decide
    · have : rhs = 1#8 := BitVec.eq_of_toNat_eq (by simpa using h1); subst this; decide
  let lit := (rdU32At wmem ovOff <<< 1) ||| (BitVec.setWidth 32 rhs ^^^ 1#32)
  have hLitToNat : lit.toNat =
      2 * (rdU32At wmem ovOff).toNat + (BitVec.setWidth 32 rhs ^^^ 1#32).toNat :=
    bv32_shl1_lor_bit _ _ hV30 hBit
  have hLitLt : lit.toNat < 2 * h.cur_vars.toNat := by omega
  have hEnt : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]) := by
    have hs := commitStep_outK1_sound hRhs hV30 hXs
    have hRhsBv : BitVec.ofNat 32 rhs.toNat = BitVec.setWidth 32 rhs := by
      apply BitVec.eq_of_toNat_eq; simp
    simpa [lit, hRhsBv] using hs
  unfold vgCommitUnitSub
  sym =>
    fsteps_nogrp
    ftactic =>
      dsimp +zetaDelta only
      rw [int_ofBytes_take4_drop_eq_rdU32At hOvBnd]
      refine wp_call_of_spec _ _
        (prep_assignUnit_call_wp hAddU hx (lit := lit)
          (R := wasmMemBytes memBase wmem ⋆ R) hLitLt hEnt (by fperm hm) ?_)
      intro ok h' vs' m' hcfg' hcv' _ hfl' hx' hFalse hm'
      have hm'' : (SearchPrepMem hp h' ext vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' := by
        fperm hm'
      have hm0'' := hm''
      unfold SearchPrepMem FullHdr.At at hm0''
      sym =>
        fsteps_nogrp
        · ftactic => exact hJ h' vs' m' hcfg' hcv' hfl' hx' hm''
        · ftactic =>
            have hOkF : ok = false := by cases ok <;> simp_all
            have hF0U := (hFalse hOkF).1
            have hinc := xgHdrInv_set_inconsistent_bounds hx'
            exact hk20 (h'.set_inconsistent 1#64) ext vs' _ (FullHdr.CfgEq.trans hcfg' hinc.1)
              hinc.2.1 hinc.2.2.1 hinc.2.2.2.1
              (by rw [hinc.2.2.2.2, hfl']; exact Nat.le_refl _) hx'.geom hF0U
              (by
                rw [← ArrSet.congr_hdr hinc.1,
                  show swpSchedRegion (h'.set_inconsistent 1#64) = swpSchedRegion h' from rfl]
                fperm)

/-! ## 3. `out_k = 2` Binary-Pair Case -/

private theorem vg_commit_add_bin_step_wp {Γ : Env}
    (hHasB : Γ.Has "kissat_has_binary" hasBinarySpec)
    (hAddB : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp memBase : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {la lb : BitVec 32}
    {J : Cont []} {Q : Post [i64]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hEnt : (cnfOfClauses F_cur).EntailsClause (cnfClause [la.toNat, lb.toNat]))
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hJ : ∀ h' vs' m', h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.fuel = h.fuel →
      XgHdrInv F0 F_cur hp h' ext vs' →
      (SearchPrepMem hp h' ext vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → J () m')
    (hExit : ∀ (r : BitVec 64) h' ext' vs' m', h.CfgEq h' → SearchHdrBounds h' →
      ArrLensOk h' preprocessArrs vs' → (r = 0#64 ∨ r = 20#64) →
      h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat → M6Geom hp ext' →
      (r = 20#64 → F0.Unsat) →
      (SearchPrepMem hp h' ext' vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_has_binary"
          (Arg.var hp, Arg.var la, Arg.var lb, ()) fun p =>
        Expr.jnz (Arg.var p.fst) (Expr.jump J ())
          (Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause"
              (Arg.var hp, Arg.var la, Arg.var lb, ()) fun p =>
            Expr.let_ (Op.mk (.cmp CmpOp.eq i64 Ty.bool rfl)
                (Arg.var p.fst, Arg.imm 20, ())) fun p_1 =>
              Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 20, ()))
                (Expr.let_ (Op.mk (.cmp CmpOp.eq i64 Ty.bool rfl)
                    (Arg.var p.fst, Arg.imm 2, ())) fun p =>
                  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) (Expr.jump J ())))) m := by
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _
        (prep_hasBinary_call_wp hHasB hx (a := la) (b := lb)
          (R := wasmMemBytes memBase wmem ⋆ R) (by fperm hm) ?_)
      intro ok
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hJ h vs m rfl rfl rfl hx hm
        · ftactic =>
            refine wp_call_of_spec _ _
              (prep_addBin_call_wp hAddB hx (a := la) (b := lb) (fun _ _ => hEnt)
                (R := wasmMemBytes memBase wmem ⋆ R) (by fperm hm) ?_)
            intro r h' vs' m' hcfg' hcv' hcl' hfl' _ h20 hx' hm'
            have hm'' : (SearchPrepMem hp h' ext vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' := by
              fperm hm'
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact hExit 20#64 h' ext vs' m' hcfg' hx'.bounds hx'.lens (.inr rfl) hcl'
                    (by rw [hfl']; exact Nat.le_refl _) hx'.geom
                    (fun _ => h20 (by assumption)) hm''
              · ftactic =>
                  exact hExit 0#64 h' ext vs' m' hcfg' hx'.bounds hx'.lens (.inl rfl) hcl'
                    (by rw [hfl']; exact Nat.le_refl _) hx'.geom
                    (fun hc => absurd hc (by decide)) hm''
              · ftactic => exact hJ h' vs' m' hcfg' hcv' hfl' hx' hm''

c0_subexpr! vgCommitBinSub from Part2.vibesat_commit_vxg1_body at
  [letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, loadSkip 1, body 0,
   letSkip 1, jnzT, letSkip 3, loadSkip 1, letSkip 3, loadSkip 1,
   letSkip 2, loadSkip 1, letSkip 2, loadSkip 1, letSkip 2, loadSkip 1,
   letSkip 1, entry, letSkip 1, jnzT, letSkip 1, jnzT, letSkip 4, entry,
   letSkip 1, jnzF, entry, letSkip 1, jnzT]

public theorem vg_commit_case_bin_wp {Γ : Env}
    (hHasB : Γ.Has "kissat_has_binary" hasBinarySpec)
    (hAddB : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp memBase ovAddr : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem : List UInt8} {R : Mem 64 → Prop} {ovOff : Nat} {rhs : BitVec 8}
    {m : Mem 64} {J : Cont []} {Q : Post [i64]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hw64 : wmem.length < 2 ^ 64) (hOvBnd : ovOff + 8 ≤ wmem.length)
    (hOv : ovAddr = memBase + BitVec.ofNat 64 ovOff) (hRhs : rhs.toNat ≤ 1)
    (hV0Lt : (rdU32At wmem ovOff).toNat < h.cur_vars.toNat)
    (hV1Lt : (rdU32At wmem (ovOff + 4)).toNat < h.cur_vars.toNat)
    (hXs : XorVarsSound (cnfOfClauses F_cur)
      [(rdU32At wmem ovOff).toNat, (rdU32At wmem (ovOff + 4)).toNat] (rhs == 1#8))
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hJ : ∀ h' vs' m', h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.fuel = h.fuel →
      XgHdrInv F0 F_cur hp h' ext vs' →
      (SearchPrepMem hp h' ext vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → J () m')
    (hExit : ∀ (r : BitVec 64) h' ext' vs' m', h.CfgEq h' → SearchHdrBounds h' →
      ArrLensOk h' preprocessArrs vs' → (r = 0#64 ∨ r = 20#64) →
      h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat → M6Geom hp ext' →
      (r = 20#64 → F0.Unsat) →
      (SearchPrepMem hp h' ext' vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X
      (vgCommitBinSub hp (BitVec.setWidth 32 rhs) ovAddr (J, ())) m := by
  subst hOv
  have hMaxV : h.max_vars.toNat < 2 * dimacsBound := hx.bounds.dense.max_vars_lt
  have hMaxV' : h.max_vars.toNat < 2 * 2 ^ 28 := by simpa [dimacsBound] using hMaxV
  have hVarsLe : h.cur_vars.toNat ≤ h.max_vars.toNat := hx.bounds.dense.cur_vars_le
  have hV0_30 : (rdU32At wmem ovOff).toNat < 2 ^ 30 := by omega
  have hV1_30 : (rdU32At wmem (ovOff + 4)).toNat < 2 ^ 30 := by omega
  have hSound := commitStep_outK2_sound hRhs hV0_30 hV1_30 hXs
  dsimp only at hSound
  have hv0Bv : BitVec.ofNat 32 (rdU32At wmem ovOff).toNat = rdU32At wmem ovOff :=
    BitVec.eq_of_toNat_eq (by simp)
  have hv1Bv : BitVec.ofNat 32 (rdU32At wmem (ovOff + 4)).toNat =
      rdU32At wmem (ovOff + 4) :=
    BitVec.eq_of_toNat_eq (by simp)
  let rBv1 : BitVec 32 := if rhs ≠ 0#8 then 0#32 else 1#32
  let rBv2 : BitVec 32 := if rhs ≠ 0#8 then 1#32 else 0#32
  unfold vgCommitBinSub
  sym =>
    fsteps_nogrp
    ftactic =>
      dsimp +zetaDelta only
      rw [int_ofBytes_take4_drop_eq_rdU32At (by omega : ovOff + 4 ≤ wmem.length),
        int_ofBytes_take4_drop_eq_rdU32At (by omega : ovOff + 4 + 4 ≤ wmem.length)]
      fjoin (fun xs m_ => m = m_ ∧ xs.fst = rBv1)
      · rename_i _u m_ hm_eq hp2_eq
        subst hm_eq; subst hp2_eq
        sym =>
          fsteps_nogrp
          ftactic =>
            fjoin (fun xs2 m_ => m = m_ ∧ xs2.fst = rBv2)
            · rename_i _u2 m_2 hm_eq2 hp7_eq
              subst hm_eq2; subst hp7_eq
              sym =>
                fsteps_nogrp
                ftactic =>
                  fjoin (fun _ m1 => ∃ h1 vs1, h.CfgEq h1 ∧
                      h1.cur_vars = h.cur_vars ∧ h1.fuel = h.fuel ∧
                      XgHdrInv F0 F_cur hp h1 ext vs1 ∧
                      (SearchPrepMem hp h1 ext vs1 ⋆
                        wasmMemBytes memBase wmem ⋆ R) m1)
                  · rename_i _u3 m1 h1 vs1 hcfg1 hcv1 hfl1 hx1 hm1
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        fjoin (fun _ m2 => ∃ h2 vs2, h.CfgEq h2 ∧
                            h2.cur_vars = h.cur_vars ∧ h2.fuel = h.fuel ∧
                            XgHdrInv F0 F_cur hp h2 ext vs2 ∧
                            (SearchPrepMem hp h2 ext vs2 ⋆
                              wasmMemBytes memBase wmem ⋆ R) m2)
                        · rename_i _u4 m2 h2 vs2 hcfg2 hcv2 hfl2 hx2 hm2
                          sym =>
                            fsteps_nogrp
                            ftactic => exact hJ h2 vs2 m2 hcfg2 hcv2 hfl2 hx2 hm2
                        · rename_i Js4 hJs4
                          have hB2 : (cnfOfClauses F_cur).EntailsClause (cnfClause
                              [((rdU32At wmem ovOff <<< 1 ||| 1#32).toNat),
                               ((rdU32At wmem (ovOff + 4) <<< 1 ||| rBv2).toNat)]) := by
                            simpa [rBv2, hv0Bv, hv1Bv] using hSound.2
                          exact vg_commit_add_bin_step_wp hHasB hAddB hx1 hB2 hm1
                            (fun h2 vs2 m2 hcfg12 hcv12 hfl12 hx2 hm2 =>
                              hJs4 () m2 ⟨h2, vs2, FullHdr.CfgEq.trans hcfg1 hcfg12,
                                hcv12.trans hcv1, hfl12.trans hfl1, hx2, hm2⟩)
                            (fun r h2 ext2 vs2 m2 hcfg12 hb2 hl2 hr hcl2 hfl2 hm62 hu2
                                hm2 =>
                              hExit r h2 ext2 vs2 m2 (FullHdr.CfgEq.trans hcfg1 hcfg12)
                                hb2 hl2 hr hcl2
                                (Nat.le_trans hfl2 (by rw [hfl1]; exact Nat.le_refl _))
                                hm62 hu2 hm2)
                  · rename_i Js3 hJs3
                    have hB1 : (cnfOfClauses F_cur).EntailsClause (cnfClause
                        [((rdU32At wmem ovOff <<< 1).toNat),
                         ((rdU32At wmem (ovOff + 4) <<< 1 ||| rBv1).toNat)]) := by
                      simpa [rBv1, hv0Bv, hv1Bv, BitVec.or_zero] using hSound.1
                    exact vg_commit_add_bin_step_wp hHasB hAddB hx hB1 hm
                      (fun h1 vs1 m1 hcfg1 hcv1 hfl1 hx1 hm1 =>
                        hJs3 () m1 ⟨h1, vs1, hcfg1, hcv1, hfl1, hx1, hm1⟩)
                      (fun r h1 ext1 vs1 m1 hcfg1 hb1 hl1 hr hcl1 hfl1 hm61 hu1 hm1 =>
                        hExit r h1 ext1 vs1 m1 hcfg1 hb1 hl1 hr hcl1 hfl1 hm61 hu1 hm1)
            · sym =>
                fsteps_nogrp
                · ftactic =>
                    have hbw : (BitVec.setWidth 32 rhs : BitVec 32) ≠ 0#32 := by assumption
                    have hne8 : rhs ≠ 0#8 := fun h0 => hbw (by rw [h0]; decide)
                    exact ⟨rfl, by simp [rBv2, hne8]⟩
                · ftactic =>
                    have hbw : (BitVec.setWidth 32 rhs : BitVec 32) = 0#32 := by assumption
                    have h0 : rhs = 0#8 := by
                      have := congrArg BitVec.toNat hbw; wnf_omega
                    exact ⟨rfl, by simp [rBv2, h0]⟩
      · sym =>
          fsteps_nogrp
          · ftactic =>
              have hbw : (BitVec.setWidth 32 rhs : BitVec 32) ≠ 0#32 := by assumption
              have hne8 : rhs ≠ 0#8 := fun h0 => hbw (by rw [h0]; decide)
              exact ⟨rfl, by simp [rBv1, hne8]⟩
          · ftactic =>
              have hbw : (BitVec.setWidth 32 rhs : BitVec 32) = 0#32 := by assumption
              have h0 : rhs = 0#8 := by
                have := congrArg BitVec.toNat hbw; wnf_omega
              exact ⟨rfl, by simp [rBv1, h0]⟩

/-! ## 4. `out_k ∈ {3, 4}` Clause Materialization Loop -/

private def CommitTmpRestMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
    ArrSet h (preprocessArrs.erase .tmp_lits) vs ⋆ swpSchedRegion h

private theorem vg_commit_write_tmp_loop_wp {Γ : Env}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp memBase ovAddr : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {ovOff outK : Nat} {ovs : List Nat} {m32 outK32 : BitVec 32}
    {cont : Expr Val Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hw64 : wmem.length < 2 ^ 64) (hOvBnd : ovOff + 4 * outK ≤ wmem.length)
    (hOv : ovAddr = memBase + BitVec.ofNat 64 ovOff)
    (hK34 : outK = 3 ∨ outK = 4) (hOutK32 : outK32 = BitVec.ofNat 32 outK)
    (hOvsLen : ovs.length = outK)
    (hOvsGet : ∀ j < outK, ovs[j]?.getD 0 = (rdU32At wmem (ovOff + 4 * j)).toNat)
    (hVars : ∀ v ∈ ovs, v < 2 ^ 30) (hTake : outK ≤ vs.tmp_lits.length)
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hDone : ∀ (tmp' : List (BitVec 32)) m',
      tmp'.length = h.max_vars.toNat →
      (tmp'.take outK).map BitVec.toNat = xorMaskClause ovs m32.toNat →
      (SearchPrepMem hp h ext (vs.set .tmp_lits tmp') ⋆ wasmMemBytes memBase wmem ⋆ R) m' →
      wp Γ Q X cont m') :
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
             Expr.let_ (Op.mk (.add i64) (Arg.var h.tmp_lits, Arg.var p_12.fst, ())) fun p_13 =>
             Expr.let_ (Op.mk (.shl i32) (Arg.var ld, Arg.imm 1, ())) fun p_14 =>
             Expr.let_ (Op.mk (.lshr i32) (Arg.var m32, Arg.var p_6.fst, ())) fun p =>
             Expr.let_ (Op.mk (.and i32) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
             Expr.let_ (Op.mk (.or i32) (Arg.var p_14.fst, Arg.var p.fst, ())) fun p =>
             Expr.store (t := i32) (Arg.var p.fst) (Arg.var p_13.fst)
               (Expr.let_ (Op.mk (.add i32) (Arg.var p_6.fst, Arg.imm 1, ())) fun p =>
                Expr.jump Js_1.fst (Arg.var p.fst, ())))
            cont) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  subst hOv
  have hTmpLenS : vs.tmp_lits.length = h.max_vars.toNat :=
    hx.lens .tmp_lits preprocessArrs_has_tmp_lits
  have hTakeLe : outK ≤ vs.tmp_lits.length := hTake
  have hRestInv : (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      CommitTmpRestMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m := by
    rw [searchPrepMem_carve_tmp] at hm
    unfold CommitTmpRestMem; fperm hm
  let Inv : Tup Val [i32] → Mem 64 → Prop := fun (k32, ()) mCur =>
    ∃ (tmpCur : List (BitVec 32)) (k : Nat),
      k32 = BitVec.ofNat 32 k ∧ k ≤ outK ∧ tmpCur.length = vs.tmp_lits.length ∧
      (∀ j < k, tmpCur[j]?.getD 0#32 =
        ((BitVec.ofNat 32 (ovs[j]?.getD 0) <<< 1) ||| ((m32 >>> j) &&& 1#32))) ∧
      (array (t := i32) h.tmp_lits tmpCur ⋆
        CommitTmpRestMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) mCur
  refine wp_loop_inv Inv (fun (k32, ()) _ => outK - k32.toNat) ?_ ?_
  · intro _ hJm
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨vs.tmp_lits, 0, rfl, Nat.zero_le _, rfl, fun _ h => by omega, by fperm hRestInv⟩
  · rintro Jk ⟨k32, ⟨⟩⟩ mCur ⟨tmpCur, k, rfl, hKLe, hTmpLenCur, hValsCur, hmCur⟩ hRec
    peel_blocks
    rw [hOutK32]
    have hk32 : k < 2 ^ 32 := by rcases hK34 with rfl | rfl <;> omega
    have hOutK32Lt : outK < 2 ^ 32 := by rcases hK34 with rfl | rfl <;> omega
    sym =>
      fsteps_nogrp
      · ftactic => wnf_omega
      · ftactic =>
          have hKLt : k < outK := by wnf_omega
          have hOvK4Bnd : ovOff + 4 * k + 4 ≤ wmem.length := by
            rcases hK34 with rfl | rfl <;> omega
          have hkTmpLen : k < tmpCur.length := by omega
          rename_i mNext pk hpk _ hmNext
          dsimp +zetaDelta only at hpk
          let vK : BitVec 32 :=
            rdU32At wmem (ovOff + 4 * k) <<< 1 ||| m32 >>> k &&& 1#32
          have hpk_eq : pk = tmpCur.set k vK := by
            have hidx4 : 4 * k + ovOff = ovOff + 4 * k := by omega
            try rw [hidx4] at hpk
            have hmod : (BitVec.ofNat 32 k).toNat % 32 = k := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32, Nat.mod_eq_of_lt (by omega)]
            have hsh : m32 >>> BitVec.ofNat 32 k = m32 >>> k := by
              apply BitVec.eq_of_toNat_eq
              rw [show (m32 >>> BitVec.ofNat 32 k).toNat =
                (m32 >>> (BitVec.ofNat 32 k).toNat).toNat from rfl]
              simp [Nat.mod_eq_of_lt hk32]
            rw [hpk, int_ofBytes_take4_drop_eq_rdU32At hOvK4Bnd]
            try rw [hmod]
            try rw [hsh]
          rw [hpk_eq] at hmNext
          let tmpNext := tmpCur.set k vK
          have hValsNext : ∀ j < k + 1,
              tmpNext[j]?.getD 0#32 =
                BitVec.ofNat 32 (ovs[j]?.getD 0) <<< 1 ||| m32 >>> j &&& 1#32 := by
            intro j hj
            by_cases hjk : j < k
            · simpa [tmpNext, List.getElem?_set_ne (by omega : k ≠ j)] using hValsCur j hjk
            · have hjeq : j = k := by omega
              rw [hjeq, show tmpNext[k]? = some vK by simp [tmpNext, hkTmpLen], Option.getD_some]
              have hRd : rdU32At wmem (ovOff + 4 * k) = BitVec.ofNat 32 (ovs[k]?.getD 0) := by
                apply BitVec.eq_of_toNat_eq; simp [hOvsGet k hKLt]
              rw [← hRd]
          have hk1bv : BitVec.ofNat 32 k + 1 = BitVec.ofNat 32 (k + 1) := by wnf_omega
          exact ⟨tmpNext, k + 1, hk1bv, by omega, by simp [tmpNext, hTmpLenCur], hValsNext,
            by fperm hmNext⟩
      · ftactic =>
          have hkEq : k = outK := by wnf_omega
          subst hkEq
          have hEq := commitStep_mask_clause_eq hOvsLen hVars (by omega) hValsCur
          have hmRestored := searchPrepMem_set_tmp (hp := hp) (h := h) (ext := ext) (vs := vs)
            (tmp' := tmpCur) (R := wasmMemBytes memBase wmem ⋆ R) (m := mCur)
            (by unfold CommitTmpRestMem at hmCur; fperm hmCur)
          exact hDone tmpCur mCur (hTmpLenCur.trans hTmpLenS) hEq (by fperm hmRestored)

c0_subexpr! vgCommitClauseLoopSub from Part2.vibesat_commit_vxg1_body at
  [letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, loadSkip 1, body 0,
   letSkip 1, jnzT, letSkip 3, loadSkip 1, letSkip 3, loadSkip 1,
   letSkip 2, loadSkip 1, letSkip 2, loadSkip 1, letSkip 2, loadSkip 1,
   letSkip 1, entry, letSkip 1, jnzT, letSkip 1, jnzT, letSkip 4, entry,
   letSkip 1, jnzF, entry, letSkip 1, jnzF, entry, body 0, letSkip 1]

private c0_subexpr! vgCommitWriteTmpSub from vgCommitClauseLoopSub at
  [body 0, letSkip 1, jnzT, entry, callSkip 1, letSkip 3, jnzT]

private noncomputable def vgCommitWriteTmpK := vgCommitWriteTmpSub

private c0_subexpr_slice! vgCommitClauseLoopSlice from vgCommitClauseLoopSub at []
  cut [kWrite at [body 0, letSkip 1, jnzT, entry, callSkip 1, letSkip 3, jnzT]]

private c0_subexpr! vgCommitAfterTmpSub from vgCommitWriteTmpSub at
  [body 0, letSkip 1, jnzF]

private noncomputable def vgCommitAfterTmpK := vgCommitAfterTmpSub

private c0_subexpr_slice! vgCommitWriteTmpSlice from vgCommitWriteTmpSub at []
  cut [kAfter at [body 0, letSkip 1, jnzF]]

public theorem vg_commit_case_clause_loop_wp {Γ : Env}
    (hHasTern : Γ.Has "kissat_has_ternary" hasTernarySpec)
    (hAddC : Γ.Has "kissat_new_clause" newClauseSpec)
    (hPop : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp memBase ovAddr : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem : List UInt8} {R : Mem 64 → Prop}
    {ovOff outK : Nat} {ovs : List Nat} {rhs : BitVec 8}
    {outK32 limit32 rhs32 : BitVec 32} {m : Mem 64}
    {J : Cont []} {Q : Post [i64]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hw64 : wmem.length < 2 ^ 64) (hOvBnd : ovOff + 4 * outK ≤ wmem.length)
    (hOv : ovAddr = memBase + BitVec.ofNat 64 ovOff)
    (hK34 : outK = 3 ∨ outK = 4) (hRhs : rhs.toNat ≤ 1)
    (hOutK32 : outK32 = BitVec.ofNat 32 outK)
    (hLim32 : limit32 = 1#32 <<< (outK32.toNat % 32))
    (hRhs32 : rhs32 = BitVec.setWidth 32 rhs)
    (hOvsLen : ovs.length = outK)
    (hOvsGet : ∀ j < outK, ovs[j]?.getD 0 = (rdU32At wmem (ovOff + 4 * j)).toNat)
    (hPw : ovs.Pairwise (· < ·)) (hVars : ∀ v ∈ ovs, v < h.cur_vars.toNat)
    (hXs : XorVarsSound (cnfOfClauses F_cur) ovs (rhs == 1#8))
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hJ : ∀ h' vs' m', h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.fuel = h.fuel →
      XgHdrInv F0 F_cur hp h' ext vs' →
      (SearchPrepMem hp h' ext vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → J () m')
    (hk1 : ∀ h' ext' vs' m', h.CfgEq h' → SearchHdrBounds h' →
      ArrLensOk h' preprocessArrs vs' → h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat →
      M6Geom hp ext' → SearchSparseInv F0 h' vs' →
      (SearchPrepMem hp h' ext' vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (vgCommitClauseLoopSub hp h.tmp_lits outK32 rhs32 ovAddr (J, ())
        limit32) m := by
  have hMaxV : h.max_vars.toNat < 2 * dimacsBound := hx.bounds.dense.max_vars_lt
  have hMaxV' : h.max_vars.toNat < 2 * 2 ^ 28 := by simpa [dimacsBound] using hMaxV
  have hVarsLe : h.cur_vars.toNat ≤ h.max_vars.toNat := hx.bounds.dense.cur_vars_le
  have hTmpLenS : vs.tmp_lits.length = h.max_vars.toNat :=
    hx.lens .tmp_lits preprocessArrs_has_tmp_lits
  have hTakeS : outK ≤ vs.tmp_lits.length := by
    have := pairwise_lt_len_le hPw hVars; rw [hOvsLen] at this; omega
  have hLimVal : limit32 = BitVec.ofNat 32 (2 ^ outK) := by
    rw [hLim32, hOutK32]; rcases hK34 with rfl | rfl <;> decide
  let Inv : Tup Val [i32] → Mem 64 → Prop := fun (m32, ()) mCur =>
    ∃ (hCur : FullHdr) (vsCur : ArrVals) (mIdx : Nat),
      m32 = BitVec.ofNat 32 mIdx ∧
      h.CfgEq hCur ∧ hCur.cur_vars = h.cur_vars ∧ hCur.fuel = h.fuel ∧
      mIdx ≤ 2 ^ outK ∧ XgHdrInv F0 F_cur hp hCur ext vsCur ∧
      (SearchPrepMem hp hCur ext vsCur ⋆ wasmMemBytes memBase wmem ⋆ R) mCur
  refine wp_slice_opaque
    (k0 := vgCommitWriteTmpK hp h.tmp_lits outK32 ovAddr)
    (vgCommitClauseLoopSlice_eq hp h.tmp_lits outK32 rhs32 ovAddr (J, ()) limit32)
    fun kWrite hkWrite => ?_
  unfold vgCommitClauseLoopSlice
  refine wp_loop_inv Inv (fun (m32, ()) _ => 2 ^ outK - m32.toNat) ?_ ?_
  · intro _ hJm
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨h, vs, 0, rfl, rfl, rfl, rfl, Nat.zero_le _, hx, hm⟩
  · rintro Jm ⟨m32, ⟨⟩⟩ mCur ⟨hCur, vsCur, mIdx, rfl, hcfgCur, hcvCur, hflCur, hMLe, hxCur, hmCur⟩
      hRec
    peel_blocks
    rw [hLimVal]
    have h2k : 2 ^ outK ≤ 16 := by rcases hK34 with rfl | rfl <;> decide
    have hm32 : mIdx < 2 ^ 32 := by omega
    have hk32 : 2 ^ outK < 2 ^ 32 := by omega
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hmLt : mIdx < 2 ^ outK := by wnf_omega
          have hmFin : mIdx < 32 := by omega
          refine wp_join_state (ts := []) (fun _ : Unit => ())
            (fun _ mJ =>
              ∃ hJ vsJ, h.CfgEq hJ ∧ hJ.cur_vars = h.cur_vars ∧ hJ.fuel = h.fuel ∧
                XgHdrInv F0 F_cur hp hJ ext vsJ ∧
                (SearchPrepMem hp hJ ext vsJ ⋆ wasmMemBytes memBase wmem ⋆ R) mJ) ?_ ?_
          · intro _ _ mJ ⟨hJ, vsJ, hcfgJ, hcvJ, hflJ, hxJ, hmJ⟩
            peel_blocks
            have hm1 : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 mIdx) + 1) =
                BitVec.ofNat 32 (mIdx + 1) := by wnf_omega
            sym =>
              fsteps_nogrp
              · ftactic => rw [hm1]; wnf_omega
              · ftactic =>
                  exact ⟨hJ, vsJ, mIdx + 1, hm1, hcfgJ, hcvJ, hflJ, hmLt, hxJ, hmJ⟩
          · intro Js hJs
            refine wp_call_of_spec _ _ (hPop (BitVec.ofNat 32 mIdx, ()) mCur _ X ?_)
            dsimp only [vgPopcnt32Spec]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hEq : swarPopcnt32 (BitVec.ofNat 32 mIdx) &&& 1#32 = rhs32 ^^^ 1#32 := ‹_›
                  have hParEq : (swarPopcnt32 (BitVec.ofNat 32 mIdx) &&& 1#32 == 1#32) =
                      !(rhs == 1#8) := by
                    rw [hRhs32] at hEq
                    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hRhs with h0 | h1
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
                  have hm32ToNat : (BitVec.ofNat 32 mIdx).toNat = mIdx := by
                    simp [Nat.mod_eq_of_lt hm32]
                  have hEnt : (cnfOfClauses F_cur).EntailsClause
                      (cnfClause (xorMaskClause ovs mIdx)) :=
                    entails_xorMaskClause_of_xorVarsSound hXs hParK
                  have hVarsCur' : ∀ v ∈ ovs, v < 2 ^ 30 := fun v hv => by
                    have := hVars v hv; omega
                  have hTakeCur : outK ≤ vsCur.tmp_lits.length := by
                    change outK ≤ (vsCur.get .tmp_lits).length
                    rw [hxCur.lens .tmp_lits preprocessArrs_has_tmp_lits]
                    dsimp only [expectedArrLen]
                    rw [show hCur.max_vars = h.max_vars from
                      congrArg FullHdrCfg.max_vars hcfgCur, ← hTmpLenS]
                    exact hTakeS
                  have hTmpPtr : hCur.tmp_lits = h.tmp_lits :=
                    congrArg FullHdrCfg.tmp_lits hcfgCur
                  rw [hkWrite.eq]
                  unfold vgCommitWriteTmpK
                  refine wp_slice_opaque
                    (k0 := vgCommitAfterTmpK hp h.tmp_lits outK32 (Js, ()))
                    (vgCommitWriteTmpSlice_eq hp h.tmp_lits outK32 ovAddr
                      (BitVec.ofNat 32 mIdx) (Js, ()))
                    fun kAfter hkAfter => ?_
                  unfold vgCommitWriteTmpSlice
                  rw [← hTmpPtr]
                  refine vg_commit_write_tmp_loop_wp hxCur hw64 hOvBnd hOv hK34 hOutK32 hOvsLen
                    hOvsGet hVarsCur' hTakeCur hmCur ?_
                  intro tmp' mTmp hTmpLen' hTmpMap hmTmp
                  rw [hkAfter.eq]
                  unfold vgCommitAfterTmpK vgCommitAfterTmpSub
                  rw [← hTmpPtr]
                  let vsTmp := vsCur.set .tmp_lits tmp'
                  have hxTmp : XgHdrInv F0 F_cur hp hCur ext vsTmp :=
                    xgHdrInv_set_tmp hxCur hTmpLen'
                  rw [hm32ToNat] at hTmpMap
                  refine wp_join_state (ts := [.bool]) (fun b : Bool => (b, ()))
                    (fun _ mB => XgHdrInv F0 F_cur hp hCur ext vsTmp ∧
                      (SearchPrepMem hp hCur ext vsTmp ⋆ wasmMemBytes memBase wmem ⋆ R) mB) ?_ ?_
                  · intro found _ mB ⟨hxB, hmB⟩
                    peel_blocks
                    refine wp_join_state (ts := []) (fun _ : Unit => ())
                      (fun _ mJ =>
                        ∃ hJ vsJ, h.CfgEq hJ ∧ hJ.cur_vars = h.cur_vars ∧ hJ.fuel = h.fuel ∧
                          XgHdrInv F0 F_cur hp hJ ext vsJ ∧
                          (SearchPrepMem hp hJ ext vsJ ⋆ wasmMemBytes memBase wmem ⋆ R) mJ) ?_ ?_
                    · intro _ _ mJ ⟨hJ, vsJ, hcfgJ, hcvJ, hflJ, hxJ, hmJ⟩
                      peel_blocks
                      sym =>
                        fsteps_nogrp
                        ftactic => exact hJs () mJ ⟨hJ, vsJ, hcfgJ, hcvJ, hflJ, hxJ, hmJ⟩
                    · intro Js3 hJs3
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact hJs3 () mB ⟨hCur, vsTmp, hcfgCur, hcvCur, hflCur, hxB, hmB⟩
                        · ftactic =>
                            have hLenK : outK32.toNat = outK := by
                              rw [hOutK32, BitVec.toNat_ofNat]
                              exact Nat.mod_eq_of_lt (by omega : outK < 2 ^ 32)
                            have hTakeBnd : outK32.toNat ≤ hCur.max_vars.toNat := by
                              rw [hLenK, show hCur.max_vars = h.max_vars from
                                congrArg FullHdrCfg.max_vars hcfgCur, ← hTmpLenS]
                              exact hTakeS
                            have hLitsLt :
                                ∀ l ∈ (vsTmp.tmp_lits.take outK32.toNat).map BitVec.toNat,
                                  l < 2 * hCur.cur_vars.toNat := by
                              intro l hl
                              change l ∈ (tmp'.take outK32.toNat).map BitVec.toNat at hl
                              rw [hLenK, hTmpMap] at hl; rw [hcvCur]
                              exact xorMaskClause_lits_lt hVars l hl
                            have hNodup :
                                ((vsTmp.tmp_lits.take outK32.toNat).map fun x =>
                                  x.toNat / 2).Nodup := by
                              change ((tmp'.take outK32.toNat).map fun x => x.toNat / 2).Nodup
                              have hMapDiv : (List.take outK tmp').map (fun x => x.toNat / 2) =
                                  (xorMaskClause ovs mIdx).map (· / 2) := by
                                rw [← hTmpMap, List.map_map]; rfl
                              rw [hLenK, hMapDiv, xorMaskClause_vars_eq]
                              exact hPw.imp (fun {a b} hab => Nat.ne_of_lt hab)
                            have hEntCl : (cnfOfClauses F_cur).EntailsClause (cnfClause
                                ((vsTmp.tmp_lits.take outK32.toNat).map BitVec.toNat)) := by
                              change (cnfOfClauses F_cur).EntailsClause
                                (cnfClause ((tmp'.take outK32.toNat).map BitVec.toNat))
                              rw [hLenK, hTmpMap]; exact hEnt
                            refine wp_call_of_spec _ _
                              (prep_newClause_call_wp hAddC hxB (len := outK32) (glue := outK32)
                                (red := false) (by omega) hTakeBnd hLitsLt hNodup hEntCl
                                (R := wasmMemBytes memBase wmem ⋆ R) (by fperm hmB) ?_)
                            intro r h' vs' m' hcfg1' hcv1' hcl1' hfl1' _ hx' hm'
                            have hm'' : (SearchPrepMem hp h' ext vs' ⋆
                                wasmMemBytes memBase wmem ⋆ R) m' := by fperm hm'
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact hk1 h' ext vs' m' (FullHdr.CfgEq.trans hcfgCur hcfg1')
                                    hx'.bounds hx'.lens hcl1'
                                    (by rw [hfl1', hflCur]; exact Nat.le_refl _) hx'.geom
                                    hx'.inv.toSparse hm''
                              · ftactic =>
                                  exact hJs3 () m' ⟨h', vs', FullHdr.CfgEq.trans hcfgCur hcfg1',
                                    hcv1'.trans hcvCur, hfl1'.trans hflCur, hx', hm''⟩
                  · intro Js2 hJs2
                    have hmv : hCur.max_vars.toNat = h.max_vars.toNat :=
                      congrArg BitVec.toNat (congrArg FullHdrCfg.max_vars hcfgCur)
                    have hTake3 : 3 ≤ vsTmp.tmp_lits.length := by
                      change 3 ≤ tmp'.length; rw [hTmpLen', hmv, ← hTmpLenS]; have := hTakeS; omega
                    have hmCarved : (array (t := i32) hCur.tmp_lits vsTmp.tmp_lits ⋆
                        (Eq (hCur.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
                          ArrSet hCur (preprocessArrs.erase .tmp_lits) vsTmp ⋆
                          swpSchedRegion hCur ⋆ wasmMemBytes memBase wmem ⋆ R)) mTmp := by
                      have hmTmp' := hmTmp
                      rw [searchPrepMem_carve_tmp] at hmTmp'; fperm hmTmp'
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hTmpGe : outK ≤ tmp'.length := by
                            rw [hTmpLen', hmv, ← hTmpLenS]; exact hTakeS
                          have hla : vsTmp.tmp_lits[0].toNat < 2 * hCur.cur_vars.toNat := by
                            have h0take : 0 < (List.take outK tmp').length := by
                              rw [List.length_take, Nat.min_eq_left hTmpGe]; omega
                            have hMem0 : tmp'[0] ∈ List.take outK tmp' := by
                              simpa using List.getElem_mem h0take
                            have h0mem : tmp'[0].toNat ∈
                                List.map BitVec.toNat (List.take outK tmp') :=
                              List.mem_map.mpr ⟨tmp'[0], hMem0, rfl⟩
                            rw [hTmpMap] at h0mem
                            have := xorMaskClause_lits_lt hVars _ h0mem
                            change tmp'[0].toNat < _; rw [hcvCur]; exact this
                          dsimp only
                          refine wp_call_of_spec _ _
                            (prep_hasTernary_call_wp hHasTern hxTmp
                              (a := vsTmp.tmp_lits[0]) (b := vsTmp.tmp_lits[1])
                              (cl := vsTmp.tmp_lits[2]) hla
                              (R := wasmMemBytes memBase wmem ⋆ R) (by fperm hmTmp) ?_)
                          intro ok
                          sym =>
                            fsteps_nogrp
                            ftactic => exact ⟨hxTmp, hmTmp⟩
                      · ftactic => exact ⟨hxTmp, hmTmp⟩
              · ftactic =>
                  exact hJs () mCur ⟨hCur, vsCur, hcfgCur, hcvCur, hflCur, hxCur, hmCur⟩
      · ftactic => exact hJ hCur vsCur mCur hcfgCur hcvCur hflCur hxCur hmCur

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
