/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze_clause_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_backtrack_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_mtf_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_watch_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_assign_fallback
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.M7Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_def_kitten_analyze_fallback`
(`Proofs.Definition.kissat_def_kitten_analyze_fallback`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private theorem anaPost_to_Q {pk : BitVec 64} {kbuf kb : List (BitVec 32)} {R : Mem 64 → Prop}
    {Q : Post [.bool]} {m : Mem 64}
    (hQ : ∀ (ok : Bool) slab' m', K6BufOk slab' → slab'.length = kbuf.length →
      slab'[khNv]? = kbuf[khNv]? → slab'[khOrigNc]? = kbuf[khOrigNc]? →
      slab'[khAcap]? = kbuf[khAcap]? →
      (kbuf[khNc]?.getD 0#32).toNat ≤ (slab'[khNc]?.getD 0#32).toNat →
      (∀ cid < (kbuf[khNc]?.getD 0#32).toNat, slab'[2400 + cid]? = kbuf[2400 + cid]?) →
      (array (t := i32) pk slab' ⋆ R) m' → Q (ok, ()) m')
    (ha : AnaPost kbuf kb) (hm : (array (t := i32) pk kb ⋆ R) m) (ok : Bool) :
    Q (ok, ()) m :=
  hQ ok kb m ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2 hm

private theorem propKeep_to_anaQ {pk : BitVec 64} {kbuf kb : List (BitVec 32)} {R : Mem 64 → Prop}
    {Q : Post [.bool]} {m : Mem 64}
    (hQ : ∀ (ok : Bool) slab' m', K6BufOk slab' → slab'.length = kbuf.length →
      slab'[khNv]? = kbuf[khNv]? → slab'[khOrigNc]? = kbuf[khOrigNc]? →
      slab'[khAcap]? = kbuf[khAcap]? →
      (kbuf[khNc]?.getD 0#32).toNat ≤ (slab'[khNc]?.getD 0#32).toNat →
      (∀ cid < (kbuf[khNc]?.getD 0#32).toNat, slab'[2400 + cid]? = kbuf[2400 + cid]?) →
      (array (t := i32) pk slab' ⋆ R) m' → Q (ok, ()) m')
    (hpk : PropKeep kbuf kb) (hm : (array (t := i32) pk kb ⋆ R) m) (ok : Bool) :
    Q (ok, ()) m :=
  anaPost_to_Q hQ (anaPost_of_propKeep hpk) hm ok

private theorem ana_call_anacl {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {pk : BitVec 64} {kbuf kb : List (BitVec 32)} {R : Mem 64 → Prop}
    {cid skip_v : BitVec 32} {m : Mem 64} {kcont : Tup Val [] → Expr Val Cont [.bool]}
    (hAnaCl : Γ.Has "kissat_def_kitten_analyze_clause_fallback"
      defKittenAnalyzeClauseFallbackSpec)
    (hpk : PropKeep kbuf kb) (hm : (array (t := i32) pk kb ⋆ R) m)
    (hk : ∀ kb' m', PropKeep kbuf kb' → (array (t := i32) pk kb' ⋆ R) m' →
      wp Γ Q X (kcont ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := [])
      "kissat_def_kitten_analyze_clause_fallback"
      (.var pk, .var cid, .var skip_v, ()) kcont) m := by
  refine wp_call_of_spec _ _ (hAnaCl (pk, cid, skip_v, ()) m _ X ?_)
  refine ⟨kb, R, hpk.1, hm, fun kb' m' hlen hpres hm' => ?_⟩
  exact hk kb' m' (propKeep_of_ana_cl hpk hlen hpres) hm'

private theorem ana_call_bt {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {pk : BitVec 64} {kbuf kb : List (BitVec 32)} {R : Mem 64 → Prop}
    {lvl : BitVec 32} {m : Mem 64} {kcont : Tup Val [] → Expr Val Cont [.bool]}
    (hBt : Γ.Has "kissat_def_kitten_backtrack_fallback" defKittenBacktrackFallbackSpec)
    (hpk : PropKeep kbuf kb) (hm : (array (t := i32) pk kb ⋆ R) m)
    (hk : ∀ kb' m', PropKeep kbuf kb' → (array (t := i32) pk kb' ⋆ R) m' →
      wp Γ Q X (kcont ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := [])
      "kissat_def_kitten_backtrack_fallback" (.var pk, .var lvl, ()) kcont) m := by
  refine wp_call_of_spec _ _ (hBt (pk, lvl, ()) m _ X ?_)
  refine ⟨kb, R, k6BufOk_base_ge hpk.1, hm, fun kb' m' hlen hpres hm' => ?_⟩
  exact hk kb' m' (propKeep_of_backtrack hpk hlen hpres) hm'

private theorem ana_call_mtf {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {pk : BitVec 64} {kbuf kb : List (BitVec 32)} {R : Mem 64 → Prop}
    {v : BitVec 32} {m : Mem 64} {kcont : Tup Val [] → Expr Val Cont [.bool]}
    (hMtf : Γ.Has "kissat_def_kitten_mtf_fallback" defKittenMtfFallbackSpec)
    (hpk : PropKeep kbuf kb) (hm : (array (t := i32) pk kb ⋆ R) m)
    (hk : ∀ kb' m', PropKeep kbuf kb' → (array (t := i32) pk kb' ⋆ R) m' →
      wp Γ Q X (kcont ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := [])
      "kissat_def_kitten_mtf_fallback" (.var pk, .var v, ()) kcont) m := by
  refine wp_call_of_spec _ _ (hMtf (pk, v, ()) m _ X ?_)
  refine ⟨kb, R, k6BufOk_base_ge hpk.1, hm, fun kb' m' hlen hpres hm' => ?_⟩
  exact hk kb' m' (propKeep_of_mtf hpk hlen hpres) hm'

private theorem ana_call_watch {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {pk : BitVec 64} {kbuf kb : List (BitVec 32)} {R : Mem 64 → Prop}
    {cid l0 l1 sz : BitVec 32} {m : Mem 64} {kcont : Tup Val [] → Expr Val Cont [.bool]}
    (hWatch : Γ.Has "kissat_def_kitten_watch_fallback" defKittenWatchFallbackSpec)
    (ha : AnaPost kbuf kb) (hm : (array (t := i32) pk kb ⋆ R) m)
    (hk : ∀ kb' m', AnaPost kbuf kb' → (array (t := i32) pk kb' ⋆ R) m' →
      wp Γ Q X (kcont ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [])
      "kissat_def_kitten_watch_fallback" (.var pk, .var cid, .var l0, .var l1, .var sz, ())
      kcont) m := by
  refine wp_call_of_spec _ _ (hWatch (pk, cid, l0, l1, sz, ()) m _ X ?_)
  refine ⟨kb, R, k6BufOk_base_ge ha.1, hm, fun kb' m' hlen hpres hm' => ?_⟩
  exact hk kb' m' (anaPost_of_watch ha hlen hpres) hm'

private theorem ana_call_assign {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {pk : BitVec 64} {kbuf kb : List (BitVec 32)} {R : Mem 64 → Prop}
    {l cid : BitVec 32} {m : Mem 64} {kcont : Tup Val [] → Expr Val Cont [.bool]}
    (hAssign : Γ.Has "kissat_def_kitten_assign_fallback" defKittenAssignFallbackSpec)
    (ha : AnaPost kbuf kb) (hm : (array (t := i32) pk kb ⋆ R) m)
    (hk : ∀ kb' m', AnaPost kbuf kb' → (array (t := i32) pk kb' ⋆ R) m' →
      wp Γ Q X (kcont ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := [])
      "kissat_def_kitten_assign_fallback" (.var pk, .var l, .var cid, ()) kcont) m := by
  refine wp_call_of_spec _ _ (hAssign (pk, l, cid, ()) m _ X ?_)
  refine ⟨kb, R, k6BufOk_base_ge ha.1, hm, fun kb' m' hlen hpres hm' => ?_⟩
  exact hk kb' m' (anaPost_of_assign ha hlen hpres) hm'

/-! ## Sub-Expression Peelers for Phase Splitting -/

private def aDflt : (t : Ty) → Val t
  | .bool => false | .bits _ => 0 | .float _ => 0 | .pair a b => (aDflt a, aDflt b)
private def aDfltT : (ts : List Ty) → Tup Val ts
  | [] => () | t :: r => (aDflt t, aDfltT r)

private def aSLd {L rs} (v : BitVec 32) : Expr Val L rs → Expr Val L rs
  | .load (.bits 32) _ k => k v | _ => .hlt
private def aSLt {L rs} : Expr Val L rs → Expr Val L rs
  | .let_ (ts := ts) _ k => k (aDfltT ts) | _ => .hlt
private def aSL2 {L rs} : Expr Val L rs → Expr Val L rs
  | .let_ (ts := t1) _ k1 => match k1 (aDfltT t1) with
    | .let_ (ts := t2) _ k2 => k2 (aDfltT t2) | _ => .hlt
  | _ => .hlt
private def aSL3 {L rs} : Expr Val L rs → Expr Val L rs
  | .let_ (ts := t1) _ k1 => match k1 (aDfltT t1) with
    | .let_ (ts := t2) _ k2 => match k2 (aDfltT t2) with
      | .let_ (ts := t3) _ k3 => k3 (aDfltT t3) | _ => .hlt
    | _ => .hlt
  | _ => .hlt
private def aSLd3 {L rs} (v : BitVec 32) (e : Expr Val L rs) : Expr Val L rs := aSLd v (aSL3 e)
private def aSSt3 {L rs} : Expr Val L rs → Expr Val L rs
  | e => match aSL3 e with | .store _ _ r => r | _ => .hlt
private def aSJF {L rs} : Expr Val L rs → Expr Val L rs | .jnz _ _ e => e | _ => .hlt

private def aSGrpB1 {rs} (x : BitVec 32) : Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[.bits 32]]) bs _ =>
      match bs ((fun _ _ => True), ()) with | .cons b _ => b (x, ())
  | _ => .hlt
private def aSGrpB2 {rs} (x y : BitVec 32) : Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[.bits 32, .bits 32]]) bs _ =>
      match bs ((fun _ _ => True), ()) with | .cons b _ => b (x, y, ())
  | _ => .hlt
private def aSGrpB3 {rs} (x y z : BitVec 32) : Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[.bits 32, .bits 32, .bits 32]]) bs _ =>
      match bs ((fun _ _ => True), ()) with | .cons b _ => b (x, y, z, ())
  | _ => .hlt
private def aSGrpBN {rs} : Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[]]) bs _ =>
      match bs ((fun _ _ => True), ()) with | .cons b _ => b ()
  | _ => .hlt

private def aMinEntryE (pk : BitVec 64) (cfl nv clvl qh b26 uip : BitVec 32) :
    Expr Val Cont [.bool] :=
  let e := aSLd3 nv (kissat_def_kitten_analyze_fallback_body Val Cont (pk, cfl, ()))
  let e := aSJF (aSLt e)
  let e := aSSt3 (aSSt3 (aSSt3 (aSSt3 e)))
  let e := match e with
    | .call (bs := []) "kissat_def_kitten_analyze_clause_fallback" _ k =>
        aSLd3 qh (aSLd3 clvl (k ()))
    | _ => .hlt
  aSGrpB2 0#32 uip (aSGrpB1 b26 e)

private def aBtAppendE (pk : BitVec 64) (cfl nv clvl qh b26 uip nana1 nana2 nres nkl jlv wi :
    BitVec 32) : Expr Val Cont [.bool] :=
  let e := aSGrpB1 0#32 (aSGrpB1 nana2 (aSLd3 nana1 (aMinEntryE pk cfl nv clvl qh b26 uip)))
  let e := aSLd3 nkl (aSLd3 nres (aSJF (aSLt e)))
  let e := aSSt3 (aSJF (aSLt (aSJF (aSLt (aSJF (aSLt (aSJF (aSL2 (aSJF (aSLt e))))))))))
  aSGrpBN (aSJF (aSLt (aSGrpB3 jlv wi 0#32 e)))

/-! ## Phase 3: Backtrack, MTF Loop, Arena Copy & Learned-Clause Append -/

private theorem ana_bt_append_wp {Γ : Env}
    (hBt : Γ.Has "kissat_def_kitten_backtrack_fallback" defKittenBacktrackFallbackSpec)
    (hMtf : Γ.Has "kissat_def_kitten_mtf_fallback" defKittenMtfFallbackSpec)
    (hWatch : Γ.Has "kissat_def_kitten_watch_fallback" defKittenWatchFallbackSpec)
    (hAssign : Γ.Has "kissat_def_kitten_assign_fallback" defKittenAssignFallbackSpec)
    {pk : BitVec 64} {kbuf kb0 : List (BitVec 32)} {R : Mem 64 → Prop}
    {Q : Post [.bool]} {X : XPost} {m0 : Mem 64}
    {cfl nv clvl qh b26 uip nana1 nana2 nres nkl jlv wi : BitVec 32}
    (hnana_le : nana2.toNat ≤ 64) (hnres_le : nres.toNat ≤ 128)
    (hnkl_pos : 0 < nkl.toNat) (hnkl_le : nkl.toNat ≤ 64)
    (hpk0 : PropKeep kbuf kb0) (hm0 : (array (t := i32) pk kb0 ⋆ R) m0)
    (hQ : ∀ (ok : Bool) slab' m', K6BufOk slab' → slab'.length = kbuf.length →
      slab'[khNv]? = kbuf[khNv]? → slab'[khOrigNc]? = kbuf[khOrigNc]? →
      slab'[khAcap]? = kbuf[khAcap]? →
      (kbuf[khNc]?.getD 0#32).toNat ≤ (slab'[khNc]?.getD 0#32).toNat →
      (∀ cid < (kbuf[khNc]?.getD 0#32).toNat, slab'[2400 + cid]? = kbuf[2400 + cid]?) →
      (array (t := i32) pk slab' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (aBtAppendE pk cfl nv clvl qh b26 uip nana1 nana2 nres nkl jlv wi) m0 := by
  dsimp only [aBtAppendE, aMinEntryE, aSGrpBN, aSGrpB3, aSGrpB2, aSGrpB1, aSJF, aSSt3, aSLd3,
    aSL3, aSL2, aSLt, aSLd, aDfltT, aDflt]
  refine ana_call_bt hBt hpk0 hm0 fun kb1 m1 hpk1 hm1 => ?_
  have hlen0 := k6BufOk_base_ge hpk1.1
  have hlt28 := k6BufOk_len_lt hpk1.1
  refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
    (fun s => s.1) (fun s => nana2.toNat - s.1.toNat)
    (fun s ms => s.1.toNat ≤ nana2.toNat ∧ PropKeep kbuf s.2 ∧ (array (t := i32) pk s.2 ⋆ R) ms)
    ?_ ?_
  · intro _ hL
    sym =>
      fsteps_nogrp
      ftactic => exact hL (0#32, kb1) m1 ⟨Nat.zero_le _, hpk1, hm1⟩
  · rintro _ ⟨ai, kbi⟩ mi ⟨hai_le, hpki, hmi⟩ hL
    rw [Blocks.get_here]; dsimp only at *
    have hkbi_l : kbi.length = kb1.length := hpki.2.1.trans hpk1.2.1.symm
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hai_lt : ai.toNat < nana2.toNat := by assumption
          refine ana_call_mtf hMtf hpki hmi fun kb' m' hpk' hm' => ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hL (ai + 1#32, kb') m' (by dsimp only; bv_omega)
                ⟨by dsimp only; bv_omega, hpk', hm'⟩
      · ftactic => exact propKeep_to_anaQ hQ hpki hmi false
      · ftactic => exact propKeep_to_anaQ hQ hpki hmi false
      · ftactic =>
          have hacap_fit := k6BufOk_acap_fit hpki.1
          unfold khAcap at hacap_fit
          rw [m7_getD_eq (by omega)] at hacap_fit
          have hnc_lt : kbi[1].toNat < 256 := by
            have h : ¬(256#32).toNat ≤ kbi[1].toNat := by assumption
            bv_omega
          have hfit_al := k6BufOk_alen_le hpki.1
          unfold khAlen khAcap at hfit_al
          rw [m7_getD_eq (by omega), m7_getD_eq (by omega)] at hfit_al
          have hfit : kbi[14].toNat + nkl.toNat + nres.toNat ≤ kbi[15].toNat := by
            have h0 : ¬kbi[15].toNat < (kbi[14].toNat + nkl.toNat + nres.toNat) % 2 ^ 32 := by
              assumption
            omega
          have h15_opt : kbi[15]? = some kbi[15] := List.getElem?_eq_getElem (by omega)
          have h1_opt : kbi[1]? = some kbi[1] := List.getElem?_eq_getElem (by omega)
          have hoff_le : 2912 + kbi[14].toNat + nkl.toNat + nres.toNat ≤ kbi.length := by
            omega
          clear hc
          generalize kbi[1] = nc0 at hnc_lt h1_opt ⊢
          generalize kbi[14] = off0 at hfit hoff_le ⊢
          generalize kbi[15] = acap0 at hacap_fit hfit_al hfit h15_opt
          refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
            (fun s => s.1) (fun s => nkl.toNat - s.1.toNat)
            (fun s ms => s.1.toNat ≤ nkl.toNat ∧ PropKeep kbuf s.2 ∧
              s.2[1]? = some nc0 ∧ s.2[15]? = some acap0 ∧
              (array (t := i32) pk s.2 ⋆ R) ms) ?_ ?_
          · intro _ hL1
            sym =>
              fsteps_nogrp
              ftactic => exact hL1 (0#32, kbi) mi ⟨Nat.zero_le _, hpki, h1_opt, h15_opt, hmi⟩
          · rintro _ ⟨i1, kbc1⟩ mc1 ⟨hi1_le, hpkc1, h1c1, h15c1, hmc1⟩ hL1
            rw [Blocks.get_here]; dsimp only at *
            have hkbc1_l : kbc1.length = kb1.length := hpkc1.2.1.trans hpk1.2.1.symm
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hi1_lt : i1.toNat < nkl.toNat := by assumption
                  refine hL1 (i1 + 1#32, _) _ (by dsimp only; bv_omega)
                    ⟨by dsimp only; bv_omega, ?_, ?_, ?_, by assumption⟩
                  · subst_eqs
                    exact propKeep_set hpkc1 ⟨by bv_omega, by bv_omega, by bv_omega,
                      by bv_omega, by bv_omega, by bv_omega⟩ _
                  · subst_eqs; rw [List.getElem?_set_ne (by bv_omega)]; exact h1c1
                  · subst_eqs; rw [List.getElem?_set_ne (by bv_omega)]; exact h15c1
              · ftactic =>
                  refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
                    (fun s => s.1) (fun s => nres.toNat - s.1.toNat)
                    (fun s ms => s.1.toNat ≤ nres.toNat ∧ PropKeep kbuf s.2 ∧
                      s.2[1]? = some nc0 ∧ s.2[15]? = some acap0 ∧
                      (array (t := i32) pk s.2 ⋆ R) ms) ?_ ?_
                  · intro _ hL2
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hL2 (0#32, kbc1) mc1 ⟨Nat.zero_le _, hpkc1, h1c1, h15c1, hmc1⟩
                  · rintro _ ⟨i2, kbc2⟩ mc2 ⟨hi2_le, hpkc2, h1c2, h15c2, hmc2⟩ hL2
                    rw [Blocks.get_here]; dsimp only at *
                    have hkbc2_l : kbc2.length = kb1.length := hpkc2.2.1.trans hpk1.2.1.symm
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hi2_lt : i2.toNat < nres.toNat := by assumption
                          refine hL2 (i2 + 1#32, _) _ (by dsimp only; bv_omega)
                            ⟨by dsimp only; bv_omega, ?_, ?_, ?_, by assumption⟩
                          · subst_eqs
                            exact propKeep_set hpkc2 ⟨by bv_omega, by bv_omega, by bv_omega,
                              by bv_omega, by bv_omega, by bv_omega⟩ _
                          · subst_eqs; rw [List.getElem?_set_ne (by bv_omega)]; exact h1c2
                          · subst_eqs; rw [List.getElem?_set_ne (by bv_omega)]; exact h15c2
                      · ftactic =>
                          have happ : AnaPost kbuf
                              ((((((kbc2.set 14 (off0 + nkl + nres)).set
                                (1888 + nc0.toNat) off0).set
                                (2144 + nc0.toNat) (nkl ||| 0x40000000#32)).set
                                (2400 + nc0.toNat) nres).set
                                1 (nc0 + 1#32))) := by
                            refine analyze_append_anaPost hpkc2 ?_ hnc_lt hnkl_le hnres_le ?_
                            · rw [h1c2]; rfl
                            · rw [h15c2]; simpa using hfit
                          refine ana_call_assign (kbuf := kbuf) hAssign ?_ (by assumption)
                            fun kb' m' ha' hm' => anaPost_to_Q hQ ha' hm' true
                          subst_eqs
                          have he1 : (1888#32 + nc0).toNat = 1888 + nc0.toNat := by bv_omega
                          have he2 : (2144#32 + nc0).toNat = 2144 + nc0.toNat := by bv_omega
                          have he3 : (2400#32 + nc0).toNat = 2400 + nc0.toNat := by bv_omega
                          simpa only [Nat.reduceDiv, he1, he2, he3] using happ
                      · ftactic =>
                          have happ : AnaPost kbuf
                              ((((((kbc2.set 14 (off0 + nkl + nres)).set
                                (1888 + nc0.toNat) off0).set
                                (2144 + nc0.toNat) (nkl ||| 0x40000000#32)).set
                                (2400 + nc0.toNat) nres).set
                                1 (nc0 + 1#32))) := by
                            refine analyze_append_anaPost hpkc2 ?_ hnc_lt hnkl_le hnres_le ?_
                            · rw [h1c2]; rfl
                            · rw [h15c2]; simpa using hfit
                          refine ana_call_watch (kbuf := kbuf) hWatch ?_ (by assumption)
                            fun kbw' mw' haw' hmw' => ?_
                          · subst_eqs
                            have he1 : (1888#32 + nc0).toNat = 1888 + nc0.toNat := by bv_omega
                            have he2 : (2144#32 + nc0).toNat = 2144 + nc0.toNat := by bv_omega
                            have he3 : (2400#32 + nc0).toNat = 2400 + nc0.toNat := by bv_omega
                            simpa only [Nat.reduceDiv, he1, he2, he3] using happ
                          · exact ana_call_assign hAssign haw' hmw'
                              fun kb' m' ha' hm' => anaPost_to_Q hQ ha' hm' true

/-! ## Phase 2: Flag Clear, Validation, Jump-Level Scan & Swap -/

private theorem ana_min_jlv_wp {Γ : Env}
    (hBt : Γ.Has "kissat_def_kitten_backtrack_fallback" defKittenBacktrackFallbackSpec)
    (hMtf : Γ.Has "kissat_def_kitten_mtf_fallback" defKittenMtfFallbackSpec)
    (hWatch : Γ.Has "kissat_def_kitten_watch_fallback" defKittenWatchFallbackSpec)
    (hAssign : Γ.Has "kissat_def_kitten_assign_fallback" defKittenAssignFallbackSpec)
    {pk : BitVec 64} {kbuf kb0 : List (BitVec 32)} {R : Mem 64 → Prop}
    {Q : Post [.bool]} {X : XPost} {m0 : Mem 64}
    {cfl nv clvl qh b26 uip : BitVec 32}
    (hnv_le : nv.toNat ≤ 64)
    (hpk0 : PropKeep kbuf kb0) (hm0 : (array (t := i32) pk kb0 ⋆ R) m0)
    (hQ : ∀ (ok : Bool) slab' m', K6BufOk slab' → slab'.length = kbuf.length →
      slab'[khNv]? = kbuf[khNv]? → slab'[khOrigNc]? = kbuf[khOrigNc]? →
      slab'[khAcap]? = kbuf[khAcap]? →
      (kbuf[khNc]?.getD 0#32).toNat ≤ (slab'[khNc]?.getD 0#32).toNat →
      (∀ cid < (kbuf[khNc]?.getD 0#32).toNat, slab'[2400 + cid]? = kbuf[2400 + cid]?) →
      (array (t := i32) pk slab' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (aMinEntryE pk cfl nv clvl qh b26 uip) m0 := by
  have hlen0 := k6BufOk_base_ge hpk0.1
  have hlt28 := k6BufOk_len_lt hpk0.1
  have hkb0_l := hpk0.2.1
  dsimp only [aMinEntryE, aSGrpB2, aSGrpB1, aSJF, aSSt3, aSLd3, aSL3, aSL2, aSLt, aSLd,
    aDfltT, aDflt]
  sym =>
    fsteps_nogrp
    ftactic =>
      generalize kb0[16] = nana1
      refine wp_join_state1 (t := i32) (α := BitVec 32) (fun x => x)
        (fun x mx => mx = m0 ∧ x.toNat ≤ 64) ?_ ?_
      · intro _ nana2 mx ⟨rfl, hnana_le⟩
        rw [Blocks.get_here]; dsimp only at *
        refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
          (fun s => s.1) (fun s => nana2.toNat - s.1.toNat)
          (fun s ms => s.1.toNat ≤ nana2.toNat ∧ PropKeep kbuf s.2 ∧
            (array (t := i32) pk s.2 ⋆ R) ms) ?_ ?_
        · intro _ hL
          sym =>
            fsteps_nogrp
            ftactic => exact hL (0#32, kb0) mx ⟨Nat.zero_le _, hpk0, hm0⟩
        · rintro _ ⟨ai, kbi⟩ mi ⟨hai_le, hpki, hmi⟩ hL
          rw [Blocks.get_here]; dsimp only at *
          have hkbi_l : kbi.length = kb0.length := hpki.2.1.trans hkb0_l.symm
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hai_lt : ai.toNat < nana2.toNat := by assumption
                refine wp_join_state0 (fun kb' m' =>
                    PropKeep kbuf kb' ∧ (array (t := i32) pk kb' ⋆ R) m')
                  (fun _ kb' m' ⟨hpk', hm'⟩ => by
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hL (ai + 1#32, kb') m' (by dsimp only; bv_omega)
                          ⟨by dsimp only; bv_omega, hpk', hm'⟩)
                  (fun _ hJc => ?_)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine hJc _ _ ⟨?_, by assumption⟩
                      subst_eqs
                      have hav_lt : (kbi[(480#32 + ai).toNat]'(by bv_omega)).toNat < nv.toNat := by
                        have h0 : (kbi[(480 + ai.toNat) % 2 ^ 32]'(by bv_omega)).toNat <
                            nv.toNat := by assumption
                        have he := m7_get_congr (xs := kbi) (by bv_omega :
                          (480#32 + ai).toNat = (480 + ai.toNat) % 2 ^ 32)
                          (by bv_omega) (by bv_omega)
                        rw [he]; exact h0
                      exact propKeep_set hpki ⟨by bv_omega, by bv_omega, by bv_omega,
                        by bv_omega, by bv_omega, by bv_omega⟩ _
                  · ftactic => exact hJc kbi mi ⟨hpki, hmi⟩
            · ftactic => exact propKeep_to_anaQ hQ hpki hmi false
            · ftactic => exact propKeep_to_anaQ hQ hpki hmi false
            · ftactic => exact propKeep_to_anaQ hQ hpki hmi false
            · ftactic => exact propKeep_to_anaQ hQ hpki hmi false
            · ftactic => exact propKeep_to_anaQ hQ hpki hmi false
            · ftactic =>
                have hnres_le : kbi[18].toNat ≤ 128 := by
                  have h : ¬(128#32).toNat < kbi[18].toNat := by assumption
                  bv_omega
                have hnkl_pos : 0 < kbi[17].toNat := by
                  have h : ¬kbi[17] = 0#32 := by assumption
                  bv_omega
                have hnkl_le : kbi[17].toNat ≤ 64 := by
                  have h : ¬(64#32).toNat < kbi[17].toNat := by assumption
                  bv_omega
                generalize kbi[18] = nres at hnres_le ⊢
                generalize kbi[17] = nkl at hnkl_pos hnkl_le ⊢
                have hpk_uip : PropKeep kbuf (kbi.set 544 uip) :=
                  propKeep_set hpki ⟨by omega, by omega, by omega, by omega, by omega,
                    by omega⟩ _
                refine wp_while_state (ts := [i32, i32, i32])
                  (α := BitVec 32 × BitVec 32 × BitVec 32)
                  (fun s => (s.1, s.2.1, s.2.2, ()))
                  (fun s => nkl.toNat - s.2.2.toNat)
                  (fun s ms => (array (t := i32) pk (kbi.set 544 uip) ⋆ R) ms ∧
                    s.2.2.toNat ≤ nkl.toNat ∧
                    (nkl.toNat ≥ 2 → s.2.1.toNat < nkl.toNat)) ?_ ?_
                · intro _ hLj
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine hLj (0#32, 1#32, 1#32) _ ⟨?_, by bv_omega, fun _ => by bv_omega⟩
                      subst_eqs; exact by assumption
                · rintro _ ⟨jlvl, wi, i⟩ mj ⟨hmj, hi_le, hwi_lt⟩ hLj
                  rw [Blocks.get_here]; dsimp only at *
                  have hkb_uip_l : (kbi.set 544 uip).length = kb0.length := by
                    simp [List.length_set, hkbi_l]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hi_lt : i.toNat < nkl.toNat := by assumption
                        refine wp_join_state (ts := [i32, i32])
                          (α := BitVec 32 × BitVec 32) (fun b => (b.1, b.2, ()))
                          (fun b mb => mb = mj ∧ (nkl.toNat ≥ 2 → b.2.toNat < nkl.toNat))
                          ?_ ?_
                        · rintro _ ⟨jl', wi'⟩ mb ⟨rfl, hwi'⟩
                          rw [Blocks.get_here]; dsimp only at *
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact hLj (jl', wi', i + 1#32) mb (by dsimp only; bv_omega)
                                ⟨hmj, by dsimp only; bv_omega, hwi'⟩
                        · intro _ hJj
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine wp_join_state (ts := [i32, i32])
                                  (α := BitVec 32 × BitVec 32) (fun b => (b.1, b.2, ()))
                                  (fun b mb => mb = mj ∧ (nkl.toNat ≥ 2 → b.2.toNat < nkl.toNat))
                                  (fun _ b mb h => by rw [Blocks.get_here]; exact hJj b mb h)
                                  (fun _ hJj2 => ?_)
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact hJj2 (_, i) mj ⟨rfl, fun _ => hi_lt⟩
                                  · ftactic => exact hJj2 (jlvl, wi) mj ⟨rfl, hwi_lt⟩
                            · ftactic => exact hJj (jlvl, wi) mj ⟨rfl, hwi_lt⟩
                    · ftactic =>
                        refine wp_join_state0 (fun kb' m' =>
                            PropKeep kbuf kb' ∧ (array (t := i32) pk kb' ⋆ R) m') ?_ ?_
                        · intro _ kb' m' ⟨hpk', hm'⟩
                          rw [Blocks.get_here]
                          have hbt := ana_bt_append_wp hBt hMtf hWatch hAssign
                            (cfl := cfl) (nv := nv) (clvl := clvl) (qh := qh) (b26 := b26)
                            (uip := uip) (nana1 := nana1) (nana2 := nana2) (nres := nres)
                            (nkl := nkl) (jlv := jlvl) (wi := wi) (X := X)
                            hnana_le hnres_le hnkl_pos hnkl_le hpk' hm' hQ
                          dsimp only [aBtAppendE, aMinEntryE, aSGrpBN, aSGrpB3, aSGrpB2,
                            aSGrpB1, aSJF, aSSt3, aSLd3, aSL3, aSL2, aSLt, aSLd,
                            aDfltT, aDflt] at hbt
                          exact hbt
                        · intro _ hJs
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hnkl2 : 2 ≤ nkl.toNat := by
                                  have h : (2#32).toNat ≤ nkl.toNat := by assumption
                                  bv_omega
                                have hwi_b := hwi_lt hnkl2
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine hJs _ _ ⟨?_, by assumption⟩
                                    subst_eqs
                                    exact propKeep_set (propKeep_set hpk_uip
                                      ⟨by omega, by omega, by omega, by omega, by omega,
                                        by omega⟩ _)
                                      ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega,
                                        by bv_omega, by bv_omega⟩ _
                            · ftactic => exact hJs _ mj ⟨hpk_uip, hmj⟩
                            · ftactic => exact hJs _ mj ⟨hpk_uip, hmj⟩
      · intro _ hJn
        sym =>
          fsteps_nogrp
          · ftactic => exact ⟨rfl, by decide⟩
          · ftactic =>
              have hle : nana1.toNat ≤ 64 := by
                have h : ¬(64#32).toNat < nana1.toNat := by assumption
                bv_omega
              exact ⟨rfl, hle⟩

/-! ## Phase 1: Entry, Initial Clause Analysis & UIP Loop -/

/-- Canonical FrameCalc WP proof for `kissat_def_kitten_analyze_fallback`. -/
public theorem kissat_def_kitten_analyze_fallback_wp (Γ : Env)
    (hAnaCl : Γ.Has "kissat_def_kitten_analyze_clause_fallback"
      defKittenAnalyzeClauseFallbackSpec)
    (hBt : Γ.Has "kissat_def_kitten_backtrack_fallback" defKittenBacktrackFallbackSpec)
    (hMtf : Γ.Has "kissat_def_kitten_mtf_fallback" defKittenMtfFallbackSpec)
    (hWatch : Γ.Has "kissat_def_kitten_watch_fallback" defKittenWatchFallbackSpec)
    (hAssign : Γ.Has "kissat_def_kitten_assign_fallback" defKittenAssignFallbackSpec) :
    ∀ a m Q X, defKittenAnalyzeFallbackSpec a m Q X →
      Func.wp Γ kissat_def_kitten_analyze_fallback_body a m Q X := by
  rintro ⟨pk, cfl, ⟨⟩⟩ m0 Q X ⟨kbuf, R, hok0, hm0, hQ⟩
  have hlen0 := k6BufOk_base_ge hok0
  have hlt28 := k6BufOk_len_lt hok0
  unfold Func.wp kissat_def_kitten_analyze_fallback_body
  sym =>
    fsteps_nogrp
    · ftactic => exact propKeep_to_anaQ hQ (propKeep_refl hok0) hm0 false
    · ftactic =>
        have hnv_le : kbuf[0].toNat ≤ 64 := by
          have h : ¬(64#32).toNat < kbuf[0].toNat := by assumption
          bv_omega
        generalize kbuf[0] = nv at hnv_le ⊢
        have hpk4 : PropKeep kbuf
            ((((kbuf.set 17 1#32).set 16 0#32).set 18 0#32).set 20 0#32) :=
          propKeep_set (propKeep_set (propKeep_set (propKeep_set (propKeep_refl hok0)
            ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ _)
            ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ _)
            ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ _)
            ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ _
        refine ana_call_anacl (kbuf := kbuf) hAnaCl ?_ (by assumption) fun kb1 m1 hpk1 hm1 => ?_
        · subst_eqs; simpa only [Nat.reduceDiv] using hpk4
        · have hkb1_l := hpk1.2.1
          clear hm0 hpk4
          sym =>
            fsteps_nogrp
            ftactic =>
              generalize kb1[3] = clvl
              generalize kb1[5] = qh
              refine wp_join_state1 (t := i32) (α := BitVec 32) (fun x => x)
                (fun x mx => mx = m1 ∧ x.toNat ≤ 64) ?_ ?_
              · intro _ idx0 mx ⟨rfl, hidx0_le⟩
                rw [Blocks.get_here]; dsimp only at *
                refine wp_while_break_state (brkTs := [i32, i32]) (lpTs := [i32])
                  (β := BitVec 32 × BitVec 32 × List (BitVec 32))
                  (α := BitVec 32 × List (BitVec 32))
                  (fun b => (b.1, b.2.1, ()))
                  (fun b mb => PropKeep kbuf b.2.2 ∧ (array (t := i32) pk b.2.2 ⋆ R) mb)
                  (fun s => (s.1, ()))
                  (fun s => s.1.toNat)
                  (fun s ms => s.1.toNat ≤ 64 ∧ PropKeep kbuf s.2 ∧
                    (array (t := i32) pk s.2 ⋆ R) ms) ?_ ?_ ?_
                · rintro _ ⟨_, uip, kbb⟩ mb ⟨hpkb, hmb⟩
                  rw [Blocks.get_here]; dsimp only at *
                  have hmin := ana_min_jlv_wp hBt hMtf hWatch hAssign (X := X)
                    (cfl := cfl) (nv := nv) (clvl := clvl) (qh := qh) (b26 := idx0) (uip := uip)
                    hnv_le hpkb hmb hQ
                  dsimp only [aMinEntryE, aSGrpB2, aSGrpB1, aSJF, aSSt3, aSLd3, aSL3, aSL2, aSLt,
                    aSLd, aDfltT, aDflt] at hmin
                  exact hmin
                · rintro _ _ ⟨idx, kbi⟩ mi hB hL ⟨hidx_le, hpki, hmi⟩
                  rw [Blocks.get_here]; dsimp only at *
                  have hkbi_l := hpki.2.1
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hB (idx, 0xFFFFFFFF#32, kbi) mi ⟨hpki, hmi⟩
                    · ftactic =>
                        have hidx_pos : 0 < idx.toNat := by
                          have h : ¬idx = 0#32 := by assumption
                          bv_omega
                        have hidx1 : (idx - 1#32).toNat = idx.toNat - 1 := m7_sub1_toNat hidx_pos
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
                              (fun s => s.1)
                              (fun s ms => PropKeep kbuf s.2 ∧ (array (t := i32) pk s.2 ⋆ R) ms)
                              (fun _ ⟨_, kb'⟩ m' ⟨hpk', hm'⟩ => by
                                rw [Blocks.get_here]
                                exact hL (idx - 1#32, kb') m' (by dsimp only; omega)
                                  ⟨by dsimp only; omega, hpk', hm'⟩)
                              (fun _ hJ2 => ?_)
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine hB (idx - 1#32, _, _) _ ⟨?_, by assumption⟩
                                  subst_eqs
                                  exact propKeep_set hpki ⟨by omega, by omega, by omega, by omega,
                                    by omega, by omega⟩ _
                              · ftactic =>
                                  refine hB (idx - 1#32, _, _) _ ⟨?_, by assumption⟩
                                  subst_eqs
                                  exact propKeep_set hpki ⟨by omega, by omega, by omega, by omega,
                                    by omega, by omega⟩ _
                              · ftactic =>
                                  refine ana_call_anacl (kbuf := kbuf) hAnaCl ?_ (by assumption)
                                    fun kb' m' hpk' hm' =>
                                      hJ2 (0xFFFFFFFF#32, kb') m' ⟨hpk', hm'⟩
                                  subst_eqs
                                  exact propKeep_set hpki ⟨by omega, by omega, by omega, by omega,
                                    by omega, by omega⟩ _
                              · ftactic => exact hJ2 (0xFFFFFFFF#32, kbi) mi ⟨hpki, hmi⟩
                              · ftactic => exact hJ2 (0xFFFFFFFF#32, kbi) mi ⟨hpki, hmi⟩
                              · ftactic => exact hJ2 (0xFFFFFFFF#32, kbi) mi ⟨hpki, hmi⟩
                    · ftactic => exact hB (idx, 0xFFFFFFFF#32, kbi) mi ⟨hpki, hmi⟩
                · intro _ _ _ hL
                  sym =>
                    fsteps_nogrp
                    ftactic => exact hL (idx0, kb1) mx ⟨hidx0_le, hpk1, hm1⟩
              · intro _ hJi
                sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨rfl, by decide⟩
                  · ftactic =>
                      have hle : qh.toNat ≤ 64 := by
                        have h : ¬(64#32).toNat < qh.toNat := by assumption
                        bv_omega
                      exact ⟨rfl, hle⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition
