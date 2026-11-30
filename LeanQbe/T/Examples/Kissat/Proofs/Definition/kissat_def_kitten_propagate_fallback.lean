/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_propagate_fallback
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
# WP Soundness Proof for `kissat_def_kitten_propagate_fallback`
(`Proofs.Definition.kissat_def_kitten_propagate_fallback`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private theorem propKeep_to_Q {pk : BitVec 64} {kbuf kb : List (BitVec 32)} {R : Mem 64 → Prop}
    {Q : Post [i32]} {m : Mem 64}
    (hQ : ∀ r slab' m', K6BufOk slab' → slab'.length = kbuf.length →
      slab'[khNv]? = kbuf[khNv]? → slab'[khNc]? = kbuf[khNc]? →
      slab'[khOrigNc]? = kbuf[khOrigNc]? → slab'[khAcap]? = kbuf[khAcap]? →
      (∀ cid < 256, slab'[1888 + cid]? = kbuf[1888 + cid]? ∧
        slab'[2144 + cid]? = kbuf[2144 + cid]? ∧
        slab'[2400 + cid]? = kbuf[2400 + cid]?) →
      (array (t := i32) pk slab' ⋆ R) m' → Q (r, ()) m')
    (hpk : PropKeep kbuf kb) (hm : (array (t := i32) pk kb ⋆ R) m) (r : BitVec 32) :
    Q (r, ()) m :=
  hQ r kb m hpk.1 hpk.2.1 hpk.2.2.1 hpk.2.2.2.1 hpk.2.2.2.2.1 hpk.2.2.2.2.2.2.1
    hpk.2.2.2.2.2.2.2 hm

private def PropKeep4 (kbuf : List (BitVec 32)) (qh : BitVec 32) (kb : List (BitVec 32)) : Prop :=
  PropKeep kbuf kb ∧ kb[4]? = some qh

private theorem propKeep4_set {kbuf kb : List (BitVec 32)} {qh : BitVec 32}
    (h : PropKeep4 kbuf qh kb) {idx : Nat}
    (hidx : idx ≠ 0 ∧ idx ≠ 1 ∧ idx ≠ 2 ∧ idx ≠ 4 ∧ idx ≠ 14 ∧ idx ≠ 15 ∧
      ¬(1888 ≤ idx ∧ idx < 2656))
    (val : BitVec 32) : PropKeep4 kbuf qh (kb.set idx val) :=
  ⟨propKeep_set h.1 ⟨hidx.1, hidx.2.1, hidx.2.2.1, hidx.2.2.2.2.1, hidx.2.2.2.2.2.1,
    hidx.2.2.2.2.2.2⟩ val, by rw [List.getElem?_set_ne (by omega)]; exact h.2⟩

private theorem propKeep4_of_assign {kbuf kb kb' : List (BitVec 32)} {qh : BitVec 32}
    (h : PropKeep4 kbuf qh kb) (hlen : kb'.length = kb.length)
    (hpres : ∀ idx < kb.length, idx ≠ khTrlEnd → idx ≠ khUnass → (idx < 32 ∨ 480 ≤ idx) →
      (idx < 608 ∨ 736 ≤ idx) → kb'[idx]? = kb[idx]?) :
    PropKeep4 kbuf qh kb' := by
  have hge := k6BufOk_base_ge h.1.1
  refine ⟨propKeep_of_assign h.1 hlen hpres, ?_⟩
  unfold khTrlEnd khUnass at hpres
  rw [hpres 4 (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact h.2

private theorem propKeep_acap_fit {kbuf kb : List (BitVec 32)} {acap : BitVec 32}
    (hpk : PropKeep kbuf kb) (hac : kbuf[15]? = some acap) :
    2912 + acap.toNat ≤ kb.length := by
  have hfit := k6BufOk_acap_fit hpk.1
  unfold khAcap at hfit
  have h15 : kb[15]? = some acap := hpk.2.2.2.2.2.2.1.trans hac
  rw [h15] at hfit; simpa using hfit

private theorem prop_clause_fit {kbuf kb : List (BitVec 32)} {nc acap cid : BitVec 32}
    (hpk : PropKeep kbuf kb) (hnc : kbuf[1]? = some nc) (hac : kbuf[15]? = some acap)
    (hcid : cid.toNat < nc.toNat) (hnc_le : nc.toNat ≤ 256)
    (h1888 : (1888#32 + cid).toNat < kb.length) (h2144 : (2144#32 + cid).toNat < kb.length) :
    (kb[(1888#32 + cid).toNat]'h1888).toNat +
      ((kb[(2144#32 + cid).toNat]'h2144) &&& 0xFFFF#32).toNat ≤ acap.toNat := by
  have hge := k6BufOk_base_ge hpk.1
  have hcl := k6BufOk_clause_ok hpk.1 (cid := cid.toNat) (by
    unfold khNc
    have h1 : kb[1]? = some nc := hpk.2.2.2.1.trans hnc
    rw [h1]; simpa using hcid)
  unfold khAcap at hcl
  have h15 : kb[15]? = some acap := hpk.2.2.2.2.2.2.1.trans hac
  rw [h15] at hcl
  rw [m7_getD_eq (by omega : 1888 + cid.toNat < kb.length),
    m7_getD_eq (by omega : 2144 + cid.toNat < kb.length)] at hcl
  have he1 := m7_get_congr (xs := kb) (by bv_omega : (1888#32 + cid).toNat = 1888 + cid.toNat)
    h1888 (by omega)
  have he2 := m7_get_congr (xs := kb) (by bv_omega : (2144#32 + cid).toNat = 2144 + cid.toNat)
    h2144 (by omega)
  rw [he1, he2]; simpa using hcl.1

private theorem prop_call_assign {Γ : Env} {Q : Post [i32]} {X : XPost}
    {pk : BitVec 64} {kbuf kb : List (BitVec 32)} {R : Mem 64 → Prop}
    {qh l cid : BitVec 32} {m : Mem 64} {kcont : Tup Val [] → Expr Val Cont [i32]}
    (hAssign : Γ.Has "kissat_def_kitten_assign_fallback" defKittenAssignFallbackSpec)
    (hpk4 : PropKeep4 kbuf qh kb) (hm : (array (t := i32) pk kb ⋆ R) m)
    (hk : ∀ kb' m', PropKeep4 kbuf qh kb' → (array (t := i32) pk kb' ⋆ R) m' →
      wp Γ Q X (kcont ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := [])
      "kissat_def_kitten_assign_fallback" (.var pk, .var l, .var cid, ()) kcont) m := by
  refine wp_call_of_spec _ _ (hAssign (pk, l, cid, ()) m _ X ?_)
  refine ⟨kb, R, k6BufOk_base_ge hpk4.1.1, hm,
    fun kb' m' hlen hpres hm' => ?_⟩
  exact hk kb' m' (propKeep4_of_assign hpk4 hlen hpres) hm'

/-! ## Sub-Expression Peeler for the Replacement Search & Relocation Block -/

private def pDflt : (t : Ty) → Val t
  | .bool => false | .bits _ => 0 | .float _ => 0 | .pair a b => (pDflt a, pDflt b)

private def pDfltT : (ts : List Ty) → Tup Val ts
  | [] => () | t :: r => (pDflt t, pDfltT r)

private def pSL2 {L rs} : Expr Val L rs → Expr Val L rs
  | .let_ (ts := t1) _ k1 => match k1 (pDfltT t1) with
    | .let_ (ts := t2) _ k2 => k2 (pDfltT t2) | _ => .hlt
  | _ => .hlt

private def pSL3 {L rs} : Expr Val L rs → Expr Val L rs
  | .let_ (ts := t1) _ k1 => match k1 (pDfltT t1) with
    | .let_ (ts := t2) _ k2 => match k2 (pDfltT t2) with
      | .let_ (ts := t3) _ k3 => k3 (pDfltT t3) | _ => .hlt
    | _ => .hlt
  | _ => .hlt

private def pSL4 {L rs} : Expr Val L rs → Expr Val L rs
  | .let_ (ts := t1) _ k1 => match k1 (pDfltT t1) with
    | .let_ (ts := t2) _ k2 => match k2 (pDfltT t2) with
      | .let_ (ts := t3) _ k3 => match k3 (pDfltT t3) with
        | .let_ (ts := t4) _ k4 => k4 (pDfltT t4) | _ => .hlt
      | _ => .hlt
    | _ => .hlt
  | _ => .hlt

private def pSLet {L rs} : Expr Val L rs → Expr Val L rs
  | .let_ (ts := ts) _ k => k (pDfltT ts) | _ => .hlt

private def pSLetI {L rs} (v : BitVec 32) : Expr Val L rs → Expr Val L rs
  | .let_ (ts := [.bits 32]) _ k => k (v, ()) | _ => .hlt

private def pSLetI64 {L rs} (v : BitVec 64) : Expr Val L rs → Expr Val L rs
  | .let_ (ts := [.bits 64]) _ k => k (v, ()) | _ => .hlt

private def pSLd {L rs} (v : BitVec 32) : Expr Val L rs → Expr Val L rs
  | .load (.bits 32) _ k => k v | _ => .hlt

private def pSLd3 {L rs} (v : BitVec 32) (e : Expr Val L rs) : Expr Val L rs := pSLd v (pSL3 e)

private def pSLd4 {L rs} (v : BitVec 32) (e : Expr Val L rs) : Expr Val L rs := pSLd v (pSL4 e)

private def pSSt {L rs} : Expr Val L rs → Expr Val L rs
  | .store _ _ e => e | _ => .hlt

private def pSJF {L rs} : Expr Val L rs → Expr Val L rs
  | .jnz _ _ e => e | _ => .hlt

private def pSJT {L rs} : Expr Val L rs → Expr Val L rs
  | .jnz _ e _ => e | _ => .hlt

private def pSGrpB64 {rs} (Jout : Cont [.bits 64]) (x : BitVec 64) :
    Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[.bits 64]]) bs _ =>
      match bs (Jout, ()) with | .cons b _ => b (x, ())
  | _ => .hlt

private def pSGrpKN {rs} (J : Cont []) : Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[]]) _ k => k (J, ()) | _ => .hlt

private def pRelocGrpE (pk : BitVec 64) (nc nv acap lit prev wi steps nxt off sz other :
    BitVec 32) (Jout : Cont [.bits 64]) (ticks cnt : BitVec 64) (Jcfl : Cont [])
    (Lw : Cont [.bits 64, .bits 64, .bits 32, .bits 32, .bits 32])
    (Jexit : Cont []) : Expr Val Cont [i32] :=
  let e := pSLd3 nc (kissat_def_kitten_propagate_fallback_body Val Cont (pk, ()))
  let e := pSJF (pSLet (pSJF (pSLet (pSLd3 acap (pSLd3 nv e)))))
  let e := pSGrpKN Jcfl (pSGrpB64 Jout ticks e)
  let e := pSJT (pSLet (pSLd3 0#32 (pSLd3 0#32 e)))
  let e := pSJT (pSLet (pSLd3 0#32 e))
  let e := pSLd lit (pSL4 (pSLd3 0#32 e))
  let e := pSJF (pSLet (pSLet (pSSt (pSLet (pSLd3 0#32 (pSL3 e))))))
  let e := pSLd4 0#32 (pSLetI (lit ^^^ 1#32) e)
  let e := pSGrpKN Jexit (match e with
    | .group (sig := [[.bits 64, .bits 64, .bits 32, .bits 32, .bits 32]]) bs _ =>
        match bs (Lw, ()) with | .cons b _ => b (ticks, cnt, prev, wi, steps, ())
    | _ => .hlt)
  let e := pSJT (pSLet (pSJT (pSL2 e)))
  let e := pSLd4 0#32 (pSLetI64 (cnt + 1#64) (pSLd4 nxt (pSLetI (steps + 1#32) e)))
  let e := pSJF (pSL3 e)
  let e := pSJF (pSLet (pSLd4 0#32 e))
  let e := pSJF (pSL2 (pSLetI (wi >>> (1 : Nat)) e))
  let e := pSJF (pSLet (pSLetI sz (pSLd4 0#32 (pSLd4 off (pSLetI (wi &&& 1#32) e)))))
  let e := pSJF (pSL2 (pSLd other (pSL2 (pSL4 (pSJF (pSL2 e))))))
  pSLetI64 (ticks + 1#64) (pSJF (pSLet (pSLd4 0#32 e)))

private theorem prop_reloc_grp_wp {Γ : Env}
    (hAssign : Γ.Has "kissat_def_kitten_assign_fallback" defKittenAssignFallbackSpec)
    {pk : BitVec 64} {kbuf kbw : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    {nc nv acap lit prev w wsteps nxt off sz other qh1 : BitVec 32}
    {Jout : Cont [.bits 64]} {tw visits : BitVec 64} {Jcfl Jexit : Cont []}
    {Lw : Cont [.bits 64, .bits 64, .bits 32, .bits 32, .bits 32]} {mw : Mem 64}
    (hnc_le : nc.toNat ≤ 256) (hnv_le : nv.toNat ≤ 64)
    (hnv2 : (nv <<< (1 : Nat)).toNat = 2 * nv.toNat)
    (hnc2 : (nc <<< (1 : Nat)).toNat = 2 * nc.toNat)
    (hw_lt : w.toNat < 2 * nc.toNat)
    (hnl_lt : (lit ^^^ 1#32).toNat < 2 * nv.toNat)
    (hother_lt : other.toNat < 2 * nv.toNat)
    (hsz_lt65 : sz.toNat < 65536) (hsz_ge2 : 2 ≤ sz.toNat)
    (hoff_le : 2912 + off.toNat + sz.toNat ≤ kbw.length)
    (hpk4w : PropKeep4 kbuf qh1 kbw) (hmw : (array (t := i32) pk kbw ⋆ R) mw)
    (hQ : ∀ r slab' m', K6BufOk slab' → slab'.length = kbuf.length →
      slab'[khNv]? = kbuf[khNv]? → slab'[khNc]? = kbuf[khNc]? →
      slab'[khOrigNc]? = kbuf[khOrigNc]? → slab'[khAcap]? = kbuf[khAcap]? →
      (∀ cid < 256, slab'[1888 + cid]? = kbuf[1888 + cid]? ∧
        slab'[2144 + cid]? = kbuf[2144 + cid]? ∧
        slab'[2400 + cid]? = kbuf[2400 + cid]?) →
      (array (t := i32) pk slab' ⋆ R) m' → Q (r, ()) m')
    (hLw : ∀ (t' v' : BitVec 64) (p' w' : BitVec 32) (kb' : List (BitVec 32)) (m' : Mem 64),
      PropKeep4 kbuf qh1 kb' → (array (t := i32) pk kb' ⋆ R) m' →
      Lw (t', v', p', w', wsteps + 1#32, ()) m') :
    wp Γ Q X (pRelocGrpE pk nc nv acap lit prev w wsteps nxt off sz other
      Jout tw visits Jcfl Lw Jexit) mw := by
  have hlen0 := k6BufOk_base_ge hpk4w.1.1
  have hlt28 := k6BufOk_len_lt hpk4w.1.1
  have hkbw_l := hpk4w.1.2.1
  have hslot_le : (w &&& 1#32).toNat ≤ 1 := m7_and1_le w
  dsimp only [pRelocGrpE, pSGrpKN, pSGrpB64, pSLd4, pSLd3, pSL4, pSL3, pSL2,
    pSLd, pSSt, pSJF, pSJT, pSLetI64, pSLetI, pSLet, pDfltT, pDflt]
  refine wp_while_break_state (brkTs := [i32, i32, i32]) (lpTs := [i32])
    (β := BitVec 32 × BitVec 32 × BitVec 32) (α := BitVec 32)
    (fun b => (b.1, b.2.1, b.2.2, ()))
    (fun b mb => mb = mw ∧
      (b.2.1 = 0xFFFFFFFF#32 ∨ (b.2.1.toNat < sz.toNat ∧ b.2.2.toNat < 2 * nv.toNat)))
    (fun r => (r, ())) (fun r => sz.toNat - r.toNat)
    (fun r ms => ms = mw ∧ r.toNat ≤ sz.toNat) ?_ ?_ ?_
  · rintro _ ⟨_, ri, repl⟩ mb ⟨rfl, hri⟩
    rw [Blocks.get_here]; dsimp only at *
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hri_ne : ri ≠ 0xFFFFFFFF#32 := by assumption
          rcases hri with rfl | ⟨hri_lt, hrepl_lt⟩
          · exact absurd rfl hri_ne
          refine wp_join_state0 (fun kb' m' =>
              PropKeep4 kbuf qh1 kb' ∧ (array (t := i32) pk kb' ⋆ R) m') ?_ ?_
          · intro _ kb' m' ⟨hpk4', hm'⟩
            rw [Blocks.get_here]
            have hkb'_l := hpk4'.1.2.1
            clear hpk4w hmw
            sym =>
              fsteps_nogrp
              ftactic =>
                refine hLw (tw + 1#64) (visits + 1#64) prev nxt _ _ ?_ (by assumption)
                subst_eqs
                exact propKeep4_set (propKeep4_set (propKeep4_set hpk4'
                  ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
                    by bv_omega⟩ _)
                  ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
                    by bv_omega⟩ _)
                  ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
                    by bv_omega⟩ _
          · intro _ hJrel
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine hJrel _ _ ⟨?_, by assumption⟩
                  subst_eqs
                  exact propKeep4_set (propKeep4_set (propKeep4_set hpk4w
                    ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
                      by bv_omega⟩ _)
                    ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
                      by bv_omega⟩ _)
                    ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
                      by bv_omega⟩ _
              · ftactic =>
                  refine hJrel _ _ ⟨?_, by assumption⟩
                  subst_eqs
                  have hprev_lt : prev.toNat < 2 * nc.toNat := by
                    have h : ¬(nc <<< (1 : Nat)).toNat ≤ prev.toNat := by assumption
                    omega
                  exact propKeep4_set (propKeep4_set (propKeep4_set hpk4w
                    ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
                      by bv_omega⟩ _)
                    ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
                      by bv_omega⟩ _)
                    ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
                      by bv_omega⟩ _
      · ftactic =>
          refine propKeep_to_Q hQ ?_ (by assumption) (w >>> (1 : Nat))
          subst_eqs
          exact propKeep_set (propKeep_set hpk4w.1
            ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩ _)
            ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ _
      · ftactic =>
          refine wp_join_state0 (fun kb' m' =>
              PropKeep4 kbuf qh1 kb' ∧ (array (t := i32) pk kb' ⋆ R) m')
            (fun _ kb' m' ⟨hpk4', hm'⟩ => by
              rw [Blocks.get_here]
              exact hLw (tw + 1#64) (visits + 1#64) w nxt kb' m' hpk4' hm')
            (fun _ hJnb => ?_)
          have hpk4w' : PropKeep4 kbuf qh1 (kbw.set (1376#32 + w).toNat other) :=
            propKeep4_set hpk4w ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
              by bv_omega, by bv_omega⟩ _
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine prop_call_assign hAssign ?_ (by assumption)
                  fun kb' m' h1 h2 => hJnb kb' m' ⟨h1, h2⟩
                subst_eqs; exact hpk4w'
            · ftactic =>
                refine hJnb _ _ ⟨?_, by assumption⟩
                subst_eqs; exact hpk4w'
  · rintro _ _ r ms hB hLr ⟨rfl, hr_le⟩
    rw [Blocks.get_here]; dsimp only at *
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hr_lt : r.toNat < sz.toNat := by assumption
          refine wp_join_state0 (fun (_ : Unit) m' => m' = ms)
            (fun _ _ m' hm' => by
              rw [Blocks.get_here]; subst hm'
              sym =>
                fsteps_nogrp
                · ftactic => bv_omega
                · ftactic => exact ⟨rfl, by bv_omega⟩)
            (fun _ hJn => ?_)
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hcand_lt : (kbw[(2912#32 + off + r).toNat]'(by bv_omega)).toNat <
                    2 * nv.toNat := by
                  have h0 : (kbw[(2912 + off.toNat + r.toNat) % 2 ^ 32]'(by bv_omega)).toNat <
                      (nv <<< (1 : Nat)).toNat := by assumption
                  have he := m7_get_congr (xs := kbw)
                    (by bv_omega : (2912#32 + off + r).toNat =
                      (2912 + off.toNat + r.toNat) % 2 ^ 32)
                    (by bv_omega) (by bv_omega)
                  rw [he]; omega
                exact hB (r, r, kbw[(2912#32 + off + r).toNat]'(by bv_omega))
                  ms ⟨rfl, Or.inr ⟨hr_lt, hcand_lt⟩⟩
            · ftactic => exact hJn () ms rfl
            · ftactic => exact hJn () ms rfl
      · ftactic => exact hB (r, 0xFFFFFFFF#32, 0#32) ms ⟨rfl, Or.inl rfl⟩
  · intro _ _ _ hLr
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨rfl, by bv_omega⟩

/-- Canonical FrameCalc WP proof for `kissat_def_kitten_propagate_fallback`. -/
public theorem kissat_def_kitten_propagate_fallback_wp (Γ : Env)
    (hAssign : Γ.Has "kissat_def_kitten_assign_fallback" defKittenAssignFallbackSpec) :
    ∀ a m Q X, defKittenPropagateFallbackSpec a m Q X →
      Func.wp Γ kissat_def_kitten_propagate_fallback_body a m Q X := by
  rintro ⟨pk, ⟨⟩⟩ m0 Q X ⟨kbuf, R, hok0, hm0, hQ⟩
  have hlen0 := k6BufOk_base_ge hok0
  have hlt28 := k6BufOk_len_lt hok0
  unfold Func.wp kissat_def_kitten_propagate_fallback_body
  sym =>
    fsteps_nogrp
    · ftactic => exact propKeep_to_Q hQ (propKeep_refl hok0) hm0 0xFFFFFFFF#32
    · ftactic => exact propKeep_to_Q hQ (propKeep_refl hok0) hm0 0xFFFFFFFF#32
    · ftactic =>
        have hnc_le : kbuf[1].toNat ≤ 256 := by
          have h : ¬(256#32).toNat < kbuf[1].toNat := by assumption
          bv_omega
        have hnv_le : kbuf[0].toNat ≤ 64 := by
          have h : ¬(64#32).toNat < kbuf[0].toNat := by assumption
          bv_omega
        have hnc_eq : kbuf[1]? = some kbuf[1] := List.getElem?_eq_getElem (by omega)
        have hnv_eq : kbuf[0]? = some kbuf[0] := List.getElem?_eq_getElem (by omega)
        have hac_eq : kbuf[15]? = some kbuf[15] := List.getElem?_eq_getElem (by omega)
        clear hc
        generalize kbuf[1] = nc at hnc_le hnc_eq ⊢
        generalize kbuf[0] = nv at hnv_le hnv_eq ⊢
        generalize kbuf[15] = acap at hac_eq ⊢
        have hnv2 : (nv <<< (1 : Nat)).toNat = 2 * nv.toNat :=
          m7_shl1_toNat (n := 65) (by omega) (by decide)
        have hnc2 : (nc <<< (1 : Nat)).toNat = 2 * nc.toNat :=
          m7_shl1_toNat (n := 257) (by omega) (by decide)
        refine wp_while_state1 (t := i64)
          (α := BitVec 64 × BitVec 32 × List (BitVec 32))
          (fun st => st.1)
          (fun st => 64 - st.2.1.toNat)
          (fun st m => PropKeep4 kbuf st.2.1 st.2.2 ∧ (array (t := i32) pk st.2.2 ⋆ R) m) ?_ ?_
        · intro _ hL
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hL (0#64, kbuf[4]'(by omega), kbuf) m0
                ⟨⟨propKeep_refl hok0, List.getElem?_eq_getElem (l := kbuf) (i := 4) (by omega)⟩,
                  hm0⟩
        · rintro Jout ⟨ticks, qh, kb⟩ m ⟨⟨hpk, hqh⟩, hm⟩ hL
          rw [Blocks.get_here]; dsimp only at *
          have hkb_l := hpk.2.1
          have hqh_get : kb[4]'(by omega) = qh := by
            have h1 := List.getElem?_eq_getElem (l := kb) (i := 4) (by omega)
            rw [hqh] at h1; exact Option.some.inj h1.symm
          clear hm0
          refine wp_join_state0 (fun kb' m' => PropKeep kbuf kb' ∧ (array (t := i32) pk kb' ⋆ R) m')
            ?_ ?_
          · intro _ kb' m' ⟨hpk', hm'⟩
            rw [Blocks.get_here]
            have hkb'_l := hpk'.2.1
            clear hpk hqh hm hkb_l hqh_get kb m
            sym =>
              fsteps_nogrp
              ftactic =>
                refine propKeep_to_Q hQ ?_ (by assumption) 0xFFFFFFFF#32
                subst_eqs
                exact propKeep_set hpk' ⟨by omega, by omega, by omega, by omega, by omega,
                  by omega⟩ _
          · intro Jcfl hJexit
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hqh_lt : qh.toNat < 64 := by
                    have h : kb[4].toNat < (64#32).toNat := by assumption
                    rw [hqh_get] at h; bv_omega
                  have hqh1 : (qh + 1#32).toNat = qh.toNat + 1 := m7_add_toNat (by bv_omega)
                  refine hL (ticks, qh + 1#32, _) _ (by dsimp only; omega) ⟨?_, by assumption⟩
                  rw [← hqh_get]; subst_eqs
                  exact ⟨propKeep_set hpk ⟨by omega, by omega, by omega, by omega, by omega,
                    by omega⟩ _, by
                    change (kb.set 4 (kb[4] + 1#32))[4]? = some (kb[4] + 1#32)
                    rw [List.getElem?_set_self (by omega)]⟩
              · ftactic =>
                  have hqh_lt : qh.toNat < 64 := by
                    have h : kb[4].toNat < (64#32).toNat := by assumption
                    rw [hqh_get] at h; bv_omega
                  have hqh1 : (qh + 1#32).toNat = qh.toNat + 1 := m7_add_toNat (by bv_omega)
                  have hlit_lt_nv : (kb[(352#32 + kb[4]).toNat]'(by
                      rw [hqh_get]; bv_omega)).toNat < 2 * nv.toNat := by
                    have h0 : ¬(nv <<< (1 : Nat)).toNat ≤
                        (kb[(352 + kb[4].toNat) % 2 ^ 32]'(by
                          rw [hqh_get]; bv_omega)).toNat := by assumption
                    have hcongr := m7_get_congr (xs := kb) (by rw [hqh_get]; bv_omega :
                      (352#32 + kb[4]).toNat = (352 + kb[4].toNat) % 2 ^ 32)
                      (by rw [hqh_get]; bv_omega) (by rw [hqh_get]; bv_omega)
                    rw [hcongr]; omega
                  have hnl_lt : ((kb[(352#32 + kb[4]).toNat]'(by
                      rw [hqh_get]; bv_omega)) ^^^ 1#32).toNat < 2 * nv.toNat :=
                    m7_xor1_lt _ hlit_lt_nv
                  have hpk1 : PropKeep4 kbuf (qh + 1#32) (kb.set 4 (kb[4] + 1#32)) :=
                    ⟨propKeep_set hpk ⟨by omega, by omega, by omega, by omega, by omega,
                      by omega⟩ _, by rw [List.getElem?_set_self (by omega), hqh_get]⟩
                  generalize (kb[(352#32 + kb[4]).toNat]'(by rw [hqh_get]; bv_omega)) = lit
                    at hlit_lt_nv hnl_lt ⊢
                  clear hc
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_while_state (ts := [i64, i64, i32, i32, i32])
                        (α := BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 × BitVec 32 ×
                          List (BitVec 32))
                        (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, ()))
                        (fun st => 512 - st.2.2.2.2.1.toNat)
                        (fun st mw => st.2.2.2.2.1.toNat ≤ 512 ∧
                          PropKeep4 kbuf (qh + 1#32) st.2.2.2.2.2 ∧
                          (array (t := i32) pk st.2.2.2.2.2 ⋆ R) mw) ?_ ?_
                      · intro _ hLw
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine hLw (ticks, 0#64, 0xFFFFFFFF#32, _, 0#32, _) _
                              ⟨by dsimp only; decide, ?_, by assumption⟩
                            subst_eqs; exact hpk1
                      · rintro Lw ⟨tw, visits, prev, w, wsteps, kbw⟩ mw ⟨hws_le, hpk4w, hmw⟩ hLw
                        rw [Blocks.get_here]; dsimp only at *
                        have hkbw_l := hpk4w.1.2.1
                        have hacap_w := propKeep_acap_fit hpk4w.1 hac_eq
                        clear hpk hqh hm hpk1
                        refine wp_join_state0 (fun kb' m' =>
                            PropKeep4 kbuf (qh + 1#32) kb' ∧ (array (t := i32) pk kb' ⋆ R) m')
                          ?_ ?_
                        · intro _ kb' m' ⟨hpk4', hm'⟩
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact hL (_, qh + 1#32, kb') m' (by dsimp only; omega) ⟨hpk4', hm'⟩
                        · intro Jwexit hJwexit
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hws_lt : wsteps.toNat < 512 := by assumption
                                exact hLw (tw, visits + 1#64, w, _, wsteps + 1#32, kbw) mw
                                  (by dsimp only; bv_omega) ⟨by dsimp only; bv_omega, hpk4w, hmw⟩
                            · ftactic =>
                                have hws_lt : wsteps.toNat < 512 := by assumption
                                exact hLw (tw, visits + 1#64, w, _, wsteps + 1#32, kbw) mw
                                  (by dsimp only; bv_omega) ⟨by dsimp only; bv_omega, hpk4w, hmw⟩
                            · ftactic =>
                                refine propKeep_to_Q hQ ?_ (by assumption) (w >>> (1 : Nat))
                                subst_eqs
                                exact propKeep_set hpk4w.1 ⟨by omega, by omega, by omega,
                                  by omega, by omega, by omega⟩ _
                            · ftactic =>
                                have hws_lt : wsteps.toNat < 512 := by assumption
                                refine wp_join_state0 (fun kb' m' =>
                                    PropKeep4 kbuf (qh + 1#32) kb' ∧
                                    (array (t := i32) pk kb' ⋆ R) m')
                                  (fun _ kb' m' ⟨hpk4', hm'⟩ => by
                                    rw [Blocks.get_here]
                                    exact hLw (tw, visits + 1#64, w, _, wsteps + 1#32, kb') m'
                                      (by dsimp only; bv_omega)
                                      ⟨by dsimp only; bv_omega, hpk4', hm'⟩)
                                  (fun _ hJbin => ?_)
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact prop_call_assign hAssign hpk4w hmw fun kb' m' h1 h2 =>
                                        hJbin kb' m' ⟨h1, h2⟩
                                  · ftactic => exact hJbin kbw mw ⟨hpk4w, hmw⟩
                            · ftactic =>
                                have hws_lt : wsteps.toNat < 512 := by assumption
                                exact hLw (tw, visits + 1#64, w, _, wsteps + 1#32, kbw) mw
                                  (by dsimp only; bv_omega) ⟨by dsimp only; bv_omega, hpk4w, hmw⟩
                            · ftactic =>
                                have hws_lt : wsteps.toNat < 512 := by assumption
                                exact hLw (tw, visits + 1#64, w, _, wsteps + 1#32, kbw) mw
                                  (by dsimp only; bv_omega) ⟨by dsimp only; bv_omega, hpk4w, hmw⟩
                            · ftactic =>
                                have hws_lt : wsteps.toNat < 512 := by assumption
                                have hw_lt : w.toNat < 2 * nc.toNat := by
                                  have h : w.toNat < (nc <<< (1 : Nat)).toNat := by assumption
                                  omega
                                have hcid_lt : (w >>> (1 : Nat)).toNat < nc.toNat := by
                                  rw [m7_shr1_toNat]; omega
                                have h1888_lt :
                                    (1888#32 + (w >>> (1 : Nat))).toNat < kbw.length := by
                                  bv_omega
                                have h2144_lt :
                                    (2144#32 + (w >>> (1 : Nat))).toNat < kbw.length := by
                                  bv_omega
                                have hcl_fit := prop_clause_fit hpk4w.1 hnc_eq hac_eq hcid_lt
                                  hnc_le h1888_lt h2144_lt
                                have hsz_lt65 := m7_and_ffff_lt
                                  (kbw[(2144#32 + (w >>> (1 : Nat))).toNat]'h2144_lt)
                                have hoff_le : 2912 +
                                    (kbw[(1888#32 + (w >>> (1 : Nat))).toNat]'h1888_lt).toNat +
                                    ((kbw[(2144#32 + (w >>> (1 : Nat))).toNat]'h2144_lt) &&&
                                      0xFFFF#32).toNat ≤ kbw.length := by omega
                                have hsz_ge2 : 2 ≤
                                    ((kbw[(2144#32 + (w >>> (1 : Nat))).toNat]'h2144_lt) &&&
                                      0xFFFF#32).toNat := by
                                  have h0 : ¬((kbw[(2144 + (w >>> (1 : Nat)).toNat) % 2 ^ 32]'(by
                                      bv_omega)) &&& 65535#32).toNat < (2#32).toNat := by assumption
                                  have he := m7_get_congr (xs := kbw) (by bv_omega :
                                    (2144#32 + (w >>> (1 : Nat))).toNat =
                                    (2144 + (w >>> (1 : Nat)).toNat) % 2 ^ 32)
                                    h2144_lt (by bv_omega)
                                  rw [he]; bv_omega
                                have hslot_le : (w &&& 1#32).toNat ≤ 1 := m7_and1_le w
                                have hslot_xor_le : ((w &&& 1#32) ^^^ 1#32).toNat ≤ 1 :=
                                  m7_and1_xor1_le w
                                generalize (kbw[(1888#32 + (w >>> (1 : Nat))).toNat]'h1888_lt) =
                                  off at hoff_le ⊢
                                generalize ((kbw[(2144#32 + (w >>> (1 : Nat))).toNat]'h2144_lt) &&&
                                  0xFFFF#32) = sz at hsz_lt65 hoff_le hsz_ge2 ⊢
                                generalize (kbw[(864#32 + w).toNat]'(by bv_omega)) = nxt
                                clear hcl_fit h1888_lt h2144_lt hc
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact hLw (tw, visits + 1#64, w, nxt, wsteps + 1#32, kbw) mw
                                        (by dsimp only; bv_omega)
                                        ⟨by dsimp only; bv_omega, hpk4w, hmw⟩
                                  · ftactic =>
                                      refine hLw (tw, visits + 1#64, w, nxt, wsteps + 1#32, _) _
                                        (by dsimp only; bv_omega)
                                        ⟨by dsimp only; bv_omega, ?_, by assumption⟩
                                      subst_eqs
                                      exact propKeep4_set hpk4w ⟨by bv_omega, by bv_omega,
                                        by bv_omega, by bv_omega, by bv_omega, by bv_omega,
                                        by bv_omega⟩ _
                                  · ftactic =>
                                      have hother_lt : (kbw[(2912#32 + off +
                                          ((w &&& 1#32) ^^^ 1#32)).toNat]'(by bv_omega)).toNat <
                                          2 * nv.toNat := by
                                        have h0 : ¬(nv <<< (1 : Nat)).toNat ≤
                                            (kbw[(2912 + off.toNat +
                                              ((w &&& 1#32) ^^^ 1#32).toNat) % 2 ^ 32]'(by
                                                bv_omega)).toNat := by assumption
                                        have he := m7_get_congr (xs := kbw) (by bv_omega :
                                          (2912#32 + off + ((w &&& 1#32) ^^^ 1#32)).toNat =
                                          (2912 + off.toNat +
                                            ((w &&& 1#32) ^^^ 1#32).toNat) % 2 ^ 32)
                                          (by bv_omega) (by bv_omega)
                                        rw [he]; omega
                                      generalize (kbw[(2912#32 + off +
                                        ((w &&& 1#32) ^^^ 1#32)).toNat]'(by bv_omega)) = other
                                        at hother_lt ⊢
                                      have hrel := prop_reloc_grp_wp hAssign (X := X) (Jout := Jout)
                                        (Jcfl := Jcfl) (Lw := Lw) (Jexit := Jwexit)
                                        (nc := nc) (nv := nv) (acap := acap) (lit := lit)
                                        (prev := prev) (w := w) (wsteps := wsteps) (nxt := nxt)
                                        (off := off) (sz := sz) (other := other)
                                        (tw := tw) (visits := visits)
                                        hnc_le hnv_le hnv2 hnc2 hw_lt hnl_lt hother_lt
                                        hsz_lt65 hsz_ge2 hoff_le hpk4w hmw hQ
                                        (fun t' v' p' w' kb' m' h1 h2 =>
                                          hLw (t', v', p', w', wsteps + 1#32, kb') m'
                                            (by dsimp only; bv_omega)
                                            ⟨by dsimp only; bv_omega, h1, h2⟩)
                                      dsimp only [pRelocGrpE, pSGrpKN, pSGrpB64, pSLd4, pSLd3,
                                        pSL4, pSL3, pSL2, pSLd, pSSt, pSJF, pSJT, pSLetI64, pSLetI,
                                        pSLet, pDfltT, pDflt] at hrel
                                      exact hrel
                            · ftactic => exact hJwexit kbw mw ⟨hpk4w, hmw⟩
                            · ftactic => exact hJwexit kbw mw ⟨hpk4w, hmw⟩
              · ftactic => exact hJexit kb m ⟨hpk, hm⟩
              · ftactic => exact hJexit kb m ⟨hpk, hm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition
