/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_solve_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_backtrack_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_assign_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_propagate_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze_fallback
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.M7Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_def_kitten_solve_fallback`
(`Proofs.Definition.kissat_def_kitten_solve_fallback`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private theorem solveKeep_to_Q {hp pk : BitVec 64} {hdr : List (BitVec 64)}
    {kbuf kb : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64}
    (hQ : ∀ r fuel' slab' m',
      fuel'.toNat ≤ (hdr[hdrFuelIdx]?.getD 0#64).toNat →
      K6BufOk slab' → slab'.length = kbuf.length →
      slab'[khNv]? = kbuf[khNv]? →
      (kbuf[khNc]?.getD 0#32).toNat ≤ (slab'[khNc]?.getD 0#32).toNat →
      slab'[khOrigNc]? = kbuf[khOrigNc]? → slab'[khAcap]? = kbuf[khAcap]? →
      (∀ cid < (kbuf[khNc]?.getD 0#32).toNat, slab'[2400 + cid]? = kbuf[2400 + cid]?) →
      (array64 (hp + 32) (hdr.set hdrFuelIdx fuel') ⋆ array (t := i32) pk slab' ⋆ R) m' →
      Q (r, ()) m')
    {fuel' : BitVec 64} (hfl : fuel'.toNat ≤ (hdr[hdrFuelIdx]?.getD 0#64).toNat)
    (hs : SolveKeep kbuf kb)
    (hm : (array64 (hp + 32) (hdr.set hdrFuelIdx fuel') ⋆ array (t := i32) pk kb ⋆ R) m)
    (r : BitVec 64) : Q (r, ()) m :=
  hQ r fuel' kb m hfl hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2 hm

private theorem solve_call_bt {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pk : BitVec 64} {kbuf kb : List (BitVec 32)} {F : Mem 64 → Prop}
    {lvl : BitVec 32} {m : Mem 64} {kcont : Tup Val [] → Expr Val Cont [i64]}
    (hBt : Γ.Has "kissat_def_kitten_backtrack_fallback" defKittenBacktrackFallbackSpec)
    (hs : SolveKeep kbuf kb) (hm : (F ⋆ array (t := i32) pk kb) m)
    (hk : ∀ kb' m', SolveKeep kbuf kb' → (F ⋆ array (t := i32) pk kb') m' →
      wp Γ Q X (kcont ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := [])
      "kissat_def_kitten_backtrack_fallback" (.var pk, .var lvl, ()) kcont) m := by
  refine wp_call_of_spec _ _ (hBt (pk, lvl, ()) m _ X ?_)
  refine ⟨kb, F, k6BufOk_base_ge hs.1, by framecalc, fun kb' m' hlen hpres hm' => ?_⟩
  exact hk kb' m' (solveKeep_of_backtrack hs hlen hpres) (by framecalc)

private theorem solve_call_assign {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pk : BitVec 64} {kbuf kb : List (BitVec 32)} {F : Mem 64 → Prop}
    {l cid : BitVec 32} {m : Mem 64} {kcont : Tup Val [] → Expr Val Cont [i64]}
    (hAssign : Γ.Has "kissat_def_kitten_assign_fallback" defKittenAssignFallbackSpec)
    (hm : (F ⋆ array (t := i32) pk kb) m) (hs : SolveKeep kbuf kb)
    (hk : ∀ kb' m', SolveKeep kbuf kb' → (F ⋆ array (t := i32) pk kb') m' →
      wp Γ Q X (kcont ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := [])
      "kissat_def_kitten_assign_fallback" (.var pk, .var l, .var cid, ()) kcont) m := by
  refine wp_call_of_spec _ _ (hAssign (pk, l, cid, ()) m _ X ?_)
  refine ⟨kb, F, k6BufOk_base_ge hs.1, by framecalc, fun kb' m' hlen hpres hm' => ?_⟩
  exact hk kb' m' (solveKeep_of_assign hs hlen hpres) (by framecalc)

private theorem solve_call_prop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pk : BitVec 64} {kbuf kb : List (BitVec 32)} {F : Mem 64 → Prop}
    {m : Mem 64} {kcont : Tup Val [i32] → Expr Val Cont [i64]}
    (hProp : Γ.Has "kissat_def_kitten_propagate_fallback" defKittenPropagateFallbackSpec)
    (hs : SolveKeep kbuf kb) (hm : (F ⋆ array (t := i32) pk kb) m)
    (hk : ∀ r kb' m', SolveKeep kbuf kb' → (F ⋆ array (t := i32) pk kb') m' →
      wp Γ Q X (kcont (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i32])
      "kissat_def_kitten_propagate_fallback" (.var pk, ()) kcont) m := by
  refine wp_call_of_spec _ _ (hProp (pk, ()) m _ X ?_)
  refine ⟨kb, F, hs.1, by framecalc, fun r kb' m' hok hlen h0 h1 h2 h15 haux hm' => ?_⟩
  exact hk r kb' m' (solveKeep_of_prop hs hok hlen h0 h1 h2 h15
    (fun cid hcid => (haux cid (by have hnc := hs.1.2.2.1; unfold khNc at hnc hcid; omega)).2.2))
    (by framecalc)

private theorem solve_call_analyze {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pk : BitVec 64} {kbuf kb : List (BitVec 32)} {F : Mem 64 → Prop}
    {cfl : BitVec 32} {m : Mem 64} {kcont : Tup Val [.bool] → Expr Val Cont [i64]}
    (hAna : Γ.Has "kissat_def_kitten_analyze_fallback" defKittenAnalyzeFallbackSpec)
    (hs : SolveKeep kbuf kb) (hm : (F ⋆ array (t := i32) pk kb) m)
    (hk : ∀ ok kb' m', SolveKeep kbuf kb' → (F ⋆ array (t := i32) pk kb') m' →
      wp Γ Q X (kcont (ok, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := [.bool])
      "kissat_def_kitten_analyze_fallback" (.var pk, .var cfl, ()) kcont) m := by
  refine wp_call_of_spec _ _ (hAna (pk, cfl, ()) m _ X ?_)
  refine ⟨kb, F, hs.1, by framecalc, fun ok kb' m' hok hlen h0 h2 h15 h1 haux hm' => ?_⟩
  exact hk ok kb' m' (solveKeep_of_analyze hs hok hlen h0 h2 h15 h1 haux) (by framecalc)

private theorem hdr_set_17_idem {hdr : List (BitVec 64)} (v1 v2 : BitVec 64) :
    (hdr.set 17 v1).set 17 v2 = hdr.set 17 v2 := by
  apply List.ext_getElem (by simp [List.length_set])
  intro i hi _
  by_cases h17 : i = 17
  · subst h17; simp [List.length_set] at hi; simp [List.getElem_set_self]
  · simp [List.getElem_set_ne (Ne.symm h17)]

private theorem hdr_set_17_self {hdr : List (BitVec 64)} (hlen : 17 < hdr.length) :
    hdr.set 17 hdr[17] = hdr :=
  List.set_getElem_self hlen

/-! ## Sub-Expression Peeler for the Decision-Variable Pick Block -/

private def sDflt : (t : Ty) → Val t
  | .bool => false | .bits _ => 0 | .float _ => 0 | .pair a b => (sDflt a, sDflt b)
private def sDfltT : (ts : List Ty) → Tup Val ts
  | [] => () | t :: r => (sDflt t, sDfltT r)

private def sSLdAny {L rs} : Expr Val L rs → Expr Val L rs
  | .load t _ k => k (sDflt t) | _ => .hlt
private def sSLd {L rs} (v : BitVec 32) : Expr Val L rs → Expr Val L rs
  | .load (.bits 32) _ k => k v | _ => .hlt
private def sSLt {L rs} : Expr Val L rs → Expr Val L rs
  | .let_ (ts := ts) _ k => k (sDfltT ts) | _ => .hlt
private def sSL3 {L rs} : Expr Val L rs → Expr Val L rs
  | .let_ (ts := t1) _ k1 => match k1 (sDfltT t1) with
    | .let_ (ts := t2) _ k2 => match k2 (sDfltT t2) with
      | .let_ (ts := t3) _ k3 => k3 (sDfltT t3) | _ => .hlt
    | _ => .hlt
  | _ => .hlt
private def sSLd3 {L rs} (v : BitVec 32) (e : Expr Val L rs) : Expr Val L rs := sSLd v (sSL3 e)
private def sSSt3 {L rs} : Expr Val L rs → Expr Val L rs
  | e => match sSL3 e with | .store _ _ r => r | _ => .hlt
private def sSStAny {L rs} : Expr Val L rs → Expr Val L rs | .store _ _ r => r | _ => .hlt
private def sSJF {L rs} : Expr Val L rs → Expr Val L rs | .jnz _ _ e => e | _ => .hlt
private def sSJT {L rs} : Expr Val L rs → Expr Val L rs | .jnz _ e _ => e | _ => .hlt
private def sSGrpB1 {rs} (J : Cont [.bits 32]) (x : BitVec 32) :
    Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[.bits 32]]) bs _ => match bs (J, ()) with | .cons b _ => b (x, ())
  | _ => .hlt

private def sPickGrpE (hp pk : BitVec 64) (tlim nv nc acap nunits c33 b36 cur : BitVec 32)
    (Jo : Cont [.bits 32]) : Expr Val Cont [i64] :=
  let e := kissat_def_kitten_solve_fallback_body Val Cont (hp, pk, tlim, ())
  let e := match e with
    | .call (bs := []) "kissat_def_kitten_backtrack_fallback" _ k => k ()
    | _ => .hlt
  let e := sSJF (sSLt (sSLd3 0#32 e))
  let e := sSSt3 (sSSt3 e)
  let e := sSLd3 nunits (sSLd3 acap (sSLd3 nc (sSLd3 nv e)))
  let e := sSJF (sSLt (sSJF (sSLt (sSJF (sSLt e)))))
  let e := sSJF (sSLt (sSGrpB1 (fun _ _ => True) 0#32 e))
  let e := match e with
    | .call (bs := [.bits 32]) "kissat_def_kitten_propagate_fallback" _ k => k (c33, ())
    | _ => .hlt
  let e := sSGrpB1 Jo b36 (sSJF (sSLt e))
  let e := sSJT (sSLt (sSLd3 0#32 (sSLd3 0#32 e)))
  let e := sSJT (sSLt (sSLdAny (sSLt e)))
  let e := sSStAny (sSLt (sSLt (sSLdAny (sSLt e))))
  let e := sSJF (sSLt e)
  let e := sSJF (sSLt (sSLd3 0#32 e))
  sSLd3 cur e

private theorem solve_pick_wp {Γ : Env}
    (hAssign : Γ.Has "kissat_def_kitten_assign_fallback" defKittenAssignFallbackSpec)
    (hProp : Γ.Has "kissat_def_kitten_propagate_fallback" defKittenPropagateFallbackSpec)
    {hp pk : BitVec 64} {tlim nv nc acap nunits c33 b36 cur : BitVec 32}
    {fl1 : BitVec 64} {hdr : List (BitVec 64)} {kbuf kb : List (BitVec 32)}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Jo : Cont [.bits 32]} {m : Mem 64}
    (hnv_le : nv.toNat ≤ 64) (hfl1_le : fl1.toNat ≤ (hdr[hdrFuelIdx]?.getD 0#64).toNat)
    (hsk : SolveKeep kbuf kb)
    (hm : (array64 (hp + 32) (hdr.set hdrFuelIdx fl1) ⋆ array (t := i32) pk kb ⋆ R) m)
    (hQ : ∀ r fuel' slab' m',
      fuel'.toNat ≤ (hdr[hdrFuelIdx]?.getD 0#64).toNat →
      K6BufOk slab' → slab'.length = kbuf.length →
      slab'[khNv]? = kbuf[khNv]? →
      (kbuf[khNc]?.getD 0#32).toNat ≤ (slab'[khNc]?.getD 0#32).toNat →
      slab'[khOrigNc]? = kbuf[khOrigNc]? → slab'[khAcap]? = kbuf[khAcap]? →
      (∀ cid < (kbuf[khNc]?.getD 0#32).toNat, slab'[2400 + cid]? = kbuf[2400 + cid]?) →
      (array64 (hp + 32) (hdr.set hdrFuelIdx fuel') ⋆ array (t := i32) pk slab' ⋆ R) m' →
      Q (r, ()) m')
    (hJo : ∀ cf' kb' m', SolveKeep kbuf kb' →
      (array64 (hp + 32) (hdr.set hdrFuelIdx fl1) ⋆ array (t := i32) pk kb' ⋆ R) m' →
      Jo (cf', ()) m') :
    wp Γ Q X (sPickGrpE hp pk tlim nv nc acap nunits c33 b36 cur Jo) m := by
  have hlen := k6BufOk_base_ge hsk.1
  have hlt28 := k6BufOk_len_lt hsk.1
  dsimp only [sPickGrpE, sSGrpB1, sSStAny, sSSt3, sSJT, sSJF,
    sSLd3, sSL3, sSLt, sSLd, sSLdAny, sDfltT, sDflt]
  refine wp_while_break_state (brkTs := [i32, i32, i32]) (lpTs := [i32, i32])
    (β := BitVec 32 × BitVec 32 × BitVec 32) (α := BitVec 32 × BitVec 32)
    (fun b => (b.1, b.2.1, b.2.2, ()))
    (fun b mb => m = mb ∧ (b.2.1 = 0xFFFFFFFF#32 ∨ b.2.1.toNat < nv.toNat))
    (fun s => (s.1, s.2, ())) (fun s => nv.toNat - s.2.toNat)
    (fun s ms => m = ms ∧ s.2.toNat ≤ nv.toNat) ?_ ?_ ?_
  · rintro _ ⟨_, pk1, _⟩ mb1 ⟨rfl, hpk1⟩
    rw [Blocks.get_here]; dsimp only at *
    refine wp_join_state (ts := [i32, i32, i32]) (α := BitVec 32 × BitVec 32 × BitVec 32)
      (fun b => (b.1, b.2.1, b.2.2, ()))
      (fun b mb => m = mb ∧ (b.2.1 = 0xFFFFFFFF#32 ∨ b.2.1.toNat < nv.toNat)) ?_ ?_
    · rintro _ ⟨_, pk2, _⟩ mb2 ⟨rfl, hpk2⟩
      rw [Blocks.get_here]; dsimp only at *
      refine wp_join_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
        (fun b => (b.1, b.2, ()))
        (fun b mb => m = mb ∧ (b.2 = 0xFFFFFFFF#32 ∨ b.2.toNat < nv.toNat)) ?_ ?_
      · rintro _ ⟨_, pk3⟩ mb3 ⟨rfl, hpk3⟩
        rw [Blocks.get_here]; dsimp only at *
        sym =>
          fsteps_nogrp
          · ftactic => exact solveKeep_to_Q hQ hfl1_le hsk hm 10#64
          · ftactic =>
              have hpk_ne : pk3 ≠ 0xFFFFFFFF#32 := by assumption
              rcases hpk3 with rfl | hpk_lt
              · exact absurd rfl hpk_ne
              have hsk2 : SolveKeep kbuf
                  ((kb.set 10 pk3).set 3 ((kb.set 10 pk3)[3]'(by simp [List.length_set]; omega) +
                    1#32)) :=
                solveKeep_of_set (solveKeep_of_set hsk ⟨by omega, by omega, by omega, by omega,
                  by omega, by omega⟩ _) ⟨by omega, by omega, by omega, by omega, by omega,
                  by omega⟩ _
              refine solve_call_assign (kbuf := kbuf)
                (F := array64 (hp + 32) (hdr.set hdrFuelIdx fl1) ⋆ R) hAssign (by framecalc) ?_
                fun kb' m' hs' hm' => ?_
              · subst_eqs; simpa only [Nat.reduceDiv] using hsk2
              · exact solve_call_prop hProp hs' hm' fun r kb'' m'' hs'' hm'' =>
                  hJo r kb'' m'' hs'' (by framecalc)
      · intro _ hJ2
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_while_break_state (brkTs := [i32, i32]) (lpTs := [i32])
                (β := BitVec 32 × BitVec 32) (α := BitVec 32)
                (fun b => (b.1, b.2, ()))
                (fun b mb => m = mb ∧ (b.2 = 0xFFFFFFFF#32 ∨ b.2.toNat < nv.toNat))
                (fun c => (c, ())) (fun c => nv.toNat - c.toNat)
                (fun c ms => m = ms ∧ c.toNat ≤ nv.toNat)
                (fun _ b mb hb => by rw [Blocks.get_here]; exact hJ2 b mb hb) ?_ ?_
              · rintro _ _ c ms hB hLc ⟨rfl, hc_le⟩
                rw [Blocks.get_here]; dsimp only at *
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hc_lt : c.toNat < nv.toNat := by assumption
                      exact hB (c, c) m ⟨rfl, Or.inr hc_lt⟩
                  · ftactic =>
                      have hc_lt : c.toNat < nv.toNat := by assumption
                      bv_omega
                  · ftactic =>
                      have hc_lt : c.toNat < nv.toNat := by assumption
                      exact ⟨rfl, by bv_omega⟩
                  · ftactic => exact hB (c, pk2) m ⟨rfl, hpk2⟩
              · intro _ _ _ hLc
                sym =>
                  fsteps_nogrp
                  ftactic => exact ⟨rfl, Nat.zero_le _⟩
          · ftactic => exact hJ2 (_, pk2) m ⟨rfl, hpk2⟩
    · intro _ hJ1
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine wp_while_break_state (brkTs := [i32, i32, i32]) (lpTs := [i32, i32])
              (β := BitVec 32 × BitVec 32 × BitVec 32) (α := BitVec 32 × BitVec 32)
              (fun b => (b.1, b.2.1, b.2.2, ()))
              (fun b mb => m = mb ∧ (b.2.1 = 0xFFFFFFFF#32 ∨ b.2.1.toNat < nv.toNat))
              (fun s => (s.1, s.2, ())) (fun s => nv.toNat - s.2.toNat)
              (fun s ms => m = ms ∧ s.2.toNat ≤ nv.toNat)
              (fun _ b mb hb => by rw [Blocks.get_here]; exact hJ1 b mb hb) ?_ ?_
            · rintro _ _ ⟨c, stp⟩ ms hB hL2 ⟨rfl, hstp_le⟩
              rw [Blocks.get_here]; dsimp only at *
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hc_lt : c.toNat < nv.toNat := by assumption
                    exact hB (c, c, stp) m ⟨rfl, Or.inr hc_lt⟩
                · ftactic =>
                    have hstp_lt : stp.toNat < nv.toNat := by assumption
                    exact hL2 (_, stp + 1#32) m (by dsimp only; bv_omega)
                      ⟨rfl, by dsimp only; bv_omega⟩
                · ftactic => exact hB (c, pk1, stp) m ⟨rfl, hpk1⟩
                · ftactic => exact hB (c, pk1, stp) m ⟨rfl, hpk1⟩
            · intro _ _ _ hL2
              sym =>
                fsteps_nogrp
                ftactic => exact hL2 (_, 0#32) m ⟨rfl, Nat.zero_le _⟩
        · ftactic => exact hJ1 (_, pk1, _) m ⟨rfl, hpk1⟩
  · rintro _ _ ⟨c, stp⟩ ms hB hL1 ⟨rfl, hstp_le⟩
    rw [Blocks.get_here]; dsimp only at *
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hc_lt : c.toNat < nv.toNat := by assumption
          exact hB (c, c, stp) m ⟨rfl, Or.inr hc_lt⟩
      · ftactic =>
          have hstp_lt : stp.toNat < nv.toNat := by assumption
          exact hL1 (_, stp + 1#32) m (by dsimp only; bv_omega)
            ⟨rfl, by dsimp only; bv_omega⟩
      · ftactic => exact hB (c, 0xFFFFFFFF#32, stp) m ⟨rfl, Or.inl rfl⟩
      · ftactic => exact hB (c, 0xFFFFFFFF#32, stp) m ⟨rfl, Or.inl rfl⟩
  · intro _ _ _ hL1
    sym =>
      fsteps_nogrp
      ftactic => exact hL1 (cur, 0#32) m ⟨rfl, Nat.zero_le _⟩

/-- Canonical FrameCalc WP proof for `kissat_def_kitten_solve_fallback`. -/
public theorem kissat_def_kitten_solve_fallback_wp (Γ : Env)
    (hBt : Γ.Has "kissat_def_kitten_backtrack_fallback" defKittenBacktrackFallbackSpec)
    (hAssign : Γ.Has "kissat_def_kitten_assign_fallback" defKittenAssignFallbackSpec)
    (hProp : Γ.Has "kissat_def_kitten_propagate_fallback" defKittenPropagateFallbackSpec)
    (hAna : Γ.Has "kissat_def_kitten_analyze_fallback" defKittenAnalyzeFallbackSpec) :
    ∀ a m Q X, defKittenSolveFallbackSpec a m Q X →
      Func.wp Γ kissat_def_kitten_solve_fallback_body a m Q X := by
  rintro ⟨hp, pk, tlim, ⟨⟩⟩ m0 Q X ⟨hdr, kbuf, R, hhdr_l, hok0, hm0, hQ⟩
  have h17_lt : 17 < hdr.length := by rw [hhdr_l]; decide
  have hfl0_eq : hdr[hdrFuelIdx]?.getD 0#64 = hdr[17]'h17_lt := by
    rw [show hdrFuelIdx = 17 from rfl, List.getElem?_eq_getElem h17_lt]; rfl
  have hfl0_le : (hdr[17]'h17_lt).toNat ≤ (hdr[hdrFuelIdx]?.getD 0#64).toNat := by
    rw [hfl0_eq]; exact Nat.le_refl _
  have hm0_set : (array64 (hp + 32) (hdr.set hdrFuelIdx (hdr[17]'h17_lt)) ⋆
      array (t := i32) pk kbuf ⋆ R) m0 := by
    change (array64 (hp + 32) (hdr.set 17 (hdr[17]'h17_lt)) ⋆ array (t := i32) pk kbuf ⋆ R) m0
    rw [hdr_set_17_self h17_lt]; exact hm0
  unfold Func.wp kissat_def_kitten_solve_fallback_body
  refine solve_call_bt (kbuf := kbuf)
    (F := array64 (hp + 32) (hdr.set hdrFuelIdx (hdr[17]'h17_lt)) ⋆ R)
    hBt (solveKeep_refl hok0) (by framecalc) fun kb1 m1 hsk1 hm1 => ?_
  have hlen := k6BufOk_base_ge hsk1.1
  have hlt28 := k6BufOk_len_lt hsk1.1
  have hm1' : (array64 (hp + 32) (hdr.set hdrFuelIdx (hdr[17]'h17_lt)) ⋆
      array (t := i32) pk kb1 ⋆ R) m1 := by framecalc
  clear hm0 hm0_set hm1
  sym =>
    fsteps_nogrp
    · ftactic => exact solveKeep_to_Q hQ hfl0_le hsk1 hm1' 20#64
    · ftactic =>
        refine solveKeep_to_Q hQ hfl0_le ?_ (by framecalc) 0#64
        subst_eqs
        exact solveKeep_of_set (solveKeep_of_set hsk1 ⟨by omega, by omega, by omega, by omega,
          by omega, by omega⟩ _) ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ _
    · ftactic =>
        refine solveKeep_to_Q hQ hfl0_le ?_ (by framecalc) 0#64
        subst_eqs
        exact solveKeep_of_set (solveKeep_of_set hsk1 ⟨by omega, by omega, by omega, by omega,
          by omega, by omega⟩ _) ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ _
    · ftactic =>
        refine solveKeep_to_Q hQ hfl0_le ?_ (by framecalc) 0#64
        subst_eqs
        exact solveKeep_of_set (solveKeep_of_set hsk1 ⟨by omega, by omega, by omega, by omega,
          by omega, by omega⟩ _) ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ _
    · ftactic =>
        rename_i m2 kb2 hkb2_eq hkb2_l hm2_raw hnv_c hnc_c
        have hkb2_l' : kb2.length = kb1.length := by rw [hkb2_l]; assumption
        have hnv_le : (kb2[0]'(by omega)).toNat ≤ 64 := by
          have h : ¬(64#32).toNat < (kb2[0]'(by omega)).toNat := hnv_c
          bv_omega
        have hnc_le : (kb2[1]'(by omega)).toNat ≤ 256 := by
          have h : ¬(256#32).toNat < (kb2[1]'(by omega)).toNat := hnc_c
          bv_omega
        have hnu_le : (kb2[19]'(by omega)).toNat ≤ 128 := by
          have h : ¬(128#32).toNat < (kb2[19]'(by omega)).toNat := hc
          bv_omega
        have hsk2 : SolveKeep kbuf kb2 := by
          rw [hkb2_eq]; subst_eqs
          exact solveKeep_of_set (solveKeep_of_set hsk1 ⟨by omega, by omega, by omega, by omega,
            by omega, by omega⟩ _) ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ _
        have hm2 : (array64 (hp + 32) (hdr.set hdrFuelIdx (hdr[17]'h17_lt)) ⋆
            array (t := i32) pk kb2 ⋆ R) m2 := by
          clear hnv_c hnc_c hc hkb2_eq hkb2_l hkb2_l' hnv_le hnc_le hnu_le hsk2
          subst_eqs; framecalc
        clear hnv_c hnc_c hc hm2_raw
        have hacap_eq : kbuf[15]? = some (kb2[15]'(by omega)) := by
          have h15 : kb2[15]? = kbuf[15]? := hsk2.2.2.2.2.2.1
          rw [← h15, List.getElem?_eq_getElem (by omega)]
        generalize kb2[0] = nv at hnv_le ⊢
        generalize kb2[1] = nc at hnc_le ⊢
        generalize kb2[15] = acap at hacap_eq ⊢
        generalize kb2[19] = nunits at hnu_le ⊢
        have hnv2 : (nv <<< (1 : Nat)).toNat = 2 * nv.toNat :=
          m7_shl1_toNat (n := 65) (by omega) (by decide)
        refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
          (fun s => s.1) (fun s => nunits.toNat - s.1.toNat)
          (fun s ms => s.1.toNat ≤ nunits.toNat ∧ SolveKeep kbuf s.2 ∧
            (array64 (hp + 32) (hdr.set hdrFuelIdx (hdr[17]'h17_lt)) ⋆
              array (t := i32) pk s.2 ⋆ R) ms) ?_ ?_
        · intro _ hLu
          sym =>
            fsteps_nogrp
            ftactic => exact hLu (0#32, kb2) m2 ⟨Nat.zero_le _, hsk2, hm2⟩
        · rintro _ ⟨ui, kbu⟩ mu ⟨hui_le, hsku, hmu⟩ hLu
          rw [Blocks.get_here]; dsimp only at *
          have hkbu_l : kbu.length = kb1.length := hsku.2.1.trans hsk1.2.1.symm
          have hac_fit : 2912 + acap.toNat ≤ kbu.length := by
            have hf := k6BufOk_acap_fit hsku.1
            unfold khAcap at hf
            have h15 : kbu[15]? = some acap := hsku.2.2.2.2.2.1.trans hacap_eq
            rw [h15] at hf; simpa using hf
          let UInv (kb' : List (BitVec 32)) (m' : Mem 64) : Prop :=
            SolveKeep kbuf kb' ∧
            (array64 (hp + 32) (hdr.set hdrFuelIdx (hdr[17]'h17_lt)) ⋆
              array (t := i32) pk kb' ⋆ R) m'
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hui_lt : ui.toNat < nunits.toNat := by assumption
                refine wp_join_state0 UInv
                  (fun _ kb' m' ⟨hs', hm'⟩ => by
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hLu (ui + 1#32, kb') m' (by dsimp only; bv_omega)
                          ⟨by dsimp only; bv_omega, hs', hm'⟩)
                  (fun _ hJu => ?_)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_join_state0 UInv
                        (fun _ kb' m' h => by rw [Blocks.get_here]; exact hJu kb' m' h)
                        (fun _ hJu2 => ?_)
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine wp_join_state0 UInv
                              (fun _ kb' m' h => by rw [Blocks.get_here]; exact hJu2 kb' m' h)
                              (fun _ hJu3 => ?_)
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine solveKeep_to_Q hQ hfl0_le ?_ (by framecalc) 20#64
                                  subst_eqs
                                  exact solveKeep_of_set hsku ⟨by omega, by omega, by omega,
                                    by omega, by omega, by omega⟩ _
                              · ftactic =>
                                  refine wp_join_state0 UInv
                                    (fun _ kb' m' h => by rw [Blocks.get_here]; exact hJu3 kb' m' h)
                                    (fun _ hJu4 => ?_)
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        refine solve_call_assign (kbuf := kbuf)
                                          (F := array64 (hp + 32)
                                            (hdr.set hdrFuelIdx (hdr[17]'h17_lt)) ⋆ R)
                                          hAssign (by framecalc) hsku fun kb' m' hs' hm' =>
                                            hJu4 kb' m' ⟨hs', by framecalc⟩
                                    · ftactic => exact hJu4 kbu mu ⟨hsku, hmu⟩
                              · ftactic => exact hJu3 kbu mu ⟨hsku, hmu⟩
                        · ftactic => exact hJu2 kbu mu ⟨hsku, hmu⟩
                  · ftactic => exact hJu kbu mu ⟨hsku, hmu⟩
            · ftactic =>
                refine solve_call_prop (kbuf := kbuf)
                  (F := array64 (hp + 32) (hdr.set hdrFuelIdx (hdr[17]'h17_lt)) ⋆ R)
                  hProp hsku (by framecalc) fun c33 kbp mp hskp hmp => ?_
                have hmp' : (array64 (hp + 32) (hdr.set hdrFuelIdx (hdr[17]'h17_lt)) ⋆
                    array (t := i32) pk kbp ⋆ R) mp := by framecalc
                have hkbp_l : kbp.length = kb1.length := hskp.2.1.trans hsk1.2.1.symm
                clear hmp hmu hsku
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine solveKeep_to_Q hQ hfl0_le ?_ (by framecalc) 20#64
                      subst_eqs
                      exact solveKeep_of_set hskp ⟨by omega, by omega, by omega, by omega,
                        by omega, by omega⟩ _
                  · ftactic =>
                      refine wp_while_state1 (t := i32)
                        (α := BitVec 32 × BitVec 64 × List (BitVec 32))
                        (fun s => s.1) (fun s => s.2.1.toNat)
                        (fun s ms => s.2.1.toNat ≤ (hdr[hdrFuelIdx]?.getD 0#64).toNat ∧
                          SolveKeep kbuf s.2.2 ∧
                          (array64 (hp + 32) (hdr.set hdrFuelIdx s.2.1) ⋆
                            array (t := i32) pk s.2.2 ⋆ R) ms) ?_ ?_
                      · intro _ hLo
                        sym =>
                          fsteps_nogrp
                          ftactic => exact hLo (c33, hdr[17]'h17_lt, kbp) mp ⟨hfl0_le, hskp, hmp'⟩
                      · rintro Jo ⟨cfl, fl, kbo⟩ mo ⟨hfl_le, hsko, hmo⟩ hLo
                        rw [Blocks.get_here]; dsimp only at *
                        have hkbo_l : kbo.length = kb1.length := hsko.2.1.trans hsk1.2.1.symm
                        have hmo_split : (cell64 (hp + 168#64) fl ⋆
                            (array64 (hp + 32) (hdr.take 17) ⋆
                              array64 (hp + 176#64) (hdr.drop 18)) ⋆
                            array (t := i32) pk kbo ⋆ R) mo := by
                          have hsp := array64_isArray.split_replace_mul (hp + 32) hdr fl 17 h17_lt
                          change (array64 (hp + 32) (hdr.set 17 fl) ⋆
                            array (t := i32) pk kbo ⋆ R) mo at hmo
                          rw [hsp] at hmo
                          have ha1 : hp + 32 + BitVec.ofNat 64 (8 * 17) = hp + 168#64 := by
                            bv_omega
                          have ha2 : hp + 32 + BitVec.ofNat 64 (8 * 17 + 8) = hp + 176#64 := by
                            bv_omega
                          rw [ha1, ha2] at hmo
                          framecalc
                        have hrejoin : ∀ (fl' : BitVec 64) (kb' : List (BitVec 32)) (m' : Mem 64),
                            (cell64 (hp + 168#64) fl' ⋆
                              (array64 (hp + 32) (hdr.take 17) ⋆
                                array64 (hp + 176#64) (hdr.drop 18)) ⋆
                              array (t := i32) pk kb' ⋆ R) m' →
                            (array64 (hp + 32) (hdr.set hdrFuelIdx fl') ⋆
                              array (t := i32) pk kb' ⋆ R) m' := by
                          intro fl' kb' m' hm'
                          have hsp := array64_isArray.split_replace_mul (hp + 32) hdr fl' 17 h17_lt
                          change (array64 (hp + 32) (hdr.set 17 fl') ⋆
                            array (t := i32) pk kb' ⋆ R) m'
                          rw [hsp]
                          have ha1 : hp + 32 + BitVec.ofNat 64 (8 * 17) = hp + 168#64 := by
                            bv_omega
                          have ha2 : hp + 32 + BitVec.ofNat 64 (8 * 17 + 8) = hp + 176#64 := by
                            bv_omega
                          rw [ha1, ha2]
                          framecalc
                        have hrejoin_F : ∀ (fl' : BitVec 64) (kb' : List (BitVec 32)) (m' : Mem 64),
                            (cell64 (hp + 168#64) fl' ⋆
                              (array64 (hp + 32) (hdr.take 17) ⋆
                                array64 (hp + 176#64) (hdr.drop 18)) ⋆
                              array (t := i32) pk kb' ⋆ R) m' →
                            ((array64 (hp + 32) (hdr.set hdrFuelIdx fl') ⋆ R) ⋆
                              array (t := i32) pk kb') m' :=
                          fun fl' kb' m' hm' => by have := hrejoin fl' kb' m' hm'; framecalc
                        clear hmo
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hfl_pos : 0 < fl.toNat := by
                                have h : (0#64).toNat < fl.toNat := by assumption
                                bv_omega
                              have hfl1_lt : (fl - 1#64).toNat = fl.toNat - 1 :=
                                m7_sub1_64_toNat hfl_pos
                              refine solveKeep_to_Q hQ (fuel' := fl - 1#64) (by omega) ?_
                                (by apply hrejoin; framecalc) 20#64
                              subst_eqs
                              exact solveKeep_of_set hsko ⟨by omega, by omega, by omega, by omega,
                                by omega, by omega⟩ _
                          · ftactic =>
                              have hfl_pos : 0 < fl.toNat := by
                                have h : (0#64).toNat < fl.toNat := by assumption
                                bv_omega
                              have hfl1_lt : (fl - 1#64).toNat = fl.toNat - 1 :=
                                m7_sub1_64_toNat hfl_pos
                              refine solve_call_analyze (kbuf := kbuf)
                                (F := array64 (hp + 32) (hdr.set hdrFuelIdx (fl - 1#64)) ⋆ R)
                                hAna hsko (by apply hrejoin_F; framecalc)
                                fun ok kba ma hska hma => ?_
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    exact solve_call_prop hProp hska hma
                                      fun cf' kbp2 mp2 hsk2 hm2 =>
                                      hLo (cf', fl - 1#64, kbp2) mp2
                                        (by dsimp only; rw [hfl1_lt]; omega)
                                        ⟨by dsimp only; rw [hfl1_lt]; omega, hsk2, by framecalc⟩
                                · ftactic =>
                                    exact solveKeep_to_Q hQ (fuel' := fl - 1#64) (by omega)
                                      hska (by framecalc) 0#64
                          · ftactic =>
                              have hfl_pos : 0 < fl.toNat := by
                                have h : (0#64).toNat < fl.toNat := by assumption
                                bv_omega
                              have hfl1_lt : (fl - 1#64).toNat = fl.toNat - 1 :=
                                m7_sub1_64_toNat hfl_pos
                              exact solveKeep_to_Q hQ (fuel' := fl - 1#64) (by omega) hsko
                                (by apply hrejoin; framecalc) 10#64
                          · ftactic =>
                              have hfl_pos : 0 < fl.toNat := by
                                have h : (0#64).toNat < fl.toNat := by assumption
                                bv_omega
                              have hfl1_lt : (fl - 1#64).toNat = fl.toNat - 1 :=
                                m7_sub1_64_toNat hfl_pos
                              refine (?_ : wp Γ Q X (sPickGrpE hp pk tlim nv nc acap nunits c33
                                cfl (kbo[10]'(by omega)) Jo) _)
                              exact solve_pick_wp hAssign hProp (X := X) (Jo := Jo)
                                (hp := hp) (pk := pk) (tlim := tlim) (nv := nv) (nc := nc)
                                (acap := acap) (nunits := nunits) (c33 := c33) (b36 := cfl)
                                (cur := kbo[10]'(by omega)) (fl1 := fl - 1#64) (hdr := hdr)
                                (kbuf := kbuf) (kb := kbo) (R := R) (Q := Q)
                                hnv_le (by omega) hsko (by apply hrejoin; framecalc) hQ
                                (fun cf' kb' m' hs' hm' =>
                                  hLo (cf', fl - 1#64, kb') m'
                                    (by dsimp only; rw [hfl1_lt]; omega)
                                    ⟨by dsimp only; rw [hfl1_lt]; omega, hs', hm'⟩)
                          · ftactic =>
                              exact solveKeep_to_Q hQ hfl_le hsko (hrejoin _ _ _ hmo_split) 0#64
                          · ftactic =>
                              exact solveKeep_to_Q hQ hfl_le hsko (hrejoin _ _ _ hmo_split) 0#64

end LeanQbe.T.Examples.Kissat.Proofs.Definition
