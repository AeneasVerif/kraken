/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_core_fallback
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.M7Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_def_kitten_core_fallback`
(`Proofs.Definition.kissat_def_kitten_core_fallback`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private theorem coreInv_to_Q {pk : BitVec 64} {kbuf kb : List (BitVec 32)} {nc : BitVec 32}
    {R : Mem 64 → Prop} {Q : Post []} {m : Mem 64}
    (hnc_eq : kbuf[khNc]?.getD 0#32 = nc)
    (hQ : ∀ slab' m', slab'.length = kbuf.length →
      (∀ idx < kbuf.length, (idx < 416 ∨ (480 ≤ idx ∧ idx < 2144) ∨ 2400 ≤ idx) →
        slab'[idx]? = kbuf[idx]?) →
      (∀ cid < (kbuf[khNc]?.getD 0#32).toNat,
        let m0 := kbuf[2144 + cid]?.getD 0#32
        let m1 := slab'[2144 + cid]?.getD 0#32
        (m1 &&& 0xFFFF#32) = (m0 &&& 0xFFFF#32) ∧
          (m1 &&& 0x40000000#32) = (m0 &&& 0x40000000#32)) →
      (array (t := i32) pk slab' ⋆ R) m' → Q () m')
    (hik : CoreInv kbuf nc kb) (hm : (array (t := i32) pk kb ⋆ R) m) : Q () m :=
  hQ kb m hik.2.1 hik.2.2.1 (by rw [hnc_eq]; exact hik.2.2.2) hm

private theorem coreInv_acap_fit {kbuf kb : List (BitVec 32)} {nc acap : BitVec 32}
    (hik : CoreInv kbuf nc kb) (hac : kbuf[15]? = some acap) :
    2912 + acap.toNat ≤ kb.length := by
  have hge := k6BufOk_base_ge hik.1
  have hkb_l := hik.2.1
  have hf := k6BufOk_acap_fit hik.1
  unfold khAcap at hf
  have h15 : kb[15]? = some acap :=
    (hik.2.2.1 15 (by omega) (Or.inl (by decide))).trans hac
  rw [h15] at hf; simpa using hf

private theorem coreInv_set_meta_or {kbuf kb : List (BitVec 32)} {nc cid : BitVec 32}
    (hnc_le : nc.toNat ≤ 256) (hik : CoreInv kbuf nc kb) (hcid : cid.toNat < nc.toNat)
    (hbd : (2144#32 + cid).toNat < kb.length) :
    CoreInv kbuf nc (kb.set (2144#32 + cid).toNat ((kb[(2144#32 + cid).toNat]'hbd) |||
      0x80000000#32)) := by
  have hge := k6BufOk_base_ge hik.1
  have heq : (2144#32 + cid).toNat = 2144 + cid.toNat := by bv_omega
  have hget : kb[(2144#32 + cid).toNat]'hbd = kb[2144 + cid.toNat]?.getD 0#32 := by
    rw [m7_getD_eq (by omega : 2144 + cid.toNat < kb.length)]
    exact m7_get_congr heq hbd (by omega)
  have hpres := m7_km_core_or_pres (kb[2144 + cid.toNat]?.getD 0#32)
  rw [hget]
  simpa only [heq] using coreInv_set_meta hnc_le hik hcid hpres.1 hpres.2

private theorem coreInv_set_meta_clear {kbuf kb : List (BitVec 32)} {nc cid : BitVec 32}
    (hnc_le : nc.toNat ≤ 256) (hik : CoreInv kbuf nc kb) (hcid : cid.toNat < nc.toNat)
    (hbd : (2144#32 + cid).toNat < kb.length) :
    CoreInv kbuf nc (kb.set (2144#32 + cid).toNat ((kb[(2144#32 + cid).toNat]'hbd) &&&
      0x7FFFFFFF#32)) := by
  have hge := k6BufOk_base_ge hik.1
  have heq : (2144#32 + cid).toNat = 2144 + cid.toNat := by bv_omega
  have hget : kb[(2144#32 + cid).toNat]'hbd = kb[2144 + cid.toNat]?.getD 0#32 := by
    rw [m7_getD_eq (by omega : 2144 + cid.toNat < kb.length)]
    exact m7_get_congr heq hbd (by omega)
  have hpres := m7_km_core_clear_pres (kb[2144 + cid.toNat]?.getD 0#32)
  rw [hget]
  have hmask : (0x7FFFFFFF#32 : BitVec 32) = ~~~0x80000000#32 := rfl
  rw [hmask]
  simpa only [heq] using coreInv_set_meta hnc_le hik hcid hpres.1 hpres.2

private theorem coreInv_set_flags_bv {kbuf kb : List (BitVec 32)} {nc v : BitVec 32}
    (hik : CoreInv kbuf nc kb) (hv : v.toNat < 64) (val : BitVec 32) :
    CoreInv kbuf nc (kb.set (416#32 + v).toNat val) := by
  have heq : (416#32 + v).toNat = 416 + v.toNat := by bv_omega
  simpa only [heq] using coreInv_set_flags hik hv val

private theorem coreInv_clause_ok {kbuf kb : List (BitVec 32)} {nc acap cid : BitVec 32}
    (hik : CoreInv kbuf nc kb) (hnc_eq : kbuf[1]? = some nc) (hac_eq : kbuf[15]? = some acap)
    (hnc_le : nc.toNat ≤ 256) (hcid : cid.toNat < nc.toNat)
    (h1888 : (1888#32 + cid).toNat < kb.length) (h2144 : (2144#32 + cid).toNat < kb.length)
    (h2400 : (2400#32 + cid).toNat < kb.length) :
    let off := (kb[(1888#32 + cid).toNat]'h1888).toNat
    let cm := kb[(2144#32 + cid).toNat]'h2144
    let sz := (cm &&& 0xFFFF#32).toNat
    let aux := (kb[(2400#32 + cid).toNat]'h2400).toNat
    off + sz ≤ acap.toNat ∧ ((cm &&& 0x40000000#32) ≠ 0#32 → off + sz + aux ≤ acap.toNat) := by
  have hge := k6BufOk_base_ge hik.1
  have hkb_l := hik.2.1
  have hcl := k6BufOk_clause_ok hik.1 (cid := cid.toNat) (by
    unfold khNc
    have h1 : kb[1]? = some nc :=
      (hik.2.2.1 1 (by omega) (Or.inl (by decide))).trans hnc_eq
    rw [h1]; simpa using hcid)
  unfold khAcap at hcl
  have h15 : kb[15]? = some acap :=
    (hik.2.2.1 15 (by omega) (Or.inl (by decide))).trans hac_eq
  rw [h15] at hcl
  rw [m7_getD_eq (by omega : 1888 + cid.toNat < kb.length),
    m7_getD_eq (by omega : 2144 + cid.toNat < kb.length),
    m7_getD_eq (by omega : 2400 + cid.toNat < kb.length)] at hcl
  have he1 := m7_get_congr (xs := kb) (by bv_omega : (1888#32 + cid).toNat = 1888 + cid.toNat)
    h1888 (by omega)
  have he2 := m7_get_congr (xs := kb) (by bv_omega : (2144#32 + cid).toNat = 2144 + cid.toNat)
    h2144 (by omega)
  have he3 := m7_get_congr (xs := kb) (by bv_omega : (2400#32 + cid).toNat = 2400 + cid.toNat)
    h2400 (by omega)
  rw [he1, he2, he3]; simpa using hcl

/-! ## Sub-Expression Peelers for Phase Splitting -/

private def cDflt : (t : Ty) → Val t
  | .bool => false | .bits _ => 0 | .float _ => 0 | .pair a b => (cDflt a, cDflt b)
private def cDfltT : (ts : List Ty) → Tup Val ts
  | [] => () | t :: r => (cDflt t, cDfltT r)

private def cSLet {L rs} : Expr Val L rs → Expr Val L rs
  | .let_ (ts := ts) _ k => k (cDfltT ts) | _ => .hlt
private def cSLetI {L rs} (v : BitVec 32) : Expr Val L rs → Expr Val L rs
  | .let_ (ts := [.bits 32]) _ k => k (v, ()) | _ => .hlt
private def cSL3 {L rs} : Expr Val L rs → Expr Val L rs
  | .let_ (ts := t1) _ k1 => match k1 (cDfltT t1) with
    | .let_ (ts := t2) _ k2 => match k2 (cDfltT t2) with
      | .let_ (ts := t3) _ k3 => k3 (cDfltT t3) | _ => .hlt
    | _ => .hlt
  | _ => .hlt
private def cSL4 {L rs} : Expr Val L rs → Expr Val L rs
  | .let_ (ts := t1) _ k1 => match k1 (cDfltT t1) with
    | .let_ (ts := t2) _ k2 => match k2 (cDfltT t2) with
      | .let_ (ts := t3) _ k3 => match k3 (cDfltT t3) with
        | .let_ (ts := t4) _ k4 => k4 (cDfltT t4) | _ => .hlt
      | _ => .hlt
    | _ => .hlt
  | _ => .hlt
private def cSLd {L rs} (v : BitVec 32) : Expr Val L rs → Expr Val L rs
  | .load (.bits 32) _ k => k v | _ => .hlt
private def cSLd3 {L rs} (v : BitVec 32) (e : Expr Val L rs) : Expr Val L rs := cSLd v (cSL3 e)
private def cSLd4 {L rs} (v : BitVec 32) (e : Expr Val L rs) : Expr Val L rs := cSLd v (cSL4 e)
private def cSSt {L rs} : Expr Val L rs → Expr Val L rs
  | .store _ _ e => e | _ => .hlt
private def cSJF {L rs} : Expr Val L rs → Expr Val L rs | .jnz _ _ e => e | _ => .hlt
private def cSJT {L rs} : Expr Val L rs → Expr Val L rs | .jnz _ e _ => e | _ => .hlt
private def cSGrpBI {rs} (x : BitVec 32) : Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[.bits 32]]) bs _ =>
      match bs ((fun _ _ => True), ()) with | .cons b _ => b (x, ())
  | _ => .hlt
private def cSGrpBN {rs} : Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[]]) bs _ =>
      match bs ((fun _ _ => True), ()) with | .cons b _ => b ()
  | _ => .hlt
private def cSGrpKI {rs} (J : Cont [.bits 32]) : Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[.bits 32]]) _ k => k (J, ()) | _ => .hlt

private def cSGrpB_IB {rs} (a : BitVec 32) (b : Bool) : Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[.bits 32, .bool]]) bs _ =>
      match bs ((fun _ _ => True), ()) with | .cons f _ => f (a, b, ())
  | _ => .hlt
private def cSGrpB_BI {rs} (a : Bool) (b : BitVec 32) : Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[.bool, .bits 32]]) bs _ =>
      match bs ((fun _ _ => True), ()) with | .cons f _ => f (a, b, ())
  | _ => .hlt
private def cSGrpB_B {rs} (a : Bool) : Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[.bool]]) bs _ =>
      match bs ((fun _ _ => True), ()) with | .cons f _ => f (a, ())
  | _ => .hlt
private def cSGrpKB {rs} (J : Cont [.bool]) : Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[.bool]]) _ k => k (J, ()) | _ => .hlt

private def cFixpointE (pk : BitVec 64) (nc nv acap : BitVec 32) : Expr Val Cont [] :=
  let e := cSLd3 nc (kissat_def_kitten_core_fallback_body Val Cont (pk, ()))
  let e := cSJF (cSLet (cSJF (cSLet (cSLd3 acap (cSLd3 nv e)))))
  let e := cSLd3 0#32 (cSJF (cSLet (cSGrpBI nc e)))
  cSGrpBI 0#32 e

private def cFixLrnGrpE (pk : BitVec 64) (nc nv acap off sz : BitVec 32)
    (chc : Bool) (Jcid : Cont [.bool]) : Expr Val Cont [] :=
  let e := cSGrpB_IB 0#32 true (cFixpointE pk nc nv acap)
  let e := cSGrpB_BI chc 0#32 (cSLet (cSJT (cSLet (cSJT e))))
  let e := cSGrpKB Jcid (cSLd4 0#32 (cSLet (cSJT (cSLet e))))
  cSLetI sz (cSLd4 off (cSJT (cSLet (cSLet e))))

private def cFixLitsE (pk : BitVec 64) (nc nv acap off sz : BitVec 32)
    (ch1 : Bool) (Jcid : Cont [.bool]) : Expr Val Cont [] :=
  cSGrpB_B ch1 (cFixLrnGrpE pk nc nv acap off sz false Jcid)

private def cFixAntsE (pk : BitVec 64) (nc nv acap off sz na : BitVec 32)
    (chc : Bool) (Jlrn : Cont [.bool]) : Expr Val Cont [] :=
  cSLd4 na (cSJT (cSLet (cSLet (cSGrpKB Jlrn
    (cFixLrnGrpE pk nc nv acap off sz chc (fun _ _ => True))))))

private def cTrailE (pk : BitVec 64) (nc nv acap : BitVec 32)
    (Jinc : Cont [.bits 32]) : Expr Val Cont [] :=
  let e := cSLd3 nc (kissat_def_kitten_core_fallback_body Val Cont (pk, ()))
  let e := cSJF (cSLet (cSJF (cSLet (cSLd3 acap (cSLd3 nv e)))))
  let e := cSGrpKI Jinc (cSLd3 0#32 (cSJF (cSLet (cSGrpBI nc e))))
  let e := cSJF (cSLet (cSGrpBI 0#32 (cSJT (cSLet e))))
  let e := cSSt (cSLet (cSLd4 0#32 (cSL4 e)))
  cSGrpBN (cSLetI 0#32 (cSLd4 0#32 (cSLd4 0#32 e)))

/-! ## Phase 3: Fixpoint Closure Loop (`while (changed && pass < nc)`) -/

private theorem core_fix_lits_wp {Γ : Env} {pk : BitVec 64} {kbuf kbl : List (BitVec 32)}
    {nc nv acap off sz : BitVec 32} {ch1 : Bool} {R : Mem 64 → Prop} {Q : Post []} {X : XPost}
    {Jcid : Cont [.bool]} {ml : Mem 64}
    (hnc_le : nc.toNat ≤ 256) (hnv_le : nv.toNat ≤ 64) (hac_eq : kbuf[15]? = some acap)
    (hsz_lt65 : sz.toNat < 65536) (hoff_sz : off.toNat + sz.toNat ≤ acap.toNat)
    (hikl : CoreInv kbuf nc kbl) (hml : (array (t := i32) pk kbl ⋆ R) ml)
    (hJcid : ∀ ch' kb' m', CoreInv kbuf nc kb' → (array (t := i32) pk kb' ⋆ R) m' →
      Jcid (ch', ()) m') :
    wp Γ Q X (cFixLitsE pk nc nv acap off sz ch1 Jcid) ml := by
  have hlen0 := k6BufOk_base_ge hikl.1
  have hlt28 := k6BufOk_len_lt hikl.1
  have hkbl_l := hikl.2.1
  have hac_l := coreInv_acap_fit hikl hac_eq
  dsimp only [cFixLitsE, cFixLrnGrpE, cFixpointE, cSGrpB_B, cSGrpKB, cSGrpB_BI, cSGrpB_IB,
    cSGrpBI, cSJT, cSJF, cSLd4, cSLd3, cSL4, cSL3, cSLd, cSLetI, cSLet, cDfltT, cDflt]
  refine wp_join_state1 (t := .bool) (α := Bool × List (BitVec 32))
    (fun s => s.1)
    (fun s ms => CoreInv kbuf nc s.2 ∧ (array (t := i32) pk s.2 ⋆ R) ms)
    (fun _ ⟨ch', kb'⟩ m' ⟨hik', hm'⟩ => by rw [Blocks.get_here]; exact hJcid ch' kb' m' hik' hm')
    (fun _ hJsz => ?_)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (ts := [.bool, i32])
        (α := Bool × BitVec 32 × List (BitVec 32))
        (fun s => (s.1, s.2.1, ()))
        (fun s => sz.toNat - s.2.1.toNat)
        (fun s ms => s.2.1.toNat ≤ sz.toNat ∧
          CoreInv kbuf nc s.2.2 ∧ (array (t := i32) pk s.2.2 ⋆ R) ms)
        ?_ ?_
      · intro _ hLj
        sym =>
          fsteps_nogrp
          ftactic => exact hLj (ch1, 0#32, kbl) ml ⟨Nat.zero_le _, hikl, hml⟩
      · rintro _ ⟨chj, j, kbj⟩ mj ⟨hj_le, hikj, hmj⟩ hLj
        rw [Blocks.get_here]; dsimp only at *
        have hkbj_l : kbj.length = kbl.length := hikj.2.1.trans hkbl_l.symm
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hj_lt : j.toNat < sz.toNat := by assumption
              refine wp_join_state1 (t := .bool)
                (α := Bool × List (BitVec 32)) (fun s => s.1)
                (fun s ms => CoreInv kbuf nc s.2 ∧ (array (t := i32) pk s.2 ⋆ R) ms)
                (fun _ ⟨ch', kb'⟩ m' ⟨hik', hm'⟩ => by
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hLj (ch', j + 1#32, kb') m'
                        (by dsimp only; bv_omega)
                        ⟨by dsimp only; bv_omega, hik', hm'⟩)
                (fun _ hJl => ?_)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_join_state1 (t := .bool)
                      (α := Bool × List (BitVec 32)) (fun s => s.1)
                      (fun s ms => CoreInv kbuf nc s.2 ∧ (array (t := i32) pk s.2 ⋆ R) ms)
                      (fun _ s m h => by rw [Blocks.get_here]; exact hJl s m h)
                      (fun _ hJl2 => ?_)
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine hJl2 (true, _) _ ⟨?_, by assumption⟩
                          subst_eqs
                          have hr0_lt : (kbj[(96#32 +
                              ((kbj[(2912#32 + off + j).toNat]'(by bv_omega)) >>>
                                (1 : Nat))).toNat]'(by
                              have hlv : ((kbj[(2912 + off.toNat + j.toNat) % 2 ^ 32]'(by
                                  bv_omega)) >>> (1 : Nat)).toNat < nv.toNat := by assumption
                              have he := m7_get_congr (xs := kbj)
                                (by bv_omega : (2912#32 + off + j).toNat =
                                  (2912 + off.toNat + j.toNat) % 2 ^ 32)
                                (by bv_omega) (by bv_omega)
                              rw [he]; bv_omega)).toNat < nc.toNat := by
                            have he1 := m7_get_congr (xs := kbj)
                              (by bv_omega : (2912#32 + off + j).toNat =
                                (2912 + off.toNat + j.toNat) % 2 ^ 32)
                              (by bv_omega) (by bv_omega)
                            have hlv : ((kbj[(2912#32 + off + j).toNat]'(by bv_omega)) >>>
                                (1 : Nat)).toNat < nv.toNat := by
                              rw [he1]; assumption
                            have he2 := m7_get_congr (xs := kbj)
                              (by rw [he1]; bv_omega :
                                (96#32 + ((kbj[(2912#32 + off + j).toNat]'(by bv_omega)) >>>
                                  (1 : Nat))).toNat =
                                (96 + ((kbj[(2912 + off.toNat + j.toNat) % 2 ^ 32]'(by
                                  bv_omega)) >>> (1 : Nat)).toNat) % 2 ^ 32)
                              (by bv_omega) (by rw [← he1]; bv_omega)
                            rw [he2]; assumption
                          exact coreInv_set_meta_or hnc_le hikj hr0_lt _
                      · ftactic => exact hJl2 (chj, kbj) mj ⟨hikj, hmj⟩
                      · ftactic => exact hJl2 (chj, kbj) mj ⟨hikj, hmj⟩
                · ftactic => exact hJl (chj, kbj) mj ⟨hikj, hmj⟩
                · ftactic => exact hJl (chj, kbj) mj ⟨hikj, hmj⟩
          · ftactic => exact hJsz (chj, kbj) mj ⟨hikj, hmj⟩

private theorem core_fix_ants_wp {Γ : Env} {pk : BitVec 64} {kbuf kbc : List (BitVec 32)}
    {nc nv acap off sz na : BitVec 32} {chc : Bool} {R : Mem 64 → Prop} {Q : Post []} {X : XPost}
    {Jlrn : Cont [.bool]} {mc : Mem 64}
    (hnc_le : nc.toNat ≤ 256) (hac_eq : kbuf[15]? = some acap)
    (hsz_lt65 : sz.toNat < 65536) (hna_fit : off.toNat + sz.toNat + na.toNat ≤ acap.toNat)
    (hikc : CoreInv kbuf nc kbc) (hmc : (array (t := i32) pk kbc ⋆ R) mc)
    (hJlrn : ∀ ch' kb' m', CoreInv kbuf nc kb' → (array (t := i32) pk kb' ⋆ R) m' →
      Jlrn (ch', ()) m') :
    wp Γ Q X (cFixAntsE pk nc nv acap off sz na chc Jlrn) mc := by
  have hlen0 := k6BufOk_base_ge hikc.1
  have hlt28 := k6BufOk_len_lt hikc.1
  have hkbc_l := hikc.2.1
  have hac_c := coreInv_acap_fit hikc hac_eq
  dsimp only [cFixAntsE, cFixLrnGrpE, cFixpointE, cSGrpKB, cSGrpB_BI, cSGrpB_IB,
    cSGrpBI, cSJT, cSJF, cSLd4, cSLd3, cSL4, cSL3, cSLd, cSLetI, cSLet, cDfltT, cDflt]
  refine wp_join_state1 (t := .bool) (α := Bool × List (BitVec 32))
    (fun s => s.1)
    (fun s ms => CoreInv kbuf nc s.2 ∧ (array (t := i32) pk s.2 ⋆ R) ms)
    (fun _ ⟨ch', kb'⟩ m' ⟨hik', hm'⟩ => by rw [Blocks.get_here]; exact hJlrn ch' kb' m' hik' hm')
    (fun _ hJna => ?_)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (ts := [.bool, i32])
        (α := Bool × BitVec 32 × List (BitVec 32))
        (fun s => (s.1, s.2.1, ()))
        (fun s => na.toNat - s.2.1.toNat)
        (fun s ms => s.2.1.toNat ≤ na.toNat ∧ CoreInv kbuf nc s.2.2 ∧
          (array (t := i32) pk s.2.2 ⋆ R) ms) ?_ ?_
      · intro _ hLa
        sym =>
          fsteps_nogrp
          ftactic => exact hLa (chc, 0#32, kbc) mc ⟨Nat.zero_le _, hikc, hmc⟩
      · rintro _ ⟨chj, j, kbj⟩ mj ⟨hj_le, hikj, hmj⟩ hLa
        rw [Blocks.get_here]; dsimp only at *
        have hkbj_l : kbj.length = kbc.length := hikj.2.1.trans hkbc_l.symm
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hj_lt : j.toNat < na.toNat := by assumption
              refine wp_join_state1 (t := .bool)
                (α := Bool × List (BitVec 32)) (fun s => s.1)
                (fun s ms => CoreInv kbuf nc s.2 ∧ (array (t := i32) pk s.2 ⋆ R) ms)
                (fun _ ⟨ch', kb'⟩ m' ⟨hik', hm'⟩ => by
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hLa (ch', j + 1#32, kb') m'
                        (by dsimp only; bv_omega)
                        ⟨by dsimp only; bv_omega, hik', hm'⟩)
                (fun _ hJa => ?_)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine hJa (true, _) _ ⟨?_, by assumption⟩
                    subst_eqs
                    have hant_lt : (kbj[(2912#32 + off + sz + j).toNat]'(by bv_omega)).toNat <
                        nc.toNat := by
                      have he := m7_get_congr (xs := kbj)
                        (by bv_omega : (2912#32 + off + sz + j).toNat =
                          (2912 + off.toNat + sz.toNat + j.toNat) % 2 ^ 32)
                        (by bv_omega) (by bv_omega)
                      rw [he]; assumption
                    exact coreInv_set_meta_or hnc_le hikj hant_lt _
                · ftactic => exact hJa (chj, kbj) mj ⟨hikj, hmj⟩
                · ftactic => exact hJa (chj, kbj) mj ⟨hikj, hmj⟩
          · ftactic => exact hJna (chj, kbj) mj ⟨hikj, hmj⟩

private theorem core_fixpoint_wp {Γ : Env} {pk : BitVec 64} {kbuf kb0 : List (BitVec 32)}
    {nc nv acap : BitVec 32} {R : Mem 64 → Prop} {Q : Post []} {X : XPost} {m0 : Mem 64}
    (hnc_le : nc.toNat ≤ 256) (hnv_le : nv.toNat ≤ 64)
    (hnc_eq : kbuf[1]? = some nc) (hac_eq : kbuf[15]? = some acap)
    (hnc_getD : kbuf[khNc]?.getD 0#32 = nc)
    (hik0 : CoreInv kbuf nc kb0) (hm0 : (array (t := i32) pk kb0 ⋆ R) m0)
    (hQ : ∀ slab' m', slab'.length = kbuf.length →
      (∀ idx < kbuf.length, (idx < 416 ∨ (480 ≤ idx ∧ idx < 2144) ∨ 2400 ≤ idx) →
        slab'[idx]? = kbuf[idx]?) →
      (∀ cid < (kbuf[khNc]?.getD 0#32).toNat,
        let m0 := kbuf[2144 + cid]?.getD 0#32
        let m1 := slab'[2144 + cid]?.getD 0#32
        (m1 &&& 0xFFFF#32) = (m0 &&& 0xFFFF#32) ∧
          (m1 &&& 0x40000000#32) = (m0 &&& 0x40000000#32)) →
      (array (t := i32) pk slab' ⋆ R) m' → Q () m') :
    wp Γ Q X (cFixpointE pk nc nv acap) m0 := by
  have hlen0 := k6BufOk_base_ge hik0.1
  have hlt28 := k6BufOk_len_lt hik0.1
  dsimp only [cFixpointE, cSGrpBI, cSJF, cSLd3, cSL3, cSLd, cSLet, cDfltT, cDflt]
  refine wp_while_state (ts := [i32, .bool]) (α := BitVec 32 × Bool × List (BitVec 32))
    (fun s => (s.1, s.2.1, ())) (fun s => nc.toNat - s.1.toNat)
    (fun s ms => s.1.toNat ≤ nc.toNat ∧ CoreInv kbuf nc s.2.2 ∧
      (array (t := i32) pk s.2.2 ⋆ R) ms) ?_ ?_
  · intro _ hLp
    sym =>
      fsteps_nogrp
      ftactic => exact hLp (0#32, true, kb0) m0 ⟨Nat.zero_le _, hik0, hm0⟩
  · rintro _ ⟨pass, ch, kbp⟩ mp ⟨hpass_le, hikp, hmp⟩ hLp
    rw [Blocks.get_here]; dsimp only at *
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hpass_lt : pass.toNat < nc.toNat := by assumption
          refine wp_while_state (ts := [.bool, i32]) (α := Bool × BitVec 32 × List (BitVec 32))
            (fun s => (s.1, s.2.1, ())) (fun s => s.2.1.toNat)
            (fun s ms => s.2.1.toNat ≤ nc.toNat ∧ CoreInv kbuf nc s.2.2 ∧
              (array (t := i32) pk s.2.2 ⋆ R) ms) ?_ ?_
          · intro _ hLc
            sym =>
              fsteps_nogrp
              ftactic => exact hLc (false, nc, kbp) mp ⟨Nat.le_refl _, hikp, hmp⟩
          · rintro _ ⟨chc, cid, kbc⟩ mc ⟨hcid_le, hikc, hmc⟩ hLc
            rw [Blocks.get_here]; dsimp only at *
            have hkbc_l : kbc.length = kb0.length := hikc.2.1.trans hik0.2.1.symm
            have hac_c := coreInv_acap_fit hikc hac_eq
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hcid_pos : 0 < cid.toNat := by
                    have h : (0#32).toNat < cid.toNat := by assumption
                    bv_omega
                  have hcid1 : (cid - 1#32).toNat = cid.toNat - 1 := m7_sub1_toNat hcid_pos
                  refine wp_join_state1 (t := .bool) (α := Bool × List (BitVec 32)) (fun s => s.1)
                    (fun s ms => CoreInv kbuf nc s.2 ∧ (array (t := i32) pk s.2 ⋆ R) ms)
                    (fun _ ⟨ch', kb'⟩ m' ⟨hik', hm'⟩ => by
                      rw [Blocks.get_here]
                      exact hLc (ch', cid - 1#32, kb') m' (by dsimp only; omega)
                        ⟨by dsimp only; omega, hik', hm'⟩)
                    (fun Jcid hJcid => ?_)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hcl := coreInv_clause_ok (cid := cid - 1#32) hikc hnc_eq hac_eq
                          hnc_le (by omega) (by bv_omega) (by bv_omega) (by bv_omega)
                        have hsz_lt65 := m7_and_ffff_lt
                          (kbc[(2144#32 + (cid - 1#32)).toNat]'(by bv_omega))
                        have hoff_sz : (kbc[(1888#32 + (cid - 1#32)).toNat]'(by bv_omega)).toNat +
                            ((kbc[(2144#32 + (cid - 1#32)).toNat]'(by bv_omega)) &&&
                              0xFFFF#32).toNat ≤ acap.toNat := hcl.1
                        have hl_aux : ((kbc[(2144#32 + (cid - 1#32)).toNat]'(by bv_omega)) &&&
                            0x40000000#32) ≠ 0#32 →
                            (kbc[(1888#32 + (cid - 1#32)).toNat]'(by bv_omega)).toNat +
                            ((kbc[(2144#32 + (cid - 1#32)).toNat]'(by bv_omega)) &&&
                              0xFFFF#32).toNat +
                            (kbc[(2400#32 + (cid - 1#32)).toNat]'(by bv_omega)).toNat ≤
                            acap.toNat := hcl.2
                        generalize (kbc[(1888#32 + (cid - 1#32)).toNat]'(by bv_omega)) = off
                          at hoff_sz hl_aux ⊢
                        generalize (kbc[(2144#32 + (cid - 1#32)).toNat]'(by bv_omega)) = cm
                          at hsz_lt65 hoff_sz hl_aux ⊢
                        refine wp_join_state1 (t := .bool) (α := Bool × List (BitVec 32))
                          (fun s => s.1)
                          (fun s ms => CoreInv kbuf nc s.2 ∧ (array (t := i32) pk s.2 ⋆ R) ms)
                          ?_ ?_
                        · rintro _ ⟨ch1, kbl⟩ ml ⟨hikl, hml⟩
                          rw [Blocks.get_here]; dsimp only at *
                          have hl := core_fix_lits_wp (Γ := Γ) (X := X) (pk := pk) (kbuf := kbuf)
                            (kbl := kbl) (nc := nc) (nv := nv) (acap := acap) (off := off)
                            (sz := cm &&& 0xFFFF#32) (ch1 := ch1) (R := R) (Q := Q) (Jcid := Jcid)
                            (ml := ml) hnc_le hnv_le hac_eq hsz_lt65 hoff_sz hikl hml
                            (fun ch' kb' m' hik' hm' => hJcid (ch', kb') m' ⟨hik', hm'⟩)
                          dsimp only [cFixLitsE, cFixLrnGrpE, cFixpointE, cSGrpB_B, cSGrpKB,
                            cSGrpB_BI, cSGrpB_IB, cSGrpBI, cSJT, cSJF, cSLd4, cSLd3, cSL4, cSL3,
                            cSLd, cSLetI, cSLet, cDfltT, cDflt] at hl
                          exact hl
                        · intro Jlrn hJlrn
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hlrn_ne : (cm &&& 0x40000000#32) ≠ 0#32 := by assumption
                                have hna_fit := hl_aux hlrn_ne
                                generalize (kbc[(2400#32 + (cid - 1#32)).toNat]'(by bv_omega)) = na
                                  at hna_fit ⊢
                                have ha := core_fix_ants_wp (Γ := Γ) (X := X) (pk := pk)
                                  (kbuf := kbuf) (kbc := kbc) (nc := nc) (nv := nv) (acap := acap)
                                  (off := off) (sz := cm &&& 0xFFFF#32) (na := na) (chc := chc)
                                  (R := R) (Q := Q) (Jlrn := Jlrn) (mc := mc)
                                  hnc_le hac_eq hsz_lt65 hna_fit hikc hmc
                                  (fun ch' kb' m' hik' hm' => hJlrn (ch', kb') m' ⟨hik', hm'⟩)
                                dsimp only [cFixAntsE, cFixLrnGrpE, cFixpointE, cSGrpKB,
                                  cSGrpB_BI, cSGrpB_IB, cSGrpBI, cSJT, cSJF, cSLd4, cSLd3, cSL4,
                                  cSL3, cSLd, cSLetI, cSLet, cDfltT, cDflt] at ha
                                exact ha
                            · ftactic => exact hJlrn (chc, kbc) mc ⟨hikc, hmc⟩
                    · ftactic => exact hJcid (chc, kbc) mc ⟨hikc, hmc⟩
              · ftactic =>
                  exact hLp (pass + 1#32, chc, kbc) mc (by dsimp only; bv_omega)
                    ⟨by dsimp only; bv_omega, hikc, hmc⟩
      · ftactic => exact coreInv_to_Q hnc_getD hQ hikp hmp
      · ftactic => exact coreInv_to_Q hnc_getD hQ hikp hmp

/-! ## Phase 2: Trail Resolution Trace & Flag Cleanup -/

private theorem core_trail_wp {Γ : Env} {pk : BitVec 64} {kbuf kb3 : List (BitVec 32)}
    {nc nv acap : BitVec 32} {R : Mem 64 → Prop} {Q : Post []} {X : XPost}
    {Jinc : Cont [.bits 32]} {m3 : Mem 64}
    (hnc_le : nc.toNat ≤ 256) (hnv_le : nv.toNat ≤ 64)
    (hnc_eq : kbuf[1]? = some nc) (hac_eq : kbuf[15]? = some acap)
    (hik3 : CoreInv kbuf nc kb3) (hm3 : (array (t := i32) pk kb3 ⋆ R) m3)
    (hJinc : ∀ iv kb' m', CoreInv kbuf nc kb' → (array (t := i32) pk kb' ⋆ R) m' →
      Jinc (iv, ()) m') :
    wp Γ Q X (cTrailE pk nc nv acap Jinc) m3 := by
  have hlen0 := k6BufOk_base_ge hik3.1
  have hlt28 := k6BufOk_len_lt hik3.1
  have hkb3_l := hik3.2.1
  dsimp only [cTrailE, cSGrpBN, cSGrpKI, cSGrpBI, cSSt, cSJT, cSJF,
    cSLd4, cSLd3, cSL4, cSL3, cSLd, cSLetI, cSLet, cDfltT, cDflt]
  sym =>
    fsteps_nogrp
    ftactic =>
      generalize kb3[5] = te0
      refine wp_join_state1 (t := i32) (α := BitVec 32)
        (fun x => x) (fun x mx => m3 = mx ∧ x.toNat ≤ 64) ?_ ?_
      · intro _ ti0 mx ⟨rfl, hti0_le⟩
        rw [Blocks.get_here]; dsimp only at *
        refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
          (fun s => s.1) (fun s => s.1.toNat)
          (fun s ms => s.1.toNat ≤ 64 ∧ CoreInv kbuf nc s.2 ∧
            (array (t := i32) pk s.2 ⋆ R) ms) ?_ ?_
        · intro _ hLt
          sym =>
            fsteps_nogrp
            ftactic => exact hLt (ti0, kb3) m3 ⟨hti0_le, hik3, hm3⟩
        · rintro _ ⟨ti, kbt⟩ mt ⟨hti_le, hikt, hmt⟩ hLt
          rw [Blocks.get_here]; dsimp only at *
          have hkbt_l : kbt.length = kb3.length := hikt.2.1.trans hkb3_l.symm
          have hact := coreInv_acap_fit hikt hac_eq
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hti_pos : 0 < ti.toNat := by
                  have h : (0#32).toNat < ti.toNat := by assumption
                  bv_omega
                have hti1 : (ti - 1#32).toNat = ti.toNat - 1 := m7_sub1_toNat hti_pos
                exact hLt (ti - 1#32, kbt) mt (by dsimp only; omega)
                  ⟨by dsimp only; omega, hikt, hmt⟩
            · ftactic =>
                have hti_pos : 0 < ti.toNat := by
                  have h : (0#32).toNat < ti.toNat := by assumption
                  bv_omega
                have hti1 : (ti - 1#32).toNat = ti.toNat - 1 := m7_sub1_toNat hti_pos
                exact hLt (ti - 1#32, kbt) mt (by dsimp only; omega)
                  ⟨by dsimp only; omega, hikt, hmt⟩
            · ftactic =>
                have hti_pos : 0 < ti.toNat := by
                  have h : (0#32).toNat < ti.toNat := by assumption
                  bv_omega
                have hti1 : (ti - 1#32).toNat = ti.toNat - 1 := m7_sub1_toNat hti_pos
                refine hLt (ti - 1#32, _) _ (by dsimp only; omega)
                  ⟨by dsimp only; omega, ?_, by assumption⟩
                subst_eqs
                have hv_lt : ((kbt[(352#32 + (ti - 1#32)).toNat]'(by bv_omega)) >>>
                    (1 : Nat)).toNat < nv.toNat := by
                  have he := m7_get_congr (xs := kbt) (by bv_omega :
                    (352#32 + (ti - 1#32)).toNat =
                      (352 + (2 ^ 32 - 1 % 2 ^ 32 + ti.toNat)) % 2 ^ 32)
                    (by bv_omega) (by omega)
                  rw [he]
                  have h0 : ¬nv.toNat ≤ ((kbt[(352 + (2 ^ 32 - 1 % 2 ^ 32 + ti.toNat)) %
                      2 ^ 32]'(by omega)) >>> (1 : Nat)).toNat := by assumption
                  omega
                exact coreInv_set_flags_bv hikt (by omega) _
            · ftactic =>
                rename_i m1' kbt1 hkbt1_eq hkbt1_l hm1' mt' kbt' hkbt'_eq hkbt'_l hmt'
                have hti_pos : 0 < ti.toNat := by
                  have h : (0#32).toNat < ti.toNat := by assumption
                  bv_omega
                have hti1 : (ti - 1#32).toNat = ti.toNat - 1 := m7_sub1_toNat hti_pos
                have hv_lt : ((kbt[(352#32 + (ti - 1#32)).toNat]'(by bv_omega)) >>>
                    (1 : Nat)).toNat < nv.toNat := by
                  have he := m7_get_congr (xs := kbt) (by bv_omega :
                    (352#32 + (ti - 1#32)).toNat =
                      (352 + (2 ^ 32 - 1 % 2 ^ 32 + ti.toNat)) % 2 ^ 32)
                    (by bv_omega) (by omega)
                  rw [he]
                  have h0 : ¬nv.toNat ≤ ((kbt[(352 + (2 ^ 32 - 1 % 2 ^ 32 + ti.toNat)) %
                      2 ^ 32]'(by omega)) >>> (1 : Nat)).toNat := by assumption
                  omega
                let vt : BitVec 32 :=
                  (kbt[(352#32 + (ti - 1#32)).toNat]'(by bv_omega)) >>> (1 : Nat)
                have hvt_lt : vt.toNat < nv.toNat := hv_lt
                have hvt_eq : vt = (kbt[(352 + (2 ^ 32 - 1 % 2 ^ 32 + ti.toNat)) %
                    2 ^ 32]'(by omega)) >>> (1 : Nat) := by
                  dsimp only [vt]
                  rw [m7_get_congr (xs := kbt) (by bv_omega :
                    (352#32 + (ti - 1#32)).toNat =
                      (352 + (2 ^ 32 - 1 % 2 ^ 32 + ti.toNat)) % 2 ^ 32)
                    (by bv_omega) (by omega)]
                have hfl : CoreInv kbuf nc kbt1 := by
                  rw [hkbt1_eq]
                  exact coreInv_set_flags_bv hikt (by omega) _
                let rsn : BitVec 32 := kbt1[(96#32 + vt).toNat]'(by bv_omega)
                have hrsn_lt : rsn.toNat < nc.toNat := by
                  have h96 : (96#32 + vt).toNat =
                      (96 + ((kbt[(352 + (2 ^ 32 - 1 % 2 ^ 32 + ti.toNat)) %
                        2 ^ 32]'(by omega)) >>> (1 : Nat)).toNat) % 2 ^ 32 := by
                    rw [← hvt_eq]; bv_omega
                  have he1 : rsn = kbt1[(96 + ((kbt[(352 + (2 ^ 32 - 1 % 2 ^ 32 + ti.toNat)) %
                      2 ^ 32]'(by omega)) >>> (1 : Nat)).toNat) % 2 ^ 32]'(by
                      rw [← hvt_eq]; omega) :=
                    m7_get_congr h96 (by bv_omega) (by rw [← hvt_eq]; omega)
                  rw [he1]; omega
                have hikt'' : CoreInv kbuf nc kbt' := by
                  rw [hkbt'_eq]
                  exact coreInv_set_meta_or hnc_le hfl hrsn_lt (by bv_omega)
                have hkbt'_l' : kbt'.length = kb3.length := hikt''.2.1.trans hkb3_l.symm
                have hact' := coreInv_acap_fit hikt'' hac_eq
                have hcl_r := coreInv_clause_ok (cid := rsn) hikt'' hnc_eq hac_eq hnc_le hrsn_lt
                  (by bv_omega) (by bv_omega) (by bv_omega)
                have hsz_r_lt := m7_and_ffff_lt (kbt'[(2144#32 + rsn).toNat]'(by bv_omega))
                have hro_le : (kbt'[(1888#32 + rsn).toNat]'(by bv_omega)).toNat +
                    ((kbt'[(2144#32 + rsn).toNat]'(by bv_omega)) &&& 0xFFFF#32).toNat ≤
                    acap.toNat := hcl_r.1
                generalize (kbt'[(1888#32 + rsn).toNat]'(by bv_omega)) = roff at hro_le ⊢
                generalize ((kbt'[(2144#32 + rsn).toNat]'(by bv_omega)) &&& 0xFFFF#32) = rsz
                  at hsz_r_lt hro_le ⊢
                refine wp_join_state0 (fun kb' m' =>
                    CoreInv kbuf nc kb' ∧ (array (t := i32) pk kb' ⋆ R) m')
                  (fun _ kb' m' ⟨hik', hm'⟩ => by
                    rw [Blocks.get_here]
                    exact hLt (ti - 1#32, kb') m' (by dsimp only; omega)
                      ⟨by dsimp only; omega, hik', hm'⟩)
                  (fun _ hJr => ?_)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
                      (fun s => s.1) (fun s => rsz.toNat - s.1.toNat)
                      (fun s ms => s.1.toNat ≤ rsz.toNat ∧ CoreInv kbuf nc s.2 ∧
                        (array (t := i32) pk s.2 ⋆ R) ms) ?_ ?_
                    · intro _ hLr
                      sym =>
                        fsteps_nogrp
                        ftactic => exact hLr (0#32, kbt') mt' ⟨Nat.zero_le _, hikt'', hmt'⟩
                    · rintro _ ⟨jr, kbr⟩ mr ⟨hjr_le, hikr, hmr⟩ hLr
                      rw [Blocks.get_here]; dsimp only at *
                      have hkbr_l : kbr.length = kb3.length := hikr.2.1.trans hkb3_l.symm
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hjr_lt : jr.toNat < rsz.toNat := by assumption
                            refine wp_join_state0 (fun kb' m' =>
                                CoreInv kbuf nc kb' ∧ (array (t := i32) pk kb' ⋆ R) m')
                              (fun _ kb' m' ⟨hik', hm'⟩ => by
                                rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact hLr (jr + 1#32, kb') m' (by dsimp only; bv_omega)
                                      ⟨by dsimp only; bv_omega, hik', hm'⟩)
                              (fun _ hJrl => ?_)
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine hJrl _ _ ⟨?_, by assumption⟩
                                  subst_eqs
                                  have hlv : ((kbr[(2912#32 + roff + jr).toNat]'(by
                                      bv_omega)) >>> (1 : Nat)).toNat < nv.toNat := by
                                    have he := m7_get_congr (xs := kbr) (by bv_omega :
                                      (2912#32 + roff + jr).toNat =
                                      (2912 + roff.toNat + jr.toNat) % 2 ^ 32)
                                      (by bv_omega) (by bv_omega)
                                    rw [he]; assumption
                                  exact coreInv_set_flags_bv hikr (by omega) _
                              · ftactic => exact hJrl kbr mr ⟨hikr, hmr⟩
                              · ftactic => exact hJrl kbr mr ⟨hikr, hmr⟩
                        · ftactic => exact hJr kbr mr ⟨hikr, hmr⟩
            · ftactic =>
                refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
                  (fun s => s.1) (fun s => nv.toNat - s.1.toNat)
                  (fun s ms => s.1.toNat ≤ nv.toNat ∧ CoreInv kbuf nc s.2 ∧
                    (array (t := i32) pk s.2 ⋆ R) ms) ?_ ?_
                · intro _ hLf2
                  sym =>
                    fsteps_nogrp
                    ftactic => exact hLf2 (0#32, kbt) mt ⟨Nat.zero_le _, hikt, hmt⟩
                · rintro _ ⟨iv2, kb4⟩ m4 ⟨hiv2_le, hik4, hm4⟩ hLf2
                  rw [Blocks.get_here]; dsimp only at *
                  have hkb4_l : kb4.length = kb3.length := hik4.2.1.trans hkb3_l.symm
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hiv2_lt : iv2.toNat < nv.toNat := by assumption
                        refine hLf2 (iv2 + 1#32, _) _ (by dsimp only; bv_omega)
                          ⟨by dsimp only; bv_omega, ?_, by assumption⟩
                        subst_eqs
                        exact coreInv_set_flags_bv hik4 (by omega) _
                    · ftactic => exact hJinc iv2 kb4 m4 hik4 hm4
      · intro _ hJti
        sym =>
          fsteps_nogrp
          · ftactic => exact ⟨rfl, by decide⟩
          · ftactic =>
              have hle : te0.toNat ≤ 64 := by
                have h : ¬(64#32).toNat < te0.toNat := by assumption
                bv_omega
              exact ⟨rfl, hle⟩

/-! ## Phase 1: Entry, Clear Core Flags & Inconsistent Clause Seed -/

/-- Canonical FrameCalc WP proof for `kissat_def_kitten_core_fallback`. -/
public theorem kissat_def_kitten_core_fallback_wp (Γ : Env) :
    ∀ a m Q X, defKittenCoreFallbackSpec a m Q X →
      Func.wp Γ kissat_def_kitten_core_fallback_body a m Q X := by
  rintro ⟨pk, ⟨⟩⟩ m0 Q X ⟨kbuf, R, hok0, hm0, hQ⟩
  have hlen0 := k6BufOk_base_ge hok0
  have hlt28 := k6BufOk_len_lt hok0
  unfold Func.wp kissat_def_kitten_core_fallback_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ kbuf m0 rfl (fun _ _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) hm0
    · ftactic => exact hQ kbuf m0 rfl (fun _ _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) hm0
    · ftactic =>
        have hnc_le : kbuf[1].toNat ≤ 256 := by
          have h : ¬(256#32).toNat < kbuf[1].toNat := by assumption
          bv_omega
        have hnv_le : kbuf[0].toNat ≤ 64 := by
          have h : ¬(64#32).toNat < kbuf[0].toNat := by assumption
          bv_omega
        have hnc_eq : kbuf[1]? = some kbuf[1] := List.getElem?_eq_getElem (by omega)
        have hac_eq : kbuf[15]? = some kbuf[15] := List.getElem?_eq_getElem (by omega)
        have hnc_getD : kbuf[khNc]?.getD 0#32 = kbuf[1] := m7_getD_eq (by unfold khNc; omega)
        clear hc
        generalize kbuf[1] = nc at hnc_le hnc_eq hnc_getD ⊢
        generalize kbuf[0] = nv at hnv_le ⊢
        generalize kbuf[15] = acap at hac_eq ⊢
        refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
          (fun s => s.1) (fun s => nc.toNat - s.1.toNat)
          (fun s ms => s.1.toNat ≤ nc.toNat ∧ CoreInv kbuf nc s.2 ∧
            (array (t := i32) pk s.2 ⋆ R) ms) ?_ ?_
        · intro _ hL0
          sym =>
            fsteps_nogrp
            ftactic => exact hL0 (0#32, kbuf) m0 ⟨Nat.zero_le _, coreInv_refl hok0, hm0⟩
        · rintro _ ⟨i0, kb1⟩ m1 ⟨hi0_le, hik1, hm1⟩ hL0
          rw [Blocks.get_here]; dsimp only at *
          have hkb1_l := hik1.2.1
          have hac1 := coreInv_acap_fit hik1 hac_eq
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hi0_lt : i0.toNat < nc.toNat := by assumption
                refine hL0 (i0 + 1#32, _) _ (by dsimp only; bv_omega)
                  ⟨by dsimp only; bv_omega, ?_, by assumption⟩
                subst_eqs
                exact coreInv_set_meta_clear hnc_le hik1 hi0_lt _
            · ftactic =>
                refine wp_join_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
                  (fun s => s.1)
                  (fun s ms => CoreInv kbuf nc s.2 ∧ (array (t := i32) pk s.2 ⋆ R) ms) ?_ ?_
                · rintro _ ⟨_, kbf⟩ mf ⟨hikf, hmf⟩
                  rw [Blocks.get_here]; dsimp only at *
                  have hfix := core_fixpoint_wp (Γ := Γ) (X := X) (pk := pk) (kbuf := kbuf)
                    (kb0 := kbf) (nc := nc) (nv := nv) (acap := acap) (R := R) (Q := Q) (m0 := mf)
                    hnc_le hnv_le hnc_eq hac_eq hnc_getD hikf hmf hQ
                  dsimp only [cFixpointE, cSGrpBI, cSJF, cSLd3, cSL3, cSLd, cSLet,
                    cDfltT, cDflt] at hfix
                  exact hfix
                · intro Jinc hJinc
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hinc_lt : (kb1[7]'(by omega)).toNat < nc.toNat := by assumption
                        generalize kb1[7] = inc at hinc_lt ⊢
                        refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
                          (fun s => s.1) (fun s => nv.toNat - s.1.toNat)
                          (fun s ms => s.1.toNat ≤ nv.toNat ∧ CoreInv kbuf nc s.2 ∧
                            (array (t := i32) pk s.2 ⋆ R) ms) ?_ ?_
                        · intro _ hLf1
                          sym =>
                            fsteps_nogrp
                            ftactic => exact hLf1 (0#32, kb1) m1 ⟨Nat.zero_le _, hik1, hm1⟩
                        · rintro _ ⟨iv1, kb2⟩ m2 ⟨hiv1_le, hik2, hm2⟩ hLf1
                          rw [Blocks.get_here]; dsimp only at *
                          have hkb2_l := hik2.2.1
                          have hac2 := coreInv_acap_fit hik2 hac_eq
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hiv1_lt : iv1.toNat < nv.toNat := by assumption
                                refine hLf1 (iv1 + 1#32, _) _ (by dsimp only; bv_omega)
                                  ⟨by dsimp only; bv_omega, ?_, by assumption⟩
                                subst_eqs
                                exact coreInv_set_flags_bv hik2 (by omega) _
                            · ftactic =>
                                have hik2_or : CoreInv kbuf nc (kb2.set (2144#32 + inc).toNat
                                    ((kb2[(2144#32 + inc).toNat]'(by bv_omega)) |||
                                      0x80000000#32)) :=
                                  coreInv_set_meta_or hnc_le hik2 hinc_lt (by bv_omega)
                                rename_i m2' kb2' hkb2'_eq hkb2'_l hm2'
                                have hik2' : CoreInv kbuf nc kb2' := by
                                  rw [hkb2'_eq]; exact hik2_or
                                have hkb2'_l' : kb2'.length = kbuf.length := hik2'.2.1
                                have hac2' := coreInv_acap_fit hik2' hac_eq
                                have hcl_inc' := coreInv_clause_ok hik2' hnc_eq hac_eq hnc_le
                                  hinc_lt (by bv_omega) (by bv_omega) (by bv_omega)
                                have hsz_inc_lt := m7_and_ffff_lt
                                  (kb2'[(2144#32 + inc).toNat]'(by bv_omega))
                                have hoff_inc : (kb2'[(1888#32 + inc).toNat]'(by bv_omega)).toNat +
                                    ((kb2'[(2144#32 + inc).toNat]'(by bv_omega)) &&&
                                      0xFFFF#32).toNat ≤ acap.toNat := hcl_inc'.1
                                generalize (kb2'[(1888#32 + inc).toNat]'(by bv_omega)) = off_i
                                  at hoff_inc ⊢
                                generalize ((kb2'[(2144#32 + inc).toNat]'(by bv_omega)) &&&
                                  0xFFFF#32) = sz_i at hsz_inc_lt hoff_inc ⊢
                                refine wp_join_state0 (fun kb' m' =>
                                    CoreInv kbuf nc kb' ∧ (array (t := i32) pk kb' ⋆ R) m') ?_ ?_
                                · intro _ kb3 m3 ⟨hik3, hm3⟩
                                  rw [Blocks.get_here]
                                  have htr := core_trail_wp (Γ := Γ) (X := X) (pk := pk)
                                    (kbuf := kbuf) (kb3 := kb3) (nc := nc) (nv := nv)
                                    (acap := acap) (R := R) (Q := Q) (Jinc := Jinc) (m3 := m3)
                                    hnc_le hnv_le hnc_eq hac_eq hik3 hm3
                                    (fun iv kb' m' hik' hm' => hJinc (iv, kb') m' ⟨hik', hm'⟩)
                                  dsimp only [cTrailE, cSGrpBN, cSGrpKI, cSGrpBI, cSSt, cSJT, cSJF,
                                    cSLd4, cSLd3, cSL4, cSL3, cSLd, cSLetI, cSLet,
                                    cDfltT, cDflt] at htr
                                  exact htr
                                · intro _ hJincCl
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wp_while_state1 (t := i32)
                                        (α := BitVec 32 × List (BitVec 32))
                                        (fun s => s.1) (fun s => sz_i.toNat - s.1.toNat)
                                        (fun s ms => s.1.toNat ≤ sz_i.toNat ∧
                                          CoreInv kbuf nc s.2 ∧
                                          (array (t := i32) pk s.2 ⋆ R) ms) ?_ ?_
                                      · intro _ hLinc
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            exact hLinc (0#32, kb2') m2'
                                              ⟨Nat.zero_le _, hik2', hm2'⟩
                                      · rintro _ ⟨ji, kb3⟩ m3 ⟨hji_le, hik3, hm3⟩ hLinc
                                        rw [Blocks.get_here]; dsimp only at *
                                        have hkb3_l := hik3.2.1
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hji_lt : ji.toNat < sz_i.toNat := by assumption
                                              refine wp_join_state0 (fun kb' m' =>
                                                  CoreInv kbuf nc kb' ∧
                                                  (array (t := i32) pk kb' ⋆ R) m')
                                                (fun _ kb' m' ⟨hik', hm'⟩ => by
                                                  rw [Blocks.get_here]
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      exact hLinc (ji + 1#32, kb') m'
                                                        (by dsimp only; bv_omega)
                                                        ⟨by dsimp only; bv_omega, hik', hm'⟩)
                                                (fun _ hJil => ?_)
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    refine hJil _ _ ⟨?_, by assumption⟩
                                                    subst_eqs
                                                    have hlv : ((kb3[(2912#32 + off_i +
                                                        ji).toNat]'(by bv_omega)) >>>
                                                        (1 : Nat)).toNat < nv.toNat := by
                                                      have he := m7_get_congr (xs := kb3)
                                                        (by bv_omega : (2912#32 + off_i +
                                                          ji).toNat =
                                                          (2912 + off_i.toNat + ji.toNat) %
                                                            2 ^ 32)
                                                        (by bv_omega) (by bv_omega)
                                                      rw [he]; assumption
                                                    exact coreInv_set_flags_bv hik3 (by omega) _
                                                · ftactic => exact hJil kb3 m3 ⟨hik3, hm3⟩
                                          · ftactic => exact hJincCl kb3 m3 ⟨hik3, hm3⟩
                    · ftactic => exact hJinc (i0, kb1) m1 ⟨hik1, hm1⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition
