/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proofs.Driver.GateBase
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.GateEval
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude

/-!
# Dense Truth-Table Evaluation Phase WP Proof (`Arisca.Proofs.Driver.GateDense`)

Proves `ar_do_gate_dense_wp` covering gate kinds `1..7` in `ar_do_gate`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca (Aig)
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Poly
open LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Src.Driver

local macro "c0_omega" : tactic =>
  `(tactic| c0_grind [FC.C0Stepper.normIdx_toNat_OfNat])

private theorem dense_dlit {Γ : LeanQbe.T.Env} (hDlit : Γ.Has "ar_dlit" arDlitSpec)
    {pa : Arg Val i64} {ja na : Arg Val i32} {d : List (BitVec 64)} (F : Mem 64 → Prop)
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Tup Val [] → Expr Val Cont rs} {m : Mem 64}
    (hj : ja.val.toNat < 4) (hd : d.length = 16) (hm : (array64 pa.val d ⋆ F) m)
    (hk : ∀ d' m', d'.length = 16 → (array64 pa.val d' ⋆ F) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := []) "ar_dlit" (pa, ja, na, ()) k) m :=
  gate_dlit_step hDlit rfl rfl rfl hj hd hm hk

private theorem dense_dzero {Γ : LeanQbe.T.Env} (hDzero : Γ.Has "ar_dzero" arDzeroSpec)
    {pa : Arg Val i64} {d : List (BitVec 64)} (F : Mem 64 → Prop)
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Tup Val [] → Expr Val Cont rs} {m : Mem 64}
    (hd : d.length = 16) (hm : (array64 pa.val d ⋆ F) m)
    (hk : ∀ d' m', d'.length = 16 → (array64 pa.val d' ⋆ F) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64]) (bs := []) "ar_dzero" (pa, ()) k) m :=
  gate_dzero_step hDzero rfl hd hm hk

private theorem dense_dmul {Γ : LeanQbe.T.Env} (hDmul : Γ.Has "ar_dmul" arDmulSpec)
    {aa ba ca : Arg Val i64} {a b c : List (BitVec 64)} (F : Mem 64 → Prop)
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Tup Val [] → Expr Val Cont rs} {m : Mem 64}
    (ha : a.length = 16) (hb : b.length = 16) (hc : c.length = 16)
    (hm : (array64 aa.val a ⋆ array64 ba.val b ⋆ array64 ca.val c ⋆ F) m)
    (hk : ∀ c' m', c'.length = 16 →
      (array64 aa.val a ⋆ array64 ba.val b ⋆ array64 ca.val c' ⋆ F) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := []) "ar_dmul" (aa, ba, ca, ()) k) m :=
  gate_dmul_step hDmul rfl rfl rfl ha hb hc hm hk

private theorem dense_daxpy {Γ : LeanQbe.T.Env} (hDaxpy : Γ.Has "ar_daxpy" arDaxpySpec)
    {ya ka xa : Arg Val i64} {y x : List (BitVec 64)} (F : Mem 64 → Prop)
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Tup Val [] → Expr Val Cont rs} {m : Mem 64}
    (hy : y.length = 16) (hx : x.length = 16)
    (hm : (array64 ya.val y ⋆ array64 xa.val x ⋆ F) m)
    (hk : ∀ y' m', y'.length = 16 →
      (array64 ya.val y' ⋆ array64 xa.val x ⋆ F) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := []) "ar_daxpy" (ya, ka, xa, ()) k) m :=
  gate_daxpy_step hDaxpy rfl rfl rfl hy hx hm hk

private theorem doff16 : BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 16) * 8 = 128#64 := by decide
private theorem doff32 : BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 32) * 8 = 256#64 := by decide
private theorem doff48 : BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 48) * 8 = 384#64 := by decide
private theorem doff64 : BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 64) * 8 = 512#64 := by decide
private theorem doff80 : BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 80) * 8 = 640#64 := by decide
private theorem doff96 : BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 96) * 8 = 768#64 := by decide
private theorem doff112 : BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 112) * 8 = 896#64 := by decide

@[expose] public def DenseRest (s : ArCtxState)
    (_bindArr ruleOff ruleN partnerArr : List (BitVec 32))
    (dRest : List (BitVec 64)) (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64))
    (rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64)) (rsPool : List (BitVec 32))
    (F : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (s.dense + 1024#64) dRest ⋆
  arrayPad i32 s.gsy gsy ⋆ array64 s.gcl gcl ⋆ array64 s.gch gch ⋆
  array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
  array (t := i32) s.partner partnerArr ⋆ rsMem s rsM rsL rsH rsPool ⋆ F

@[expose] public def Dense8 (cx : BitVec 64) (s : ArCtxState) (Rest : Mem 64 → Prop)
    (a0 a1 a2 a3 a4 a5 a6 a7 : List (BitVec 64)) : Mem 64 → Prop :=
  arCtxMem cx s ⋆ array64 s.dense a0 ⋆ array64 (s.dense + 128#64) a1 ⋆
    array64 (s.dense + 256#64) a2 ⋆ array64 (s.dense + 384#64) a3 ⋆
    array64 (s.dense + 512#64) a4 ⋆ array64 (s.dense + 640#64) a5 ⋆
    array64 (s.dense + 768#64) a6 ⋆ array64 (s.dense + 896#64) a7 ⋆ Rest

local macro "dense_ac " h:term : tactic =>
  `(tactic| (
    have h_ac := $h
    dsimp (config := { zetaDelta := true, failIfUnchanged := false })
      only [Arg.val, Dense8] at h_ac ⊢
    try rw [doff16] at h_ac
    try rw [doff16]
    try rw [doff32] at h_ac
    try rw [doff32]
    try rw [doff48] at h_ac
    try rw [doff48]
    try rw [doff64] at h_ac
    try rw [doff64]
    try rw [doff80] at h_ac
    try rw [doff80]
    try rw [doff96] at h_ac
    try rw [doff96]
    try rw [doff112] at h_ac
    try rw [doff112]
    exact sep_cast h_ac (by ac_rfl)))

private abbrev DenseInv (cx : BitVec 64) (s : ArCtxState) (Rest : Mem 64 → Prop)
    (m' : Mem 64) : Prop :=
  ∃ a0 a1 a2 a3 a4 a5 a6 a7 : List (BitVec 64),
    a0.length = 16 ∧ a1.length = 16 ∧ a2.length = 16 ∧ a3.length = 16 ∧
    a4.length = 16 ∧ a5.length = 16 ∧ a6.length = 16 ∧ a7.length = 16 ∧
    Dense8 cx s Rest a0 a1 a2 a3 a4 a5 a6 a7 m'

private theorem dense_inv_last {cx : BitVec 64} {s : ArCtxState} {Rest : Mem 64 → Prop}
    {a0 a1 a2 a3 a4 a5 a6 a7 : List (BitVec 64)} {m : Mem 64}
    (ha0 : a0.length = 16) (ha1 : a1.length = 16) (ha2 : a2.length = 16) (ha3 : a3.length = 16)
    (ha4 : a4.length = 16) (ha5 : a5.length = 16) (ha6 : a6.length = 16) (ha7 : a7.length = 16)
    (hm : Dense8 cx s Rest a0 a1 a2 a3 a4 a5 a6 a7 m) :
    DenseInv cx s Rest m :=
  ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hm⟩

private noncomputable def gateDenseEvalTup (p : Tup Val [i64, i64, i32, i32, i32, i32, i32]) :
    Expr Val Cont [.bool] :=
  gateEvalExpr p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1

c0_subexpr! gateDenseEvalFlat from gateDenseEvalTup at [letSkip 1]

private theorem head_wp_shl_inv {Γ : LeanQbe.T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {n : Nat} {a b : Arg Val (.bits n)} {k : FC.Head.K1 rs (.bits n)}
    (h : wp Γ Q X (.let_ (Op.mk (.shl (.bits n)) (a, b, ())) k) m) :
    wp Γ Q X (k (a.val <<< (b.val.toNat % n), ())) m := by
  simpa only [wp_let_shl_eq, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2] using h

private theorem wp_gateEvalExpr_to_denseFlat {Γ : LeanQbe.T.Env} {Q : Post [.bool]} {X : XPost}
    {cx pD : Val i64} {kraw nout nin nl j0 : Val i32} {m : Mem 64}
    (h : wp Γ Q X (gateEvalExpr cx pD kraw nout nin nl j0) m) :
    wp Γ Q X (gateDenseEvalFlat cx pD kraw nout nin j0 (1#32 <<< (nl.toNat % 32))) m :=
  FC.Ext.wp_congr_expr
    (gateDenseEvalFlat_eq cx pD kraw nout nin nl j0 (1#32 <<< (nl.toNat % 32))).symm
    (head_wp_shl_inv h)

/-- Dense truth-table polynomial construction phase WP proof for `ar_do_gate`. -/
public theorem ar_do_gate_dense_wp {Γ : LeanQbe.T.Env}
    (hDzero : Γ.Has "ar_dzero" arDzeroSpec) (hDlit : Γ.Has "ar_dlit" arDlitSpec)
    (hDmul : Γ.Has "ar_dmul" arDmulSpec) (hDaxpy : Γ.Has "ar_daxpy" arDaxpySpec)
    (hDcanon : Γ.Has "ar_dcanon" arDcanonSpec) (hCadd : Γ.Has "ar_cadd" arCaddSpec)
    (hInstall : Γ.Has "ar_install_rule" arInstallRuleSpec)
    {cx : BitVec 64} {kraw nout nin nl : BitVec 32} {s : ArCtxState} {g : Aig}
    {bindArr ruleOff ruleN partnerArr : List (BitVec 32)}
    {d0 d1 d2 d3 d4 d5 d6 d7 dRest : List (BitVec 64)}
    {gsy : List (BitVec 32)} {gcl gch : List (BitVec 64)}
    {rsM : List (BitVec 32)} {rsL rsH : List (BitVec 64)} {rsPool : List (BitVec 32)} {j0 : Val i32}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hkraw : (kraw &&& 255#32) = 6#32 → nout = 2#32)
    (hnout : nout = 1#32 ∨ nout = 2#32) (hnin : nin = 2#32 ∨ nin = 3#32)
    (hnl1 : 1 ≤ nl.toNat) (hnl6 : nl.toNat ≤ 6)
    (hnn30 : s.n_nets.toNat ≤ 0x3FFFFFFF) (hrcap30 : s.rs_cap.toNat < 2 ^ 30)
    (hrpcap32 : s.rs_pcap.toNat < 2 ^ 32) (hmasks : MasksOk s.modW s.mlo s.mhi)
    (hnout1 : 1 ≤ s.modW)
    (hd0 : d0.length = 16) (hd1 : d1.length = 16) (hd2 : d2.length = 16) (hd3 : d3.length = 16)
    (hd4 : d4.length = 16) (hd5 : d5.length = 16) (hd6 : d6.length = 16) (hd7 : d7.length = 16)
    (hgsy : 85 ≤ gsy.length) (hgcl : 16 ≤ gcl.length) (hgch : 16 ≤ gch.length)
    (houts : ∀ o < nout.toNat, (s.g_outs.getD o 0#32).toNat < s.n_nets.toNat)
    (houts_ne : nout.toNat = 2 → s.g_outs.getD 0 0#32 ≠ s.g_outs.getD 1 0#32)
    (hins : ∀ j < nin.toNat, (s.g_innet.getD j 0#32).toNat < s.n_nets.toNat)
    (hrow : ∀ ρ : Nat → Bool, ∃ t < 2 ^ nl.toNat, t < 64 ∧ GateRowOk g bindArr nin nout s ρ t)
    (hVs : ∀ j < 4, (s.g_vs.getD j 0#32).toNat / 2 < s.n_nets.toNat)
    (hrsn : s.rs_n.toNat ≤ s.rs_cap.toNat) (hrspt : s.rs_ptop.toNat ≤ s.rs_pcap.toNat)
    (hTot : monoTotalWords rsPool rsM s.rs_n.toNat ≤ s.rs_ptop.toNat)
    (hRsOk : ∀ r < s.rs_n.toNat,
      (rsPool.getD (rsM.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hRsSorted : RulesSorted rsPool rsM s.rs_n.toNat)
    (hRep : ∀ ρ : Nat → Bool,
      PartnerRep (cSig g ρ bindArr) s.n_nets.toNat partnerArr ∧
      RulesRep s.modW (cSig g ρ bindArr) s ruleOff ruleN rsM rsL rsH rsPool)
    (hm : Dense8 cx s (DenseRest s bindArr ruleOff ruleN partnerArr dRest gsy gcl gch rsM rsL rsH
      rsPool F) d0 d1 d2 d3 d4 d5 d6 d7 m)
    (hQ : ∀ ok s' ruleOff' ruleN' partnerArr' dense' gsy' gcl' gch' rsM' rsL' rsH' rsPool' m',
      s'.rs_n.toNat ≤ s.rs_cap.toNat → s'.rs_ptop.toNat ≤ s.rs_pcap.toNat →
      s' = { s with rs_n := s'.rs_n, rs_ptop := s'.rs_ptop } →
      ruleOff'.length = ruleOff.length → ruleN'.length = ruleN.length →
      partnerArr'.length = partnerArr.length → dense'.length = 128 + dRest.length →
      gsy'.length = gsy.length → gcl'.length = gcl.length → gch'.length = gch.length →
      rsM'.length = rsM.length → rsL'.length = rsL.length →
      rsH'.length = rsH.length → rsPool'.length = rsPool.length →
      (ok = true →
        monoTotalWords rsPool' rsM' s'.rs_n.toNat ≤ s'.rs_ptop.toNat ∧
        (SymsBound rsPool rsM s.rs_n.toNat s.n_nets.toNat →
          SymsBound rsPool' rsM' s'.rs_n.toNat s.n_nets.toNat) ∧
        (∀ r < s'.rs_n.toNat,
          (rsPool'.getD (rsM'.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
        RulesSorted rsPool' rsM' s'.rs_n.toNat ∧
        (∀ ρ, PartnerRep (cSig g ρ bindArr) s.n_nets.toNat partnerArr' ∧
          RulesRep s'.modW (cSig g ρ bindArr) s' ruleOff' ruleN' rsM' rsL' rsH' rsPool')) →
      (arCtxMem cx s' ⋆ array64 s.dense dense' ⋆ arrayPad i32 s.gsy gsy' ⋆
        array64 s.gcl gcl' ⋆ array64 s.gch gch' ⋆ array (t := i32) s.rule_off ruleOff' ⋆
        array (t := i32) s.rule_n ruleN' ⋆ array (t := i32) s.partner partnerArr' ⋆
        rsMem s' rsM' rsL' rsH' rsPool' ⋆ F) m' →
      Q (ok, ⟨⟩) m') :
    wp Γ Q X (gateDenseExpr cx kraw nout nin nl j0) m := by
  generalize hRest :
    DenseRest s bindArr ruleOff ruleN partnerArr dRest gsy gcl gch rsM rsL rsH rsPool F = Rest at hm
  have hm_s : Unit → _ := fun _ => hm
  dsimp only [Dense8] at hm
  sym => fsteps_nogrp; ftactic =>
    refine dense_dlit hDlit (arCtxMem cx s ⋆ array64 (s.dense + 128#64) d1 ⋆
        array64 (s.dense + 256#64) d2 ⋆ array64 (s.dense + 384#64) d3 ⋆
        array64 (s.dense + 512#64) d4 ⋆ array64 (s.dense + 640#64) d5 ⋆
        array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆ Rest)
      (by decide) hd0 (by dense_ac (hm_s ())) fun a0 _ ha0 hm0 => ?_
    clear hm hm_s
    have hm0_s : Unit → _ := fun _ => hm0
    sym => fsteps_nogrp; ftactic =>
      refine dense_dlit hDlit (arCtxMem cx s ⋆ array64 s.dense a0 ⋆
          array64 (s.dense + 256#64) d2 ⋆ array64 (s.dense + 384#64) d3 ⋆
          array64 (s.dense + 512#64) d4 ⋆ array64 (s.dense + 640#64) d5 ⋆
          array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆ Rest)
        (by decide) hd1 (by dense_ac (hm0_s ()))
        fun a1 m1 ha1 hm1 => ?_
      clear hm0 hm0_s
      refine wp_join_group (fun _ m2 =>
        ∃ a2 : List (BitVec 64), a2.length = 16 ∧
          Dense8 cx s Rest a0 a1 a2 d3 d4 d5 d6 d7 m2) ?_ ?_
      · rintro _ _ m2 ⟨a2, ha2, hm2⟩
        have hm2_s : Unit → _ := fun _ => hm2
        sym => fsteps_nogrp; ftactic =>
          refine dense_dzero hDzero (arCtxMem cx s ⋆ array64 s.dense a0 ⋆
              array64 (s.dense + 128#64) a1 ⋆ array64 (s.dense + 256#64) a2 ⋆
              array64 (s.dense + 384#64) d3 ⋆ array64 (s.dense + 512#64) d4 ⋆
              array64 (s.dense + 640#64) d5 ⋆ array64 (s.dense + 768#64) d6 ⋆ Rest)
            hd7 (by dense_ac (hm2_s ()))
            fun a7 m7 ha7 hm7 => ?_
          clear hm2 hm2_s
          refine wp_join_group (fun _ mJ => DenseInv cx s Rest mJ) ?_ ?_
          · rintro _ _ mJ
              ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hmJ⟩
            let F_eval : Mem 64 → Prop :=
              array64 s.dense b0 ⋆ array64 (s.dense + 128#64) b1 ⋆
              array64 (s.dense + 256#64) b2 ⋆ array64 (s.dense + 384#64) b3 ⋆
              array64 (s.dense + 512#64) b4 ⋆ array64 (s.dense + 640#64) b5 ⋆
              array64 (s.dense + 1024#64) dRest ⋆ F
            apply FC.Head.head_wp_shl (va := 1#32) (vb := nl) rfl rfl
            refine FC.Ext.wp_congr_expr (rfl : _ =
              gateDenseEvalFlat cx s.dense kraw nout nin j0 (1#32 <<< (nl.toNat % 32))) ?_
            apply wp_gateEvalExpr_to_denseFlat
            refine ar_do_gate_eval_wp hDcanon hCadd hInstall (F := F_eval)
              hkraw hnout hnin hnl1 hnl6 hnn30 hrcap30 hrpcap32 hmasks hnout1
              hb6 hb7 hgsy hgcl hgch houts houts_ne hins hrow hVs
              hrsn hrspt hTot hRsOk hRsSorted hRep
              (by dsimp only [Dense8] at hmJ; rw [← hRest] at hmJ
                  dsimp only [DenseRest, F_eval] at hmJ ⊢; framecalc using hmJ) ?_
            intro ok s' ro' rn' pa' gsy' gcl' gch' rm' rl' rh' rp' m'
              h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hok hm'
            have hmg := dense_merge8 s.dense b0 b1 b2 b3 b4 b5 b6 b7 dRest
              hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
            refine hQ ok s' ro' rn' pa' (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ dRest)
              gsy' gcl' gch' rm' rl' rh' rp' m'
              h1 h2 h3 h4 h5 h6 hmg.1 h7 h8 h9 h10 h11 h12 h13 hok ?_
            rw [← hmg.2]
            dsimp only [F_eval] at hm'
            framecalc using hm'
          · intro J hJ
            let Rbase : Mem 64 → Prop := arCtxMem cx s ⋆ array64 (s.dense + 256#64) a2 ⋆ Rest
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine dense_dmul hDmul (array64 (s.dense + 384#64) d3 ⋆
                      array64 (s.dense + 512#64) d4 ⋆ array64 (s.dense + 640#64) d5 ⋆
                      array64 (s.dense + 896#64) a7 ⋆ Rbase)
                    ha0 ha1 hd6 (by dense_ac hm7) fun b6 _ hb6 hm_b => ?_
                  exact FC.Head.head_wp_jump rfl rfl
                    (hJ () _ ⟨a0, a1, a2, d3, d4, d5, b6, a7,
                      ha0, ha1, ha2, hd3, hd4, hd5, hb6, ha7, by dense_ac hm_b⟩)
              · ftactic =>
                  refine wp_join_group (fun _ m3 => DenseInv cx s Rest m3)
                    (fun _ _ m3 hm3 => hJ () m3 hm3)
                    fun _J2 _hJ2 => by
                    refine wp_join_group (fun _ m4 => m4 = m7) ?_ ?_
                    · rintro _ _ _ rfl
                      let R4 := array64 (s.dense + 512#64) d4 ⋆ array64 (s.dense + 640#64) d5 ⋆
                        array64 (s.dense + 896#64) a7 ⋆ Rbase
                      sym => fsteps_nogrp; ftactic =>
                        refine dense_dmul hDmul (array64 (s.dense + 768#64) d6 ⋆ R4) ha0 ha1 hd3
                          (by dense_ac hm7) fun b3 _ hb3 hma => ?_
                        clear hm7
                        refine dense_dzero hDzero
                          (array64 s.dense a0 ⋆ array64 (s.dense + 128#64) a1 ⋆
                            array64 (s.dense + 384#64) b3 ⋆ R4)
                          hd6 (by dense_ac hma) fun b6 _ hb6 hmb => ?_
                        clear hma
                        refine dense_daxpy hDaxpy (array64 (s.dense + 128#64) a1 ⋆
                            array64 (s.dense + 384#64) b3 ⋆ R4)
                          hb6 ha0 (by dense_ac hmb) fun b6' _ hb6' hmc => ?_
                        clear hmb
                        refine dense_daxpy hDaxpy
                          (array64 s.dense a0 ⋆ array64 (s.dense + 384#64) b3 ⋆ R4)
                          hb6' ha1 (by dense_ac hmc) fun b6'' md hb6'' hmd => ?_
                        clear hmc
                        refine wp_join_group (fun ⟨_, _⟩ m5 => DenseInv cx s Rest m5 ∧
                            ∃ d6c : List (BitVec 64), d6c.length = 16) ?_ ?_
                        · rintro _ ⟨_, _⟩ m5 ⟨⟨c0, c1, c2, c3, c4, c5, c6, c7,
                            hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hm5⟩, _⟩
                          clear hmd
                          have hm5_s : Unit → _ := fun _ => hm5; clear hm5
                          sym => fsteps_nogrp; ftactic =>
                            refine dense_daxpy hDaxpy (arCtxMem cx s ⋆ array64 s.dense c0 ⋆
                                array64 (s.dense + 128#64) c1 ⋆ array64 (s.dense + 256#64) c2 ⋆
                                array64 (s.dense + 512#64) c4 ⋆ array64 (s.dense + 640#64) c5 ⋆
                                array64 (s.dense + 896#64) c7 ⋆ Rest) hc6 hc3
                              (by dense_ac (hm5_s ())) fun c6' _ hc6' hmf => ?_
                            clear hm5_s
                            exact FC.Head.head_wp_jump rfl rfl
                              (_hJ2 () _ ⟨c0, c1, c2, c3, c4, c5, c6', c7,
                                hc0, hc1, hc2, hc3, hc4, hc5, hc6', hc7, by dense_ac hmf⟩)
                        · intro _J4 _hJ4
                          have hinv_md : DenseInv cx s Rest md ∧
                              ∃ d6c : List (BitVec 64), d6c.length = 16 :=
                            ⟨⟨a0, a1, a2, b3, d4, d5, b6'', a7, ha0, ha1, ha2, hb3,
                              hd4, hd5, hb6'', ha7, by dense_ac hmd⟩, b6'', hb6''⟩
                          clear hmd
                          sym =>
                            fsteps_nogrp
                            all_goals ftactic => exact hinv_md
                    · intro _J3 _hJ3
                      have hm7_s : Unit → _ := fun _ => hm7; clear hm7
                      sym =>
                        fsteps_nogrp
                        · ftactic => rfl
                        · ftactic => rfl
                        · ftactic =>
                            refine wp_join_group (fun _ m4o => DenseInv cx s Rest m4o)
                              (fun _ _ m4o hm4o => _hJ2 () m4o hm4o) fun _J4o _hJ4o => by
                              refine wp_join_group (fun _ m5 => m5 = m7) ?_ ?_
                              · rintro _ _ _ rfl
                                let R5 := array64 (s.dense + 896#64) a7 ⋆ Rbase
                                let R5no2 := array64 (s.dense + 896#64) a7 ⋆ arCtxMem cx s ⋆ Rest
                                sym => fsteps_nogrp; ftactic =>
                                  refine dense_dzero hDzero (array64 s.dense a0 ⋆
                                      array64 (s.dense + 128#64) a1 ⋆
                                      array64 (s.dense + 384#64) d3 ⋆
                                      array64 (s.dense + 512#64) d4 ⋆
                                      array64 (s.dense + 640#64) d5 ⋆ R5) hd6
                                    (by dense_ac (hm7_s ())) fun c6 _ hc6 hmA => ?_
                                  clear hm7_s
                                  refine dense_dmul hDmul (array64 (s.dense + 512#64) d4 ⋆
                                      array64 (s.dense + 640#64) d5 ⋆
                                      array64 (s.dense + 768#64) c6 ⋆ R5)
                                    ha0 ha1 hd3 (by dense_ac hmA) fun c3 _ hc3 hmB => ?_
                                  clear hmA
                                  refine dense_daxpy hDaxpy (array64 s.dense a0 ⋆
                                      array64 (s.dense + 128#64) a1 ⋆
                                      array64 (s.dense + 512#64) d4 ⋆
                                      array64 (s.dense + 640#64) d5 ⋆ R5) hc6 hc3
                                    (by dense_ac hmB) fun c6_1 _ hc6_1 hmC => ?_
                                  clear hmB
                                  refine dense_dmul hDmul (array64 s.dense a0 ⋆
                                      array64 (s.dense + 128#64) a1 ⋆
                                      array64 (s.dense + 512#64) d4 ⋆
                                      array64 (s.dense + 768#64) c6_1 ⋆ R5no2) hc3 ha2 hd5
                                    (by dense_ac hmC) fun c5 _ hc5 hmD => ?_
                                  clear hmC
                                  refine dense_dmul hDmul (array64 (s.dense + 128#64) a1 ⋆
                                      array64 (s.dense + 384#64) c3 ⋆
                                      array64 (s.dense + 640#64) c5 ⋆
                                      array64 (s.dense + 768#64) c6_1 ⋆ R5no2) ha0 ha2 hd4
                                    (by dense_ac hmD) fun c4 _ hc4 hmE => ?_
                                  clear hmD
                                  refine dense_daxpy hDaxpy (array64 s.dense a0 ⋆
                                      array64 (s.dense + 128#64) a1 ⋆
                                      array64 (s.dense + 384#64) c3 ⋆
                                      array64 (s.dense + 640#64) c5 ⋆ R5) hc6_1 hc4
                                    (by dense_ac hmE) fun c6_2 _ hc6_2 hmF => ?_
                                  clear hmE
                                  refine dense_dmul hDmul (array64 s.dense a0 ⋆
                                      array64 (s.dense + 384#64) c3 ⋆
                                      array64 (s.dense + 640#64) c5 ⋆
                                      array64 (s.dense + 768#64) c6_2 ⋆ R5no2) ha1 ha2 hc4
                                    (by dense_ac hmF) fun c4' _ hc4' hmG => ?_
                                  clear hmF
                                  refine dense_daxpy hDaxpy (array64 s.dense a0 ⋆
                                      array64 (s.dense + 128#64) a1 ⋆
                                      array64 (s.dense + 384#64) c3 ⋆
                                      array64 (s.dense + 640#64) c5 ⋆ R5) hc6_2 hc4'
                                    (by dense_ac hmG) fun c6_3 mH hc6_3 hmH => ?_
                                  clear hmG
                                  refine wp_join_group (fun _ mW => DenseInv cx s Rest mW)
                                    (fun _ _ mW hmW => _hJ4o () mW hmW) fun _J5 _hJ5 => by
                                    let R3 := array64 (s.dense + 512#64) c4' ⋆ R5
                                    have hmH_s : Unit → _ := fun _ => hmH; clear hmH
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          refine dense_dzero hDzero (array64 s.dense a0 ⋆
                                              array64 (s.dense + 128#64) a1 ⋆
                                              array64 (s.dense + 640#64) c5 ⋆
                                              array64 (s.dense + 768#64) c6_3 ⋆ R3) hc3
                                            (by dense_ac (hmH_s ())) fun c3_1 _ hc3_1 hmI => ?_
                                          clear hmH_s
                                          refine dense_daxpy hDaxpy (array64 (s.dense + 128#64) a1 ⋆
                                              array64 (s.dense + 640#64) c5 ⋆
                                              array64 (s.dense + 768#64) c6_3 ⋆ R3) hc3_1 ha0
                                            (by dense_ac hmI) fun c3_2 _ hc3_2 hmJ2 => ?_
                                          clear hmI
                                          refine dense_daxpy hDaxpy (array64 s.dense a0 ⋆
                                              array64 (s.dense + 640#64) c5 ⋆
                                              array64 (s.dense + 768#64) c6_3 ⋆ R3) hc3_2 ha1
                                            (by dense_ac hmJ2) fun c3_3 _ hc3_3 hmK => ?_
                                          clear hmJ2
                                          refine dense_daxpy hDaxpy (array64 s.dense a0 ⋆
                                              array64 (s.dense + 128#64) a1 ⋆
                                              array64 (s.dense + 640#64) c5 ⋆
                                              array64 (s.dense + 768#64) c6_3 ⋆
                                              array64 (s.dense + 512#64) c4' ⋆ R5no2) hc3_3 ha2
                                            (by dense_ac hmK) fun c3_4 _ hc3_4 hmL => ?_
                                          clear hmK
                                          refine dense_daxpy hDaxpy (array64 s.dense a0 ⋆
                                              array64 (s.dense + 128#64) a1 ⋆
                                              array64 (s.dense + 640#64) c5 ⋆ R3) hc3_4 hc6_3
                                            (by dense_ac hmL) fun c3_5 _ hc3_5 hmM => ?_
                                          clear hmL
                                          refine dense_daxpy hDaxpy (array64 s.dense a0 ⋆
                                              array64 (s.dense + 128#64) a1 ⋆
                                              array64 (s.dense + 768#64) c6_3 ⋆ R3) hc3_5 hc5
                                            (by dense_ac hmM) fun c3_6 mN hc3_6 hmN => ?_
                                          clear hmM
                                          refine wp_loop_group (fun kq ⟨q, _⟩ mQ => q.toNat ≤ 16 ∧
                                            kq = 16 - q.toNat ∧
                                            ∃ r6 : List (BitVec 64), r6.length = 16 ∧
                                            Dense8 cx s Rest a0 a1 a2 c3_6 c4' c5 r6 a7 mQ)
                                            (fun Jq kq ⟨q, _⟩ mQ hrecQ
                                                ⟨hq_le, hkq, r6, hr6, hmQ⟩ => by
                                              subst hkq
                                              clear hmN
                                              dsimp only [Dense8] at hmQ
                                              sym =>
                                                fsteps
                                                · ftactic =>
                                                    have hq_lt : q.toNat < 16 := by c0_omega
                                                    have hqp1 : (q + 1).toNat = q.toNat + 1 := by
                                                      c0_omega
                                                    have hq36 : q.toNat < c3_6.length := by omega
                                                    refine hrecQ (16 - (q + 1).toNat) (q + 1, ()) _
                                                      (by omega) ⟨by omega, rfl,
                                                        r6.set q.toNat (c3_6[q.toNat]'hq36),
                                                        by simp [hr6],
                                                        by dsimp (config := {
                                                             failIfUnchanged := false })
                                                             only [Dense8]; framecalc⟩
                                                · ftactic =>
                                                    exact dense_inv_last ha0 ha1 ha2 hc3_6 hc4' hc5
                                                      hr6 ha7 hmQ)
                                            (fun Jq hJq =>
                                              FC.Head.head_wp_jump rfl rfl
                                                (hJq 16 (0#32, ()) mN ⟨Nat.zero_le _, rfl,
                                                  c6_3, hc6_3, by dense_ac hmN⟩))
                                      · ftactic =>
                                          refine dense_daxpy hDaxpy (array64 s.dense a0 ⋆
                                              array64 (s.dense + 128#64) a1 ⋆
                                              array64 (s.dense + 384#64) c3 ⋆ R3) hc6_3 hc5
                                            (by dense_ac (hmH_s ())) fun c6_4 mI hc6_4 hmI => ?_
                                          clear hmH_s
                                          refine wp_join_group (fun _ mK => DenseInv cx s Rest mK)
                                            (fun _ _ mK hmK => _hJ5 () mK hmK) fun _J6 _hJ6 => by
                                            let R7 := array64 (s.dense + 384#64) c3 ⋆
                                              array64 (s.dense + 512#64) c4' ⋆
                                              array64 (s.dense + 640#64) c5 ⋆
                                              array64 (s.dense + 768#64) c6_4 ⋆ Rbase
                                            have hmI_s : Unit → _ := fun _ => hmI; clear hmI
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  refine dense_daxpy hDaxpy
                                                    (array64 (s.dense + 128#64) a1 ⋆ R7) ha7 ha0
                                                    (by dense_ac (hmI_s ()))
                                                    fun c7_1 _ hc7_1 hmJ2 => ?_
                                                  clear hmI_s
                                                  refine dense_daxpy hDaxpy
                                                    (array64 s.dense a0 ⋆ R7) hc7_1 ha1
                                                    (by dense_ac hmJ2) fun c7_2 _ hc7_2 hmK => ?_
                                                  clear hmJ2
                                                  refine dense_daxpy hDaxpy (array64 s.dense a0 ⋆
                                                      array64 (s.dense + 128#64) a1 ⋆
                                                      array64 (s.dense + 384#64) c3 ⋆
                                                      array64 (s.dense + 512#64) c4' ⋆
                                                      array64 (s.dense + 640#64) c5 ⋆
                                                      array64 (s.dense + 768#64) c6_4 ⋆
                                                      arCtxMem cx s ⋆ Rest) hc7_2 ha2
                                                    (by dense_ac hmK) fun c7_3 mL hc7_3 hmL => ?_
                                                  clear hmK
                                                  have hmL8 : Dense8 cx s Rest a0 a1 a2 c3 c4' c5
                                                      c6_4 c7_3 mL := by dense_ac hmL
                                                  dsimp only [Dense8] at hmL8
                                                  have hidx8 : 8 < c7_3.length := by omega
                                                  clear hmL
                                                  sym => fsteps; ftactic =>
                                                    exact dense_inv_last
                                                      (a7 := c7_3.set 8 (c7_3[8]'hidx8 + (0 - 2)))
                                                      ha0 ha1 ha2 hc3 hc4' hc5 hc6_4
                                                      (by simp [hc7_3])
                                                      (by dsimp (config := {
                                                            failIfUnchanged := false })
                                                            only [Dense8]; framecalc)
                                              · ftactic =>
                                                  exact dense_inv_last ha0 ha1 ha2 hc3 hc4' hc5
                                                    hc6_4 ha7 (by dense_ac (hmI_s ()))
                              · intro _J4 _hJ4
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rfl
                                  · ftactic => rfl
                                  · ftactic => rfl
                                  · ftactic =>
                                      refine dense_dmul hDmul (array64 (s.dense + 384#64) d3 ⋆
                                          array64 (s.dense + 512#64) d4 ⋆
                                          array64 (s.dense + 640#64) d5 ⋆
                                          array64 (s.dense + 896#64) a7 ⋆ Rbase) ha0 ha1 hd6
                                        (by dense_ac (hm7_s ())) fun b6 _ hb6 hmA => ?_
                                      clear hm7_s
                                      refine dense_daxpy hDaxpy (array64 (s.dense + 128#64) a1 ⋆
                                          array64 (s.dense + 384#64) d3 ⋆
                                          array64 (s.dense + 512#64) d4 ⋆
                                          array64 (s.dense + 640#64) d5 ⋆
                                          array64 (s.dense + 768#64) b6 ⋆ Rbase) ha7 ha0
                                        (by dense_ac hmA) fun b7_1 _ hb7_1 hmB => ?_
                                      clear hmA
                                      refine dense_daxpy hDaxpy (array64 s.dense a0 ⋆
                                          array64 (s.dense + 384#64) d3 ⋆
                                          array64 (s.dense + 512#64) d4 ⋆
                                          array64 (s.dense + 640#64) d5 ⋆
                                          array64 (s.dense + 768#64) b6 ⋆ Rbase) hb7_1 ha1
                                        (by dense_ac hmB) fun b7_2 mC hc7_2 hmC => ?_
                                      clear hmB
                                      have hmC8 : Dense8 cx s Rest a0 a1 a2 d3 d4 d5 b6 b7_2 mC :=
                                        by dense_ac hmC
                                      dsimp only [Dense8] at hmC8
                                      have hidx8 : 8 < b7_2.length := by omega
                                      clear hmC
                                      sym => fsteps; ftactic =>
                                        exact dense_inv_last
                                          (a7 := b7_2.set 8 (b7_2[8]'hidx8 + (0 - 2)))
                                          ha0 ha1 ha2 hd3 hd4 hd5 hb6
                                          (by simp [hc7_2])
                                          (by dsimp (config := { failIfUnchanged := false })
                                                only [Dense8]; framecalc)
      · intro _J2 _hJ2
        have hm1_s : Unit → _ := fun _ => hm1
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine dense_dlit hDlit (arCtxMem cx s ⋆ array64 s.dense a0 ⋆
                  array64 (s.dense + 128#64) a1 ⋆ array64 (s.dense + 384#64) d3 ⋆
                  array64 (s.dense + 512#64) d4 ⋆ array64 (s.dense + 640#64) d5 ⋆
                  array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆ Rest)
                (by decide) hd2 (by dense_ac (hm1_s ()))
                fun a2 m2 ha2 hm2 => ?_
              clear hm1 hm1_s
              exact FC.Head.head_wp_jump rfl rfl (_hJ2 () m2 ⟨a2, ha2, by dense_ac hm2⟩)
          · ftactic =>
              refine dense_dzero hDzero (arCtxMem cx s ⋆ array64 s.dense a0 ⋆
                  array64 (s.dense + 128#64) a1 ⋆ array64 (s.dense + 384#64) d3 ⋆
                  array64 (s.dense + 512#64) d4 ⋆ array64 (s.dense + 640#64) d5 ⋆
                  array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆ Rest)
                hd2 (by dense_ac (hm1_s ()))
                fun a2 m2 ha2 hm2 => ?_
              clear hm1 hm1_s
              exact FC.Head.head_wp_jump rfl rfl (_hJ2 () m2 ⟨a2, ha2, by dense_ac hm2⟩)

end LeanQbe.T.Examples.Arisca.Proofs.Driver
