/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Lib.SubArtEval
public import LeanQbe.T.Examples.Sundance.Proofs.Check.FastWp
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import Init.Omega

/-!
# Sundance `StepOp.subArt` Low-Level & Term-Check WP Proofs (`HelpersSubArt1`)

FrameCalc WP proofs (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` bumps) for the first `14` C0 functions in `Sundance/Check/SubArt.lean`:
- `sc_bvp_node_off`, `sc_bvp_get_arg`, `sc_bvp_match_l`, `sc_bvp_match_r`,
  `sc_bvp_match_un`, `sc_bvp_match_bin`
- `sc_bvp_check_const01`, `sc_bvp_check_const_special`, `sc_bvp_check_limbs_const`
- `sc_bvp_check_neg`, `sc_bvp_check_ext`, `sc_bvp_check_is_zero`
- `sc_bvp_check_fold`, `sc_bvp_check_int_proj`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check.SubArt
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

public section

/-! ## 1. Pure Helpers & Zero-`framecalc` Call Combinators -/

theorem bvp_valid_bounds {bs : List UInt8} (hv : ValidBVP1 bs) :
    32 ≤ bs.length ∧
    32 + 8 * u32At bs 2 + 4 * u32At bs 4 + 20 * u32At bs 3 = bs.length ∧
    u32At bs 2 < 2 ^ 32 ∧ u32At bs 3 < 2 ^ 32 ∧ u32At bs 4 < 2 ^ 32 := by
  have htot := hv.total_len
  exact ⟨hv.len_ge, by omega, u32At_lt bs 2, u32At_lt bs 3, u32At_lt bs 4⟩

theorem bvp_node_in_bounds {bs : List UInt8} (hv : ValidBVP1 bs) {nid f : Nat}
    (hnid : nid < u32At bs 3) (hf : f < 5) :
    bvpNodeByteOff bs nid + 4 * f + 4 ≤ bs.length := by
  unfold bvpNodeByteOff nodesOff
  have htot := hv.total_len
  omega

theorem bvp_rd32_hdr {bs : List UInt8} (k : Nat) :
    (rd32Bv64 bs (4 * k)).toNat = u32At bs k := by
  rw [rd32Bv64_toNat, ← u32At_eq_rd32Bs]

theorem bvp_rd32_field {bs : List UInt8} (nid f : Nat) :
    (rd32Bv64 bs (bvpNodeByteOff bs nid + 4 * f)).toNat = bvpNodeField bs nid f := by
  rw [rd32Bv64_toNat, bvpNodeByteOff, bvpNodeField]
  rw [show 4 * (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid) + 4 * f =
      4 * (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + f) by omega]
  exact (u32At_eq_rd32Bs bs _).symm

private structure HideQ (P : Prop) : Prop where
  val : P

theorem bvp_const_cwords_fit {bs : List UInt8} (hv : ValidBVP1 bs) {nid w cwOff : Nat}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opConst)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = cwOff) (hwPos : 0 < w) :
    cwOff + (w + 31) / 32 ≤ u32At bs 4 := by
  have hok := hv.nodes_ok nid hnid
  unfold validNodeAt at hok
  dsimp only at hok
  have hf0 : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid) = 1 := hop
  have hf1 : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 1) = w := hw
  have hf2 : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 2) = cwOff := ha
  rw [hf0, hf1, hf2] at hok
  simp only [opVar, opConst, show ¬ ((1 : Nat) ≥ 32) by decide,
    show ((1 : Nat) == 0) = false by decide, show ((1 : Nat) == 1) = true by decide,
    show (w + 31) / 32 > 0 by omega, ↓reduceIte] at hok
  have hdec := of_decide_eq_true hok
  omega

theorem bvp_bitVec_of_cwords {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid w cwOff target : Nat}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opConst)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = cwOff) (hwPos : 0 < w)
    (hmatch : ∀ j < (w + 31) / 32,
      let got := u32At bs (cwordsOff (u32At bs 2) + (cwOff + j))
      let exp := (target / 2 ^ (32 * j)) % 2 ^ 32
      if j + 1 = (w + 31) / 32 ∧ w % 32 ≠ 0 then
        got % 2 ^ (w % 32) = exp % 2 ^ (w % 32)
      else got = exp)
    (assign : BVExpr.Assignment) :
    BvpEvalBv nodes assign nid w (BitVec.ofNat w target) := by
  have hfit := bvp_const_cwords_fit hp.valid hnid hop hw ha hwPos
  obtain ⟨val, hrc, hev⟩ := bvpEvalBv_const hp hnid hop hw ha assign
  let nw := (w + 31) / 32
  have hc : ∀ j < nw, cwords.get? (cwOff + j) =
      some (u32At bs (cwordsOff (u32At bs 2) + (cwOff + j))) := fun j hj =>
    hp.cwords_get (cwOff + j) (by omega)
  have h32 : ∀ j < nw, u32At bs (cwordsOff (u32At bs 2) + (cwOff + j)) < 2 ^ 32 := fun j _ =>
    u32At_lt bs _
  obtain ⟨val', hrc', hbits⟩ := readConstNatAux_cwords_match hc h32
  rw [hrc] at hrc'; injection hrc' with hveq; subst hveq
  have hbv : BitVec.ofNat w val = BitVec.ofNat w target := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]
    have hj : b / 32 < nw := by omega
    have hr : b % 32 < 32 := Nat.mod_lt b (by decide)
    rw [hbits b (by omega)]
    have htb : target.testBit b = ((target / 2 ^ (32 * (b / 32))) % 2 ^ 32).testBit (b % 32) := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and, Nat.testBit_div_two_pow]
      congr 1; omega
    rw [htb]
    have hm := hmatch (b / 32) hj
    dsimp only at hm
    by_cases htop : b / 32 + 1 = (w + 31) / 32 ∧ w % 32 ≠ 0
    · simp only [htop.1, htop.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hm
      have hrm : b % 32 < w % 32 := by omega
      have hmod : ∀ x : Nat, x.testBit (b % 32) = (x % 2 ^ (w % 32)).testBit (b % 32) := fun x => by
        rw [Nat.testBit_mod_two_pow, decide_eq_true hrm, Bool.true_and]
      rw [hmod (u32At bs (cwordsOff (u32At bs 2) + (cwOff + b / 32))),
        hmod (target / 2 ^ (32 * (b / 32)) % 2 ^ 32), hm]
    · simp only [htop, ↓reduceIte] at hm; rw [hm]
  rw [hbv] at hev; exact hev

theorem wp_bvp_node_off {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_node_off" scBvpNodeOffSpec)
    {progPtr nid : BitVec 64} {progBytes : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hv : ValidBVP1 progBytes) (h60 : progBytes.length < 2 ^ 60)
    (hnid : nid.toNat < u32At progBytes 3)
    (hm : (bytes progPtr progBytes ⋆ R) m)
    (hk : ∀ r : BitVec 64, r.toNat = bvpNodeByteOff progBytes nid.toNat →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_bvp_node_off"
      (Arg.var progPtr, Arg.var nid, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (progPtr, nid, ()) m _ X ⟨progBytes, R, hv, h60, hnid, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_get_arg_exact {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec)
    {progPtr nid op w field : BitVec 64} {aNid aOp aW : Arg Val i64}
    {progBytes : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hN : aNid.val = nid) (hO : aOp.val = op) (hW : aW.val = w)
    (hv : ValidBVP1 progBytes) (h60 : progBytes.length < 2 ^ 60)
    (hm : (bytes progPtr progBytes ⋆ R) m)
    (hk : ∀ r : BitVec 64,
      ((r = 0xFFFFFFFF#64 ∧
        ¬ (nid.toNat < u32At progBytes 3 ∧
           bvpNodeField progBytes nid.toNat 0 = op.toNat ∧
           bvpNodeField progBytes nid.toNat 1 = w.toNat)) ∨
        (nid.toNat < u32At progBytes 3 ∧
         bvpNodeField progBytes nid.toNat 0 = op.toNat ∧
         bvpNodeField progBytes nid.toNat 1 = w.toNat ∧
         r.toNat = bvpNodeField progBytes nid.toNat (2 + field.toNat))) →
      wp Γ Q X (k (r, ())) m)
    (hf : field.toNat < 3 := by decide) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_get_arg"
      (Arg.var progPtr, aNid, aOp, aW, Arg.imm field, ()) k) m := by
  simp only [wp, vals]; rw [hN, hO, hW]; dsimp only [Arg.val]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (progPtr, nid, op, w, field, ()) m _ X ⟨progBytes, R, hv, h60, hf, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_get_arg {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec)
    {progPtr nid op w field : BitVec 64} {aNid aOp aW : Arg Val i64}
    {progBytes : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hN : aNid.val = nid) (hO : aOp.val = op) (hW : aW.val = w)
    (hv : ValidBVP1 progBytes) (h60 : progBytes.length < 2 ^ 60)
    (hm : (bytes progPtr progBytes ⋆ R) m)
    (hk : ∀ r : BitVec 64,
      (r = 0xFFFFFFFF#64 ∨
        (nid.toNat < u32At progBytes 3 ∧
         bvpNodeField progBytes nid.toNat 0 = op.toNat ∧
         bvpNodeField progBytes nid.toNat 1 = w.toNat ∧
         r.toNat = bvpNodeField progBytes nid.toNat (2 + field.toNat))) →
      wp Γ Q X (k (r, ())) m)
    (hf : field.toNat < 3 := by decide) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_get_arg"
      (Arg.var progPtr, aNid, aOp, aW, Arg.imm field, ()) k) m :=
  wp_bvp_get_arg_exact hFn hN hO hW hv h60 hm
    (fun r hr => hk r (hr.imp (fun h => h.1) id)) hf

theorem wp_fwd_i64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {J : Cont [i64]} {P : Tup Val [i64] → Prop}
    {entry : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (hJ : ∀ xs, P xs → J xs m)
    (he : ∀ J' : Cont [i64], (∀ xs, P xs → J' xs m) → wp Γ Q X (entry (J', ())) m) :
    wp Γ Q X (.group (fun _ => .cons (fun (p : Tup Val [i64]) =>
      .jump (J, ()).fst (Arg.var p.fst, ())) .nil) entry) m :=
  wp_join_grp_mem (ts := [i64]) P (fun ⟨x, ⟨⟩⟩ h => by simp only [wp]; exact hJ (x, ()) h) he

theorem wp_bvp_match_l {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_match_l" scBvpMatchLSpec)
    {progPtr nid op w wantA : BitVec 64} {aNid aOp aW aA : Arg Val i64}
    {progBytes : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hN : aNid.val = nid) (hO : aOp.val = op) (hW : aW.val = w) (hA : aA.val = wantA)
    (hv : ValidBVP1 progBytes) (h60 : progBytes.length < 2 ^ 60)
    (hm : (bytes progPtr progBytes ⋆ R) m)
    (hk : ∀ r : BitVec 64,
      (r = 0xFFFFFFFF#64 ∨
        (nid.toNat < u32At progBytes 3 ∧
         bvpNodeField progBytes nid.toNat 0 = op.toNat ∧
         bvpNodeField progBytes nid.toNat 1 = w.toNat ∧
         bvpNodeField progBytes nid.toNat 2 = wantA.toNat ∧
         r.toNat = bvpNodeField progBytes nid.toNat 3)) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_match_l"
      (Arg.var progPtr, aNid, aOp, aW, aA, ()) k) m := by
  simp only [wp, vals]; rw [hN, hO, hW, hA]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (progPtr, nid, op, w, wantA, ()) m _ X ⟨progBytes, R, hv, h60, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_match_r {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_match_r" scBvpMatchRSpec)
    {progPtr nid op w wantB : BitVec 64} {aNid aOp aW aB : Arg Val i64}
    {progBytes : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hN : aNid.val = nid) (hO : aOp.val = op) (hW : aW.val = w) (hB : aB.val = wantB)
    (hv : ValidBVP1 progBytes) (h60 : progBytes.length < 2 ^ 60)
    (hm : (bytes progPtr progBytes ⋆ R) m)
    (hk : ∀ r : BitVec 64,
      (r = 0xFFFFFFFF#64 ∨
        (nid.toNat < u32At progBytes 3 ∧
         bvpNodeField progBytes nid.toNat 0 = op.toNat ∧
         bvpNodeField progBytes nid.toNat 1 = w.toNat ∧
         bvpNodeField progBytes nid.toNat 3 = wantB.toNat ∧
         r.toNat = bvpNodeField progBytes nid.toNat 2)) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_match_r"
      (Arg.var progPtr, aNid, aOp, aW, aB, ()) k) m := by
  simp only [wp, vals]; rw [hN, hO, hW, hB]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (progPtr, nid, op, w, wantB, ()) m _ X ⟨progBytes, R, hv, h60, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_match_un {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_match_un" scBvpMatchUnSpec)
    {progPtr nid op w a : BitVec 64} {aNid aOp aW aA : Arg Val i64}
    {progBytes : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hN : aNid.val = nid) (hO : aOp.val = op) (hW : aW.val = w) (hA : aA.val = a)
    (hv : ValidBVP1 progBytes) (h60 : progBytes.length < 2 ^ 60)
    (hm : (bytes progPtr progBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 →
        nid.toNat < u32At progBytes 3 ∧
        bvpNodeField progBytes nid.toNat 0 = op.toNat ∧
        bvpNodeField progBytes nid.toNat 1 = w.toNat ∧
        bvpNodeField progBytes nid.toNat 2 = a.toNat) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_match_un"
      (Arg.var progPtr, aNid, aOp, aW, aA, ()) k) m := by
  simp only [wp, vals]; rw [hN, hO, hW, hA]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (progPtr, nid, op, w, a, ()) m _ X ⟨progBytes, R, hv, h60, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_match_bin {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_match_bin" scBvpMatchBinSpec)
    {progPtr nid op w a b : BitVec 64} {aNid aOp aW aA aB : Arg Val i64}
    {progBytes : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hN : aNid.val = nid) (hO : aOp.val = op) (hW : aW.val = w)
    (hA : aA.val = a) (hB : aB.val = b)
    (hv : ValidBVP1 progBytes) (h60 : progBytes.length < 2 ^ 60)
    (hm : (bytes progPtr progBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 →
        nid.toNat < u32At progBytes 3 ∧
        bvpNodeField progBytes nid.toNat 0 = op.toNat ∧
        bvpNodeField progBytes nid.toNat 1 = w.toNat ∧
        bvpNodeField progBytes nid.toNat 2 = a.toNat ∧
        bvpNodeField progBytes nid.toNat 3 = b.toNat) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_match_bin"
      (Arg.var progPtr, aNid, aOp, aW, aA, aB, ()) k) m := by
  simp only [wp, vals]; rw [hN, hO, hW, hA, hB]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (progPtr, nid, op, w, a, b, ()) m _ X ⟨progBytes, R, hv, h60, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_check_const01 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_check_const01" scBvpCheckConst01Spec)
    {progPtr nid w isOne : BitVec 64} {aNid aW aIs : Arg Val i64}
    {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hN : aNid.val = nid) (hW : aW.val = w) (hI : aIs.val = isOne)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (h60 : progBytes.length < 2 ^ 60)
    (his : isOne = 0#64 ∨ isOne = 1#64) (hm : (bytes progPtr progBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → nid.toNat < u32At progBytes 3 ∧ 0 < w.toNat ∧ ∀ assign : BVExpr.Assignment,
        BvpEvalBv nodes assign nid.toNat w.toNat
          (if isOne = 1#64 then 1#w.toNat else 0#w.toNat)) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_check_const01"
      (Arg.var progPtr, aNid, aW, aIs, ()) k) m := by
  simp only [wp, vals]; rw [hN, hW, hI]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (progPtr, nid, w, isOne, ()) m _ X
      ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, his, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_check_const_special {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_check_const_special" scBvpCheckConstSpecialSpec)
    {progPtr nid w isIm : BitVec 64} {aNid aW aIs : Arg Val i64}
    {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hN : aNid.val = nid) (hW : aW.val = w) (hI : aIs.val = isIm)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (h60 : progBytes.length < 2 ^ 60)
    (his : isIm = 0#64 ∨ isIm = 1#64) (hm : (bytes progPtr progBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → nid.toNat < u32At progBytes 3 ∧ 0 < w.toNat ∧ ∀ assign : BVExpr.Assignment,
        BvpEvalBv nodes assign nid.toNat w.toNat
          (if isIm = 1#64 then BitVec.intMin w.toNat else BitVec.allOnes w.toNat)) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_check_const_special"
      (Arg.var progPtr, aNid, aW, aIs, ()) k) m := by
  simp only [wp, vals]; rw [hN, hW, hI]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (progPtr, nid, w, isIm, ()) m _ X
      ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, his, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_check_limbs_const {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_check_limbs_const" scBvpCheckLimbsConstSpec)
    {probPtr litA0 litA1 progPtr nid w : BitVec 64} {a0 a1 aNid aW : Arg Val i64}
    {prob : SundanceProb} {probBytes progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (h0 : a0.val = litA0) (h1 : a1.val = litA1) (hN : aNid.val = nid) (hW : aW.val = w)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (hlit : litA0.toNat + litA1.toNat ≤ prob.lits.size)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (h60 : progBytes.length < 2 ^ 60)
    (hm : (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → nid.toNat < u32At progBytes 3 ∧ 0 < w.toNat ∧ ∀ assign : BVExpr.Assignment,
        BvpEvalBv nodes assign nid.toNat w.toNat
          (BitVec.ofNat w.toNat (decodeLimbsNat prob.lits litA0.toNat litA1.toNat))) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "sc_bvp_check_limbs_const" (Arg.var probPtr, a0, a1, Arg.var progPtr, aNid, aW, ()) k) m := by
  simp only [wp, vals]; rw [h0, h1, hN, hW]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (probPtr, litA0, litA1, progPtr, nid, w, ()) m _ X
      ⟨prob, probBytes, progBytes, vars, cwords, nodes, prog, R, hprob, hwf, hlit, hp, h60, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_check_neg {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_check_neg" scBvpCheckNegSpec)
    {progPtr nid w x : BitVec 64} {aNid aW aX : Arg Val i64}
    {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hN : aNid.val = nid) (hW : aW.val = w) (hX : aX.val = x)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (h60 : progBytes.length < 2 ^ 60)
    (hm : (bytes progPtr progBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → nid.toNat < u32At progBytes 3 ∧
        ∀ (assign : BVExpr.Assignment) (vx : BitVec w.toNat),
        BvpEvalBv nodes assign x.toNat w.toNat vx →
        BvpEvalBv nodes assign nid.toNat w.toNat (-vx)) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_check_neg"
      (Arg.var progPtr, aNid, aW, aX, ()) k) m := by
  simp only [wp, vals]; rw [hN, hW, hX]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (progPtr, nid, w, x, ()) m _ X ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_check_ext {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_check_ext" scBvpCheckExtSpec)
    {progPtr nid xw x ks : BitVec 64} {aNid aXw aX aKs : Arg Val i64}
    {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hN : aNid.val = nid) (hW : aXw.val = xw) (hX : aX.val = x) (hK : aKs.val = ks)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (h60 : progBytes.length < 2 ^ 60)
    (hsum : xw.toNat + ks.toNat / 2 < 2 ^ 32) (hm : (bytes progPtr progBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ (assign : BVExpr.Assignment) (vx : BitVec xw.toNat),
        BvpEvalBv nodes assign x.toNat xw.toNat vx →
        BvpEvalBv nodes assign nid.toNat (xw.toNat + ks.toNat / 2)
          (if ks.toNat % 2 = 1 then BitVec.signExtend (xw.toNat + ks.toNat / 2) vx
           else BitVec.zeroExtend (xw.toNat + ks.toNat / 2) vx)) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_check_ext"
      (Arg.var progPtr, aNid, aXw, aX, aKs, ()) k) m := by
  simp only [wp, vals]; rw [hN, hW, hX, hK]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (progPtr, nid, xw, x, ks, ()) m _ X
      ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hsum, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_check_is_zero {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_check_is_zero" scBvpCheckIsZeroSpec)
    {progPtr nid w x : BitVec 64} {aNid aW aX : Arg Val i64}
    {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hN : aNid.val = nid) (hW : aW.val = w) (hX : aX.val = x)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (h60 : progBytes.length < 2 ^ 60)
    (hm : (bytes progPtr progBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → nid.toNat < u32At progBytes 3 ∧ 0 < w.toNat ∧
        ∀ (assign : BVExpr.Assignment) (vx : BitVec w.toNat),
        BvpEvalBv nodes assign x.toNat w.toNat vx →
        BvpEvalBv nodes assign nid.toNat 1 (BitVec.ofBool (vx == 0#w.toNat))) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_check_is_zero"
      (Arg.var progPtr, aNid, aW, aX, ()) k) m := by
  simp only [wp, vals]; rw [hN, hW, hX]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (progPtr, nid, w, x, ()) m _ X ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_check_fold {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_check_fold" scBvpCheckFoldSpec)
    {probPtr progPtr tmapPtr tid bvpNid wantOp : BitVec 64}
    {aTid aNid aOp : Arg Val i64}
    {prob : SundanceProb} {probBytes progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {n : NodeRec} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hT : aTid.val = tid) (hN : aNid.val = bvpNid) (hO : aOp.val = wantOp)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (h60 : progBytes.length < 2 ^ 60)
    (htid : tid.toNat < prob.nodes.size) (hn : prob.nodes[tid.toNat]? = some n)
    (har : n.ar = .pooled)
    (htmap : 4 * tid.toNat ≤ tmapBytes.length) (htmap60 : tmapBytes.length < 2 ^ 60)
    (hopMatch :
      (wantOp.toNat = opGateAnd ∧ n.op = NodeOp.and.toUInt16) ∨
      (wantOp.toNat = opGateOr  ∧ n.op = NodeOp.or.toUInt16) ∨
      (wantOp.toNat = opGateXor ∧ n.op = NodeOp.xor.toUInt16) ∨
      (wantOp.toNat = opAnd     ∧ n.op = NodeOp.bvand.toUInt16) ∨
      (wantOp.toNat = opOr      ∧ n.op = NodeOp.bvor.toUInt16) ∨
      (wantOp.toNat = opXor     ∧ n.op = NodeOp.bvxor.toUInt16) ∨
      (wantOp.toNat = opAdd     ∧ n.op = NodeOp.bvadd.toUInt16) ∨
      (wantOp.toNat = opMul     ∧ n.op = NodeOp.bvmul.toUInt16) ∨
      (wantOp.toNat = opAppend  ∧ n.op = NodeOp.bvconcat.toUInt16))
    (hm : (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆ bytes tmapPtr tmapBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ (M : Model (probToSig prob)) (ρ : VarEnv M) (assign : BVExpr.Assignment),
        ArtTmapValid prob M ρ assign nodes tmapBytes tid.toNat →
        BvpNodeMatches prob M ρ assign nodes tid.toNat bvpNid.toNat) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_check_fold"
      (Arg.var probPtr, Arg.var progPtr, Arg.var tmapPtr, aTid, aNid, aOp, ()) k) m := by
  simp only [wp, vals]; rw [hT, hN, hO]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (probPtr, progPtr, tmapPtr, tid, bvpNid, wantOp, ()) m _ X
      ⟨prob, probBytes, progBytes, tmapBytes, vars, cwords, nodes, prog, n, R,
       hprob, hwf, htyp, hp, h60, htid, hn, har, htmap, htmap60, hopMatch, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_check_int_proj {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_check_int_proj" scBvpCheckIntProjSpec)
    {probPtr progPtr tmapPtr intTid bvpNid wAndSafe : BitVec 64}
    {aTid aNid aWs : Arg Val i64}
    {prob : SundanceProb} {probBytes progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {upto : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hT : aTid.val = intTid) (hN : aNid.val = bvpNid) (hW : aWs.val = wAndSafe)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (h60 : progBytes.length < 2 ^ 60)
    (hw32 : wAndSafe.toNat / 2 < 2 ^ 32)
    (hlt : intTid.toNat < upto) (hupto : upto ≤ prob.nodes.size)
    (htmap : 4 * upto ≤ tmapBytes.length) (htmap60 : tmapBytes.length < 2 ^ 60)
    (hm : (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆ bytes tmapPtr tmapBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → 0 < wAndSafe.toNat / 2 ∧
        (∃ ni : NodeRec, prob.nodes[intTid.toNat]? = some ni ∧
         ∃ sri : SortRec, prob.sorts[ni.sortId.toNat]? = some sri ∧ sri.kind = .int) ∧
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M) (assign : BVExpr.Assignment),
          ArtTmapValid prob M ρ assign nodes tmapBytes upto →
          let v := evalIntNodeArt prob M ρ intTid.toNat
          BvpEvalBv nodes assign bvpNid.toNat (wAndSafe.toNat / 2)
            (BitVec.ofInt (wAndSafe.toNat / 2) v) ∧
          (wAndSafe.toNat % 2 = 1 →
            -(2 ^ (wAndSafe.toNat / 2 - 1) : Int) ≤ v ∧ v < 2 ^ (wAndSafe.toNat / 2 - 1))) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_check_int_proj"
      (Arg.var probPtr, Arg.var progPtr, Arg.var tmapPtr, aTid, aNid, aWs, ()) k) m := by
  simp only [wp, vals]; rw [hT, hN, hW]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (probPtr, progPtr, tmapPtr, intTid, bvpNid, wAndSafe, ()) m _ X
      ⟨prob, probBytes, progBytes, tmapBytes, vars, cwords, nodes, prog, upto, R,
       hprob, hwf, htyp, hp, h60, hw32, hlt, hupto, htmap, htmap60, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

/-! ## 2. WP Proofs for Node-Matching Primitives (`1..6`) -/

theorem sc_bvp_node_off_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scBvpNodeOffSpec xs m Q X → Func.wp Γ sc_bvp_node_off_body xs m Q X := by
  rintro ⟨progPtr, nid, ⟨⟩⟩ mem Q X ⟨progBytes, R, hv, h60, hnid, hm, hQ_raw⟩
  have hQ := HideQ.mk hQ_raw; clear hQ_raw
  unfold Func.wp sc_bvp_node_off_body
  obtain ⟨h32, htot, hnv, hnn, hnc⟩ := bvp_valid_bounds hv
  refine wp_rd32_imm hRd32 hm h60 (by simp; omega) ?_
  dsimp only
  refine wp_rd32_imm hRd32 hm h60 (by simp; omega) ?_
  dsimp only
  sym =>
    fsteps_nogrp
    tactic =>
      refine hQ.val _ ?_
      have h8 : (8 : BitVec 64).toNat = 8 := rfl
      have h16 : (16 : BitVec 64).toNat = 16 := rfl
      have hnvEq : (rd32Bv64 progBytes 8).toNat = u32At progBytes 2 := bvp_rd32_hdr 2
      have hncEq : (rd32Bv64 progBytes 16).toNat = u32At progBytes 4 := bvp_rd32_hdr 4
      rw [h8, h16]
      unfold bvpNodeByteOff nodesOff
      have h1 : (rd32Bv64 progBytes 8 * (8 : BitVec 64)).toNat = u32At progBytes 2 * 8 := by
        rw [BitVec.toNat_mul, hnvEq, show (8 : BitVec 64).toNat = 8 from rfl]
        exact Nat.mod_eq_of_lt (by omega)
      have h2 : (rd32Bv64 progBytes 16 * (4 : BitVec 64)).toNat = u32At progBytes 4 * 4 := by
        rw [BitVec.toNat_mul, hncEq, show (4 : BitVec 64).toNat = 4 from rfl]
        exact Nat.mod_eq_of_lt (by omega)
      have h3 : (nid * (20 : BitVec 64)).toNat = nid.toNat * 20 := by
        rw [BitVec.toNat_mul, show (20 : BitVec 64).toNat = 20 from rfl]
        exact Nat.mod_eq_of_lt (by omega)
      have h4 : ((32 : BitVec 64) + rd32Bv64 progBytes 8 * (8 : BitVec 64)).toNat =
          32 + u32At progBytes 2 * 8 := by
        rw [BitVec.toNat_add, show (32 : BitVec 64).toNat = 32 from rfl, h1]
        exact Nat.mod_eq_of_lt (by omega)
      have h5 : ((32 : BitVec 64) + rd32Bv64 progBytes 8 * (8 : BitVec 64) +
          rd32Bv64 progBytes 16 * (4 : BitVec 64)).toNat =
          32 + u32At progBytes 2 * 8 + u32At progBytes 4 * 4 := by
        rw [BitVec.toNat_add, h4, h2]
        exact Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_add, h5, h3, Nat.mod_eq_of_lt (by omega)]
      omega

theorem sc_bvp_get_arg_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hNoff : Γ.Has "sc_bvp_node_off" scBvpNodeOffSpec) :
    ∀ xs m Q X, scBvpGetArgSpec xs m Q X → Func.wp Γ sc_bvp_get_arg_body xs m Q X := by
  rintro ⟨progPtr, nid, op, w, field, ⟨⟩⟩ mem Q X ⟨progBytes, R, hv, h60, hfld, hm, hQ_raw⟩
  have hQ := HideQ.mk hQ_raw; clear hQ_raw
  unfold Func.wp sc_bvp_get_arg_body
  obtain ⟨h32, htot, _, _, _⟩ := bvp_valid_bounds hv
  refine wp_rd32_imm hRd32 hm h60 (by simp; omega) ?_
  dsimp only
  have hnnEq : (rd32Bv64 progBytes (12#64).toNat).toNat = u32At progBytes 3 := bvp_rd32_hdr 3
  sym =>
    fsteps_nogrp
    · tactic =>
        refine hQ.val _ (Or.inl ⟨rfl, fun h => ?_⟩)
        rw [show (12 : BitVec 64).toNat = (12#64).toNat from rfl] at hc; omega
    · tactic =>
        have hnidLt : nid.toNat < u32At progBytes 3 := by
          have : ¬ (nid.toNat ≥ (rd32Bv64 progBytes (12#64).toNat).toNat) := by
            intro hge; apply hc; exact BitVec.le_def.mpr hge
          omega
        refine wp_bvp_node_off hNoff hv h60 hnidLt hm fun offBv hoff => ?_
        dsimp only
        have hb0 := bvp_node_in_bounds hv hnidLt (f := 0) (by omega)
        have hb1 := bvp_node_in_bounds hv hnidLt (f := 1) (by omega)
        have hbF := bvp_node_in_bounds hv hnidLt (f := 2 + field.toNat) (by omega)
        refine wp_rd32_at hRd32 hm h60 (by rw [hoff]; omega) ?_
        dsimp only
        sym =>
          fsteps_nogrp
          · tactic =>
              refine hQ.val _ (Or.inl ⟨rfl, fun h => ?_⟩)
              have hne : rd32Bv64 progBytes offBv.toNat ≠ op := by
                intro heq; apply hc; simp [heq]
              apply hne; apply BitVec.eq_of_toNat_eq
              rw [hoff, show bvpNodeByteOff progBytes nid.toNat =
                bvpNodeByteOff progBytes nid.toNat + 4 * 0 by omega, bvp_rd32_field]
              exact h.2.1
          · tactic =>
              have hopEq : bvpNodeField progBytes nid.toNat 0 = op.toNat := by
                have heq : rd32Bv64 progBytes offBv.toNat = op := by
                  cases h : (rd32Bv64 progBytes offBv.toNat == op) <;> simp_all
                have := congrArg BitVec.toNat heq
                rw [hoff, show bvpNodeByteOff progBytes nid.toNat =
                  bvpNodeByteOff progBytes nid.toNat + 4 * 0 by omega, bvp_rd32_field] at this
                exact this
              have h4 : (offBv + 4#64).toNat = bvpNodeByteOff progBytes nid.toNat + 4 * 1 := by
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              dsimp only
              refine wp_rd32_at hRd32 hm h60
                (by change (offBv + 4#64).toNat + 4 ≤ _; rw [h4]; omega) ?_
              dsimp only
              sym =>
                fsteps_nogrp
                · tactic =>
                    refine hQ.val _ (Or.inl ⟨rfl, fun h => ?_⟩)
                    apply hc; apply BitVec.eq_of_toNat_eq
                    rw [show ((offBv.toNat + (4 : BitVec 64).toNat) % 2 ^ 64) = (offBv + 4#64).toNat
                      from rfl, h4, bvp_rd32_field]
                    exact h.2.2
                · tactic =>
                    have hwEq : bvpNodeField progBytes nid.toNat 1 = w.toNat := by
                      have heq : rd32Bv64 progBytes (offBv + 4#64).toNat = w := by
                        cases h : (rd32Bv64 progBytes (offBv + 4#64).toNat == w) <;> simp_all
                      have := congrArg BitVec.toNat heq
                      rw [h4, bvp_rd32_field] at this; exact this
                    have hfOff : (offBv + (2#64 + field) * 4#64).toNat =
                        bvpNodeByteOff progBytes nid.toNat + 4 * (2 + field.toNat) := by
                      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
                    dsimp only
                    refine wp_rd32_at hRd32 hm h60 (by
                      change (offBv + (2#64 + field) * 4#64).toNat + 4 ≤ _; rw [hfOff]; omega) ?_
                    dsimp only
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        refine hQ.val _ (Or.inr ⟨hnidLt, hopEq, hwEq, ?_⟩)
                        change (rd32Bv64 progBytes (offBv + (2#64 + field) * 4#64).toNat).toNat = _
                        rw [hfOff, bvp_rd32_field]

theorem sc_bvp_match_l_wp (Γ : Env) (hGet : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec) :
    ∀ xs m Q X, scBvpMatchLSpec xs m Q X → Func.wp Γ sc_bvp_match_l_body xs m Q X := by
  rintro ⟨progPtr, nid, op, w, wantA, ⟨⟩⟩ mem Q X ⟨progBytes, R, hv, h60, hm, hQ_raw⟩
  have hQ := HideQ.mk hQ_raw; clear hQ_raw
  unfold Func.wp sc_bvp_match_l_body
  sym =>
    fsteps_nogrp
    · tactic => exact hQ.val _ (Or.inl rfl)
    · tactic =>
        have hwaNe : wantA ≠ 0xFFFFFFFF#64 := by intro h; apply hc; simp [h]
        refine wp_bvp_get_arg hGet rfl rfl rfl hv h60 hm fun r0 hr0 => ?_
        dsimp only
        sym =>
          fsteps_nogrp
          · tactic => exact hQ.val _ (Or.inl rfl)
          · tactic =>
              have hr0Eq : r0 = wantA := by cases h : (r0 == wantA) <;> simp_all
              have hr0Ok : nid.toNat < u32At progBytes 3 ∧
                  bvpNodeField progBytes nid.toNat 0 = op.toNat ∧
                  bvpNodeField progBytes nid.toNat 1 = w.toNat ∧
                  bvpNodeField progBytes nid.toNat 2 = wantA.toNat := by
                rcases hr0 with rfl | ⟨h1, h2, h3, h4⟩
                · exact absurd hr0Eq.symm hwaNe
                · exact ⟨h1, h2, h3, h4.symm.trans (congrArg BitVec.toNat hr0Eq)⟩
              refine wp_bvp_get_arg hGet rfl rfl rfl hv h60 hm fun r1 hr1 => ?_
              dsimp only
              sym =>
                fsteps_nogrp
                tactic =>
                  rcases hr1 with rfl | ⟨_, _, _, hr1Eq⟩
                  · exact hQ.val _ (Or.inl rfl)
                  · exact hQ.val _ (Or.inr ⟨hr0Ok.1, hr0Ok.2.1, hr0Ok.2.2.1, hr0Ok.2.2.2, hr1Eq⟩)

theorem sc_bvp_match_r_wp (Γ : Env) (hGet : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec) :
    ∀ xs m Q X, scBvpMatchRSpec xs m Q X → Func.wp Γ sc_bvp_match_r_body xs m Q X := by
  rintro ⟨progPtr, nid, op, w, wantB, ⟨⟩⟩ mem Q X ⟨progBytes, R, hv, h60, hm, hQ_raw⟩
  have hQ := HideQ.mk hQ_raw; clear hQ_raw
  unfold Func.wp sc_bvp_match_r_body
  sym =>
    fsteps_nogrp
    · tactic => exact hQ.val _ (Or.inl rfl)
    · tactic =>
        have hwbNe : wantB ≠ 0xFFFFFFFF#64 := by intro h; apply hc; simp [h]
        refine wp_bvp_get_arg hGet rfl rfl rfl hv h60 hm fun r1 hr1 => ?_
        dsimp only
        sym =>
          fsteps_nogrp
          · tactic => exact hQ.val _ (Or.inl rfl)
          · tactic =>
              have hr1Eq : r1 = wantB := by cases h : (r1 == wantB) <;> simp_all
              have hr1Ok : nid.toNat < u32At progBytes 3 ∧
                  bvpNodeField progBytes nid.toNat 0 = op.toNat ∧
                  bvpNodeField progBytes nid.toNat 1 = w.toNat ∧
                  bvpNodeField progBytes nid.toNat 3 = wantB.toNat := by
                rcases hr1 with rfl | ⟨h1, h2, h3, h4⟩
                · exact absurd hr1Eq.symm hwbNe
                · exact ⟨h1, h2, h3, h4.symm.trans (congrArg BitVec.toNat hr1Eq)⟩
              refine wp_bvp_get_arg hGet rfl rfl rfl hv h60 hm fun r0 hr0 => ?_
              dsimp only
              sym =>
                fsteps_nogrp
                tactic =>
                  rcases hr0 with rfl | ⟨_, _, _, hr0Eq⟩
                  · exact hQ.val _ (Or.inl rfl)
                  · exact hQ.val _ (Or.inr ⟨hr1Ok.1, hr1Ok.2.1, hr1Ok.2.2.1, hr1Ok.2.2.2, hr0Eq⟩)

theorem sc_bvp_match_un_wp (Γ : Env) (hGet : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec) :
    ∀ xs m Q X, scBvpMatchUnSpec xs m Q X → Func.wp Γ sc_bvp_match_un_body xs m Q X := by
  rintro ⟨progPtr, nid, op, w, a, ⟨⟩⟩ mem Q X ⟨progBytes, R, hv, h60, hm, hQ_raw⟩
  have hQ := HideQ.mk hQ_raw; clear hQ_raw
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp sc_bvp_match_un_body
  sym =>
    fsteps_nogrp
    tactic =>
      have haNe : a ≠ 0xFFFFFFFF#64 := by intro h; apply hc; simp [h]
      refine wp_ret_val_grp fun Jr hJr => ?_
      refine wp_bvp_get_arg hGet rfl rfl rfl hv h60 hm fun r0 hr0 => ?_
      dsimp only
      sym =>
        fsteps_nogrp
        tactic =>
          have hr0Eq : r0 = a := by cases h : (r0 == a) <;> simp_all
          refine hQ.val 1#64 (Or.inr rfl) fun _ => ?_
          rcases hr0 with rfl | ⟨h1, h2, h3, h4⟩
          · exact absurd hr0Eq.symm haNe
          · exact ⟨h1, h2, h3, h4.symm.trans (congrArg BitVec.toNat hr0Eq)⟩

theorem sc_bvp_match_bin_wp (Γ : Env) (hML : Γ.Has "sc_bvp_match_l" scBvpMatchLSpec) :
    ∀ xs m Q X, scBvpMatchBinSpec xs m Q X → Func.wp Γ sc_bvp_match_bin_body xs m Q X := by
  rintro ⟨progPtr, nid, op, w, a, b, ⟨⟩⟩ mem Q X ⟨progBytes, R, hv, h60, hm, hQ_raw⟩
  have hQ := HideQ.mk hQ_raw; clear hQ_raw
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp sc_bvp_match_bin_body
  sym =>
    fsteps_nogrp
    tactic =>
      have hbNe : b ≠ 0xFFFFFFFF#64 := by intro h; apply hc; simp [h]
      refine wp_ret_val_grp fun Jr hJr => ?_
      refine wp_bvp_match_l hML rfl rfl rfl rfl hv h60 hm fun r1 hr1 => ?_
      dsimp only
      sym =>
        fsteps_nogrp
        tactic =>
          have hr1Eq : r1 = b := by cases h : (r1 == b) <;> simp_all
          refine hQ.val 1#64 (Or.inr rfl) fun _ => ?_
          rcases hr1 with rfl | ⟨h1, h2, h3, h4, h5⟩
          · exact absurd hr1Eq.symm hbNe
          · exact ⟨h1, h2, h3, h4, h5.symm.trans (congrArg BitVec.toNat hr1Eq)⟩

/-! ## 3. Constants & Multi-Limb Literal Checkers (`7..9`) -/

private theorem mask_rem_toNat {x rem : BitVec 64} (hrem : 0 < rem.toNat ∧ rem.toNat < 32) :
    (x &&& ((1#64 <<< rem) - 1#64)).toNat = x.toNat % 2 ^ rem.toNat := by
  have hsh : (1#64 <<< rem).toNat = 2 ^ rem.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have hlt : 1 * 2 ^ rem.toNat < 2 ^ 64 := by
      have : 2 ^ rem.toNat ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    simpa [Nat.shiftLeft_eq] using Nat.mod_eq_of_lt hlt
  have hge1 : 1 ≤ 2 ^ rem.toNat := Nat.one_le_two_pow
  have hsub : ((1#64 <<< rem) - 1#64).toNat = 2 ^ rem.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hsh]; simp; omega)), hsh]; rfl
  rw [BitVec.toNat_and, hsub, Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_pos_of_ne_zero {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat := by
  by_cases hz : x.toNat = 0
  · exact absurd (BitVec.eq_of_toNat_eq hz) h
  · omega

theorem bv64_mask_mod (x rem : BitVec 64)
    (hremPos : 0 < rem.toNat) (hremLt : rem.toNat < 32) :
    (x &&& ((1 : BitVec 64) <<< (rem.toNat % 64) - (1 : BitVec 64))).toNat =
      x.toNat % 2 ^ rem.toNat := by
  have hmod64 : rem.toNat % 64 = rem.toNat := Nat.mod_eq_of_lt (by omega)
  rw [hmod64]
  have hsh : ((1 : BitVec 64) <<< rem.toNat).toNat = 2 ^ rem.toNat := by
    rw [BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl]
    have hpow : 2 ^ rem.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hpow]
  have hpowPos : 1 ≤ 2 ^ rem.toNat := Nat.one_le_pow _ _ (by omega)
  have hsub : ((1 : BitVec 64) <<< rem.toNat - (1 : BitVec 64)).toNat = 2 ^ rem.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hsh]; simp; omega)), hsh]; rfl
  rw [BitVec.toNat_and, hsub]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat rem.toNat

theorem sc_bvp_check_const01_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hGet : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec) :
    ∀ xs m Q X, scBvpCheckConst01Spec xs m Q X → Func.wp Γ sc_bvp_check_const01_body xs m Q X := by
  rintro ⟨progPtr, nid, w, isOne, ⟨⟩⟩ mem Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, his, hm, hQ_raw⟩
  have hQ := HideQ.mk hQ_raw; clear hQ_raw
  unfold Func.wp sc_bvp_check_const01_body
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨h32, htot, hnv, hnn, hnc⟩ := bvp_valid_bounds hp.valid
  sym =>
    fsteps_nogrp
    tactic =>
      have hwPos : 0 < w.toNat := bv64_pos_of_ne_zero (by intro h; apply hc; simp [h])
      dsimp only
      refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hm fun cwOff hcw => ?_
      dsimp only
      sym =>
        fsteps_nogrp
        tactic =>
          have hcwNe : cwOff ≠ 0xFFFFFFFF#64 := by intro h; apply hc; simp [h]
          rcases hcw with rfl | ⟨hnid, hop, hwEq, hcwEq⟩
          · exact absurd rfl hcwNe
          · dsimp only [Arg.val] at hnid hop hwEq hcwEq
            have hw32 : w.toNat < 2 ^ 32 := by rw [← hwEq]; exact u32At_lt progBytes _
            have hfit := bvp_const_cwords_fit hp.valid hnid hop hwEq hcwEq.symm hwPos
            refine wp_rd32_imm hRd32 hm h60 (by simp; omega) ?_
            dsimp only
            have h8 : (8 : BitVec 64).toNat = 8 := rfl
            have hnvEq : (rd32Bv64 progBytes 8).toNat = u32At progBytes 2 := bvp_rd32_hdr 2
            rw [h8]
            let nw := (w.toNat + 31) / 32
            let target := if isOne = 1#64 then 1 else 0
            have hnwBv : ((w + (31 : BitVec 64)) >>> (5 : Nat)).toNat = nw := by
              rw [BitVec.toNat_ushiftRight, BitVec.toNat_add,
                show (31 : BitVec 64).toNat = 31 from rfl, Nat.mod_eq_of_lt (by omega),
                Nat.shiftRight_eq_div_pow]
            have hremBv : (w &&& (31 : BitVec 64)).toNat = w.toNat % 32 := by
              rw [BitVec.toNat_and, show (31 : BitVec 64).toNat = 31 from rfl]
              exact Nat.and_two_pow_sub_one_eq_mod w.toNat 5
            sym =>
              fsteps_nogrp
              tactic =>
                refine wp_loop_inv (ts := [i64])
                  (fun (jBv, ()) ml => ml = mem ∧ jBv.toNat ≤ nw ∧
                    ∀ j < jBv.toNat,
                      let got := u32At progBytes (cwordsOff (u32At progBytes 2) + (cwOff.toNat + j))
                      let exp := (target / 2 ^ (32 * j)) % 2 ^ 32
                      if j + 1 = nw ∧ w.toNat % 32 ≠ 0 then
                        got % 2 ^ (w.toNat % 32) = exp % 2 ^ (w.toNat % 32)
                      else got = exp)
                  (fun (jBv, ()) _ => nw - jBv.toNat)
                  (by rintro Ji hJi; simp only [wp]; exact hJi (0#64, ()) mem
                        ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩) ?_
                rintro Ji ⟨jBv, ⟨⟩⟩ ml ⟨rfl, hjLe, hjOk⟩ ih
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hjLt : jBv.toNat < nw := by
                        have : jBv < (w + (31 : BitVec 64)) >>> (5 : Nat) := hc
                        rw [BitVec.lt_def, hnwBv] at this; exact this
                      have hoffEq : ((32 : BitVec 64) + rd32Bv64 progBytes 8 * (8 : BitVec 64) +
                          (cwOff + jBv) * (4 : BitVec 64)).toNat =
                          4 * (cwordsOff (u32At progBytes 2) + (cwOff.toNat + jBv.toNat)) := by
                        unfold cwordsOff
                        have h1 : (rd32Bv64 progBytes 8 * (8 : BitVec 64)).toNat =
                            u32At progBytes 2 * 8 := by
                          rw [BitVec.toNat_mul, hnvEq, show (8 : BitVec 64).toNat = 8 from rfl]
                          exact Nat.mod_eq_of_lt (by omega)
                        have h2 : ((32 : BitVec 64) +
                            rd32Bv64 progBytes 8 * (8 : BitVec 64)).toNat =
                            32 + u32At progBytes 2 * 8 := by
                          rw [BitVec.toNat_add, show (32 : BitVec 64).toNat = 32 from rfl, h1]
                          exact Nat.mod_eq_of_lt (by omega)
                        have h3 : (cwOff + jBv).toNat = cwOff.toNat + jBv.toNat := by
                          rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
                        have h4 : ((cwOff + jBv) * (4 : BitVec 64)).toNat =
                            (cwOff.toNat + jBv.toNat) * 4 := by
                          rw [BitVec.toNat_mul, h3, show (4 : BitVec 64).toNat = 4 from rfl]
                          exact Nat.mod_eq_of_lt (by omega)
                        rw [BitVec.toNat_add, h2, h4, Nat.mod_eq_of_lt (by omega)]; omega
                      dsimp only
                      refine wp_rd32_at hRd32 hm h60 (by
                        change ((32 : BitVec 64) + rd32Bv64 progBytes 8 * (8 : BitVec 64) +
                          (cwOff + jBv) * (4 : BitVec 64)).toNat + 4 ≤ _
                        rw [hoffEq]; unfold cwordsOff; omega) ?_
                      dsimp only
                      have hgotEq : (rd32Bv64 progBytes ((32 : BitVec 64) +
                          rd32Bv64 progBytes 8 * (8 : BitVec 64) +
                          (cwOff + jBv) * (4 : BitVec 64)).toNat).toNat =
                          u32At progBytes (cwordsOff (u32At progBytes 2) +
                            (cwOff.toNat + jBv.toNat)) := by
                        rw [hoffEq, bvp_rd32_hdr]
                      have hremLt : (w &&& (31 : BitVec 64)).toNat < 32 := by rw [hremBv]; omega
                      have hexpEq : (target / 2 ^ (32 * jBv.toNat)) % 2 ^ 32 =
                          if jBv.toNat = 0 ∧ isOne = 1#64 then 1 else 0 := by
                        dsimp only [target]
                        cases his with
                        | inl h0 => subst h0; simp
                        | inr h1 =>
                          subst h1
                          cases hj0 : jBv.toNat with
                          | zero => simp
                          | succ m =>
                            simp only [Nat.succ_ne_zero, false_and, ↓reduceIte]
                            have : 2 ^ (32 * (m + 1)) ≥ 2 ^ 32 :=
                              Nat.pow_le_pow_right (by omega) (by omega)
                            rw [Nat.div_eq_of_lt (by omega)]
                      have hj1Bv : (jBv + (1 : BitVec 64)).toNat = jBv.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]
                        exact Nat.mod_eq_of_lt (by omega)
                      have hstep_ok : ∀ (gotBv wantBv : BitVec 64),
                          gotBv = wantBv →
                          (gotBv.toNat =
                            if jBv.toNat + 1 = nw ∧ w.toNat % 32 ≠ 0 then
                              u32At progBytes (cwordsOff (u32At progBytes 2) +
                                (cwOff.toNat + jBv.toNat)) % 2 ^ (w.toNat % 32)
                            else u32At progBytes (cwordsOff (u32At progBytes 2) +
                              (cwOff.toNat + jBv.toNat))) →
                          wantBv.toNat = (if jBv.toNat = 0 ∧ isOne = 1#64 then 1 else 0) →
                          Ji (jBv + (1 : BitVec 64), ()) ml := by
                        intro gotBv wantBv hgw hgN hwN
                        apply ih (jBv + (1 : BitVec 64), ()) ml (by dsimp only; rw [hj1Bv]; omega)
                          ⟨rfl, by rw [hj1Bv]; omega, fun j hj => ?_⟩
                        rw [hj1Bv] at hj
                        by_cases hje : j < jBv.toNat
                        · exact hjOk j hje
                        · have hEq : j = jBv.toNat := by omega
                          subst hEq; dsimp only; rw [hexpEq]
                          have heqN := congrArg BitVec.toNat hgw
                          rw [hgN, hwN] at heqN
                          by_cases htop : jBv.toNat + 1 = nw ∧ w.toNat % 32 ≠ 0
                          · simp only [htop.1, htop.2, ne_eq, not_false_eq_true, and_self,
                              ↓reduceIte] at heqN ⊢
                            have h2 : 2 ≤ 2 ^ (w.toNat % 32) := by
                              have : 2 ^ 1 ≤ 2 ^ (w.toNat % 32) :=
                                Nat.pow_le_pow_right (by omega) (by omega)
                              exact this
                            rw [heqN]; split <;> exact (Nat.mod_eq_of_lt (by omega)).symm
                          · simp only [htop, ↓reduceIte] at heqN ⊢; exact heqN
                      refine wp_join_grp_mem (ts := [i64])
                        (fun (gotBv, ()) => gotBv.toNat =
                          if jBv.toNat + 1 = nw ∧ w.toNat % 32 ≠ 0 then
                            u32At progBytes (cwordsOff (u32At progBytes 2) +
                              (cwOff.toNat + jBv.toNat)) % 2 ^ (w.toNat % 32)
                          else u32At progBytes (cwordsOff (u32At progBytes 2) +
                            (cwOff.toNat + jBv.toNat)))
                        (fun ⟨gotBv, ⟨⟩⟩ hgotN => ?_) (fun Jg hJg => ?_)
                      · refine wp_join_grp_mem (ts := [i64])
                          (fun (wantBv, ()) => wantBv.toNat =
                            if jBv.toNat = 0 ∧ isOne = 1#64 then 1 else 0)
                          (fun ⟨wantBv, ⟨⟩⟩ hwantN => ?_) (fun Jw hJw => ?_)
                        · sym =>
                            fsteps_nogrp
                            tactic =>
                              exact hstep_ok gotBv wantBv hc hgotN hwantN
                        · sym =>
                            fsteps_nogrp
                            · tactic =>
                                rename_i hj0
                                have hj0N : jBv.toNat = 0 := congrArg BitVec.toNat hj0
                                have his1 : isOne = 1#64 := hc
                                simp [hj0N, his1]
                            · tactic =>
                                rename_i hj0
                                have hisNe : isOne ≠ 1#64 := hc
                                simp [hisNe]
                            · tactic =>
                                have hjNe : jBv.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
                                simp [hjNe]
                      · sym =>
                          fsteps_nogrp
                          · tactic =>
                              rename_i heqNw
                              have heqNwN : jBv.toNat + 1 = nw := by
                                have := congrArg BitVec.toNat heqNw
                                rw [hj1Bv, hnwBv] at this; exact this
                              have hremNe : w.toNat % 32 ≠ 0 := by
                                intro h; apply hc; apply BitVec.eq_of_toNat_eq; rw [hremBv]; exact h
                              have hmask := bv64_mask_mod
                                (rd32Bv64 progBytes ((32 : BitVec 64) +
                                  rd32Bv64 progBytes 8 * (8 : BitVec 64) +
                                  (cwOff + jBv) * (4 : BitVec 64)).toNat)
                                (w &&& (31 : BitVec 64)) (by rw [hremBv]; omega) hremLt
                              simp only [heqNwN, hremNe, not_false_eq_true, and_self, ↓reduceIte]
                              rw [hmask, hgotEq, hremBv]
                          · tactic =>
                              rename_i _
                              have hrem0 : w.toNat % 32 = 0 := by
                                have := congrArg BitVec.toNat hc; rw [hremBv] at this; exact this
                              simp only [hrem0, not_true_eq_false, and_false, ↓reduceIte]
                              exact hgotEq
                          · tactic =>
                              have hneNw : jBv.toNat + 1 ≠ nw := by
                                intro h; apply hc; apply BitVec.eq_of_toNat_eq
                                rw [hj1Bv, hnwBv]; exact h
                              simp only [hneNw, false_and, ↓reduceIte]
                              exact hgotEq
                  · tactic =>
                      have hjEq : jBv.toNat = nw := by
                        have : ¬ (jBv < (w + (31 : BitVec 64)) >>> (5 : Nat)) := hc
                        rw [BitVec.lt_def, hnwBv] at this; omega
                      refine hQ.val 1#64 (Or.inr rfl) fun _ => ⟨hnid, hwPos, fun assign => ?_⟩
                      have hmatch' := bvp_bitVec_of_cwords hp hnid hop hwEq hcwEq.symm hwPos
                        (target := target) (fun j hj => hjOk j (by omega)) assign
                      cases his with
                      | inl h0 => subst h0; simpa [target] using hmatch'
                      | inr h1 => subst h1; simpa [target] using hmatch'

theorem sc_bvp_check_const_special_wp (Γ : Env)
    (hGet : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec)
    (hC01 : Γ.Has "sc_bvp_check_const01" scBvpCheckConst01Spec) :
    ∀ xs m Q X, scBvpCheckConstSpecialSpec xs m Q X →
      Func.wp Γ sc_bvp_check_const_special_body xs m Q X := by
  rintro ⟨progPtr, nid, w, isIm, ⟨⟩⟩ mem Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, his, hm, hQ_raw⟩
  have hQ := HideQ.mk hQ_raw; clear hQ_raw
  unfold Func.wp sc_bvp_check_const_special_body
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  sym =>
    fsteps_nogrp
    · tactic =>
        rename_i hwNe
        have hwPos : 0 < w.toNat := bv64_pos_of_ne_zero hwNe
        have him0 : isIm = 0#64 := hc
        dsimp only
        refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hm fun z hz => ?_
        dsimp only
        sym =>
          fsteps_nogrp
          tactic =>
            have hzNe : z ≠ 0xFFFFFFFF#64 := by intro h; apply hc; simp [h]
            rcases hz with rfl | ⟨hnid, hop, hwEq, hzEq⟩
            · exact absurd rfl hzNe
            · dsimp only [Arg.val] at hnid hop hwEq hzEq
              refine wp_bvp_check_const01 hC01 rfl rfl rfl hp h60 (Or.inl rfl) hm
                fun rc hrc hok => ?_
              dsimp only
              sym =>
                fsteps_nogrp
                tactic =>
                  refine hQ.val rc hrc fun h1 => ?_
                  obtain ⟨_, _, hz0⟩ := hok h1
                  refine ⟨hnid, hwPos, fun assign => ?_⟩
                  simp only [him0, show (0#64 = 1#64) = False by decide, ↓reduceIte]
                  have hnot := (bvpEvalBv_un hp hnid hop hwEq hzEq.symm rfl
                    (by simpa using hz0 assign)).1 rfl
                  rwa [bv_allOnes_eq_not_zero] at hnot
    · tactic =>
        rename_i hwNe himNe
        have hwPos : 0 < w.toNat := bv64_pos_of_ne_zero hwNe
        have him1 : isIm = 1#64 := his.resolve_left himNe
        have hw1 : w = 1#64 := hc
        dsimp only
        refine wp_bvp_check_const01 hC01 rfl rfl rfl hp h60 (Or.inr rfl) hm
          fun rc hrc hok => ?_
        dsimp only
        sym =>
          fsteps_nogrp
          tactic =>
            refine hQ.val rc hrc fun h1 => ?_
            obtain ⟨hnid, _, h1v⟩ := hok h1
            refine ⟨hnid, hwPos, fun assign => ?_⟩
            subst hw1 him1
            simpa [show BitVec.intMin 1 = 1#1 from rfl] using h1v assign
    · tactic =>
        rename_i hwNe himNe
        have hwPos : 0 < w.toNat := bv64_pos_of_ne_zero hwNe
        have him1 : isIm = 1#64 := his.resolve_left himNe
        have hwGt1 : 1 < w.toNat := by
          have : w.toNat ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq h)
          omega
        dsimp only
        refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hm fun hi hhi => ?_
        dsimp only
        sym =>
          fsteps_nogrp
          tactic =>
            refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hm fun lo hlo => ?_
            dsimp only
            sym =>
              fsteps_nogrp
              tactic =>
                rename_i hhiNe
                have hloNe : lo ≠ 0xFFFFFFFF#64 := hc
                rcases hhi with rfl | ⟨hnid, hop, hwEq, hhiEq⟩
                · exact absurd rfl hhiNe
                · rcases hlo with rfl | ⟨_, _, _, hloEq⟩
                  · exact absurd rfl hloNe
                  · dsimp only [Arg.val] at hnid hop hwEq hhiEq hloEq
                    refine wp_bvp_check_const01 hC01 rfl rfl rfl hp h60 (Or.inr rfl) hm
                      fun rc1 hrc1 hok1 => ?_
                    dsimp only
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        have hrc1_1 : rc1 = 1#64 := hrc1.resolve_left hc
                        obtain ⟨_, _, hhi1⟩ := hok1 hrc1_1
                        dsimp only
                        refine wp_bvp_check_const01 hC01 rfl rfl rfl hp h60 (Or.inl rfl)
                          hm fun rc2 hrc2 hok2 => ?_
                        dsimp only
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            refine hQ.val rc2 hrc2 fun h2 => ?_
                            obtain ⟨_, _, hlo0⟩ := hok2 h2
                            refine ⟨hnid, hwPos, fun assign => ?_⟩
                            simp only [him1, ↓reduceIte]
                            have hwSub : (w - (1 : BitVec 64)).toNat = w.toNat - 1 := by
                              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; rfl
                            have hlo0' : BvpEvalBv nodes assign lo.toNat (w.toNat - 1)
                                0#(w.toNat - 1) := by
                              have h0 := hlo0 assign
                              dsimp only [Arg.val] at h0
                              simp only [show ((0 : BitVec 64) = 1#64) = False by decide,
                                ↓reduceIte]
                                at h0
                              rw [hwSub] at h0; exact h0
                            have happ := bvpEvalBv_append hp hnid hop hwEq hhiEq.symm hloEq.symm
                              (by omega : w.toNat = 1 + (w.toNat - 1))
                              (by simpa using hhi1 assign) hlo0'
                            rwa [bv_intMin_eq_append hwGt1] at happ

theorem sc_bvp_check_limbs_const_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hRd64 : Γ.Has "sc_rd64" scRd64Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hGet : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec) :
    ∀ xs m Q X, scBvpCheckLimbsConstSpec xs m Q X →
      Func.wp Γ sc_bvp_check_limbs_const_body xs m Q X := by
  rintro ⟨probPtr, litA0, litA1, progPtr, nid, w, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, progBytes, vars, cwords, nodes, prog, R,
     hprob, hwf, hlit, hp, h60, hm, hQ_raw⟩
  have hQ := HideQ.mk hQ_raw; clear hQ_raw
  unfold Func.wp sc_bvp_check_limbs_const_body
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨h32, htot, hnv, hnn, hnc⟩ := bvp_valid_bounds hp.valid
  have pv := ProbWireView.of_decode hprob
  have hmProb : (bytes probPtr probBytes ⋆ (bytes progPtr progBytes ⋆ R)) mem := by
    framecalc using hm
  have hmProg : (bytes progPtr progBytes ⋆ (bytes probPtr probBytes ⋆ R)) mem := by
    framecalc using hm
  sym =>
    fsteps_nogrp
    tactic =>
      have hwPos : 0 < w.toNat := bv64_pos_of_ne_zero (by intro h; apply hc; simp [h])
      dsimp only
      refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun cwOff hcw => ?_
      dsimp only
      sym =>
        fsteps_nogrp
        tactic =>
          have hcwNe : cwOff ≠ 0xFFFFFFFF#64 := by intro h; apply hc; simp [h]
          rcases hcw with rfl | ⟨hnid, hop, hwEq, hcwEq⟩
          · exact absurd rfl hcwNe
          · dsimp only [Arg.val] at hnid hop hwEq hcwEq
            have hw32 : w.toNat < 2 ^ 32 := by rw [← hwEq]; exact u32At_lt progBytes _
            have hfit := bvp_const_cwords_fit hp.valid hnid hop hwEq hcwEq.symm hwPos
            refine wp_rd32_imm hRd32 hmProg h60 (by simp; omega) ?_
            dsimp only
            refine wp_probSec_imm hProbSec hmProb pv.len_64 pv.len_lt ?_
            dsimp only
            have h8 : (8 : BitVec 64).toNat = 8 := rfl
            have hnvEq : (rd32Bv64 progBytes 8).toNat = u32At progBytes 2 := bvp_rd32_hdr 2
            rw [h8]
            have hlitSecLt := pv.lit_bound
            have hlitOffEq :
                (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout 4)).toNat =
                  prob.hdr.layout.litOff := by
              rw [pv.hdr_eq, BitVec.toNat_ofNat,
                show probSecOff prob.hdr.layout 4 = prob.hdr.layout.litOff from rfl]
              exact Nat.mod_eq_of_lt (by have := pv.len_lt; omega)
            let nw := (w.toNat + 31) / 32
            let target := decodeLimbsNat prob.lits litA0.toNat litA1.toNat
            have hnwBv : ((w + (31 : BitVec 64)) >>> (5 : Nat)).toNat = nw := by
              rw [BitVec.toNat_ushiftRight, BitVec.toNat_add,
                show (31 : BitVec 64).toNat = 31 from rfl, Nat.mod_eq_of_lt (by omega),
                Nat.shiftRight_eq_div_pow]
            have hremBv : (w &&& (31 : BitVec 64)).toNat = w.toNat % 32 := by
              rw [BitVec.toNat_and, show (31 : BitVec 64).toNat = 31 from rfl]
              exact Nat.and_two_pow_sub_one_eq_mod w.toNat 5
            sym =>
              fsteps_nogrp
              tactic =>
                refine wp_loop_inv (ts := [i64])
                  (fun (jBv, ()) ml => ml = mem ∧ jBv.toNat ≤ nw ∧
                    ∀ j < jBv.toNat,
                      let got := u32At progBytes (cwordsOff (u32At progBytes 2) + (cwOff.toNat + j))
                      let exp := (target / 2 ^ (32 * j)) % 2 ^ 32
                      if j + 1 = nw ∧ w.toNat % 32 ≠ 0 then
                        got % 2 ^ (w.toNat % 32) = exp % 2 ^ (w.toNat % 32)
                      else got = exp)
                  (fun (jBv, ()) _ => nw - jBv.toNat)
                  (by rintro Ji hJi; simp only [wp]; exact hJi (0#64, ()) mem
                        ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩) ?_
                rintro Ji ⟨jBv, ⟨⟩⟩ ml ⟨rfl, hjLe, hjOk⟩ ih
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hjLt : jBv.toNat < nw := by
                        have : jBv < (w + (31 : BitVec 64)) >>> (5 : Nat) := hc
                        rw [BitVec.lt_def, hnwBv] at this; exact this
                      have hlidxBv : (jBv >>> (1 : Nat)).toNat = jBv.toNat / 2 := by
                        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                      have hexp_word := decodeLimbsNat_word32 (lits := prob.lits)
                        (a0 := litA0.toNat) (a1 := litA1.toNat) (j := jBv.toNat)
                      have hcwOffEq : ((32 : BitVec 64) + rd32Bv64 progBytes 8 * (8 : BitVec 64) +
                          (cwOff + jBv) * (4 : BitVec 64)).toNat =
                          4 * (cwordsOff (u32At progBytes 2) + (cwOff.toNat + jBv.toNat)) := by
                        unfold cwordsOff
                        have h1 : (rd32Bv64 progBytes 8 * (8 : BitVec 64)).toNat =
                            u32At progBytes 2 * 8 := by
                          rw [BitVec.toNat_mul, hnvEq, show (8 : BitVec 64).toNat = 8 from rfl]
                          exact Nat.mod_eq_of_lt (by omega)
                        have h2 : ((32 : BitVec 64) +
                            rd32Bv64 progBytes 8 * (8 : BitVec 64)).toNat =
                            32 + u32At progBytes 2 * 8 := by
                          rw [BitVec.toNat_add, show (32 : BitVec 64).toNat = 32 from rfl, h1]
                          exact Nat.mod_eq_of_lt (by omega)
                        have h3 : (cwOff + jBv).toNat = cwOff.toNat + jBv.toNat := by
                          rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
                        have h4 : ((cwOff + jBv) * (4 : BitVec 64)).toNat =
                            (cwOff.toNat + jBv.toNat) * 4 := by
                          rw [BitVec.toNat_mul, h3, show (4 : BitVec 64).toNat = 4 from rfl]
                          exact Nat.mod_eq_of_lt (by omega)
                        rw [BitVec.toNat_add, h2, h4, Nat.mod_eq_of_lt (by omega)]; omega
                      have hremLt : (w &&& (31 : BitVec 64)).toNat < 32 := by rw [hremBv]; omega
                      have hj1Bv : (jBv + (1 : BitVec 64)).toNat = jBv.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]
                        exact Nat.mod_eq_of_lt (by omega)
                      refine wp_join_grp_mem (ts := [i64])
                        (fun (expBv, ()) => expBv.toNat =
                          (target / 2 ^ (32 * jBv.toNat)) % 2 ^ 32)
                        (fun ⟨expBv, ⟨⟩⟩ hexpN => ?_) (fun Je hJe => ?_)
                      · dsimp only
                        refine wp_rd32_at hRd32 hmProg h60 (by
                          change ((32 : BitVec 64) + rd32Bv64 progBytes 8 * (8 : BitVec 64) +
                            (cwOff + jBv) * (4 : BitVec 64)).toNat + 4 ≤ _
                          rw [hcwOffEq]; unfold cwordsOff; omega) ?_
                        dsimp only
                        have hgotEq : (rd32Bv64 progBytes ((32 : BitVec 64) +
                            rd32Bv64 progBytes 8 * (8 : BitVec 64) +
                            (cwOff + jBv) * (4 : BitVec 64)).toNat).toNat =
                            u32At progBytes (cwordsOff (u32At progBytes 2) +
                              (cwOff.toNat + jBv.toNat)) := by
                          rw [hcwOffEq, bvp_rd32_hdr]
                        refine wp_join_grp_mem (ts := [i64, i64])
                          (fun (exp2, got2, ()) =>
                            exp2.toNat =
                              (if jBv.toNat + 1 = nw ∧ w.toNat % 32 ≠ 0 then
                                ((target / 2 ^ (32 * jBv.toNat)) % 2 ^ 32) % 2 ^ (w.toNat % 32)
                               else (target / 2 ^ (32 * jBv.toNat)) % 2 ^ 32) ∧
                            got2.toNat =
                              (if jBv.toNat + 1 = nw ∧ w.toNat % 32 ≠ 0 then
                                u32At progBytes (cwordsOff (u32At progBytes 2) +
                                  (cwOff.toNat + jBv.toNat)) % 2 ^ (w.toNat % 32)
                               else u32At progBytes (cwordsOff (u32At progBytes 2) +
                                 (cwOff.toNat + jBv.toNat))))
                          (fun ⟨exp2, got2, ⟨⟩⟩ ⟨he2, hg2⟩ => ?_) (fun Jm hJm => ?_)
                        · sym =>
                            fsteps_nogrp
                            · tactic =>
                                rw [hj1Bv]; omega
                            · tactic =>
                                refine ⟨rfl, by rw [hj1Bv]; omega, fun j hj => ?_⟩
                                rw [hj1Bv] at hj
                                by_cases hje : j < jBv.toNat
                                · exact hjOk j hje
                                · have hEq : j = jBv.toNat := by omega
                                  subst hEq
                                  have heqN := congrArg BitVec.toNat hc
                                  rw [hg2, he2] at heqN
                                  by_cases htop : jBv.toNat + 1 = nw ∧ w.toNat % 32 ≠ 0
                                  · simp only [htop.1, htop.2, not_false_eq_true, and_self,
                                      ↓reduceIte] at heqN ⊢
                                    exact heqN
                                  · simp only [htop, ↓reduceIte] at heqN ⊢
                                    exact heqN
                        · sym =>
                            fsteps_nogrp
                            · tactic =>
                                rename_i heqNw
                                have heqNwN : jBv.toNat + 1 = nw := by
                                  have := congrArg BitVec.toNat heqNw
                                  rw [hj1Bv, hnwBv] at this; exact this
                                have hremNe : w.toNat % 32 ≠ 0 := by
                                  intro h; apply hc; apply BitVec.eq_of_toNat_eq
                                  rw [hremBv]; exact h
                                constructor
                                · have hm1 := bv64_mask_mod expBv (w &&& (31 : BitVec 64))
                                    (by rw [hremBv]; omega) hremLt
                                  simp only [heqNwN, hremNe, not_false_eq_true, and_self,
                                    ↓reduceIte]
                                  rw [hm1, hexpN, hremBv]
                                · have hm2 := bv64_mask_mod
                                    (rd32Bv64 progBytes ((32 : BitVec 64) +
                                      rd32Bv64 progBytes 8 * (8 : BitVec 64) +
                                      (cwOff + jBv) * (4 : BitVec 64)).toNat)
                                    (w &&& (31 : BitVec 64)) (by rw [hremBv]; omega) hremLt
                                  simp only [heqNwN, hremNe, not_false_eq_true, and_self,
                                    ↓reduceIte]
                                  change ((rd32Bv64 progBytes ((32 : BitVec 64) +
                                    rd32Bv64 progBytes 8 * (8 : BitVec 64) +
                                    (cwOff + jBv) * (4 : BitVec 64)).toNat) &&&
                                    ((1 : BitVec 64) <<< ((w &&& (31 : BitVec 64)).toNat % 64) -
                                      (1 : BitVec 64))).toNat = _
                                  rw [hm2, hgotEq, hremBv]
                            · tactic =>
                                rename_i _
                                have hrem0 : w.toNat % 32 = 0 := by
                                  have := congrArg BitVec.toNat hc; rw [hremBv] at this; exact this
                                simp only [hrem0, not_true_eq_false, and_false, ↓reduceIte]
                                exact ⟨hexpN, hgotEq⟩
                            · tactic =>
                                have hneNw : jBv.toNat + 1 ≠ nw := by
                                  intro h; apply hc; apply BitVec.eq_of_toNat_eq
                                  rw [hj1Bv, hnwBv]; exact h
                                simp only [hneNw, false_and, ↓reduceIte]
                                exact ⟨hexpN, hgotEq⟩
                      · sym =>
                          fsteps_nogrp
                          · tactic =>
                              have hlidxLt : jBv.toNat / 2 < litA1.toNat := by
                                have : jBv >>> (1 : Nat) < litA1 := hc
                                rw [BitVec.lt_def, hlidxBv] at this; exact this
                              have hidxLt : litA0.toNat + jBv.toNat / 2 < prob.lits.size := by omega
                              have h4 : (4 : BitVec 64).toNat = 4 := rfl
                              have hlimbOff : (BitVec.ofNat 64
                                  (probSecOff (probHdrFromBs probBytes).layout
                                    (4 : BitVec 64).toNat) +
                                  (litA0 + (jBv >>> (1 : Nat))) * (8 : BitVec 64)).toNat =
                                  prob.hdr.layout.litOff + 8 * (litA0.toNat + jBv.toNat / 2) := by
                                rw [h4]
                                have hadd1 : (litA0 + (jBv >>> (1 : Nat))).toNat =
                                    litA0.toNat + jBv.toNat / 2 := by
                                  rw [BitVec.toNat_add, hlidxBv]
                                  exact Nat.mod_eq_of_lt (by have := pv.len_lt; omega)
                                have hmul : ((litA0 + (jBv >>> (1 : Nat))) *
                                    (8 : BitVec 64)).toNat =
                                    (litA0.toNat + jBv.toNat / 2) * 8 := by
                                  rw [BitVec.toNat_mul, hadd1,
                                    show (8 : BitVec 64).toNat = 8 from rfl]
                                  exact Nat.mod_eq_of_lt (by have := pv.len_lt; omega)
                                rw [BitVec.toNat_add, hlitOffEq, hmul,
                                  Nat.mod_eq_of_lt (by have := pv.len_lt; omega)]; omega
                              refine wp_rd64_at hRd64 hmProb pv.len_lt (by
                                change (BitVec.ofNat 64
                                  (probSecOff (probHdrFromBs probBytes).layout
                                    (4 : BitVec 64).toNat) +
                                  (litA0 + (jBv >>> (1 : Nat))) * (8 : BitVec 64)).toNat + 8 ≤ _
                                rw [hlimbOff]; omega) ?_
                              dsimp only
                              have hlimbEq : (rd64Bv64 probBytes (BitVec.ofNat 64
                                  (probSecOff (probHdrFromBs probBytes).layout
                                    (4 : BitVec 64).toNat) +
                                  (litA0 + (jBv >>> (1 : Nat))) * (8 : BitVec 64)).toNat).toNat =
                                  (prob.lits.getD (litA0.toNat + jBv.toNat / 2) 0).toNat := by
                                rw [hlimbOff]
                                have hget := pv.lit_get _ hidxLt
                                rw [Array.getElem?_eq_getElem hidxLt] at hget
                                have hget' := Option.some.inj hget
                                simp only [rd64Bv64, Array.getD, hidxLt, ↓reduceDIte]
                                change (rd64Bs probBytes
                                  (prob.hdr.layout.litOff +
                                    8 * (litA0.toNat + jBv.toNat / 2))).toNat =
                                  (prob.lits[litA0.toNat + jBv.toNat / 2]).toNat
                                rw [hget']
                              have hpar : (jBv &&& (1 : BitVec 64)).toNat = jBv.toNat % 2 := by
                                rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl]
                                exact Nat.and_two_pow_sub_one_eq_mod jBv.toNat 1
                              refine wp_join_grp_mem (ts := [i64])
                                (fun (expBv, ()) => expBv.toNat =
                                  (target / 2 ^ (32 * jBv.toNat)) % 2 ^ 32)
                                (fun ⟨expBv, ⟨⟩⟩ h => hJe (expBv, ()) h) (fun Jp hJp => ?_)
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    have heven : jBv.toNat % 2 = 0 := by
                                      have := congrArg BitVec.toNat hc
                                      rw [hpar] at this; exact this
                                    rw [hexp_word]
                                    simp only [hlidxLt, ↓reduceIte, heven]
                                    rw [BitVec.toNat_and, show (0xFFFFFFFF : BitVec 64).toNat =
                                      2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hlimbEq]
                                · tactic =>
                                    have hodd : jBv.toNat % 2 ≠ 0 := by
                                      intro h; apply hc; apply BitVec.eq_of_toNat_eq
                                      rw [hpar]; exact h
                                    rw [hexp_word]
                                    simp only [hlidxLt, ↓reduceIte, hodd]
                                    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                                      hlimbEq]
                          · tactic =>
                              have hlidxGe : ¬ (jBv.toNat / 2 < litA1.toNat) := by
                                intro h; apply hc; rw [hlidxBv]; exact h
                              rw [hexp_word]; simp [hlidxGe]
                  · tactic =>
                      have hjEq : jBv.toNat = nw := by
                        have : ¬ (jBv < (w + (31 : BitVec 64)) >>> (5 : Nat)) := hc
                        rw [BitVec.lt_def, hnwBv] at this; omega
                      refine hQ.val 1#64 (Or.inr rfl) fun _ => ⟨hnid, hwPos, fun assign => ?_⟩
                      exact bvp_bitVec_of_cwords hp hnid hop hwEq hcwEq.symm hwPos
                        (target := target) (fun j hj => hjOk j (by omega)) assign

/-! ## 4. Negation, Extension & Zero-Test Checkers (`10..12`) -/

theorem sc_bvp_check_neg_wp (Γ : Env)
    (hGet : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec)
    (hUn : Γ.Has "sc_bvp_match_un" scBvpMatchUnSpec)
    (hC01 : Γ.Has "sc_bvp_check_const01" scBvpCheckConst01Spec) :
    ∀ xs m Q X, scBvpCheckNegSpec xs m Q X → Func.wp Γ sc_bvp_check_neg_body xs m Q X := by
  rintro ⟨progPtr, nid, w, x, ⟨⟩⟩ mem Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hm, hQ_raw⟩
  have hQ := HideQ.mk hQ_raw; clear hQ_raw
  unfold Func.wp sc_bvp_check_neg_body
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hm fun nx hnx => ?_
      dsimp only
      sym =>
        fsteps_nogrp
        tactic =>
          refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hm fun one hone => ?_
          dsimp only
          sym =>
            fsteps_nogrp
            tactic =>
              rename_i hnxNe
              have honeNe : one ≠ 0xFFFFFFFF#64 := hc
              rcases hnx with rfl | ⟨hnid, hop, hwEq, hnxEq⟩
              · exact absurd rfl hnxNe
              · rcases hone with rfl | ⟨_, _, _, honeEq⟩
                · exact absurd rfl honeNe
                · dsimp only [Arg.val] at hnid hop hwEq hnxEq honeEq
                  refine wp_bvp_match_un hUn rfl rfl rfl rfl hp.valid h60 hm fun rc1 hrc1 hok1 => ?_
                  dsimp only
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      have hrc1_1 : rc1 = 1#64 := hrc1.resolve_left hc
                      obtain ⟨hnxLt, hnxOp, hnxW, hnxA⟩ := hok1 hrc1_1
                      dsimp only [Arg.val] at hnxLt hnxOp hnxW hnxA
                      refine wp_bvp_check_const01 hC01 rfl rfl rfl hp h60 (Or.inr rfl) hm
                        fun rc2 hrc2 hok2 => ?_
                      dsimp only
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          refine hQ.val rc2 hrc2 fun h2 => ?_
                          obtain ⟨_, _, h1v⟩ := hok2 h2
                          refine ⟨hnid, fun assign vx hvx => ?_⟩
                          have hnot := (bvpEvalBv_un hp hnxLt hnxOp hnxW hnxA rfl hvx).1 rfl
                          have hadd := (bvpEvalBv_bin hp hnid hop hwEq hnxEq.symm honeEq.symm hnot
                            (by simpa using h1v assign)).2.2.2.1 rfl
                          rwa [bv_neg_eq_not_add_one] at hadd

theorem sc_bvp_check_ext_wp (Γ : Env)
    (hMR : Γ.Has "sc_bvp_match_r" scBvpMatchRSpec)
    (hBin : Γ.Has "sc_bvp_match_bin" scBvpMatchBinSpec)
    (hC01 : Γ.Has "sc_bvp_check_const01" scBvpCheckConst01Spec) :
    ∀ xs m Q X, scBvpCheckExtSpec xs m Q X → Func.wp Γ sc_bvp_check_ext_body xs m Q X := by
  rintro ⟨progPtr, nid, xw, x, kAndSgn, ⟨⟩⟩ mem Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hsum32, hm, hQ_raw⟩
  have hQ := HideQ.mk hQ_raw; clear hQ_raw
  unfold Func.wp sc_bvp_check_ext_body
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let k := kAndSgn.toNat / 2
  let sgn := kAndSgn.toNat % 2
  have hkBv : (kAndSgn >>> (1 : Nat)).toNat = k := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hsgnBv : (kAndSgn &&& (1 : BitVec 64)).toNat = sgn := by
    rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  sym =>
    fsteps_nogrp
    · tactic =>
        have hk0 : kAndSgn.toNat / 2 = 0 := by
          have : kAndSgn >>> (1 : Nat) = 0#64 := hc
          have := congrArg BitVec.toNat this; rw [hkBv] at this; exact this
        refine wp_ret_val_grp fun Jr hJr => ?_
        sym =>
          fsteps_nogrp
          tactic =>
            have heq : nid = x := hc
            refine hQ.val 1#64 (Or.inr rfl) fun _ assign vx hvx => ?_
            rw [heq, hk0, Nat.add_zero]
            split
            · simpa [BitVec.signExtend_eq] using hvx
            · simpa [BitVec.zeroExtend, BitVec.setWidth_eq] using hvx
    · tactic =>
        rename_i hkNe
        have hkPos : 0 < k := by
          have := bv64_pos_of_ne_zero hkNe; rwa [hkBv] at this
        have hxwPos : 0 < xw.toNat := bv64_pos_of_ne_zero hc
        have hsumBv : (xw + (kAndSgn >>> (1 : Nat))).toNat = xw.toNat + k := by
          simp only [BitVec.toNat_add, hkBv]; omega
        dsimp only
        refine wp_bvp_match_r hMR rfl rfl rfl rfl hp.valid h60 hm fun hi hhi => ?_
        dsimp only
        sym =>
          fsteps_nogrp
          · tactic =>
              rename_i hhiNe
              rcases hhi with rfl | ⟨hnid, hop, hwEq, hxEq, hhiEq⟩
              · exact absurd rfl hhiNe
              · dsimp only [Arg.val] at hnid hop hwEq hxEq hhiEq
                rw [hsumBv] at hwEq
                have hsgn0 : sgn = 0 := by
                  have := congrArg BitVec.toNat hc; rw [hsgnBv] at this; exact this
                refine wp_bvp_check_const01 hC01 rfl rfl rfl hp h60 (Or.inl rfl) hm
                  fun rc hrc hok => ?_
                dsimp only
                sym =>
                  fsteps_nogrp
                  tactic =>
                    refine hQ.val rc hrc fun h1 assign vx hvx => ?_
                    obtain ⟨_, _, h0v⟩ := hok h1
                    have h0v' : BvpEvalBv nodes assign hi.toNat k 0#k := by
                      have h0 := h0v assign
                      dsimp only [Arg.val] at h0
                      simp only [show ((0 : BitVec 64) = 1#64) = False by decide, ↓reduceIte] at h0
                      rw [hkBv] at h0; exact h0
                    have happ := bvpEvalBv_append hp hnid hop hwEq hhiEq.symm hxEq
                      (Nat.add_comm xw.toNat k) h0v' hvx
                    change BvpEvalBv nodes assign nid.toNat (xw.toNat + k)
                      (if sgn = 1 then BitVec.signExtend (xw.toNat + k) vx
                       else BitVec.zeroExtend (xw.toNat + k) vx)
                    simp only [show sgn ≠ 1 by omega, ↓reduceIte]
                    rwa [bv_zeroExtend_eq_append] at happ
          · tactic =>
              rename_i hhiNe
              rcases hhi with rfl | ⟨hnid, hop, hwEq, hxEq, hhiEq⟩
              · exact absurd rfl hhiNe
              · dsimp only [Arg.val] at hnid hop hwEq hxEq hhiEq
                rw [hsumBv] at hwEq
                have hsgn1 : sgn = 1 := by
                  have := bv64_pos_of_ne_zero hc; rw [hsgnBv] at this; omega
                have hrep1 : ∀ (v : BitVec 1),
                    ((Nat.one_mul 1).symm ▸ BitVec.replicate 1 v) = v := fun v => by
                  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]
                have hxw1 : ∀ (vx : BitVec 1), BitVec.extractLsb' 0 1 vx = vx := fun vx => by
                  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]
                refine wp_join_grp_mem (ts := [i64])
                  (fun (sb, ()) => ∀ (assign : BVExpr.Assignment) (vx : BitVec xw.toNat),
                    BvpEvalBv nodes assign sb.toNat 1 (BitVec.extractLsb' (xw.toNat - 1) 1 vx) →
                    BvpEvalBv nodes assign hi.toNat k
                      ((Nat.one_mul k).symm ▸ BitVec.replicate k
                        (BitVec.extractLsb' (xw.toNat - 1) 1 vx)))
                  (fun ⟨sb, ⟨⟩⟩ hsbV => ?_) (fun Js hJs => ?_)
                · sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hxw1Eq : xw.toNat = 1 := congrArg BitVec.toNat hc
                        refine wp_ret_val_grp fun Jr hJr => ?_
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            have hsbX : sb = x := hc
                            refine hQ.val 1#64 (Or.inr rfl) fun _ assign vx hvx => ?_
                            change BvpEvalBv nodes assign nid.toNat (xw.toNat + k)
                              (if sgn = 1 then BitVec.signExtend (xw.toNat + k) vx
                               else BitVec.zeroExtend (xw.toNat + k) vx)
                            simp only [hsgn1, ↓reduceIte]
                            have hvx1 : BvpEvalBv nodes assign sb.toNat 1
                                (BitVec.extractLsb' (xw.toNat - 1) 1 vx) := by
                              have hxw1_bv : xw = 1#64 := BitVec.eq_of_toNat_eq hxw1Eq
                              rw [hsbX]; subst hxw1_bv
                              rw [show (1#64).toNat - 1 = 0 from rfl]; simpa [hxw1] using hvx
                            have happ := bvpEvalBv_append hp hnid hop hwEq hhiEq.symm hxEq
                              (Nat.add_comm xw.toNat k) (hsbV assign vx hvx1) hvx
                            rwa [bv_signExtend_eq_append hxwPos hkPos] at happ
                    · tactic =>
                        have hsub : (xw - (1 : BitVec 64)).toNat = xw.toNat - 1 := by
                          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; rfl
                        refine wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hm
                          fun rc hrc hok => ?_
                        dsimp only
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            rcases hrc with rfl | rfl
                            · exact hret0
                            · obtain ⟨hsbLt, hsbOp, hsbW, hsbA, hsbB⟩ := hok rfl
                              dsimp only [Arg.val] at hsbLt hsbOp hsbW hsbA hsbB
                              rw [hsub] at hsbA
                              refine hQ.val 1#64 (Or.inr rfl) fun _ assign vx hvx => ?_
                              change BvpEvalBv nodes assign nid.toNat (xw.toNat + k)
                                (if sgn = 1 then BitVec.signExtend (xw.toNat + k) vx
                                 else BitVec.zeroExtend (xw.toNat + k) vx)
                              simp only [hsgn1, ↓reduceIte]
                              have hex := bvpEvalBv_extract hp hsbLt hsbOp hsbW hsbA hsbB hvx
                              have happ := bvpEvalBv_append hp hnid hop hwEq hhiEq.symm hxEq
                                (Nat.add_comm xw.toNat k) (hsbV assign vx hex) hvx
                              rwa [bv_signExtend_eq_append hxwPos hkPos] at happ
                · sym =>
                    fsteps_nogrp
                    · tactic =>
                        refine wp_bvp_match_r hMR rfl rfl rfl rfl hp.valid h60 hm fun sb hsb => ?_
                        dsimp only
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            have hsbNe : sb ≠ 0xFFFFFFFF#64 := hc
                            rcases hsb with rfl | ⟨hhiLt, hhiOp, hhiW, hhiB, hsbEq⟩
                            · exact absurd rfl hsbNe
                            · dsimp only [Arg.val] at hhiLt hhiOp hhiW hhiB hsbEq
                              rw [hkBv] at hhiW hhiB
                              intro assign vx hvx1
                              exact bvpEvalBv_replicate hp hhiLt hhiOp hhiW
                                hsbEq.symm hhiB (Nat.one_mul k).symm hvx1
                    · tactic =>
                        have hk1 : k = 1 := by
                          have : ¬ ((1 : BitVec 64) < kAndSgn >>> (1 : Nat)) := hc
                          rw [BitVec.lt_def, hkBv, show (1 : BitVec 64).toNat = 1 from rfl] at this
                          omega
                        intro assign vx hvx1
                        change BvpEvalBv nodes assign hi.toNat k _
                        generalize hkGen : k = k' at *
                        subst hk1
                        simpa [hrep1] using hvx1

theorem sc_bvp_check_is_zero_wp (Γ : Env)
    (hGet : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec)
    (hML : Γ.Has "sc_bvp_match_l" scBvpMatchLSpec)
    (hNeg : Γ.Has "sc_bvp_check_neg" scBvpCheckNegSpec) :
    ∀ xs m Q X, scBvpCheckIsZeroSpec xs m Q X → Func.wp Γ sc_bvp_check_is_zero_body xs m Q X := by
  rintro ⟨progPtr, nid, w, x, ⟨⟩⟩ mem Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hm, hQ_raw⟩
  have hQ := HideQ.mk hQ_raw; clear hQ_raw
  unfold Func.wp sc_bvp_check_is_zero_body
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  sym =>
    fsteps_nogrp
    tactic =>
      have hwPos : 0 < w.toNat := bv64_pos_of_ne_zero (by intro h; apply hc; simp [h])
      dsimp only
      refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hm fun nz hnz => ?_
      dsimp only
      sym =>
        fsteps_nogrp
        tactic =>
          have hnzNe : nz ≠ 0xFFFFFFFF#64 := hc
          rcases hnz with rfl | ⟨hnid, hop, hwEq, hnzEq⟩
          · exact absurd rfl hnzNe
          · dsimp only [Arg.val] at hnid hop hwEq hnzEq
            refine wp_join_grp_mem (ts := [i64])
              (fun (od, ()) => ∀ (assign : BVExpr.Assignment) (vx : BitVec w.toNat),
                BvpEvalBv nodes assign od.toNat w.toNat (vx ||| (-vx)) →
                BvpEvalBv nodes assign nz.toNat 1
                  (BitVec.extractLsb' (w.toNat - 1) 1 (vx ||| (-vx))))
              (fun ⟨od, ⟨⟩⟩ hodV => ?_) (fun Jo hJo => ?_)
            · sym =>
                fsteps_nogrp
                tactic =>
                  refine wp_bvp_match_l hML rfl rfl rfl rfl hp.valid h60 hm fun nx hnx => ?_
                  dsimp only
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      have hnxNe : nx ≠ 0xFFFFFFFF#64 := hc
                      rcases hnx with rfl | ⟨hodLt, hodOp, hodW, hodX, hnxEq⟩
                      · exact absurd rfl hnxNe
                      · dsimp only [Arg.val] at hodLt hodOp hodW hodX hnxEq
                        refine wp_bvp_check_neg hNeg rfl rfl rfl hp h60 hm fun rc hrc hok => ?_
                        dsimp only
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            refine hQ.val rc hrc fun h1 => ⟨hnid, hwPos, fun assign vx hvx => ?_⟩
                            have hnegV := (hok h1).2 assign vx hvx
                            have horV := (bvpEvalBv_bin hp hodLt hodOp hodW hodX hnxEq.symm
                              hvx hnegV).2.1 rfl
                            have hnzV := hodV assign vx horV
                            have hnotV := (bvpEvalBv_un hp hnid hop hwEq hnzEq.symm rfl hnzV).1 rfl
                            rwa [bv_is_zero_bv1 hwPos] at hnotV
            · sym =>
                fsteps_nogrp
                · tactic =>
                    have hwGt1 : 1 < w.toNat := by
                      have : (1 : BitVec 64) < w := hc; rw [BitVec.lt_def] at this; exact this
                    have hsub : (w - (1 : BitVec 64)).toNat = w.toNat - 1 := by
                      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; rfl
                    refine wp_bvp_match_l hML rfl rfl rfl rfl hp.valid h60 hm fun od hod => ?_
                    dsimp only
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        have hodNe : od ≠ 0xFFFFFFFF#64 := hc
                        rcases hod with rfl | ⟨hnzLt, hnzOp, hnzW, hnzA, hodEq⟩
                        · exact absurd rfl hodNe
                        · dsimp only [Arg.val] at hnzLt hnzOp hnzW hnzA hodEq
                          rw [hsub] at hnzA
                          intro assign vx horV
                          exact bvpEvalBv_extract hp hnzLt hnzOp hnzW hnzA hodEq.symm horV
                · tactic =>
                    have hw1 : w.toNat = 1 := by
                      have : ¬ ((1 : BitVec 64) < w) := hc
                      rw [BitVec.lt_def, show (1 : BitVec 64).toNat = 1 from rfl] at this; omega
                    have hw1_bv : w = 1#64 := BitVec.eq_of_toNat_eq hw1
                    intro assign vx horV
                    subst hw1_bv
                    have hex1 : BitVec.extractLsb' 0 1 (vx ||| (-vx)) = vx ||| (-vx) := by
                      apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]
                    rw [show (1#64).toNat - 1 = 0 from rfl]; rwa [hex1]

/-! ## 5. Pooled Fold & Int Projection Checkers (`13..14`) -/

theorem bv64_secOff_eq {probBytes : List UInt8} {prob : SundanceProb}
    (pv : ProbWireView probBytes prob) (idx : BitVec 64) (v : Nat)
    (heq : probSecOff prob.hdr.layout idx.toNat = v) (hle : v ≤ probBytes.length) :
    (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout idx.toNat)).toNat = v := by
  rw [pv.hdr_eq, heq, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := pv.len_lt; omega)

theorem bv64_add_mul_lt {a b c bound : Nat} (_ha : (a : Nat) < 2 ^ 60)
    (hb : b < 2 ^ 32) (hc : c ≤ 16) (h : a + c * b ≤ bound) (hbnd : bound < 2 ^ 60)
    (aBv bBv cBv : BitVec 64) (haE : aBv.toNat = a) (hbE : bBv.toNat = b) (hcE : cBv.toNat = c) :
    (aBv + bBv * cBv).toNat = a + c * b := by
  have hbc : b * c < 2 ^ 64 := by
    have : b * c ≤ 2 ^ 32 * 16 := Nat.mul_le_mul (by omega) hc
    omega
  have hmul : (bBv * cBv).toNat = b * c := by
    rw [BitVec.toNat_mul, hbE, hcE]; exact Nat.mod_eq_of_lt hbc
  have hcomm : b * c = c * b := Nat.mul_comm b c
  rw [BitVec.toNat_add, haE, hmul, hcomm, Nat.mod_eq_of_lt (by omega)]

theorem bv64_add_imm_lt {a d bound : Nat} (h : a + d ≤ bound) (hbnd : bound < 2 ^ 60)
    (aBv dBv : BitVec 64) (haE : aBv.toNat = a) (hdE : dBv.toNat = d) :
    (aBv + dBv).toNat = a + d := by
  rw [BitVec.toNat_add, haE, hdE, Nat.mod_eq_of_lt (by omega)]

theorem wp_probSec_var {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    {p idx : BitVec 64} {probBytes : List UInt8} {prob : SundanceProb}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (pv : ProbWireView probBytes prob) (hm : (bytes p probBytes ⋆ R) m)
    {v : Nat} (heq : probSecOff prob.hdr.layout idx.toNat = v) (hle : v ≤ probBytes.length)
    (hk : ∀ r : BitVec 64, r.toNat = v → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_prob_section_off"
      (Arg.var p, Arg.imm idx, ()) k) m :=
  wp_probSec_imm hSec hm pv.len_64 pv.len_lt (hk _ (bv64_secOff_eq pv idx v heq hle))

theorem wp_rd32_var {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {p off : BitVec 64} {aOff : Arg Val i64} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hOff : aOff.val = off)
    (hm : (bytes p bs ⋆ R) m) (h60 : bs.length < 2 ^ 60)
    {offN : Nat} (hoffE : off.toNat = offN) (hIn : offN + 4 ≤ bs.length)
    (hk : ∀ r : BitVec 64, r.toNat = (rd32Bs bs offN).toNat → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var p, aOff, ()) k) m := by
  simp only [wp, vals]; rw [hOff]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hRd32 (p, off, ()) m _ X ⟨bs, R, hm, by rw [hoffE]; exact hIn, h60, by
      rw [hoffE]; exact hk _ (rd32Bv64_toNat bs offN)⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_let_add_vi {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var a, Arg.imm b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_add_vv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var a, Arg.var b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_sub_vi {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (Arg.var a, Arg.imm b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_sub_vv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (Arg.var a, Arg.var b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_mul_vi {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var a, Arg.imm b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_zext32_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a : BitVec 32} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (BitVec.zeroExtend 64 a, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (Arg.imm a, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_cmp_ugt_imm_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : b.toNat < a.toNat → wp Γ Q X eT m)
    (hF : a.toNat ≤ b.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by bv_omega)
    · tactic => exact hF (by bv_omega)

theorem wp_let_cmp_eq_vv_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : a = b → wp Γ Q X eT m) (hF : a ≠ b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m :=
  wp_let_cmp_eq_split hT hF

theorem wp_let_ret_bool_eq {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64}
    (hT : a = b → Q (1#64, ()) m) (hF : a ≠ b → Q (0#64, ()) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun ⟨r, ⟨⟩⟩ => .ret (Arg.var r, ())) .nil)
      (fun ⟨Jr, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
          fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c)
            (.jump Jr (Arg.imm 1#64, ())) (.jump Jr (Arg.imm 0#64, ())))) m := by
  refine wp_ret_val_grp fun Jr hJr => ?_
  refine wp_let_cmp_eq_split (fun h => ?_) (fun h => ?_)
  · simp only [wp]; exact hJr 1#64 (hT h)
  · simp only [wp]; exact hJr 0#64 (hF h)

theorem wp_let_shr_vi {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a >>> (b.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (Arg.var a, Arg.imm b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_shl_vi {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a <<< (b.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i64) (Arg.var a, Arg.imm b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_and_vi {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a &&& b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (Arg.var a, Arg.imm b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_or_vv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a ||| b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or i64) (Arg.var a, Arg.var b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_or_vi {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a ||| b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or i64) (Arg.var a, Arg.imm b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_cmp_ne_imm_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : a ≠ b → wp Γ Q X eT m) (hF : a = b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by assumption)
    · tactic => exact hF (by assumption)

theorem wp_let_cmp_ult_imm_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : a.toNat < b.toNat → wp Γ Q X eT m) (hF : b.toNat ≤ a.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by bv_omega)
    · tactic => exact hF (by bv_omega)

theorem wp_let_cmp_uge_imm_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : b.toNat ≤ a.toNat → wp Γ Q X eT m) (hF : a.toNat < b.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by bv_omega)
    · tactic => exact hF (by bv_omega)

theorem wp_let_cmp_ugt_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hle : a.toNat ≤ b.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hle (by bv_omega)

theorem wp_let_cmp_eq_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hne : a ≠ b → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hne (by assumption)

theorem sc_bvp_check_fold_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hUn : Γ.Has "sc_bvp_match_un" scBvpMatchUnSpec)
    (hMR : Γ.Has "sc_bvp_match_r" scBvpMatchRSpec) :
    ∀ xs m Q X, scBvpCheckFoldSpec xs m Q X → Func.wp Γ sc_bvp_check_fold_body xs m Q X := by
  rintro ⟨probPtr, progPtr, tmapPtr, tid, bvpNid, wantOp, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, progBytes, tmapBytes, vars, cwords, nodes, prog, n, R,
     hprob, hwf, htyp, hp, h60, htid, hn, har, htmap, htmap60, hopMatch, hm, hQ_raw⟩
  have hQ := HideQ.mk hQ_raw; clear hQ_raw
  unfold Func.wp sc_bvp_check_fold_body
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have pv := ProbWireView.of_decode hprob
  have hmProb : (bytes probPtr probBytes ⋆ (bytes progPtr progBytes ⋆
      bytes tmapPtr tmapBytes ⋆ R)) mem := by framecalc using hm
  have hmProg : (bytes progPtr progBytes ⋆ (bytes probPtr probBytes ⋆
      bytes tmapPtr tmapBytes ⋆ R)) mem := by framecalc using hm
  have hmTmap : (bytes tmapPtr tmapBytes ⋆ (bytes probPtr probBytes ⋆
      bytes progPtr progBytes ⋆ R)) mem := by framecalc using hm
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid.toNat htid
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨hpLe, hpm⟩ := hbody
  have hsidLt : n.sortId.toNat < prob.sorts.size := (hwf.1.2 tid.toNat htid n hn).2.1
  have htid32 : tid.toNat < 2 ^ 32 := Nat.lt_trans htid pv.nNodes_lt
  obtain ⟨nd', hnd', ha0E, ha1E, _, _, hsidE⟩ := pv.node_get tid.toNat htid
  rw [hn, Option.some.injEq] at hnd'; subst hnd'
  obtain ⟨sr', hsr', hrkE, hraE⟩ := pv.sort_get n.sortId.toNat hsidLt
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  refine wp_probSec_var hProbSec pv hmProb (v := prob.hdr.layout.sortOff) rfl
    (by have := pv.sort_bound; omega) fun sortOff hSortOff => ?_
  dsimp only
  refine wp_probSec_var hProbSec pv hmProb (v := prob.hdr.layout.nodeOff) rfl
    (by have := pv.node_bound; omega) fun nodeOff hNodeOff => ?_
  dsimp only
  refine wp_probSec_var hProbSec pv hmProb (v := prob.hdr.layout.poolOff) rfl
    (by have := pv.pool_bound; omega) fun poolOff hPoolOff => ?_
  dsimp only
  have hrecOff : (nodeOff + tid * (16 : BitVec 64)).toNat =
      prob.hdr.layout.nodeOff + 16 * tid.toNat :=
    bv64_add_mul_lt (by have := pv.len_lt; have := pv.node_bound; omega) htid32 (by omega)
      (by have := pv.node_bound; omega) pv.len_lt _ _ _ hNodeOff rfl rfl
  refine wp_let_mul_vi (wp_let_add_vv ?_); dsimp only
  refine wp_rd32_var hRd32 rfl hmProb pv.len_lt hrecOff
    (by have := pv.node_bound; omega) fun po hpoE => ?_
  rw [← ha0E] at hpoE; dsimp only
  have hrec4 : (nodeOff + tid * (16 : BitVec 64) + (4 : BitVec 64)).toNat =
      prob.hdr.layout.nodeOff + 16 * tid.toNat + 4 :=
    bv64_add_imm_lt (by have := pv.node_bound; omega) pv.len_lt _ _ hrecOff rfl
  refine wp_let_add_vi ?_; dsimp only
  refine wp_rd32_var hRd32 rfl hmProb pv.len_lt hrec4
    (by have := pv.node_bound; omega) fun len hlenE => ?_
  rw [← ha1E] at hlenE; dsimp only
  have hrec12 : (nodeOff + tid * (16 : BitVec 64) + (12 : BitVec 64)).toNat =
      prob.hdr.layout.nodeOff + 16 * tid.toNat + 12 :=
    bv64_add_imm_lt (by have := pv.node_bound; omega) pv.len_lt _ _ hrecOff rfl
  refine wp_let_add_vi ?_; dsimp only
  refine wp_rd32_var hRd32 rfl hmProb pv.len_lt hrec12
    (by have := pv.node_bound; omega) fun sid hsidEq => ?_
  rw [← hsidE] at hsidEq; dsimp only
  have hsortRec : (sortOff + sid * (16 : BitVec 64)).toNat =
      prob.hdr.layout.sortOff + 16 * n.sortId.toNat :=
    bv64_add_mul_lt (by have := pv.len_lt; have := pv.sort_bound; omega)
      (UInt32.toNat_lt n.sortId) (by omega) (by have := pv.sort_bound; omega)
      pv.len_lt _ _ _ hSortOff hsidEq rfl
  have hsrkOff : (sortOff + sid * (16 : BitVec 64) + (4 : BitVec 64)).toNat =
      prob.hdr.layout.sortOff + 16 * n.sortId.toNat + 4 :=
    bv64_add_imm_lt (by have := pv.sort_bound; omega) pv.len_lt _ _ hsortRec rfl
  refine wp_let_mul_vi (wp_let_add_vv (wp_let_add_vi ?_)); dsimp only
  refine wp_rd32_var hRd32 rfl hmProb pv.len_lt hsrkOff
    (by have := pv.sort_bound; omega) fun rkind hrkEq => ?_
  rw [← hrkE] at hrkEq; dsimp only
  refine wp_let_cmp_eq_imm_split (fun hlen0_c => ?_) (fun hlenNe => ?_)
  · -- len == 0
    have hlen0 : n.a1.toNat = 0 := by
      have := congrArg BitVec.toNat hlen0_c; rw [hlenE] at this; exact this
    refine wp_let_zext32_imm (wp_let_cmp_eq_split (fun hwoC => ?_) (fun _ => ?_))
    · have hwo : wantOp.toNat = opGateAnd := by
        have := congrArg BitVec.toNat hwoC; simpa [opGateAnd] using this
      refine wp_let_zext32_imm ?_; dsimp only
      refine wp_bvp_match_un hUn rfl rfl rfl rfl hp.valid h60 hmProg fun rc hrc hok => ?_
      simp only [wp]
      refine hQ.val rc hrc fun h1 M ρ assign _ => ?_
      obtain ⟨hbLt, hbOp, hbW, hbA⟩ := hok h1
      dsimp only [Arg.val] at hbLt hbOp hbW hbA
      have hopAnd : n.op = NodeOp.and.toUInt16 := by
        rcases hopMatch with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        all_goals rw [hwo] at h; exact absurd h (by decide)
      exact bvpNodeMatches_pooled_zero hwf htyp hp htid htid32 hn har hlen0
        (Or.inl ⟨hwo, hopAnd, rfl⟩) hbLt hbOp hbW hbA M ρ assign
    · refine wp_join_grp_mem (ts := [])
        (fun () => wantOp.toNat = opGateOr ∨ wantOp.toNat = opGateXor)
        (fun ⟨⟩ hwoOx => ?_) (fun Jo hJo => ?_)
      · refine wp_let_zext32_imm ?_; dsimp only
        refine wp_bvp_match_un hUn rfl rfl rfl rfl hp.valid h60 hmProg fun rc hrc hok => ?_
        simp only [wp]
        refine hQ.val rc hrc fun h1 M ρ assign _ => ?_
        obtain ⟨hbLt, hbOp, hbW, hbA⟩ := hok h1
        dsimp only [Arg.val] at hbLt hbOp hbW hbA
        rcases hwoOx with hwo | hwo
        · have hopOr : n.op = NodeOp.or.toUInt16 := by
            rcases hopMatch with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
              ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · rw [hwo] at h; exact absurd h (by decide)
            · exact h
            all_goals rw [hwo] at h; exact absurd h (by decide)
          exact bvpNodeMatches_pooled_zero hwf htyp hp htid htid32 hn har hlen0
            (Or.inr (Or.inl ⟨hwo, hopOr, rfl⟩)) hbLt hbOp hbW hbA M ρ assign
        · have hopXor : n.op = NodeOp.xor.toUInt16 := by
            rcases hopMatch with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
              ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · rw [hwo] at h; exact absurd h (by decide)
            · rw [hwo] at h; exact absurd h (by decide)
            · exact h
            all_goals rw [hwo] at h; exact absurd h (by decide)
          exact bvpNodeMatches_pooled_zero hwf htyp hp htid htid32 hn har hlen0
            (Or.inr (Or.inr ⟨hwo, hopXor, rfl⟩)) hbLt hbOp hbW hbA M ρ assign
      · refine wp_let_zext32_imm (wp_let_cmp_eq_split (fun hOr => ?_) (fun _ => ?_))
        · simp only [wp]; exact hJo () (Or.inl (by
            have := congrArg BitVec.toNat hOr; simpa [opGateOr] using this))
        · refine wp_let_zext32_imm (wp_let_cmp_eq_split (fun hXor => ?_) (fun _ => ?_))
          · simp only [wp]; exact hJo () (Or.inr (by
              have := congrArg BitVec.toNat hXor; simpa [opGateXor] using this))
          · simp only [wp]; exact hret0
  · -- len ≠ 0
    have hlenPos : 0 < n.a1.toNat := by
      have := bv64_pos_of_ne_zero hlenNe; rwa [hlenE] at this
    refine wp_join_grp_mem (ts := [i64])
      (fun (curW0, ()) => curW0.toNat = if sr.kind = .bv then sr.a.toNat else 1)
      (fun ⟨curW0, ⟨⟩⟩ hcw0 => ?_) (fun Jw hJw => ?_)
    · refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (curWBv, curBv, kBv, ()) ml => ml = mem ∧
          1 ≤ kBv.toNat ∧ kBv.toNat ≤ n.a1.toNat ∧
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M) (assign : BVExpr.Assignment),
            ArtTmapValid prob M ρ assign nodes tmapBytes tid.toNat →
            BvpFoldSuffix prob M ρ assign nodes tid.toNat bvpNid.toNat
              wantOp.toNat curBv.toNat curWBv.toNat kBv.toNat)
        (fun (_, _, kBv, ()) _ => kBv.toNat)
        (by rintro Ji hJi; simp only [wp]
            exact hJi (curW0, bvpNid, len, ()) mem
              ⟨rfl, by rw [hlenE]; omega, by rw [hlenE]; exact Nat.le_refl _,
               fun M ρ assign _ => by
                 rw [hlenE]
                 exact bvpFoldSuffix_init hwf htyp htid htid32 hn har hsr
                   hlenPos hcw0 hopMatch M ρ assign nodes⟩) ?_
      rintro Ji ⟨curWBv, curBv, kBv, ⟨⟩⟩ ml ⟨rfl, hkGe, hkLe, hsuf⟩ ih
      refine wp_let_cmp_ugt_imm_split (fun hkGt1 => ?_) (fun hkLe1 => ?_)
      · -- k > 1
        dsimp only at hkGt1; rw [show (1 : BitVec 64).toNat = 1 from rfl] at hkGt1
        have hkSub : (kBv - (1 : BitVec 64)).toNat = kBv.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; rfl
        have hk'Lt : kBv.toNat - 1 < n.a1.toNat := by omega
        have hpoK : (po + (kBv - (1 : BitVec 64))).toNat = n.a0.toNat + (kBv.toNat - 1) :=
          bv64_add_imm_lt (by have := pv.pool_bound; omega) pv.len_lt _ _ hpoE hkSub
        have hpoolOffK : (poolOff + (po + (kBv - (1 : BitVec 64))) * (4 : BitVec 64)).toNat =
            prob.hdr.layout.poolOff + 4 * (n.a0.toNat + (kBv.toNat - 1)) :=
          bv64_add_mul_lt (by have := pv.len_lt; have := pv.pool_bound; omega)
            (by have hpsz : prob.pool.size < 2 ^ 32 := by
                  rw [← pv.nPool_eq]; exact UInt32.toNat_lt _
                omega)
            (by omega) (by have := pv.pool_bound; omega) pv.len_lt _ _ _ hPoolOff hpoK rfl
        refine wp_let_sub_vi (wp_let_add_vv (wp_let_mul_vi (wp_let_add_vv ?_))); dsimp only
        refine wp_rd32_var hRd32 rfl hmProb pv.len_lt hpoolOffK
          (by have := pv.pool_bound; omega) fun ck hckEq => ?_
        dsimp only
        have hckGet := pv.pool_get (n.a0.toNat + (kBv.toNat - 1)) (by omega)
        have hckLt : ck.toNat < tid.toNat := by
          rw [hckEq]; exact prob_child_lt_pooled hwf htid hn har hpLe hk'Lt hckGet
        have hckOff4 : (ck * (4 : BitVec 64)).toNat = 4 * ck.toNat := by
          rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        refine wp_let_mul_vi ?_; dsimp only
        refine wp_rd32_var hRd32 rfl hmTmap htmap60 hckOff4 (by omega) fun bk hbkEq => ?_
        dsimp only
        refine wp_let_cmp_eq_imm_ret0 hret0 fun hbkNeBv => ?_
        have hbkNe : rd32Bs tmapBytes (4 * ck.toNat) ≠ 0xFFFFFFFF := by
          intro h; apply hbkNeBv; apply BitVec.eq_of_toNat_eq; rw [hbkEq, h]; rfl
        refine wp_bvp_match_r hMR rfl rfl rfl rfl hp.valid h60 hmProg fun cur' hcur' => ?_
        dsimp only
        refine wp_let_cmp_eq_imm_ret0 hret0 fun hcur'Ne => ?_
        rcases hcur' with rfl | ⟨hcurLt, hcurOp, hcurW, hcurB, hcurA⟩
        · exact absurd rfl hcur'Ne
        · dsimp only [Arg.val] at hcurLt hcurOp hcurW hcurB hcurA
          rw [hbkEq] at hcurB
          refine wp_join_grp_mem (ts := [i64])
            (fun (cwNext, ()) =>
              (wantOp.toNat = opAppend →
                ∃ cn, prob.nodes[ck.toNat]? = some cn ∧
                ∃ csk, prob.sorts[cn.sortId.toNat]? = some csk ∧
                  csk.a.toNat < curWBv.toNat ∧ cwNext.toNat = curWBv.toNat - csk.a.toNat) ∧
              (wantOp.toNat ≠ opAppend → cwNext.toNat = curWBv.toNat))
            (fun ⟨cwNext, ⟨⟩⟩ ⟨hAppW, hOthW⟩ => ?_) (fun Jc hJc => ?_)
          · simp only [wp]
            have hdec : (kBv - (1 : BitVec 64)).toNat < kBv.toNat := by
              rw [hkSub]; exact Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one hkGt1) Nat.one_pos
            have hge1 : 1 ≤ (kBv - (1 : BitVec 64)).toNat := by
              rw [hkSub]; exact Nat.le_sub_of_add_le hkGt1
            have hle1 : (kBv - (1 : BitVec 64)).toNat ≤ n.a1.toNat := by
              rw [hkSub]; exact Nat.le_trans (Nat.sub_le _ _) hkLe
            refine ih (cwNext, cur', kBv - (1 : BitVec 64), ()) ml hdec ⟨rfl, hge1, hle1,
              fun M ρ assign ht => ?_⟩
            rw [hkSub]
            have hsuf1 := hsuf M ρ assign ht
            have hkEq' : kBv.toNat - 1 + 1 = kBv.toNat :=
              Nat.sub_add_cancel (Nat.le_of_lt hkGt1)
            rw [← hkEq'] at hsuf1
            have hckNat : (rd32Bs probBytes (prob.hdr.layout.poolOff +
                4 * (n.a0.toNat + (kBv.toNat - 1)))).toNat = ck.toNat := hckEq.symm
            exact bvpFoldSuffix_step hwf htyp hp htid hn har
              (Nat.sub_pos_of_lt hkGt1) hk'Lt hckGet
              (by rw [hckNat]; exact hbkNe) hcurLt hcurOp hcurW hcurA.symm
              (by rw [hckNat]; exact hcurB) (fun h => by rw [hckNat]; exact hAppW h)
              hOthW hopMatch ht hsuf1
          · refine wp_let_zext32_imm (wp_let_cmp_eq_split (fun hwoAppC => ?_) (fun hwoNeC => ?_))
            · have hwoApp : wantOp.toNat = opAppend := by
                have := congrArg BitVec.toNat hwoAppC; simpa [opAppend] using this
              have hckSz : ck.toNat < prob.nodes.size := by omega
              obtain ⟨cn, hcn, _, _, _, _, hcsidE⟩ := pv.node_get _ hckSz
              have hcsidLt : cn.sortId.toNat < prob.sorts.size := (hwf.1.2 _ hckSz cn hcn).2.1
              obtain ⟨csk, hcsk, _, hcwaE⟩ := pv.sort_get _ hcsidLt
              have hcnRec : (nodeOff + ck * (16 : BitVec 64)).toNat =
                  prob.hdr.layout.nodeOff + 16 * ck.toNat :=
                bv64_add_mul_lt (by have := pv.len_lt; have := pv.node_bound; omega) (by omega)
                  (by omega) (by have := pv.node_bound; omega) pv.len_lt _ _ _ hNodeOff rfl rfl
              have hcn12 : (nodeOff + ck * (16 : BitVec 64) + (12 : BitVec 64)).toNat =
                  prob.hdr.layout.nodeOff + 16 * ck.toNat + 12 :=
                bv64_add_imm_lt (by have := pv.node_bound; omega) pv.len_lt _ _ hcnRec rfl
              refine wp_let_mul_vi (wp_let_add_vv (wp_let_add_vi ?_)); dsimp only
              refine wp_rd32_var hRd32 rfl hmProb pv.len_lt hcn12
                (by have := pv.node_bound; omega) fun csid hcsidEq => ?_
              rw [← hcsidE] at hcsidEq; dsimp only
              have hcsRec : (sortOff + csid * (16 : BitVec 64)).toNat =
                  prob.hdr.layout.sortOff + 16 * cn.sortId.toNat :=
                bv64_add_mul_lt (by have := pv.len_lt; have := pv.sort_bound; omega)
                  (UInt32.toNat_lt cn.sortId) (by omega) (by have := pv.sort_bound; omega)
                  pv.len_lt _ _ _ hSortOff hcsidEq rfl
              have hcs8 : (sortOff + csid * (16 : BitVec 64) + (8 : BitVec 64)).toNat =
                  prob.hdr.layout.sortOff + 16 * cn.sortId.toNat + 8 :=
                bv64_add_imm_lt (by have := pv.sort_bound; omega) pv.len_lt _ _ hcsRec rfl
              refine wp_let_mul_vi (wp_let_add_vv (wp_let_add_vi ?_)); dsimp only
              refine wp_rd32_var hRd32 rfl hmProb pv.len_lt hcs8
                (by have := pv.sort_bound; omega) fun cw hcwEq' => ?_
              rw [← hcwaE] at hcwEq'; dsimp only
              refine wp_let_cmp_uge_ret0 hret0 fun hcwLt => ?_
              rw [hcwEq'] at hcwLt
              have hsub : (curWBv - cw).toNat = curWBv.toNat - csk.a.toNat := by
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hcwEq']; omega)), hcwEq']
              refine wp_let_sub_vv ?_; simp only [wp]
              exact hJc (curWBv - cw, ())
                ⟨fun _ => ⟨cn, hcn, csk, hcsk, hcwLt, hsub⟩, fun hne => absurd hwoApp hne⟩
            · have hneApp : wantOp.toNat ≠ opAppend := by
                intro h; apply hwoNeC; apply BitVec.eq_of_toNat_eq; simpa [opAppend] using h
              simp only [wp]
              exact hJc (curWBv, ()) ⟨fun h => absurd h hneApp, fun _ => rfl⟩
      · -- k ≤ 1 (exit)
        dsimp only at hkLe1; rw [show (1 : BitVec 64).toNat = 1 from rfl] at hkLe1
        have hk1 : kBv.toNat = 1 := by omega
        have hpool0 : (poolOff + po * (4 : BitVec 64)).toNat =
            prob.hdr.layout.poolOff + 4 * n.a0.toNat :=
          bv64_add_mul_lt (by have := pv.len_lt; have := pv.pool_bound; omega)
            (UInt32.toNat_lt n.a0) (by omega) (by have := pv.pool_bound; omega)
            pv.len_lt _ _ _ hPoolOff hpoE rfl
        refine wp_let_mul_vi (wp_let_add_vv ?_); dsimp only
        refine wp_rd32_var hRd32 rfl hmProb pv.len_lt hpool0
          (by have := pv.pool_bound; omega) fun c0 hc0Eq => ?_
        dsimp only
        have hc0Get := pv.pool_get n.a0.toNat (by omega)
        have hc0Lt : c0.toNat < tid.toNat := by
          rw [hc0Eq]; exact prob_child_lt_pooled (k := 0) hwf htid hn har hpLe hlenPos
            (by simpa using hc0Get)
        have hc0Off4 : (c0 * (4 : BitVec 64)).toNat = 4 * c0.toNat := by
          rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        refine wp_let_mul_vi ?_; dsimp only
        refine wp_rd32_var hRd32 rfl hmTmap htmap60 hc0Off4 (by omega) fun b0 hb0Eq => ?_
        dsimp only
        refine wp_let_cmp_eq_imm_ret0 hret0 fun hb0NeBv => ?_
        have hb0Ne : rd32Bs tmapBytes (4 * c0.toNat) ≠ 0xFFFFFFFF := by
          intro h; apply hb0NeBv; apply BitVec.eq_of_toNat_eq; rw [hb0Eq, h]; rfl
        refine wp_let_ret_bool_eq (fun hcurB0C => ?_) (fun _ => hret0)
        have hcurB0 : curBv.toNat = (rd32Bs tmapBytes (4 * c0.toNat)).toNat := by
          have := congrArg BitVec.toNat hcurB0C; rwa [hb0Eq] at this
        refine hQ.val 1#64 (Or.inr rfl) fun _ M ρ assign ht => ?_
        have hsuf1 := hsuf M ρ assign ht
        rw [hk1, hcurB0, hc0Eq] at hsuf1
        exact bvpFoldSuffix_finish hwf htyp htid hn har hlenPos hc0Get
          (by rw [← hc0Eq]; exact hb0Ne) hopMatch ht hsuf1
    · refine wp_let_cmp_eq_imm_split (fun hbvC => ?_) (fun hnotBvC => ?_)
      · have hbv : sr.kind = .bv := by
          have h1 := congrArg BitVec.toNat hbvC; rw [hrkEq] at h1
          cases hsk : sr.kind <;> simp [hsk, SortKind.toUInt32] at h1 <;> rfl
        have hsr8 : (sortOff + sid * (16 : BitVec 64) + (8 : BitVec 64)).toNat =
            prob.hdr.layout.sortOff + 16 * n.sortId.toNat + 8 :=
          bv64_add_imm_lt (by have := pv.sort_bound; omega) pv.len_lt _ _ hsortRec rfl
        refine wp_let_mul_vi (wp_let_add_vv (wp_let_add_vi ?_)); dsimp only
        refine wp_rd32_var hRd32 rfl hmProb pv.len_lt hsr8
          (by have := pv.sort_bound; omega) fun w0 hw0Eq => ?_
        rw [← hraE] at hw0Eq; simp only [wp]
        exact hJw (w0, ()) (by simp only [hbv, ↓reduceIte]; exact hw0Eq)
      · have hnotBv : sr.kind ≠ .bv := by
          intro h; apply hnotBvC; apply BitVec.eq_of_toNat_eq; rw [hrkEq, h]; rfl
        simp only [wp]
        exact hJw (1#64, ()) (by simp only [hnotBv, ↓reduceIte]; rfl)

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
