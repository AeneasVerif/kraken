/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Art3
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges1
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Art1

/-!
# Shared `StepOp.subArt` (`0x0088`) WP Proofs Part 4 (`Cpc.CheckCore.Proofs.Sub.Art4`)

FrameCalc WP soundness proofs (`set_option framecalc.check true`, `<= std3`) for C0 functions
`23..28` in `Cpc.CheckCore.Src.SubArt`:
- `cpc_bvp_check_sdiv_branch` (`23`)
- `cpc_bvp_check_smod_branch` (`24`)
- `cpc_bvp_check_signed_div_conj` (`25`)
- `cpc_bvp_extract_def_z` (`26`)
- `cpc_bvp_check_def_conj` (`27`)
- `cpc_bvp_justify_conj` (`28`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.SubArt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

/-! ## 1. Signed Division, Tail Slicing, Premise, & WP Combinators (`<= std3`) -/
private abbrev BvpHead (bs : List UInt8) (n o w : Nat) : Prop :=
  n < u32At bs 3 ∧ bvpNodeField bs n 0 = o ∧ bvpNodeField bs n 1 = w

section WpCombinators
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {progPtr : BitVec 64}
  {progBytes : List UInt8} {R : Mem 64 → Prop} {vars : BinTree VarEntry} {cwords : BinTree Nat}
  {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
private theorem wp_let_tail1 {α : Type} {f : α → Expr Val Cont [i64]} {a : α}
    (h : ∀ k1, a = k1 → wp Γ Q X (f k1) m) : wp Γ Q X (f a) m := h a rfl
private theorem wp_let_tail2 {α β : Type} {f : α → β → Expr Val Cont [i64]} {a : α} {b : β}
    (h : ∀ k1 k2, a = k1 → b = k2 → wp Γ Q X (f k1 k2) m) : wp Γ Q X (f a b) m := h a b rfl rfl
private theorem wp_let_tail3 {α β γ : Type} {f : α → β → γ → Expr Val Cont [i64]}
    {a : α} {b : β} {c : γ} (h : ∀ k1 k2 k3, a = k1 → b = k2 → c = k3 →
      wp Γ Q X (f k1 k2 k3) m) : wp Γ Q X (f a b c) m := h a b c rfl rfl rfl
private theorem wp_let_tail6 {α β γ δ ε ζ : Type}
    {f : α → β → γ → δ → ε → ζ → Expr Val Cont [i64]} {a : α} {b : β} {c : γ} {d : δ} {e : ε}
    {z : ζ} (h : ∀ k1 k2 k3 k4 k5 k6, a = k1 → b = k2 → c = k3 → d = k4 → e = k5 → z = k6 →
      wp Γ Q X (f k1 k2 k3 k4 k5 k6) m) : wp Γ Q X (f a b c d e z) m :=
  h a b c d e z rfl rfl rfl rfl rfl rfl
private theorem wp_jnz_ne_ret {n : Nat} {a b : BitVec n} {v : Arg Val i64} {k : Expr Val Cont [i64]}
    (hret : Q (v.val, ()) m) (hk : a ≠ b → wp Γ Q X k m) :
    wp Γ Q X (.jnz (.var ((a == b : Val Ty.bool), ()).fst) (.ret (v, ())) k) m :=
  wp_jnz_split' (fun _ => hret) fun h => hk (jnz_ne h)
private theorem wp_jnz_eq_ret {n : Nat} {a b : BitVec n} {v : Arg Val i64} {k : Expr Val Cont [i64]}
    (hret : Q (v.val, ()) m) (hk : a = b → wp Γ Q X k m) :
    wp Γ Q X (.jnz (.var ((a != b : Val Ty.bool), ()).fst) (.ret (v, ())) k) m :=
  wp_jnz_split' (fun _ => hret) fun h => hk (jnz_eq h)
private theorem wp_jnz_lt_ret {n : Nat} {a b : BitVec n} {v : Arg Val i64} {k : Expr Val Cont [i64]}
    (hret : Q (v.val, ()) m) (hk : a.toNat < b.toNat → wp Γ Q X k m) :
    wp Γ Q X (.jnz (.var ((b.ule a : Val Ty.bool), ()).fst) (.ret (v, ())) k) m :=
  wp_jnz_split' (fun _ => hret) fun h => hk (jnz_lt_of_ule_f h)
private theorem wp_jnz_rc1_ret {r : BitVec 64} {P : Prop} {v : Arg Val i64}
    {k : Expr Val Cont [i64]} (hret : Q (v.val, ()) m) (hr : r = 0#64 ∨ r = 1#64)
    (hok : r = 1#64 → P) (hk : P → wp Γ Q X k m) :
    wp Γ Q X (.jnz (.var ((r == 0#64 : Val Ty.bool), ()).fst) (.ret (v, ())) k) m :=
  wp_jnz_ne_ret hret fun hne => hk (hok (hr.resolve_left hne))
private theorem wp_bvp_get (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hv : ValidBVP1 progBytes) (h60 : progBytes.length < 2 ^ 60)
    (hfit : progPtr.toNat + progBytes.length < 2 ^ 64) (hm : (bytes progPtr progBytes ⋆ R) m)
    {aP aN aO aW aF : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (haP : aP.val = progPtr) (hfld : aF.val.toNat < 3)
    (hk : ∀ r, ((r = 0xFFFFFFFF#64 ∧ ¬ BvpHead progBytes aN.val.toNat aO.val.toNat aW.val.toNat) ∨
      (BvpHead progBytes aN.val.toNat aO.val.toNat aW.val.toNat ∧
        r.toNat = bvpNodeField progBytes aN.val.toNat (2 + aF.val.toNat))) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) "cpc_bvp_get_arg"
      (aP, aN, aO, aW, aF, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haP]
  exact hGet _ m _ X ⟨progBytes, R, hv, h60, hfit, hfld, hm, fun r hr => hk r (by
    rcases hr with h | ⟨h1, h2, h3, h4⟩; exact Or.inl h; exact Or.inr ⟨⟨h1, h2, h3⟩, h4⟩)⟩
private theorem wp_bvp_ml (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec)
    (hv : ValidBVP1 progBytes) (h60 : progBytes.length < 2 ^ 60)
    (hfit : progPtr.toNat + progBytes.length < 2 ^ 64) (hm : (bytes progPtr progBytes ⋆ R) m)
    {aP aN aO aW aA : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (w : Nat) (haP : aP.val = progPtr) (haW : aW.val.toNat = w)
    (hk : ∀ r, (r = 0xFFFFFFFF#64 ∨ (BvpHead progBytes aN.val.toNat aO.val.toNat w ∧
        bvpNodeField progBytes aN.val.toNat 2 = aA.val.toNat ∧
        r.toNat = bvpNodeField progBytes aN.val.toNat 3)) → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) "cpc_bvp_match_l"
      (aP, aN, aO, aW, aA, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haP]
  exact hML _ m _ X ⟨progBytes, R, hv, h60, hfit, hm, fun r hr => hk r (by
    rcases haW ▸ hr with rfl | ⟨h1, h2, h3, h4, h5⟩
    exact Or.inl rfl; exact Or.inr ⟨⟨h1, h2, h3⟩, h4, h5⟩)⟩
private theorem wp_bvp_mb (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hv : ValidBVP1 progBytes) (h60 : progBytes.length < 2 ^ 60)
    (hfit : progPtr.toNat + progBytes.length < 2 ^ 64) (hm : (bytes progPtr progBytes ⋆ R) m)
    {aP aN aO aW aA aB : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (w : Nat) (haP : aP.val = progPtr) (haW : aW.val.toNat = w)
    (hk : ∀ rc, (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 →
      BvpHead progBytes aN.val.toNat aO.val.toNat w ∧
      bvpNodeField progBytes aN.val.toNat 2 = aA.val.toNat ∧
      bvpNodeField progBytes aN.val.toNat 3 = aB.val.toNat) → wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) "cpc_bvp_match_bin"
      (aP, aN, aO, aW, aA, aB, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haP]
  exact hMB _ m _ X ⟨progBytes, R, hv, h60, hfit, hm, fun rc hrc h => hk rc hrc fun h1 =>
    let ⟨a, b, c, d, e⟩ := haW ▸ h h1; ⟨⟨a, b, c⟩, d, e⟩⟩
private theorem wp_bvp_mb_ok (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hv : ValidBVP1 progBytes) (h60 : progBytes.length < 2 ^ 60)
    (hfit : progPtr.toNat + progBytes.length < 2 ^ 64) (hm : (bytes progPtr progBytes ⋆ R) m)
    (hret0 : Q (0#64, ()) m) {aP aN aO aW aA aB : Arg Val i64} {k : Expr Val Cont [i64]}
    (w : Nat) (haP : aP.val = progPtr) (haW : aW.val.toNat = w)
    (hk : aN.val.toNat < u32At progBytes 3 → bvpNodeField progBytes aN.val.toNat 0 = aO.val.toNat →
      bvpNodeField progBytes aN.val.toNat 1 = w →
      bvpNodeField progBytes aN.val.toNat 2 = aA.val.toNat →
      bvpNodeField progBytes aN.val.toNat 3 = aB.val.toNat → wp Γ Q X k m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "cpc_bvp_match_bin"
      (aP, aN, aO, aW, aA, aB, ()) fun r =>
      .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool rfl, args := (.var r.fst, .imm 0, ()) }
        fun c => .jnz (.var c.fst) (.ret (.imm 0, ())) k) m :=
  wp_bvp_mb hMB hv h60 hfit hm w haP haW fun rc hrc hok => by
    c0s; exact wp_jnz_rc1_ret hret0 hrc hok fun h => hk h.1.1 h.1.2.1 h.1.2.2 h.2.1 h.2.2
private theorem wp_bvp_neg_ok (hNeg : Γ.Has "cpc_bvp_check_neg" cpcBvpCheckNegSpec)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (h60 : progBytes.length < 2 ^ 60)
    (hfit : progPtr.toNat + progBytes.length < 2 ^ 64) (hm : (bytes progPtr progBytes ⋆ R) m)
    (hret0 : Q (0#64, ()) m) {aP aN aW aX : Arg Val i64} {k : Expr Val Cont [i64]}
    (w : Nat) (haP : aP.val = progPtr) (haW : aW.val.toNat = w)
    (hk : aN.val.toNat < u32At progBytes 3 → (∀ assign (vx : BitVec w),
        BvpEvalBv nodes assign aX.val.toNat w vx → BvpEvalBv nodes assign aN.val.toNat w (-vx)) →
      wp Γ Q X k m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "cpc_bvp_check_neg"
      (aP, aN, aW, aX, ()) fun r =>
      .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool rfl, args := (.var r.fst, .imm 0, ()) }
        fun c => .jnz (.var c.fst) (.ret (.imm 0, ())) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haP]
  exact hNeg _ m _ X ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm,
    fun rc hrc hok => by c0s; exact wp_jnz_rc1_ret hret0 hrc (haW ▸ hok) fun h => hk h.1 h.2.2⟩
private theorem wp_tmap_pair_ne {tmapPtr : BitVec 64} {tmapBs : List UInt8} {nTmap : Nat}
    {Rt : Mem 64 → Prop} {x0 x1 : UInt32} {v0 v1 : Val i32} {aPtr0 aPtr1 : Arg Val i64}
    {k : Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec) (hlen : tmapBs.length = 4 * nTmap)
    (hfit : tmapPtr.toNat + tmapBs.length < 2 ^ 64) (hm : (bytes tmapPtr tmapBs ⋆ Rt) m)
    (hret0 : Q (0#64, ()) m) (haP0 : aPtr0.val = tmapPtr) (haP1 : aPtr1.val = tmapPtr)
    (hv0 : v0.toNat = x0.toNat) (hv1 : v1.toNat = x1.toNat)
    (hx0 : x0.toNat < nTmap) (hx1 : x1.toNat < nTmap)
    (hk : (auxRd32 tmapBs (4 * x0.toNat)).toNat ≠ 0xFFFFFFFF →
      (auxRd32 tmapBs (4 * x1.toNat)).toNat ≠ 0xFFFFFFFF →
      wp Γ Q X (k (auxRd32 tmapBs (4 * x0.toNat), ()) (auxRd32 tmapBs (4 * x1.toNat), ())) m) :
    wp Γ Q X
      (.let_ { sig := [i32], code := .zext 32 64, args := (.var v0, ()) } fun u0 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var u0.fst, .imm 4, ()) } fun o0 =>
       .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32" (aPtr0, .var o0.fst, ()) fun r0 =>
       .let_ { sig := [i32], code := .zext 32 64, args := (.imm 0xFFFFFFFF, ()) } fun n0 =>
       .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool rfl,
               args := (.var r0.fst, .var n0.fst, ()) } fun c0 =>
       .jnz (.var c0.fst) (.ret (.imm 0, ()))
      (.let_ { sig := [i32], code := .zext 32 64, args := (.var v1, ()) } fun u1 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var u1.fst, .imm 4, ()) } fun o1 =>
       .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32" (aPtr1, .var o1.fst, ()) fun r1 =>
       .let_ { sig := [i32], code := .zext 32 64, args := (.imm 0xFFFFFFFF, ()) } fun n1 =>
       .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool rfl,
               args := (.var r1.fst, .var n1.fst, ()) } fun c1 =>
       .jnz (.var c1.fst) (.ret (.imm 0, ())) (k r0 r1))) m := by
  c0s; refine wp_tmap_elem hAux32 hlen hfit hm haP0 rfl hv0 hx0 ?_; c0s
  refine wp_jnz_ne_ret hret0 fun h0 => ?_; c0s
  refine wp_tmap_elem hAux32 hlen hfit hm haP1 rfl hv1 hx1 ?_; c0s
  refine wp_jnz_ne_ret hret0 fun h1 => ?_
  exact hk (fun h => h0 (BitVec.eq_of_toNat_eq h)) (fun h => h1 (BitVec.eq_of_toNat_eq h))
end WpCombinators
local fc_recipe! bGet (x h) :=
  "c0s; refine wp_bvp_get hGet hp.valid h60 hfit hm rfl (by decide) fun $x $h => ?_"
local fc_recipe! bGet_ (x) :=
  "c0s; refine wp_bvp_get hGet hp.valid h60 hfit hm rfl (by decide) fun $x _ => ?_"
local fc_recipe! bMl (w x h) :=
  "c0s; refine wp_bvp_ml hML hp.valid h60 hfit hm $w rfl rfl fun $x $h => ?_"
local fc_recipe! bMl_ (w x) :=
  "c0s; refine wp_bvp_ml hML hp.valid h60 hfit hm $w rfl rfl fun $x _ => ?_"
local fc_recipe! bMbOk (w a b c d e) :=
  "c0s; refine wp_bvp_mb_ok hMB hp.valid h60 hfit hm hret0 $w rfl rfl fun $a $b $c $d $e => ?_"
local fc_recipe! bNegOk (w a b) :=
  "c0s; refine wp_bvp_neg_ok hNeg hp h60 hfit hm hret0 $w rfl rfl fun $a $b => ?_"
local fc_recipe! bNegOk_ (w b) :=
  "c0s; refine wp_bvp_neg_ok hNeg hp h60 hfit hm hret0 $w rfl rfl fun _ $b => ?_"
local fc_recipe! bSdivOk (pos hOk) := "
  c0call hSdiv; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, $pos, hm,
    fun r hr ho => ?_⟩; c0s
  refine wp_jnz_rc1_ret hret0 hr ho fun h => ?_; have $hOk := h.2"
local fc_recipe! eGet (x) :=
  "c0s; refine wp_bvp_get hGet hv h60 hfit hm rfl (by decide) fun $x _ => ?_"
local fc_recipe! dPair := "
  refine wp_tmap_pair_ne hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap hret0 rfl rfl
    (UInt32.toNat_toBitVec nr.a0) (UInt32.toNat_toBitVec nr.a1)
    (Nat.lt_trans ha0Lt htidT) (Nat.lt_trans ha1Lt htidT) fun hbxNe hbyNe => ?_"
private theorem u32_add_u64_toNat {a : UInt32} {b : Val i64} (hb : b.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 a.toBitVec + b).toNat = a.toNat + b.toNat := by
  have ha : (BitVec.setWidth 64 a.toBitVec).toNat = a.toNat := by
    rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]
  rw [bv64_add_toNat (by rw [ha]; exact Nat.lt_trans (Nat.add_lt_add a.toNat_lt hb) (by decide)),
    ha]
private theorem bvp_eq_rhs_ne {bs : List UInt8} {nid rhs : Nat} (hv : ValidBVP1 bs)
    (hL : nid < u32At bs 3) (hO : bvpNodeField bs nid 0 = opEq)
    (hB : bvpNodeField bs nid 3 = rhs) : rhs ≠ 0xFFFFFFFF :=
  child_ne_none_of_lt hL (hB ▸ ((bvp_child_lt_nid hv hL).2.2.2.2.2.1
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl hO))))))))))))).2)
private theorem bvp_get_ite3 {bs : List UInt8} {br o w c0 c1 c2 : Val i64}
    (hc0 : (c0 = 0xFFFFFFFF#64 ∧ ¬ BvpHead bs br.toNat o.toNat w.toNat) ∨
      (BvpHead bs br.toNat o.toNat w.toNat ∧ c0.toNat = bvpNodeField bs br.toNat 2))
    (hc1 : (c1 = 0xFFFFFFFF#64 ∧ ¬ BvpHead bs br.toNat o.toNat w.toNat) ∨
      (BvpHead bs br.toNat o.toNat w.toNat ∧ c1.toNat = bvpNodeField bs br.toNat 3))
    (hc2 : (c2 = 0xFFFFFFFF#64 ∧ ¬ BvpHead bs br.toNat o.toNat w.toNat) ∨
      (BvpHead bs br.toNat o.toNat w.toNat ∧ c2.toNat = bvpNodeField bs br.toNat 4))
    (hL0 : c0.toNat < u32At bs 3) :
    BvpHead bs br.toNat o.toNat w.toNat ∧ c0.toNat = bvpNodeField bs br.toNat 2 ∧
    c1.toNat = bvpNodeField bs br.toNat 3 ∧ c2.toNat = bvpNodeField bs br.toNat 4 := by
  rcases hc0 with ⟨rfl, _⟩ | ⟨hH, hA⟩; · exact absurd hL0 bvp_none_lt_absurd
  rcases hc1 with ⟨_, hN⟩ | ⟨_, hB⟩; · exact absurd hH hN
  rcases hc2 with ⟨_, hN⟩ | ⟨_, hC⟩; · exact absurd hH hN
  exact ⟨hH, hA, hB, hC⟩
private theorem bvp_ite_eq_branch {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} (hp : ParsedBVP1 bs vars cwords nodes prog)
    {br cond bt bf : Val i64} {cL tL fL w : Nat} {vc0 vt0 vf0 vc vt vf : BitVec w}
    {assign : BVExpr.Assignment} {P : Prop}
    (hH : BvpHead bs br.toNat opIte 1) (hIA : cond.toNat = bvpNodeField bs br.toNat 2)
    (hIB : bt.toNat = bvpNodeField bs br.toNat 3) (hIC : bf.toNat = bvpNodeField bs br.toNat 4)
    (hC : BvpHead bs cond.toNat opEq 1 ∧ bvpNodeField bs cond.toNat 2 = cL)
    (hT : BvpHead bs bt.toNat opEq 1 ∧ bvpNodeField bs bt.toNat 2 = tL)
    (hF : BvpHead bs bf.toNat opEq 1 ∧ bvpNodeField bs bf.toNat 2 = fL)
    (hcL : BvpEvalBv nodes assign cL w vc)
    (hcR : BvpEvalBv nodes assign (bvpNodeField bs cond.toNat 3) w vc0)
    (htL : BvpEvalBv nodes assign tL w vt)
    (htR : BvpEvalBv nodes assign (bvpNodeField bs bt.toNat 3) w vt0)
    (hfL : BvpEvalBv nodes assign fL w vf)
    (hfR : BvpEvalBv nodes assign (bvpNodeField bs bf.toNat 3) w vf0)
    (hiff : Core.smtIte (vc = vc0) (vt = vt0) (vf = vf0) ↔ P) :
    BvpEvalBool nodes assign br.toNat P :=
  bvpEvalBool_iff_congr (bvpEvalBool_ite hp hH.1 hH.2.1 hH.2.2 hIA.symm hIB.symm hIC.symm
    ((bvpEvalBool_pred hp hC.1.1 hC.1.2.1 hC.1.2.2 hC.2 rfl hcL hcR).1 rfl)
    ((bvpEvalBool_pred hp hT.1.1 hT.1.2.1 hT.1.2.2 hT.2 rfl htL htR).1 rfl)
    ((bvpEvalBool_pred hp hF.1.1 hF.1.2.1 hF.1.2.2 hF.2 rfl hfL hfR).1 rfl)) hiff
public theorem cpcWork_state_sep_art {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {rem : Nat}
    {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl rem ws ⋆ F) m) :
    ∃ R : Mem 64 → Prop, (bytes workPtr ws.state.toBytes ⋆ R) m := by
  rw [cpcWorkAt_eq] at hm; fperm hm
private theorem cpcWork_fact_sep_art {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {rem : Nat}
    {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl rem ws ⋆ F) m) :
    ∃ R : Mem 64 → Prop,
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ R) m := by
  rw [cpcWorkAt_eq] at hm; fperm hm
private theorem wp_load_u32_arr_art {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (i32.bytes * i)) (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X (.load i32 a k) m :=
  FC.C0Stepper.wp_load_of Γ Q X i32 a k m (xs[i]'hi)
    (ha ▸ loadVal_array (t := i32) (by decide) hi hm) hk
private theorem art_rawResolvePrems?_mem {stepIdx : Nat} {fw : List (BitVec 32)}
    (hstepLe : stepIdx ≤ fw.length) :
    ∀ {prems : List FactId} {premTerms : List TermId} {pf : FactId},
      rawResolvePrems? stepIdx (decodeRawFacts fw stepIdx) prems = some premTerms → pf ∈ prems →
      ∃ (hpfLt : pf.toNat < fw.length),
        pf.toNat < stepIdx ∧ UInt32.ofBitVec (fw[pf.toNat]'hpfLt) ∈ premTerms
  | [], _, _, _, hmem => nomatch hmem
  | q :: rest, premTerms, pf, hres, hmem => by
    unfold rawResolvePrems? at hres; by_cases hqLt : q.toNat < stepIdx
    · simp only [hqLt, ↓reduceIte] at hres
      have hqF : q.toNat < fw.length := Nat.lt_of_lt_of_le hqLt hstepLe
      rw [decodeRawFacts_getElem? fw stepIdx q.toNat hqLt,
        show fw.getD q.toNat 0xFFFFFFFF#32 = fw[q.toNat]'hqF by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqF, Option.getD_some]] at hres
      by_cases hnone : fw[q.toNat]'hqF = 0xFFFFFFFF#32
      · simp [hnone] at hres
      · simp only [hnone, ↓reduceIte] at hres
        cases htail : rawResolvePrems? stepIdx (decodeRawFacts fw stepIdx) rest with
        | none => simp [htail] at hres
        | some tids =>
          simp only [htail, Option.some.injEq] at hres; subst hres
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact ⟨hqF, hqLt, List.mem_cons_self ..⟩
          · rcases art_rawResolvePrems?_mem hstepLe htail hrest with ⟨h1, h2, h3⟩
            exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩
    · simp [hqLt] at hres
public theorem tail_split_vmap_tmap_art {tailPtr : BitVec 64} {tailBytes : List UInt8}
    {nVmap nTmap : Nat} {Rt : Mem 64 → Prop} {m : Mem 64}
    (htLen : tailBytes.length = 16 + 4 * nVmap + 4 * nTmap)
    (ht60 : tailBytes.length < 2 ^ 60)
    (htFit : tailPtr.toNat + tailBytes.length < 2 ^ 64)
    (hmTail : (bytes tailPtr tailBytes ⋆ Rt) m) :
    let vmapPtr := tailPtr + 16#64
    let tmapPtr := vmapPtr + BitVec.ofNat 64 nVmap * 4#64
    let vmapBs := sliceBytes tailBytes 16 (4 * nVmap)
    let tmapBs := sliceBytes tailBytes (16 + 4 * nVmap) (4 * nTmap)
    vmapBs.length = 4 * nVmap ∧
    tmapBs.length = 4 * nTmap ∧
    vmapPtr.toNat + vmapBs.length < 2 ^ 64 ∧
    tmapPtr.toNat + tmapBs.length < 2 ^ 64 ∧
    (∃ Rv : Mem 64 → Prop, (bytes vmapPtr vmapBs ⋆ Rv) m) ∧
    (∃ Rtm : Mem 64 → Prop, (bytes tmapPtr tmapBs ⋆ Rtm) m) := by
  intro vmapPtr tmapPtr vmapBs tmapBs
  have h16v : 16 + 4 * nVmap ≤ tailBytes.length := htLen ▸ Nat.le_add_right _ _
  have htLe64 : tailBytes.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans ht60 (by decide))
  have hvLen : vmapBs.length = 4 * nVmap := by
    dsimp only [vmapBs, sliceBytes]
    rw [List.length_take, List.length_drop, htLen, Nat.add_assoc, Nat.add_sub_cancel_left]
    exact Nat.min_eq_left (Nat.le_add_right _ _)
  have htmapLen : tmapBs.length = 4 * nTmap := by
    dsimp only [tmapBs, sliceBytes]; simp [List.length_take, List.length_drop, htLen]
  have htPtrFit : tailPtr.toNat + 16 + 4 * nVmap < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_assoc _ 16 _ ▸ Nat.add_le_add_left h16v _) htFit
  have hvPtrNat : vmapPtr.toNat = tailPtr.toNat + 16 :=
    bv64_add_toNat (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) htPtrFit)
  have hnv4Lt64 : 4 * nVmap < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) h16v) ht60) (by decide)
  have hnvLt64 : nVmap < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) hnv4Lt64
  have hmulNv : (BitVec.ofNat 64 nVmap * 4#64).toNat = 4 * nVmap := by
    rw [bv64_mul4_toNat_of_lt (by rw [bv64_ofNat_toNat_of_lt hnvLt64]; exact hnv4Lt64),
      bv64_ofNat_toNat_of_lt hnvLt64]
  have htPtrNat : tmapPtr.toNat = tailPtr.toNat + 16 + 4 * nVmap := by
    dsimp only [tmapPtr]
    rw [bv64_add_toNat (by rw [hvPtrNat, hmulNv]; exact htPtrFit), hvPtrNat, hmulNv]
  have h16vLt64 : 16 + 4 * nVmap < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt h16v ht60) (by decide)
  have htPtrEq : tailPtr + BitVec.ofNat 64 (16 + 4 * nVmap) = tmapPtr := BitVec.eq_of_toNat_eq (by
    rw [bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt h16vLt64, ← Nat.add_assoc]; exact htPtrFit),
      bv64_ofNat_toNat_of_lt h16vLt64, htPtrNat, Nat.add_assoc])
  refine ⟨hvLen, htmapLen, by rw [hvPtrNat, hvLen]; exact htPtrFit,
    by rw [htPtrNat, htmapLen, Nat.add_assoc tailPtr.toNat 16,
         Nat.add_assoc tailPtr.toNat (16 + 4 * nVmap), ← htLen]; exact htFit,
    by have h := hmTail; rw [bytes_slice tailPtr tailBytes 16 (4 * nVmap) h16v htLe64] at h
       fperm [vmapBs, sliceBytes] h,
    by have h := hmTail; rw [bytes_slice tailPtr tailBytes (16 + 4 * nVmap) (4 * nTmap)
         (Nat.le_of_eq htLen.symm) htLe64, htPtrEq] at h; fperm [tmapBs, sliceBytes] h⟩
private theorem bv_shl2_or_props {wBv b : Val i64} {bn : Nat}
    (hw60 : wBv.toNat < 2 ^ 60) (hb : b.toNat = bn) (hbn : bn < 4) :
    let packed : Val i64 := (wBv <<< (OfNat.ofNat 2 : Nat)) ||| b
    (packed >>> 2).toNat = wBv.toNat ∧ (packed &&& 3#64).toNat = bn := by
  intro packed
  have hsh : (wBv <<< (OfNat.ofNat 2 : Nat)).toNat = 4 * wBv.toNat := by
    change (wBv <<< (2 : Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hw60 (by decide)) (by decide))]
  have hand : ((wBv <<< (OfNat.ofNat 2 : Nat)) &&& b) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
      hi, decide_true, Bool.true_and]
    change (!decide (i < 2) && wBv.getLsbD (i - 2) && b.getLsbD i) = false
    by_cases hi2 : i < 2
    · simp [hi2]
    · have hb0 : b.getLsbD i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hb.symm ▸ hbn)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi2)))
      simp [hb0]
  have hpNat : packed.toNat = 4 * wBv.toNat + bn := by
    dsimp only [packed]
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, hsh, hb,
      Nat.mod_eq_of_lt (Nat.lt_trans
        (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hw60 (by decide)) hbn) (by decide))]
  refine ⟨by rw [BitVec.toNat_ushiftRight, hpNat, Nat.shiftRight_eq_div_pow,
      Nat.mul_add_div (by decide), Nat.div_eq_of_lt hbn, Nat.add_zero],
    by rw [BitVec.toNat_and, hpNat, show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hbn]⟩
private theorem bv_neg_allOnes_eq_one {w : Nat} (hw : 0 < w) :
    -(BitVec.allOnes w) = BitVec.ofNat w 1 := by
  have h1 : BitVec.allOnes w = -(BitVec.ofNat w 1) := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_allOnes, BitVec.toNat_neg, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw)),
      Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos w) (by decide))])
  rw [h1, BitVec.neg_neg]
private theorem bvpDagMatches_bnot_true {d : DagView} {bval : (w : Nat) → Nat → BitVec w}
    {holds : Nat → Prop} {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bc cj : Nat} {assign : BVExpr.Assignment}
    (hm : BvpDagNodeMatches d bval holds assign nodes tid bc)
    (hL : cj < u32At progBytes 3) (hO : bvpNodeField progBytes cj 0 = opBNot)
    (hW : bvpNodeField progBytes cj 1 = 1) (hA : bvpNodeField progBytes cj 2 = bc)
    (hfalse : ¬ holds tid) : BvpEvalBool nodes assign cj True := by
  obtain ⟨nd, _, hdec, _, _⟩ := hp.nodes_step cj hL
  change decodeNode vars cwords nodes (bvpNodeField progBytes cj 0) (bvpNodeField progBytes cj 1)
    (bvpNodeField progBytes cj 2) (bvpNodeField progBytes cj 3) (bvpNodeField progBytes cj 4) =
    some nd at hdec
  rw [hO, hW, hA] at hdec; unfold decodeNode at hdec
  simp only [opBNot, Nat.blt, Nat.beq] at hdec
  cases hg : nodes.get? bc with
  | none => simp [hg] at hdec
  | some pnd =>
    cases pnd with
    | bv _ _ => simp [hg] at hdec
    | bool _ =>
      rcases hm.2 with ⟨_, _, _, hgetBv, _⟩ | ⟨_, hbb⟩
      · rw [hg] at hgetBv; cases hgetBv
      · exact bvpEvalBool_iff_congr (bvpEvalBool_bnot hp hL hO hW hA hbb)
          ⟨fun _ => trivial, fun _ => hfalse⟩
private theorem sdiv_branch_cast {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {brN aN bN zN w : Nat} {va vb vz : BitVec w} (hwPos : 0 < w)
    (ha : BvpEvalBv nodes assign aN w va) (hb : BvpEvalBv nodes assign bN w vb)
    (hz : BvpEvalBv nodes assign zN w vz) {wNeg : Val i64} {neg : Bool}
    (hw' : (wNeg >>> 1).toNat = w) (hng : ((wNeg &&& 1#64) != 0#64) = neg)
    (hf : ∀ va' vb' vz' : BitVec (wNeg >>> 1).toNat, BvpEvalBv nodes assign aN _ va' →
      BvpEvalBv nodes assign bN _ vb' → BvpEvalBv nodes assign zN _ vz' →
      BvpEvalBool nodes assign brN (vz' = (if vb' == 0#_ then
        if (wNeg &&& 1#64) != 0#64 then BitVec.ofNat _ 1 else BitVec.allOnes _
        else if (wNeg &&& 1#64) != 0#64 then -(va' / vb') else va' / vb'))) :
    BvpEvalBool nodes assign brN
      (vz = if neg then -(BitVec.smtUDiv va vb) else BitVec.smtUDiv va vb) := by
  rw [hng] at hf; generalize (wNeg >>> 1).toNat = wn at hw' hf; subst hw'
  refine bvpEvalBool_iff_congr (hf va vb vz ha hb hz) ?_; unfold BitVec.smtUDiv
  cases neg <;> by_cases hb0 : vb = 0#wn <;> simp [hb0, bv_neg_allOnes_eq_one hwPos]
private theorem smod_branch_cast {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {brN uN yN zN w : Nat} {vu vy vz : BitVec w}
    (hu : BvpEvalBv nodes assign uN w vu) (hy : BvpEvalBv nodes assign yN w vy)
    (hz : BvpEvalBv nodes assign zN w vz) {wSub : Val i64} {isSub : Bool}
    (hw' : (wSub >>> 1).toNat = w) (hsb : ((wSub &&& 1#64) != 0#64) = isSub)
    (hf : ∀ vu' vy' vz' : BitVec (wSub >>> 1).toNat, BvpEvalBv nodes assign uN _ vu' →
      BvpEvalBv nodes assign yN _ vy' → BvpEvalBv nodes assign zN _ vz' →
      BvpEvalBool nodes assign brN (vz' = (if vu' == 0#_ then 0#_ else
        if (wSub &&& 1#64) != 0#64 then vy' - vu' else vu' + vy'))) :
    BvpEvalBool nodes assign brN
      (vz = if vu = 0#w then vu else if isSub then vy - vu else vu + vy) := by
  rw [hsb] at hf; generalize (wSub >>> 1).toNat = wn at hw' hf; subst hw'
  refine bvpEvalBool_iff_congr (hf vu vy vz hu hy hz) ?_
  cases isSub <;> by_cases hu0 : vu = 0#wn <;> simp [hu0]

/-! ## 2. WP Proofs for `cpc_bvp_check_sdiv_branch` (`23`) & `cpc_bvp_check_smod_branch` (`24`) -/
private c0_subexpr_slice! sdivBrSlice from cpc_bvp_check_sdiv_branch_body at []
  cut [kNeg0 at [after_call "cpc_bvp_check_u32_const", to_jnz, jnzF, to_jnz, jnzT],
       kNeg1 at [after_call "cpc_bvp_check_u32_const", to_jnz, jnzF, to_jnz, jnzF]]
public theorem cpc_bvp_check_sdiv_branch_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec)
    (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hC32 : Γ.Has "cpc_bvp_check_u32_const" cpcBvpCheckU32ConstSpec)
    (hCS : Γ.Has "cpc_bvp_check_const_special" cpcBvpCheckConstSpecialSpec)
    (hNeg : Γ.Has "cpc_bvp_check_neg" cpcBvpCheckNegSpec) :
    ∀ xs m Q X, cpcBvpCheckSdivBranchSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_sdiv_branch_body xs m Q X := by
  rintro ⟨progPtr, br, a, b, z, wAndNeg, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, _hwPos, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  fsplit_wp sdivBrSlice_eq
  refine wp_let_tail2 fun kNeg0 kNeg1 hkNeg0 hkNeg1 => ?_; unfold sdivBrSlice
  frecipe bGet cond hcond; frecipe bGet bt hbt; frecipe bGet bf hbf
  frecipe bMl 1 z0 hz0; frecipe bMl 1 zval hzval; frecipe bMl 1 qval hqval
  c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, by decide, hm,
    fun rc0 hrc0 hok0 => ?_⟩; c0s
  refine wp_jnz_rc1_ret hret0 hrc0 hok0 fun h0 => ?_; obtain ⟨hz0Lt, _, hz0Ev⟩ := h0; c0s
  refine wp_jnz_split' (fun hneg0B => ?_) (fun hnegNeB => ?_)
  · rw [← hkNeg0]
    have hnegF : ((wAndNeg &&& 1#64) != 0#64) = false := bne_eq_false_iff_eq.mpr (jnz_eq_t hneg0B)
    c0call hCS; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm,
      fun rc1 hrc1 hok1 => ?_⟩; c0s
    refine wp_jnz_rc1_ret hret0 hrc1 hok1 fun h1 => ?_; obtain ⟨hzvLt, _, hzvEv⟩ := h1; c0s
    refine wp_bvp_mb hMB hp.valid h60 hfit hm (wAndNeg >>> 1).toNat rfl rfl
      fun rc2 hrc2 hok2 => ?_; c0s
    refine hQ rc2 hrc2 fun h2 => ?_; obtain ⟨⟨hqvL, hqvO, hqvW⟩, hqvA, hqvB⟩ := hok2 h2
    rcases hz0 with rfl | ⟨hCH, hCA, hCB⟩; · exact absurd hz0Lt bvp_none_lt_absurd
    rcases hzval with rfl | ⟨hTH, hTA, hTB⟩; · exact absurd hzvLt bvp_none_lt_absurd
    rcases hqval with rfl | ⟨hFH, hFA, hFB⟩; · exact absurd hqvL bvp_none_lt_absurd
    obtain ⟨hIH, hIA, hIB, hIC⟩ := bvp_get_ite3 hcond hbt hbf hCH.1
    refine ⟨hIH.1, fun assign va vb vz hva hvb hvz => bvp_ite_eq_branch hp hIH hIA hIB hIC
      ⟨hCH, hCA⟩ ⟨hTH, hTA⟩ ⟨hFH, hFA⟩ hvb
      (hCB ▸ (show BvpEvalBv nodes assign z0.toNat _ 0#_ from hz0Ev assign)) hvz
      (hTB ▸ (show BvpEvalBv nodes assign zval.toNat _ (BitVec.allOnes _) from by
        have h := hzvEv assign
        simpa only [show (0 : Val i64) = 0#64 from rfl, ↓reduceIte] using h))
      hvz (hFB ▸ (bvpEvalBv_bin hp hqvL hqvO hqvW hqvA hqvB hva hvb).2.2.2.2.2.1 rfl) (by
        simp only [hnegF, Bool.false_eq_true, ↓reduceIte, Core.smtIte]
        by_cases hb0 : vb = 0#(wAndNeg >>> 1).toNat <;> simp [hb0])⟩
  · rw [← hkNeg1]
    have hnegT : ((wAndNeg &&& 1#64) != 0#64) = true := bne_iff_ne.mpr (jnz_ne hnegNeB)
    c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, by decide, hm,
      fun rc1 hrc1 hok1 => ?_⟩; c0s
    refine wp_jnz_rc1_ret hret0 hrc1 hok1 fun h1 => ?_; obtain ⟨hzvLt, _, hzvEv⟩ := h1
    frecipe bGet_ nq; frecipe bGet_ qraw; frecipe bNegOk ((wAndNeg >>> 1).toNat) hqvLt hqvNeg; c0s
    refine wp_bvp_mb hMB hp.valid h60 hfit hm (wAndNeg >>> 1).toNat rfl rfl
      fun rc3 hrc3 hok3 => ?_; c0s
    refine hQ rc3 hrc3 fun h3 => ?_; obtain ⟨⟨hqrL, hqrO, hqrW⟩, hqrA, hqrB⟩ := hok3 h3
    rcases hz0 with rfl | ⟨hCH, hCA, hCB⟩; · exact absurd hz0Lt bvp_none_lt_absurd
    rcases hzval with rfl | ⟨hTH, hTA, hTB⟩; · exact absurd hzvLt bvp_none_lt_absurd
    rcases hqval with rfl | ⟨hFH, hFA, hFB⟩; · exact absurd hqvLt bvp_none_lt_absurd
    obtain ⟨hIH, hIA, hIB, hIC⟩ := bvp_get_ite3 hcond hbt hbf hCH.1
    refine ⟨hIH.1, fun assign va vb vz hva hvb hvz => bvp_ite_eq_branch hp hIH hIA hIB hIC
      ⟨hCH, hCA⟩ ⟨hTH, hTA⟩ ⟨hFH, hFA⟩ hvb (hCB ▸ hz0Ev assign) hvz
      (hTB ▸ hzvEv assign) hvz (hFB ▸ hqvNeg assign _
        ((bvpEvalBv_bin hp hqrL hqrO hqrW hqrA hqrB hva hvb).2.2.2.2.2.1 rfl)) (by
        simp only [hnegT, ↓reduceIte, Core.smtIte]
        by_cases hb0 : vb = 0#(wAndNeg >>> 1).toNat <;> simp [hb0])⟩
private c0_subexpr_slice! smodBrSlice from cpc_bvp_check_smod_branch_body at []
  cut [kAdd at [after_call "cpc_bvp_check_u32_const", to_jnz, jnzF,
         after_call "cpc_bvp_match_bin", to_jnz, jnzF, after_call "cpc_bvp_match_l", to_jnz, jnzT],
       kSub at [after_call "cpc_bvp_check_u32_const", to_jnz, jnzF,
         after_call "cpc_bvp_match_bin", to_jnz, jnzF, after_call "cpc_bvp_match_l", to_jnz, jnzF]]
public theorem cpc_bvp_check_smod_branch_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec)
    (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hC32 : Γ.Has "cpc_bvp_check_u32_const" cpcBvpCheckU32ConstSpec)
    (hNeg : Γ.Has "cpc_bvp_check_neg" cpcBvpCheckNegSpec) :
    ∀ xs m Q X, cpcBvpCheckSmodBranchSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_smod_branch_body xs m Q X := by
  rintro ⟨progPtr, br, u, y, z, wAndSub, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, _hwPos, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  fsplit_wp smodBrSlice_eq
  refine wp_let_tail2 fun kAdd kSub hkAdd hkSub => ?_; unfold smodBrSlice
  frecipe bGet cond hcond; frecipe bGet bt hbt; frecipe bGet bf hbf; frecipe bMl 1 z0 hz0
  c0call hC32; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, by decide, hm,
    fun rc0 hrc0 hok0 => ?_⟩; c0s
  refine wp_jnz_rc1_ret hret0 hrc0 hok0 fun h0 => ?_; obtain ⟨hz0Lt, _, hz0Ev⟩ := h0
  frecipe bMbOk 1 hTL hTO hTW hTA hTB; frecipe bMl 1 rhs hrhs; c0s
  refine wp_jnz_split' (fun hsub0B => ?_) (fun hsubNeB => ?_)
  · rw [← hkAdd]
    have hsubF : ((wAndSub &&& 1#64) != 0#64) = false := bne_eq_false_iff_eq.mpr (jnz_eq_t hsub0B)
    c0s; refine wp_bvp_mb hMB hp.valid h60 hfit hm (wAndSub >>> 1).toNat rfl rfl
      fun rc2 hrc2 hok2 => ?_; c0s
    refine hQ rc2 hrc2 fun h2 => ?_; obtain ⟨⟨hRL, hRO, hRW⟩, hRA, hRB⟩ := hok2 h2
    rcases hz0 with rfl | ⟨hCH, hCA, hCB⟩; · exact absurd hz0Lt bvp_none_lt_absurd
    rcases hrhs with rfl | ⟨hFH, hFA, hFB⟩; · exact absurd hRL bvp_none_lt_absurd
    obtain ⟨hIH, hIA, hIB, hIC⟩ := bvp_get_ite3 hcond hbt hbf hCH.1
    refine ⟨hIH.1, fun assign vu vy vz hvu hvy hvz => bvp_ite_eq_branch hp hIH hIA hIB hIC
      ⟨hCH, hCA⟩ ⟨⟨hTL, hTO, hTW⟩, hTA⟩ ⟨hFH, hFA⟩ hvu (hCB ▸ hz0Ev assign)
      hvz (hTB.symm ▸ hvu) hvz (hFB ▸ (bvpEvalBv_bin hp hRL hRO hRW hRA hRB hvu hvy).2.2.2.1 rfl)
      (by simp only [hsubF, Bool.false_eq_true, ↓reduceIte, Core.smtIte]
          by_cases hu0 : vu = 0#(wAndSub >>> 1).toNat <;> simp [hu0])⟩
  · rw [← hkSub]
    have hsubT : ((wAndSub &&& 1#64) != 0#64) = true := bne_iff_ne.mpr (jnz_ne hsubNeB)
    frecipe bMl ((wAndSub >>> 1).toNat) nu hnu
    c0call hNeg; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hm,
      fun rc2 hrc2 hok2 => ?_⟩; c0s
    refine hQ rc2 hrc2 fun h2 => ?_; obtain ⟨hnuLt, _, hnuNeg⟩ := hok2 h2
    rcases hz0 with rfl | ⟨hCH, hCA, hCB⟩; · exact absurd hz0Lt bvp_none_lt_absurd
    rcases hnu with rfl | ⟨⟨hRL, hRO, hRW⟩, hRA, hRB⟩; · exact absurd hnuLt bvp_none_lt_absurd
    rcases hrhs with rfl | ⟨hFH, hFA, hFB⟩; · exact absurd hRL bvp_none_lt_absurd
    obtain ⟨hIH, hIA, hIB, hIC⟩ := bvp_get_ite3 hcond hbt hbf hCH.1
    refine ⟨hIH.1, fun assign vu vy vz hvu hvy hvz => bvp_ite_eq_branch hp hIH hIA hIB hIC
      ⟨hCH, hCA⟩ ⟨⟨hTL, hTO, hTW⟩, hTA⟩ ⟨hFH, hFA⟩ hvu (hCB ▸ hz0Ev assign)
      hvz (hTB.symm ▸ hvu) hvz (hFB ▸ (bvpEvalBv_bin hp hRL hRO hRW hRA hRB.symm hvy
        (show BvpEvalBv nodes assign nu.toNat _ (-vu) from hnuNeg assign _ hvu)).2.2.2.1 rfl)
      (by simp only [hsubT, ↓reduceIte, Core.smtIte, BitVec.sub_eq_add_neg]
          by_cases hu0 : vu = 0#(wAndSub >>> 1).toNat <;> simp [hu0])⟩

/-! ## 3. WP Proofs for `cpc_bvp_check_signed_div_conj` (`25`) & `cpc_bvp_extract_def_z` (`26`) -/
private c0_subexpr_slice! signedDivSlice from cpc_bvp_check_signed_div_conj_body at []
  cut [kSdiv at [to_jnz, jnzF, after_call "cpc_bvp_match_bin", to_jnz, jnzF,
         after_call "cpc_bvp_match_bin", to_jnz, jnzF, after_call "cpc_bvp_match_bin",
         to_jnz, jnzF, to_jnz, jnzT],
       kRemMod at [to_jnz, jnzF, after_call "cpc_bvp_match_bin", to_jnz, jnzF,
         after_call "cpc_bvp_match_bin", to_jnz, jnzF, after_call "cpc_bvp_match_bin",
         to_jnz, jnzF, to_jnz, jnzF]]
private c0_subexpr! signedRemMod from cpc_bvp_check_signed_div_conj_body at
  [to_jnz, jnzF, after_call "cpc_bvp_match_bin", to_jnz, jnzF,
   after_call "cpc_bvp_match_bin", to_jnz, jnzF, after_call "cpc_bvp_match_bin",
   to_jnz, jnzF, to_jnz, jnzF]
private c0_subexpr_slice! signedRemModSlice from signedRemMod at []
  cut [kSrem at [after_call "cpc_bvp_check_neg", to_jnz, jnzF, after_call "cpc_bvp_check_neg",
         to_jnz, jnzF, after_call "cpc_bvp_check_neg", to_jnz, jnzF,
         after_call "cpc_bvp_match_bin", to_jnz, jnzF, to_jnz, jnzT],
       kSmod at [after_call "cpc_bvp_check_neg", to_jnz, jnzF, after_call "cpc_bvp_check_neg",
         to_jnz, jnzF, after_call "cpc_bvp_check_neg", to_jnz, jnzF,
         after_call "cpc_bvp_match_bin", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT]]
public theorem cpc_bvp_check_signed_div_conj_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hML : Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec)
    (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hNeg : Γ.Has "cpc_bvp_check_neg" cpcBvpCheckNegSpec)
    (hSdiv : Γ.Has "cpc_bvp_check_sdiv_branch" cpcBvpCheckSdivBranchSpec)
    (hSmod : Γ.Has "cpc_bvp_check_smod_branch" cpcBvpCheckSmodBranchSpec) :
    ∀ xs m Q X, cpcBvpCheckSignedDivConjSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_signed_div_conj_body xs m Q X := by
  rintro ⟨progPtr, cj, x, y, z, wAndKind, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hwPos, hw60, _hkLt3, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let wBv : Val i64 := wAndKind >>> (OfNat.ofNat 2 : Nat)
  let w := (wAndKind >>> 2).toNat; let kind := (wAndKind &&& 3#64).toNat
  have hwEq : wBv.toNat = w := rfl
  have hwSub1 : (wBv - (1 : Val i64)).toNat = w - 1 := bv64_sub_toNat hwPos
  have hshW := bv_shl1_props (d := wBv) hw60
  fsplit_wp signedDivSlice_eq
  refine wp_let_tail2 fun kSdiv kRemMod hkSdiv hkRemMod => ?_; unfold signedDivSlice; c0s
  refine wp_jnz_ne_ret hret0 fun _ => ?_
  frecipe bGet sx hsx; frecipe bGet bt hbt; frecipe bGet bf hbf
  frecipe bMbOk 1 hsxL hsxO hsxW hsxA hsxB
  frecipe bGet sy1 hsy1; frecipe bGet btt hbtt; frecipe bGet btf hbtf
  frecipe bGet sy2 hsy2; frecipe bGet bft hbft; frecipe bGet bff hbff
  frecipe bMbOk 1 hs1L hs1O hs1W hs1A hs1B; frecipe bMbOk 1 hs2L hs2O hs2W hs2A hs2B
  obtain ⟨⟨hCL, hCO, hCW⟩, hCA, hCB, hCC⟩ := bvp_get_ite3 hsx hbt hbf hsxL
  obtain ⟨⟨hTL, hTO, hTW⟩, hTA, hTB, hTC⟩ := bvp_get_ite3 hsy1 hbtt hbtf hs1L
  obtain ⟨⟨hFL, hFO, hFW⟩, hFA, hFB, hFC⟩ := bvp_get_ite3 hsy2 hbft hbff hs2L
  dsimp only [Arg.val] at hsxB hs1B hs2B; rw [hwSub1] at hsxB hs1B hs2B
  have mk4way {assign : BVExpr.Assignment} {vx vy : BitVec w} {PTT PTF PFT PFF : Prop}
      (hvx : BvpEvalBv nodes assign x.toNat w vx) (hvy : BvpEvalBv nodes assign y.toNat w vy)
      (htt : BvpEvalBool nodes assign btt.toNat PTT) (htf : BvpEvalBool nodes assign btf.toNat PTF)
      (hft : BvpEvalBool nodes assign bft.toNat PFT) (hff : BvpEvalBool nodes assign bff.toNat PFF)
      (hgoal : if !vx.msb && !vy.msb then PFF else if vx.msb && !vy.msb then PTF
               else if !vx.msb && vy.msb then PFT else PTT) :
      BvpEvalBool nodes assign cj.toNat True :=
    bvpEval_signed_div_4way_true hwPos
      (bvpEvalBool_ite hp hCL hCO hCW hCA.symm hCB.symm hCC.symm
        (bvpEvalBool_getLsbD hp hsxL hsxO hsxW hsxA hsxB hvx)
        (bvpEvalBool_ite hp hTL hTO hTW hTA.symm hTB.symm hTC.symm
          (bvpEvalBool_getLsbD hp hs1L hs1O hs1W hs1A hs1B hvy) htt htf)
        (bvpEvalBool_ite hp hFL hFO hFW hFA.symm hFB.symm hFC.symm
          (bvpEvalBool_getLsbD hp hs2L hs2O hs2W hs2A hs2B hvy) hft hff)) hgoal
  have hshWPos0 : 0 < ((wBv <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat := hshW.1.symm ▸ hwPos
  have hshWPos1 : 0 < (((wBv <<< (OfNat.ofNat 1 : Nat)) ||| (1 : Val i64)) >>> 1).toNat :=
    hshW.2.2.1.symm ▸ hwPos
  c0s; refine wp_jnz_split' (fun hk0B => ?_) (fun _ => ?_)
  · rw [← hkSdiv]; have hk0 : kind = 0 := congrArg BitVec.toNat (jnz_eq_t hk0B)
    frecipe bGet_ ttc; frecipe bGet_ ttf; frecipe bGet_ ny; frecipe bMl_ 1 utt; frecipe bGet_ nx
    frecipe bNegOk_ w hnxOk; frecipe bNegOk_ w hnyOk
    frecipe bSdivOk hshWPos0 hffOk; frecipe bSdivOk hshWPos1 hftOk; frecipe bSdivOk hshWPos1 htfOk
    c0call hSdiv; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hshWPos0, hm,
      fun r6 hr6 ho6 => ?_⟩; c0s
    refine hQ r6 hr6 fun h6 assign vx vy vz hvx hvy hvz hvzEq => ?_
    change vz = (if kind = 0 then Bv.bvsdiv vx vy
      else if kind = 1 then Bv.bvsrem vx vy else Bv.bvsmod vx vy) at hvzEq
    simp only [hk0, ↓reduceIte] at hvzEq
    have hnxV := hnxOk assign _ hvx; have hnyV := hnyOk assign _ hvy
    refine mk4way hvx hvy
      (sdiv_branch_cast hwPos hnxV hnyV hvz (hshW.1.trans hwEq) hshW.2.1 ((ho6 h6).2 assign))
      (sdiv_branch_cast hwPos hnxV hvy hvz (hshW.2.2.1.trans hwEq) hshW.2.2.2 (htfOk assign))
      (sdiv_branch_cast hwPos hvx hnyV hvz (hshW.2.2.1.trans hwEq) hshW.2.2.2 (hftOk assign))
      (sdiv_branch_cast hwPos hvx hvy hvz (hshW.1.trans hwEq) hshW.2.1 (hffOk assign)) ?_
    unfold Bv.bvsdiv at hvzEq; rw [bv_smtSDiv_eq_4way] at hvzEq
    dsimp only [w]; cases hx : vx.msb <;> cases hy : vy.msb <;> simpa [hx, hy] using hvzEq
  · rw [← hkRemMod]; fsplit_wp signedRemModSlice_eq
    refine wp_let_tail2 fun kSrem kSmod hkSrem hkSmod => ?_; unfold signedRemModSlice
    frecipe bMl 1 nutt hnutt; frecipe bGet_ nutt0; frecipe bGet_ utt
    frecipe bGet nx hnx; frecipe bGet ny hny
    frecipe bNegOk w hnxLt hnxOk; frecipe bNegOk_ w hnyOk; frecipe bNegOk w hnuttLt hnuttOk
    frecipe bMl 1 uff huff; frecipe bMbOk w hFFL hFFO hFFW hFFA hFFB
    rcases hnutt with rfl | ⟨⟨hTTL, hTTO, hTTW⟩, hTTA, hTTB⟩
    · exact absurd hnuttLt bvp_none_lt_absurd
    rcases huff with rfl | ⟨⟨hBFL, hBFO, hBFW⟩, hBFA, hBFB⟩; · exact absurd hFFL bvp_none_lt_absurd
    rcases hnx with ⟨rfl, _⟩ | ⟨⟨hUL, hUO, hUW⟩, hUA⟩; · exact absurd hnxLt bvp_none_lt_absurd
    rcases hny with ⟨_, hNot⟩ | ⟨_, hUB⟩; · exact absurd ⟨hUL, hUO, hUW⟩ hNot
    have hUW' : bvpNodeField progBytes utt.toNat 1 = w := hUW
    c0s; refine wp_jnz_split' (fun hk1B => ?_) (fun _ => ?_)
    · rw [← hkSrem]; have hk1 : kind = 1 := congrArg BitVec.toNat (jnz_eq_t hk1B)
      frecipe bMl 1 uft huft; frecipe bMl 1 nutf hnutf; frecipe bGet_ nutf0; frecipe bGet_ utf
      frecipe bMbOk w hFTL hFTO hFTW hFTA hFTB; frecipe bNegOk w hnutfLt hnutfOk; c0s
      refine wp_bvp_mb hMB hp.valid h60 hfit hm w rfl rfl fun r7 hr7 ho7 => ?_; c0s
      refine hQ r7 hr7 fun h7 assign vx vy vz hvx hvy hvz hvzEq => ?_
      obtain ⟨⟨hTFL, hTFO, hTFW⟩, hTFA, hTFB⟩ := ho7 h7
      rcases huft with rfl | ⟨⟨hB1L, hB1O, hB1W⟩, hB1A, hB1B⟩
      · exact absurd hFTL bvp_none_lt_absurd
      rcases hnutf with rfl | ⟨⟨hB2L, hB2O, hB2W⟩, hB2A, hB2B⟩
      · exact absurd hnutfLt bvp_none_lt_absurd
      have hnxV := hnxOk assign _ hvx; have hnyV := hnyOk assign _ hvy
      refine mk4way hvx hvy
        ((bvpEvalBool_pred hp hTTL hTTO hTTW hTTA hTTB.symm hvz (hnuttOk assign _
          ((bvpEvalBv_bin hp hUL hUO hUW' hUA.symm hUB.symm hnxV hnyV).2.2.2.2.2.2.1 rfl))).1 rfl)
        ((bvpEvalBool_pred hp hB2L hB2O hB2W hB2A hB2B.symm hvz (hnutfOk assign _
          ((bvpEvalBv_bin hp hTFL hTFO hTFW hTFA hTFB hnxV hvy).2.2.2.2.2.2.1 rfl))).1 rfl)
        ((bvpEvalBool_pred hp hB1L hB1O hB1W hB1A hB1B.symm hvz
          ((bvpEvalBv_bin hp hFTL hFTO hFTW hFTA hFTB hvx hnyV).2.2.2.2.2.2.1 rfl)).1 rfl)
        ((bvpEvalBool_pred hp hBFL hBFO hBFW hBFA hBFB.symm hvz
          ((bvpEvalBv_bin hp hFFL hFFO hFFW hFFA hFFB hvx hvy).2.2.2.2.2.2.1 rfl)).1 rfl) ?_
      change vz = (if kind = 0 then Bv.bvsdiv vx vy
        else if kind = 1 then Bv.bvsrem vx vy else Bv.bvsmod vx vy) at hvzEq
      simp only [hk1, show (1 = 0) = False by decide, ↓reduceIte] at hvzEq
      unfold Bv.bvsrem at hvzEq; rw [bv_srem_eq_4way] at hvzEq
      dsimp only [w]; cases hx : vx.msb <;> cases hy : vy.msb <;> simpa [hx, hy] using hvzEq
    · c0s; refine wp_jnz_split' (fun hk2B => ?_) (fun _ => by c0s; exact hret0)
      rw [← hkSmod]; have hk2 : kind = 2 := congrArg BitVec.toNat (jnz_eq_t hk2B)
      frecipe bGet_ ftc; frecipe bGet_ uft; frecipe bGet_ tfc; frecipe bGet_ utf
      frecipe bMbOk w hFTL hFTO hFTW hFTA hFTB; frecipe bMbOk w hTFL hTFO hTFW hTFA hTFB
      c0call hSmod; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hshWPos0, hm,
        fun r7 hr7 ho7 => ?_⟩; c0s
      refine wp_jnz_rc1_ret hret0 hr7 ho7 fun h7 => ?_; have hftOk := h7.2
      c0call hSmod; refine ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hfit, hshWPos1, hm,
        fun r8 hr8 ho8 => ?_⟩; c0s
      refine hQ r8 hr8 fun h8 assign vx vy vz hvx hvy hvz hvzEq => ?_
      have hnxV := hnxOk assign _ hvx; have hnyV := hnyOk assign _ hvy
      refine mk4way hvx hvy
        ((bvpEvalBool_pred hp hTTL hTTO hTTW hTTA hTTB.symm hvz (hnuttOk assign _
          ((bvpEvalBv_bin hp hUL hUO hUW' hUA.symm hUB.symm hnxV hnyV).2.2.2.2.2.2.1 rfl))).1 rfl)
        (smod_branch_cast ((bvpEvalBv_bin hp hTFL hTFO hTFW hTFA hTFB hnxV hvy).2.2.2.2.2.2.1 rfl)
          hvy hvz (hshW.2.2.1.trans hwEq) hshW.2.2.2 ((ho8 h8).2 assign))
        (smod_branch_cast ((bvpEvalBv_bin hp hFTL hFTO hFTW hFTA hFTB hvx hnyV).2.2.2.2.2.2.1 rfl)
          hvy hvz (hshW.1.trans hwEq) hshW.2.1 (hftOk assign))
        ((bvpEvalBool_pred hp hBFL hBFO hBFW hBFA hBFB.symm hvz
          ((bvpEvalBv_bin hp hFFL hFFO hFFW hFFA hFFB hvx hvy).2.2.2.2.2.2.1 rfl)).1 rfl) ?_
      change vz = (if kind = 0 then Bv.bvsdiv vx vy
        else if kind = 1 then Bv.bvsrem vx vy else Bv.bvsmod vx vy) at hvzEq
      simp only [hk2, show (2 = 0) = False by decide, show (2 = 1) = False by decide,
        ↓reduceIte] at hvzEq
      unfold Bv.bvsmod at hvzEq; rw [bv_smod_eq_4way] at hvzEq
      dsimp only [w]; cases hx : vx.msb <;> cases hy : vy.msb <;> simpa [hx, hy] using hvzEq
public theorem cpc_bvp_extract_def_z_wp (Γ : Env)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hMR : Γ.Has "cpc_bvp_match_r" cpcBvpMatchRSpec) :
    ∀ xs m Q X, cpcBvpExtractDefZSpec xs m Q X →
      Func.wp Γ cpc_bvp_extract_def_z_body xs m Q X := by
  rintro ⟨progPtr, cj, ⟨⟩⟩ m Q X ⟨progBytes, R, hv, h60, hfit, hm, hQ⟩
  dsimp only [Func.wp, cpc_bvp_extract_def_z_body]; frecipe eGet gl; c0s
  refine wp_jnz_split' (fun _ => ?_) (fun _ => ?_)
  · c0call hMR; refine ⟨progBytes, R, hv, h60, hfit, hm, fun r _ => by c0s; exact hQ r⟩
  · frecipe eGet bt; frecipe eGet z1; c0s
    refine wp_jnz_split' (fun _ => by c0s; exact hQ z1) (fun _ => ?_)
    frecipe eGet bf; frecipe eGet ff; frecipe eGet z2; c0s
    refine wp_jnz_split' (fun _ => by c0s; exact hQ z2) (fun _ => ?_)
    frecipe eGet fbt; frecipe eGet z3; c0s; exact hQ z3

/-! ## 4. WP Proofs for `cpc_bvp_check_def_conj` (`27`) & `cpc_bvp_justify_conj` (`28`) -/
private theorem def_signed_call {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {workPtr progPtr tmapPtr cj z packed tid64 slot : Val i64} {d : DagView}
    {progBytes tmapBs vmapBs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {nVmap nTmap wNat kn : Nat}
    {nr : NodeRec} {aP aC aX aY aZ aPk : Arg Val i64}
    (hSgn : Γ.Has "cpc_bvp_check_signed_div_conj" cpcBvpCheckSignedDivConjSpec)
    (hP : ArtDagProgCtx workPtr progPtr tmapPtr d progBytes tmapBs vars cwords nodes prog nTmap m)
    (hvmap : ArtDagVmapValid d progBytes vmapBs nVmap)
    (hzLt : z.toNat < u32At progBytes 3) (hzOp : bvpNodeField progBytes z.toNat 0 = opVar)
    (hslotF : slot.toNat = bvpNodeField progBytes z.toNat 2)
    (htidEq : (auxRd32 vmapBs (4 * slot.toNat)).toNat = tid64.toNat)
    (htidT : tid64.toNat < nTmap) (htidD : tid64.toNat < d.nNodes)
    (hnr : d.nodeRec? tid64.toNat = some nr) (har2 : nr.ar = .inline2)
    (hsTidBv : d.nodeSortExt tid64.toNat = .bv wNat) (hwPos : 0 < wNat) (hw60 : wNat < 2 ^ 60)
    (hopC : NodeOp) (hEqOp : nr.op = hopC.toUInt16) (hkn : kn < 3)
    (hpW : (packed >>> 2).toNat = wNat) (hpK : (packed &&& 3#64).toNat = kn)
    (hevOp : ∀ x y : BitVec wNat, evalArtBvBinOp? hopC.toUInt16 x y =
      some (if kn = 0 then Bv.bvsdiv x y else if kn = 1 then Bv.bvsrem x y else Bv.bvsmod x y))
    (hbxNe : (auxRd32 tmapBs (4 * nr.a0.toNat)).toNat ≠ 0xFFFFFFFF)
    (hbyNe : (auxRd32 tmapBs (4 * nr.a1.toNat)).toNat ≠ 0xFFFFFFFF)
    (haP : aP.val = progPtr) (haC : aC.val = cj) (haX : aX.val = auxRd32 tmapBs (4 * nr.a0.toNat))
    (haY : aY.val = auxRd32 tmapBs (4 * nr.a1.toNat)) (haZ : aZ.val = z) (haPk : aPk.val = packed)
    (hQ : ∀ rc : Val i64, (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 → ∀ bval ival holds,
      ArtDagHom d bval ival holds → ArtDagTmapValid d bval holds
        (mkArtDagAssign d bval holds vmapBs nVmap) nodes tmapBs nTmap →
      BvpEvalBool nodes (mkArtDagAssign d bval holds vmapBs nVmap) cj.toNat True) →
      Q (rc, ()) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "cpc_bvp_check_signed_div_conj" (aP, aC, aX, aY, aZ, aPk, ())
      fun rc => .ret (.var rc.fst, ())) m := by
  obtain ⟨Rp, hmProg⟩ := hP.progMem
  apply wp_call_of_spec; dsimp only [vals]; rw [haP, haC, haX, haY, haZ, haPk]
  refine hSgn _ m _ X ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
    hP.progFit.2, hpW.symm ▸ hwPos, hpW.symm ▸ hw60, hpK.symm ▸ hkn, hmProg, fun rc hrc hok => ?_⟩
  c0s; refine hQ rc hrc fun h1 bval _ holds hHom htmap => ?_
  obtain ⟨ha0Lt, ha1Lt, hs0Bv, hs1Bv, hev⟩ :=
    hHom.in2Bv tid64.toNat htidD nr wNat _ hnr har2 hsTidBv (hEqOp ▸ hevOp _ _)
  have hvz := artVmap_eval_var_bv hP.parsed hvmap hzLt hzOp hslotF.symm htidEq hsTidBv bval holds
  have hvx := artTmap_get_bv htmap (Nat.lt_trans ha0Lt htidT) rfl hbxNe hs0Bv
  have hvy := artTmap_get_bv htmap (Nat.lt_trans ha1Lt htidT) rfl hbyNe hs1Bv
  have h1' := hok h1 (mkArtDagAssign d bval holds vmapBs nVmap); rw [hpK] at h1'
  generalize (packed >>> 2).toNat = wn at hpW h1'; subst hpW; exact h1' _ _ _ hvx hvy hvz hev
local fc_recipe! stepDefSgn (hk opC bV bn) := "
  rw [← $hk]
  have hop := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl (want := ($opC : NodeOp).toUInt16)
  obtain ⟨ha0Lt, ha1Lt, _, _, _⟩ := hHom₀.in2Bv tid64.toNat htidD nr wNat _ hnr har2 hsTidBv
    (by rw [hop]; rfl)
  have hpK := bv_shl2_or_props (wBv := wBv) (b := $bV) (bn := $bn) (hwEq.symm ▸ hw60) rfl
    (by decide)
  (try rw [BitVec.or_zero] at hpK)
  frecipe dPair; c0s
  exact def_signed_call hSgn hP hvmap hzLt hzOp hslotF rfl htidT htidD hnr har2 hsTidBv hwPos
    hw60 $opC hop (by decide) (hpK.1.trans hwEq) hpK.2 (fun _ _ => rfl) hbxNe hbyNe
    rfl rfl rfl rfl rfl rfl hQ"
local fc_recipe! dAuxP (bnd) :=
  "c0call hAux32; refine ⟨progPtr, progBytes, 0, Rp, by simp, hP.progFit.2, $bnd, hmProg, ?_⟩"
local fc_recipe! dTmapE (c hlt) := "
  c0s; refine wp_tmap_elem hAux32 hP.tmapBound.2.1 hP.tmapBound.2.2 hmTmap rfl rfl
    (UInt32.toNat_toBitVec $c) (Nat.lt_trans $hlt htidT) ?_"
private c0_subexpr_slice! defConjSlice from cpc_bvp_check_def_conj_body at []
  cut [kDefMid at [after_call "cpc_aux_rd32", to_jnz, jnzF, after_call "cpc_aux_rd32", to_jnz, jnzF,
         after_call "cpc_aux_rd32" 2, to_jnz, jnzF, after_call "cpc_aux_rd32", to_jnz, jnzF,
         after_call "cpc_aux_rd32", to_jnz, jnzF]]
private c0_subexpr! defMid from cpc_bvp_check_def_conj_body at
  [after_call "cpc_aux_rd32", to_jnz, jnzF, after_call "cpc_aux_rd32", to_jnz, jnzF,
   after_call "cpc_aux_rd32" 2, to_jnz, jnzF, after_call "cpc_aux_rd32", to_jnz, jnzF,
   after_call "cpc_aux_rd32", to_jnz, jnzF]
private c0_subexpr_slice! defMidSlice from defMid at []
  cut [kPool at [after_call "cpc_node_spack", to_jnz, jnzF, after_call "cpc_node_addr",
         to_jnz, jnzT],
       kUdiv at [after_call "cpc_node_spack", to_jnz, jnzF, after_call "cpc_node_addr",
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT],
       kComp at [after_call "cpc_node_spack", to_jnz, jnzF, after_call "cpc_node_addr",
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT],
       kSdiv at [after_call "cpc_node_spack", to_jnz, jnzF, after_call "cpc_node_addr",
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT],
       kSrem at [after_call "cpc_node_spack", to_jnz, jnzF, after_call "cpc_node_addr",
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT],
       kSmod at [after_call "cpc_node_spack", to_jnz, jnzF, after_call "cpc_node_addr",
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         to_jnz, jnzT]]
public theorem cpc_bvp_check_def_conj_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hPool : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hNoff : Γ.Has "cpc_bvp_node_off" cpcBvpNodeOffSpec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hMU : Γ.Has "cpc_bvp_match_un" cpcBvpMatchUnSpec)
    (hMB : Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec)
    (hSdiv : Γ.Has "cpc_bvp_check_sdiv_branch" cpcBvpCheckSdivBranchSpec)
    (hSgn : Γ.Has "cpc_bvp_check_signed_div_conj" cpcBvpCheckSignedDivConjSpec)
    (hExtZ : Γ.Has "cpc_bvp_extract_def_z" cpcBvpExtractDefZSpec) :
    ∀ xs m Q X, cpcBvpCheckDefConjSpec xs m Q X →
      Func.wp Γ cpc_bvp_check_def_conj_body xs m Q X := by
  rintro ⟨workPtr, progPtr, tmapPtr, vmapPtr, cj, nTmapBv, ⟨⟩⟩ m Q X
    ⟨d, progBytes, tmapBs, vmapBs, vars, cwords, nodes, prog, nVmap,
     hP, hvmap, hvLen, hvFit, ⟨Rv, hmVmap⟩, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, rom,
    allSorts, allSyms, allNodes, ws, F, hctx, _, _, hstEq, hmFull⟩ := hP.dag
  obtain ⟨bval₀, ival₀, holds₀, hHom₀⟩ := artDagHom_exists_of_rawDagCtx hctx
  obtain ⟨hdag, hnbEq, _, hstIn0, hstCert, _, ⟨Rst, hmSt⟩, ⟨Rdag, hmDag⟩, hspAll⟩ :=
    artDag_setup hctx hstEq hmFull
  obtain ⟨Rp, hmProg⟩ := hP.progMem; obtain ⟨Rt, hmTmap⟩ := hP.tmapMem
  obtain ⟨h32, _, _, _, _⟩ := bvp_valid_bounds hP.parsed.valid
  fsplit_wp defConjSlice_eq
  refine wp_let_tail1 fun kDefMid hkDefMid => ?_; unfold defConjSlice
  c0call hExtZ; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
    fun z => ?_⟩
  frecipe dAuxP (by rw [Nat.zero_add]; exact Nat.le_trans (by decide) h32); c0s
  refine wp_jnz_lt_ret hret0 fun hzLtB => ?_
  have hzLt : z.toNat < u32At progBytes 3 := by
    have h : z.toNat < (auxRd32 progBytes (4 * 3)).toNat := hzLtB; rwa [bvp_aux_hdr] at h
  c0call hNoff; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hzLt, hmProg,
    fun zo hzo => ?_⟩
  have hb0 := bvp_node_in_bounds hP.parsed.valid hzLt (f := 0) (by decide)
  have hb2 := bvp_node_in_bounds hP.parsed.valid hzLt (f := 2) (by decide)
  frecipe dAuxP (by rw [Nat.zero_add, hzo]; simpa using hb0); c0s
  refine wp_jnz_eq_ret hret0 fun hzOpB => ?_
  have hzOp : bvpNodeField progBytes z.toNat 0 = opVar := by
    have := congrArg BitVec.toNat hzOpB
    rw [Nat.zero_add, hzo, ← Nat.add_zero (bvpNodeByteOff progBytes z.toNat),
      bvp_aux_field progBytes z.toNat 0] at this; exact this
  have hzo8 : (zo + (8 : Val i64)).toNat = bvpNodeByteOff progBytes z.toNat + 4 * 2 := by
    rw [bv64_add_toNat (by
      rw [hzo, show (8 : Val i64).toNat = 4 * 2 from rfl]
      exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 4) hb2)
        hP.progFit.1) (by decide)), hzo]; rfl
  frecipe dAuxP (by rw [Nat.zero_add, hzo8]; exact hb2)
  let slot := auxRd32 progBytes (0 + (zo + (8 : Val i64)).toNat)
  have hslotF : slot.toNat = bvpNodeField progBytes z.toNat 2 := by
    dsimp only [slot]; rw [Nat.zero_add, hzo8]; exact bvp_aux_field progBytes z.toNat 2
  frecipe dAuxP (by rw [Nat.zero_add]; exact Nat.le_trans (by decide) h32); c0s
  refine wp_jnz_lt_ret hret0 fun hslotLtB => ?_
  have hslotLt : slot.toNat < u32At progBytes 2 := by
    have h : slot.toNat < (auxRd32 progBytes (4 * 2)).toNat := hslotLtB; rwa [bvp_aux_hdr] at h
  c0s; refine wp_vmap_rd32 hAux32 hvLen hvFit hmVmap rfl rfl (hvmap.1 ▸ hslotLt) ?_; c0s
  let tid64 := auxRd32 vmapBs (4 * slot.toNat)
  refine wp_jnz_lt_ret hret0 fun htidT => ?_
  have htidD : tid64.toNat < d.nNodes := Nat.lt_of_lt_of_le htidT hP.tmapBound.1
  have htid32 : tid64.toNat < 2 ^ 32 := auxRd32_lt _ _
  have htidMul4 : (tid64 * (4 : Val i64)).toNat = 4 * tid64.toNat :=
    bv64_mul4_toNat_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left htid32 (by decide)) (by decide))
  c0call hAux32; refine ⟨tmapPtr, tmapBs, 0, Rt, by simp, hP.tmapBound.2.2,
    by rw [Nat.zero_add, htidMul4, hP.tmapBound.2.1, ← Nat.mul_succ]
       exact Nat.mul_le_mul_left 4 htidT, hmTmap, ?_⟩; c0s
  refine wp_jnz_eq_ret hret0 fun _ => ?_; rw [← hkDefMid]; fsplit_wp defMidSlice_eq
  refine wp_let_tail6 fun kPool kUdiv kComp kSdiv kSrem kSmod
    hkPool hkUdiv hkComp hkSdiv hkSrem hkSmod => ?_; unfold defMidSlice; c0s
  refine wp_st_in0 hmSt rfl hstIn0 ?_; c0s; refine wp_st_cert hmSt rfl hstCert ?_; c0s
  have htidTrunc : (BitVec.setWidth 32 tid64).toNat = tid64.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt htid32]
  refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl
    (by dsimp only [Arg.val]; rw [htidTrunc]; exact htidD) fun hspTid => ?_
  dsimp only [Arg.val] at hspTid; rw [htidTrunc] at hspTid; c0s
  refine wp_jnz_eq_ret hret0 fun hspBvB => ?_
  have htag3 : (rawNodeSpack in0 cert tid64.toNat >>> (OfNat.ofNat 32 : Nat)) = (3 : Val i64) := by
    have h : (rawNodeSpack in0 cert (BitVec.setWidth 32 tid64).toNat >>>
      (OfNat.ofNat 32 : Nat)) = (3 : Val i64) := hspBvB; rwa [htidTrunc] at h
  obtain ⟨wNat, hwPos, hw28, hsTidBv, hwEq⟩ := spack_bv_tag_inv hspTid htag3
  let wBv := rawNodeSpack in0 cert tid64.toNat &&& (0xFFFFFFFF : Val i64)
  have hw60 : wNat < 2 ^ 60 := Nat.lt_trans hw28 (by decide)
  obtain ⟨nr, hnr⟩ := art_dagView_nodeRec?_of_lt htidD
  have hnb := nodeRec_bounds_of_rawDagCtx hctx htidD hnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, hPoolB, _, _, _⟩
  c0s; refine wp_dag_naddr hAddr hdag hmDag rfl rfl
    (by dsimp only [Arg.val]; rw [htidTrunc, hnbEq]; exact htidD) fun hnm => ?_
  obtain ⟨Rn, hmNode⟩ := hnm; dsimp only [Arg.val] at hmNode ⊢; rw [htidTrunc] at hmNode ⊢; c0s
  refine wp_nr_a0 hmNode rfl ?_; rw [ha0Eq]; c0s; refine wp_nr_a1 hmNode rfl ?_; rw [ha1Eq]; c0s
  refine wp_nr_opar hmNode rfl ?_; c0s; refine wp_nr_opar hmNode rfl ?_; c0s
  refine wp_jnz_split' (fun harPB => ?_) (fun _ => ?_)
  · rw [← hkPool]
    have harP : nr.ar = .pooled := arity_eq_of_bv32 harEq (jnz_eq_t harPB) rfl
    c0s; refine wp_jnz_eq_ret hret0 fun hopIteB => ?_
    have hopIte : nr.op = NodeOp.ite.toUInt16 := u16_eq_of_bv32 hopEq hopIteB rfl
    c0s; refine wp_jnz_eq_ret hret0 fun ha13B => ?_
    have ha13 : nr.a1 = 3 := UInt32.eq_of_toBitVec_eq ha13B
    have hpoolLe : nr.a0.toNat + 3 ≤ (d.poolForNode tid64.toNat).size :=
      ((hHom₀.pooled tid64.toNat htidD nr hnr harP).2.1 hopIte ha13).1
    c0call hPool; refine ⟨in0, cert, Rdag, hdag, hmDag, ?_⟩; rw [htidTrunc]
    have h0LtP := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hpoolLe
    have h1LtP := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) _) hpoolLe
    have h2LtP := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) hpoolLe
    c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl
      (by dsimp only [Arg.val]; rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]) h0LtP ?_
    let c0 := (d.poolForNode tid64.toNat)[nr.a0.toNat]'h0LtP
    c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl
      (u32_add_u64_toNat (a := nr.a0) (b := (1 : Val i64)) (by decide)) h1LtP ?_
    let c1 := (d.poolForNode tid64.toNat)[nr.a0.toNat + 1]'h1LtP
    c0s; refine wp_dag_pool_elem hRd32 hctx hmDag rfl
      (u32_add_u64_toNat (a := nr.a0) (b := (2 : Val i64)) (by decide)) h2LtP ?_
    let c2 := (d.poolForNode tid64.toNat)[nr.a0.toNat + 2]'h2LtP
    have ⟨hc0Lt, hc1Lt, hc2Lt⟩ :
        c0.toNat < tid64.toNat ∧ c1.toNat < tid64.toNat ∧ c2.toNat < tid64.toNat := by
      rcases (hPoolB harP).2 with ⟨hdt, _⟩ | ⟨_, _, hch⟩
      · rw [hopIte] at hdt; cases hdt
      · exact ⟨by simpa [c0, Nat.add_zero] using hch 0 (by rw [ha13]; decide) h0LtP,
               hch 1 (by rw [ha13]; decide) h1LtP, hch 2 (by rw [ha13]; decide) h2LtP⟩
    frecipe dTmapE c0 hc0Lt; frecipe dTmapE c1 hc1Lt; frecipe dTmapE c2 hc2Lt
    c0call hMU; refine ⟨progBytes, Rp, hP.parsed.valid, hP.progFit.1, hP.progFit.2, hmProg,
      fun rc0 hrc0 hok0 => ?_⟩; c0s
    refine wp_jnz_rc1_ret hret0 hrc0 hok0 fun h0 => ?_; obtain ⟨hIL, hIO, hIW, hIA⟩ := h0; c0s
    refine wp_bvp_get hGet hP.parsed.valid hP.progFit.1 hP.progFit.2 hmProg rfl (by decide)
      fun cjt hcjt => ?_; c0s
    refine wp_bvp_mb_ok hMB hP.parsed.valid hP.progFit.1 hP.progFit.2 hmProg hret0 1 rfl rfl
      fun h1L h1O h1W h1A h1B => ?_; c0s
    refine wp_bvp_get hGet hP.parsed.valid hP.progFit.1 hP.progFit.2 hmProg rfl (by decide)
      fun cje hcje => ?_; c0s
    refine wp_bvp_mb hMB hP.parsed.valid hP.progFit.1 hP.progFit.2 hmProg 1 rfl rfl
      fun rc2 hrc2 hok2 => ?_; c0s
    refine hQ rc2 hrc2 fun h2 bval _ holds hHom htmap => ?_
    obtain ⟨⟨h2L, h2O, h2W⟩, h2A, h2B⟩ := hok2 h2
    rcases hcjt with ⟨_, hNot⟩ | ⟨_, hIB⟩; · exact absurd ⟨hIL, hIO, hIW⟩ hNot
    rcases hcje with ⟨_, hNot⟩ | ⟨_, hIC⟩; · exact absurd ⟨hIL, hIO, hIW⟩ hNot
    have hbcNe : (auxRd32 tmapBs (4 * c0.toNat)).toNat ≠ 0xFFFFFFFF :=
      child_ne_none_of_lt hIL (hIA ▸ ((bvp_child_lt_nid hP.parsed.valid hIL).2.2.2.2.2.2 hIO).1)
    obtain ⟨_, c0', c1', c2', hp0', hp1', hp2', _, _, _, hs0, hs1, hs2, _, hevBv⟩ :=
      (hHom.pooled tid64.toNat htidD nr hnr harP).2.1 hopIte ha13
    cases Option.some.inj (hp0'.symm.trans (Array.getElem?_eq_getElem h0LtP))
    cases Option.some.inj (hp1'.symm.trans (Array.getElem?_eq_getElem h1LtP))
    cases Option.some.inj (hp2'.symm.trans (Array.getElem?_eq_getElem h2LtP))
    have hvz := artVmap_eval_var_bv hP.parsed hvmap hzLt hzOp hslotF.symm rfl hsTidBv bval holds
    have hvc := artTmap_get_bool htmap (Nat.lt_trans hc0Lt htidT) rfl hbcNe hs0
    have hvt := artTmap_get_bv htmap (Nat.lt_trans hc1Lt htidT) rfl
      (bvp_eq_rhs_ne hP.parsed.valid h1L h1O h1B) (hs1.trans hsTidBv)
    have hve := artTmap_get_bv htmap (Nat.lt_trans hc2Lt htidT) rfl
      (bvp_eq_rhs_ne hP.parsed.valid h2L h2O h2B) (hs2.trans hsTidBv)
    refine bvpEvalBool_iff_congr (bvpEvalBool_ite hP.parsed hIL hIO hIW hIA hIB.symm hIC.symm hvc
      ((bvpEvalBool_pred hP.parsed h1L h1O h1W h1A h1B hvz hvt).1 rfl)
      ((bvpEvalBool_pred hP.parsed h2L h2O h2W h2A h2B hvz hve).1 rfl))
      ⟨fun _ => trivial, fun _ => ?_⟩
    rw [hevBv wNat hsTidBv]; unfold Core.smtIte; dsimp only [c0, c1, c2]
    by_cases hc : holds (d.poolForNode tid64.toNat)[nr.a0.toNat].toNat <;> simp [hc]
  c0s; refine wp_jnz_eq_ret hret0 fun har2B => ?_
  have har2 : nr.ar = .inline2 := arity_eq_of_bv32 harEq har2B rfl
  have hshW := bv_shl1_props (d := wBv) (hwEq.symm ▸ hw60)
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · rw [← hkUdiv]
    have hopUdiv : nr.op = NodeOp.bvudiv.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
    obtain ⟨ha0Lt, ha1Lt, hs0Bv, hs1Bv, _⟩ :=
      hHom₀.in2Bv tid64.toNat htidD nr wNat _ hnr har2 hsTidBv (by rw [hopUdiv]; rfl)
    frecipe dPair
    c0call hSdiv; refine ⟨progBytes, vars, cwords, nodes, prog, Rp, hP.parsed, hP.progFit.1,
      hP.progFit.2,
      by change 0 < ((wBv <<< (OfNat.ofNat 1 : Nat)) >>> 1).toNat; rw [hshW.1, hwEq]; exact hwPos,
      hmProg, fun rc hrc hok => ?_⟩; c0s
    refine hQ rc hrc fun h1 bval _ holds hHom htmap => ?_
    have hvz := artVmap_eval_var_bv hP.parsed hvmap hzLt hzOp hslotF.symm rfl hsTidBv bval holds
    have hvx := artTmap_get_bv htmap (Nat.lt_trans ha0Lt htidT) rfl hbxNe hs0Bv
    have hvy := artTmap_get_bv htmap (Nat.lt_trans ha1Lt htidT) rfl hbyNe hs1Bv
    have hev := (hHom.in2Bv tid64.toNat htidD nr wNat _ hnr har2 hsTidBv
      (by rw [hopUdiv]; rfl)).2.2.2.2
    exact bvpEvalBool_iff_congr
      (sdiv_branch_cast hwPos hvx hvy hvz (hshW.1.trans hwEq) hshW.2.1
        ((hok h1).2 (mkArtDagAssign d bval holds vmapBs nVmap)))
      ⟨fun _ => trivial, fun _ => by simpa [Bv.bvudiv] using hev⟩
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · rw [← hkComp]
    have hopComp : nr.op = NodeOp.bvcomp.toUInt16 := u16_eq_of_bv32 hopEq (jnz_eq_t hB) rfl
    c0s; refine wp_jnz_eq_ret hret0 fun hw1B => ?_
    have hw1 : wNat = 1 := hwEq.symm.trans (congrArg BitVec.toNat hw1B)
    obtain ⟨cw, _, ha0Lt, ha1Lt, hs0Cw, hs1Cw, _, _⟩ :=
      (hHom₀.in2ConcatComp tid64.toNat htidD nr hnr har2).2 hopComp
    frecipe dPair; c0s
    refine wp_bvp_get hGet hP.parsed.valid hP.progFit.1 hP.progFit.2 hmProg rfl (by decide)
      fun gl hgl => ?_; c0s
    refine wp_bvp_get hGet hP.parsed.valid hP.progFit.1 hP.progFit.2 hmProg rfl (by decide)
      fun eqN heqN => ?_; c0s
    refine wp_bvp_mb_ok hMB hP.parsed.valid hP.progFit.1 hP.progFit.2 hmProg hret0 1 rfl rfl
      fun hGL hGO hGW hGA hGB => ?_; c0s
    refine wp_bvp_mb hMB hP.parsed.valid hP.progFit.1 hP.progFit.2 hmProg 1 rfl rfl
      fun rc2 hrc2 hok2 => ?_; c0s
    refine hQ rc2 hrc2 fun h2 bval _ holds hHom htmap => ?_
    obtain ⟨⟨hEL, hEO, hEW⟩, hEA, hEB⟩ := hok2 h2
    rcases hgl with ⟨rfl, _⟩ | ⟨⟨hBL, hBO, hBW⟩, hBA⟩; · exact absurd hGL bvp_none_lt_absurd
    rcases heqN with ⟨rfl, _⟩ | ⟨_, hBB⟩; · exact absurd hEL bvp_none_lt_absurd
    obtain ⟨cw', _, _, _, hs0', _, _, hevComp⟩ :=
      (hHom.in2ConcatComp tid64.toNat htidD nr hnr har2).2 hopComp
    cases SmtSort.bv.inj (hs0Cw.symm.trans hs0')
    have hvz := artVmap_eval_var_bv hP.parsed hvmap hzLt hzOp hslotF.symm rfl (hw1 ▸ hsTidBv)
      bval holds
    rw [hevComp] at hvz
    have hvx := artTmap_get_bv htmap (Nat.lt_trans ha0Lt htidT) rfl hbxNe hs0Cw
    have hvy := artTmap_get_bv htmap (Nat.lt_trans ha1Lt htidT) rfl hbyNe hs1Cw
    have hbeq := (bvpEvalBool_gate hP.parsed hBL hBO hBW hBA.symm hBB.symm
      (bvpEvalBool_getLsbD hP.parsed hGL hGO hGW hGA hGB hvz)
      ((bvpEvalBool_pred hP.parsed hEL hEO hEW hEA hEB hvx hvy).1 rfl)).2.2.2 rfl
    refine bvpEvalBool_iff_congr hbeq ⟨fun _ => trivial, fun _ => ?_⟩
    unfold Bv.bvcomp; by_cases hxy : bval cw nr.a0.toNat = bval cw nr.a1.toNat <;> simp [hxy]
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · frecipe stepDefSgn hkSdiv (NodeOp.bvsdiv) (0#64) 0
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => ?_)
  · frecipe stepDefSgn hkSrem (NodeOp.bvsrem) (1#64) 1
  c0s; refine wp_jnz_split' (fun hB => ?_) (fun _ => by c0s; exact hret0)
  frecipe stepDefSgn hkSmod (NodeOp.bvsmod) (2#64) 2
private c0_subexpr_slice! justifySlice from cpc_bvp_justify_conj_body at []
  cut [kConcl at [to_jnz, jnzF, after_call "cpc_bvp_match_un", to_jnz, jnzF, to_group, entry],
       kLoopBody at [to_jnz, jnzF, after_call "cpc_bvp_match_un", to_jnz, jnzF, to_group, body 0,
         to_loop, body 0, to_jnz, jnzT],
       kDef at [to_jnz, jnzF, after_call "cpc_bvp_match_un", to_jnz, jnzF, to_group, body 0,
         to_loop, body 0, to_jnz, jnzF]]
public theorem cpc_bvp_justify_conj_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hMU : Γ.Has "cpc_bvp_match_un" cpcBvpMatchUnSpec)
    (hDef : Γ.Has "cpc_bvp_check_def_conj" cpcBvpCheckDefConjSpec) :
    ∀ xs m Q X, cpcBvpJustifyConjSpec xs m Q X →
      Func.wp Γ cpc_bvp_justify_conj_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, progPtr, tailPtr, cj, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
     progBytes, tailBytes, vars, cwords, nodes, prog, nVmap, nTmap, F,
     hstepPtr, hact, hp, hprog60, hprogFit, ⟨Rp, hmProg⟩,
     htailLen, htail60, htailFit, hnvTail, hntTail, hntLe, hvmap, ⟨Rt, hmTail⟩, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, hfactLen, _, _, _, hstepLt, hsAt,
    hposEnc, _, _, hresPrems⟩
  have hinv := rawDagCtx_inv hctx; have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    have ht := hdagC.2.2.2.2; rw [← hinv.2.2.1, ← hinv.2.2.2.1] at ht
    exact Nat.lt_trans ht (by decide)
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  have hstepLeFact : stepIdx ≤ ws.fact.length :=
    hfactLen.symm ▸ Nat.le_trans (Nat.le_of_lt hstepLt) hwp.2.2.2.2.1
  have hstepLtA : stepIdx < c.steps.size := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hstepLt
  have hsEq : c.steps[stepIdx]'hstepLtA = s :=
    Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    simpa [hsEq, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEncCons := hposEnc; rw [hdrop] at hposEncCons
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEncCons with
    ⟨_, _, hsPremSz, _, hstepMod4, hstepBnd, hposBnd, hhdrMatch, hpremAt, _, _⟩
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
  have hstepDiv : 4 * (stepOff / 4) = stepOff := by
    have h := Nat.div_add_mod stepOff 4; rwa [hstepMod4, Nat.add_zero] at h
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with ⟨_, _, _, hconclW, hnPremW, _⟩
  have hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat := by rw [hnPremW]; rfl
  have hconclEq : sh.concl.toNat = s.header.concl.toNat := by rw [hconclW]; rfl
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  have hstFact : ws.state.fact_off = BitVec.ofNat 64 wl.factOff := by rw [hstEq]; rfl
  obtain ⟨Rst0, hmSt0⟩ := cpcWork_state_sep_art hm
  obtain ⟨Rfact0, hmFact0⟩ := cpcWork_fact_sep_art hm
  have hmCert0 : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m := by
    fperm hm
  have hshEnd : stepOff + 4 * pos + 16 ≤ cert.length := Nat.le_trans (by
    rw [Nat.add_assoc, show 4 * pos + 16 = 4 * (pos + 4) by rw [Nat.mul_add]]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 4
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hposBnd))) _)
      hstepBnd
  have hmSh0 := bytes_focus_stepHdr (off := stepOff + 4 * pos) hshEnd
    (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit)) hmCert0
  obtain ⟨hvLen, htmapLen, hvFit, htmapFit, ⟨Rv, hmVmap⟩, ⟨Rtm, hmTmap⟩⟩ :=
    tail_split_vmap_tmap_art htailLen htail60 htailFit hmTail
  have htail16 : 16 ≤ tailBytes.length :=
    htailLen ▸ Nat.le_trans (Nat.le_add_right 16 _) (Nat.le_add_right _ _)
  have hnvLt64 : nVmap < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left nVmap (by decide))
    (Nat.lt_trans (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_left _ 16) (htailLen ▸ Nat.le_add_right _ _)) htail60) (by decide))
  fsplit_wp justifySlice_eq
  refine wp_let_tail3 fun kConcl kLoopBody kDef hkConcl hkLoopBody hkDef => ?_
  unfold justifySlice; c0s
  refine wp_jnz_ne_ret hret0 fun hcjNe' => ?_
  have hcjNe : cj.toNat ≠ 0xFFFFFFFF := fun hn => hcjNe' (BitVec.eq_of_toNat_eq hn)
  c0call hMU; refine ⟨progBytes, Rp, hp.valid, hprog60, hprogFit, hmProg, fun rcB _ hokB => ?_⟩; c0s
  refine wp_jnz_split'
    (fun hrcBB => by
      c0s; refine hQ 1#64 (Or.inr rfl) fun _ _ bval _ holds _ _ _ _ => ?_
      obtain ⟨hL, hO, hW, hA⟩ := hokB (jnz_eq_t hrcBB)
      exact (bvpEvalBool_bconst hp hL hO hW hA
        (mkArtDagAssign ⟨p, c⟩ bval holds (sliceBytes tailBytes 16 (4 * nVmap)) nVmap)).1 rfl)
    (fun _ => ?_)
  c0call hAux32; refine ⟨tailPtr, tailBytes, 0, Rt, by simp, htailFit,
    by rw [Nat.zero_add]; exact Nat.le_trans (by decide) htail16, hmTail, ?_⟩
  c0call hAux32; refine ⟨tailPtr, tailBytes, 0, Rt, by simp, htailFit,
    by rw [Nat.zero_add]; exact Nat.le_trans (by decide) htail16, hmTail, ?_⟩
  have hnvmEq : auxRd32 tailBytes (0 + (0 : Val i64).toNat) = BitVec.ofNat 64 nVmap :=
    BitVec.eq_of_toNat_eq (by
      change (auxRd32 tailBytes 0).toNat = (BitVec.ofNat 64 nVmap).toNat
      rw [hnvTail, bv64_ofNat_toNat_of_lt hnvLt64])
  have hntmNat : (auxRd32 tailBytes (0 + (4 : Val i64).toNat)).toNat = nTmap := by
    simpa using hntTail
  rw [hnvmEq]; c0s
  refine wp_load_bytes_off 4 rfl (by decide) hmSh0 (congrArg (· + 4#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_; c0s
  refine art_wp_join_grp_mem (ts := []) (fun () => True) (fun _ _ => ?_)
    (fun _ hJconcl => by
      rw [← hkConcl]; c0s
      refine wp_jnz_split' (fun hconclLtB => ?_) (fun _ => by c0s; exact hJconcl () trivial)
      have hconclLt : sh.concl.toNat < nTmap := by
        have := jnz_lt_of_ult_t hconclLtB; rwa [bv32_setWidth64_toNat, hntmNat] at this
      c0s; refine wp_tmap_rd32 hAux32 htmapLen htmapFit hmTmap rfl rfl hconclLt ?_
      let bc := auxRd32 (sliceBytes tailBytes (16 + 4 * nVmap) (4 * nTmap)) (4 * sh.concl.toNat)
      c0call hMU; refine ⟨progBytes, Rp, hp.valid, hprog60, hprogFit, hmProg,
        fun rcN _ hokN => ?_⟩; c0s
      refine wp_jnz_split' (fun hrcNB => ?_) (fun _ => by c0s; exact hJconcl () trivial)
      c0s; refine hQ 1#64 (Or.inr rfl) fun _ _ bval _ holds _ htmap _ hnotConcl => ?_
      obtain ⟨hNL, hNO, hNW, hNA⟩ := hokN (jnz_eq_t hrcNB)
      have hbcNe : bc.toNat ≠ 0xFFFFFFFF :=
        child_ne_none_of_lt hNL (hNA ▸ (bvp_child_lt_nid hp.valid hNL).2.2.1 hNO)
      exact bvpDagMatches_bnot_true hp (htmap.2.2 sh.concl.toNat hconclLt hbcNe)
        hNL hNO hNW hNA (hconclEq.symm ▸ hnotConcl))
  c0s; refine wp_load_bytes_off 8 rfl (by decide) hmSh0 (congrArg (· + 8#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_; c0s
  refine wp_load_state_u64 48 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_fact_off ?_
  rw [hstFact]; c0s
  refine wp_loop_inv (ts := [i64]) (fun ys ml => ml = m ∧ ys.1.toNat ≤ sh.n_prem.toNat)
    (fun ys _ => sh.n_prem.toNat - ys.1.toNat)
    (fun _ hJ0 => by c0s; exact hJ0 (0#64, ()) m ⟨rfl, Nat.zero_le _⟩)
    (fun _ ys ml hInv ihP => ?_)
  rcases ys with ⟨pIdx, ⟨⟩⟩; rcases hInv with ⟨hml, hpLe⟩; subst ml
  (try dsimp only [Blocks.get_here]); c0s
  refine wp_jnz_split' (fun hpLtB => ?_) (fun _ => ?_)
  · rw [← hkLoopBody]
    have hpLt : pIdx.toNat < sh.n_prem.toNat := by
      have := jnz_lt_of_ult_t hpLtB; rwa [bv32_setWidth64_toNat] at this
    have hpLtN : pIdx.toNat < s.header.nPrem.toNat := hnPremEq ▸ hpLt
    have hpLtSz : pIdx.toNat < s.prems.size := hsPremSz.symm ▸ hpLtN
    have hpLt32 : pIdx.toNat < 2 ^ 32 := Nat.lt_trans hpLt sh.n_prem.isLt
    have h4pNat : ((4 : Val i64) + pIdx).toNat = 4 + pIdx.toNat :=
      bv64_add_toNat (Nat.lt_trans (Nat.add_lt_add_left hpLt32 4) (by decide))
    have hpremBnd : 4 * (stepOff / 4 + pos + (4 + pIdx.toNat)) + 4 ≤ cert.length := by
      rw [← Nat.add_assoc, Nat.mul_add, Nat.mul_add, Nat.mul_add, hstepDiv, Nat.add_assoc,
        Nat.add_assoc, Nat.add_assoc, ← Nat.mul_succ (4), ← Nat.mul_add, ← Nat.mul_add]
      refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 ?_) _) hstepBnd
      rw [← Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_left hpLtN _) (Nat.le_trans (Nat.le_add_right _ _) hposBnd)
    c0call hRd32; refine ⟨certPtr, cert, stepOff / 4 + pos, _,
      by rw [hstepPtr, Nat.mul_add, hstepDiv], hcertFit,
      by rw [h4pNat]; exact hpremBnd, hmCert0, ?_⟩
    rw [h4pNat]
    let pid := BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + pos + (4 + pIdx.toNat)))
    have hpidMem : UInt32.ofBitVec pid ∈ s.prems.toList := by
      rw [show UInt32.ofBitVec pid = s.prems[pIdx.toNat]'hpLtSz by
        rw [hpremAt pIdx.toNat hpLtSz, Nat.add_assoc (stepOff / 4 + pos) 4]
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_ofBitVec, UInt32.toNat_ofNat', BitVec.toNat_ofNat]]
      exact Array.mem_toList_iff.mpr (Array.getElem_mem hpLtSz)
    rcases art_rawResolvePrems?_mem hstepLeFact hresPrems hpidMem with ⟨hpidLtF, _, hftidMem⟩
    c0s; refine wp_load_u32_arr_art _ pid.toNat hpidLtF hmFact0
      (by dsimp only [Arg.val]; exact u32_idx_addr _ pid) ?_
    let ftid := ws.fact[pid.toNat]'hpidLtF
    have hp1Nat : (pIdx + (1 : Val i64)).toNat = pIdx.toNat + 1 :=
      Index64.bv64_add1_toNat (Nat.lt_trans (Nat.add_lt_add_right hpLt32 1) (by decide))
    c0s; refine art_wp_join_grp_mem (ts := []) (fun () => True)
      (fun _ _ => by
        c0s; exact ihP (pIdx + (1 : Val i64), ()) m
          (by dsimp only; rw [hp1Nat]; exact Nat.sub_lt_sub_left hpLt (Nat.lt_succ_self _))
          ⟨rfl, by rw [hp1Nat]; exact hpLt⟩) (fun _ hJnext => ?_)
    c0s; refine wp_jnz_split' (fun hftLtB => ?_) (fun _ => by c0s; exact hJnext () trivial)
    have hftLt : ftid.toNat < nTmap := by
      have := jnz_lt_of_ult_t hftLtB; rwa [bv32_setWidth64_toNat, hntmNat] at this
    c0s; refine wp_tmap_rd32 hAux32 htmapLen htmapFit hmTmap rfl rfl hftLt ?_; c0s
    refine wp_jnz_split' (fun hftCjB => ?_) (fun _ => by c0s; exact hJnext () trivial)
    c0s; refine hQ 1#64 (Or.inr rfl) fun _ hBool bval _ holds _ htmap hprems _ => ?_
    obtain ⟨eBool, heBool⟩ := hBool
    have hftCj := congrArg BitVec.toNat (jnz_eq_t hftCjB)
    have hmFt := htmap.2.2 ftid.toNat hftLt (hftCj.symm ▸ hcjNe); rw [hftCj] at hmFt
    rcases hmFt.2 with ⟨_, _, _, hgetBv, _⟩ | ⟨_, hbb⟩
    · rw [heBool] at hgetBv; cases hgetBv
    · exact bvpEvalBool_iff_congr hbb
        ⟨fun _ => trivial, fun _ => by simpa [UInt32.toNat_ofBitVec] using hprems _ hftidMem⟩
  · rw [← hkDef]
    have hP : ArtDagProgCtx workPtr progPtr
        ((tailPtr + (16 : Val i64)) + BitVec.ofNat 64 nVmap * (4 : Val i64))
        ⟨p, c⟩ progBytes (sliceBytes tailBytes (16 + 4 * nVmap) (4 * nTmap))
        vars cwords nodes prog (auxRd32 tailBytes (0 + (4 : Val i64).toNat)).toNat m :=
      { dag := ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, rom,
          allSorts, allSyms, allNodes, ws, F, hctx, hworkFit, hwlLe, hstEq, hm⟩
        parsed := hp, progFit := ⟨hprog60, hprogFit⟩, progMem := ⟨Rp, hmProg⟩
        tmapBound := ⟨hntmNat.symm ▸ hntLe, hntmNat.symm ▸ htmapLen, htmapFit⟩
        tmapMem := ⟨Rtm, hmTmap⟩ }
    c0call hDef; refine ⟨⟨p, c⟩, progBytes, _, _, vars, cwords, nodes, prog, nVmap,
      hP, hvmap, hvLen, hvFit, ⟨Rv, hmVmap⟩, fun rc hrc hok => ?_⟩
    c0s; refine hQ rc hrc fun h1 _ bval ival holds hHom htmap _ _ =>
      hok h1 bval ival holds hHom (hntmNat.symm ▸ htmap)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
