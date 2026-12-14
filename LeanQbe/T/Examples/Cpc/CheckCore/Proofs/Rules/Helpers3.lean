/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.DecodeProj
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Omega
/-!
# FrameCalc WP Proofs: Worklist Closedness, Substitution, & Quantifier Dispatch (`Rules.Helpers3`)
Proves `<= std3` FrameCalc WP soundness (`cpc_term_is_closed_wp`, `cpc_check_subst_iter_wp`,
`cpc_check_dt_quant_wp`) for `Cpc.CheckCore.Src.Rules`.
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

private theorem wp_nr_ld_a1 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.a1) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var addr, .imm 4, ())⟩ fun p => .load i32 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_ld_nr_a1 hm rfl hk
private theorem wp_nr_ld_opar {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.op_ar) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var addr, .imm 8, ())⟩ fun p => .load i32 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_ld_nr_opar hm rfl hk
private theorem wp_ld_nr_sort_id {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes addr nr.toBytes ⋆ R) m)
    (ha : a.val = addr + 12#64) (hk : wp Γ Q X (k nr.sort_id) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 12 rfl (by decide) hm ha (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_sort_id hk
private theorem wp_nr_ld_sort_id {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.sort_id) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var addr, .imm 12, ())⟩ fun p => .load i32 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_ld_nr_sort_id hm rfl hk
private theorem wp_st_ld_u64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {workPtr : BitVec 64} {st : CpcState} {R : Mem 64 → Prop} {v : BitVec 64}
    {k : Val i64 → Expr Val Cont rs} (hm : (bytes workPtr st.toBytes ⋆ R) m) (hoff : off + 8 ≤ 128)
    (hslice : (st.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var workPtr, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i64 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_load_state_u64 off hm rfl hoff hslice hk
private theorem wp_st_ld_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {workPtr : BitVec 64} {st : CpcState} {R : Mem 64 → Prop} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes workPtr st.toBytes ⋆ R) m) (hoff : off + 4 ≤ 128)
    (hslice : (st.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var workPtr, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i32 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_load_state_u32 off hm rfl hoff hslice hk
private theorem wp_peel_p_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {J : Cont [i64]} {P : Tup Val [i64] → Mem 64 → Prop}
    {entry : Tup Cont [[i64]] → Expr Val Cont rs} (hJo : ∀ xs mN, P xs mN → J xs mN)
    (hk : ∀ Jn : Cont [i64], (∀ xs mN, P xs mN → Jn xs mN) → wp Γ Q X (entry (Jn, ())) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun p => .jump J (.var p.1, ())) .nil) entry) m :=
  wp_join_group P (fun _ xs mN hP => by
    (try dsimp (config := { zeta := false }) only [Blocks.get])
    c0_hfast_nogrp_nobound; exact hJo xs mN hP) hk
private theorem wp_cmp_ne_var_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {x y : Val i32} {hmC : Ty.bool = i32.mask} {eF : Expr Val Cont [i64]}
    (herr0 : Q (0#64, ()) m) (hk : x = y → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .ne i32 .bool hmC, (.var x, .var y, ())⟩ fun p =>
      .jnz (.var p.1) (.ret (.imm 0, ())) eF) m := by
  c0_hsplit_nobound; · c0_hfast_nogrp_nobound; exact herr0
  · exact hk hc
private theorem wp_cmp_ne_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {hmC : Ty.bool = i32.mask} {eF : Expr Val Cont [i64]}
    (herr0 : Q (0#64, ()) m) (hk : a.val = b.val → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .ne i32 .bool hmC, (a, b, ())⟩ fun p =>
      .jnz (.var p.1) (.ret (.imm 0, ())) eF) m := by
  c0_hsplit_nobound; · c0_hfast_nogrp_nobound; exact herr0
  · exact hk hc
private theorem wp_cmp_eq_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {hmC : Ty.bool = i32.mask} {eF : Expr Val Cont [i64]}
    (herr0 : Q (0#64, ()) m) (hk : a.val ≠ b.val → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .eq i32 .bool hmC, (a, b, ())⟩ fun p =>
      .jnz (.var p.1) (.ret (.imm 0, ())) eF) m := by
  c0_hsplit_nobound; · c0_hfast_nogrp_nobound; exact herr0
  · exact hk hc
private theorem wp_cmp_ult32_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {hmC : Ty.bool = i32.mask} {eF : Expr Val Cont [i64]}
    (herr0 : Q (0#64, ()) m) (hk : ¬ a.val.toNat < b.val.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .ult i32 .bool hmC, (a, b, ())⟩ fun p =>
      .jnz (.var p.1) (.ret (.imm 0, ())) eF) m := by
  c0_hsplit_nobound; · c0_hfast_nogrp_nobound; exact herr0
  · exact hk hc
private theorem wp_cmp_uge64_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {hmC : Ty.bool = i64.mask} {eF : Expr Val Cont [i64]}
    (herr0 : Q (0#64, ()) m) (hk : ¬ b.val.toNat ≤ a.val.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .uge i64 .bool hmC, (a, b, ())⟩ fun p =>
      .jnz (.var p.1) (.ret (.imm 0, ())) eF) m := by
  c0_hsplit_nobound; · c0_hfast_nogrp_nobound; exact herr0
  · exact hk hc
private theorem wp_cmp_ugt64_j_r {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {hmC : Ty.bool = i64.mask} {J : Cont []} {eT : Expr Val Cont rs}
    (hJ : J () m) (hk : b.val.toNat < a.val.toNat → wp Γ Q X eT m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt i64 .bool hmC, (a, b, ())⟩ fun p =>
      .jnz (.var p.1) eT (.jump J ())) m := by
  c0_hsplit_nobound; · exact hk hc
  · c0_hfast_nogrp_nobound; exact hJ
private theorem wp_jnz_eq_jump0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {hmC : Ty.bool = i32.mask} {J : Cont []} {eF : Expr Val Cont rs}
    (hEq : a.val = b.val → J () m) (hNe : a.val ≠ b.val → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .eq i32 .bool hmC, (a, b, ())⟩ fun p =>
      .jnz (.var p.1) (.jump J ()) eF) m := by
  c0_hsplit_nobound; · c0_hfast_nogrp_nobound; exact hEq hc
  · exact hNe hc
private theorem wp_cmp_eq32_split {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {hmC : Ty.bool = i32.mask} {eT eF : Expr Val Cont rs}
    (hT : a.val = b.val → wp Γ Q X eT m) (hF : a.val ≠ b.val → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .eq i32 .bool hmC, (a, b, ())⟩ fun p => .jnz (.var p.1) eT eF) m := by
  c0_hsplit_nobound; · exact hT hc
  · exact hF hc
private theorem wp_cmp_ult32_split {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {hmC : Ty.bool = i32.mask} {eT eF : Expr Val Cont rs}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X eT m)
    (hF : ¬ a.val.toNat < b.val.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .ult i32 .bool hmC, (a, b, ())⟩ fun p => .jnz (.var p.1) eT eF) m := by
  c0_hsplit_nobound; · exact hT hc
  · exact hF hc
private theorem wp_spack_arr_sort {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {spA spB aA aB : BitVec 64} {nrA nrB : CpcNodeRec} {RA RB : Mem 64 → Prop}
    {hm1 hm2 : Ty.bool = i64.mask} {hm3 : Ty.bool = i32.mask} {body : Expr Val Cont [i64]}
    (hmA : (bytes aA nrA.toBytes ⋆ RA) m) (hmB : (bytes aB nrB.toBytes ⋆ RB) m)
    (herr0 : Q (0#64, ()) m)
    (hk : spA = spB → ((spA >>> 32) = 4#64 → nrA.sort_id.toNat = nrB.sort_id.toNat) →
      wp Γ Q X body m) :
    wp Γ Q X (.let_ ⟨.cmp .ne i64 .bool hm1, (.var spA, .var spB, ())⟩ fun p =>
      .jnz (.var p.1) (.ret (.imm 0, ()))
        (.group (sig := [[]]) (fun _ => .cons (fun _ => body) .nil) fun Js =>
         .let_ ⟨.lshr i64, (.var spA, .imm 32, ())⟩ fun p1 =>
         .let_ ⟨.cmp .eq i64 .bool hm2, (.var p1.1, .imm 4, ())⟩ fun p2 =>
         .jnz (.var p2.1)
           (.let_ ⟨.add i64, (.var aA, .imm 12, ())⟩ fun p3 => .load i32 (.var p3.1) fun ldA =>
            .let_ ⟨.add i64, (.var aB, .imm 12, ())⟩ fun p4 => .load i32 (.var p4.1) fun ldB =>
            .let_ ⟨.cmp .ne i32 .bool hm3, (.var ldA, .var ldB, ())⟩ fun p5 =>
            .jnz (.var p5.1) (.ret (.imm 0, ())) (.jump Js.1 ())) (.jump Js.1 ()))) m := by
  c0_hsplit_nobound; · c0_hfast_nogrp_nobound; exact herr0
  have hsp : spA = spB := hc; refine wp_join0_same ((spA >>> 32) = 4#64 →
    nrA.sort_id.toNat = nrB.sort_id.toNat) (fun _ harr => hk hsp harr) (fun _ hJ => ?_)
  c0_hsplit_nobound
  · refine wp_nr_ld_sort_id hmA (wp_nr_ld_sort_id hmB (wp_cmp_ne_var_ret0 herr0 fun heq => by
      c0_hfast_nogrp_nobound; exact hJ fun _ => congrArg BitVec.toNat heq))
  · c0_hfast_nogrp_nobound; exact hJ fun h4 => absurd h4 hc
local fc_recipe! fg := "c0_hfast_nogrp_nobound"
local fc_recipe! ld_nr (hm) := "
  first
  | refine wp_nr_ld_opar $hm ?_
  | refine wp_nr_ld_a1 $hm ?_
  | refine wp_nr_ld_sort_id $hm ?_
  | ((try c0_hfast_nogrp_nobound); first
    | refine wp_ld_nr_a0 $hm rfl ?_
    | refine wp_ld_nr_a1 $hm rfl ?_
    | refine wp_ld_nr_opar $hm rfl ?_
    | refine wp_ld_nr_sort_id $hm rfl ?_)"
local fc_recipe! guard_f (ret) := "
  first
  | refine wp_cmp_ne_var_ret0 $ret fun hc => ?_
  | refine wp_cmp_ne_ret0 $ret fun hc => ?_
  | refine wp_cmp_eq_ret0 $ret fun hc => ?_
  | refine wp_cmp_ult32_ret0 $ret fun hc => ?_
  | refine wp_cmp_uge64_ret0 $ret fun hc => ?_
  | (c0_hsplit_nobound
     · c0_hfast_nogrp_nobound; exact $ret)"
local fc_recipe! guard_t (ret) := "
  first
  | refine wp_cmp_ugt64_j_r $ret fun hc => ?_
  | (c0_hsplit_nobound
     rotate_left
     · c0_hfast_nogrp_nobound; exact $ret)"
local fc_recipe! jnz_or (hJ body) := "
  first
  | refine wp_jnz_eq_jump0 (fun hc => $hJ $body) fun _ => ?_
  | (c0_hsplit_nobound
     · c0_hfast_nogrp_nobound; exact $hJ $body)"
local fc_recipe! split1 := "
  first
  | refine wp_cmp_eq32_split (fun hc => ?_) (fun hc => ?_)
  | refine wp_cmp_ult32_split (fun hc => ?_) (fun hc => ?_)
  | c0_hsplit_nobound"

/-! ## 1. `cpc_term_is_closed` WP Proof (`ClosedContOk` Scratch Worklist Invariant) -/
private def ClosedContOk (d : DagView) (root : Nat) (stk : List (BitVec 32)) (sp : Nat) : Prop :=
  (∀ j < sp, (stk.getD j 0#32).toNat < d.nNodes) ∧
  ((∀ j < sp, DagTermIsClosed d (stk.getD j 0#32).toNat) → DagTermIsClosed d root)
private theorem closedContOk_init {d : DagView} {root : BitVec 32} {stk0 : List (BitVec 32)} (hlen :
    1 ≤ stk0.length) (hroot : root.toNat < d.nNodes) : ClosedContOk d root.toNat (stk0.set 0 root) 1
    := by
  have h0 : (stk0.set 0 root).getD 0 0#32 = root := cpc_list_getD_set_self stk0 root 0#32 (by omega)
  refine ⟨fun j hj => ?_, fun hall => ?_⟩
  · have : j = 0 := (by omega); subst this; rwa [h0]
  · have h := hall 0 (by decide); rwa [h0] at h
private theorem closedContOk_replace_top {d : DagView} {root sp sp' : Nat} {stk stk' : List (BitVec
    32)} (hcont : ClosedContOk d root stk (sp + 1)) (hle : sp ≤ sp') (hpres : ∀ j < sp, stk'.getD j
    0#32 = stk.getD j 0#32) (hbnd : ∀ j, sp ≤ j → j < sp' → (stk'.getD j 0#32).toNat < d.nNodes)
    (hstep : (∀ j, sp ≤ j → j < sp' → DagTermIsClosed d (stk'.getD j 0#32).toNat) → DagTermIsClosed
    d (stk.getD sp 0#32).toNat) : ClosedContOk d root stk' sp' :=
  ⟨fun j hj => if hlt : j < sp then (hpres j hlt).symm ▸ hcont.1 j (by omega) else hbnd j (by omega)
    hj, fun hall' => hcont.2 fun j hj => if hlt : j < sp then hpres j hlt ▸ hall' j (by omega) else
    (show j = sp by omega) ▸ hstep fun i _ hhi => hall' i hhi⟩
private theorem closedContOk_push1 {d : DagView} {root sp sp' : Nat} {stk : List (BitVec 32)} {c0 :
    BitVec 32} {c0U : UInt32} (hcont : ClosedContOk d root stk (sp + 1)) (hsp' : sp' = sp + 1) (hlen
    : sp < stk.length) (hc0Eq : c0 = c0U.toBitVec) (hc0Lt : c0U.toNat < d.nNodes) (hmk :
    DagTermIsClosed d c0U.toNat → DagTermIsClosed d (stk.getD sp 0#32).toNat) : ClosedContOk d root
    (stk.set sp c0) sp' := by
  subst hsp'; refine closedContOk_replace_top hcont (by omega)
    (fun j hj => cpc_list_getD_set_ne _ _ _ (by omega)) (fun j hlo hhi => by
      have hjEq : j = sp := by omega
      subst hjEq; rw [cpc_list_getD_set_self _ _ _ hlen, hc0Eq]; exact hc0Lt)
    (fun hcl => by
      have hc0 := hcl sp (Nat.le_refl _) (by omega)
      rw [cpc_list_getD_set_self _ _ _ hlen, hc0Eq] at hc0; exact hmk hc0)
private theorem closedContOk_push2 {d : DagView} {root sp sp' : Nat} {stk : List (BitVec 32)} {c0 c1
    : BitVec 32} {c0U c1U : UInt32} (hcont : ClosedContOk d root stk (sp + 1)) (hsp' : sp' = sp + 2)
    (hlen : sp + 2 ≤ stk.length) (hc0Eq : c0 = c0U.toBitVec) (hc1Eq : c1 = c1U.toBitVec) (hc0Lt :
    c0U.toNat < d.nNodes) (hc1Lt : c1U.toNat < d.nNodes) (hmk : DagTermIsClosed d c0U.toNat →
    DagTermIsClosed d c1U.toNat → DagTermIsClosed d (stk.getD sp 0#32).toNat) : ClosedContOk d root
    ((stk.set sp c0).set (sp + 1) c1) sp' := by
  subst hsp'; let stk2 := (stk.set sp c0).set (sp + 1) c1; have hgd0 : stk2.getD sp 0#32 = c0 := by
    dsimp only [stk2]
    rw [cpc_list_getD_set_ne _ _ _ (by omega), cpc_list_getD_set_self _ _ _ (by omega)]
  have hgd1 : stk2.getD (sp + 1) 0#32 = c1 := by
    dsimp only [stk2]; rw [cpc_list_getD_set_self _ _ _ (by simp; omega)]
  refine closedContOk_replace_top hcont (by omega)
    (fun j hj => by
      rw [cpc_list_getD_set_ne _ _ _ (by omega), cpc_list_getD_set_ne _ _ _ (by omega)])
    (fun j hlo hhi => by
      rcases (show j = sp ∨ j = sp + 1 by omega) with rfl | rfl
      · rw [hgd0, hc0Eq]; exact hc0Lt
      · rw [hgd1, hc1Eq]; exact hc1Lt)
    (fun hcl => by
      have hc0 := hcl sp (Nat.le_refl _) (by omega); have hc1 := hcl (sp + 1) (by omega) (by omega)
      rw [hgd0, hc0Eq] at hc0; rw [hgd1, hc1Eq] at hc1; exact hmk hc0 hc1)
private theorem closedContOk_push_pool {d : DagView} {root sp spC startK : Nat} {stk stkC : List
    (BitVec 32)} {tid : Nat} {wnr : NodeRec} (hcont : ClosedContOk d root stk (sp + 1)) (hskLe :
    startK ≤ wnr.a1.toNat) (hspC : spC = sp + (wnr.a1.toNat - startK)) (hpoolLe : wnr.a0.toNat +
    wnr.a1.toNat ≤ (d.poolForNode tid).size) (hpres : ∀ j < sp, stkC.getD j 0#32 = stk.getD j 0#32)
    (hpushed : ∀ i, startK ≤ i → i < wnr.a1.toNat → (hi : i < wnr.a1.toNat) → stkC.getD (sp + (i -
    startK)) 0#32 = (((d.poolForNode tid)[wnr.a0.toNat + i]'(by omega)).toBitVec)) (hchildLt : ∀ i,
    startK ≤ i → (hhi : i < wnr.a1.toNat) → ((d.poolForNode tid)[wnr.a0.toNat + i]'(by omega)).toNat
    < d.nNodes) (hmk : (∀ k, startK ≤ k → k < wnr.a1.toNat → ∀ c, (d.poolForNode tid)[wnr.a0.toNat +
    k]? = some c → DagTermIsClosed d c.toNat) → DagTermIsClosed d (stk.getD sp 0#32).toNat) :
    ClosedContOk d root stkC spC := by
  refine closedContOk_replace_top hcont (by omega) hpres
    (fun j hlo hhi => by
      have hiLt : startK + (j - sp) < wnr.a1.toNat := by omega
      have hidxEq : sp + ((startK + (j - sp)) - startK) = j := by omega
      have hgd := hpushed (startK + (j - sp)) (by omega) hiLt hiLt
      rw [hidxEq] at hgd; rw [hgd]; exact hchildLt _ (by omega) hiLt)
    (fun hclosedRange => hmk fun k hlo hhi c hcAt => by
      have hcEq : (d.poolForNode tid)[wnr.a0.toNat + k]'(by omega) = c := Option.some.inj
        ((Array.getElem?_eq_getElem (by omega)).symm.trans hcAt); have hgd := hpushed k hlo hhi hhi
      have hcl := hclosedRange (sp + (k - startK)) (by omega) (by omega); rwa [hgd, hcEq] at hcl)
private def ClosedPoolLoopInv (d : DagView) (scrBase : BitVec 64) (Rscr : Mem 64 → Prop) (stk : List
    (BitVec 32)) (sp1 capN startK tid : Nat) (wnr : NodeRec) (hpoolLe : wnr.a0.toNat + wnr.a1.toNat
    ≤ (d.poolForNode tid).size) (spC : BitVec 64) (kW : BitVec 32) (mI : Mem 64) : Prop :=
  startK ≤ kW.toNat ∧ kW.toNat ≤ wnr.a1.toNat ∧ spC.toNat = sp1 + (kW.toNat - startK) ∧ spC.toNat ≤
    capN ∧ ∃ stkC : List (BitVec 32), stkC.length = capN ∧ (array (t := i32) scrBase stkC ⋆ Rscr) mI
    ∧ (∀ j < sp1, stkC.getD j 0#32 = stk.getD j 0#32) ∧ (∀ i, startK ≤ i → i < kW.toNat → (hi : i <
    wnr.a1.toNat) → stkC.getD (sp1 + (i - startK)) 0#32 = (((d.poolForNode tid)[wnr.a0.toNat +
    i]'(by omega)).toBitVec))
private theorem closedPoolLoopInv_step {d : DagView} {scrBase : BitVec 64} {Rscr : Mem 64 → Prop}
    {stk stkC : List (BitVec 32)} {sp1 capN startK tid : Nat} {wnr : NodeRec} {hpoolLe :
    wnr.a0.toNat + wnr.a1.toNat ≤ (d.poolForNode tid).size} {spC spC' : BitVec 64} {kW kW' : BitVec
    32} {mI' : Mem 64} (hkLo : startK ≤ kW.toNat) (hkLt : kW.toNat < wnr.a1.toNat) (hspCEq :
    spC.toNat = sp1 + (kW.toNat - startK)) (hspCLt : spC.toNat < capN) (hkSucc : kW'.toNat =
    kW.toNat + 1) (hspCSucc : spC'.toNat = spC.toNat + 1) (hstkCLen : stkC.length = capN) (hmI' :
    (array (t := i32) scrBase (stkC.set spC.toNat (((d.poolForNode tid)[wnr.a0.toNat +
    kW.toNat]'(by omega)).toBitVec)) ⋆ Rscr) mI') (hpresC : ∀ j < sp1, stkC.getD j 0#32 = stk.getD j
    0#32) (hpushedC : ∀ i, startK ≤ i → i < kW.toNat → (hi : i < wnr.a1.toNat) → stkC.getD (sp1 + (i
    - startK)) 0#32 = (((d.poolForNode tid)[wnr.a0.toNat + i]'(by omega)).toBitVec)) :
    ClosedPoolLoopInv d scrBase Rscr stk sp1 capN startK tid wnr hpoolLe spC' kW' mI' := by
  refine ⟨(by omega), (by omega), (by omega), (by omega), _, (by simp [hstkCLen]), hmI',
    fun j hj => by rw [cpc_list_getD_set_ne _ _ _ (by omega)]; exact hpresC j hj,
    fun i hlo hhi hiA1 => by
      by_cases hilt : i < kW.toNat
      · rw [cpc_list_getD_set_ne _ _ _ (by omega)]; exact hpushedC i hlo hilt hiA1
      · have hiEq : i = kW.toNat := by omega
        subst hiEq; rw [show sp1 + (kW.toNat - startK) = spC.toNat by omega,
          cpc_list_getD_set_self _ _ _ (by omega)]⟩
private noncomputable abbrev closedPoolLoopExpr
    (nrAddr capArg scrArg pbaseArg sp1Arg : Arg Val i64) (skArg : Arg Val i32)
    (Jexit : Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i32]])
    (fun Js_2 =>
      .cons (fun p =>
        .let_ ⟨.add i64, (nrAddr, .imm 4, ())⟩ fun p_30 =>
        .load i32 (.var p_30.1) fun ld =>
        .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.2.1, .var ld, ())⟩ fun p_31 =>
        .jnz (.var p_31.1)
          (.let_ ⟨.cmp .uge i64 .bool rfl, (.var p.1, capArg, ())⟩ fun p_32 =>
           .jnz (.var p_32.1) (.ret (.imm 0, ()))
             (.let_ ⟨.mul i64, (.var p.1, .imm 4, ())⟩ fun p_33 =>
              .let_ ⟨.add i64, (scrArg, .var p_33.1, ())⟩ fun p_34 =>
              .load i32 nrAddr fun ld =>
              .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun p_35 =>
              .let_ ⟨.zext 32 64, (.var p.2.1, ())⟩ fun p_36 =>
              .let_ ⟨.add i64, (.var p_35.1, .var p_36.1, ())⟩ fun p_37 =>
              .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
                (pbaseArg, .var p_37.1, ()) fun p_38 =>
              .store (.var p_38.1) (.var p_34.1)
                (.let_ ⟨.add i64, (.var p.1, .imm 1, ())⟩ fun p_39 =>
                 .let_ ⟨.add i32, (.var p.2.1, .imm 1, ())⟩ fun p_40 =>
                 .jump Js_2.1 (.var p_39.1, .var p_40.1, ()))))
          (.jump Jexit (.var p.1, ())))
      .nil)
    fun Js => .jump Js.1 (sp1Arg, skArg, ())
private theorem wp_closed_pool_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {mL : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {in0Ptr certPtr workPtr capW sp1 : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    {wl : WorkLayout} {remScr root startK tid : Nat} {ws : CpcWork} {F : Mem 64 → Prop}
    {stk : List (BitVec 32)} {wnr : NodeRec}
    {nrAddr capArg scrArg pbaseArg sp1Arg : Arg Val i64} {skArg : Arg Val i32} {Jexit : Cont [i64]}
    (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (htidLt : tid < p.nodes.size + c.nodesX.size)
    (hnrAddr : nrAddr.val = rawNodeAddr in0Ptr certPtr in0 cert tid) (hcapArg : capArg.val = capW)
    (hscrArg : scrArg.val = workPtr + BitVec.ofNat 64 wl.scratchOff)
    (hpbaseArg : pbaseArg.val =
      rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ tid))
        in0Ptr certPtr in0 cert)
    (hsp1Arg : sp1Arg.val = sp1) (hskVal : skArg.val.toNat = startK)
    (hskLe : startK ≤ wnr.a1.toNat) (hsp1Le : sp1.toNat ≤ capW.toNat)
    (h4capFit : 4 * capW.toNat < 2 ^ 64) (hstkLen : stk.length = capW.toNat)
    (hmL : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stk ⋆
      cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr capW.toNat ws F) mL)
    (hcont1 : ClosedContOk ⟨p, c⟩ root stk (sp1.toNat + 1))
    (ha0Eq : (rawNodeRec in0 cert tid).a0 = wnr.a0.toBitVec)
    (ha1Eq : (rawNodeRec in0 cert tid).a1 = wnr.a1.toBitVec)
    (hpoolLeD : wnr.a0.toNat + wnr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode tid).size)
    (hret0 : ∀ {m' : Mem 64} {stk' : List (BitVec 32)}, stk'.length = capW.toNat →
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stk' ⋆
        cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr capW.toNat ws F) m' →
      Q (0#64, ()) m')
    (hJsp : ∀ xs mNext,
      (xs.1.toNat ≤ capW.toNat ∧ ∃ stkNext : List (BitVec 32), stkNext.length = capW.toNat ∧
        (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkNext ⋆
          cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr capW.toNat ws F) mNext ∧
        ClosedContOk ⟨p, c⟩ root stkNext xs.1.toNat) →
      Jexit xs mNext)
    (hchildLt : ∀ i, startK ≤ i → (hhi : i < wnr.a1.toNat) →
      (((⟨p, c⟩ : DagView).poolForNode tid)[wnr.a0.toNat + i]'(by omega)).toNat <
        (⟨p, c⟩ : DagView).nNodes)
    (hmk : (∀ k, startK ≤ k → k < wnr.a1.toNat → ∀ c0,
      ((⟨p, c⟩ : DagView).poolForNode tid)[wnr.a0.toNat + k]? = some c0 →
        DagTermIsClosed ⟨p, c⟩ c0.toNat) →
      DagTermIsClosed ⟨p, c⟩ (stk.getD sp1.toNat 0#32).toNat) :
    wp Γ Q X (closedPoolLoopExpr nrAddr capArg scrArg pbaseArg sp1Arg skArg Jexit) mL := by
  dsimp only [Arg.val] at hcapArg hscrArg; refine wp_loop_inv_mu (ts := [i64, i32])
    (fun ⟨spC, kW, ⟨⟩⟩ mI =>
      ClosedPoolLoopInv ⟨p, c⟩ (workPtr + BitVec.ofNat 64 wl.scratchOff)
        (cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr capW.toNat ws F)
        stk sp1.toNat capW.toNat startK tid wnr hpoolLeD spC kW mI)
    (fun ⟨_, kW, ⟨⟩⟩ => wnr.a1.toNat - kW.toNat) (fun _ hJI => by
      c0_hfast_nogrp_nobound; rw [hsp1Arg]; exact hJI (sp1, skArg.val, ()) mL
        ⟨by rw [hskVal]; exact Nat.le_refl _, by rw [hskVal]; exact hskLe,
         by rw [hskVal]; omega, hsp1Le, stk, hstkLen, hmL, fun _ _ => rfl,
         fun _ h1 h2 _ => by rw [hskVal] at h2; omega⟩)
    (fun _ ⟨spC, kW, ⟨⟩⟩ mI
      ⟨hkLo, hkLe, hspCEq, hspCLe, stkC, hstkCLen, hmI, hpresC, hpushedC⟩ ihI => ?_)
  dsimp (config := { zeta := false }) only [Blocks.get_here]
  rcases cpcWorkRestFrame_node hctx htidLt hmI with ⟨_, _, _, hmNodeI⟩; c0_hfast_nogrp_nobound
  refine wp_ld_nr_a1 hmNodeI (by dsimp only [Arg.val] at hnrAddr ⊢; rw [hnrAddr]; rfl) ?_
  frecipe split1
  · have hkLt : kW.toNat < wnr.a1.toNat := by
      have h1 : kW.toNat < (rawNodeRec in0 cert tid).a1.toNat := hc
      rwa [ha1Eq, UInt32.toNat_toBitVec] at h1
    frecipe guard_f (hret0 hstkCLen hmI); have hspCLtCap : spC.toNat < capW.toNat := by
      have h1 : ¬ capW.toNat ≤ spC.toNat := by dsimp only [Arg.val] at hc; rwa [hcapArg] at hc
      omega
    rcases cpcWorkRestFrame_node hctx htidLt hmI with ⟨_, _, hmDagI0, hmNodeI0⟩
    c0_hfast_nogrp_nobound; refine wp_ld_nr_a0 hmNodeI0 hnrAddr ?_
    c0_hfast_nogrp_nobound
    refine wp_call_rd_pool_at hRd32 hctx hmDagI0 hpbaseArg (idx := wnr.a0.toNat + kW.toNat)
      ((cpc_bv64_sw_add_toNat _ _).trans (by rw [ha0Eq, UInt32.toNat_toBitVec])) (by omega) ?_
    refine wp_store_array32 hmI (i := spC.toNat)
      (by dsimp only [Arg.val]; rw [hscrArg]
          exact congrArg (_ + ·) (cpc_bv64_mul4_eq_ofNat (by omega)))
      (by omega) fun mI' hmI' => ?_
    have hkSucc : (kW + (1 : Val i32)).toNat = kW.toNat + 1 := by
      have := wnr.a1.toBitVec.isLt
      exact cpc_bv32_succ_val_toNat (by change wnr.a1.toNat < 2 ^ 32 at this; omega)
    have hspCSucc := bv64_add1_val_toNat (x := spC) (by omega)
    c0_hfast_nogrp_nobound; exact ihI (spC + (1 : Val i64), kW + (1 : Val i32), ()) mI'
      (by dsimp only; rw [hkSucc]; omega)
      (closedPoolLoopInv_step hkLo hkLt hspCEq hspCLtCap hkSucc hspCSucc hstkCLen hmI'
        hpresC hpushedC)
  · have hkGe : wnr.a1.toNat ≤ kW.toNat := by
      have h1 : ¬ kW.toNat < (rawNodeRec in0 cert tid).a1.toNat := hc
      rw [ha1Eq] at h1; exact Nat.le_of_not_lt h1
    c0_hfast_nogrp_nobound; exact hJsp (spC, ()) mI ⟨hspCLe, stkC, hstkCLen, hmI,
      closedContOk_push_pool (spC := spC.toNat) hcont1 hskLe (by omega) hpoolLeD hpresC
        (fun i h1 _ h3 => hpushedC i h1 (by omega) h3) hchildLt hmk⟩
public theorem cpc_term_is_closed_wp (Γ : Env) (hVar : Γ.Has "cpc_node_is_var_sym"
    cpcNodeIsVarSymSpec) (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hPoolBase : Γ.Has
    "cpc_node_pool_base" cpcNodePoolBaseSpec) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) : ∀ xs m Q
    X, cpcTermIsClosedSpec xs m Q X → Func.wp Γ cpc_term_is_closed_body xs m Q X := by
  rintro ⟨workPtr, rootTid, ⟨⟩⟩ m Q X ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom,
    c, allSorts, allSyms, allNodes, ws, F, hctx, hwFit, hwlLe, hstEq, hrootLt, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; rcases cpc_workScratch_setup hctx hwlLe hstEq with
    ⟨_, hstIn0, hstCert, hstWorkLen, _, hstScrOff, _, _, hremLt64, hcapNat, _⟩
  let capW : BitVec 64 := (workLen - BitVec.ofNat 64 wl.scratchOff) >>> (2 : Val i64)
  change capW.toNat = remScr / 4 at hcapNat; rcases cpcWork_focus_state hm with ⟨_, hmSt0⟩
  unfold Func.wp cpc_term_is_closed_body; refine wp_load_state_0 hmSt0 rfl ?_; rw [hstIn0]
  refine wp_st_ld_u64 16 hmSt0 (by decide) ws.state.slice_cert_ptr ?_; rw [hstCert]
  refine wp_st_ld_u64 40 hmSt0 (by decide) ws.state.slice_work_len ?_; rw [hstWorkLen]
  refine wp_st_ld_u64 72 hmSt0 (by decide) ws.state.slice_scratch_off ?_; rw [hstScrOff]
  frecipe guard_f (hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide)))
  clear hmSt0; have hcapGe8 : 8 ≤ capW.toNat := Nat.le_of_not_lt hc
  have h4capLe : 4 * capW.toNat ≤ remScr := (by omega); have hremLe64 := Nat.le_of_lt hremLt64
  obtain ⟨stk0, hstk0Len, hmScr0⟩ := cpcWork_carve_scratch32 h4capLe hremLe64 hm; clear hm
  let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  let Rscr := cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr capW.toNat ws F
  have hret0 : ∀ {m' : Mem 64} {stk : List (BitVec 32)}, stk.length = capW.toNat →
      (array (t := i32) scrBase stk ⋆ Rscr) m' → Q (0#64, ()) m' := fun hlen hm' =>
    hQ 0#64 _ (Or.inl rfl) (cpcWork_restore_scratch32 h4capLe hremLe64 hlen hm')
      (fun h => absurd h (by decide))
  rcases cpcWorkRestFrame_state hmScr0 with ⟨_, hmStInit⟩
  refine wp_st_ld_u64 72 hmStInit (by decide) ws.state.slice_scratch_off ?_
  rw [hstScrOff]; clear hmStInit; c0_hfast_nogrp_nobound
  refine wp_store_array32 hmScr0 (i := 0) (by dsimp [Arg.val]) (by omega) fun m1 hmScr1 => ?_
  clear hmScr0; rcases cpcWorkRestFrame_state hmScr1 with ⟨_, hmSt1⟩
  refine wp_st_ld_u32 108 hmSt1 (by decide) ws.state.slice_total_nodes ?_; clear hmSt1
  c0_hfast_nogrp_nobound; refine wp_loop_inv_mu (ts := [i64, i64])
    (fun ⟨sp, _, ⟨⟩⟩ mL => sp.toNat ≤ capW.toNat ∧
      ∃ stk : List (BitVec 32), stk.length = capW.toNat ∧ (array (t := i32) scrBase stk ⋆ Rscr) mL ∧
        ClosedContOk d rootTid.toNat stk sp.toNat)
    (fun ⟨_, budget, ⟨⟩⟩ => budget.toNat) (fun J hJ => by
      frecipe fg; exact hJ (1#64, _, ()) m1 ⟨(by show 1 ≤ capW.toNat; omega), stk0.set 0 rootTid,
        (by simp [hstk0Len]), hmScr1, closedContOk_init (by omega) hrootLt⟩)
    (fun J ⟨sp, budget, ⟨⟩⟩ mL ⟨hspLeCap, stk, hstkLen, hmL, hcont⟩ ih => ?_)
  (try dsimp (config := { zeta := false }) only [Blocks.get]); refine wp_join0_same_unit
    (fun _ => by
      (try dsimp (config := { zeta := false }) only [Blocks.get])
      c0_hfast_nobound
      · have hz : sp.toNat = 0 := by wnf_omega
        exact hQ 1#64 mL (Or.inr rfl) (cpcWork_restore_scratch32 h4capLe hremLe64 hstkLen hmL)
          fun _ => hcont.2 fun j hj => absurd (hz ▸ hj) (Nat.not_lt_zero _)
      · exact hret0 hstkLen hmL)
    (fun _ hJexit => ?_)
  frecipe guard_t hJexit; have hspPos : 0 < sp.toNat := hc
  frecipe guard_t hJexit; have hbudPos : 0 < budget.toNat := hc
  have hworkLt64 : workLen.toNat < 2 ^ 64 := workLen.isLt; let sp1 : BitVec 64 := sp - (1 : Val i64)
  let bud1 : BitVec 64 := budget - (1 : Val i64); have hsp1Nat : sp1.toNat = sp.toNat - 1 := by
    change (sp - 1#64).toNat = _; rw [bv64_sub_toNat (by show 1 ≤ sp.toNat; omega)]; rfl
  have hbud1Nat : bud1.toNat = budget.toNat - 1 := by
    change (budget - 1#64).toNat = _; rw [bv64_sub_toNat (by show 1 ≤ budget.toNat; omega)]; rfl
  have hsp1LtLen : sp1.toNat < stk.length := by omega
  have hspEqSucc : sp.toNat = sp1.toNat + 1 := by omega
  have hcont1 : ClosedContOk d rootTid.toNat stk (sp1.toNat + 1) := hspEqSucc ▸ hcont
  c0_hfast_nogrp_nobound
  refine wp_load_array32 hmL (i := sp1.toNat) (congrArg (scrBase + ·) (cpc_bv64_mul4_eq_ofNat
    (by change 4 * sp1.toNat < 2 ^ 64; omega))) hsp1LtLen ?_; let tidW := stk[sp1.toNat]'hsp1LtLen
  have htidGetD : stk.getD sp1.toNat 0#32 = tidW := list_getD_eq_getElem stk 0#32 hsp1LtLen
  have htidLt : tidW.toNat < p.nodes.size + c.nodesX.size := by
    have h1 := hcont1.1 sp1.toNat (Nat.lt_succ_self _); rwa [htidGetD] at h1
  rcases cpcWorkRestFrame_dag hmL with ⟨RdagL, hmDagL⟩
  c0_hfast_nogrp_nobound; refine wp_call_is_var_sym_ctx hVar hctx hmDagL rfl rfl htidLt rfl ?_
  frecipe guard_f (hret0 hstkLen hmL); have hnotVar : dagIsVarSymNodeB d tidW.toNat = false :=
    Bool.eq_false_iff.mpr fun hv => absurd (hv ▸ hc) (by decide)
  c0_hfast_nogrp_nobound
  refine wp_call_node_addr_ctx hAddr hctx hmDagL rfl rfl htidLt rfl fun wnr _ hwnr hmNode => ?_
  let nr := rawNodeRec in0 cert tidW.toNat
  have hnb := nodeRec_bounds_of_rawDagCtx hctx htidLt hwnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, hInl1B, hInl2B, hPoolB, _, _,
    hAppB⟩; rcases cpc_raw_op_ar_decode hopEq harEq with ⟨_, hopIff, harIff⟩
  frecipe ld_nr hmNode; frecipe ld_nr hmNode; frecipe guard_f (hret0 hstkLen hmL)
  have hnotForall : wnr.op ≠ NodeOp.forallOp.toUInt16 := fun he => hc ((hopIff _).mpr he)
  frecipe guard_f (hret0 hstkLen hmL)
  have hnotExists : wnr.op ≠ NodeOp.existsOp.toUInt16 := fun he => hc ((hopIff _).mpr he)
  let Psp : Tup Val [i64] → Mem 64 → Prop := fun ⟨spNext, ⟨⟩⟩ mNext => spNext.toNat ≤ capW.toNat ∧
    ∃ stkNext : List (BitVec 32), stkNext.length = capW.toNat ∧ (array (t := i32) scrBase stkNext ⋆
      Rscr) mNext ∧ ClosedContOk d rootTid.toNat stkNext spNext.toNat
  c0_hfast_nogrp_nobound; refine LeanQbe.T.wp_join_group Psp
    (fun _ ⟨spNext, ⟨⟩⟩ mNext hP => by
      (try dsimp (config := { zeta := false }) only [Blocks.get])
      c0_hfast_nogrp_nobound; exact ih (spNext, bud1, ()) mNext (by dsimp only; omega) hP)
    (fun _ hJsp => ?_)
  frecipe split1
  · have har1 : wnr.ar = .inline1 := (harIff .inline1).mp hc
    have ha0Lt : wnr.a0.toNat < d.nNodes := Nat.lt_trans (hInl1B har1).1 htidLt
    frecipe guard_f (hret0 hstkLen hmL)
    have hsp1LtCap : sp1.toNat < capW.toNat := Nat.lt_of_not_ge hc; frecipe ld_nr hmNode
    refine wp_store_array32 hmL (i := sp1.toNat) (congrArg (scrBase + ·) (cpc_bv64_mul4_eq_ofNat
      (by change 4 * sp1.toNat < 2 ^ 64; omega))) (by omega) fun mL' hmL' => ?_
    have hsp1Succ := bv64_add1_val_toNat (x := sp1) (by omega)
    c0_hfast_nogrp_nobound
    exact hJsp (sp1 + (1 : Val i64), ()) mL' ⟨(by rw [hsp1Succ]; omega), stk.set sp1.toNat nr.a0,
      (by simp [hstkLen]), hmL',
      closedContOk_push1 hcont1 hsp1Succ hsp1LtLen ha0Eq ha0Lt fun hc0 => by
        rw [htidGetD]
        exact DagTermIsClosed.mk htidLt hwnr hnotVar hnotForall hnotExists (fun _ => hc0)
          (fun h _ => by rw [har1] at h; cases h) (fun h _ => by rw [har1] at h; cases h)
          (fun h _ => by rw [har1] at h; cases h) (fun h => by rw [har1] at h; cases h)
          (fun h => by rw [har1] at h; cases h)⟩
  · have hneInl1 : wnr.ar ≠ .inline1 := fun he => hc ((harIff .inline1).mpr he)
    refine wp_peel_p_i64 hJsp fun _ hJsp2 => ?_
    frecipe split1
    · have har2 : wnr.ar = .inline2 := (harIff .inline2).mp hc
      refine wp_peel_p_i64 hJsp2 fun _ hJsp2T => ?_
      frecipe split1
      · have hopT : wnr.op = NodeOp.dtTester.toUInt16 := (hopIff _).mp hc
        have ha1Lt : wnr.a1.toNat < d.nNodes := (hInl2B har2).elim (fun h => Nat.lt_trans h.2.2.2
          htidLt) (fun h => absurd hopT h.1)
        frecipe guard_f (hret0 hstkLen hmL)
        have hsp1LtCap : sp1.toNat < capW.toNat := Nat.lt_of_not_ge hc; frecipe ld_nr hmNode
        refine wp_store_array32 hmL (i := sp1.toNat) (congrArg (scrBase + ·)
          (cpc_bv64_mul4_eq_ofNat (by change 4 * sp1.toNat < 2 ^ 64; omega))) (by omega)
          fun mL' hmL' => ?_
        have hsp1Succ := bv64_add1_val_toNat (x := sp1) (by omega)
        c0_hfast_nogrp_nobound
        exact hJsp2T (sp1 + (1 : Val i64), ()) mL' ⟨(by rw [hsp1Succ]; omega), stk.set sp1.toNat
          nr.a1, (by simp [hstkLen]), hmL',
          closedContOk_push1 hcont1 hsp1Succ hsp1LtLen ha1Eq ha1Lt fun hc1 => by
            rw [htidGetD]; exact DagTermIsClosed.mk htidLt hwnr hnotVar hnotForall hnotExists
              (fun h => by rw [har2] at h; cases h) (fun _ _ => hc1)
              (fun _ hne => absurd hopT hne) (fun _ hne => absurd hopT hne)
              (fun h => by rw [har2] at h; cases h) (fun h => by rw [har2] at h; cases h)⟩
      · have hopNT : wnr.op ≠ NodeOp.dtTester.toUInt16 := fun he => hc ((hopIff _).mpr he)
        have ha01Lt : wnr.a0.toNat < d.nNodes ∧ wnr.a1.toNat < d.nNodes := (hInl2B har2).elim (fun h
          => absurd h.1 hopNT) (fun h => ⟨Nat.lt_trans h.2.1 htidLt, Nat.lt_trans h.2.2 htidLt⟩)
        frecipe guard_f (hret0 hstkLen hmL)
        have hsp1Add1 := bv64_add1_val_toNat (x := sp1) (by omega)
        have hsp1Add2 := bv64_add2_val_toNat (x := sp1) (by omega)
        have hsp2LeCap : sp1.toNat + 2 ≤ capW.toNat := by
          change ¬ capW.toNat < _ at hc; have h1 : BitVec.toNat (1 : BitVec 64) = 1 := rfl
          have h2 : BitVec.toNat (2 : BitVec 64) = 2 := rfl; rw [h1, h2] at hc; omega
        frecipe ld_nr hmNode; refine wp_store_array32 hmL (i := sp1.toNat) (congrArg (scrBase + ·)
          (cpc_bv64_mul4_eq_ofNat (by change 4 * sp1.toNat < 2 ^ 64; omega))) (by omega)
          fun mL1 hmL1 => ?_
        rcases cpcWorkRestFrame_node hctx htidLt hmL1 with ⟨_, _, _, hmNode1⟩; frecipe ld_nr hmNode1
        refine wp_store_array32 hmL1 (i := sp1.toNat + 1) (congrArg (scrBase + ·)
          ((cpc_bv64_mul4_eq_ofNat (by dsimp only [Arg.val, lift2]; rw [hsp1Add1]; omega)).trans
            (by dsimp only [Arg.val, lift2]; rw [hsp1Add1])))
          (by simp [hstkLen]; omega) fun mL2 hmL2 => ?_
        c0_hfast_nogrp_nobound
        exact hJsp2T (sp1 + (2 : Val i64), ()) mL2 ⟨(by rw [hsp1Add2]; exact hsp2LeCap), _,
          (by simp [hstkLen]), hmL2, closedContOk_push2 hcont1 hsp1Add2 (by omega) ha0Eq ha1Eq
          ha01Lt.1 ha01Lt.2
          fun hc0 hc1 => by
            rw [htidGetD]; exact DagTermIsClosed.mk htidLt hwnr hnotVar hnotForall hnotExists
              (fun h => by rw [har2] at h; cases h) (fun _ he => absurd he hopNT)
              (fun _ _ => hc0) (fun _ _ => hc1)
              (fun h => by rw [har2] at h; cases h) (fun h => by rw [har2] at h; cases h)⟩
    · have hneInl2 : wnr.ar ≠ .inline2 := fun he => hc ((harIff .inline2).mpr he)
      refine wp_peel_p_i64 hJsp2 fun _ hJsp3 => ?_
      frecipe split1
      · have harA : wnr.ar = .symApp := (harIff .symApp).mp hc
        rcases hAppB harA with ⟨_, ha1Ge2, hpoolLe, hchildrenA⟩
        have hpoolLeD : wnr.a0.toNat + wnr.a1.toNat ≤ (d.poolForNode tidW.toNat).size := hpoolLe
        frecipe fg; refine wp_call_pool_base_ctx hPoolBase tidW.toNat hctx hmDagL rfl rfl rfl ?_
        exact wp_closed_pool_loop (capW := capW) (sp1 := sp1) hRd32 hctx htidLt rfl rfl rfl rfl rfl
          (startK := 1) rfl (by omega) (by omega) (by omega) hstkLen hmL hcont1 ha0Eq ha1Eq
          hpoolLeD hret0 hJsp3
          (fun i hlo hhi => by
            have h1 := (hchildrenA (by omega)).2 (i - 1) (by omega) (by omega)
            have hEq : (d.poolForNode tidW.toNat)[wnr.a0.toNat + 1 + (i - 1)]'(by omega) =
                (d.poolForNode tidW.toNat)[wnr.a0.toNat + i]'(by omega) := by congr 1; omega
            exact Nat.lt_trans (hEq ▸ h1) htidLt)
          (fun hargs => by
            rw [htidGetD]; exact DagTermIsClosed.mk htidLt hwnr hnotVar hnotForall hnotExists
              (fun h => by rw [harA] at h; cases h) (fun h _ => by rw [harA] at h; cases h)
              (fun h _ => by rw [harA] at h; cases h) (fun h _ => by rw [harA] at h; cases h)
              (fun _ => hargs) (fun h => by rw [harA] at h; cases h))
      · have hneApp : wnr.ar ≠ .symApp := fun he => hc ((harIff .symApp).mpr he)
        refine wp_peel_p_i64 hJsp3 fun _ hJsp4 => ?_
        frecipe split1
        · have harP : wnr.ar = .pooled := (harIff .pooled).mp hc
          rcases hPoolB harP with ⟨hpoolLe, hpCases⟩
          have hpoolLeD : wnr.a0.toNat + wnr.a1.toNat ≤ (d.poolForNode tidW.toNat).size := hpoolLe
          frecipe fg; refine wp_call_pool_base_ctx hPoolBase tidW.toNat hctx hmDagL rfl rfl rfl ?_
          let startK : Nat := if wnr.op == NodeOp.dtUpdater.toUInt16 then 1 else 0
          c0_hfast_nogrp_nobound; refine wp_join_same (ts := [i32])
            (fun ⟨skW, ⟨⟩⟩ => skW.toNat = startK ∧ startK ≤ wnr.a1.toNat)
            (fun _ ⟨skW, ⟨⟩⟩ ⟨hskVal, hskLeA1⟩ => ?_) (fun _ hJsk => by
              frecipe split1
              · have hopU : wnr.op = NodeOp.dtUpdater.toUInt16 := (hopIff _).mp hc
                have hsk1 : startK = 1 := by simp [startK, hopU]
                have ha13 : 1 ≤ wnr.a1.toNat :=
                  hpCases.elim (fun h => by have := h.2.2.1; omega) (fun h => absurd hopU h.1)
                c0_hfast_nogrp_nobound; exact hJsk (1#32, ()) ⟨hsk1.symm, hsk1 ▸ ha13⟩
              · have hnotU : wnr.op ≠ NodeOp.dtUpdater.toUInt16 := fun he => hc ((hopIff _).mpr he)
                have hsk0 : startK = 0 := by
                  simp [startK, Bool.eq_false_iff.mpr fun h => hnotU (beq_iff_eq.mp h)]
                c0_hfast_nogrp_nobound; exact hJsk (0#32, ()) ⟨hsk0.symm, (by omega)⟩)
          (try dsimp (config := { zeta := false }) only [Blocks.get])
          exact wp_closed_pool_loop (capW := capW) (sp1 := sp1) hRd32 hctx htidLt rfl rfl rfl rfl
            rfl hskVal hskLeA1 (by omega) (by omega) hstkLen hmL hcont1 ha0Eq ha1Eq hpoolLeD
            hret0 hJsp4
            (fun i hlo hhi => by
              rcases hpCases with ⟨hopU, _, _, hupdB⟩ | ⟨_, _, hgenB⟩
              · have hsk1 : startK = 1 := by simp [startK, hopU]
                rcases hupdB (by omega) (by omega) (by omega) with ⟨_, hb1, hb2⟩
                rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
                · exact Nat.lt_trans hb1 htidLt
                · exact Nat.lt_trans hb2 htidLt
              · exact Nat.lt_trans (hgenB i hhi (by omega)) htidLt)
            (fun hpargs => by
              rw [htidGetD]
              exact DagTermIsClosed.mk htidLt hwnr hnotVar hnotForall hnotExists (fun h => absurd h
                hneInl1) (fun h _ => absurd h hneInl2) (fun h _ => absurd h hneInl2) (fun h _ =>
                absurd h hneInl2) (fun h => absurd h hneApp) (fun _ => hpargs))
        · have hnePool : wnr.ar ≠ .pooled := fun he => hc ((harIff .pooled).mpr he)
          c0_hfast_nogrp_nobound
          exact hJsp4 (sp1, ()) mL ⟨(by omega), stk, hstkLen, hmL, closedContOk_replace_top hcont1
            (Nat.le_refl _) (fun _ _ => rfl)
            (fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1)) (fun _ => by
              rw [htidGetD]
              exact DagTermIsClosed.mk htidLt hwnr hnotVar hnotForall hnotExists (fun h => absurd
                h hneInl1) (fun h _ => absurd h hneInl2) (fun h _ => absurd h hneInl2) (fun h _
                => absurd h hneInl2) (fun h => absurd h hneApp) (fun h => absurd h hnePool))⟩
/-! ## 2. `cpc_check_dt_quant` WP Proof (`cpcCheckDtQuantSpec`) -/
private theorem step_arg0_eq_of_bv {cert : List UInt8} {a0 q : UInt32} {w1 w2 : Nat}
    {v : BitVec 32} (ha0 : a0 = UInt32.ofNat (u32AtBytes cert w1)) (hw : w1 = w2)
    (heq : BitVec.ofNat 32 (u32AtBytes cert w2) = v) (hv : v.toNat = q.toNat) : a0 = q := by
  rw [ha0, hw]; apply UInt32.toNat_inj.mp; have h2 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)] at h2
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]; exact h2.trans hv
private theorem wp_rd_step_word {rs : List Ty} {Γ : Env} {Q' : Post rs} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {certPtr stepBase : BitVec 64} {cert : List UInt8}
    {stepWordOff w : Nat} {R : Mem 64 → Prop} {aBase aWord : Arg Val i64}
    {k : Tup Val [i32] → Expr Val Cont rs} (hbase : aBase.val = stepBase)
    (hstepBase4 : stepBase = certPtr + BitVec.ofNat 64 (4 * stepWordOff))
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64) (hmCert : (bytes certPtr cert ⋆ R) m)
    (hbnd : 4 * (stepWordOff + w) + 4 ≤ cert.length) (hword : aWord.val.toNat = w)
    (hk : wp Γ Q' X (k (BitVec.ofNat 32 (u32AtBytes cert (stepWordOff + w)), ())) m) :
    wp Γ Q' X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, aWord, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hRd32
  exact ⟨certPtr, cert, stepWordOff, R, hbase.trans hstepBase4, hcertFit,
    by rwa [hword], hmCert, by rwa [hword]⟩
private theorem wp_call_subst_iter {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hSubst : Γ.Has "cpc_check_subst_iter" cpcCheckSubstIterSpec)
    {in0Ptr in0Len certPtr certLen workPtr workLen stepBase : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {ws : CpcWork} {F : Mem 64 → Prop}
    {aWork aBase aTidx : Arg Val i64} {aQ aInst : Arg Val i32}
    {qN instN tidxN : Nat} {wqnr : NodeRec} {targs : List UInt32}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hwFit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hwlLe : (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat)
    (hstEq : ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
      p c ws.state.cur_depth)
    (hstepBase : stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (haW : aWork.val = workPtr) (haB : aBase.val = stepBase)
    (haQ : aQ.val.toNat = qN) (haI : aInst.val.toNat = instN) (haT : aTidx.val.toNat = tidxN)
    (hqL : qN < p.nodes.size + c.nodesX.size) (hiL : instN < p.nodes.size + c.nodesX.size)
    (hwq : (⟨p, c⟩ : DagView).nodeRec? qN = some wqnr) (har : wqnr.ar = .pooled)
    (hqop : wqnr.op = NodeOp.forallOp.toUInt16 ∨ wqnr.op = NodeOp.existsOp.toUInt16)
    (hge : 2 ≤ wqnr.a1.toNat)
    (hbnd : 4 * (c.header.layout.stepOff / 4 + tidxN + (wqnr.a1.toNat - 1)) ≤ cert.length)
    (ht : targs = ((List.range (wqnr.a1.toNat - 1)).map fun j =>
      UInt32.ofNat (u32AtBytes cert (c.header.layout.stepOff / 4 + tidxN + j))))
    (hk : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F)
        m' → (r = 1#64 → DagQuantSubstOk ⟨p, c⟩ qN instN targs) → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i32, i64, i64]) (bs := [i64]) "cpc_check_subst_iter"
      (aWork, aQ, aInst, aBase, aTidx, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haW, haB]; apply hSubst
  refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts, allSyms,
    allNodes, ws, wqnr, targs, F, hctx, hwFit, hwlLe, hstEq, hstepBase, by rwa [haQ],
    by rwa [haI], by rwa [haQ], har, hqop, hge, by rwa [haT], by rwa [haT], hm, ?_⟩
  rw [haQ, haI]; exact hk

public theorem cpc_check_dt_quant_wp (Γ : Env) (hSplit : Γ.Has "cpc_check_dt_split"
    cpcCheckDtSplitSpec) (hCore : Γ.Has "cpc_check_dt_core" cpcCheckDtCoreSpec) (hCycle : Γ.Has
    "cpc_check_dt_cycle" cpcCheckDtCycleSpec) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr :
    Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hSubst : Γ.Has "cpc_check_subst_iter"
    cpcCheckSubstIterSpec) (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec) (hUnwrap : Γ.Has
    "cpc_unwrap_not" cpcUnwrapNotSpec) : ∀ xs m Q X, cpcCheckDtQuantSpec xs m Q X → Func.wp Γ
    cpc_check_dt_quant_body xs m Q X := by
  rintro ⟨workPtr, stepBase, pos, ⟨⟩⟩ m Q X ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert,
    p, rom, c, allSorts, allSyms, allNodes, stepIdx, ws, s, premTerms, F, hstepBase, hactOrig, hm,
    hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  have hactCopy := hactOrig; rcases rawStepRuleActiveCtx_unpack hactOrig with
    ⟨_, hcertFit, _, _, _, _, _, hstIn0, hstCert, _, hstFactOff, _, _, hstepLeFact,
     hstepMod4, hshEnd, hnextEnd, hhdrMatch, hpremSz, hargSz, hpremAt, hargAt⟩
  rcases hactOrig with ⟨hctx, hwFit, hwlLe, hstEq, _, _, _, hfactBnd, _, _, _, _,
    hconclLtH, hresPrems⟩
  have hinv := rawDagCtx_inv hctx
  have hconclLt : s.header.concl.toNat < p.nodes.size + c.nodesX.size := by
    have := hinv.2.2.2.2.2.2.1; have := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let stepOff := c.header.layout.stepOff; let stepWordOff := stepOff / 4
  let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  let opcW : BitVec 32 := sh.opc_flags &&& 0xFFFF#32; rcases cpc_stepHdr_opc_props hhdrMatch with
    ⟨hconclBv, hnpBv, hnaBv, _, hopcLt16, hopcEq, hopcIff⟩
  have hstepBase4 : stepBase = certPtr + BitVec.ofNat 64 (4 * stepWordOff) := by
    rw [hstepBase]; congr 1; congr 1; dsimp [stepWordOff, stepOff]; omega
  let Rbuf : Mem 64 → Prop := CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F
  have hmBuf : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rbuf) m := by fperm hm
  have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ Rbuf)) m := by fperm hm
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat) hshEnd (by omega) hmCert
  rcases cpcWork_focus_state hm with ⟨_, hmSt⟩; rcases cpcWork_focus_fact hm with ⟨_, hmFact⟩
  have hstepWords32 : c.header.stepWords.toNat < 2 ^ 32 := c.header.stepWords.toBitVec.isLt
  have hshAddr : stepBase + (pos <<< (2 : BitVec 64)) = certPtr + BitVec.ofNat 64 (stepOff + 4 *
      pos.toNat) := by
    rw [hstepBase, show pos <<< (2 : BitVec 64) = pos <<< 2#64 from rfl, bv64_shl2_eq (by omega),
      ptr_add_ofNat_assoc]
  unfold Func.wp cpc_check_dt_quant_body; refine wp_load_state_0 hmSt rfl ?_; rw [hstIn0]
  refine wp_st_ld_u64 16 hmSt (by decide) ws.state.slice_cert_ptr ?_; rw [hstCert]
  have hshLen : sh.toBytes.length = 16 := sh.toBytes_length
  frecipe fg; refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr (by rw [hshLen]; decide)
    (by rw [hshLen]; decide) sh.slice_opc_flags ?_
  frecipe fg; refine wp_load_bytes_off 4 rfl (by decide) hmSh (congrArg (· + 4#64) hshAddr)
    (by rw [hshLen]; decide) (by rw [hshLen]; decide) sh.slice_concl ?_
  frecipe fg; refine wp_load_bytes_off 8 rfl (by decide) hmSh (congrArg (· + 8#64) hshAddr)
    (by rw [hshLen]; decide) (by rw [hshLen]; decide) sh.slice_n_prem ?_
  frecipe fg; refine wp_load_bytes_off 12 rfl (by decide) hmSh (congrArg (· + 12#64) hshAddr)
    (by rw [hshLen]; decide) (by rw [hshLen]; decide) sh.slice_n_arg ?_
  frecipe fg; refine wp_join0_same (s.header.opc = StepOp.dtSplit.toUInt16 ∨ s.header.opc =
    StepOp.dtTesterSplit.toUInt16)
    (fun _ hsplitOpc => by
      (try dsimp (config := { zeta := false }) only [Blocks.get]); c0_hfast_nogrp_nobound
      apply wp_call_of_spec; dsimp only [vals]; apply hSplit
      refine ⟨in0, cert, p, rom, c, allSorts, allSyms, allNodes, Rbuf, hctx,
        by rw [hconclBv]; exact hconclLt, hmBuf, fun r hr01 hrOk => ?_⟩
      c0_hfast_nogrp_nobound; exact hQ r m hr01 hm fun h1 =>
        Or.inl ⟨hsplitOpc, by rw [hconclBv] at hrOk; exact hrOk h1⟩)
    (fun _ hJsplit => ?_)
  frecipe jnz_or hJsplit (Or.inl ((hopcIff _).mp hc))
  frecipe jnz_or hJsplit (Or.inr ((hopcIff _).mp hc))
  frecipe fg; refine wp_join0_same (s.header.opc = StepOp.dtClash.toUInt16 ∨ s.header.opc =
    StepOp.dtInjective.toUInt16 ∨ s.header.opc = StepOp.dtCollapseSelector.toUInt16 ∨ s.header.opc =
    StepOp.dtCollapseTester.toUInt16 ∨ s.header.opc = StepOp.dtConsEq.toUInt16)
    (fun _ hcoreOpc => by
      (try dsimp (config := { zeta := false }) only [Blocks.get]); c0_hfast_nogrp_nobound
      apply wp_call_of_spec; dsimp only [vals]; apply hCore
      refine ⟨in0, cert, p, rom, c, allSorts, allSyms, allNodes, Rbuf, hctx,
        by rw [hconclBv]; exact hconclLt, hopcLt16, hmBuf, fun r hr01 hrOk => ?_⟩
      c0_hfast_nogrp_nobound; exact hQ r m hr01 hm fun h1 =>
        Or.inr (Or.inl ⟨hcoreOpc, by
          have h1' := hrOk h1
          change DagDtCoreOk ⟨p, c⟩ (UInt16.ofNat opcW.toNat) sh.concl.toNat at h1'
          rwa [hopcEq, hconclBv, UInt32.toNat_toBitVec] at h1'⟩))
    (fun _ hJcore => ?_)
  frecipe jnz_or hJcore (Or.inl ((hopcIff _).mp hc))
  frecipe jnz_or hJcore (Or.inr (Or.inl ((hopcIff _).mp hc)))
  frecipe jnz_or hJcore (Or.inr (Or.inr (Or.inl ((hopcIff _).mp hc))))
  frecipe jnz_or hJcore (Or.inr (Or.inr (Or.inr (Or.inl ((hopcIff _).mp hc)))))
  frecipe jnz_or hJcore (Or.inr (Or.inr (Or.inr (Or.inr ((hopcIff _).mp hc))))); frecipe split1
  · have hcycOpc : s.header.opc = StepOp.dtCycle.toUInt16 := (hopcIff _).mp hc
    c0_hfast_nogrp_nobound; apply wp_call_of_spec; dsimp only [vals]; apply hCycle
    refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts, allSyms,
      allNodes, stepIdx, ws, s, premTerms, F, hstepBase, hconclBv, hactCopy, hm, fun r hr01 hrOk
      => ?_⟩
    c0_hfast_nogrp_nobound; exact hQ r m hr01 hm fun h1 =>
      Or.inr (Or.inr (Or.inl ⟨hcycOpc, by rw [hconclBv] at hrOk; exact hrOk h1⟩))
  frecipe split1
  · have hinstOpc : s.header.opc = StepOp.instantiate.toUInt16 := (hopcIff _).mp hc
    frecipe split1
    · have hnp1 : s.header.nPrem.toNat = 1 := by
        have h1 : sh.n_prem = 1#32 := hc; rw [hnpBv] at h1; exact congrArg BitVec.toNat h1
      have hpremSz1 : s.prems.size = 1 := by omega
      rcases rawResolvePrems?_one_of_active hpremSz1 hstepLeFact hfactBnd hresPrems with
        ⟨hpf0Lt, _, hqLtTot, hpremsEq⟩
      have hqLt : (ws.fact[(s.prems[0]'(by omega)).toNat]'hpf0Lt).toNat <
          p.nodes.size + c.nodesX.size := by
        have := hinv.2.2.2.2.2.2.1; have := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      refine wp_st_ld_u64 48 hmSt (by decide) ws.state.slice_fact_off ?_; rw [hstFactOff]
      have hpos4 := bv64_add_const_toNat (x := pos) (c := 4) (by dsimp [stepOff] at *; omega)
      frecipe fg; refine wp_rd_step_word hRd32 rfl hstepBase4 hcertFit hmCert (w := pos.toNat + 4)
        (by dsimp [stepWordOff, stepOff] at *; omega) hpos4 ?_
      have hprem0Bv : BitVec.ofNat 32 (u32AtBytes cert (stepWordOff + (pos.toNat + 4))) =
          (s.prems[0]'(by omega)).toBitVec := by
        have hp0 := hpremAt 0 (by omega)
        rw [show stepOff / 4 + pos.toNat + 4 + 0 = stepWordOff + (pos.toNat + 4) by
          dsimp [stepWordOff]; omega] at hp0
        rw [hp0]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']
      rw [hprem0Bv]; c0_hfast_nogrp_nobound
      refine wp_load_array32 hmFact (i := (s.prems[0]'(by omega)).toNat) (congrArg ((workPtr +
        BitVec.ofNat 64 wl.factOff) + ·) ((cpc_bv64_mul4_eq_ofNat
        (by rw [bv32_setWidth64_toNat]; omega)).trans
        (by rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]))) hpf0Lt ?_
      let qW := ws.fact[(s.prems[0]'(by omega)).toNat]'hpf0Lt
      c0_hfast_nogrp_nobound
      refine wp_call_node_addr_ctx hAddr hctx hmBuf rfl rfl hqLt rfl fun wqnr _ hwqnr hmQnr => ?_
      let qnr := rawNodeRec in0 cert qW.toNat
      have hqnb := nodeRec_bounds_of_rawDagCtx hctx hqLt hwqnr; dsimp only at hqnb
      rcases hqnb with ⟨_, _, _, _, _, hqa1Eq, _, hqopEq, hqarEq, _⟩
      rcases cpc_raw_op_ar_decode hqopEq hqarEq with ⟨hqExact, _, _⟩
      frecipe ld_nr hmQnr; frecipe guard_f hret0
      have hqForall : wqnr.ar = .pooled ∧ wqnr.op = NodeOp.forallOp.toUInt16 :=
        (hqExact NodeOp.forallOp.toUInt16 .pooled).mp hc
      frecipe ld_nr hmQnr; frecipe guard_f hret0; have hqGe2 : 2 ≤ wqnr.a1.toNat := by
        have h1 : ¬ qnr.a1.toNat < 2 := hc; rw [hqa1Eq, UInt32.toNat_toBitVec] at h1; omega
      frecipe ld_nr hmQnr; have hnvNat : (qnr.a1 - (1 : Val i32)).toNat = wqnr.a1.toNat - 1 := by
        change (qnr.a1 - 1#32).toNat = _; rw [hqa1Eq]
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [UInt32.toNat_toBitVec]; show 1 ≤ wqnr.a1.toNat; omega)),
          UInt32.toNat_toBitVec]; rfl
      frecipe split1
      · have hnaEqNv : s.args.size = wqnr.a1.toNat - 1 := by
          have h1 := congrArg BitVec.toNat hc
          rw [hnaBv, UInt32.toNat_toBitVec, ← hargSz, hnvNat] at h1; exact h1
        have hpos5 := bv64_add_const_toNat (x := pos) (c := 5) (by dsimp [stepOff] at *; omega)
        frecipe fg; refine wp_call_subst_iter hSubst hctx hwFit hwlLe hstEq hstepBase hm rfl rfl rfl
          (by dsimp [Arg.val]; rw [hconclBv, UInt32.toNat_toBitVec]) hpos5 hqLt hconclLt hwqnr
          hqForall.1 (Or.inl hqForall.2) hqGe2 (by dsimp [stepWordOff, stepOff] at *; omega)
          (cpc_step_args_eq_map_u32 hnaEqNv fun j hj => by
            rw [hargAt j hj]; congr 1; congr 1; omega)
          fun r m' hr01 hm' hrOk => ?_
        c0_hfast_nogrp_nobound; exact hQ r m' hr01 hm' fun h1 =>
          Or.inr (Or.inr (Or.inr (Or.inl ⟨hinstOpc, Or.inl ⟨UInt32.ofBitVec qW, wqnr, s.args.toList,
            hpremsEq, hwqnr, hqForall.1, hqForall.2, hqGe2, Or.inl rfl, hrOk h1⟩⟩)))
      · frecipe ld_nr hmQnr; frecipe guard_t hret0
        have hnaEqA1 : s.args.size = wqnr.a1.toNat := by
          have h1 := congrArg BitVec.toNat hc
          rw [hnaBv, hqa1Eq, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, ← hargSz] at h1; exact h1
        have hpos5 := bv64_add_const_toNat (x := pos) (c := 5) (by dsimp [stepOff] at *; omega)
        frecipe fg; refine wp_rd_step_word hRd32 rfl hstepBase4 hcertFit hmCert (w := pos.toNat + 5)
          (by dsimp [stepWordOff, stepOff] at *; omega) hpos5 ?_
        frecipe guard_t hret0; have harg0EqQ : s.args[0]'(by omega) = UInt32.ofBitVec qW :=
          step_arg0_eq_of_bv (hargAt 0 (by omega)) (by dsimp [stepWordOff]; omega) hc
            UInt32.toNat_ofBitVec.symm
        have hpos6 := bv64_add_const_toNat (x := pos) (c := 6) (by dsimp [stepOff] at *; omega)
        let targs := (List.range (wqnr.a1.toNat - 1)).map fun k =>
          UInt32.ofNat (u32AtBytes cert (stepWordOff + (pos.toNat + 6) + k))
        have hargsCons : s.args.toList = UInt32.ofBitVec qW :: targs := by
          rw [← harg0EqQ]
          exact cpc_step_args_eq_cons_map_u32 (baseWord := stepWordOff + (pos.toNat + 5))
            (by omega) (fun j hj => by
              rw [hargAt j hj]; congr 1; congr 1; dsimp [stepWordOff]; omega)
        frecipe fg; refine wp_call_subst_iter hSubst hctx hwFit hwlLe hstEq hstepBase hm rfl rfl rfl
          (by dsimp [Arg.val]; rw [hconclBv, UInt32.toNat_toBitVec]) hpos6 hqLt hconclLt hwqnr
          hqForall.1 (Or.inl hqForall.2) hqGe2 (by dsimp [stepWordOff, stepOff] at *; omega) rfl
          fun r m' hr01 hm' hrOk => ?_
        c0_hfast_nogrp_nobound; exact hQ r m' hr01 hm' fun h1 =>
          Or.inr (Or.inr (Or.inr (Or.inl ⟨hinstOpc, Or.inl ⟨UInt32.ofBitVec qW, wqnr, targs,
            hpremsEq, hwqnr, hqForall.1, hqForall.2, hqGe2, Or.inr hargsCons, hrOk h1⟩⟩)))
    · frecipe guard_f hret0
      have hnp0 : s.header.nPrem.toNat = 0 := by
        have h1 : sh.n_prem = 0#32 := hc; rw [hnpBv] at h1; exact congrArg BitVec.toNat h1
      frecipe guard_f hret0
      have hpremsNil : premTerms = [] := rawResolvePrems?_zero_of_size (by omega) hresPrems
      have hnaGe2 : 2 ≤ s.args.size := by
        have h1 : ¬ sh.n_arg.toNat < 2 := hc
        rw [hnaBv, UInt32.toNat_toBitVec, ← hargSz] at h1; omega
      c0_hfast_nogrp_nobound; refine wp_call_bin_children_or_ctx hBin hctx hmBuf rfl rfl hconclLt
        (by dsimp [Arg.val]; rw [hconclBv, UInt32.toNat_toBitVec]) rfl fun l01W hl01Ok => ?_
      frecipe guard_f hret0; rcases hl01Ok hc with ⟨l0, l1, hbinOr, hlo0, hhi1, hl0Lt, hl1Lt⟩
      c0_hfast_nogrp_nobound; refine wp_call_unwrap_not_ctx hUnwrap hctx hmBuf rfl rfl hl0Lt
        (by dsimp [Arg.val]; rw [hlo0, UInt32.toNat_toBitVec]) fun uW _ huOk => ?_
      frecipe guard_f hret0; rcases huOk hc with ⟨qTid, hqUnw, hqNe, huBv, hqLt⟩; subst huBv
      have hpos4 := bv64_add_const_toNat (x := pos) (c := 4) (by dsimp [stepOff] at *; omega)
      frecipe fg; refine wp_rd_step_word hRd32 rfl hstepBase4 hcertFit hmCert (w := pos.toNat + 4)
        (by dsimp [stepWordOff, stepOff] at *; omega) hpos4 ?_
      frecipe guard_f hret0
      have hinstW : (BitVec.setWidth 32 (l01W >>> (32 : Val i64))).toNat = l1.toNat :=
        (congrArg BitVec.toNat hhi1).trans (UInt32.toNat_toBitVec l1)
      have harg0EqQ : s.args[0]'(by omega) = qTid :=
        step_arg0_eq_of_bv (hargAt 0 (by omega)) (by dsimp [stepWordOff]; omega) hc.symm
          (UInt32.toNat_toBitVec qTid)
      c0_hfast_nogrp_nobound
      refine wp_call_node_addr_ctx hAddr hctx hmBuf rfl rfl hqLt (UInt32.toNat_toBitVec qTid)
        fun wqnr _ hwqnr hmQnr => ?_
      let qnr := rawNodeRec in0 cert qTid.toNat
      have hqnb := nodeRec_bounds_of_rawDagCtx hctx hqLt hwqnr; dsimp only at hqnb
      rcases hqnb with ⟨_, _, _, _, _, hqa1Eq, _, hqopEq, hqarEq, _⟩
      rcases cpc_raw_op_ar_decode hqopEq hqarEq with ⟨hqExact, _, _⟩
      frecipe ld_nr hmQnr; frecipe guard_f hret0
      have hqForall : wqnr.ar = .pooled ∧ wqnr.op = NodeOp.forallOp.toUInt16 :=
        (hqExact NodeOp.forallOp.toUInt16 .pooled).mp hc
      frecipe ld_nr hmQnr; frecipe guard_f hret0; have hqa1Sz : wqnr.a1.toNat = s.args.size := by
        have h1 := congrArg BitVec.toNat hc
        rw [hqa1Eq, hnaBv, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, ← hargSz] at h1; exact h1
      have hpos5 := bv64_add_const_toNat (x := pos) (c := 5) (by dsimp [stepOff] at *; omega)
      let targs := (List.range (wqnr.a1.toNat - 1)).map fun k =>
        UInt32.ofNat (u32AtBytes cert (stepWordOff + (pos.toNat + 5) + k))
      have hargsCons : s.args.toList = qTid :: targs := by
        rw [← harg0EqQ]
        exact cpc_step_args_eq_cons_map_u32 (baseWord := stepWordOff + (pos.toNat + 4))
          (by omega) (fun j hj => by rw [hargAt j hj]; congr 1; congr 1; dsimp [stepWordOff]; omega)
      frecipe fg; refine wp_call_subst_iter hSubst hctx hwFit hwlLe hstEq hstepBase hm rfl rfl
        (UInt32.toNat_toBitVec qTid) hinstW hpos5 hqLt hl1Lt hwqnr hqForall.1 (Or.inl hqForall.2)
        (by omega) (by dsimp [stepWordOff, stepOff] at *; omega) rfl fun r m' hr01 hm' hrOk => ?_
      c0_hfast_nogrp_nobound; exact hQ r m' hr01 hm' fun h1 =>
        Or.inr (Or.inr (Or.inr (Or.inl ⟨hinstOpc, Or.inr ⟨hpremsNil, l0, l1, qTid, wqnr, targs,
          hbinOr, hqUnw, hqNe, hwqnr, hqForall.1, hqForall.2, by omega, hargsCons, hrOk h1⟩⟩)))
  · c0_hfast_nogrp_nobound
    refine wp_join0_same
      (s.header.opc = StepOp.skolemize.toUInt16 ∨ s.header.opc = StepOp.skolemIntro.toUInt16)
      (fun _ hskOpc => ?_)
      (fun _ hJsk => by
        frecipe jnz_or hJsk (Or.inl ((hopcIff _).mp hc))
        frecipe jnz_or hJsk (Or.inr ((hopcIff _).mp hc)); c0_hfast_nogrp_nobound; exact hret0)
    (try dsimp (config := { zeta := false }) only [Blocks.get])
    frecipe guard_f hret0; have hnp0 : s.header.nPrem.toNat = 0 := by
      have h1 : sh.n_prem = 0#32 := hc; rw [hnpBv] at h1; exact congrArg BitVec.toNat h1
    frecipe guard_f hret0
    have hpremsNil : premTerms = [] := rawResolvePrems?_zero_of_size (by omega) hresPrems
    have hnaGe2 : 2 ≤ s.args.size := by
      have h1 : ¬ sh.n_arg.toNat < 2 := hc; rw [hnaBv, UInt32.toNat_toBitVec, ← hargSz] at h1; omega
    c0_hfast_nogrp_nobound; refine wp_call_bin_children_or_ctx hBin hctx hmBuf rfl rfl hconclLt
      (by dsimp [Arg.val]; rw [hconclBv, UInt32.toNat_toBitVec]) rfl fun l01W hl01Ok => ?_
    frecipe guard_f hret0; rcases hl01Ok hc with ⟨l0, qTid, hbinOr, hlo0, hhi1, hl0Lt, hqLt⟩
    c0_hfast_nogrp_nobound; refine wp_call_unwrap_not_ctx hUnwrap hctx hmBuf rfl rfl hl0Lt
      (by dsimp [Arg.val]; rw [hlo0, UInt32.toNat_toBitVec]) fun uW _ huOk => ?_
    frecipe guard_f hret0; rcases huOk hc with ⟨instTid, hinstUnw, hinstNe, huBv, hinstLt⟩
    subst huBv
    have hpos4 := bv64_add_const_toNat (x := pos) (c := 4) (by dsimp [stepOff] at *; omega)
    frecipe fg; refine wp_rd_step_word hRd32 rfl hstepBase4 hcertFit hmCert (w := pos.toNat + 4)
      (by dsimp [stepWordOff, stepOff] at *; omega) hpos4 ?_
    frecipe guard_f hret0
    have hqWNat : (BitVec.setWidth 32 (l01W >>> (32 : Val i64))).toNat = qTid.toNat :=
      (congrArg BitVec.toNat hhi1).trans (UInt32.toNat_toBitVec qTid)
    have harg0EqQ : s.args[0]'(by omega) = qTid :=
      step_arg0_eq_of_bv (hargAt 0 (by omega)) (by dsimp [stepWordOff]; omega) hc.symm hqWNat
    c0_hfast_nogrp_nobound; refine wp_call_node_addr_ctx hAddr hctx hmBuf rfl rfl hqLt hqWNat
      fun wqnr _ hwqnr hmQnr => ?_
    let qnr := rawNodeRec in0 cert qTid.toNat
    have hqnb := nodeRec_bounds_of_rawDagCtx hctx hqLt hwqnr; dsimp only at hqnb
    rcases hqnb with ⟨_, _, _, _, _, hqa1Eq, _, hqopEq, hqarEq, _⟩
    rcases cpc_raw_op_ar_decode hqopEq hqarEq with ⟨hqExact, _, _⟩
    frecipe ld_nr hmQnr; frecipe guard_f hret0
    have hqExists : wqnr.ar = .pooled ∧ wqnr.op = NodeOp.existsOp.toUInt16 :=
      (hqExact NodeOp.existsOp.toUInt16 .pooled).mp hc
    frecipe ld_nr hmQnr; frecipe guard_f hret0; have hqa1Sz : wqnr.a1.toNat = s.args.size := by
      have h1 := congrArg BitVec.toNat hc
      rw [hqa1Eq, hnaBv, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, ← hargSz] at h1; exact h1
    have hpos5 := bv64_add_const_toNat (x := pos) (c := 5) (by dsimp [stepOff] at *; omega)
    let targs := (List.range (wqnr.a1.toNat - 1)).map fun k =>
      UInt32.ofNat (u32AtBytes cert (stepWordOff + (pos.toNat + 5) + k))
    have hargsCons : s.args.toList = qTid :: targs := by
      rw [← harg0EqQ]
      exact cpc_step_args_eq_cons_map_u32 (baseWord := stepWordOff + (pos.toNat + 4))
        (by omega) (fun j hj => by rw [hargAt j hj]; congr 1; congr 1; dsimp [stepWordOff]; omega)
    frecipe fg; refine wp_call_subst_iter hSubst hctx hwFit hwlLe hstEq hstepBase hm rfl rfl hqWNat
      (UInt32.toNat_toBitVec instTid) hpos5 hqLt hinstLt hwqnr hqExists.1 (Or.inr hqExists.2)
      (by omega) (by dsimp [stepWordOff, stepOff] at *; omega) rfl fun r m' hr01 hm' hrOk => ?_
    c0_hfast_nogrp_nobound; exact hQ r m' hr01 hm' fun h1 =>
      Or.inr (Or.inr (Or.inr (Or.inr ⟨hskOpc, hpremsNil, l0, qTid, instTid, wqnr, targs, hbinOr,
        hinstUnw, hinstNe, hwqnr, hqExists.1, hqExists.2, by omega, hargsCons, hrOk h1⟩)))
/-! ## 3. `cpc_check_subst_iter` WP Proof (`cpcCheckSubstIterSpec` & `SubstContOk`) -/
private theorem stk_even_addr (base s : BitVec 64) (hs : 8 * s.toNat < 2 ^ 64) : base + ((s <<< (1 :
    Val i64)) * (4 : Val i64)) = base + BitVec.ofNat 64 (4 * (2 * s.toNat)) := by
  have h2 := cpc_bv64_shl1_toNat (s := s) (by omega)
  rw [cpc_bv64_mul4_eq_ofNat (by rw [h2]; omega), h2]
private theorem stk_odd_addr (base s : BitVec 64) (hs : 8 * s.toNat + 4 < 2 ^ 64) : base + (((s <<<
    (1 : Val i64)) + (1 : Val i64)) * (4 : Val i64)) = base + BitVec.ofNat 64 (4 * (2 * s.toNat +
    1)) := by
  have h2 := cpc_bv64_shl1_toNat (s := s) (by omega)
  have h21 : ((s <<< (1 : Val i64)) + (1 : Val i64)).toNat = 2 * s.toNat + 1 := by
    rw [bv64_add1_val_toNat (by rw [h2]; omega), h2]
  rw [cpc_bv64_mul4_eq_ofNat (by rw [h21]; omega), h21]
private theorem wp_call_rd_targ_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {certPtr stepBase : BitVec 64} {cert : List UInt8} {stepWordOff targsIdxN nv i : Nat} {targs :
    List UInt32} {R : Mem 64 → Prop} {aBase aWord : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont
    rs} (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hbase : aBase.val = stepBase) (hstep4 : stepBase
    = certPtr + BitVec.ofNat 64 (4 * stepWordOff)) (hfit : certPtr.toNat + cert.length < 2 ^ 64)
    (hbnd : 4 * (stepWordOff + targsIdxN + nv) ≤ cert.length) (htargs : targs = ((List.range nv).map
    fun j => UInt32.ofNat (u32AtBytes cert (stepWordOff + targsIdxN + j))))
    (hi : i < nv) (hword : aWord.val.toNat = targsIdxN + i) (hm : (bytes certPtr cert ⋆ R) m)
    (hk : wp Γ Q X (k ((targs.getD i 0).toBitVec, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, aWord, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hRd32
  refine ⟨certPtr, cert, stepWordOff, R, hbase.trans hstep4, hfit, (by rw [hword]; omega), hm, ?_⟩
  have hgd : (targs.getD i 0).toBitVec = BitVec.ofNat 32 (u32AtBytes cert (stepWordOff + (targsIdxN
      + i))) := by
    subst htargs; have hiL : i < ((List.range nv).map fun j =>
        UInt32.ofNat (u32AtBytes cert (stepWordOff + targsIdxN + j))).length := by simp [hi]
    rw [list_getD_eq_getElem _ 0 hiL, List.getElem_map, List.getElem_range]
    apply BitVec.eq_of_toNat_eq
    rw [UInt32.toNat_toBitVec, UInt32.toNat_ofNat', BitVec.toNat_ofNat, Nat.add_assoc]
  rwa [hword, ← hgd]
private theorem rawNodeSpack_inj_of_sortInj {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {p
    : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort} {allSyms : Array (SymKind ×
    FunSig)} {allNodes : Array ValidNodeInfo} (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert
    p rom c allSorts allSyms allNodes) (hsortInj : ∀ i j (hi : i < allSorts.size) (hj : j <
    allSorts.size), rawSortPack in0 cert p.sorts.size i = rawSortPack in0 cert p.sorts.size j →
    ((rawSortPack in0 cert p.sorts.size i >>> 32) = 4#64 → i = j) →
    allSorts[i]'hi = allSorts[j]'hj) {w u : Nat} (hw : w < p.nodes.size + c.nodesX.size) (hu : u <
    p.nodes.size + c.nodesX.size) (hsp : rawNodeSpack in0 cert w = rawNodeSpack in0 cert u)
    (harr : (rawNodeSpack in0 cert w >>> 32) = 4#64 →
      (rawNodeRec in0 cert w).sort_id.toNat = (rawNodeRec in0 cert u).sort_id.toNat) : (⟨p,
    c⟩ : DagView).nodeSortExt w = (⟨p, c⟩ : DagView).nodeSortExt u := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, hsP, _, _, _, _, _, hsC, _, _, _, _, _,
    haSortsEq, _, haSortsSz, _, haNodesSz, _, hnodePack⟩
  have hsbEq : rawSortBound true in0 cert = allSorts.size := by
    unfold rawSortBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr, ← hsP, ← hsC]; rw [haSortsSz]; rfl
  have hnsAt : ∀ nid (hn : nid < p.nodes.size + c.nodesX.size), ∃ hsid : (rawNodeRec in0 cert
    nid).sort_id.toNat < allSorts.size, (⟨p, c⟩ : DagView).nodeSortExt nid =
          allSorts[(rawNodeRec in0 cert nid).sort_id.toNat]'hsid := fun nid hn => by
    rcases cpc_rawDagCtx_node_lookup hctx hn with ⟨_, hnidD, nr, hnr⟩
    have hnb := nodeRec_bounds_of_rawDagCtx hctx hnidD hnr; dsimp only at hnb
    have hsidEq : (rawNodeRec in0 cert nid).sort_id.toNat = nr.sortId.toNat := by
      rw [hnb.2.2.2.2.2.2.1, UInt32.toNat_toBitVec]
    have hsidLt : (rawNodeRec in0 cert nid).sort_id.toNat < allSorts.size := by
      rw [← hsbEq]; exact (hnodePack nid (by rw [haNodesSz]; exact hnidD)).1
    refine ⟨hsidLt, ?_⟩
    unfold DagView.nodeSortExt DagView.sortOfExt; rw [hnr, ← haSortsEq]; dsimp only
    rw [← hsidEq, Array.getElem?_eq_getElem hsidLt]; rfl
  rcases hnsAt w hw with ⟨hsw, hnsw⟩; rcases hnsAt u hu with ⟨hsu, hnsu⟩
  rw [hnsw, hnsu]; apply hsortInj _ _ hsw hsu
  · unfold rawNodeSpack at hsp; dsimp only at hsp; rwa [← hpHdr, ← hsP] at hsp
  · intro h4; apply harr; unfold rawNodeSpack; dsimp only; rwa [← hpHdr, ← hsP]
private theorem splitInitLast?_mem_init {α : Type} (xs : List α) :
    ∀ (init : List α) (last : α), splitInitLast? xs = some (init, last) →
      ∀ k, k + 1 < xs.length → ∀ a, xs[k]? = some a → a ∈ init := by
  induction xs with
  | nil => intro _ _ h; cases h
  | cons x rest ih =>
    cases rest with
    | nil => intro _ _ _ _ hk; exact absurd hk (by simp)
    | cons y zs =>
      intro init last h k hk a hget
      dsimp only [splitInitLast?] at h; cases hs : splitInitLast? (y :: zs) with
      | none => rw [hs] at h; cases h
      | some pr =>
        rcases pr with ⟨init', last'⟩
        rw [hs] at h; rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩; cases k with
        | zero =>
          rw [List.getElem?_cons_zero] at hget
          cases Option.some.inj hget; exact List.mem_cons_self ..
        | succ k' =>
          exact List.mem_cons_of_mem _ (ih init' last' hs k'
            (by simp only [List.length_cons] at hk ⊢; omega) a
            (by rwa [List.getElem?_cons_succ] at hget))
private theorem allVarSymNodesB_mem {acc : Array ValidNodeInfo} {vs : List Nat} {c : Nat}
    (h : allVarSymNodesB acc vs = true) (hmem : c ∈ vs) :
    ∃ hc : c < acc.size, acc[c].varSymId?.isSome = true := by
  induction vs with
  | nil => cases hmem
  | cons v rest ih =>
    dsimp only [allVarSymNodesB] at h; by_cases hvLt : v < acc.size
    · rw [dite_eq_left hvLt, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact ⟨hvLt, h.1⟩
      · exact ih h.2 htail
    · rw [dite_eq_right hvLt] at h; cases h
private theorem varSymId?_isSome_of_validateNodeRecMode? {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec} {pref : Array
    ValidNodeInfo} {r : NodeRec} {info : ValidNodeInfo} (hvn : validateNodeRecMode? .fullDtQuant
    pool lits sorts syms symRecs pref r = some info) (hvs : info.varSymId?.isSome = true) : r.ar =
    .symRef ∧ r.op = NodeOp.symRef.toUInt16 ∧ r.a1 = 0 ∧ ∃ hsym : r.a0.toNat < syms.size,
    (syms[r.a0.toNat]'hsym).1 = .varSym := by
  rcases Option.isSome_iff_exists.mp hvs with ⟨vid, hvid⟩
  dsimp only [validateNodeRecMode?, Bind.bind] at hvn; rcases Wire.dite_none_elim hvn with ⟨_, hvn⟩
  cases hop : NodeOp.ofUInt16? r.op with
  | none => rw [hop, Option.bind_none] at hvn; cases hvn
  | some op =>
    have hopEq := toUInt16_of_nodeOpOfUInt16? hop; rw [hop, Option.bind_some] at hvn
    have hnotSr : validateNodeRec? pool lits sorts syms pref r = some info → r.ar ≠ .symRef →
      False := fun hv hne => hne ((validateNodeRec?_inv hv).2.2.2.2.2.2 vid hvid).1
    cases har : r.ar with
    | inline0 | inline1 | literal =>
      rw [har] at hvn; exact (hnotSr hvn (by rw [har]; decide)).elim
    | inline2 =>
      rw [har] at hvn; change (if (op == .dtTester) = true then _ else _) = some info at hvn
      by_cases hdtT : (op == .dtTester) = true
      · rw [ite_eq_left hdtT] at hvn
        rcases Wire.dite_none_elim hvn with ⟨_, hvn⟩; cases hsy : syms[r.a0.toNat]? with
        | none => rw [hsy] at hvn; cases hvn
        | some pr =>
          rcases pr with ⟨sk, _⟩; rw [hsy] at hvn; cases sk <;> try cases hvn
          cases hsr : pref[r.a1.toNat].sort <;> (rw [hsr] at hvn; try cases hvn)
          rw [← (cpc_bool_ite_some_inv hvn).2] at hvid; cases hvid
      · rw [ite_eq_right hdtT] at hvn; exact (hnotSr hvn (by rw [har]; decide)).elim
    | pooled =>
      rw [har] at hvn; change (if (op == .dtUpdater) = true then _ else _) = some info at hvn
      by_cases hdtU : (op == .dtUpdater) = true
      · rw [ite_eq_left hdtU] at hvn
        rcases cpc_bool_ite_none_inv hvn with ⟨_, hvn⟩; rcases Wire.dite_none_elim hvn with ⟨_, hvn⟩
        rcases Wire.dite_none_elim hvn with ⟨_, hvn⟩; rcases Wire.dite_none_elim hvn with ⟨_, hvn⟩
        cases hsy : syms[(pool[r.a0.toNat]'(by omega)).toNat]? with
        | none => rw [hsy] at hvn; cases hvn
        | some pr =>
          rcases pr with ⟨sk, _⟩; rw [hsy] at hvn; cases sk <;> try cases hvn
          cases hsr : pref[(pool[r.a0.toNat + 1]'(by omega)).toNat].sort <;>
            (rw [hsr] at hvn; try cases hvn)
          rw [← (cpc_bool_ite_some_inv hvn).2] at hvid; cases hvid
      · rw [ite_eq_right hdtU] at hvn; exact (hnotSr hvn (by rw [har]; decide)).elim
    | symApp =>
      rw [har] at hvn; rcases cpc_bool_ite_none_inv hvn with ⟨_, hvn⟩
      rcases Wire.dite_none_elim hvn with ⟨_, hvn⟩; rcases Wire.dite_none_elim hvn with ⟨_, hvn⟩
      rcases cpc_bool_ite_none_inv hvn with ⟨_, hvn⟩
      cases hex : extractPoolChildren? pool pref.size (r.a0.toNat + 1) (r.a1.toNat - 1) with
      | none => rw [hex, Option.bind_none] at hvn; cases hvn
      | some _ =>
        rw [hex, Option.bind_some] at hvn; rw [← (cpc_bool_ite_some_inv hvn).2] at hvid; cases hvid
    | symRef =>
      rw [har] at hvn; rcases cpc_bool_ite_none_inv hvn with ⟨hbad, hvn⟩
      rcases Bool.or_eq_false_iff.mp hbad with ⟨hopB, ha1B⟩
      have hopS : op = .symRef := by cases op <;> first | rfl | cases hopB
      have ha1 : r.a1 = 0 := Classical.byContradiction fun hne => by
        rw [bne_iff_ne.mpr hne] at ha1B; cases ha1B
      rcases Wire.dite_none_elim hvn with ⟨hSym, hvn⟩
      rcases cpc_bool_ite_some_inv hvn with ⟨_, hinfo⟩
      rw [← hinfo] at hvid; dsimp only at hvid; exact ⟨rfl, by rw [← hopEq, hopS], ha1, hSym,
        (symKind_beq_iff _ _).mp (cpc_bool_ite_some_inv hvid).1⟩
private theorem quant_binders_of_rawDagCtx {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {p :
    Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort} {allSyms : Array (SymKind ×
    FunSig)} {allNodes : Array ValidNodeInfo} {qTid : Nat} {qnr : NodeRec} (hctx : RawDagCtx
    .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) (hqLt : qTid <
    p.nodes.size + c.nodesX.size) (hqnr : (⟨p, c⟩ : DagView).nodeRec? qTid = some qnr) (hqar :
    qnr.ar = .pooled) (hqop : qnr.op = NodeOp.forallOp.toUInt16 ∨ qnr.op = NodeOp.existsOp.toUInt16)
    (hqge2 : 2 ≤ qnr.a1.toNat) :
    let d : DagView := ⟨p, c⟩; qnr.a0.toNat + qnr.a1.toNat ≤ (d.poolForNode qTid).size ∧
    (∀ j (_hj : j < qnr.a1.toNat) (h : qnr.a0.toNat + j < (d.poolForNode qTid).size),
      ((d.poolForNode qTid)[qnr.a0.toNat + j]'h).toNat < d.nNodes) ∧
    (∀ k (_hk : k < qnr.a1.toNat - 1) (h : qnr.a0.toNat + k < (d.poolForNode qTid).size),
      dagIsVarSymNodeB d ((d.poolForNode qTid)[qnr.a0.toNat + k]'h).toNat = true) := by
  dsimp only; let d : DagView := ⟨p, c⟩
  have hqnb := nodeRec_bounds_of_rawDagCtx hctx hqLt hqnr; dsimp only at hqnb
  rcases hqnb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqar with ⟨hqpoolLe, ⟨hU, _⟩ | ⟨_, _, hqch⟩⟩
  · exfalso; rcases hqop with hF | hE
    · rw [hF] at hU; cases hU
    · rw [hE] at hU; cases hU
  refine ⟨hqpoolLe, fun j hj h => Nat.lt_trans (hqch j hj h) hqLt, ?_⟩
  have hvt := hctx.2.2.2.1; unfold validateDagTablesMode? at hvt
  have hiteNone : ∀ {b : Bool} {α : Type} {x : Option α} {y : α},
      (if !b then none else x) = some y → x = some y := fun {b} _ _ _ h => by
    cases b <;> simp at h ⊢; exact h
  have htables : ∃ pSorts pSyms pNodes, resolveSymTableMode? .fullDtQuant p.pool pSorts
      p.syms.toList #[] = some pSyms ∧ validateNodeTableMode? .fullDtQuant p.pool p.lits pSorts
      pSyms p.syms p.nodes.toList #[] = some pNodes ∧ resolveSymTableMode? .fullDtQuant c.poolX
      allSorts c.symsX.toList pSyms = some allSyms ∧ validateNodeTableMode? .fullDtQuant c.poolX
      c.litsX allSorts allSyms (p.syms ++ c.symsX) c.nodesX.toList pNodes = some allNodes := by
    rcases Option.bind_eq_some_iff.mp (hiteNone hvt) with ⟨⟨pS, pSy, pN⟩, hvp, h1⟩
    rcases Option.bind_eq_some_iff.mp h1 with ⟨aS, _, h2⟩
    rcases Option.bind_eq_some_iff.mp h2 with ⟨aSy, hsyC, h3⟩
    rcases Option.bind_eq_some_iff.mp h3 with ⟨aN, hnC, h4⟩
    rcases Option.some.inj h4 with ⟨rfl, rfl, rfl⟩; unfold validateProbTablesMode? at hvp
    rcases Option.bind_eq_some_iff.mp (hiteNone hvp) with ⟨pS', _, hp1⟩
    rcases Option.bind_eq_some_iff.mp hp1 with ⟨pSy', hsyP, hp2⟩
    rcases Option.bind_eq_some_iff.mp (hiteNone hp2) with ⟨pN', hnP, hp3⟩
    cases hp4 : (allBoolNodeIdsB pN' p.asserts.toList && allBoolNodeIdsB pN' p.lemmas.toList)
    · rw [hp4] at hp3; cases hp3
    · rw [hp4] at hp3; rcases Option.some.inj hp3 with ⟨rfl, rfl, rfl⟩
      exact ⟨pS, pSy, pN, hsyP, hnP, hsyC, hnC⟩
  rcases htables with ⟨pSorts, pSyms, pNodes, hsyP, hnP, hsyC, hnC⟩
  rcases resolveSymTableMode?_inv .fullDtQuant p.pool pSorts p.syms.toList #[] pSyms hsyP with
    ⟨_, hpSymsSz, hpSymKind⟩
  rcases resolveSymTableMode?_inv .fullDtQuant c.poolX allSorts c.symsX.toList pSyms allSyms hsyC
    with ⟨hpfxSy, haSymsSz, hcSymKind⟩
  rcases validateNodeTableMode?_inv .fullDtQuant p.pool p.lits pSorts pSyms p.syms p.nodes.toList
    #[] pNodes hnP with ⟨_, hpNodesSz, hpNodesIt⟩
  rcases validateNodeTableMode?_inv .fullDtQuant c.poolX c.litsX allSorts allSyms
    (p.syms ++ c.symsX) c.nodesX.toList pNodes allNodes hnC with ⟨hpfxN, haNodesSz, hcNodesIt⟩
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList]
    at hpSymsSz haSymsSz hpNodesSz haNodesSz
  have hsymKindOf : ∀ sid (hs : sid < allSyms.size),
      ∃ yr, d.symRec? sid = some yr ∧ (allSyms[sid]'hs).1 = yr.kind := fun sid hs => by
    unfold DagView.symRec?; dsimp only [d]; by_cases hlt : sid < p.syms.size
    · rcases hpSymKind sid (by simpa using hlt) with ⟨_, vp, _, _, hgetP, _, hkP⟩
      simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hgetP hkP
      have hltP : sid < pSyms.size := by omega
      have h1 := hpfxSy.2 sid hltP
      rw [Array.getElem?_eq_getElem hs] at h1; rw [Array.getElem?_eq_getElem hltP] at hgetP
      exact ⟨p.syms[sid], (by simp [hlt]),
        (by rw [Option.some.inj h1, Option.some.inj hgetP]; exact hkP)⟩
    · have hltX : sid - p.syms.size < c.symsX.size := by omega
      rcases hcSymKind (sid - p.syms.size) (by simpa using hltX) with ⟨_, vc, _, _, hgetC, _, hkC⟩
      rw [show pSyms.size + (sid - p.syms.size) = sid by omega, Array.getElem?_eq_getElem hs]
        at hgetC
      exact ⟨c.symsX[sid - p.syms.size], (by simp [hlt, hltX]),
        (by rw [Option.some.inj hgetC, hkC, Array.getElem_toList])⟩
  have hnodeItem : ∀ nid (hn : nid < allNodes.size), ∃ (nr : NodeRec) (lits : Array UInt64) (sorts :
    Array SmtSort) (syms : Array (SymKind × FunSig)) (symRecs : Array SymRec) (pref : Array
    ValidNodeInfo), d.nodeRec? nid = some nr ∧ ArrayPrefix syms allSyms ∧ ArrayPrefix pref allNodes
    ∧ validateNodeRecMode? .fullDtQuant (d.poolForNode nid) lits sorts syms symRecs pref nr =
          some (allNodes[nid]'hn) := fun nid hn => by
    by_cases hlt : nid < p.nodes.size
    · rcases hpNodesIt nid (by simpa using hlt) with ⟨pref, info, _, hpfxP, hgetP, hvn⟩
      simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hgetP hvn
      have h1 := hpfxN.2 nid (by omega)
      have hinfoP : pNodes[nid]'(by omega) = info := Option.some.inj ((Array.getElem?_eq_getElem
        (by omega)).symm.trans hgetP); rw [Array.getElem?_eq_getElem hn, hinfoP] at h1
      exact ⟨p.nodes[nid], p.lits, pSorts, pSyms, p.syms, pref,
        (by simp [d, DagView.nodeRec?, hlt]), hpfxSy, arrayPrefix_trans hpfxP hpfxN,
        (by simp only [d, DagView.poolForNode, hlt, ↓reduceIte]; rwa [Option.some.inj h1])⟩
    · have hltX : nid - p.nodes.size < c.nodesX.size := by omega
      rcases hcNodesIt (nid - p.nodes.size) (by simpa using hltX) with
        ⟨pref, info, _, hpfxC, hgetC, hvn⟩
      rw [hpNodesSz, show p.nodes.size + (nid - p.nodes.size) = nid by omega,
        Array.getElem?_eq_getElem hn] at hgetC; rw [Array.getElem_toList] at hvn
      exact ⟨c.nodesX[nid - p.nodes.size], c.litsX, allSorts, allSyms, p.syms ++ c.symsX, pref,
        (by simp [d, DagView.nodeRec?, hlt, hltX]), ⟨Nat.le_refl _, fun i hi =>
        Array.getElem?_eq_getElem hi⟩, hpfxC,
        (by simp only [d, DagView.poolForNode, hlt, ↓reduceIte]; rwa [Option.some.inj hgetC])⟩
  have hvarNodeOf : ∀ nid (hn : nid < allNodes.size), (allNodes[nid]'hn).varSymId?.isSome = true →
    dagIsVarSymNodeB d nid = true :=
    fun nid hn hvs => by
      rcases hnodeItem nid hn with ⟨nr, _, _, syms, _, _, hnr, hpfxS, _, hvn⟩
      rcases varSymId?_isSome_of_validateNodeRecMode? hvn hvs with ⟨harR, hopR, ha1R, hsymLt, hskR⟩
      have hsymAll := Nat.lt_of_lt_of_le hsymLt hpfxS.1
      have h2 := hpfxS.2 nr.a0.toNat hsymLt; rw [Array.getElem?_eq_getElem hsymAll] at h2
      rcases hsymKindOf nr.a0.toNat hsymAll with ⟨yr, hyr, hyrK⟩
      rw [Option.some.inj h2, hskR] at hyrK; dsimp only [d] at hnr hyr
      unfold dagIsVarSymNodeB; dsimp only [d]
      rw [hnr]; simp only [harR, hopR, ha1R, hyr, ← hyrK]; rfl
  rcases hnodeItem qTid (by omega) with
    ⟨qnr', lits, sorts, syms, _, pref, hqnr', _, hpfxPref, hvnQ⟩
  have hqEq : qnr' = qnr := Option.some.inj (hqnr'.symm.trans hqnr)
  rw [hqEq] at hvnQ; clear qnr' hqnr' hqEq; have hnotDtU : qnr.op ≠ NodeOp.dtUpdater.toUInt16 := by
    rcases hqop with hF | hE
    · rw [hF]; decide
    · rw [hE]; decide
  have hv0 := validateNodeRec?_of_mode_nonDt hvnQ
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨hqar, hnotDtU⟩))))
  dsimp only [validateNodeRec?, Bind.bind] at hv0; rcases Wire.dite_none_elim hv0 with ⟨_, hv0⟩
  have hopQF : NodeOp.ofUInt16? qnr.op = some .forallOp ∨
      NodeOp.ofUInt16? qnr.op = some .existsOp := by
    rcases hqop with hF | hE
    · left; rw [hF]; rfl
    · right; rw [hE]; rfl
  rcases hopQF with hopQ | hopQ <;> (
    rw [hopQ, Option.bind_some, hqar] at hv0; rcases cpc_bool_ite_none_inv hv0 with ⟨_, hv0⟩
    cases hex : extractPoolChildren? (d.poolForNode qTid) pref.size qnr.a0.toNat qnr.a1.toNat with
    | none => rw [hex, Option.bind_none] at hv0; cases hv0
    | some cs =>
      rw [hex, Option.bind_some] at hv0; have hchk := (cpc_bool_ite_some_inv hv0).1
      rcases extractPoolChildren?_bounds (d.poolForNode qTid) pref.size qnr.a1.toNat qnr.a0.toNat
        hex with ⟨hcsLen, hcsGet⟩
      dsimp only [checkOpTypingB] at hchk; rw [ite_eq_right (by omega : ¬ cs.length < 2)] at hchk
      cases hsp : splitInitLast? cs with
      | none => rw [hsp] at hchk; cases hchk
      | some vb =>
        rcases vb with ⟨varNodes, bodyNode⟩
        rw [hsp] at hchk; dsimp only at hchk; have hvarsB := (Bool.and_eq_true _ _ |>.mp
          (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hchk).1).1).2
        intro k hk hltK
        rcases hcsGet k (by omega) with ⟨_, _, hgetK⟩
        have hmemV := splitInitLast?_mem_init cs varNodes bodyNode hsp k (by omega) _ hgetK
        rcases allVarSymNodesB_mem hvarsB hmemV with ⟨hprefLt, hvsP⟩
        have hallLt : ((d.poolForNode qTid)[qnr.a0.toNat + k]'hltK).toNat < allNodes.size :=
          Nat.lt_of_lt_of_le hprefLt hpfxPref.1
        have hpEq := hpfxPref.2 _ hprefLt; rw [Array.getElem?_eq_getElem hallLt] at hpEq
        rw [← Option.some.inj hpEq] at hvsP; exact hvarNodeOf _ hallLt hvsP)
private theorem nodup_map_range {n : Nat} {f : Nat → Nat} (hinj : ∀ i j, i < j → j < n → f i ≠ f j)
    : ((List.range n).map f).Nodup := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨ih (fun i j hij hjm => hinj i j hij (Nat.lt_succ_of_lt hjm)), (by simp),
      fun a ha b hb hEq => ?_⟩
    rw [List.mem_singleton] at hb; subst hb; rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
    exact hinj i m (List.mem_range.mp hi) (Nat.lt_succ_self m) hEq
private theorem substLookup?_eq_none {bvars : List (Nat × Nat)} {symId : Nat} (h : ∀ pr ∈ bvars,
    pr.1 ≠ symId) : substLookup? bvars symId = none := by
  unfold substLookup?; rw [List.find?_eq_none.mpr fun pr hpr => by simp [beq_iff_eq, h pr hpr]]; rfl
private theorem substLookup?_eq_some_of_nodup {bvars : List (Nat × Nat)} {symId w : Nat}
    (hnd : (bvars.map Prod.fst).Nodup) (hmem : (symId, w) ∈ bvars) :
    substLookup? bvars symId = some w := by
  induction bvars with
  | nil => cases hmem
  | cons hd rest ih =>
    rcases hd with ⟨s, v⟩; rcases List.nodup_cons.mp hnd with ⟨hnotMem, hndRest⟩
    unfold substLookup?; dsimp only [List.find?]; by_cases hs : (s == symId) = true
    · simp only [hs, Option.map]; have hsEq := beq_iff_eq.mp hs; subst hsEq
      rcases List.mem_cons.mp hmem with hEq | htail
      · exact congrArg (some ∘ Prod.snd) hEq.symm
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) htail) hnotMem
    · simp only [Bool.eq_false_iff.mpr hs]; rcases List.mem_cons.mp hmem with hEq | htail
      · cases hEq; simp at hs
      · exact ih hndRest htail
private def SubstContOk (d : DagView) (bvars : List (Nat × Nat)) (bodyTid instTid : Nat) (stk : List
    (BitVec 32)) (sp : Nat) : Prop :=
  (∀ j < sp, (stk.getD (2 * j) 0#32).toNat < d.nNodes ∧ (stk.getD (2 * j + 1) 0#32).toNat <
    d.nNodes) ∧ ((∀ j < sp, DagSubstRel d bvars (stk.getD (2 * j) 0#32).toNat (stk.getD (2 * j + 1)
    0#32).toNat) → DagSubstRel d bvars bodyTid instTid)
private theorem substContOk_init {d : DagView} {bvars : List (Nat × Nat)} {bodyW instW : BitVec 32}
    {stk0 : List (BitVec 32)} (hlen : 2 ≤ stk0.length) (hbody : bodyW.toNat < d.nNodes) (hinst :
    instW.toNat < d.nNodes) : SubstContOk d bvars bodyW.toNat instW.toNat ((stk0.set 0 bodyW).set 1
    instW) 1 := by
  have h0 : ((stk0.set 0 bodyW).set 1 instW).getD 0 0#32 = bodyW := by
    rw [cpc_list_getD_set_ne _ _ _ (by omega), cpc_list_getD_set_self _ _ _ (by omega)]
  have h1 : ((stk0.set 0 bodyW).set 1 instW).getD 1 0#32 = instW := cpc_list_getD_set_self _ _ _
    (by simp; omega); refine ⟨fun j hj => ?_, fun hall => ?_⟩
  · have hj0 : j = 0 := (by omega); subst hj0; rw [h0, h1]; exact ⟨hbody, hinst⟩
  · have hr := hall 0 (by decide); rwa [h0, h1] at hr
private theorem substContOk_replace_top {d : DagView} {bvars : List (Nat × Nat)} {bodyTid instTid sp
    sp' : Nat} {stk stk' : List (BitVec 32)} (hcont : SubstContOk d bvars bodyTid instTid stk (sp +
    1)) (hle : sp ≤ sp') (hpres : ∀ j < sp, stk'.getD (2 * j) 0#32 = stk.getD (2 * j) 0#32 ∧
    stk'.getD (2 * j + 1) 0#32 = stk.getD (2 * j + 1) 0#32) (hnewB : ∀ j, sp ≤ j → j < sp' →
    (stk'.getD (2 * j) 0#32).toNat < d.nNodes ∧ (stk'.getD (2 * j + 1) 0#32).toNat < d.nNodes) (htop
    : (∀ j, sp ≤ j → j < sp' → DagSubstRel d bvars (stk'.getD (2 * j) 0#32).toNat (stk'.getD (2 * j
    + 1) 0#32).toNat) → DagSubstRel d bvars (stk.getD (2 * sp) 0#32).toNat (stk.getD (2 * sp + 1)
    0#32).toNat) : SubstContOk d bvars bodyTid instTid stk' sp' :=
  ⟨fun j hj => if hlt : j < sp then by
      rcases hpres j hlt with ⟨e0, e1⟩; rw [e0, e1]; exact hcont.1 j (Nat.lt_succ_of_lt hlt)
    else hnewB j (Nat.le_of_not_lt hlt) hj,
   fun hall => hcont.2 fun j hj => if hlt : j < sp then by
      rcases hpres j hlt with ⟨e0, e1⟩
      have hr := hall j (Nat.lt_of_lt_of_le hlt hle); rwa [e0, e1] at hr
    else (show j = sp by omega) ▸ htop fun i _ hhi => hall i hhi⟩
private theorem substContOk_pop {d : DagView} {bvars : List (Nat × Nat)} {bodyTid instTid sp : Nat}
    {stk : List (BitVec 32)} (hcont : SubstContOk d bvars bodyTid instTid stk (sp + 1)) (htop :
    DagSubstRel d bvars (stk.getD (2 * sp) 0#32).toNat (stk.getD (2 * sp + 1) 0#32).toNat) :
    SubstContOk d bvars bodyTid instTid stk sp :=
  substContOk_replace_top hcont (Nat.le_refl _) (fun _ _ => ⟨rfl, rfl⟩) (fun _ h1 h2 => absurd h2
    (Nat.not_lt_of_ge h1)) (fun _ => htop)
private theorem substContOk_push1 {d : DagView} {bvars : List (Nat × Nat)} {bodyTid instTid sp sp' :
    Nat} {stk : List (BitVec 32)} {cu cw : BitVec 32} {cuU cwU : UInt32} (hcont : SubstContOk d
    bvars bodyTid instTid stk (sp + 1)) (hsp' : sp' = sp + 1) (hlen : 2 * sp + 2 ≤ stk.length) (hcu
    : cu = cuU.toBitVec) (hcw : cw = cwU.toBitVec) (hcuLt : cuU.toNat < d.nNodes) (hcwLt : cwU.toNat
    < d.nNodes) (hmk : DagSubstRel d bvars cuU.toNat cwU.toNat → DagSubstRel d bvars (stk.getD (2 *
    sp) 0#32).toNat (stk.getD (2 * sp + 1) 0#32).toNat) : SubstContOk d bvars bodyTid instTid
    ((stk.set (2 * sp) cu).set (2 * sp + 1) cw) sp' := by
  subst hsp'; have hg0 : ((stk.set (2 * sp) cu).set (2 * sp + 1) cw).getD (2 * sp) 0#32 = cu := by
    rw [cpc_list_getD_set_ne _ _ _ (by omega), cpc_list_getD_set_self _ _ _ (by omega)]
  have hg1 : ((stk.set (2 * sp) cu).set (2 * sp + 1) cw).getD (2 * sp + 1) 0#32 = cw :=
    cpc_list_getD_set_self _ _ _ (by simp; omega)
  refine substContOk_replace_top hcont (by omega)
    (fun j hj =>
      ⟨by rw [cpc_list_getD_set_ne _ _ _ (by omega), cpc_list_getD_set_ne _ _ _ (by omega)],
       by rw [cpc_list_getD_set_ne _ _ _ (by omega), cpc_list_getD_set_ne _ _ _ (by omega)]⟩)
    (fun j _ _ => by
      have hjEq : j = sp := (by omega); subst hjEq; rw [hg0, hg1, hcu, hcw]; exact ⟨hcuLt, hcwLt⟩)
    (fun hrel => by
      have hr := hrel sp (Nat.le_refl _) (Nat.lt_succ_self _)
      rw [hg0, hg1, hcu, hcw] at hr; exact hmk hr)
private theorem substContOk_push2 {d : DagView} {bvars : List (Nat × Nat)} {bodyTid instTid sp sp' :
    Nat} {stk : List (BitVec 32)} {u0 w0 u1 w1 : BitVec 32} {u0U w0U u1U w1U : UInt32} (hcont :
    SubstContOk d bvars bodyTid instTid stk (sp + 1)) (hsp' : sp' = sp + 2) (hlen : 2 * sp + 4 ≤
    stk.length) (hu0 : u0 = u0U.toBitVec) (hw0 : w0 = w0U.toBitVec) (hu1 : u1 = u1U.toBitVec) (hw1 :
    w1 = w1U.toBitVec) (hu0Lt : u0U.toNat < d.nNodes) (hw0Lt : w0U.toNat < d.nNodes) (hu1Lt :
    u1U.toNat < d.nNodes) (hw1Lt : w1U.toNat < d.nNodes) (hmk : DagSubstRel d bvars u0U.toNat
    w0U.toNat → DagSubstRel d bvars u1U.toNat w1U.toNat → DagSubstRel d bvars (stk.getD (2 * sp)
    0#32).toNat (stk.getD (2 * sp + 1) 0#32).toNat) : SubstContOk d bvars bodyTid instTid
    ((((stk.set (2 * sp) u0).set (2 * sp + 1) w0).set (2 * (sp + 1)) u1).set (2 * (sp + 1) + 1) w1)
    sp' := by
  subst hsp'
  have hgu0 : ((((stk.set (2 * sp) u0).set (2 * sp + 1) w0).set (2 * (sp + 1)) u1).set (2 * (sp + 1)
      + 1) w1).getD (2 * sp) 0#32 = u0 := by
    rw [cpc_list_getD_set_ne _ _ _ (by omega), cpc_list_getD_set_ne _ _ _ (by omega),
      cpc_list_getD_set_ne _ _ _ (by omega), cpc_list_getD_set_self _ _ _ (by omega)]
  have hgw0 : ((((stk.set (2 * sp) u0).set (2 * sp + 1) w0).set (2 * (sp + 1)) u1).set (2 * (sp + 1)
      + 1) w1).getD (2 * sp + 1) 0#32 = w0 := by
    rw [cpc_list_getD_set_ne _ _ _ (by omega), cpc_list_getD_set_ne _ _ _ (by omega),
      cpc_list_getD_set_self _ _ _ (by simp; omega)]
  have hgu1 : ((((stk.set (2 * sp) u0).set (2 * sp + 1) w0).set (2 * (sp + 1)) u1).set (2 * (sp + 1)
      + 1) w1).getD (2 * (sp + 1)) 0#32 = u1 := by
    rw [cpc_list_getD_set_ne _ _ _ (by omega), cpc_list_getD_set_self _ _ _ (by simp; omega)]
  have hgw1 : ((((stk.set (2 * sp) u0).set (2 * sp + 1) w0).set (2 * (sp + 1)) u1).set (2 * (sp + 1)
    + 1) w1).getD (2 * (sp + 1) + 1) 0#32 = w1 := cpc_list_getD_set_self _ _ _ (by simp; omega)
  refine substContOk_replace_top hcont (by omega)
    (fun j hj =>
      ⟨by rw [cpc_list_getD_set_ne _ _ _ (by omega), cpc_list_getD_set_ne _ _ _ (by omega),
            cpc_list_getD_set_ne _ _ _ (by omega), cpc_list_getD_set_ne _ _ _ (by omega)],
       by rw [cpc_list_getD_set_ne _ _ _ (by omega), cpc_list_getD_set_ne _ _ _ (by omega),
            cpc_list_getD_set_ne _ _ _ (by omega), cpc_list_getD_set_ne _ _ _ (by omega)]⟩)
    (fun j _ _ => by
      rcases (show j = sp ∨ j = sp + 1 by omega) with rfl | rfl
      · rw [hgu0, hgw0, hu0, hw0]; exact ⟨hu0Lt, hw0Lt⟩
      · rw [hgu1, hgw1, hu1, hw1]; exact ⟨hu1Lt, hw1Lt⟩)
    (fun hrel => by
      have hr0 := hrel sp (Nat.le_refl _) (by omega)
      have hr1 := hrel (sp + 1) (by omega) (by omega)
      rw [hgu0, hgw0, hu0, hw0] at hr0; rw [hgu1, hgw1, hu1, hw1] at hr1; exact hmk hr0 hr1)
private def SubstPoolLoopInv (d : DagView) (scrBase : BitVec 64) (Rscr : Mem 64 → Prop) (stk : List
    (BitVec 32)) (sp1 capN startK u w : Nat) (unr wnr : NodeRec) (huPool : unr.a0.toNat +
    unr.a1.toNat ≤ (d.poolForNode u).size) (hwPool : wnr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode
    w).size) (spC : BitVec 64) (ciW : BitVec 32) (mI : Mem 64) : Prop :=
  startK ≤ ciW.toNat ∧ ciW.toNat ≤ unr.a1.toNat ∧ spC.toNat = sp1 + (ciW.toNat - startK) ∧ spC.toNat
    ≤ capN ∧ ∃ stkC : List (BitVec 32), stkC.length = 2 * capN ∧ (array (t := i32) scrBase stkC ⋆
    Rscr) mI ∧ (∀ j < sp1, stkC.getD (2 * j) 0#32 = stk.getD (2 * j) 0#32 ∧ stkC.getD (2 * j + 1)
    0#32 = stk.getD (2 * j + 1) 0#32) ∧ (∀ i, startK ≤ i → i < ciW.toNat → (hi : i < unr.a1.toNat) →
    stkC.getD (2 * (sp1 + (i - startK))) 0#32 = (((d.poolForNode u)[unr.a0.toNat +
    i]'(by omega)).toBitVec) ∧ stkC.getD (2 * (sp1 + (i - startK)) + 1) 0#32 = (((d.poolForNode
    w)[wnr.a0.toNat + i]'(by omega)).toBitVec))
private theorem substPoolLoopInv_step {d : DagView} {scrBase : BitVec 64} {Rscr : Mem 64 → Prop}
    {stk stkC : List (BitVec 32)} {sp1 capN startK u w : Nat} {unr wnr : NodeRec} {huPool :
    unr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode u).size} {hwPool : wnr.a0.toNat + unr.a1.toNat ≤
    (d.poolForNode w).size} {spC spC' : BitVec 64} {ciW ciW' : BitVec 32} {mI2 : Mem 64} (hciLo :
    startK ≤ ciW.toNat) (hciLt : ciW.toNat < unr.a1.toNat) (hspCEq : spC.toNat = sp1 + (ciW.toNat -
    startK)) (hspCLt : spC.toNat < capN) (hciSucc : ciW'.toNat = ciW.toNat + 1) (hspCSucc :
    spC'.toNat = spC.toNat + 1) (hstkCLen : stkC.length = 2 * capN) (hmI2 : (array (t := i32)
    scrBase ((stkC.set (2 * spC.toNat) (((d.poolForNode u)[unr.a0.toNat +
    ciW.toNat]'(by omega)).toBitVec)).set (2 * spC.toNat + 1) (((d.poolForNode w)[wnr.a0.toNat +
    ciW.toNat]'(by omega)).toBitVec)) ⋆ Rscr) mI2) (hpresC : ∀ j < sp1, stkC.getD (2 * j) 0#32 =
    stk.getD (2 * j) 0#32 ∧ stkC.getD (2 * j + 1) 0#32 = stk.getD (2 * j + 1) 0#32) (hpushedC : ∀ i,
    startK ≤ i → i < ciW.toNat → (hi : i < unr.a1.toNat) → stkC.getD (2 * (sp1 + (i - startK))) 0#32
    = (((d.poolForNode u)[unr.a0.toNat + i]'(by omega)).toBitVec) ∧ stkC.getD (2 * (sp1 + (i -
    startK)) + 1) 0#32 = (((d.poolForNode w)[wnr.a0.toNat + i]'(by omega)).toBitVec)) :
    SubstPoolLoopInv d scrBase Rscr stk sp1 capN startK u w unr wnr huPool hwPool spC' ciW' mI2 :=
    by
  refine ⟨(by omega), (by omega), (by omega), (by omega), _, (by simp [hstkCLen]), hmI2,
    fun j hj =>
      ⟨by rw [cpc_list_getD_set_ne _ _ _ (by omega), cpc_list_getD_set_ne _ _ _ (by omega)]
          exact (hpresC j hj).1,
       by rw [cpc_list_getD_set_ne _ _ _ (by omega), cpc_list_getD_set_ne _ _ _ (by omega)]
          exact (hpresC j hj).2⟩,
    fun i hlo hhi hiA1 => by
      by_cases hilt : i < ciW.toNat
      · exact
          ⟨by rw [cpc_list_getD_set_ne _ _ _ (by omega), cpc_list_getD_set_ne _ _ _ (by omega)]
              exact (hpushedC i hlo hilt hiA1).1,
           by rw [cpc_list_getD_set_ne _ _ _ (by omega), cpc_list_getD_set_ne _ _ _ (by omega)]
              exact (hpushedC i hlo hilt hiA1).2⟩
      · have hiEq : i = ciW.toNat := by omega
        subst hiEq; rw [show sp1 + (ciW.toNat - startK) = spC.toNat by omega]
        exact
          ⟨by rw [cpc_list_getD_set_ne _ _ _ (by omega), cpc_list_getD_set_self _ _ _ (by omega)],
           by rw [cpc_list_getD_set_self _ _ _ (by simp; omega)]⟩⟩
private theorem substContOk_push_pool {d : DagView} {bvars : List (Nat × Nat)} {bodyTid instTid sp
    spC startK u w : Nat} {stk stkC : List (BitVec 32)} {unr wnr : NodeRec} (hcont : SubstContOk d
    bvars bodyTid instTid stk (sp + 1)) (hskLe : startK ≤ unr.a1.toNat) (hspC : spC = sp +
    (unr.a1.toNat - startK)) (huPool : unr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode u).size) (hwPool
    : wnr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode w).size) (hpres : ∀ j < sp, stkC.getD (2 * j)
    0#32 = stk.getD (2 * j) 0#32 ∧ stkC.getD (2 * j + 1) 0#32 = stk.getD (2 * j + 1) 0#32) (hpushed
    : ∀ i, startK ≤ i → (hi : i < unr.a1.toNat) → stkC.getD (2 * (sp + (i - startK))) 0#32 =
    (((d.poolForNode u)[unr.a0.toNat + i]'(by omega)).toBitVec) ∧ stkC.getD (2 * (sp + (i - startK))
    + 1) 0#32 = (((d.poolForNode w)[wnr.a0.toNat + i]'(by omega)).toBitVec)) (hchildLt : ∀ i, startK
    ≤ i → (hi : i < unr.a1.toNat) → ((d.poolForNode u)[unr.a0.toNat + i]'(by omega)).toNat <
    d.nNodes ∧ ((d.poolForNode w)[wnr.a0.toNat + i]'(by omega)).toNat < d.nNodes) (hmk : (∀ k,
    startK ≤ k → k < unr.a1.toNat → ((d.poolForNode u)[unr.a0.toNat + k]?).isSome = true ∧
    ((d.poolForNode w)[wnr.a0.toNat + k]?).isSome = true) → (∀ k, startK ≤ k → k < unr.a1.toNat → ∀
    cu cw, (d.poolForNode u)[unr.a0.toNat + k]? = some cu → (d.poolForNode w)[wnr.a0.toNat + k]? =
    some cw → DagSubstRel d bvars cu.toNat cw.toNat) → DagSubstRel d bvars (stk.getD (2 * sp)
    0#32).toNat (stk.getD (2 * sp + 1) 0#32).toNat) : SubstContOk d bvars bodyTid instTid stkC spC
    := by
  refine substContOk_replace_top hcont (by omega) hpres
    (fun j hlo hhi => by
      have hiLt : startK + (j - sp) < unr.a1.toNat := by omega
      rcases hpushed (startK + (j - sp)) (by omega) hiLt with ⟨e0, e1⟩
      have hidx : sp + (startK + (j - sp) - startK) = j := by omega
      rw [hidx] at e0 e1; rw [e0, e1]; exact hchildLt (startK + (j - sp)) (by omega) hiLt)
    (fun hrel => hmk
      (fun k _ hk => ⟨(by rw [Array.getElem?_eq_getElem (by omega)]; rfl),
                      (by rw [Array.getElem?_eq_getElem (by omega)]; rfl)⟩)
      (fun k hkLo hkHi cu cw hcu hcw => by
        rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at hcu
        rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at hcw; subst hcu hcw
        have hr := hrel (sp + (k - startK)) (by omega) (by omega)
        rcases hpushed k hkLo hkHi with ⟨e0, e1⟩; rwa [e0, e1] at hr))
private theorem subst_app_children_lt {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    {u w : Nat} {unr wnr : NodeRec}
    (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (huLt : u < (⟨p, c⟩ : DagView).nNodes) (hwLt : w < (⟨p, c⟩ : DagView).nNodes)
    (hunr : (⟨p, c⟩ : DagView).nodeRec? u = some unr)
    (hwnr : (⟨p, c⟩ : DagView).nodeRec? w = some wnr)
    (huar : unr.ar = .symApp) (hwar : wnr.ar = .symApp) (ha1 : unr.a1 = wnr.a1)
    (huPool : unr.a0.toNat + unr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode u).size)
    (hwPool : wnr.a0.toNat + unr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode w).size) :
    ∀ i, 1 ≤ i → (hi : i < unr.a1.toNat) → (((⟨p, c⟩ : DagView).poolForNode u)[unr.a0.toNat +
      i]'(by omega)).toNat < (⟨p, c⟩ : DagView).nNodes ∧ (((⟨p, c⟩ : DagView).poolForNode
      w)[wnr.a0.toNat + i]'(by omega)).toNat <
        (⟨p, c⟩ : DagView).nNodes := fun i hlo hi => by
  have hunb := (nodeRec_bounds_of_rawDagCtx hctx huLt hunr).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 huar
  have hwnb := (nodeRec_bounds_of_rawDagCtx hctx hwLt hwnr).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hwar
  have ha1N : unr.a1.toNat = wnr.a1.toNat := congrArg UInt32.toNat ha1
  have hu1 := (hunb.2.2.2 (by omega)).2 (i - 1) (by omega) (by omega)
  have hw1 := (hwnb.2.2.2 (by omega)).2 (i - 1) (by omega) (by omega)
  have huEq : ((⟨p, c⟩ : DagView).poolForNode u)[unr.a0.toNat + 1 + (i - 1)]'(by omega) =
      ((⟨p, c⟩ : DagView).poolForNode u)[unr.a0.toNat + i]'(by omega) := by congr 1; omega
  have hwEq : ((⟨p, c⟩ : DagView).poolForNode w)[wnr.a0.toNat + 1 + (i - 1)]'(by omega) =
      ((⟨p, c⟩ : DagView).poolForNode w)[wnr.a0.toNat + i]'(by omega) := by congr 1; omega
  exact ⟨Nat.lt_trans (huEq ▸ hu1) huLt, Nat.lt_trans (hwEq ▸ hw1) hwLt⟩
private theorem subst_pooled_children_lt {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {p :
    Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort} {allSyms : Array (SymKind ×
    FunSig)} {allNodes : Array ValidNodeInfo} {u w : Nat} {unr wnr : NodeRec} (hctx : RawDagCtx
    .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) (huLt : u < (⟨p, c⟩ :
    DagView).nNodes) (hwLt : w < (⟨p, c⟩ : DagView).nNodes) (hunr : (⟨p, c⟩ : DagView).nodeRec? u =
    some unr) (hwnr : (⟨p, c⟩ : DagView).nodeRec? w = some wnr) (huar : unr.ar = .pooled) (hwar :
    wnr.ar = .pooled) (hop : wnr.op = unr.op) (ha1 : unr.a1 = wnr.a1) (huPool : unr.a0.toNat +
    unr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode u).size) (hwPool : wnr.a0.toNat + unr.a1.toNat ≤
    ((⟨p, c⟩ : DagView).poolForNode w).size) :
    let startK := if unr.op == NodeOp.dtUpdater.toUInt16 then 1 else 0
    ∀ i, startK ≤ i → (hi : i < unr.a1.toNat) → (((⟨p, c⟩ : DagView).poolForNode u)[unr.a0.toNat +
      i]'(by omega)).toNat < (⟨p, c⟩ : DagView).nNodes ∧ (((⟨p, c⟩ : DagView).poolForNode
      w)[wnr.a0.toNat + i]'(by omega)).toNat <
        (⟨p, c⟩ : DagView).nNodes := fun i hlo hi => by
  have hunb := (nodeRec_bounds_of_rawDagCtx hctx huLt hunr).2.2.2.2.2.2.2.2.2.2.2.2.2.1 huar
  have hwnb := (nodeRec_bounds_of_rawDagCtx hctx hwLt hwnr).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hwar
  have ha1N : unr.a1.toNat = wnr.a1.toNat := congrArg UInt32.toNat ha1
  rcases hunb.2 with ⟨huU, _, hu3, huUpdB⟩ | ⟨huNU, _, huGenB⟩
  · have hwU : wnr.op = NodeOp.dtUpdater.toUInt16 := hop.trans huU
    simp only [huU, beq_self_eq_true, ↓reduceIte] at hlo
    rcases hwnb.2 with ⟨_, _, _, hwUpdB⟩ | ⟨hwNU, _⟩
    · rcases huUpdB (by omega) (by omega) (by omega) with ⟨_, hu1, hu2⟩
      rcases hwUpdB (by omega) (by omega) (by omega) with ⟨_, hw1, hw2⟩
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
      · exact ⟨Nat.lt_trans hu1 huLt, Nat.lt_trans hw1 hwLt⟩
      · exact ⟨Nat.lt_trans hu2 huLt, Nat.lt_trans hw2 hwLt⟩
    · exact absurd hwU hwNU
  · have hwNU : wnr.op ≠ NodeOp.dtUpdater.toUInt16 := by rwa [hop]
    rcases hwnb.2 with ⟨hwU, _⟩ | ⟨_, _, hwGenB⟩
    · exact absurd hwU hwNU
    · exact ⟨Nat.lt_trans (huGenB i hi (by omega)) huLt, Nat.lt_trans (hwGenB i (by omega)
        (by omega)) hwLt⟩
private noncomputable abbrev substPool0EqExpr
    (uAddr upbArg wAddr wpbArg : Arg Val i64)
    (okExpr : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .load i32 uAddr fun ld =>
  .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun p_65 =>
  .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (upbArg, .var p_65.1, ()) fun p_66 =>
  .load i32 wAddr fun ld =>
  .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun p_67 =>
  .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (wpbArg, .var p_67.1, ()) fun p_68 =>
  .let_ ⟨.cmp .ne i32 .bool rfl, (.var p_66.1, .var p_68.1, ())⟩ fun p_69 =>
  .jnz (.var p_69.1) (.ret (.imm 0, ())) okExpr
private theorem wp_subst_pool0_eq {Γ : Env} {Q : Post [i64]} {X : XPost} {mL : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    {u w : Nat} {unr wnr : NodeRec} {Rdag RnrU RnrW : Mem 64 → Prop}
    {uAddr upbArg wAddr wpbArg : Arg Val i64} {okExpr : Expr Val Cont [i64]}
    (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rdag) mL)
    (hmUnr : (bytes (rawNodeAddr in0Ptr certPtr in0 cert u)
      (rawNodeRec in0 cert u).toBytes ⋆ RnrU) mL)
    (hmWnr : (bytes (rawNodeAddr in0Ptr certPtr in0 cert w)
      (rawNodeRec in0 cert w).toBytes ⋆ RnrW) mL)
    (huAddr : uAddr.val = rawNodeAddr in0Ptr certPtr in0 cert u)
    (hwAddr : wAddr.val = rawNodeAddr in0Ptr certPtr in0 cert w)
    (hupb : upbArg.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ u))
      in0Ptr certPtr in0 cert)
    (hwpb : wpbArg.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ w))
      in0Ptr certPtr in0 cert)
    (hua0Eq : (rawNodeRec in0 cert u).a0 = unr.a0.toBitVec)
    (hwa0Eq : (rawNodeRec in0 cert w).a0 = wnr.a0.toBitVec)
    (hu0Lt : unr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode u).size)
    (hw0Lt : wnr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode w).size) (herr0 : Q (0#64, ()) mL)
    (hok : ((⟨p, c⟩ : DagView).poolForNode u)[unr.a0.toNat]? =
      ((⟨p, c⟩ : DagView).poolForNode w)[wnr.a0.toNat]? → wp Γ Q X okExpr mL) :
    wp Γ Q X (substPool0EqExpr uAddr upbArg wAddr wpbArg okExpr) mL := by
  refine wp_ld_nr_a0 hmUnr huAddr ?_
  frecipe fg; refine wp_call_rd_pool_at hRd32 hctx hmDag hupb (nid := u) (idx := unr.a0.toNat)
    (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, hua0Eq, UInt32.toNat_toBitVec]) hu0Lt ?_
  refine wp_ld_nr_a0 hmWnr hwAddr ?_
  frecipe fg; refine wp_call_rd_pool_at hRd32 hctx hmDag hwpb (nid := w) (idx := wnr.a0.toNat)
    (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, hwa0Eq, UInt32.toNat_toBitVec]) hw0Lt ?_
  frecipe guard_f herr0; refine hok ?_
  rw [Array.getElem?_eq_getElem hu0Lt, Array.getElem?_eq_getElem hw0Lt]
  congr 1; exact UInt32.toBitVec_inj.mp hc
private noncomputable abbrev substPoolLoopExpr
    (uAddr wAddr capArg scrArg upbArg wpbArg sp1Arg : Arg Val i64)
    (sciArg : Arg Val i32) (Jexit : Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i32]])
    (fun Js_5 =>
      .cons (fun p_67 =>
        .let_ ⟨.add i64, (uAddr, .imm 4, ())⟩ fun p_68 =>
        .load i32 (.var p_68.1) fun ld =>
        .let_ ⟨.cmp .ult i32 .bool rfl, (.var p_67.2.1, .var ld, ())⟩ fun p_69 =>
        .jnz (.var p_69.1)
          (.let_ ⟨.cmp .uge i64 .bool rfl, (.var p_67.1, capArg, ())⟩ fun p_70 =>
           .jnz (.var p_70.1) (.ret (.imm 0, ()))
             (.let_ ⟨.shl i64, (.var p_67.1, .imm 1, ())⟩ fun p_71 =>
              .let_ ⟨.mul i64, (.var p_71.1, .imm 4, ())⟩ fun p_72 =>
              .let_ ⟨.add i64, (scrArg, .var p_72.1, ())⟩ fun p_73 =>
              .load i32 uAddr fun ld =>
              .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun p_74 =>
              .let_ ⟨.zext 32 64, (.var p_67.2.1, ())⟩ fun p_75 =>
              .let_ ⟨.add i64, (.var p_74.1, .var p_75.1, ())⟩ fun p_76 =>
              .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
                (upbArg, .var p_76.1, ()) fun p_77 =>
              .store (.var p_77.1) (.var p_73.1)
                (.let_ ⟨.shl i64, (.var p_67.1, .imm 1, ())⟩ fun p_78 =>
                 .let_ ⟨.add i64, (.var p_78.1, .imm 1, ())⟩ fun p_79 =>
                 .let_ ⟨.mul i64, (.var p_79.1, .imm 4, ())⟩ fun p_80 =>
                 .let_ ⟨.add i64, (scrArg, .var p_80.1, ())⟩ fun p_81 =>
                 .load i32 wAddr fun ld =>
                 .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun p_82a =>
                 .let_ ⟨.zext 32 64, (.var p_67.2.1, ())⟩ fun p_82 =>
                 .let_ ⟨.add i64, (.var p_82a.1, .var p_82.1, ())⟩ fun p_82b =>
                 .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
                   (wpbArg, .var p_82b.1, ()) fun p_82c =>
                 .store (.var p_82c.1) (.var p_81.1)
                   (.let_ ⟨.add i64, (.var p_67.1, .imm 1, ())⟩ fun p_82d =>
                    .let_ ⟨.add i32, (.var p_67.2.1, .imm 1, ())⟩ fun p_83 =>
                    .jump Js_5.1 (.var p_82d.1, .var p_83.1, ())))))
          (.jump Jexit (.var p_67.1, ())))
      .nil)
    fun Js => .jump Js.1 (sp1Arg, sciArg, ())
private theorem wp_subst_pool_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {mL : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {in0Ptr certPtr workPtr capW sp1 : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    {wl : WorkLayout} {remScr bodyTid instTid startK u w : Nat}
    {bvars : List (Nat × Nat)} {ws : CpcWork} {F : Mem 64 → Prop}
    {stk : List (BitVec 32)} {unr wnr : NodeRec}
    {uAddr wAddr capArg scrArg upbArg wpbArg sp1Arg : Arg Val i64}
    {sciArg : Arg Val i32} {Jexit : Cont [i64]}
    (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (huLt : u < p.nodes.size + c.nodesX.size) (hwLt : w < p.nodes.size + c.nodesX.size)
    (huAddr : uAddr.val = rawNodeAddr in0Ptr certPtr in0 cert u)
    (hwAddr : wAddr.val = rawNodeAddr in0Ptr certPtr in0 cert w) (hcapArg : capArg.val = capW)
    (hscrArg : scrArg.val = workPtr + BitVec.ofNat 64 wl.scratchOff)
    (hupb : upbArg.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ u))
      in0Ptr certPtr in0 cert)
    (hwpb : wpbArg.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ w))
      in0Ptr certPtr in0 cert)
    (hsp1Arg : sp1Arg.val = sp1) (hsciVal : sciArg.val.toNat = startK)
    (hskLe : startK ≤ unr.a1.toNat) (hsp1Le : sp1.toNat ≤ capW.toNat)
    (h8capFit : 8 * capW.toNat < 2 ^ 64) (hstkLen : stk.length = 2 * capW.toNat)
    (hmL : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stk ⋆
      cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr (2 * capW.toNat) ws F) mL)
    (hcont1 : SubstContOk ⟨p, c⟩ bvars bodyTid instTid stk (sp1.toNat + 1))
    (hua0Eq : (rawNodeRec in0 cert u).a0 = unr.a0.toBitVec)
    (hua1Eq : (rawNodeRec in0 cert u).a1 = unr.a1.toBitVec)
    (hwa0Eq : (rawNodeRec in0 cert w).a0 = wnr.a0.toBitVec)
    (huPoolD : unr.a0.toNat + unr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode u).size)
    (hwPoolD : wnr.a0.toNat + unr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode w).size)
    (hret0 : ∀ {m' : Mem 64} {stk' : List (BitVec 32)}, stk'.length = 2 * capW.toNat →
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stk' ⋆
        cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr (2 * capW.toNat) ws F) m' →
      Q (0#64, ()) m')
    (hJspC3 : ∀ xs mNext,
      (xs.1.toNat ≤ capW.toNat ∧ ∃ stkNext : List (BitVec 32), stkNext.length = 2 * capW.toNat ∧
        (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkNext ⋆
          cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr (2 * capW.toNat) ws F) mNext ∧
        SubstContOk ⟨p, c⟩ bvars bodyTid instTid stkNext xs.1.toNat) →
      Jexit xs mNext)
    (hchildLt : ∀ i, startK ≤ i → (hi : i < unr.a1.toNat) →
      (((⟨p, c⟩ : DagView).poolForNode u)[unr.a0.toNat + i]'(by omega)).toNat <
        (⟨p, c⟩ : DagView).nNodes ∧
      (((⟨p, c⟩ : DagView).poolForNode w)[wnr.a0.toNat + i]'(by omega)).toNat <
        (⟨p, c⟩ : DagView).nNodes)
    (hmk : (∀ k, startK ≤ k → k < unr.a1.toNat →
        (((⟨p, c⟩ : DagView).poolForNode u)[unr.a0.toNat + k]?).isSome = true ∧
        (((⟨p, c⟩ : DagView).poolForNode w)[wnr.a0.toNat + k]?).isSome = true) →
      (∀ k, startK ≤ k → k < unr.a1.toNat → ∀ cu cw,
        ((⟨p, c⟩ : DagView).poolForNode u)[unr.a0.toNat + k]? = some cu →
        ((⟨p, c⟩ : DagView).poolForNode w)[wnr.a0.toNat + k]? = some cw →
        DagSubstRel ⟨p, c⟩ bvars cu.toNat cw.toNat) →
      DagSubstRel ⟨p, c⟩ bvars (stk.getD (2 * sp1.toNat) 0#32).toNat
        (stk.getD (2 * sp1.toNat + 1) 0#32).toNat) :
    wp Γ Q X
      (substPoolLoopExpr uAddr wAddr capArg scrArg upbArg wpbArg sp1Arg sciArg Jexit) mL := by
  let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff; dsimp only [Arg.val] at hcapArg hscrArg
  refine wp_loop_inv_mu (ts := [i64, i32])
    (fun ⟨spC, ciW, ⟨⟩⟩ mI =>
      SubstPoolLoopInv ⟨p, c⟩ scrBase
        (cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr (2 * capW.toNat) ws F)
        stk sp1.toNat capW.toNat startK u w unr wnr huPoolD hwPoolD spC ciW mI)
    (fun ⟨_, ciW, ⟨⟩⟩ => unr.a1.toNat - ciW.toNat) (fun _ hJI => by
      c0_hfast_nogrp_nobound; rw [hsp1Arg]; exact hJI (sp1, sciArg.val, ()) mL
        ⟨by rw [hsciVal]; exact Nat.le_refl _, by rw [hsciVal]; exact hskLe,
         by rw [hsciVal]; omega, hsp1Le, stk, hstkLen, hmL,
         fun _ _ => ⟨rfl, rfl⟩, fun _ _ h2 _ => by rw [hsciVal] at h2; omega⟩)
    (fun _ ⟨spC, ciW, ⟨⟩⟩ mI
      ⟨hciLo, hciLe, hspCEq, hspCLe, stkC, hstkCLen, hmI, hpresC, hpushedC⟩ ihI => ?_)
  dsimp (config := { zeta := false }) only [Blocks.get_here]
  rcases cpcWorkRestFrame_node hctx huLt hmI with ⟨_, _, _, hmUnrI⟩
  frecipe fg; refine wp_ld_nr_a1 hmUnrI (by dsimp only [Arg.val] at huAddr ⊢; rw [huAddr]; rfl) ?_
  frecipe split1
  · have hciLt : ciW.toNat < unr.a1.toNat := by
      have h1 : ciW.toNat < (rawNodeRec in0 cert u).a1.toNat := hc
      rwa [hua1Eq, UInt32.toNat_toBitVec] at h1
    frecipe guard_f (hret0 hstkCLen hmI); have hspCLtCap : spC.toNat < capW.toNat := by
      have h1 : ¬ capW.toNat ≤ spC.toNat := by dsimp only [Arg.val] at hc; rwa [hcapArg] at hc
      omega
    rcases cpcWorkRestFrame_node hctx huLt hmI with ⟨_, _, hmDagI0, hmUnrI0⟩
    c0_hfast_nogrp_nobound; refine wp_ld_nr_a0 hmUnrI0 huAddr ?_
    c0_hfast_nogrp_nobound; refine wp_call_rd_pool_at hRd32 hctx hmDagI0 hupb (nid := u)
      (idx := unr.a0.toNat + ciW.toNat)
      ((cpc_bv64_sw_add_toNat _ _).trans (by rw [hua0Eq, UInt32.toNat_toBitVec])) (by omega) ?_
    refine wp_store_array32 hmI (i := 2 * spC.toNat)
      (by dsimp only [Arg.val]; rw [hscrArg]; exact stk_even_addr scrBase spC (by omega))
      (by omega) fun mI1 hmI1 => ?_
    rcases cpcWorkRestFrame_node hctx hwLt hmI1 with ⟨_, _, hmDagI1, hmWnrI1⟩
    c0_hfast_nogrp_nobound; refine wp_ld_nr_a0 hmWnrI1 hwAddr ?_
    c0_hfast_nogrp_nobound; refine wp_call_rd_pool_at hRd32 hctx hmDagI1 hwpb (nid := w)
      (idx := wnr.a0.toNat + ciW.toNat)
      ((cpc_bv64_sw_add_toNat _ _).trans (by rw [hwa0Eq, UInt32.toNat_toBitVec])) (by omega) ?_
    refine wp_store_array32 hmI1 (i := 2 * spC.toNat + 1)
      (by dsimp only [Arg.val]; rw [hscrArg]; exact stk_odd_addr scrBase spC (by omega))
      (by simp [hstkCLen]; omega) fun mI2 hmI2 => ?_
    have hciSucc : (ciW + (1 : Val i32)).toNat = ciW.toNat + 1 := by
      have := unr.a1.toBitVec.isLt
      exact cpc_bv32_succ_val_toNat (by change unr.a1.toNat < 2 ^ 32 at this; omega)
    have hspCSucc := bv64_add1_val_toNat (x := spC) (by omega)
    c0_hfast_nogrp_nobound; exact ihI (spC + (1 : Val i64), ciW + (1 : Val i32), ()) mI2
      (by dsimp only; rw [hciSucc]; omega)
      (substPoolLoopInv_step hciLo hciLt hspCEq hspCLtCap hciSucc hspCSucc hstkCLen hmI2
        hpresC hpushedC)
  · have hciGe : unr.a1.toNat ≤ ciW.toNat := by
      have h1 : ¬ ciW.toNat < (rawNodeRec in0 cert u).a1.toNat := hc
      rw [hua1Eq] at h1; exact Nat.le_of_not_lt h1
    c0_hfast_nogrp_nobound; exact hJspC3 (spC, ()) mI ⟨hspCLe, stkC, hstkCLen, hmI,
      substContOk_push_pool (spC := spC.toNat) hcont1 hskLe (by omega) huPoolD hwPoolD hpresC
        (fun i h1 h2 => hpushedC i h1 (by omega) h2) hchildLt hmk⟩
private noncomputable abbrev substVarBranchExpr
    (uAddr qpbaseArg in0Arg certArg stepBaseArg tidxArg sp1Arg : Arg Val i64)
    (nvArg bpoArg uArg wArg : Arg Val i32) (Jexit : Cont [i64]) : Expr Val Cont [i64] :=
  .load i32 uAddr fun ld_12 =>
  .group (sig := [[i32, i32]])
    (fun Js_2 =>
      .cons (fun p_48 =>
        .let_ ⟨.cmp .ult i32 .bool rfl, (.var p_48.2.1, nvArg, ())⟩ fun p_49 =>
        .jnz (.var p_49.1)
          (.let_ ⟨.zext 32 64, (bpoArg, ())⟩ fun p_50 =>
           .let_ ⟨.zext 32 64, (.var p_48.2.1, ())⟩ fun p_51 =>
           .let_ ⟨.add i64, (.var p_50.1, .var p_51.1, ())⟩ fun p_52 =>
           .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
             (qpbaseArg, .var p_52.1, ()) fun p_53 =>
           .call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_addr"
             (in0Arg, certArg, .var p_53.1, ()) fun p_54 =>
           .group (sig := [[i32]])
             (fun _ =>
               .cons (fun p =>
                 .let_ ⟨.add i32, (.var p_48.2.1, .imm 1, ())⟩ fun p_55 =>
                 .jump Js_2.1 (.var p.1, .var p_55.1, ()))
               .nil)
             fun Js =>
               .load i32 (.var p_54.1) fun ld =>
               .let_ ⟨.cmp .eq i32 .bool rfl, (.var ld, .var ld_12, ())⟩ fun p_55 =>
               .jnz (.var p_55.1)
                 (.let_ ⟨.zext 32 64, (.var p_48.2.1, ())⟩ fun p_56 =>
                  .let_ ⟨.add i64, (tidxArg, .var p_56.1, ())⟩ fun p_57 =>
                  .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
                    (stepBaseArg, .var p_57.1, ()) fun p =>
                  .let_ ⟨.cmp .ne i32 .bool rfl, (wArg, .var p.1, ())⟩ fun p =>
                  .jnz (.var p.1) (.ret (.imm 0, ())) (.jump Js.1 (.imm 1, ())))
                 (.jump Js.1 (.var p_48.1, ())))
          (.let_ ⟨.cmp .eq i32 .bool rfl, (.var p_48.1, .imm 0, ())⟩ fun p =>
           .jnz (.var p.1)
             (.let_ ⟨.cmp .ne i32 .bool rfl, (uArg, wArg, ())⟩ fun p =>
              .jnz (.var p.1) (.ret (.imm 0, ())) (.jump Jexit (sp1Arg, ())))
             (.jump Jexit (sp1Arg, ()))))
      .nil)
    fun Js => .jump Js.1 (.imm 0, .imm 0, ())
private theorem wp_subst_var_branch {Γ : Env} {Q : Post [i64]} {X : XPost} {mL : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    {in0Ptr certPtr workPtr stepBase targsIdx capW sp1 : BitVec 64}
    {qTid uW wW : BitVec 32} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    {wl : WorkLayout} {remScr stepWordOff nv bodyTid instTid : Nat}
    {ws : CpcWork} {F RdagL RnrU : Mem 64 → Prop} {qnr unr : NodeRec}
    {targs : List UInt32} {stk : List (BitVec 32)} {bvarSym : Nat → Nat} {bvars : List (Nat × Nat)}
    {uAddr qpbaseArg in0Arg certArg stepBaseArg tidxArg sp1Arg : Arg Val i64}
    {nvArg bpoArg uArg wArg : Arg Val i32} {Jexit : Cont [i64]}
    (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hmDagL : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ RdagL) mL)
    (hmUnr : (bytes (rawNodeAddr in0Ptr certPtr in0 cert uW.toNat)
      (rawNodeRec in0 cert uW.toNat).toBytes ⋆ RnrU) mL)
    (hmL : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stk ⋆
      cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr (2 * capW.toNat) ws F) mL)
    (hstkLen : stk.length = 2 * capW.toNat) (hsp1Le : sp1.toNat ≤ capW.toNat)
    (hcont1 : SubstContOk ⟨p, c⟩ bvars bodyTid instTid stk (sp1.toNat + 1))
    (huGetD : stk.getD (2 * sp1.toNat) 0#32 = uW) (hwGetD : stk.getD (2 * sp1.toNat + 1) 0#32 = wW)
    (huLt : uW.toNat < p.nodes.size + c.nodesX.size)
    (hwLt : wW.toNat < p.nodes.size + c.nodesX.size)
    (hunr : (⟨p, c⟩ : DagView).nodeRec? uW.toNat = some unr)
    (hua0Eq : (rawNodeRec in0 cert uW.toNat).a0 = unr.a0.toBitVec)
    (huVar : dagIsVarSymNodeB ⟨p, c⟩ uW.toNat = true) (hnvDef : nv = qnr.a1.toNat - 1)
    (hqpoolLe : qnr.a0.toNat + qnr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode qTid.toNat).size)
    (hqchildLt : ∀ j (_hj : j < qnr.a1.toNat)
      (h : qnr.a0.toNat + j < ((⟨p, c⟩ : DagView).poolForNode qTid.toNat).size),
      (((⟨p, c⟩ : DagView).poolForNode qTid.toNat)[qnr.a0.toNat + j]'h).toNat <
        (⟨p, c⟩ : DagView).nNodes)
    (hbvarOf : ∀ i (hi : qnr.a0.toNat + i < ((⟨p, c⟩ : DagView).poolForNode qTid.toNat).size)
      {vnr : NodeRec},
      (⟨p, c⟩ : DagView).nodeRec?
        (((⟨p, c⟩ : DagView).poolForNode qTid.toNat)[qnr.a0.toNat + i]'hi).toNat = some vnr →
      bvarSym i = vnr.a0.toNat)
    (hbvarsDef : bvars = (List.range nv).map fun i => (bvarSym i, (targs.getD i 0).toNat))
    (hbvarsNd : (bvars.map Prod.fst).Nodup)
    (hstepBase4 : stepBase = certPtr + BitVec.ofNat 64 (4 * stepWordOff))
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (htargsBnd : 4 * (stepWordOff + targsIdx.toNat + nv) ≤ cert.length)
    (htargsEq : targs = ((List.range nv).map fun j =>
      UInt32.ofNat (u32AtBytes cert (stepWordOff + targsIdx.toNat + j))))
    (huAddr : uAddr.val = rawNodeAddr in0Ptr certPtr in0 cert uW.toNat)
    (hqpbase : qpbaseArg.val =
      rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ qTid.toNat))
        in0Ptr certPtr in0 cert)
    (hin0 : in0Arg.val = in0Ptr) (hcert : certArg.val = certPtr)
    (hsbase : stepBaseArg.val = stepBase) (htidx : tidxArg.val = targsIdx)
    (hsp1Arg : sp1Arg.val = sp1) (hnvArg : nvArg.val.toNat = nv)
    (hbpoArg : bpoArg.val = qnr.a0.toBitVec) (huArg : uArg.val = uW) (hwArg : wArg.val = wW)
    (herr0 : Q (0#64, ()) mL)
    (hJsp : ∀ xs mNext,
      (xs.1.toNat ≤ capW.toNat ∧ ∃ stkNext : List (BitVec 32), stkNext.length = 2 * capW.toNat ∧
        (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkNext ⋆
          cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr (2 * capW.toNat) ws F) mNext ∧
        SubstContOk ⟨p, c⟩ bvars bodyTid instTid stkNext xs.1.toNat) →
      Jexit xs mNext) :
    wp Γ Q X (substVarBranchExpr uAddr qpbaseArg in0Arg certArg stepBaseArg tidxArg sp1Arg
      nvArg bpoArg uArg wArg Jexit) mL := by
  let d : DagView := ⟨p, c⟩; dsimp only [Arg.val] at htidx hbpoArg huArg hwArg
  refine wp_ld_nr_a0 hmUnr huAddr ?_
  c0_hfast_nogrp_nobound; refine wp_loop_inv_mu (ts := [i32, i32])
    (fun ⟨foundW, idxW, ⟨⟩⟩ mI => mI = mL ∧ idxW.toNat ≤ nv ∧
      ((foundW = 0#32 ∧ ∀ i < idxW.toNat, bvarSym i ≠ unr.a0.toNat) ∨
        (foundW = 1#32 ∧ (unr.a0.toNat, wW.toNat) ∈ bvars)))
    (fun ⟨_, idxW, ⟨⟩⟩ => nv - idxW.toNat) (fun _ hJI => by
      c0_hfast_nogrp_nobound; exact hJI (0#32, 0#32, ()) mL
        ⟨rfl, Nat.zero_le _, Or.inl ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩)
    (fun _ ⟨foundW, idxW, ⟨⟩⟩ mI ⟨hmIEq, hidxLe, hfoundInv⟩ ihI => ?_)
  subst hmIEq; dsimp (config := { zeta := false }) only [Blocks.get_here]
  frecipe split1
  · have hidxLt : idxW.toNat < nv := hnvArg ▸ hc
    c0_hfast_nogrp_nobound; refine wp_call_rd_pool_at hRd32 hctx hmDagL hqpbase (nid := qTid.toNat)
      (idx := qnr.a0.toNat + idxW.toNat)
      (by dsimp only [Arg.val]; rw [cpc_bv64_sw_add_toNat, hbpoArg, UInt32.toNat_toBitVec])
      (by omega) ?_
    have hbtidPool : qnr.a0.toNat + idxW.toNat < (d.poolForNode qTid.toNat).size := by
      dsimp only [d]; omega
    let btid := (d.poolForNode qTid.toNat)[qnr.a0.toNat + idxW.toNat]'hbtidPool
    have hbtidLt := hqchildLt idxW.toNat (by omega) hbtidPool
    c0_hfast_nogrp_nobound; refine wp_call_node_addr_ctx hAddr hctx hmDagL hin0 hcert hbtidLt
      (UInt32.toNat_toBitVec btid) fun bnr _ hbnr hmBnr => ?_
    have hba0Eq := (nodeRec_bounds_of_rawDagCtx hctx hbtidLt hbnr).2.2.2.2.1
    have hbvarIdx : bvarSym idxW.toNat = bnr.a0.toNat := hbvarOf idxW.toNat hbtidPool hbnr
    have hidxSucc := cpc_bv32_succ_val_toNat (x := idxW)
      (by have := qnr.a1.toBitVec.isLt; change qnr.a1.toNat < 2 ^ 32 at this; omega)
    c0_hfast_nogrp_nobound; refine wp_join_same (ts := [i32])
      (fun ⟨fNext, ⟨⟩⟩ => (fNext = 0#32 ∧ ∀ i < idxW.toNat + 1, bvarSym i ≠ unr.a0.toNat) ∨
        (fNext = 1#32 ∧ (unr.a0.toNat, wW.toNat) ∈ bvars))
      (fun _ ⟨fNext, ⟨⟩⟩ hfNext => by
        dsimp (config := { zeta := false }) only [Blocks.get_here]
        c0_hfast_nogrp_nobound
        exact ihI (fNext, idxW + (1 : Val i32), ()) mI (by dsimp only; rw [hidxSucc]; omega)
          ⟨rfl, by rw [hidxSucc]; omega, by rwa [hidxSucc]⟩)
      (fun _ hJf => ?_)
    refine wp_ld_nr_a0 hmBnr rfl ?_; clear hmBnr
    frecipe split1
    · have hsymEq : bvarSym idxW.toNat = unr.a0.toNat := by
        have h1 := congrArg BitVec.toNat hc
        rw [hba0Eq, hua0Eq, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec] at h1; rwa [hbvarIdx]
      have htidxAddI : (targsIdx + BitVec.setWidth 64 idxW).toNat =
          targsIdx.toNat + idxW.toNat := by
        rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat]; omega), bv32_setWidth64_toNat]
      c0_hfast_nogrp_nobound
      refine wp_call_rd_targ_at hRd32 hsbase hstepBase4 hcertFit htargsBnd htargsEq hidxLt
        (by dsimp only [Arg.val]; rw [htidx]; exact htidxAddI) (by fperm hmDagL) ?_
      frecipe guard_f herr0; have hwEqTarg : wW.toNat = (targs.getD idxW.toNat 0).toNat := by
        dsimp only [Arg.val] at hc; rw [hwArg] at hc
        have h1 := congrArg BitVec.toNat hc; rwa [UInt32.toNat_toBitVec] at h1
      c0_hfast_nogrp_nobound; exact hJf (1#32, ()) (Or.inr ⟨rfl, by
        rw [hbvarsDef, ← hsymEq, hwEqTarg]
        exact List.mem_map_of_mem (f := fun i => (bvarSym i, (targs.getD i 0).toNat))
          (List.mem_range.mpr hidxLt)⟩)
    · have hsymNe : bvarSym idxW.toNat ≠ unr.a0.toNat := by
        rw [hbvarIdx]; intro hEq; exact hc (by rw [hba0Eq, hua0Eq, UInt32.toNat_inj.mp hEq])
      c0_hfast_nogrp_nobound; exact hJf (foundW, ()) (by
        rcases hfoundInv with ⟨hf0, hno⟩ | hfound1
        · exact Or.inl ⟨hf0, fun i hi => if hilt : i < idxW.toNat then hno i hilt
            else (show i = idxW.toNat by omega) ▸ hsymNe⟩
        · exact Or.inr hfound1)
  · have hidxGe : nv ≤ idxW.toNat := hnvArg ▸ Nat.le_of_not_lt hc
    rw [show idxW.toNat = nv by omega] at hfoundInv
    frecipe split1
    · have hf0 : foundW = 0#32 := hc
      frecipe guard_f herr0; have huwEq : uW = wW := by rwa [huArg, hwArg] at hc
      rcases hfoundInv with ⟨_, hnoAll⟩ | ⟨hf1, _⟩
      · c0_hfast_nogrp_nobound; rw [hsp1Arg]
        exact hJsp (sp1, ()) mI ⟨hsp1Le, stk, hstkLen, hmL, substContOk_pop hcont1 (by
          rw [huGetD, hwGetD, ← huwEq]
          exact DagSubstRel.varFree huLt hunr huVar (substLookup?_eq_none fun pr hpr h1 => by
            rw [hbvarsDef] at hpr; rcases List.mem_map.mp hpr with ⟨i, hi, hEq⟩
            exact hnoAll i (List.mem_range.mp hi) ((congrArg Prod.fst hEq).trans h1)))⟩
      · rw [hf0] at hf1; exact absurd hf1 (by decide)
    · rcases hfoundInv with ⟨hf0, _⟩ | ⟨_, hmemBv⟩
      · exact absurd hf0 hc
      · c0_hfast_nogrp_nobound; rw [hsp1Arg]
        exact hJsp (sp1, ()) mI ⟨hsp1Le, stk, hstkLen, hmL, substContOk_pop hcont1 (by
          rw [huGetD, hwGetD]; exact DagSubstRel.varBound huLt hwLt hunr huVar
            (substLookup?_eq_some_of_nodup hbvarsNd hmemBv))⟩
private noncomputable abbrev substInline2BranchExpr
    (uAddr wAddr sp1Arg capArg scrArg : Arg Val i64)
    (uopArg : Arg Val i32) (Jexit : Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64]])
    (fun _ => .cons (fun p => .jump Jexit (.var p.1, ())) .nil)
    fun Js =>
      .let_ ⟨.cmp .eq i32 .bool rfl, (uopArg, .imm 163, ())⟩ fun p_57 =>
      .jnz (.var p_57.1)
        (.load i32 uAddr fun ld =>
         .load i32 wAddr fun ld_14 =>
         .let_ ⟨.cmp .ne i32 .bool rfl, (.var ld, .var ld_14, ())⟩ fun p_58 =>
         .jnz (.var p_58.1) (.ret (.imm 0, ()))
           (.let_ ⟨.cmp .uge i64 .bool rfl, (sp1Arg, capArg, ())⟩ fun p_59 =>
            .jnz (.var p_59.1) (.ret (.imm 0, ()))
              (.let_ ⟨.shl i64, (sp1Arg, .imm 1, ())⟩ fun p_60 =>
               .let_ ⟨.mul i64, (.var p_60.1, .imm 4, ())⟩ fun p_61 =>
               .let_ ⟨.add i64, (scrArg, .var p_61.1, ())⟩ fun p_62 =>
               .let_ ⟨.add i64, (uAddr, .imm 4, ())⟩ fun p_63 =>
               .load i32 (.var p_63.1) fun ld =>
               .store (.var ld) (.var p_62.1)
                 (.let_ ⟨.shl i64, (sp1Arg, .imm 1, ())⟩ fun p_64 =>
                  .let_ ⟨.add i64, (.var p_64.1, .imm 1, ())⟩ fun p_65 =>
                  .let_ ⟨.mul i64, (.var p_65.1, .imm 4, ())⟩ fun p_66 =>
                  .let_ ⟨.add i64, (scrArg, .var p_66.1, ())⟩ fun p_67 =>
                  .let_ ⟨.add i64, (wAddr, .imm 4, ())⟩ fun p =>
                  .load i32 (.var p.1) fun ld =>
                  .store (.var ld) (.var p_67.1)
                    (.let_ ⟨.add i64, (sp1Arg, .imm 1, ())⟩ fun p =>
                     .jump Js.1 (.var p.1, ()))))))
        (.let_ ⟨.add i64, (sp1Arg, .imm 2, ())⟩ fun p_58 =>
         .let_ ⟨.cmp .ugt i64 .bool rfl, (.var p_58.1, capArg, ())⟩ fun p_59 =>
         .jnz (.var p_59.1) (.ret (.imm 0, ()))
           (.let_ ⟨.shl i64, (sp1Arg, .imm 1, ())⟩ fun p_60 =>
            .let_ ⟨.mul i64, (.var p_60.1, .imm 4, ())⟩ fun p_61 =>
            .let_ ⟨.add i64, (scrArg, .var p_61.1, ())⟩ fun p_62 =>
            .load i32 uAddr fun ld =>
            .store (.var ld) (.var p_62.1)
              (.let_ ⟨.shl i64, (sp1Arg, .imm 1, ())⟩ fun p_63 =>
               .let_ ⟨.add i64, (.var p_63.1, .imm 1, ())⟩ fun p_64 =>
               .let_ ⟨.mul i64, (.var p_64.1, .imm 4, ())⟩ fun p_65 =>
               .let_ ⟨.add i64, (scrArg, .var p_65.1, ())⟩ fun p_66 =>
               .load i32 wAddr fun ld =>
               .store (.var ld) (.var p_66.1)
                 (.let_ ⟨.add i64, (sp1Arg, .imm 1, ())⟩ fun p_67 =>
                  .let_ ⟨.shl i64, (.var p_67.1, .imm 1, ())⟩ fun p_68 =>
                  .let_ ⟨.mul i64, (.var p_68.1, .imm 4, ())⟩ fun p_69 =>
                  .let_ ⟨.add i64, (scrArg, .var p_69.1, ())⟩ fun p_70 =>
                  .let_ ⟨.add i64, (uAddr, .imm 4, ())⟩ fun p_71 =>
                  .load i32 (.var p_71.1) fun ld =>
                  .store (.var ld) (.var p_70.1)
                    (.let_ ⟨.add i64, (sp1Arg, .imm 1, ())⟩ fun p_72 =>
                     .let_ ⟨.shl i64, (.var p_72.1, .imm 1, ())⟩ fun p_73 =>
                     .let_ ⟨.add i64, (.var p_73.1, .imm 1, ())⟩ fun p_74 =>
                     .let_ ⟨.mul i64, (.var p_74.1, .imm 4, ())⟩ fun p_75 =>
                     .let_ ⟨.add i64, (scrArg, .var p_75.1, ())⟩ fun p_76 =>
                     .let_ ⟨.add i64, (wAddr, .imm 4, ())⟩ fun p =>
                     .load i32 (.var p.1) fun ld =>
                     .store (.var ld) (.var p_76.1)
                       (.let_ ⟨.add i64, (sp1Arg, .imm 2, ())⟩ fun p =>
                        .jump Js.1 (.var p.1, ())))))))
private theorem wp_subst_inline2_branch {Γ : Env} {Q : Post [i64]} {X : XPost} {mL : Mem 64}
    {in0Ptr certPtr workPtr capW sp1 : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    {wl : WorkLayout} {remScr bodyTid instTid u w : Nat}
    {bvars : List (Nat × Nat)} {ws : CpcWork} {F RnrU RnrW : Mem 64 → Prop}
    {stk : List (BitVec 32)} {unr wnr : NodeRec}
    {uAddr wAddr sp1Arg capArg scrArg : Arg Val i64} {uopArg : Arg Val i32} {Jexit : Cont [i64]}
    (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (huLt : u < p.nodes.size + c.nodesX.size) (hwLt : w < p.nodes.size + c.nodesX.size)
    (hunr : (⟨p, c⟩ : DagView).nodeRec? u = some unr)
    (hwnr : (⟨p, c⟩ : DagView).nodeRec? w = some wnr) (huNotVar : dagIsVarSymNodeB ⟨p, c⟩ u = false)
    (hmUnr : (bytes (rawNodeAddr in0Ptr certPtr in0 cert u)
      (rawNodeRec in0 cert u).toBytes ⋆ RnrU) mL)
    (hmWnr : (bytes (rawNodeAddr in0Ptr certPtr in0 cert w)
      (rawNodeRec in0 cert w).toBytes ⋆ RnrW) mL)
    (hmL : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stk ⋆
      cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr (2 * capW.toNat) ws F) mL)
    (hstkLen : stk.length = 2 * capW.toNat) (hsp1Le : sp1.toNat ≤ capW.toNat)
    (h8capFit : 8 * capW.toNat < 2 ^ 64)
    (hcont1 : SubstContOk ⟨p, c⟩ bvars bodyTid instTid stk (sp1.toNat + 1))
    (huGetD : (stk.getD (2 * sp1.toNat) 0#32).toNat = u)
    (hwGetD : (stk.getD (2 * sp1.toNat + 1) 0#32).toNat = w)
    (hua0Eq : (rawNodeRec in0 cert u).a0 = unr.a0.toBitVec)
    (hua1Eq : (rawNodeRec in0 cert u).a1 = unr.a1.toBitVec)
    (hwa0Eq : (rawNodeRec in0 cert w).a0 = wnr.a0.toBitVec)
    (hwa1Eq : (rawNodeRec in0 cert w).a1 = wnr.a1.toBitVec)
    (huopIff : ∀ opC : UInt16,
      ((rawNodeRec in0 cert u).op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 opC.toNat ↔ unr.op = opC)
    (huar2 : unr.ar = .inline2) (hwuOpAr : wnr.ar = unr.ar ∧ wnr.op = unr.op)
    (hwuSort : (⟨p, c⟩ : DagView).nodeSortExt w = (⟨p, c⟩ : DagView).nodeSortExt u)
    (huAddr : uAddr.val = rawNodeAddr in0Ptr certPtr in0 cert u)
    (hwAddr : wAddr.val = rawNodeAddr in0Ptr certPtr in0 cert w)
    (hsp1Arg : sp1Arg.val = sp1) (hcapArg : capArg.val = capW)
    (hscrArg : scrArg.val = workPtr + BitVec.ofNat 64 wl.scratchOff)
    (huopArg : uopArg.val = (rawNodeRec in0 cert u).op_ar &&& 0xFFFF#32)
    (hret0 : ∀ {m' : Mem 64} {stk' : List (BitVec 32)}, stk'.length = 2 * capW.toNat →
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stk' ⋆
        cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr (2 * capW.toNat) ws F) m' →
      Q (0#64, ()) m')
    (hJspC2 : ∀ xs mNext,
      (xs.1.toNat ≤ capW.toNat ∧ ∃ stkNext : List (BitVec 32), stkNext.length = 2 * capW.toNat ∧
        (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkNext ⋆
          cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr (2 * capW.toNat) ws F) mNext ∧
        SubstContOk ⟨p, c⟩ bvars bodyTid instTid stkNext xs.1.toNat) →
      Jexit xs mNext) :
    wp Γ Q X (substInline2BranchExpr uAddr wAddr sp1Arg capArg scrArg uopArg Jexit) mL := by
  let d : DagView := ⟨p, c⟩; let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  have hwar2 : wnr.ar = .inline2 := hwuOpAr.1.trans huar2
  have huInl2B := (nodeRec_bounds_of_rawDagCtx hctx huLt hunr).2.2.2.2.2.2.2.2.2.2.2.2.1 huar2
  have hwInl2B := (nodeRec_bounds_of_rawDagCtx hctx hwLt hwnr).2.2.2.2.2.2.2.2.2.2.2.2.1 hwar2
  dsimp only [Arg.val] at hcapArg hscrArg huopArg; refine wp_peel_p_i64 hJspC2 fun _ hJspC2T => ?_
  frecipe split1
  · dsimp only [Arg.val] at hc; rw [huopArg] at hc
    have huopT : unr.op = NodeOp.dtTester.toUInt16 := (huopIff _).mp hc
    have hwopT : wnr.op = NodeOp.dtTester.toUInt16 := hwuOpAr.2.trans huopT
    have hua1Lt : unr.a1.toNat < d.nNodes :=
      huInl2B.elim (fun h => Nat.lt_trans h.2.2.2 huLt) (fun h => absurd huopT h.1)
    have hwa1Lt : wnr.a1.toNat < d.nNodes :=
      hwInl2B.elim (fun h => Nat.lt_trans h.2.2.2 hwLt) (fun h => absurd hwopT h.1)
    refine wp_ld_nr_a0 hmUnr huAddr ?_
    refine wp_ld_nr_a0 hmWnr hwAddr ?_
    frecipe guard_f (hret0 hstkLen hmL)
    have ha0EqUW : unr.a0 = wnr.a0 := UInt32.toBitVec_inj.mp (by rw [← hua0Eq, ← hwa0Eq]; exact hc)
    frecipe guard_f (hret0 hstkLen hmL); have hsp1LtCap : sp1.toNat < capW.toNat := by
      have h1 : ¬ capW.toNat ≤ sp1.toNat := by
        dsimp only [Arg.val] at hsp1Arg hc; rwa [hsp1Arg, hcapArg] at hc
      omega
    frecipe fg; refine wp_ld_nr_a1 hmUnr (by dsimp only [Arg.val] at huAddr ⊢; rw [huAddr]; rfl) ?_
    refine wp_store_array32 hmL (i := 2 * sp1.toNat)
      (by dsimp only [Arg.val] at hsp1Arg ⊢; rw [hscrArg, hsp1Arg]
          exact stk_even_addr scrBase sp1 (by omega))
      (by simp [hstkLen]; omega) fun mMid hmMid => ?_
    rcases cpcWorkRestFrame_node hctx hwLt hmMid with ⟨_, _, _, hmWnrMid⟩; c0_hfast_nogrp_nobound
    refine wp_ld_nr_a1 hmWnrMid (by dsimp only [Arg.val] at hwAddr ⊢; rw [hwAddr]; rfl) ?_
    refine wp_store_array32 hmMid (i := 2 * sp1.toNat + 1)
      (by dsimp only [Arg.val] at hsp1Arg ⊢; rw [hscrArg, hsp1Arg]
          exact stk_odd_addr scrBase sp1 (by omega))
      (by simp [hstkLen]; omega) fun mL2 hmL2 => ?_
    have hsp1Succ := bv64_add1_val_toNat (x := sp1) (by omega)
    c0_hfast_nogrp_nobound; rw [hsp1Arg]; exact hJspC2T (sp1 + (1 : Val i64), ()) mL2
      ⟨by rw [hsp1Succ]; omega, _, by simp [hstkLen], hmL2,
       substContOk_push1 hcont1 hsp1Succ (by omega) hua1Eq hwa1Eq hua1Lt hwa1Lt fun hscr => by
         rw [huGetD, hwGetD]
         exact DagSubstRel.dtTester huLt hwLt hunr hwnr huNotVar huar2 hwar2 huopT
           hwuOpAr.2 hwuSort ha0EqUW hscr⟩
  · dsimp only [Arg.val] at hc; rw [huopArg] at hc
    have huopNT : unr.op ≠ NodeOp.dtTester.toUInt16 := fun he => hc ((huopIff _).mpr he)
    have hwopNT : wnr.op ≠ NodeOp.dtTester.toUInt16 := by rwa [hwuOpAr.2]
    have hu01Lt : unr.a0.toNat < d.nNodes ∧ unr.a1.toNat < d.nNodes :=
      huInl2B.elim (fun h => absurd h.1 huopNT)
        (fun h => ⟨Nat.lt_trans h.2.1 huLt, Nat.lt_trans h.2.2 huLt⟩)
    have hw01Lt : wnr.a0.toNat < d.nNodes ∧ wnr.a1.toNat < d.nNodes :=
      hwInl2B.elim (fun h => absurd h.1 hwopNT)
        (fun h => ⟨Nat.lt_trans h.2.1 hwLt, Nat.lt_trans h.2.2 hwLt⟩)
    frecipe guard_f (hret0 hstkLen hmL); have hsp1Add1 := bv64_add1_val_toNat (x := sp1) (by omega)
    have hsp1Add2 := bv64_add2_val_toNat (x := sp1) (by omega)
    have hsp2LeCap : sp1.toNat + 2 ≤ capW.toNat := by
      dsimp only [Arg.val] at hsp1Arg hc; rw [hsp1Arg, hcapArg] at hc
      have h1 : ¬ capW.toNat < (sp1 + (2 : Val i64)).toNat := hc; omega
    c0_hfast_nogrp_nobound; refine wp_ld_nr_a0 hmUnr huAddr ?_
    refine wp_store_array32 hmL (i := 2 * sp1.toNat)
      (by dsimp only [Arg.val] at hsp1Arg ⊢; rw [hscrArg, hsp1Arg]
          exact stk_even_addr scrBase sp1 (by omega))
      (by simp [hstkLen]; omega) fun mM1 hmM1 => ?_
    rcases cpcWorkRestFrame_node hctx hwLt hmM1 with ⟨_, _, _, hmWnr1⟩
    c0_hfast_nogrp_nobound; refine wp_ld_nr_a0 hmWnr1 hwAddr ?_
    refine wp_store_array32 hmM1 (i := 2 * sp1.toNat + 1)
      (by dsimp only [Arg.val] at hsp1Arg ⊢; rw [hscrArg, hsp1Arg]
          exact stk_odd_addr scrBase sp1 (by omega))
      (by simp [hstkLen]; omega) fun mL2 hmL2 => ?_
    rcases cpcWorkRestFrame_node hctx huLt hmL2 with ⟨_, _, _, hmUnr2⟩
    frecipe fg; refine wp_ld_nr_a1 hmUnr2 (by dsimp only [Arg.val] at huAddr ⊢; rw [huAddr]; rfl) ?_
    refine wp_store_array32 hmL2 (i := 2 * (sp1.toNat + 1))
      (by dsimp only [Arg.val] at hsp1Arg ⊢; rw [hscrArg, hsp1Arg]
          exact hsp1Add1 ▸ stk_even_addr scrBase (sp1 + (1 : Val i64)) (by omega))
      (by simp [hstkLen]; omega) fun mM3 hmM3 => ?_
    rcases cpcWorkRestFrame_node hctx hwLt hmM3 with ⟨_, _, _, hmWnr3⟩
    frecipe fg; refine wp_ld_nr_a1 hmWnr3 (by dsimp only [Arg.val] at hwAddr ⊢; rw [hwAddr]; rfl) ?_
    refine wp_store_array32 hmM3 (i := 2 * (sp1.toNat + 1) + 1)
      (by dsimp only [Arg.val] at hsp1Arg ⊢; rw [hscrArg, hsp1Arg]
          exact hsp1Add1 ▸ stk_odd_addr scrBase (sp1 + (1 : Val i64)) (by omega))
      (by simp [hstkLen]; omega) fun mL4 hmL4 => ?_
    c0_hfast_nogrp_nobound; rw [hsp1Arg]; exact hJspC2T (sp1 + (2 : Val i64), ()) mL4
      ⟨by rw [hsp1Add2]; exact hsp2LeCap, _, by simp [hstkLen], hmL4,
       substContOk_push2 hcont1 hsp1Add2 (by omega) hua0Eq hwa0Eq hua1Eq hwa1Eq
         hu01Lt.1 hw01Lt.1 hu01Lt.2 hw01Lt.2 fun hc0 hc1 => by
           rw [huGetD, hwGetD]
           exact DagSubstRel.inline2 huLt hwLt hunr hwnr huNotVar huar2 hwar2 huopNT
             hwuOpAr.2 hwuSort hc0 hc1⟩
public theorem cpc_check_subst_iter_wp (Γ : Env) (hAddr : Γ.Has "cpc_node_addr"
    cpcNodeAddrSpec) (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec) (hRd32 : Γ.Has
    "cpc_rd_u32" cpcRdU32Spec) (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec) (hClosed : Γ.Has
    "cpc_term_is_closed" cpcTermIsClosedSpec) (hVar : Γ.Has "cpc_node_is_var_sym"
    cpcNodeIsVarSymSpec) : ∀ xs m Q X, cpcCheckSubstIterSpec xs m Q X → Func.wp Γ
    cpc_check_subst_iter_body xs m Q X := by
  rintro ⟨workPtr, qTid, instTid, stepBase, targsIdx, ⟨⟩⟩ m Q X ⟨in0Ptr, in0Len, certPtr, certLen,
    workLen, in0, cert, p, rom, c, allSorts, allSyms, allNodes, ws, qnr, targs, F, hctx,
    hwFit, hwlLe, hstEq, hstepBase, hqLt, hinstLt, hqnr, hqar, hqop, hqge2, htargsBnd, htargsEq, hm,
    hQ⟩; have hsortInj := (hctx.2.2.2.2.2 rfl).2
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let stepWordOff := c.header.layout.stepOff / 4
  let nv := qnr.a1.toNat - 1
  rcases cpc_workScratch_setup hctx hwlLe hstEq with ⟨_, hstIn0, hstCert, hstWorkLen, _, hstScrOff,
    hstTotNodes, _, hremLt64, _, hcap3Val⟩
  rcases quant_binders_of_rawDagCtx hctx hqLt hqnr hqar hqop hqge2 with
    ⟨hqpoolLe, hqchildLt, hqvarB⟩
  have hqpoolD : qnr.a0.toNat + qnr.a1.toNat ≤ (d.poolForNode qTid.toNat).size := hqpoolLe
  have hnvDef : nv = qnr.a1.toNat - 1 := rfl
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := by
    have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC; exact hdagC.2.1
  have hstepBase4 : stepBase = certPtr + BitVec.ofNat 64 (4 * stepWordOff) := by
    have : c.header.layout.stepOff % 8 = 0 := Wire.align8_mod _
    rw [hstepBase]; congr 1; congr 1; dsimp [stepWordOff]; omega
  let bvarSym (i : Nat) : Nat := match (d.poolForNode qTid.toNat)[qnr.a0.toNat + i]? with
    | some vtid => match d.nodeRec? vtid.toNat with | some vnr => vnr.a0.toNat | none => 0
    | none => 0
  have hbvarOf : ∀ i (hi : qnr.a0.toNat + i < (d.poolForNode qTid.toNat).size) {vnr : NodeRec},
    d.nodeRec? ((d.poolForNode qTid.toNat)[qnr.a0.toNat + i]'hi).toNat = some vnr →
      bvarSym i = vnr.a0.toNat := fun i hi _ h => by
    dsimp only [bvarSym, d]; rw [Array.getElem?_eq_getElem hi]; dsimp only; rw [h]
  let targAt (i : Nat) : Nat := (targs.getD i 0).toNat
  let bvars : List (Nat × Nat) := (List.range nv).map fun i => (bvarSym i, targAt i)
  have hret0Work : ∀ {mCur : Mem 64},
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) mCur →
      Q (0#64, ()) mCur := fun hmC =>
    hQ 0#64 _ (Or.inl rfl) hmC (fun h => absurd h (by decide))
  rcases cpcWork_focus_state hm with ⟨_, hmSt0⟩
  have hmDag0 : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) m :=
    (by fperm hm); unfold Func.wp cpc_check_subst_iter_body
  refine wp_load_state_0 hmSt0 rfl ?_; rw [hstIn0]
  refine wp_st_ld_u64 16 hmSt0 (by decide) ws.state.slice_cert_ptr ?_; rw [hstCert]; clear hmSt0
  frecipe fg; refine wp_call_node_addr_ctx hAddr hctx hmDag0 rfl rfl hqLt rfl fun _ _ _ hmQnr0 => ?_
  let rawQ := rawNodeRec in0 cert qTid.toNat
  have hqnb := nodeRec_bounds_of_rawDagCtx hctx hqLt hqnr; dsimp only at hqnb
  rcases hqnb with ⟨_, _, _, _, hqa0Eq, hqa1Eq, _⟩
  have hqa1Lt32 : qnr.a1.toNat < 2 ^ 32 := qnr.a1.toBitVec.isLt; frecipe ld_nr hmQnr0
  have hnvNat : (rawQ.a1 - 1#32).toNat = nv := by
    rw [hqa1Eq, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [UInt32.toNat_toBitVec]; show 1 ≤ qnr.a1.toNat; omega)), UInt32.toNat_toBitVec]; rfl
  frecipe fg; refine wp_call_pool_base_ctx hPoolBase qTid.toNat hctx hmDag0 rfl rfl rfl ?_
  frecipe ld_nr hmQnr0; clear hmQnr0; c0_hfast_nogrp_nobound
  refine wp_call_rd_pool_at hRd32 hctx hmDag0 rfl (idx := qnr.a0.toNat + nv)
    ((cpc_bv64_sw_add_toNat _ _).trans
      (by rw [hqa0Eq, UInt32.toNat_toBitVec]; exact congrArg _ hnvNat)) (by omega) ?_
  clear hmDag0; let bodyTid := (d.poolForNode qTid.toNat)[qnr.a0.toNat + nv]'(by omega)
  have hbodyLt : bodyTid.toNat < d.nNodes := hqchildLt nv (by omega) (by omega)
  c0_hfast_nogrp_nobound; refine wp_loop_inv_mu (ts := [i32])
    (fun ⟨kW, ⟨⟩⟩ mK => ∃ _hkLe0 : kW.toNat ≤ nv,
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) mK ∧
      (∀ i (_hi : i < kW.toNat), targAt i < d.nNodes ∧ d.nodeSortExt (targAt i) = d.nodeSortExt
        ((d.poolForNode qTid.toNat)[qnr.a0.toNat + i]'( Nat.lt_of_lt_of_le
        (by omega : qnr.a0.toNat + i < qnr.a0.toNat + qnr.a1.toNat) hqpoolD)).toNat ∧
        DagTermIsClosed d (targAt i)) ∧ (∀ i j, i < j → j < kW.toNat → bvarSym i ≠ bvarSym j))
    (fun ⟨kW, ⟨⟩⟩ => nv - kW.toNat) (fun JK hJK => by
      c0_hfast_nogrp_nobound; exact hJK (0#32, ()) m ⟨Nat.zero_le _, hm,
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun JK ⟨kW, ⟨⟩⟩ mK ⟨hkLe, hmK, hprevT, hprevNd⟩ ihK => ?_)
  clear hm; (try dsimp (config := { zeta := false }) only [Blocks.get])
  frecipe split1
  · have hkLt : kW.toNat < nv := hnvNat ▸ hc
    have hmDagK : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) mK
      := by fperm hmK
    have hmCertK : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F))
      mK := by fperm hmK
    frecipe fg; refine wp_call_rd_pool_at hRd32 hctx hmDagK rfl (idx := qnr.a0.toNat + kW.toNat)
      ((cpc_bv64_sw_add_toNat _ _).trans (by rw [hqa0Eq, UInt32.toNat_toBitVec])) (by omega) ?_
    let vtid := (d.poolForNode qTid.toNat)[qnr.a0.toNat + kW.toNat]'(by omega)
    have hvtidLt : vtid.toNat < p.nodes.size + c.nodesX.size := hqchildLt kW.toNat (by omega)
      (by omega)
    c0_hfast_nogrp_nobound
    refine wp_call_node_addr_ctx hAddr hctx hmDagK rfl rfl hvtidLt (UInt32.toNat_toBitVec vtid)
      fun vnr _ hvnr hmVnr => ?_; let rawV := rawNodeRec in0 cert vtid.toNat
    have hva0Eq := (nodeRec_bounds_of_rawDagCtx hctx hvtidLt hvnr).2.2.2.2.1
    frecipe ld_nr hmVnr; have hbvarK : bvarSym kW.toNat = vnr.a0.toNat := hbvarOf kW.toNat
      (by omega) hvnr
    have htidxAddK : (targsIdx + BitVec.setWidth 64 kW).toNat = targsIdx.toNat + kW.toNat := by
      rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat]; omega), bv32_setWidth64_toNat]
    c0_hfast_nogrp_nobound
    refine wp_call_rd_targ_at hRd32 rfl hstepBase4 hcertFit htargsBnd htargsEq hkLt htidxAddK
      hmCertK ?_; rcases cpcWork_focus_state hmK with ⟨_, hmStK⟩
    refine wp_st_ld_u32 108 hmStK (by decide) ws.state.slice_total_nodes ?_; clear hmStK
    frecipe guard_f (hret0Work hmK)
    have htkLt : targAt kW.toNat < p.nodes.size + c.nodesX.size := by
      have h1 : ¬ ws.state.total_nodes.toNat ≤ (targs.getD kW.toNat 0).toBitVec.toNat := hc
      rw [hstTotNodes, UInt32.toNat_toBitVec] at h1; dsimp only [targAt]; omega
    frecipe fg; refine wp_call_node_addr_ctx hAddr hctx hmDagK rfl rfl htkLt (UInt32.toNat_toBitVec
      (targs.getD kW.toNat 0)) fun _ _ _ hmTnr => ?_; let rawT := rawNodeRec in0 cert (targAt
      kW.toNat)
    c0_hfast_nogrp_nobound
    refine wp_call_spack_ctx hSpack hctx hmDagK rfl rfl htkLt (UInt32.toNat_toBitVec (targs.getD
      kW.toNat 0)) fun _ => ?_
    c0_hfast_nogrp_nobound
    refine wp_call_spack_ctx hSpack hctx hmDagK rfl rfl hvtidLt (UInt32.toNat_toBitVec vtid)
      fun _ => ?_
    refine wp_spack_arr_sort hmTnr hmVnr (hret0Work hmK) fun hspEq harrK => ?_
    clear hmTnr hmVnr; have hsortK : d.nodeSortExt (targAt kW.toNat) = d.nodeSortExt vtid.toNat :=
      rawNodeSpack_inj_of_sortInj hctx hsortInj htkLt hvtidLt hspEq harrK
    c0_hfast_nogrp_nobound; apply wp_call_of_spec; dsimp only [vals]; apply hClosed
    refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts, allSyms,
      allNodes, ws, F, hctx, hwFit, hwlLe, hstEq, htkLt, hmK, fun rCl mK' hrCl01 hmK' hrClOk => ?_⟩
    clear hmK hmDagK hmCertK; frecipe guard_f (hret0Work hmK')
    have hclK : DagTermIsClosed d (targAt kW.toNat) := hrClOk (hrCl01.resolve_left hc)
    have hmDagK' : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F))
      mK' := by fperm hmK'
    c0_hfast_nogrp_nobound; refine wp_loop_inv_mu (ts := [i32])
      (fun ⟨jW, ⟨⟩⟩ mJ => mJ = mK' ∧ jW.toNat ≤ kW.toNat ∧
        ∀ i < jW.toNat, bvarSym i ≠ bvarSym kW.toNat)
      (fun ⟨jW, ⟨⟩⟩ => kW.toNat - jW.toNat) (fun JJ hJJ => by
        c0_hfast_nogrp_nobound
        exact hJJ (0#32, ()) mK' ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
      (fun JJ ⟨jW, ⟨⟩⟩ mJ ⟨hmJEq, hjLe, hjDisj⟩ ihJ => ?_)
    subst hmJEq; (try dsimp (config := { zeta := false }) only [Blocks.get])
    frecipe split1
    · have hjLt : jW.toNat < kW.toNat := hc
      frecipe fg; refine wp_call_rd_pool_at hRd32 hctx hmDagK' rfl (idx := qnr.a0.toNat + jW.toNat)
        ((cpc_bv64_sw_add_toNat _ _).trans (by rw [hqa0Eq, UInt32.toNat_toBitVec])) (by omega) ?_
      let jtid := (d.poolForNode qTid.toNat)[qnr.a0.toNat + jW.toNat]'(by omega)
      have hjtidLt : jtid.toNat < p.nodes.size + c.nodesX.size := hqchildLt jW.toNat (by omega)
        (by omega)
      c0_hfast_nogrp_nobound
      refine wp_call_node_addr_ctx hAddr hctx hmDagK' rfl rfl hjtidLt (UInt32.toNat_toBitVec
        jtid) fun jnr _ hjnr hmJnr => ?_; let rawJ := rawNodeRec in0 cert jtid.toNat
      have hja0Eq := (nodeRec_bounds_of_rawDagCtx hctx hjtidLt hjnr).2.2.2.2.1
      frecipe ld_nr hmJnr; clear hmJnr; frecipe guard_f (hret0Work hmK')
      have hbvarJNe : bvarSym jW.toNat ≠ bvarSym kW.toNat := by
        rw [hbvarOf jW.toNat (by omega) hjnr, hbvarK]; intro hEq
        exact hc (by rw [hja0Eq, hva0Eq, UInt32.toNat_inj.mp hEq])
      have hjSucc := cpc_bv32_succ_val_toNat (x := jW) (by omega)
      frecipe fg; exact ihJ (jW + (1 : Val i32), ()) mJ (by dsimp only; rw [hjSucc]; omega)
        ⟨rfl, (by rw [hjSucc]; omega), fun i hi =>
          if hilt : i < jW.toNat then hjDisj i hilt else (show i = jW.toNat by omega) ▸ hbvarJNe⟩
    · have hjGe : kW.toNat ≤ jW.toNat := Nat.le_of_not_lt hc
      have hkSucc := cpc_bv32_succ_val_toNat (x := kW) (by omega)
      frecipe fg; exact ihK (kW + (1 : Val i32), ()) mJ (by dsimp only; rw [hkSucc]; omega)
        ⟨(by rw [hkSucc]; omega), hmK',
         fun i hi => if hilt : i < kW.toNat then hprevT i hilt
           else (by have h : i = kW.toNat := (by omega); subst h; exact ⟨htkLt, hsortK, hclK⟩),
         fun i j hij hjk => if hjlt : j < kW.toNat then hprevNd i j hij hjlt
           else (show j = kW.toNat by omega) ▸ hjDisj i (by omega)⟩
  · have hkGe : nv ≤ kW.toNat := hnvNat ▸ Nat.le_of_not_lt hc
    have hkEqNv : kW.toNat = nv := (by omega); rw [hkEqNv] at hprevNd
    have hbvarsNd : (bvars.map Prod.fst).Nodup := by
      rw [show bvars.map Prod.fst = (List.range nv).map bvarSym by simp [bvars, List.map_map]]
      exact nodup_map_range hprevNd
    rcases cpcWork_focus_state hmK with ⟨_, hmStP⟩
    refine wp_st_ld_u64 40 hmStP (by decide) ws.state.slice_work_len ?_; rw [hstWorkLen]
    refine wp_st_ld_u64 72 hmStP (by decide) ws.state.slice_scratch_off ?_
    rw [hstScrOff]; clear hmStP
    let capW : BitVec 64 := (workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : Val i64)
    have hcapNat : capW.toNat = remScr / 8 := hcap3Val; frecipe guard_f (hret0Work hmK)
    have hcapGe4 : 4 ≤ capW.toNat := Nat.le_of_not_lt hc
    have h8capLe : 4 * (2 * capW.toNat) ≤ remScr := by omega
    have hremLe64 := Nat.le_of_lt hremLt64
    obtain ⟨stk0, hstk0Len, hmScr0⟩ := cpcWork_carve_scratch32 h8capLe hremLe64 hmK; clear hmK
    let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
    let Rscr := cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr (2 * capW.toNat) ws F
    have hret0 : ∀ {m' : Mem 64} {stk : List (BitVec 32)}, stk.length = 2 * capW.toNat →
        (array (t := i32) scrBase stk ⋆ Rscr) m' → Q (0#64, ()) m' := fun hlen hm' =>
      hret0Work (cpcWork_restore_scratch32 h8capLe hremLe64 hlen hm')
    rcases cpcWorkRestFrame_state hmScr0 with ⟨_, hmStI0⟩
    refine wp_st_ld_u64 72 hmStI0 (by decide) ws.state.slice_scratch_off ?_
    rw [hstScrOff]; clear hmStI0; c0_hfast_nogrp_nobound
    refine wp_store_array32 hmScr0 (i := 0) rfl (by omega) fun mS1 hmScr1 => ?_; clear hmScr0
    c0_hfast_nogrp_nobound
    refine wp_store_array32 hmScr1 (i := 1) rfl (by simp [hstk0Len]; omega) fun mS2 hmScr2 => ?_
    clear hmScr1; rcases cpcWorkRestFrame_state hmScr2 with ⟨_, hmStI2⟩
    refine wp_st_ld_u32 108 hmStI2 (by decide) ws.state.slice_total_nodes ?_; clear hmStI2
    c0_hfast_nogrp_nobound; refine wp_loop_inv_mu (ts := [i64, i64])
      (fun ⟨sp, _, ⟨⟩⟩ mL => sp.toNat ≤ capW.toNat ∧
        ∃ stk : List (BitVec 32), stk.length = 2 * capW.toNat ∧ (array (t := i32) scrBase stk ⋆
          Rscr) mL ∧ SubstContOk d bvars bodyTid.toNat instTid.toNat stk sp.toNat)
      (fun ⟨_, budget, ⟨⟩⟩ => budget.toNat) (fun JW hJW => by
        frecipe fg; exact hJW (1#64, _, ()) mS2 ⟨(by show 1 ≤ capW.toNat; omega), (stk0.set 0
          bodyTid.toBitVec).set 1 instTid, (by simp [hstk0Len]), hmScr2, substContOk_init (by omega)
          (by rw [UInt32.toNat_toBitVec]; exact hbodyLt) hinstLt⟩)
      (fun JW ⟨sp, budget, ⟨⟩⟩ mL ⟨hspLeCap, stk, hstkLen, hmL, hcont⟩ ih => ?_)
    clear hmScr2; (try dsimp (config := { zeta := false }) only [Blocks.get])
    refine wp_join0_same_unit
      (fun _ => by
        (try dsimp (config := { zeta := false }) only [Blocks.get]); c0_hfast_nobound
        · have hz : sp.toNat = 0 := (by wnf_omega); refine hQ 1#64 mL (Or.inr rfl)
            (cpcWork_restore_scratch32 h8capLe hremLe64 hstkLen hmL) fun _ =>
            ⟨qnr, bodyTid, bvars, hqLt, hinstLt, hqnr, hqar, hqge2,
              (by rw [htargsEq, List.length_map, List.length_range]),
             by rw [show bvars.length = nv by simp [bvars]], hbvarsNd,
             Array.getElem?_eq_getElem (by omega), fun k hk => ?_,
             hcont.2 fun j hj => absurd (hz ▸ hj) (Nat.not_lt_zero _)⟩
          rcases cpc_rawDagCtx_node_lookup hctx (hqchildLt k (by omega) (by omega)) with
            ⟨_, _, vnr, hvnr⟩
          have hbk : bvars.getD k (0, 0) = (vnr.a0.toNat, (targs.getD k 0).toNat) := by
            rw [list_getD_eq_getElem _ (0, 0) (by simp [bvars]; exact hk)]
            simp only [bvars, List.getElem_map, List.getElem_range]
            exact congrArg (·, targAt k) (hbvarOf k (by omega) hvnr)
          rcases hprevT k (by omega) with ⟨htLt, htSort, htCl⟩
          exact ⟨_, vnr, Array.getElem?_eq_getElem (by omega), hvnr, hqvarB k hk (by omega), hbk,
            htLt, htSort, htCl⟩
        · exact hret0 hstkLen hmL)
      (fun _ hJexit => ?_)
    frecipe guard_t hJexit; have hspPos : 0 < sp.toNat := hc
    frecipe guard_t hJexit; have hbudPos : 0 < budget.toNat := hc
    let sp1 : BitVec 64 := sp - (1 : Val i64); let bud1 : BitVec 64 := budget - (1 : Val i64)
    have hsp1Nat : sp1.toNat = sp.toNat - 1 := by
      change (sp - 1#64).toNat = _; rw [bv64_sub_toNat (by show 1 ≤ sp.toNat; omega)]; rfl
    have hbud1Nat : bud1.toNat = budget.toNat - 1 := by
      change (budget - 1#64).toNat = _; rw [bv64_sub_toNat (by show 1 ≤ budget.toNat; omega)]; rfl
    have h2sp1Lt : 2 * sp1.toNat + 1 < stk.length := by omega
    have hcont1 : SubstContOk d bvars bodyTid.toNat instTid.toNat stk (sp1.toNat + 1) :=
      (show sp.toNat = sp1.toNat + 1 by omega) ▸ hcont
    c0_hfast_nogrp_nobound
    refine wp_load_array32 hmL (i := 2 * sp1.toNat) (stk_even_addr scrBase sp1 (by omega))
      (by omega) ?_
    c0_hfast_nogrp_nobound
    refine wp_load_array32 hmL (i := 2 * sp1.toNat + 1) (stk_odd_addr scrBase sp1 (by omega))
      h2sp1Lt ?_; let uW := stk[2 * sp1.toNat]'(by omega); let wW := stk[2 * sp1.toNat + 1]'h2sp1Lt
    have huGetD : stk.getD (2 * sp1.toNat) 0#32 = uW := list_getD_eq_getElem stk 0#32 (by omega)
    have hwGetD : stk.getD (2 * sp1.toNat + 1) 0#32 = wW := list_getD_eq_getElem stk 0#32 h2sp1Lt
    have huLt : uW.toNat < p.nodes.size + c.nodesX.size := huGetD ▸ (hcont1.1 sp1.toNat
      (Nat.lt_succ_self _)).1
    have hwLt : wW.toNat < p.nodes.size + c.nodesX.size := hwGetD ▸ (hcont1.1 sp1.toNat
      (Nat.lt_succ_self _)).2; rcases cpcWorkRestFrame_dag hmL with ⟨RdagL, hmDagL⟩
    c0_hfast_nogrp_nobound
    refine wp_call_node_addr_ctx hAddr hctx hmDagL rfl rfl huLt rfl fun unr _ hunr hmUnr => ?_
    let rawU := rawNodeRec in0 cert uW.toNat
    have hunb := nodeRec_bounds_of_rawDagCtx hctx huLt hunr; dsimp only at hunb
    rcases hunb with ⟨_, _, _, _, hua0Eq, hua1Eq, _, huopEq, huarEq, _, _, huInl1B, huInl2B,
      huPoolB, _, _, huAppB⟩; rcases cpc_raw_op_ar_decode huopEq huarEq with ⟨_, huopIff, huarIff⟩
    frecipe ld_nr hmUnr; frecipe ld_nr hmUnr
    let Psp : Tup Val [i64] → Mem 64 → Prop := fun ⟨spNext, ⟨⟩⟩ mNext => spNext.toNat ≤ capW.toNat ∧
      ∃ stkNext : List (BitVec 32), stkNext.length = 2 * capW.toNat ∧ (array (t := i32) scrBase
        stkNext ⋆ Rscr) mNext ∧ SubstContOk d bvars bodyTid.toNat instTid.toNat stkNext spNext.toNat
    c0_hfast_nogrp_nobound; refine LeanQbe.T.wp_join_group Psp
      (fun _ ⟨spNext, ⟨⟩⟩ mNext hP => by
        (try dsimp (config := { zeta := false }) only [Blocks.get])
        c0_hfast_nogrp_nobound; exact ih (spNext, bud1, ()) mNext (by dsimp only; omega) hP)
      (fun _ hJsp => ?_)
    c0_hfast_nogrp_nobound; refine wp_call_is_var_sym_ctx hVar hctx hmDagL rfl rfl huLt rfl ?_
    frecipe split1
    · have huVar : dagIsVarSymNodeB d uW.toNat = true := Classical.byContradiction fun hv =>
        hc (by rw [Bool.eq_false_iff.mpr hv]; rfl)
      exact wp_subst_var_branch hRd32 hAddr hctx hmDagL hmUnr hmL hstkLen (by omega) hcont1
        huGetD hwGetD huLt hwLt hunr hua0Eq huVar hnvDef hqpoolLe hqchildLt hbvarOf
        rfl hbvarsNd hstepBase4 hcertFit htargsBnd htargsEq rfl rfl rfl rfl rfl rfl rfl hnvNat
        hqa0Eq rfl rfl (hret0 hstkLen hmL) hJsp
    · have huNotVar : dagIsVarSymNodeB d uW.toNat = false :=
        Bool.eq_false_iff.mpr fun hv => absurd (hv ▸ hc) (by decide)
      refine wp_peel_p_i64 hJsp fun _ hJsp2 => ?_
      frecipe fg; refine wp_join0_same (unr.ar = .symRef ∨ unr.ar = .inline0 ∨ unr.ar = .literal)
        (fun _ hleafAr => by
          (try dsimp (config := { zeta := false }) only [Blocks.get])
          frecipe guard_f (hret0 hstkLen hmL); have huwEq : uW = wW := hc; c0_hfast_nogrp_nobound
          exact hJsp2 (sp1, ()) mL ⟨(by omega), stk, hstkLen, hmL, substContOk_pop hcont1 (by
            rw [huGetD, hwGetD, ← huwEq]; exact DagSubstRel.leafSame huLt hunr huNotVar hleafAr)⟩)
        (fun _ hJleaf => ?_)
      frecipe jnz_or hJleaf (Or.inl ((huarIff .symRef).mp hc))
      frecipe jnz_or hJleaf (Or.inr (Or.inl ((huarIff .inline0).mp hc)))
      frecipe jnz_or hJleaf (Or.inr (Or.inr ((huarIff .literal).mp hc))); c0_hfast_nogrp_nobound
      refine wp_call_node_addr_ctx hAddr hctx hmDagL rfl rfl hwLt rfl fun wnr _ hwnr hmWnr => ?_
      let rawW := rawNodeRec in0 cert wW.toNat
      have hwnb := nodeRec_bounds_of_rawDagCtx hctx hwLt hwnr; dsimp only at hwnb
      rcases hwnb with ⟨_, _, _, _, hwa0Eq, hwa1Eq, _, hwopEq, hwarEq, _, _, hwInl1B, hwInl2B,
        hwPoolB, _, _, hwAppB⟩; rcases cpc_raw_op_ar_decode hwopEq hwarEq with ⟨hwExact, _, _⟩
      frecipe fg; refine wp_call_spack_ctx hSpack hctx hmDagL rfl rfl hwLt rfl fun _ => ?_
      frecipe ld_nr hmWnr; frecipe ld_nr hmUnr; frecipe guard_f (hret0 hstkLen hmL)
      have hwuOpAr : wnr.ar = unr.ar ∧ wnr.op = unr.op := (hwExact unr.op unr.ar).mp
        (hc.trans (((cpc_raw_op_ar_decode huopEq huarEq).1 unr.op unr.ar).mpr ⟨rfl, rfl⟩))
      frecipe fg; refine wp_call_spack_ctx hSpack hctx hmDagL rfl rfl huLt rfl fun _ => ?_
      refine wp_spack_arr_sort hmWnr hmUnr (hret0 hstkLen hmL) fun hspWUeq harrWU => ?_
      have hwuSort : d.nodeSortExt wW.toNat = d.nodeSortExt uW.toNat := rawNodeSpack_inj_of_sortInj
        hctx hsortInj hwLt huLt hspWUeq harrWU
      refine wp_peel_p_i64 hJsp2 fun _ hJspC1 => ?_; frecipe split1
      · have huar1 : unr.ar = .inline1 := (huarIff .inline1).mp hc
        have hwar1 : wnr.ar = .inline1 := hwuOpAr.1.trans huar1
        frecipe ld_nr hmUnr; frecipe ld_nr hmWnr; frecipe guard_f (hret0 hstkLen hmL)
        have ha1EqUW : unr.a1 = wnr.a1 :=
          UInt32.toBitVec_inj.mp (by rw [← hua1Eq, ← hwa1Eq]; exact hc)
        frecipe guard_f (hret0 hstkLen hmL)
        have hsp1LtCap : sp1.toNat < capW.toNat := Nat.lt_of_not_ge hc; frecipe ld_nr hmUnr
        refine wp_store_array32 hmL (i := 2 * sp1.toNat) (stk_even_addr scrBase sp1 (by omega))
          (by simp [hstkLen]; omega) fun mMid hmMid => ?_
        rcases cpcWorkRestFrame_node hctx hwLt hmMid with ⟨_, _, _, hmWnrMid⟩
        frecipe ld_nr hmWnrMid; refine wp_store_array32 hmMid (i := 2 * sp1.toNat + 1)
          (stk_odd_addr scrBase sp1 (by omega)) (by simp [hstkLen]; omega) fun mL2 hmL2 => ?_
        have hsp1Succ := bv64_add1_val_toNat (x := sp1) (by omega)
        frecipe fg; exact hJspC1 (sp1 + (1 : Val i64), ()) mL2 ⟨(by rw [hsp1Succ]; omega), _,
          (by simp [hstkLen]), hmL2, substContOk_push1 hcont1 hsp1Succ (by omega) hua0Eq hwa0Eq
          (Nat.lt_trans (huInl1B huar1).1 huLt) (Nat.lt_trans (hwInl1B hwar1).1 hwLt)
          fun hch => by
            rw [huGetD, hwGetD]
            exact DagSubstRel.inline1 huLt hwLt hunr hwnr huNotVar huar1 hwar1 hwuOpAr.2 hwuSort
              ha1EqUW hch⟩
      · refine wp_peel_p_i64 hJspC1 fun _ hJspC2 => ?_; frecipe split1
        · have huar2 : unr.ar = .inline2 := (huarIff .inline2).mp hc
          exact wp_subst_inline2_branch (sp1 := sp1) hctx huLt hwLt hunr hwnr huNotVar hmUnr hmWnr
            hmL hstkLen (by omega) (by have := workLen.isLt; omega) hcont1
            (congrArg BitVec.toNat huGetD) (congrArg BitVec.toNat hwGetD) hua0Eq hua1Eq hwa0Eq
            hwa1Eq huopIff huar2 hwuOpAr hwuSort rfl rfl rfl rfl rfl rfl hret0 hJspC2
        · refine wp_peel_p_i64 hJspC2 fun _ hJspC3 => ?_; frecipe split1
          · have huarA : unr.ar = .symApp := (huarIff .symApp).mp hc
            have hwarA : wnr.ar = .symApp := hwuOpAr.1.trans huarA
            rcases huAppB huarA with ⟨_, huGe2, huPoolLe, huAppCh⟩
            rcases hwAppB hwarA with ⟨_, _, hwPoolLe, hwAppCh⟩
            frecipe fg; refine wp_call_pool_base_ctx hPoolBase uW.toNat hctx hmDagL rfl rfl rfl ?_
            frecipe fg; refine wp_call_pool_base_ctx hPoolBase wW.toNat hctx hmDagL rfl rfl rfl ?_
            frecipe ld_nr hmUnr; frecipe ld_nr hmWnr; frecipe guard_f (hret0 hstkLen hmL)
            have ha1EqUW : unr.a1 = wnr.a1 :=
              UInt32.toBitVec_inj.mp (by rw [← hua1Eq, ← hwa1Eq]; exact hc)
            frecipe ld_nr hmUnr; frecipe guard_f (hret0 hstkLen hmL)
            have ha1Nat : unr.a1.toNat = wnr.a1.toNat := congrArg UInt32.toNat ha1EqUW
            have huPoolD : unr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode uW.toNat).size := huPoolLe
            have hwPoolD : wnr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode wW.toNat).size :=
              ha1Nat.symm ▸ hwPoolLe
            refine wp_subst_pool0_eq hRd32 hctx hmDagL hmUnr hmWnr rfl rfl rfl rfl hua0Eq hwa0Eq
              (by omega) (by omega) (hret0 hstkLen hmL) fun hsymUW => ?_
            exact wp_subst_pool_loop (capW := capW) (sp1 := sp1) hRd32 hctx huLt hwLt rfl rfl rfl
              rfl rfl rfl rfl (startK := 1) rfl (by omega) (by omega)
              (by have := workLen.isLt; omega) hstkLen hmL hcont1 hua0Eq hua1Eq hwa0Eq huPoolD
              hwPoolD hret0 hJspC3
              (subst_app_children_lt hctx huLt hwLt hunr hwnr huarA hwarA ha1EqUW huPoolD hwPoolD)
              (fun hbnds hargs => by
                rw [huGetD, hwGetD]
                exact DagSubstRel.symApp huLt hwLt hunr hwnr huNotVar huarA hwarA hwuOpAr.2 hwuSort
                  ha1EqUW huGe2 hsymUW hbnds hargs)
          · frecipe guard_t (hret0 hstkLen hmL)
            have huarP : unr.ar = .pooled := (huarIff .pooled).mp hc
            frecipe guard_t (hret0 hstkLen hmL)
            have huNotForall : unr.op ≠ NodeOp.forallOp.toUInt16 :=
              fun he => hc ((huopIff _).mpr he)
            frecipe guard_t (hret0 hstkLen hmL)
            have huNotExists : unr.op ≠ NodeOp.existsOp.toUInt16 :=
              fun he => hc ((huopIff _).mpr he)
            have hwarP : wnr.ar = .pooled := hwuOpAr.1.trans huarP
            rcases huPoolB huarP with ⟨huPoolLe, huPCases⟩
            rcases hwPoolB hwarP with ⟨hwPoolLe, hwPCases⟩
            frecipe fg; refine wp_call_pool_base_ctx hPoolBase uW.toNat hctx hmDagL rfl rfl rfl ?_
            frecipe fg; refine wp_call_pool_base_ctx hPoolBase wW.toNat hctx hmDagL rfl rfl rfl ?_
            frecipe ld_nr hmUnr; frecipe ld_nr hmWnr; frecipe guard_f (hret0 hstkLen hmL)
            have ha1EqUW : unr.a1 = wnr.a1 :=
              UInt32.toBitVec_inj.mp (by rw [← hua1Eq, ← hwa1Eq]; exact hc)
            have ha1Nat : unr.a1.toNat = wnr.a1.toNat := congrArg UInt32.toNat ha1EqUW
            have huPoolD : unr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode uW.toNat).size := huPoolLe
            have hwPoolD : wnr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode wW.toNat).size :=
              ha1Nat.symm ▸ hwPoolLe
            let startK : Nat := if unr.op == NodeOp.dtUpdater.toUInt16 then 1 else 0
            c0_hfast_nogrp_nobound; refine wp_join_same (ts := [i32])
              (fun ⟨sciW, ⟨⟩⟩ => sciW.toNat = startK ∧ startK ≤ unr.a1.toNat ∧
                (unr.op = NodeOp.dtUpdater.toUInt16 → (d.poolForNode uW.toNat)[unr.a0.toNat]? =
                  (d.poolForNode wW.toNat)[wnr.a0.toNat]?))
              (fun _ ⟨sciW, ⟨⟩⟩ ⟨hsciVal, hskLeA1, hupdSym⟩ => ?_) (fun _ hJsci => by
                frecipe split1
                · have huopU : unr.op = NodeOp.dtUpdater.toUInt16 := (huopIff _).mp hc
                  have ha13 : unr.a1.toNat = 3 := huPCases.elim (fun h => h.2.2.1) (fun h => absurd
                    huopU h.1)
                  refine wp_subst_pool0_eq hRd32 hctx hmDagL hmUnr hmWnr rfl rfl rfl rfl
                    hua0Eq hwa0Eq (by omega) (by omega) (hret0 hstkLen hmL) fun hselUW => ?_
                  have hsk1 : startK = 1 := by simp [startK, huopU]
                  frecipe fg; exact hJsci (1#32, ()) ⟨hsk1.symm, (by omega), fun _ => hselUW⟩
                · have huopNU : unr.op ≠ NodeOp.dtUpdater.toUInt16 :=
                    fun he => hc ((huopIff _).mpr he)
                  have hsk0 : startK = 0 := by
                    simp [startK, Bool.eq_false_iff.mpr fun h => huopNU (beq_iff_eq.mp h)]
                  c0_hfast_nogrp_nobound
                  exact hJsci (0#32, ()) ⟨hsk0.symm, (by omega), fun h => absurd h huopNU⟩)
            (try dsimp (config := { zeta := false }) only [Blocks.get])
            exact wp_subst_pool_loop (capW := capW) (sp1 := sp1) hRd32 hctx huLt hwLt rfl rfl rfl
              rfl rfl rfl rfl hsciVal hskLeA1 (by omega) (by have := workLen.isLt; omega) hstkLen
              hmL hcont1 hua0Eq hua1Eq hwa0Eq huPoolD hwPoolD hret0 hJspC3
              (subst_pooled_children_lt hctx huLt hwLt hunr hwnr huarP hwarP hwuOpAr.2 ha1EqUW
                huPoolD hwPoolD)
              (fun hbnds hchs => by
                rw [huGetD, hwGetD]
                exact DagSubstRel.pooled huLt hwLt hunr hwnr huNotVar huarP hwarP huNotForall
                  huNotExists hwuOpAr.2 hwuSort ha1EqUW hupdSym hbnds hchs)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
