/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.WP
public import LeanQbe.T.Examples.LeanKernelPrep.Runtime
public import LeanQbe.T.Examples.LeanKernelPrep.Ast
public import LeanQbe.T.Examples.LeanKernelPrep.Spec
public import LeanQbe.T.Examples.LeanKernelPrep.TypeChecker
public import LeanQbe.T.Examples.LeanKernelPrep.ProofsBase
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.HypFrameSyntax
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Step Proof for Mutually Recursive `infer_type` (`ProofsInfer`)

Proves the polymorphic-`Γ` inductive step theorem `infer_type_step_wp` over
`lean__infer_type_body`, covering `Sort`, `FVar`, `Const` (`subst_levels`), `App`
(`whnf` + `is_def_eq` + `instantiate_bvar0`), `Forall` (`Level::imax`), `Lam` (verified
`Forall` witness), and `Let` (type-checked zeta + tail `infer_type`), with exact
`ScopedDiagnostics` RAII restoration of `diag.enabled` on all normal and `TRY`-error paths
(`<= std3`, `0` `sorry`, default `200k` heartbeats).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernelPrep.Proofs

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.LeanKernelPrep.Runtime
open LeanQbe.T.Examples.LeanKernelPrep.Ast
open LeanQbe.T.Examples.LeanKernelPrep.Spec
open LeanQbe.T.Examples.LeanKernelPrep.TypeChecker
open scoped LeanQbe.T.FC

/-! ## O(1) Pure-Kernel Field Load/Store & RAII Combinators -/

private def RaiiPost (pEnv : BitVec 64) (env : lean__Environment)
    (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (pLctx : BitVec 64) (lctx : lean__LocalCtx) (ls : List lean__LocalEntry)
    (pDiag : BitVec 64) (origEn : BitVec 32) (R : Mem 64 → Prop) (res : KRes) :
    Post [Ty.bool, i64, i32] :=
  fun r m' =>
    r.1 = res.1.1 ∧ r.2.1 = res.1.2.1 ∧ r.2.2.1 = res.1.2.2 ∧
    KernelMem pEnv env cs nodes pLctx lctx ls pDiag { res.2 with enabled := origEn } R m'

private theorem load_field0_of_bytes {n k : Nat} {a : BitVec 64} {bs : List UInt8}
    {x : BitVec n} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes a bs ⋆ R) m) (hn : (Ty.bits n).bytes = k) (hw : k ≤ 2 ^ 64)
    (hlen : k ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hslice : bs.take k = Int.toBytes k x.toInt) :
    loadVal m (.bits n) a = some x := by
  rw [bytes_prefix a bs k hlen hfit, hslice, sep_assoc] at hm
  exact FC.C0Stepper.loadVal_toBytes_bv_of_bytes (hn ▸ hm) (hn ▸ hw)

private theorem load_field_of_bytes {n k off : Nat} {a : BitVec 64} {bs : List UInt8}
    {x : BitVec n} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes a bs ⋆ R) m) (hn : (Ty.bits n).bytes = k) (hw : k ≤ 2 ^ 64)
    (hlen : off + k ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hslice : (bs.drop off).take k = Int.toBytes k x.toInt) :
    loadVal m (.bits n) (a + BitVec.ofNat 64 off) = some x := by
  rw [bytes_slice a bs off k hlen hfit, hslice, sep_assoc] at hm
  exact FC.C0Stepper.loadVal_toBytes_bv_of_bytes (hn ▸ hm) (hn ▸ hw)

private theorem wp_store_field0_of_bytes {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {n k : Nat} {a : BitVec 64} {bs bs' : List UInt8} {v : Arg Val (.bits n)}
    {cont : Expr Val Cont rs} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes a bs ⋆ R) m) (hn : n = 8 * k) (hw : k ≤ 2 ^ 64)
    (hlen : k ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hrep : Int.toBytes k v.val.toInt ++ bs.drop k = bs')
    (hk : ∀ m', (bytes a bs' ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v (Arg.var a) cont) m := by
  rw [bytes_prefix a bs k hlen hfit, sep_assoc] at hm
  refine FC.C0Stepper.wp_store_bits_sep_of Γ Q X n k v (Arg.var a) cont m
    _ _ hn hw hm (List.length_take_of_le hlen) fun hm' => ?_
  change (bytes a (Int.toBytes k v.val.toInt) ⋆
    (bytes (a + BitVec.ofNat 64 k) (bs.drop k) ⋆ R)) _ at hm'
  rw [← sep_assoc, ← bytes_prefix_replace a bs _ k hlen (Int.toBytes_length k _) hfit, hrep] at hm'
  exact hk _ hm'

private theorem wp_store_field_of_bytes {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {n k off : Nat} {a : BitVec 64} {bs bs' : List UInt8} {v : Arg Val (.bits n)}
    {cont : Expr Val Cont rs} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes a bs ⋆ R) m) (hn : n = 8 * k) (hw : k ≤ 2 ^ 64)
    (hlen : off + k ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hrep : bs.take off ++ Int.toBytes k v.val.toInt ++ bs.drop (off + k) = bs')
    (hk : ∀ m', (bytes a bs' ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v (Arg.var (a + BitVec.ofNat 64 off)) cont) m := by
  rw [bytes_slice a bs off k hlen hfit, sep_assoc] at hm
  refine FC.C0Stepper.wp_store_bits_sep_of Γ Q X n k v (Arg.var (a + BitVec.ofNat 64 off)) cont m
    _ _ hn hw hm (List.length_take_of_le (by simp only [List.length_drop]; omega)) fun hm' => ?_
  change (bytes (a + BitVec.ofNat 64 off) (Int.toBytes k v.val.toInt) ⋆
    ((bytes a (bs.take off) ⋆
      bytes (a + BitVec.ofNat 64 (off + k)) (bs.drop (off + k))) ⋆ R)) _ at hm'
  rw [← sep_assoc, ← bytes_slice_replace a bs _ off k hlen (Int.toBytes_length k _) hfit, hrep]
    at hm'
  exact hk _ hm'

private theorem wp_load {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {t : Ty}
    {a : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs} {m : Mem 64}
    (hl : loadVal m t a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load t (Arg.var a) k) m :=
  ⟨v, hl, hk⟩

private theorem kernelMem_to_diag {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m) :
    (bytes pDiag d.toBytes ⋆ (EnvAt pEnv env cs nodes ⋆ LocalCtxAt pLctx lctx ls ⋆ R)) m := by
  unfold KernelMem DiagAt lean__Diagnostics.At at hm; exact fperm% hm

private theorem kernelMem_of_diag {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes pDiag d.toBytes ⋆ (EnvAt pEnv env cs nodes ⋆ LocalCtxAt pLctx lctx ls ⋆ R)) m) :
    KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m := by
  unfold KernelMem DiagAt lean__Diagnostics.At; exact fperm% hm

private theorem kernelMem_to_env {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m) :
    (bytes pEnv env.toBytes ⋆
      (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
        LocalCtxAt pLctx lctx ls ⋆ DiagAt pDiag d ⋆ R)) m := by
  unfold KernelMem EnvAt lean__Environment.At at hm; exact fperm% hm

private theorem wp_raii_enter {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pEnv pLctx pDiag : BitVec 64} {env : lean__Environment}
    {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i32 → Expr Val Cont rs}
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m)
    (hk : ∀ m1, KernelMem pEnv env cs nodes pLctx lctx ls pDiag { d with enabled := 1#32 } R m1 →
      wp Γ Q X (k d.enabled) m1) :
    wp Γ Q X (.load i32 (Arg.var pDiag) fun ld =>
      .store (t := i32) (Arg.imm 1#32) (Arg.var pDiag) (k ld)) m := by
  have hd := kernelMem_to_diag hm
  have hl := load_field0_of_bytes hd (k := 4) rfl (by decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide) d.slice_enabled
  refine wp_load hl ?_
  exact wp_store_field0_of_bytes hd (k := 4) rfl (by decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (d.set_enabled_toBytes 1#32) (fun m1 hm1 => hk m1 (kernelMem_of_diag hm1))

private theorem wp_diag_inc_checks {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pEnv pLctx pDiag : BitVec 64} {env : lean__Environment}
    {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs}
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m)
    (hk : ∀ m1, KernelMem pEnv env cs nodes pLctx lctx ls pDiag
        { d with checks := d.checks + 1#32 } R m1 → wp Γ Q X k m1) :
    wp Γ Q X
      (.let_ (op2 (OpCode.add i64) (Arg.var pDiag) (Arg.imm 4#64)) fun p1 =>
       .load i32 (Arg.var p1.1) fun ld =>
       .let_ (op2 (OpCode.add i32) (Arg.var ld) (Arg.imm 1#32)) fun c' =>
       .let_ (op2 (OpCode.add i64) (Arg.var pDiag) (Arg.imm 4#64)) fun p2 =>
       .store (t := i32) (Arg.var c'.1) (Arg.var p2.1) k) m := by
  have hd := kernelMem_to_diag hm
  have hl := load_field_of_bytes hd (k := 4) (off := 4) rfl (by decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide) d.slice_checks
  fsteps_straight; refine wp_load hl ?_; fsteps_straight
  exact wp_store_field_of_bytes hd (k := 4) (off := 4) rfl (by decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (d.set_checks_toBytes (d.checks + 1#32)) (fun m1 hm1 => hk m1 (kernelMem_of_diag hm1))

private theorem wp_raii_store_ret {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {pEnv pLctx pDiag : BitVec 64} {origEn : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes} {m : Mem 64}
    {a1 : Arg Val Ty.bool} {a2 : Arg Val i64} {a3 : Arg Val i32}
    (hQ : ∀ r m', RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m)
    (h1 : a1.val = resSpec.1.1) (h2 : a2.val = resSpec.1.2.1) (h3 : a3.val = resSpec.1.2.2)
    (hdEq : d = resSpec.2) :
    wp Γ Q X (.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
      (.ret (a1, a2, a3, PUnit.unit))) m := by
  refine wp_store_field0_of_bytes (kernelMem_to_diag hm) (k := 4) rfl (by decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (d.set_enabled_toBytes origEn) fun m1 hm1 => ?_
  rw [wp]; dsimp only [vals]
  exact hQ _ m1 ⟨h1, h2, h3, hdEq ▸ kernelMem_of_diag hm1⟩

private theorem wp_raii_ok {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {pEnv pLctx pDiag : BitVec 64} {origEn : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes} {m : Mem 64}
    {v : Arg Val i64}
    (hQ : ∀ r m', RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m)
    (hEq : resSpec = okRes v.val d) :
    wp Γ Q X (.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
      (.ret (Arg.imm true, v, Arg.imm 0#32, PUnit.unit))) m :=
  wp_raii_store_ret hQ hm (by rw [hEq]; rfl) (by rw [hEq]; rfl)
    (by rw [hEq]; rfl) (by rw [hEq]; rfl)

private theorem wp_raii_ok_eq {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {pEnv pLctx pDiag v' : BitVec 64} {origEn : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes} {m : Mem 64}
    {v : Arg Val i64}
    (hQ : ∀ r m', RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m)
    (hEq : resSpec = okRes v' d) (hv : v.val = v') :
    wp Γ Q X (.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
      (.ret (Arg.imm true, v, Arg.imm 0#32, PUnit.unit))) m :=
  wp_raii_ok hQ hm (hv ▸ hEq)

private theorem wp_raii_err {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {pEnv pLctx pDiag : BitVec 64} {origEn errCode : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes} {m : Mem 64}
    (hQ : ∀ r m', RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m)
    (hEq : resSpec = errRes errCode d) :
    wp Γ Q X
      (.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm errCode, ()) } fun p1 =>
       .let_ (op2 (OpCode.add i64) (Arg.var pDiag) (Arg.imm 8#64)) fun p2 =>
       .store (t := i64) (Arg.var p1.1) (Arg.var p2.1)
         (.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
           (.ret (Arg.imm false, Arg.imm 0#64, Arg.imm errCode, PUnit.unit)))) m := by
  fsteps_straight
  refine wp_store_field_of_bytes (kernelMem_to_diag hm) (k := 8) (off := 8) rfl (by decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (d.set_last_err_toBytes (BitVec.setWidth 64 errCode)) fun m1 hm1 => ?_
  exact wp_raii_store_ret hQ (kernelMem_of_diag hm1)
    (by rw [hEq]; rfl) (by rw [hEq]; rfl) (by rw [hEq]; rfl) (by rw [hEq]; rfl)

private theorem loadVal_env_consts {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m) :
    loadVal m i64 pEnv = some env.m_consts :=
  load_field0_of_bytes (kernelMem_to_env hm) (k := 8) rfl (by decide)
    (by rw [lean__Environment.toBytes_length]; decide)
    (by rw [lean__Environment.toBytes_length]; decide) env.slice_m_consts

private theorem loadVal_env_nodes {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m) :
    loadVal m i64 (pEnv + 16#64) = some env.m_nodes :=
  load_field_of_bytes (kernelMem_to_env hm) (k := 8) (off := 16) rfl (by decide)
    (by rw [lean__Environment.toBytes_length]; decide)
    (by rw [lean__Environment.toBytes_length]; decide) env.slice_m_nodes

private theorem loadVal_env_num_nodes {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m) :
    loadVal m i64 (pEnv + 24#64) = some env.m_num_nodes :=
  load_field_of_bytes (kernelMem_to_env hm) (k := 8) (off := 24) rfl (by decide)
    (by rw [lean__Environment.toBytes_length]; decide)
    (by rw [lean__Environment.toBytes_length]; decide) env.slice_m_num_nodes

private theorem loadVal_node_tag {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : EnvWf env cs nodes) {e : BitVec 64} (hlt : nodeIdx e < nodes.length)
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m) :
    loadVal m i8 (env.m_nodes + ((e >>> 3) - 1#64) * 32#64 + 7#64) =
      some (nodes[nodeIdx e]'hlt).m_tag := by
  obtain ⟨_, hmNd⟩ := kernelMem_focus_node hwf hlt hm
  exact load_field_of_bytes hmNd (k := 1) (off := 7) rfl (by decide)
    (by rw [lean__ExprNode.toBytes_length]; decide)
    (by rw [lean__ExprNode.toBytes_length]; decide) (nodes[nodeIdx e]'hlt).slice_m_tag

private theorem loadVal_node_a0 {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : EnvWf env cs nodes) {e : BitVec 64} (hlt : nodeIdx e < nodes.length)
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m) :
    loadVal m i64 (env.m_nodes + ((e >>> 3) - 1#64) * 32#64 + 8#64) =
      some (nodes[nodeIdx e]'hlt).a0 := by
  obtain ⟨_, hmNd⟩ := kernelMem_focus_node hwf hlt hm
  exact load_field_of_bytes hmNd (k := 8) (off := 8) rfl (by decide)
    (by rw [lean__ExprNode.toBytes_length]; decide)
    (by rw [lean__ExprNode.toBytes_length]; decide) (nodes[nodeIdx e]'hlt).slice_a0

private theorem loadVal_node_a1 {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : EnvWf env cs nodes) {e : BitVec 64} (hlt : nodeIdx e < nodes.length)
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m) :
    loadVal m i64 (env.m_nodes + ((e >>> 3) - 1#64) * 32#64 + 16#64) =
      some (nodes[nodeIdx e]'hlt).a1 := by
  obtain ⟨_, hmNd⟩ := kernelMem_focus_node hwf hlt hm
  exact load_field_of_bytes hmNd (k := 8) (off := 16) rfl (by decide)
    (by rw [lean__ExprNode.toBytes_length]; decide)
    (by rw [lean__ExprNode.toBytes_length]; decide) (nodes[nodeIdx e]'hlt).slice_a1

private theorem loadVal_node_a2 {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : EnvWf env cs nodes) {e : BitVec 64} (hlt : nodeIdx e < nodes.length)
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m) :
    loadVal m i64 (env.m_nodes + ((e >>> 3) - 1#64) * 32#64 + 24#64) =
      some (nodes[nodeIdx e]'hlt).a2 := by
  obtain ⟨_, hmNd⟩ := kernelMem_focus_node hwf hlt hm
  exact load_field_of_bytes hmNd (k := 8) (off := 24) rfl (by decide)
    (by rw [lean__ExprNode.toBytes_length]; decide)
    (by rw [lean__ExprNode.toBytes_length]; decide) (nodes[nodeIdx e]'hlt).slice_a2

private theorem loadVal_const_type {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : EnvWf env cs nodes) {ci : Nat} (hlt : ci < cs.length)
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m) :
    loadVal m i64 (env.m_consts + BitVec.ofNat 64 ci * 32#64 + 16#64) =
      some (cs[ci]'hlt).type_raw := by
  obtain ⟨_, hmCe⟩ := kernelMem_focus_const hwf hlt hm
  exact load_field_of_bytes hmCe (k := 8) (off := 16) rfl (by decide)
    (by rw [lean__ConstEntry.toBytes_length]; decide)
    (by rw [lean__ConstEntry.toBytes_length]; decide) (cs[ci]'hlt).slice_type_raw

/-! ## Pure Spec, BitVec & Control-Flow Helpers -/

private theorem bv8_setWidth32_eq {x : BitVec 8} {c : Nat} (hc : c < 256)
    (h : BitVec.setWidth 32 x = BitVec.ofNat 32 c) : x = BitVec.ofNat 8 c := by
  have hx : x.toNat < 256 := x.isLt
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]; exact h1

private theorem bv8_setWidth32_ne {x : BitVec 8} {c : Nat} (hc : c < 256)
    (h : BitVec.setWidth 32 x ≠ BitVec.ofNat 32 c) : x ≠ BitVec.ofNat 8 c := by
  intro heq; apply h; subst heq; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ofNat_succ_sub1 {ci len : Nat} (hlt : ci < len) (hfit : 32 * len < 2 ^ 64) :
    BitVec.ofNat 64 (ci + 1) - 1 = BitVec.ofNat 64 ci := by
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h1]; omega))]
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem mkSort_of_raw (v : BitVec 64) :
    ((1#64 ||| 3#64 <<< 1) ||| (v &&& 16777215#64) <<< 4) = mkSort v := by
  have h7 : (1#64 ||| 3#64 <<< 1 : BitVec 64) = 7#64 := by decide
  rw [h7]; rfl

private theorem mkSort_succ_eq (e : BitVec 64) :
    ((1#64 ||| 3#64 <<< 1) |||
      (((e >>> 4 &&& 16777215#64 &&& 255#64) |||
          ((((e >>> 4 &&& 16777215#64) >>> 8 &&& 65535#64) + 1#64) &&& 65535#64) <<< 8) &&&
        16777215#64) <<< 4) =
    mkSort (levelSucc (asLevel e)) := by
  have h7 : (1#64 ||| 3#64 <<< 1 : BitVec 64) = 7#64 := by decide
  rw [h7]; rfl

private theorem bvar0_raw_eq :
    ((1#64 ||| 0#64 <<< 1) ||| (0#64 &&& 268435455#64) <<< 4) = 1#64 := by decide

private theorem isSort_false_of_not_scalar {e : BitVec 64} (h : (e &&& 1#64) = 0#64) :
    isSort e = false := by simp [isSort, isScalar, h]

private theorem isSort_false_of_ne_tag {e : BitVec 64} (h : ((e >>> 1) &&& 7#64) ≠ 3#64) :
    isSort e = false := by simp [isSort, scalarTag, h]

private theorem substLevels_sort_param {ty lvl : BitVec 64}
    (h1 : (ty &&& 1#64) ≠ 0#64) (h2 : ((ty >>> 1) &&& 7#64) = 3#64)
    (h3 : (((ty >>> 4) &&& 0xFFFFFF#64) &&& 0xF#64) = 1#64)
    (h4 : ((((ty >>> 4) &&& 0xFFFFFF#64) >>> 4) &&& 0xF#64) = (0#64 &&& 0xF#64)) :
    ((1#64 ||| 3#64 <<< 1) |||
      ((((lvl &&& 255#64) |||
        ((((lvl >>> 8) &&& 65535#64) +
          ((((ty >>> 4) &&& 16777215#64) >>> 8) &&& 65535#64)) &&& 65535#64) <<< 8) &&&
        16777215#64) <<< 4)) = substLevelsSpec ty 0#64 lvl := by
  unfold substLevelsSpec; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]
  unfold levelSubst; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h3, h4⟩)]
  exact mkSort_of_raw _

private theorem substLevels_sort_noparam {ty lvl : BitVec 64}
    (h1 : (ty &&& 1#64) ≠ 0#64) (h2 : ((ty >>> 1) &&& 7#64) = 3#64)
    (hnp : ¬ ((((ty >>> 4) &&& 0xFFFFFF#64) &&& 0xF#64) = 1#64 ∧
      ((((ty >>> 4) &&& 0xFFFFFF#64) >>> 4) &&& 0xF#64) = (0#64 &&& 0xF#64))) :
    ((1#64 ||| 3#64 <<< 1) |||
      ((((ty >>> 4) &&& 16777215#64) &&& 16777215#64) <<< 4)) = substLevelsSpec ty 0#64 lvl := by
  unfold substLevelsSpec; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]
  unfold levelSubst; rw [ite_eq_right_of_eq_false _ _ (eq_false hnp)]
  exact mkSort_of_raw _

private theorem substLevels_other {ty lvl : BitVec 64}
    (h : ¬ ((ty &&& 1#64) ≠ 0#64 ∧ ((ty >>> 1) &&& 7#64) = 3#64)) :
    ty = substLevelsSpec ty 0#64 lvl := by
  unfold substLevelsSpec; rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

private theorem imax_zero_eq {u v : BitVec 64} (hv0 : v = 0#64) :
    (0#64 : BitVec 64) = levelImax u v := by
  unfold levelImax; rw [ite_eq_left_of_eq_true _ _ (eq_true hv0)]

private theorem imax_nat_le_eq {u v : BitVec 64} (hv0 : v ≠ 0#64)
    (hu0 : (u &&& 0xF#64) = 0#64) (hv0k : (v &&& 0xF#64) = 0#64)
    (hle : ((v >>> 8) &&& 0xFFFF#64).toNat ≤ ((u >>> 8) &&& 0xFFFF#64).toNat) :
    (((u >>> 8) &&& 65535#64) <<< 8) = levelImax u v := by
  unfold levelImax
  rw [ite_eq_right_of_eq_false _ _ (eq_false hv0),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨hu0, hv0k⟩)]
  dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true (BitVec.le_def.mpr hle))]

private theorem imax_nat_gt_eq {u v : BitVec 64} (hv0 : v ≠ 0#64)
    (hu0 : (u &&& 0xF#64) = 0#64) (hv0k : (v &&& 0xF#64) = 0#64)
    (hgt : ¬ ((v >>> 8) &&& 0xFFFF#64).toNat ≤ ((u >>> 8) &&& 0xFFFF#64).toNat) :
    (((v >>> 8) &&& 65535#64) <<< 8) = levelImax u v := by
  unfold levelImax
  rw [ite_eq_right_of_eq_false _ _ (eq_false hv0),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨hu0, hv0k⟩)]
  dsimp only; rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hgt (BitVec.le_def.mp h)))]

private theorem imax_nonnat_eq {u v : BitVec 64} (hv0 : v ≠ 0#64)
    (hnn : ¬ ((u &&& 0xF#64) = 0#64 ∧ (v &&& 0xF#64) = 0#64)) :
    v = levelImax u v := by
  unfold levelImax
  rw [ite_eq_right_of_eq_false _ _ (eq_false hv0),
      ite_eq_right_of_eq_false _ _ (eq_false hnn)]

private theorem inferType_const {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {ls : List lean__LocalEntry} {e : BitVec 64} {d : lean__Diagnostics} {k : Nat}
    {nd : lean__ExprNode}
    (hsc : isScalar e = false) (hgn : getNode? nodes e = some nd) (htag : nd.m_tag = 4#8) :
    Spec.inferType cs nodes ls e d (k + 1) =
      let d1 : lean__Diagnostics := { d with checks := d.checks + 1#32 }
      match findConst cs nd.a0 with
      | none => errRes 1#32 d1
      | some ci =>
        match cs[ci]? with
        | none => errRes 1#32 d1
        | some ce => okRes (substLevelsSpec ce.type_raw 0#64 nd.a1) d1 := by
  unfold inferType
  simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, htag, beq_self_eq_true]; rfl

private theorem inferType_app {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {ls : List lean__LocalEntry} {e : BitVec 64} {d : lean__Diagnostics} {k : Nat}
    {nd : lean__ExprNode}
    (hsc : isScalar e = false) (hgn : getNode? nodes e = some nd) (htag : nd.m_tag = 5#8) :
    Spec.inferType cs nodes ls e d (k + 1) =
      let d1 : lean__Diagnostics := { d with checks := d.checks + 1#32 }
      tryKRes (Spec.inferType cs nodes ls nd.a0 d1 k) fun fnTy d2 =>
      tryKRes (Spec.whnf cs nodes ls fnTy d2 k) fun fnTyW d3 =>
      match getNode? nodes fnTyW with
      | none => errRes 6#32 d3
      | some piNd =>
        if piNd.m_tag != 7#8 then errRes 6#32 d3
        else
          tryKRes (Spec.inferType cs nodes ls nd.a1 d3 k) fun argTy d4 =>
          tryKRes (Spec.isDefEq cs nodes ls argTy piNd.a0 d4 k) fun eqOk d5 =>
          if eqOk == 0#64 then errRes 5#32 d5
          else okRes (instantiateBVar0Spec piNd.a1 nd.a1) d5 := by
  conv => lhs; unfold inferType
  simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, htag,
    show (5#8 == 4#8) = false by decide, beq_self_eq_true]; rfl

private theorem inferType_forall {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {ls : List lean__LocalEntry} {e : BitVec 64} {d : lean__Diagnostics} {k : Nat}
    {nd : lean__ExprNode}
    (hsc : isScalar e = false) (hgn : getNode? nodes e = some nd) (htag : nd.m_tag = 7#8) :
    Spec.inferType cs nodes ls e d (k + 1) =
      let d1 : lean__Diagnostics := { d with checks := d.checks + 1#32 }
      tryKRes (Spec.inferType cs nodes ls nd.a0 d1 k) fun dTy d2 =>
      tryKRes (Spec.whnf cs nodes ls dTy d2 k) fun dW d3 =>
      if !isSort dW then errRes 7#32 d3
      else
        tryKRes (Spec.inferType cs nodes ls nd.a1 d3 k) fun cTy d4 =>
        tryKRes (Spec.whnf cs nodes ls cTy d4 k) fun cW d5 =>
        if !isSort cW then errRes 7#32 d5
        else okRes (mkSort (levelImax (asLevel dW) (asLevel cW))) d5 := by
  conv => lhs; unfold inferType
  simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, htag,
    show (7#8 == 4#8) = false by decide,
    show (7#8 == 5#8) = false by decide, beq_self_eq_true]

private theorem inferType_lam {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {ls : List lean__LocalEntry} {e : BitVec 64} {d : lean__Diagnostics} {k : Nat}
    {nd : lean__ExprNode}
    (hsc : isScalar e = false) (hgn : getNode? nodes e = some nd) (htag : nd.m_tag = 6#8) :
    Spec.inferType cs nodes ls e d (k + 1) =
      let d1 : lean__Diagnostics := { d with checks := d.checks + 1#32 }
      tryKRes (Spec.inferType cs nodes ls nd.a0 d1 k) fun dTy d2 =>
      tryKRes (Spec.whnf cs nodes ls dTy d2 k) fun dW d3 =>
      if !isSort dW then errRes 7#32 d3
      else
        tryKRes (Spec.inferType cs nodes ls nd.a1 d3 k) fun bTy d4 =>
        match getNode? nodes nd.a2 with
        | none => errRes 5#32 d4
        | some piNd =>
          if piNd.m_tag != 7#8 then errRes 5#32 d4
          else
            tryKRes (Spec.isDefEq cs nodes ls nd.a0 piNd.a0 d4 k) fun eqD d5 =>
            if eqD == 0#64 then errRes 5#32 d5
            else
              tryKRes (Spec.isDefEq cs nodes ls bTy piNd.a1 d5 k) fun eqC d6 =>
              if eqC == 0#64 then errRes 5#32 d6
              else okRes nd.a2 d6 := by
  conv => lhs; unfold inferType
  simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, htag,
    show (6#8 == 4#8) = false by decide,
    show (6#8 == 5#8) = false by decide,
    show (6#8 == 7#8) = false by decide, beq_self_eq_true]; rfl

private theorem inferType_let {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {ls : List lean__LocalEntry} {e : BitVec 64} {d : lean__Diagnostics} {k : Nat}
    {nd : lean__ExprNode}
    (hsc : isScalar e = false) (hgn : getNode? nodes e = some nd) (htag : nd.m_tag = 8#8) :
    Spec.inferType cs nodes ls e d (k + 1) =
      let d1 : lean__Diagnostics := { d with checks := d.checks + 1#32 }
      tryKRes (Spec.inferType cs nodes ls nd.a0 d1 k) fun tTy d2 =>
      tryKRes (Spec.whnf cs nodes ls tTy d2 k) fun tW d3 =>
      if !isSort tW then errRes 7#32 d3
      else
        tryKRes (Spec.inferType cs nodes ls nd.a1 d3 k) fun vTy d4 =>
        tryKRes (Spec.isDefEq cs nodes ls vTy nd.a0 d4 k) fun eqV d5 =>
        if eqV == 0#64 then errRes 5#32 d5
        else Spec.inferType cs nodes ls (instantiateBVar0Spec nd.a2 nd.a1) d5 k := by
  conv => lhs; unfold inferType
  simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, htag,
    show (8#8 == 4#8) = false by decide,
    show (8#8 == 5#8) = false by decide,
    show (8#8 == 7#8) = false by decide,
    show (8#8 == 6#8) = false by decide, beq_self_eq_true]

private theorem wp_isNode_branch {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {x : BitVec 64} {tCase fCase : Expr Val Cont rs}
    (ht : isNode x = true → wp Γ Q X tCase m)
    (hf : isNode x = false → wp Γ Q X fCase m) :
    wp Γ Q X
      (.group (fun _ => .cons (fun (b : Tup Val [Ty.bool]) => .jnz (Arg.var b.1) tCase fCase) .nil)
        fun Js =>
        .let_ (op2 (OpCode.cmp .ne i64 Ty.bool rfl) (Arg.var x) (Arg.imm 0#64)) fun p1 =>
        .jnz (Arg.var p1.1)
          (.let_ (op2 (OpCode.and i64) (Arg.var x) (Arg.imm 7#64)) fun p2 =>
           .let_ (op2 (OpCode.cmp .eq i64 Ty.bool rfl) (Arg.var p2.1) (Arg.imm 0#64)) fun p3 =>
           .jnz (Arg.var p3.1) (.jump Js.1 (Arg.imm true, ())) (.jump Js.1 (Arg.imm false, ())))
          (.jump Js.1 (Arg.imm false, ()))) m := by
  rw [wp]; intro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩
  fguard_split hnz hz
  · fguard_split ha0 haNz
    · fsteps_straight
      refine hJ (true, ()) m (by
        rw [wp]; dsimp only [Arg.val]
        exact ⟨fun _ => ht ((isNode_true_iff x).mpr ⟨hnz, ha0⟩), fun h => absurd h (by decide)⟩)
    · fsteps_straight
      refine hJ (false, ()) m (by
        rw [wp]; dsimp only [Arg.val]
        exact ⟨fun h => absurd h (by decide), fun _ => hf ((isNode_false_iff x).mpr (Or.inr haNz))⟩)
  · fsteps_straight
    refine hJ (false, ()) m (by
      rw [wp]; dsimp only [Arg.val]
      exact ⟨fun h => absurd h (by decide), fun _ => hf ((isNode_false_iff x).mpr (Or.inl hz))⟩)

/-! ## Shared `TRY` & Tail-Call RAII Combinators -/

private theorem wp_try_infer {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {k k' : Nat} {pEnv pLctx arg fuel' pDiag : BitVec 64} {origEn : BitVec 32}
    {okCont : Tup Val [Ty.bool, i64, i32] → Expr Val Cont [Ty.bool, i64, i32]}
    {hint : InlineHint} {mCur : Mem 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {dCur : lean__Diagnostics} {R : Mem 64 → Prop}
    {resSpec : KRes} {contSpec : BitVec 64 → lean__Diagnostics → KRes}
    (hInfer : ∀ k' < k, ∀ xs m Q X, InferTypeSpec k' xs m Q X →
      Γ "lean__infer_type" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hQOn : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hk' : k' < k) (hf' : fuel'.toNat = k')
    (hEnvWf : EnvWf env cs nodes) (hLctxWf : LocalCtxWf lctx ls)
    (hmCur : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dCur R mCur)
    (hRes : resSpec = tryKRes (Spec.inferType cs nodes ls arg dCur k') contSpec)
    (hOk : ∀ (r : Tup Val [Ty.bool, i64, i32]) (m1 : Mem 64) (d1 : lean__Diagnostics),
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag d1 R m1 →
      resSpec = contSpec r.2.1 d1 → wp Γ Q X (okCont r) m1) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [Ty.bool, i64, i32]) "lean__infer_type"
        (Arg.var pEnv, Arg.var pLctx, Arg.var arg, Arg.var fuel', Arg.var pDiag, PUnit.unit)
        (fun r => Expr.jnz (Arg.var r.1) (okCont r)
          (Expr.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
            (Expr.ret (Arg.imm false, Arg.imm 0#64, Arg.var r.2.2.1, PUnit.unit))))
        hint) mCur := by
  rw [wp]; dsimp only [vals, Arg.val]
  refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R
      (Spec.inferType cs nodes ls arg dCur k'), X, ?_, ?_, fun _ _ _ _ h => h⟩
  · apply hInfer k' hk'
    refine ⟨by omega, env, cs, nodes, lctx, ls, dCur, R, hEnvWf, hLctxWf, hmCur, ?_⟩
    rw [hf']; exact fun r m' h => h
  · intro r m1 ⟨hr1, hr2, hr3, hm1⟩
    cases hok : r.1 with
    | false =>
      rw [wp]; dsimp only [Arg.val]; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hEq : resSpec = propErr r.2.2.1 (Spec.inferType cs nodes ls arg dCur k').2 := by
        rw [hRes]; unfold tryKRes; rw [← hr1, hok, hr3]; rfl
      exact wp_raii_store_ret hQOn hm1 (by rw [hEq]; rfl) (by rw [hEq]; rfl)
        (by rw [hEq]; rfl) (by rw [hEq]; rfl)
    | true =>
      rw [wp]; dsimp only [Arg.val]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      exact hOk r m1 _ hm1 (by rw [hRes]; unfold tryKRes; rw [← hr1, hok, hr2]; rfl)

private theorem wp_try_whnf {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {k k' : Nat} {pEnv pLctx arg fuel' pDiag : BitVec 64} {origEn : BitVec 32}
    {okCont : Tup Val [Ty.bool, i64, i32] → Expr Val Cont [Ty.bool, i64, i32]}
    {hint : InlineHint} {mCur : Mem 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {dCur : lean__Diagnostics} {R : Mem 64 → Prop}
    {resSpec : KRes} {contSpec : BitVec 64 → lean__Diagnostics → KRes}
    (hWhnf : ∀ k' < k, ∀ xs m Q X, WhnfSpec k' xs m Q X →
      Γ "lean__whnf" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hQOn : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hk' : k' < k) (hf' : fuel'.toNat = k')
    (hEnvWf : EnvWf env cs nodes) (hLctxWf : LocalCtxWf lctx ls)
    (hmCur : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dCur R mCur)
    (hRes : resSpec = tryKRes (Spec.whnf cs nodes ls arg dCur k') contSpec)
    (hOk : ∀ (r : Tup Val [Ty.bool, i64, i32]) (m1 : Mem 64) (d1 : lean__Diagnostics),
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag d1 R m1 →
      resSpec = contSpec r.2.1 d1 → wp Γ Q X (okCont r) m1) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [Ty.bool, i64, i32]) "lean__whnf"
        (Arg.var pEnv, Arg.var pLctx, Arg.var arg, Arg.var fuel', Arg.var pDiag, PUnit.unit)
        (fun r => Expr.jnz (Arg.var r.1) (okCont r)
          (Expr.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
            (Expr.ret (Arg.imm false, Arg.imm 0#64, Arg.var r.2.2.1, PUnit.unit))))
        hint) mCur := by
  rw [wp]; dsimp only [vals, Arg.val]
  refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R
      (Spec.whnf cs nodes ls arg dCur k'), X, ?_, ?_, fun _ _ _ _ h => h⟩
  · apply hWhnf k' hk'
    refine ⟨by omega, env, cs, nodes, lctx, ls, dCur, R, hEnvWf, hLctxWf, hmCur, ?_⟩
    rw [hf']; exact fun r m' h => h
  · intro r m1 ⟨hr1, hr2, hr3, hm1⟩
    cases hok : r.1 with
    | false =>
      rw [wp]; dsimp only [Arg.val]; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hEq : resSpec = propErr r.2.2.1 (Spec.whnf cs nodes ls arg dCur k').2 := by
        rw [hRes]; unfold tryKRes; rw [← hr1, hok, hr3]; rfl
      exact wp_raii_store_ret hQOn hm1 (by rw [hEq]; rfl) (by rw [hEq]; rfl)
        (by rw [hEq]; rfl) (by rw [hEq]; rfl)
    | true =>
      rw [wp]; dsimp only [Arg.val]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      exact hOk r m1 _ hm1 (by rw [hRes]; unfold tryKRes; rw [← hr1, hok, hr2]; rfl)

private theorem wp_try_defEq {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {k k' : Nat} {pEnv pLctx argA argB fuel' pDiag : BitVec 64} {origEn : BitVec 32}
    {okCont : Tup Val [Ty.bool, i64, i32] → Expr Val Cont [Ty.bool, i64, i32]}
    {hint : InlineHint} {mCur : Mem 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {dCur : lean__Diagnostics} {R : Mem 64 → Prop}
    {resSpec : KRes} {contSpec : BitVec 64 → lean__Diagnostics → KRes}
    (hDefEq : ∀ k' < k, ∀ xs m Q X, IsDefEqSpec k' xs m Q X →
      Γ "lean__is_def_eq" [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hQOn : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hk' : k' < k) (hf' : fuel'.toNat = k')
    (hEnvWf : EnvWf env cs nodes) (hLctxWf : LocalCtxWf lctx ls)
    (hmCur : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dCur R mCur)
    (hRes : resSpec = tryKRes (Spec.isDefEq cs nodes ls argA argB dCur k') contSpec)
    (hOk : ∀ (r : Tup Val [Ty.bool, i64, i32]) (m1 : Mem 64) (d1 : lean__Diagnostics),
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag d1 R m1 →
      resSpec = contSpec r.2.1 d1 → wp Γ Q X (okCont r) m1) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [Ty.bool, i64, i32])
        "lean__is_def_eq"
        (Arg.var pEnv, Arg.var pLctx, Arg.var argA, Arg.var argB,
          Arg.var fuel', Arg.var pDiag, PUnit.unit)
        (fun r => Expr.jnz (Arg.var r.1) (okCont r)
          (Expr.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
            (Expr.ret (Arg.imm false, Arg.imm 0#64, Arg.var r.2.2.1, PUnit.unit))))
        hint) mCur := by
  rw [wp]; dsimp only [vals, Arg.val]
  refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R
      (Spec.isDefEq cs nodes ls argA argB dCur k'), X, ?_, ?_, fun _ _ _ _ h => h⟩
  · apply hDefEq k' hk'
    refine ⟨by omega, env, cs, nodes, lctx, ls, dCur, R, hEnvWf, hLctxWf, hmCur, ?_⟩
    rw [hf']; exact fun r m' h => h
  · intro r m1 ⟨hr1, hr2, hr3, hm1⟩
    cases hok : r.1 with
    | false =>
      rw [wp]; dsimp only [Arg.val]; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hEq : resSpec = propErr r.2.2.1 (Spec.isDefEq cs nodes ls argA argB dCur k').2 := by
        rw [hRes]; unfold tryKRes; rw [← hr1, hok, hr3]; rfl
      exact wp_raii_store_ret hQOn hm1 (by rw [hEq]; rfl) (by rw [hEq]; rfl)
        (by rw [hEq]; rfl) (by rw [hEq]; rfl)
    | true =>
      rw [wp]; dsimp only [Arg.val]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      exact hOk r m1 _ hm1 (by rw [hRes]; unfold tryKRes; rw [← hr1, hok, hr2]; rfl)

private theorem wp_try_infer_whnf {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {k k' : Nat} {pEnv pLctx arg fuel pDiag : BitVec 64} {origEn : BitVec 32}
    {okCont : Tup Val [Ty.bool, i64, i32] → Expr Val Cont [Ty.bool, i64, i32]}
    {h1 h2 : InlineHint} {mCur : Mem 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {dCur : lean__Diagnostics} {R : Mem 64 → Prop}
    {resSpec : KRes} {contSpec : BitVec 64 → lean__Diagnostics → KRes}
    (hInfer : ∀ k' < k, ∀ xs m Q X, InferTypeSpec k' xs m Q X →
      Γ "lean__infer_type" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hWhnf : ∀ k' < k, ∀ xs m Q X, WhnfSpec k' xs m Q X →
      Γ "lean__whnf" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hQOn : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hk' : k' < k) (hf' : (fuel - 1#64).toNat = k')
    (hEnvWf : EnvWf env cs nodes) (hLctxWf : LocalCtxWf lctx ls)
    (hmCur : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dCur R mCur)
    (hRes : resSpec =
      tryKRes (Spec.inferType cs nodes ls arg dCur k') fun ty d1 =>
      tryKRes (Spec.whnf cs nodes ls ty d1 k') contSpec)
    (hOk : ∀ (r : Tup Val [Ty.bool, i64, i32]) (m2 : Mem 64) (d2 : lean__Diagnostics),
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag d2 R m2 →
      resSpec = contSpec r.2.1 d2 → wp Γ Q X (okCont r) m2) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [Ty.bool, i64, i32]) "lean__infer_type"
        (Arg.var pEnv, Arg.var pLctx, Arg.var arg, Arg.var (fuel - 1#64),
          Arg.var pDiag, PUnit.unit)
        (fun r1 => Expr.jnz (Arg.var r1.1)
          (Expr.let_ (op2 (OpCode.sub i64) (Arg.var fuel) (Arg.imm 1#64)) fun rf =>
            Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [Ty.bool, i64, i32]) "lean__whnf"
              (Arg.var pEnv, Arg.var pLctx, Arg.var r1.2.1, Arg.var rf.1,
                Arg.var pDiag, PUnit.unit)
              (fun r2 => Expr.jnz (Arg.var r2.1) (okCont r2)
                (Expr.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
                  (Expr.ret (Arg.imm false, Arg.imm 0#64, Arg.var r2.2.2.1, PUnit.unit))))
              h2)
          (Expr.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
            (Expr.ret (Arg.imm false, Arg.imm 0#64, Arg.var r1.2.2.1, PUnit.unit))))
        h1) mCur := by
  refine wp_try_infer hInfer hQOn hk' hf' hEnvWf hLctxWf hmCur hRes fun _ m1 _ hm1 hRes1 => ?_
  fsteps_straight
  exact wp_try_whnf hWhnf hQOn hk' hf' hEnvWf hLctxWf hm1 hRes1 hOk

private theorem wp_tail_infer {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {k k' : Nat} {pEnv pLctx arg fuel' pDiag : BitVec 64} {origEn : BitVec 32}
    {hint : InlineHint} {mCur : Mem 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {dCur : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes}
    (hInfer : ∀ k' < k, ∀ xs m Q X, InferTypeSpec k' xs m Q X →
      Γ "lean__infer_type" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hQOn : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hk' : k' < k) (hf' : fuel'.toNat = k')
    (hEnvWf : EnvWf env cs nodes) (hLctxWf : LocalCtxWf lctx ls)
    (hmCur : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dCur R mCur)
    (hRes : resSpec = Spec.inferType cs nodes ls arg dCur k') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [Ty.bool, i64, i32]) "lean__infer_type"
        (Arg.var pEnv, Arg.var pLctx, Arg.var arg, Arg.var fuel', Arg.var pDiag, PUnit.unit)
        (fun r => Expr.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
          (Expr.ret (Arg.var r.1, Arg.var r.2.1, Arg.var r.2.2.1, PUnit.unit)))
        hint) mCur := by
  rw [wp]; dsimp only [vals, Arg.val]
  refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R resSpec, X, ?_, ?_, fun _ _ _ _ h => h⟩
  · apply hInfer k' hk'
    refine ⟨by omega, env, cs, nodes, lctx, ls, dCur, R, hEnvWf, hLctxWf, hmCur, ?_⟩
    rw [hf', ← hRes]; exact fun r m' h => h
  · intro r m1 ⟨hr1, hr2, hr3, hm1⟩
    exact wp_raii_store_ret hQOn hm1 hr1 hr2 hr3 rfl

private theorem wp_check_sort_err {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {pEnv pLctx pDiag w : BitVec 64} {origEn : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec kSpec : KRes} {m : Mem 64}
    {okBody : Expr Val Cont [Ty.bool, i64, i32]}
    (hQOn : ∀ r m', RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m)
    (hRes : resSpec = if !isSort w then errRes 7#32 d else kSpec)
    (hOk : isSort w = true → resSpec = kSpec → wp Γ Q X okBody m) :
    wp Γ Q X
      (.group (fun _ => .cons (fun (_ : Tup Val []) =>
          .let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 7#32, ()) } fun p1 =>
          .let_ (op2 (OpCode.add i64) (Arg.var pDiag) (Arg.imm 8#64)) fun p2 =>
          .store (t := i64) (Arg.var p1.1) (Arg.var p2.1)
            (.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
              (.ret (Arg.imm false, Arg.imm 0#64, Arg.imm 7#32, PUnit.unit)))) .nil) fun Js =>
        .let_ (op2 (OpCode.and i64) (Arg.var w) (Arg.imm 1#64)) fun p1 =>
        .let_ (op2 (OpCode.cmp .ne i64 Ty.bool rfl) (Arg.var p1.1) (Arg.imm 0#64)) fun p2 =>
        .jnz (Arg.var p2.1)
          (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1#32, ()) } fun p3 =>
           .let_ (op2 (OpCode.lshr i64) (Arg.var w) (Arg.var p3.1)) fun p4 =>
           .let_ (op2 (OpCode.and i64) (Arg.var p4.1) (Arg.imm 7#64)) fun p5 =>
           .let_ (op2 (OpCode.cmp .ne i64 Ty.bool rfl) (Arg.var p5.1) (Arg.imm 3#64)) fun p6 =>
           .jnz (Arg.var p6.1) (.jump Js.1 ()) okBody)
          (.jump Js.1 ())) m := by
  rw [wp]; intro ⟨JErr, ⟨⟩⟩ ⟨hJErr, _⟩
  have hErr : isSort w = false → JErr () m := fun hns =>
    hJErr () m (wp_raii_err hQOn hm (by rw [hRes, hns]; rfl))
  fguard_split hsc hns
  · fguard_split hne heq
    · fsteps_straight; exact hErr (isSort_false_of_ne_tag hne)
    · have hs := (isSort_true_iff w).mpr ⟨hsc, heq⟩
      exact hOk hs (by rw [hRes, hs]; rfl)
  · fsteps_straight; exact hErr (isSort_false_of_not_scalar hns)

/-! ## Step Lemma: `infer_type_step_wp` -/

/-- Polymorphic-`Γ` inductive WP step lemma for `lean__infer_type` at fuel budget `k`. -/
public theorem infer_type_step_wp (Γ : Env) (k : Nat)
    (hFind : ∀ xs m Q X, EnvFindSpec xs m Q X →
      Γ "lean__Environment__find" [i64, i64] [Ty.bool, i64] xs m Q X)
    (hLctx : ∀ xs m Q X, LctxFindSpec xs m Q X →
      Γ "lean__LocalCtx__find_type" [i64, i64] [Ty.bool, i64] xs m Q X)
    (hWhnf : ∀ k' < k, ∀ xs m Q X, WhnfSpec k' xs m Q X →
      Γ "lean__whnf" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hDefEq : ∀ k' < k, ∀ xs m Q X, IsDefEqSpec k' xs m Q X →
      Γ "lean__is_def_eq" [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hInfer : ∀ k' < k, ∀ xs m Q X, InferTypeSpec k' xs m Q X →
      Γ "lean__infer_type" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X) :
    ∀ xs m Q X, InferTypeSpec k xs m Q X → Func.wp Γ lean__infer_type_body xs m Q X := by
  rintro ⟨pEnv, pLctx, e, fuel, pDiag, ⟨⟩⟩ m Q X
    ⟨hfuel, env, cs, nodes, lctx, ls, diag, R, hEnvWf, hLctxWf, hm, hQ⟩
  let dOn : lean__Diagnostics := { diag with enabled := 1#32 }
  have hQOn : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag diag.enabled R
        (Spec.inferType cs nodes ls e dOn fuel.toNat) r m' → Q r m' :=
    fun r m' ⟨h1, h2, h3, hm'⟩ =>
      hQ r m' (kResPost_of_shift (inferType_enabled_shift cs nodes ls e diag 1#32 fuel.toNat)
        h1 h2 h3 hm')
  generalize hRes0 : Spec.inferType cs nodes ls e dOn fuel.toNat = resSpec at hQOn
  have hRes : resSpec = Spec.inferType cs nodes ls e dOn fuel.toNat := hRes0.symm
  dsimp only [Func.wp, lean__infer_type_body]
  refine wp_raii_enter hm fun m0 hm0 => ?_
  fguard_split hf0 hfNe
  · subst hf0
    exact wp_raii_err hQOn hm0 (by rw [hRes]; rfl)
  have ⟨hpos, hsub⟩ := bv64_sub1_toNat hfNe
  have hfn : fuel.toNat = (fuel.toNat - 1) + 1 := by omega
  have hk' : fuel.toNat - 1 < k := by omega
  let d1On : lean__Diagnostics := { dOn with checks := dOn.checks + 1#32 }
  refine wp_diag_inc_checks hm0 fun m1 hm1 => ?_
  fguard_split hscNz hsc0
  · have hsc := (isScalar_true_iff e).mpr hscNz
    fguard_split ht2 hn2
    · exact wp_raii_err hQOn hm1 (by
        rw [hRes, hfn]; unfold inferType
        simp only [hsc, ↓reduceIte, scalarTag, ht2, beq_self_eq_true]; rfl)
    fguard_split ht0 hn0
    · exact wp_raii_err hQOn hm1 (by
        rw [hRes, hfn]; unfold inferType
        simp only [hsc, ↓reduceIte, scalarTag, ht0, beq_self_eq_true,
          show (0#64 == 2#64) = false by decide, Bool.false_eq_true]; rfl)
    fguard_split ht1 hn1
    · have hresF : resSpec = match findLocal ls (scalarPayload e) with
          | none => errRes 4#32 d1On | some ty => okRes ty d1On := by
        rw [hRes, hfn]; unfold inferType; dsimp only
        simp only [hsc, ↓reduceIte, scalarTag, ht1, show (1#64 == 2#64) = false by decide,
          show (1#64 == 0#64) = false by decide, beq_self_eq_true, Bool.false_eq_true]; rfl
      fsteps_straight; rw [wp]; dsimp only [vals, Arg.val]
      refine ⟨fun r m' => (match findLocal ls (scalarPayload e) with
          | some ty => r.1 = true ∧ r.2.1 = ty | none => r.1 = false ∧ r.2.1 = 0#64) ∧ m' = m1,
        X, hLctx _ _ _ X ⟨lctx, ls, EnvAt pEnv env cs nodes ⋆ DiagAt pDiag d1On ⋆ R,
          hLctxWf, by unfold KernelMem at hm1; exact fperm% hm1, fun r hr => ⟨hr, rfl⟩⟩,
        ?_, fun _ _ _ _ h => h⟩
      rintro rF _ ⟨hrF, rfl⟩
      cases hfl : findLocal ls (scalarPayload e) with
      | none =>
        rw [hfl] at hrF; rcases hrF with ⟨hr1, _⟩
        rw [wp]; dsimp only [Arg.val]
        refine ⟨fun h => by rw [hr1] at h; exact absurd h (by decide), fun _ => ?_⟩
        exact wp_raii_err hQOn hm1 (by rw [hresF, hfl]; rfl)
      | some ty =>
        rw [hfl] at hrF; rcases hrF with ⟨hr1, hr2⟩
        rw [wp]; dsimp only [Arg.val]
        refine ⟨fun _ => ?_, fun h => by rw [hr1] at h; exact absurd h (by decide)⟩
        exact wp_raii_ok_eq hQOn hm1 (by rw [hresF, hfl]) hr2
    fguard_split ht3 hn3
    · fsteps_straight
      exact wp_raii_ok_eq hQOn hm1 (by
        rw [hRes, hfn]; unfold inferType
        simp only [hsc, ↓reduceIte, scalarTag, ht3, show (3#64 == 2#64) = false by decide,
          show (3#64 == 0#64) = false by decide, show (3#64 == 1#64) = false by decide,
          beq_self_eq_true, Bool.false_eq_true]; rfl) (mkSort_succ_eq e)
    exact wp_raii_err hQOn hm1 (by
      rw [hRes, hfn]; unfold inferType
      simp only [hsc, ↓reduceIte, scalarTag, beq_iff_eq, hn2, hn0, hn1, hn3]; rfl)
  -- Non-scalar: ExprNode dispatch
  have hsc := (isScalar_false_iff e).mpr hsc0
  rw [wp]; intro ⟨JErr, ⟨⟩⟩ ⟨hJErr, _⟩
  have hBadNode : getNode? nodes e = none → JErr () m1 := fun hgn =>
    hJErr () m1 (wp_raii_err hQOn hm1 (by
      rw [hRes, hfn]; unfold inferType; simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn]; rfl))
  refine wp_isNode_branch (fun hndT => ?_) (fun hnf => ?_)
  · fsteps_straight; refine wp_load (loadVal_env_num_nodes hm1) ?_
    fguard_split hge hlt'
    · fsteps_straight
      exact hBadNode (getNode?_eq_none_of_ge (by unfold nodeIdx; rw [← hEnvWf.2.1]; exact hge))
    have hlt : nodeIdx e < nodes.length := by unfold nodeIdx; rw [← hEnvWf.2.1]; omega
    have hgn := getNode?_eq_some hndT hlt
    fsteps_straight; refine wp_load (loadVal_env_nodes hm1) ?_; fsteps_straight
    refine wp_load (loadVal_node_tag hEnvWf hlt hm1) ?_
    generalize hndEq : nodes[nodeIdx e] = nd at hgn ⊢
    -- Node 0: `CONST` (`4`)
    fguard_split ht4 hn4
    · have htag := bv8_setWidth32_eq (by decide) ht4
      have hResC := (hRes.trans (congrArg (Spec.inferType cs nodes ls e dOn) hfn)).trans
        (inferType_const hsc hgn htag)
      fsteps_straight
      refine wp_load (by rw [hndEq] at *; exact loadVal_node_a0 hEnvWf hlt hm1) ?_
      rw [hndEq]; rw [wp]; dsimp only [vals, Arg.val]
      refine ⟨fun r m' => (match findConst cs nd.a0 with
          | some idx => r.1 = true ∧ r.2.1 = BitVec.ofNat 64 (idx + 1)
          | none => r.1 = false ∧ r.2.1 = 0#64) ∧ m' = m1,
        X, hFind _ _ _ X ⟨env, cs, nodes, LocalCtxAt pLctx lctx ls ⋆ DiagAt pDiag d1On ⋆ R,
          hEnvWf, by unfold KernelMem at hm1; exact fperm% hm1, fun r hr => ⟨hr, rfl⟩⟩,
        ?_, fun _ _ _ _ h => h⟩
      rintro ⟨rF1, rF2, ⟨⟩⟩ mF ⟨hrF, hmeq⟩; rw [hmeq]
      cases hfc : findConst cs nd.a0 with
      | none =>
        rw [hfc] at hrF; rcases hrF with ⟨rfl, rfl⟩
        rw [wp]; dsimp only [Arg.val]
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        exact wp_raii_err hQOn hm1 (by rw [hResC, hfc]; rfl)
      | some ci =>
        rw [hfc] at hrF; rcases hrF with ⟨rfl, rfl⟩
        have hciLt := findConst_lt hfc
        have hcsGet := List.getElem?_eq_getElem hciLt
        have hResCe : resSpec = okRes (substLevelsSpec cs[ci].type_raw 0#64 nd.a1) d1On := by
          rw [hResC, hfc]; dsimp only; rw [hcsGet]
        rw [wp]; dsimp only [Arg.val]
        refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        have hciSub := bv64_ofNat_succ_sub1 hciLt hEnvWf.2.2.1
        fsteps_straight; refine wp_load (loadVal_env_consts hm1) ?_; fsteps_straight
        refine wp_load (by dsimp only; rw [hciSub]; exact loadVal_const_type hEnvWf hciLt hm1) ?_
        generalize hceEq : cs[ci] = ce at hResCe ⊢
        fsteps_straight
        refine wp_load (by rw [hndEq] at *; exact loadVal_node_a1 hEnvWf hlt hm1) ?_
        rw [hndEq]
        rw [wp]; intro ⟨JSub, ⟨⟩⟩ ⟨hJSub, _⟩
        have hRetSub : ∀ v, v = substLevelsSpec ce.type_raw 0#64 nd.a1 → JSub (v, ()) m1 :=
          fun v hv => hJSub (v, ()) m1 (wp_raii_ok_eq hQOn hm1 hResCe hv)
        fguard_split hs1 hns1
        · fguard_split hs2 hns2
          · fguard_split hp1 hnp1
            · fguard_split hp2 hnp2
              · fsteps_straight; exact hRetSub _ (substLevels_sort_param hs1 hs2 hp1 hp2)
              · fsteps_straight
                exact hRetSub _ (substLevels_sort_noparam hs1 hs2 (fun ⟨_, h⟩ => hnp2 h))
            · fsteps_straight
              exact hRetSub _ (substLevels_sort_noparam hs1 hs2 (fun ⟨h, _⟩ => hnp1 h))
          · fsteps_straight; exact hRetSub _ (substLevels_other (fun ⟨_, h⟩ => hns2 h))
        · fsteps_straight; exact hRetSub _ (substLevels_other (fun ⟨h, _⟩ => h hns1))
    -- Node 1: `APP` (`5`)
    fguard_split ht5 hn5
    · have htag := bv8_setWidth32_eq (by decide) ht5
      have hResApp := (hRes.trans (congrArg (Spec.inferType cs nodes ls e dOn) hfn)).trans
        (inferType_app hsc hgn htag)
      fsteps_straight
      refine wp_load (by rw [hndEq] at *; exact loadVal_node_a0 hEnvWf hlt hm1) ?_
      rw [hndEq]; fsteps_straight
      refine wp_try_infer_whnf hInfer hWhnf hQOn hk' hsub hEnvWf hLctxWf hm1 hResApp
        fun rFnTyW m3 d3 hm3 hRes3 => ?_
      rw [wp]; intro ⟨JAppErr, ⟨⟩⟩ ⟨hJAppErr, _⟩
      have hAppErr : getNode? nodes rFnTyW.2.1 = none → JAppErr () m3 := fun hgnPi =>
        hJAppErr () m3 (wp_raii_err hQOn hm3 (by rw [hRes3, hgnPi]; rfl))
      refine wp_isNode_branch (fun hndPi => ?_) (fun hnfPi => ?_)
      · fsteps_straight; refine wp_load (loadVal_env_num_nodes hm3) ?_
        fguard_split hgePi hltPi'
        · fsteps_straight
          exact hAppErr (getNode?_eq_none_of_ge (by unfold nodeIdx; rw [← hEnvWf.2.1]; exact hgePi))
        have hltPi : nodeIdx rFnTyW.2.1 < nodes.length := by
          unfold nodeIdx; rw [← hEnvWf.2.1]; omega
        have hgnPi := getNode?_eq_some hndPi hltPi
        fsteps_straight; refine wp_load (loadVal_env_nodes hm3) ?_; fsteps_straight
        refine wp_load (loadVal_node_tag hEnvWf hltPi hm3) ?_
        generalize hpiEq : nodes[nodeIdx rFnTyW.2.1] = piNd at hgnPi ⊢
        fguard_split hnePi heqPi
        · have hne7 := bv8_setWidth32_ne (c := 7) (by decide) hnePi
          exact wp_raii_err hQOn hm3 (by
            rw [hRes3, hgnPi]; dsimp only
            simp only [bne_iff_ne, ne_eq, hne7, not_false_eq_true, ↓reduceIte]; rfl)
        have h7 := bv8_setWidth32_eq (c := 7) (by decide) heqPi
        have hRes4 : resSpec =
            tryKRes (Spec.inferType cs nodes ls nd.a1 d3 (fuel.toNat - 1)) fun argTy d4 =>
            tryKRes (Spec.isDefEq cs nodes ls argTy piNd.a0 d4 (fuel.toNat - 1)) fun eqOk d5 =>
            if eqOk == 0#64 then errRes 5#32 d5
            else okRes (instantiateBVar0Spec piNd.a1 nd.a1) d5 := by
          rw [hRes3, hgnPi]; dsimp only
          simp only [h7, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        fsteps_straight
        refine wp_load (by rw [hndEq] at *; exact loadVal_node_a1 hEnvWf hlt hm3) ?_
        rw [hndEq]; fsteps_straight
        refine wp_try_infer hInfer hQOn hk' hsub hEnvWf hLctxWf hm3 hRes4
          fun rArgTy m4 d4 hm4 hRes5 => ?_
        fsteps_straight
        refine wp_load (by rw [hpiEq] at *; exact loadVal_node_a0 hEnvWf hltPi hm4) ?_
        rw [hpiEq]; fsteps_straight
        refine wp_try_defEq hDefEq hQOn hk' hsub hEnvWf hLctxWf hm4 hRes5
          fun rEqOk m5 d5 hm5 hRes6 => ?_
        fguard_split heq0 heqNz
        · exact wp_raii_err hQOn hm5 (by rw [hRes6, heq0]; rfl)
        have hRes7 : resSpec = okRes (instantiateBVar0Spec piNd.a1 nd.a1) d5 := by
          rw [hRes6]; simp only [beq_iff_eq, heqNz, ↓reduceIte]
        fsteps_straight
        refine wp_load (by rw [hpiEq] at *; exact loadVal_node_a1 hEnvWf hltPi hm5) ?_
        rw [hpiEq]; fsteps_straight
        refine wp_load (by rw [hndEq] at *; exact loadVal_node_a1 hEnvWf hlt hm5) ?_
        rw [hndEq]
        rw [wp]; intro ⟨JInst, ⟨⟩⟩ ⟨hJInst, _⟩
        fguard_split hb hnb
        · rw [bvar0_raw_eq] at hb; fsteps_straight
          exact hJInst (nd.a1, ()) m5 (wp_raii_ok_eq hQOn hm5 hRes7 (by
            simp only [instantiateBVar0Spec, hb, ↓reduceIte]; rfl))
        · rw [bvar0_raw_eq] at hnb; fsteps_straight
          exact hJInst (piNd.a1, ()) m5 (wp_raii_ok_eq hQOn hm5 hRes7 (by
            simp only [instantiateBVar0Spec, hnb, ↓reduceIte]; rfl))
      · fsteps_straight; exact hAppErr (getNode?_eq_none_of_false hnfPi)
    -- Node 2: `FORALL` (`7`)
    fguard_split ht7 hn7
    · have htag := bv8_setWidth32_eq (by decide) ht7
      have hResF := (hRes.trans (congrArg (Spec.inferType cs nodes ls e dOn) hfn)).trans
        (inferType_forall hsc hgn htag)
      fsteps_straight
      refine wp_load (by rw [hndEq] at *; exact loadVal_node_a0 hEnvWf hlt hm1) ?_
      rw [hndEq]; fsteps_straight
      refine wp_try_infer_whnf hInfer hWhnf hQOn hk' hsub hEnvWf hLctxWf hm1 hResF
        fun rDW m3 d3 hm3 hRes3 => ?_
      refine wp_check_sort_err hQOn hm3 hRes3 fun _ hRes4 => ?_
      fsteps_straight
      refine wp_load (by rw [hndEq] at *; exact loadVal_node_a1 hEnvWf hlt hm3) ?_
      rw [hndEq]; fsteps_straight
      refine wp_try_infer_whnf hInfer hWhnf hQOn hk' hsub hEnvWf hLctxWf hm3 hRes4
        fun rCW m5 d5 hm5 hRes6 => ?_
      refine wp_check_sort_err hQOn hm5 hRes6 fun _ hRes7 => ?_
      fsteps_straight
      rw [wp]; intro ⟨JIm, ⟨⟩⟩ ⟨hJIm, _⟩
      have hRetIm : ∀ lvl : BitVec 64, lvl = levelImax (asLevel rDW.2.1) (asLevel rCW.2.1) →
          JIm (lvl, ()) m5 := fun lvl hlvl =>
        hJIm (lvl, ()) m5 (by
          fsteps_straight
          exact wp_raii_ok_eq hQOn hm5 hRes7 (by rw [hlvl]; exact mkSort_of_raw _))
      fguard_split hv0 hvnz
      · fsteps_straight; exact hRetIm _ (imax_zero_eq hv0)
      fguard_split hu0 hunz
      · fguard_split hv0k hvnzk
        · fsteps_straight
          rw [wp]; intro ⟨JMo, ⟨⟩⟩ ⟨hJMo, _⟩
          have hGoMo : ∀ mo : BitVec 64, mo <<< 8 = levelImax (asLevel rDW.2.1) (asLevel rCW.2.1) →
              JMo (mo, ()) m5 := fun mo hmo =>
            hJMo (mo, ()) m5 (by fsteps_straight; exact hRetIm _ hmo)
          fguard_split hge hlt'
          · fsteps_straight; exact hGoMo _ (imax_nat_le_eq hvnz hu0 hv0k hge)
          · fsteps_straight; exact hGoMo _ (imax_nat_gt_eq hvnz hu0 hv0k (Nat.not_le_of_gt hlt'))
        · fsteps_straight; exact hRetIm _ (imax_nonnat_eq hvnz (fun ⟨_, h⟩ => hvnzk h))
      · fsteps_straight; exact hRetIm _ (imax_nonnat_eq hvnz (fun ⟨h, _⟩ => hunz h))
    -- Node 3: `LAM` (`6`)
    fguard_split ht6 hn6
    · have htag := bv8_setWidth32_eq (by decide) ht6
      have hResL := (hRes.trans (congrArg (Spec.inferType cs nodes ls e dOn) hfn)).trans
        (inferType_lam hsc hgn htag)
      fsteps_straight
      refine wp_load (by rw [hndEq] at *; exact loadVal_node_a0 hEnvWf hlt hm1) ?_
      rw [hndEq]; fsteps_straight
      refine wp_try_infer_whnf hInfer hWhnf hQOn hk' hsub hEnvWf hLctxWf hm1 hResL
        fun rDW m3 d3 hm3 hRes3 => ?_
      refine wp_check_sort_err hQOn hm3 hRes3 fun _ hRes4 => ?_
      fsteps_straight
      refine wp_load (by rw [hndEq] at *; exact loadVal_node_a1 hEnvWf hlt hm3) ?_
      rw [hndEq]; fsteps_straight
      refine wp_try_infer hInfer hQOn hk' hsub hEnvWf hLctxWf hm3 hRes4
        fun rBTy m4 d4 hm4 hRes5 => ?_
      fsteps_straight
      refine wp_load (by rw [hndEq] at *; exact loadVal_node_a2 hEnvWf hlt hm4) ?_
      rw [hndEq]
      rw [wp]; intro ⟨JPiErr, ⟨⟩⟩ ⟨hJPiErr, _⟩
      have hPiErr : getNode? nodes nd.a2 = none → JPiErr () m4 := fun hgnPi =>
        hJPiErr () m4 (wp_raii_err hQOn hm4 (by rw [hRes5, hgnPi]; rfl))
      refine wp_isNode_branch (fun hndPi => ?_) (fun hnfPi => ?_)
      · fsteps_straight; refine wp_load (loadVal_env_num_nodes hm4) ?_
        fguard_split hgePi hltPi'
        · fsteps_straight
          exact hPiErr (getNode?_eq_none_of_ge (by unfold nodeIdx; rw [← hEnvWf.2.1]; exact hgePi))
        have hltPi : nodeIdx nd.a2 < nodes.length := by unfold nodeIdx; rw [← hEnvWf.2.1]; omega
        have hgnPi := getNode?_eq_some hndPi hltPi
        fsteps_straight; refine wp_load (loadVal_env_nodes hm4) ?_; fsteps_straight
        refine wp_load (loadVal_node_tag hEnvWf hltPi hm4) ?_
        generalize hpiEq : nodes[nodeIdx nd.a2] = piNd at hgnPi ⊢
        fguard_split hnePi heqPi
        · have hne7 := bv8_setWidth32_ne (c := 7) (by decide) hnePi
          exact wp_raii_err hQOn hm4 (by
            rw [hRes5, hgnPi]; dsimp only
            simp only [bne_iff_ne, ne_eq, hne7, not_false_eq_true, ↓reduceIte]; rfl)
        have h7 := bv8_setWidth32_eq (c := 7) (by decide) heqPi
        have hRes6 : resSpec =
            tryKRes (Spec.isDefEq cs nodes ls nd.a0 piNd.a0 d4 (fuel.toNat - 1)) fun eqD d5 =>
            if eqD == 0#64 then errRes 5#32 d5
            else
              tryKRes (Spec.isDefEq cs nodes ls rBTy.2.1 piNd.a1 d5 (fuel.toNat - 1)) fun eqC d6 =>
              if eqC == 0#64 then errRes 5#32 d6
              else okRes nd.a2 d6 := by
          rw [hRes5, hgnPi]; dsimp only
          simp only [h7, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        fsteps_straight
        refine wp_load (by rw [hndEq] at *; exact loadVal_node_a0 hEnvWf hlt hm4) ?_
        rw [hndEq]; fsteps_straight
        refine wp_load (by rw [hpiEq] at *; exact loadVal_node_a0 hEnvWf hltPi hm4) ?_
        rw [hpiEq]; fsteps_straight
        refine wp_try_defEq hDefEq hQOn hk' hsub hEnvWf hLctxWf hm4 hRes6
          fun rEqD m5 d5 hm5 hRes7 => ?_
        fguard_split heqD0 heqDNz
        · exact wp_raii_err hQOn hm5 (by rw [hRes7, heqD0]; rfl)
        have hRes8 : resSpec =
            tryKRes (Spec.isDefEq cs nodes ls rBTy.2.1 piNd.a1 d5 (fuel.toNat - 1)) fun eqC d6 =>
            if eqC == 0#64 then errRes 5#32 d6 else okRes nd.a2 d6 := by
          rw [hRes7]; simp only [beq_iff_eq, heqDNz, ↓reduceIte]
        fsteps_straight
        refine wp_load (by rw [hpiEq] at *; exact loadVal_node_a1 hEnvWf hltPi hm5) ?_
        rw [hpiEq]; fsteps_straight
        refine wp_try_defEq hDefEq hQOn hk' hsub hEnvWf hLctxWf hm5 hRes8
          fun rEqC m6 d6 hm6 hRes9 => ?_
        fguard_split heqC0 heqCNz
        · exact wp_raii_err hQOn hm6 (by rw [hRes9, heqC0]; rfl)
        exact wp_raii_ok hQOn hm6 (by rw [hRes9]; simp only [beq_iff_eq, heqCNz, ↓reduceIte]; rfl)
      · fsteps_straight; exact hPiErr (getNode?_eq_none_of_false hnfPi)
    -- Node 4: `LET` (`8`)
    fguard_split ht8 hn8
    · have htag := bv8_setWidth32_eq (by decide) ht8
      have hResLet := (hRes.trans (congrArg (Spec.inferType cs nodes ls e dOn) hfn)).trans
        (inferType_let hsc hgn htag)
      fsteps_straight
      refine wp_load (by rw [hndEq] at *; exact loadVal_node_a0 hEnvWf hlt hm1) ?_
      rw [hndEq]; fsteps_straight
      refine wp_try_infer_whnf hInfer hWhnf hQOn hk' hsub hEnvWf hLctxWf hm1 hResLet
        fun rTW m3 d3 hm3 hRes3 => ?_
      refine wp_check_sort_err hQOn hm3 hRes3 fun _ hRes4 => ?_
      fsteps_straight
      refine wp_load (by rw [hndEq] at *; exact loadVal_node_a1 hEnvWf hlt hm3) ?_
      rw [hndEq]; fsteps_straight
      refine wp_try_infer hInfer hQOn hk' hsub hEnvWf hLctxWf hm3 hRes4
        fun rVTy m4 d4 hm4 hRes5 => ?_
      fsteps_straight
      refine wp_load (by rw [hndEq] at *; exact loadVal_node_a0 hEnvWf hlt hm4) ?_
      rw [hndEq]; fsteps_straight
      refine wp_try_defEq hDefEq hQOn hk' hsub hEnvWf hLctxWf hm4 hRes5
        fun rEqV m5 d5 hm5 hRes6 => ?_
      fguard_split heqV0 heqVNz
      · exact wp_raii_err hQOn hm5 (by rw [hRes6, heqV0]; rfl)
      have hRes7 : resSpec =
          Spec.inferType cs nodes ls (instantiateBVar0Spec nd.a2 nd.a1) d5 (fuel.toNat - 1) := by
        rw [hRes6]; simp only [beq_iff_eq, heqVNz, ↓reduceIte]
      fsteps_straight
      refine wp_load (by rw [hndEq] at *; exact loadVal_node_a2 hEnvWf hlt hm5) ?_
      rw [hndEq]; fsteps_straight
      refine wp_load (by rw [hndEq] at *; exact loadVal_node_a1 hEnvWf hlt hm5) ?_
      rw [hndEq]
      rw [wp]; intro ⟨JInst, ⟨⟩⟩ ⟨hJInst, _⟩
      fguard_split hb hnb
      · rw [bvar0_raw_eq] at hb; fsteps_straight
        exact hJInst (nd.a1, ()) m5 (by
          fsteps_straight
          exact wp_tail_infer hInfer hQOn hk' hsub hEnvWf hLctxWf hm5 (by
            rw [hRes7]; simp only [instantiateBVar0Spec, hb, ↓reduceIte]))
      · rw [bvar0_raw_eq] at hnb; fsteps_straight
        exact hJInst (nd.a2, ()) m5 (by
          fsteps_straight
          exact wp_tail_infer hInfer hQOn hk' hsub hEnvWf hLctxWf hm5 (by
            rw [hRes7]; simp only [instantiateBVar0Spec, hnb, ↓reduceIte]))
    -- Invalid node tag
    have h4f := bv8_setWidth32_ne (c := 4) (by decide) hn4
    have h5f := bv8_setWidth32_ne (c := 5) (by decide) hn5
    have h7f := bv8_setWidth32_ne (c := 7) (by decide) hn7
    have h6f := bv8_setWidth32_ne (c := 6) (by decide) hn6
    have h8f := bv8_setWidth32_ne (c := 8) (by decide) hn8
    exact wp_raii_err hQOn hm1 (by
      rw [hRes, hfn]; unfold inferType
      simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, beq_iff_eq,
        h4f, h5f, h7f, h6f, h8f]; rfl)
  · fsteps_straight; exact hBadNode (getNode?_eq_none_of_false hnf)

end LeanQbe.T.Examples.LeanKernelPrep.Proofs
