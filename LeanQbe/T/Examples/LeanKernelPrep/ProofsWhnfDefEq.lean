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
# FrameCalc WP Step Proofs for Mutually Recursive `whnf` and `is_def_eq` (`ProofsWhnfDefEq`)

Proves polymorphic-`Γ` inductive step theorems `whnf_step_wp` and `is_def_eq_step_wp` over
`lean__whnf_body` and `lean__is_def_eq_body` (`<= std3`, `0` `sorry`, default `200k` heartbeats):
* Uses O(1) pure-kernel field load/store combinators over `KernelMem` (`bytes_slice` /
  `bytes_slice_replace` / `bytes_prefix` / `bytes_prefix_replace`) plus `fsteps_straight` /
  `fguard_split`, completely eliminating `sym => fsteps` and `framecalc` Grind overhead.
* Proves exact functional equivalence to `Spec.whnf` and `Spec.isDefEq`, read-only `EnvAt` /
  `LocalCtxAt` preservation, and exact `ScopedDiagnostics` RAII restoration of `diag.enabled`
  across ALL normal, recursive, and `TRY`-error return paths.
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
    (pDiag : BitVec 64) (origEn : BitVec 32) (R : Mem 64 → Prop) (resOn : KRes) :
    Post [Ty.bool, i64, i32] :=
  fun r m' =>
    r.1 = resOn.1.1 ∧ r.2.1 = resOn.1.2.1 ∧ r.2.2.1 = resOn.1.2.2 ∧
    KernelMem pEnv env cs nodes pLctx lctx ls pDiag { resOn.2 with enabled := origEn } R m'

private theorem raiiPost_to_kResPost {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {R : Mem 64 → Prop} {resOn resOrig : KRes} {origEn : BitVec 32}
    (hsh : KResDiagShift resOn resOrig 1#32 origEn)
    {r : Tup Val [Ty.bool, i64, i32]} {m' : Mem 64}
    (h : RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resOn r m') :
    KResPost pEnv env cs nodes pLctx lctx ls pDiag R resOrig r m' :=
  kResPost_of_shift hsh h.1 h.2.1 h.2.2.1 h.2.2.2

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
    (hEq : okRes v.val d = resSpec) :
    wp Γ Q X (.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
      (.ret (Arg.imm true, v, Arg.imm 0#32, PUnit.unit))) m :=
  wp_raii_store_ret hQ hm (by rw [← hEq]; rfl) (by rw [← hEq]; rfl)
    (by rw [← hEq]; rfl) (by rw [← hEq]; rfl)

private theorem wp_raii_err {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {pEnv pLctx pDiag : BitVec 64} {origEn errCode : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes} {m : Mem 64}
    (hQ : ∀ r m', RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m)
    (hEq : errRes errCode d = resSpec) :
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
    (by rw [← hEq]; rfl) (by rw [← hEq]; rfl) (by rw [← hEq]; rfl) (by rw [← hEq]; rfl)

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

private theorem loadVal_const_tag {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : EnvWf env cs nodes) {ci : Nat} (hlt : ci < cs.length)
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m) :
    loadVal m i8 (env.m_consts + BitVec.ofNat 64 ci * 32#64 + 7#64) =
      some (cs[ci]'hlt).m_tag := by
  obtain ⟨_, hmCe⟩ := kernelMem_focus_const hwf hlt hm
  exact load_field_of_bytes hmCe (k := 1) (off := 7) rfl (by decide)
    (by rw [lean__ConstEntry.toBytes_length]; decide)
    (by rw [lean__ConstEntry.toBytes_length]; decide) (cs[ci]'hlt).slice_m_tag

private theorem loadVal_const_val {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : EnvWf env cs nodes) {ci : Nat} (hlt : ci < cs.length)
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m) :
    loadVal m i64 (env.m_consts + BitVec.ofNat 64 ci * 32#64 + 24#64) =
      some (cs[ci]'hlt).val_raw := by
  obtain ⟨_, hmCe⟩ := kernelMem_focus_const hwf hlt hm
  exact load_field_of_bytes hmCe (k := 8) (off := 24) rfl (by decide)
    (by rw [lean__ConstEntry.toBytes_length]; decide)
    (by rw [lean__ConstEntry.toBytes_length]; decide) (cs[ci]'hlt).slice_val_raw

/-! ## Pure BitVec & Control-Flow Helpers -/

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

private theorem bv8_setWidth32_inj {a b : BitVec 8}
    (h : BitVec.setWidth 32 a = BitVec.setWidth 32 b) : a = b := by
  have ha := a.isLt; have hb := b.isLt
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  exact BitVec.eq_of_toNat_eq h1

private theorem fuel_succ_of_ne_zero {fuel : BitVec 64} (hne : fuel ≠ 0#64) :
    ∃ f' : Nat, fuel.toNat = f' + 1 ∧ (fuel - 1#64).toNat = f' := by
  obtain ⟨hpos, hsub⟩ := bv64_sub1_toNat hne
  exact ⟨fuel.toNat - 1, by omega, hsub⟩

private theorem ci_sub_one_eq {x : BitVec 64} {ci len : Nat}
    (hx : x = BitVec.ofNat 64 (ci + 1)) (hlt : ci < len) (hfit : 32 * len < 2 ^ 64) :
    x - 1 = BitVec.ofNat 64 ci := by
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  rw [hx]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h1]; omega))]
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem tryKRes_false {r : KRes} {k : BitVec 64 → lean__Diagnostics → KRes}
    (hf : r.1.1 = false) : tryKRes r k = propErr r.1.2.2 r.2 := by simp [tryKRes, hf]

private theorem tryKRes_true {r : KRes} {k : BitVec 64 → lean__Diagnostics → KRes}
    (ht : r.1.1 = true) : tryKRes r k = k r.1.2.1 r.2 := by simp [tryKRes, ht]

private theorem sortZero_raw_eq :
    ((1#64 ||| 3#64 <<< 1) ||| (0#64 &&& 16777215#64) <<< 4) = sortZero := by decide

private theorem bvar0_raw_eq :
    ((1#64 ||| 0#64 <<< 1) ||| (0#64 &&& 268435455#64) <<< 4) = 1#64 := by decide

private theorem substLevels_eq_param {val lvl : BitVec 64}
    (h1 : (val &&& 1#64) ≠ 0#64) (h2 : ((val >>> 1) &&& 7#64) = 3#64)
    (h3 : (((val >>> 4) &&& 16777215#64) &&& 15#64) = 1#64)
    (h4 : ((((val >>> 4) &&& 16777215#64) >>> 4) &&& 15#64) = (0#64 &&& 15#64)) :
    (1#64 ||| 3#64 <<< 1) |||
      ((((lvl &&& 255#64) |||
        ((((lvl >>> 8) &&& 65535#64) +
          ((((val >>> 4) &&& 16777215#64) >>> 8) &&& 65535#64)) &&& 65535#64) <<< 8) &&&
        16777215#64) <<< 4) =
      substLevelsSpec val 0#64 lvl := by
  have h7 : (1#64 ||| 3#64 <<< 1 : BitVec 64) = 7#64 := by decide
  unfold substLevelsSpec levelSubst mkSort
  simp only [h1, h2, h3, h4, ne_eq, not_false_eq_true, and_self, ↓reduceIte, h7]

private theorem substLevels_eq_sort_noparam {val lvl : BitVec 64}
    (h1 : (val &&& 1#64) ≠ 0#64) (h2 : ((val >>> 1) &&& 7#64) = 3#64)
    (hnp : ¬ ((((val >>> 4) &&& 16777215#64) &&& 15#64) = 1#64 ∧
      ((((val >>> 4) &&& 16777215#64) >>> 4) &&& 15#64) = (0#64 &&& 15#64))) :
    (1#64 ||| 3#64 <<< 1) |||
      ((((val >>> 4) &&& 16777215#64) &&& 16777215#64) <<< 4) =
      substLevelsSpec val 0#64 lvl := by
  have h7 : (1#64 ||| 3#64 <<< 1 : BitVec 64) = 7#64 := by decide
  unfold substLevelsSpec levelSubst mkSort
  simp only [h1, h2, hnp, ne_eq, not_false_eq_true, and_self, ↓reduceIte, h7]

private theorem substLevels_eq_other {val lvl : BitVec 64}
    (h : ¬ ((val &&& 1#64) ≠ 0#64 ∧ ((val >>> 1) &&& 7#64) = 3#64)) :
    val = substLevelsSpec val 0#64 lvl := by
  unfold substLevelsSpec; simp only [h, ↓reduceIte]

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

private theorem wp_env_find_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pEnv pLctx pDiag key : BitVec 64} {k : Tup Val [Ty.bool, i64] → Expr Val Cont rs}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : EnvWf env cs nodes)
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m)
    (hFind : ∀ xs m Q X, EnvFindSpec xs m Q X →
      Γ "lean__Environment__find" [i64, i64] [Ty.bool, i64] xs m Q X)
    (hk : ∀ r : Tup Val [Ty.bool, i64],
      (match findConst cs key with
       | some idx => r.1 = true ∧ r.2.1 = BitVec.ofNat 64 (idx + 1)
       | none => r.1 = false ∧ r.2.1 = 0#64) →
      wp Γ Q X (k r) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) "lean__Environment__find"
      (Arg.var (t := i64) pEnv, Arg.var (t := i64) key, PUnit.unit) k) m := by
  rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
  refine ⟨fun r m' => (match findConst cs key with
      | some idx => r.1 = true ∧ r.2.1 = BitVec.ofNat 64 (idx + 1)
      | none => r.1 = false ∧ r.2.1 = 0#64) ∧ m' = m,
    X, hFind (pEnv, key, ()) m _ X
      ⟨env, cs, nodes, LocalCtxAt pLctx lctx ls ⋆ DiagAt pDiag d ⋆ R, hwf,
       by unfold KernelMem at hm; exact fperm% hm, fun r hr => ⟨hr, rfl⟩⟩,
    fun r m' ⟨hr, hm'⟩ => hm' ▸ hk r hr, fun _ _ _ _ h => h⟩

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
    (hQ : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hk' : k' < k) (hf' : fuel'.toNat = k')
    (hEnvWf : EnvWf env cs nodes) (hLctxWf : LocalCtxWf lctx ls)
    (hmCur : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dCur R mCur)
    (hRes : tryKRes (Spec.inferType cs nodes ls arg dCur k') contSpec = resSpec)
    (hOk : ∀ (r : Tup Val [Ty.bool, i64, i32]) (m1 : Mem 64) (d1 : lean__Diagnostics),
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag d1 R m1 →
      contSpec r.2.1 d1 = resSpec → wp Γ Q X (okCont r) m1) :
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
      have hEq : propErr r.2.2.1 (Spec.inferType cs nodes ls arg dCur k').2 = resSpec := by
        rw [← hRes, tryKRes_false (by rw [← hr1, hok]), hr3]
      exact wp_raii_store_ret hQ hm1 (by rw [← hEq]; rfl) (by rw [← hEq]; rfl)
        (by rw [← hEq]; rfl) (by rw [← hEq]; rfl)
    | true =>
      rw [wp]; dsimp only [Arg.val]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      exact hOk r m1 _ hm1 (by rw [← hRes, tryKRes_true (by rw [← hr1, hok]), hr2])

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
    (hQ : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hk' : k' < k) (hf' : fuel'.toNat = k')
    (hEnvWf : EnvWf env cs nodes) (hLctxWf : LocalCtxWf lctx ls)
    (hmCur : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dCur R mCur)
    (hRes : tryKRes (Spec.whnf cs nodes ls arg dCur k') contSpec = resSpec)
    (hOk : ∀ (r : Tup Val [Ty.bool, i64, i32]) (m1 : Mem 64) (d1 : lean__Diagnostics),
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag d1 R m1 →
      contSpec r.2.1 d1 = resSpec → wp Γ Q X (okCont r) m1) :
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
      have hEq : propErr r.2.2.1 (Spec.whnf cs nodes ls arg dCur k').2 = resSpec := by
        rw [← hRes, tryKRes_false (by rw [← hr1, hok]), hr3]
      exact wp_raii_store_ret hQ hm1 (by rw [← hEq]; rfl) (by rw [← hEq]; rfl)
        (by rw [← hEq]; rfl) (by rw [← hEq]; rfl)
    | true =>
      rw [wp]; dsimp only [Arg.val]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      exact hOk r m1 _ hm1 (by rw [← hRes, tryKRes_true (by rw [← hr1, hok]), hr2])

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
    (hQ : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hk' : k' < k) (hf' : fuel'.toNat = k')
    (hEnvWf : EnvWf env cs nodes) (hLctxWf : LocalCtxWf lctx ls)
    (hmCur : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dCur R mCur)
    (hRes : tryKRes (Spec.isDefEq cs nodes ls argA argB dCur k') contSpec = resSpec)
    (hOk : ∀ (r : Tup Val [Ty.bool, i64, i32]) (m1 : Mem 64) (d1 : lean__Diagnostics),
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag d1 R m1 →
      contSpec r.2.1 d1 = resSpec → wp Γ Q X (okCont r) m1) :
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
      have hEq : propErr r.2.2.1 (Spec.isDefEq cs nodes ls argA argB dCur k').2 = resSpec := by
        rw [← hRes, tryKRes_false (by rw [← hr1, hok]), hr3]
      exact wp_raii_store_ret hQ hm1 (by rw [← hEq]; rfl) (by rw [← hEq]; rfl)
        (by rw [← hEq]; rfl) (by rw [← hEq]; rfl)
    | true =>
      rw [wp]; dsimp only [Arg.val]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      exact hOk r m1 _ hm1 (by rw [← hRes, tryKRes_true (by rw [← hr1, hok]), hr2])

private theorem wp_tail_whnf {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {k k' : Nat} {pEnv pLctx arg fuel' pDiag : BitVec 64} {origEn : BitVec 32}
    {hint : InlineHint} {mCur : Mem 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {dCur : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes}
    (hWhnf : ∀ k' < k, ∀ xs m Q X, WhnfSpec k' xs m Q X →
      Γ "lean__whnf" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hQ : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hk' : k' < k) (hf' : fuel'.toNat = k')
    (hEnvWf : EnvWf env cs nodes) (hLctxWf : LocalCtxWf lctx ls)
    (hmCur : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dCur R mCur)
    (hRes : Spec.whnf cs nodes ls arg dCur k' = resSpec) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [Ty.bool, i64, i32]) "lean__whnf"
        (Arg.var pEnv, Arg.var pLctx, Arg.var arg, Arg.var fuel', Arg.var pDiag, PUnit.unit)
        (fun r => Expr.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
          (Expr.ret (Arg.var r.1, Arg.var r.2.1, Arg.var r.2.2.1, PUnit.unit)))
        hint) mCur := by
  rw [wp]; dsimp only [vals, Arg.val]
  refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R resSpec, X, ?_, ?_, fun _ _ _ _ h => h⟩
  · apply hWhnf k' hk'
    refine ⟨by omega, env, cs, nodes, lctx, ls, dCur, R, hEnvWf, hLctxWf, hmCur, ?_⟩
    rw [hf', hRes]; exact fun r m' h => h
  · intro r m1 ⟨hr1, hr2, hr3, hm1⟩
    exact wp_raii_store_ret hQ hm1 hr1 hr2 hr3 rfl

private theorem wp_tail_defEq {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {k k' : Nat} {pEnv pLctx argA argB fuel' pDiag : BitVec 64} {origEn : BitVec 32}
    {hint : InlineHint} {mCur : Mem 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {dCur : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes}
    (hDefEq : ∀ k' < k, ∀ xs m Q X, IsDefEqSpec k' xs m Q X →
      Γ "lean__is_def_eq" [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hQ : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hk' : k' < k) (hf' : fuel'.toNat = k')
    (hEnvWf : EnvWf env cs nodes) (hLctxWf : LocalCtxWf lctx ls)
    (hmCur : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dCur R mCur)
    (hRes : Spec.isDefEq cs nodes ls argA argB dCur k' = resSpec) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [Ty.bool, i64, i32])
        "lean__is_def_eq"
        (Arg.var pEnv, Arg.var pLctx, Arg.var argA, Arg.var argB,
          Arg.var fuel', Arg.var pDiag, PUnit.unit)
        (fun r => Expr.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
          (Expr.ret (Arg.var r.1, Arg.var r.2.1, Arg.var r.2.2.1, PUnit.unit)))
        hint) mCur := by
  rw [wp]; dsimp only [vals, Arg.val]
  refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R resSpec, X, ?_, ?_, fun _ _ _ _ h => h⟩
  · apply hDefEq k' hk'
    refine ⟨by omega, env, cs, nodes, lctx, ls, dCur, R, hEnvWf, hLctxWf, hmCur, ?_⟩
    rw [hf', hRes]; exact fun r m' h => h
  · intro r m1 ⟨hr1, hr2, hr3, hm1⟩
    exact wp_raii_store_ret hQ hm1 hr1 hr2 hr3 rfl

/-! ## Step Lemma 1: `whnf_step_wp` -/

/-- Polymorphic-`Γ` inductive WP step lemma for `lean__whnf` at fuel budget `k`. -/
public theorem whnf_step_wp (Γ : Env) (k : Nat)
    (hFind : ∀ xs m Q X, EnvFindSpec xs m Q X →
      Γ "lean__Environment__find" [i64, i64] [Ty.bool, i64] xs m Q X)
    (hWhnf : ∀ k' < k, ∀ xs m Q X, WhnfSpec k' xs m Q X →
      Γ "lean__whnf" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hDefEq : ∀ k' < k, ∀ xs m Q X, IsDefEqSpec k' xs m Q X →
      Γ "lean__is_def_eq" [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hInfer : ∀ k' < k, ∀ xs m Q X, InferTypeSpec k' xs m Q X →
      Γ "lean__infer_type" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X) :
    ∀ xs m Q X, WhnfSpec k xs m Q X → Func.wp Γ lean__whnf_body xs m Q X := by
  rintro ⟨pEnv, pLctx, e, fuel, pDiag, ⟨⟩⟩ m Q X
    ⟨hfuel, env, cs, nodes, lctx, ls, diag, R, hEnvWf, hLctxWf, hm, hQ0⟩
  let dOn : lean__Diagnostics := { diag with enabled := 1#32 }
  have hQ : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag diag.enabled R
        (whnf cs nodes ls e dOn fuel.toNat) r m' → Q r m' :=
    fun r m' h => hQ0 r m'
      (raiiPost_to_kResPost (whnf_enabled_shift cs nodes ls e diag 1#32 fuel.toNat) h)
  generalize hRes : whnf cs nodes ls e dOn fuel.toNat = resSpec at hQ
  dsimp only [Func.wp, lean__whnf_body]
  refine wp_raii_enter hm fun m0 hm0 => ?_
  fguard_split hf0 hfNe
  · subst hf0
    exact wp_raii_err hQ hm0 (by rw [← hRes, show (0#64 : BitVec 64).toNat = 0 from rfl]; rfl)
  obtain ⟨f', hf', hfSub⟩ := fuel_succ_of_ne_zero hfNe
  have hfk' : f' < k := by omega
  let d1 : lean__Diagnostics := { dOn with checks := diag.checks + 1#32 }
  refine wp_diag_inc_checks hm0 fun m1 hm1 => ?_
  fguard_split hscNz hsc0
  · have hsc : isScalar e = true := (isScalar_true_iff e).mpr hscNz
    fguard_split hmvar hnmvar
    · exact wp_raii_err hQ hm1 (by
        rw [← hRes, hf']; unfold whnf
        simp only [hsc, ↓reduceIte, scalarTag, hmvar, beq_self_eq_true]; rfl)
    · exact wp_raii_ok hQ hm1 (by
        rw [← hRes, hf']; unfold whnf
        simp only [hsc, ↓reduceIte, scalarTag, beq_false_of_ne hnmvar, Bool.false_eq_true]; rfl)
  have hsc : isScalar e = false := (isScalar_false_iff e).mpr hsc0
  rw [wp]; intro ⟨JErr, ⟨⟩⟩ ⟨hJErr, _⟩
  have hBadNode : getNode? nodes e = none → JErr () m1 := fun hgn =>
    hJErr () m1 (wp_raii_err hQ hm1 (by
      rw [← hRes, hf']; unfold whnf; simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn]; rfl))
  refine wp_isNode_branch (fun hndB => ?_) (fun hnf => ?_)
  · fsteps_straight
    refine wp_load (loadVal_env_num_nodes hm1) ?_
    fguard_split hge hlt'
    · fsteps_straight
      exact hBadNode (getNode?_eq_none_of_ge (by unfold nodeIdx; rw [← hEnvWf.2.1]; exact hge))
    have hlt : nodeIdx e < nodes.length := by unfold nodeIdx; rw [← hEnvWf.2.1]; omega
    have hgn := getNode?_eq_some hndB hlt
    rw [hf'] at hRes; unfold whnf at hRes
    simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn] at hRes
    fsteps_straight; refine wp_load (loadVal_env_nodes hm1) ?_; fsteps_straight
    refine wp_load (loadVal_node_tag hEnvWf hlt hm1) ?_
    generalize hndEq : nodes[nodeIdx e] = nd at hRes ⊢
    -- Case 4.1: `CONST` (`4`)
    fguard_split ht4 hn4
    · have htag : nd.m_tag = 4#8 := bv8_setWidth32_eq (by decide) ht4
      simp only [htag, beq_self_eq_true, ↓reduceIte] at hRes
      fsteps_straight
      refine wp_load (by rw [hndEq] at *; exact loadVal_node_a0 hEnvWf hlt hm1) ?_
      rw [hndEq]
      refine wp_env_find_call hEnvWf hm1 hFind fun rFind hrFind => ?_
      cases hfc : findConst cs nd.a0 with
      | none =>
        rw [hfc] at hrFind hRes; rcases hrFind with ⟨hf1, _⟩; dsimp only at hRes
        rw [wp]; dsimp only [Arg.val]
        refine ⟨fun h => by rw [hf1] at h; exact absurd h (by decide), fun _ => ?_⟩
        exact wp_raii_err hQ hm1 hRes
      | some ci =>
        rw [hfc] at hrFind hRes; rcases hrFind with ⟨hf1, hf2⟩
        have hciLt : ci < cs.length := findConst_lt hfc
        have hcsGet : cs[ci]? = some cs[ci] := List.getElem?_eq_getElem hciLt
        simp only [hcsGet] at hRes
        rw [wp]; dsimp only [Arg.val]
        refine ⟨fun _ => ?_, fun h => by rw [hf1] at h; exact absurd h (by decide)⟩
        have hciSub := ci_sub_one_eq hf2 hciLt hEnvWf.2.2.1
        fsteps_straight; refine wp_load (loadVal_env_consts hm1) ?_; fsteps_straight
        rw [wp]; intro ⟨JOkC, ⟨⟩⟩ ⟨hJOkC, _⟩
        have hRetOkC : okRes e d1 = resSpec → JOkC () m1 :=
          fun h => hJOkC () m1 (wp_raii_ok hQ hm1 h)
        fsteps_straight
        refine wp_load (by dsimp only; rw [hciSub]; exact loadVal_const_tag hEnvWf hciLt hm1) ?_
        generalize hceEq : cs[ci] = ce at hRes ⊢
        fguard_split hc1 hnc1
        · have hdef : ce.m_tag = 1#8 := bv8_setWidth32_eq (by decide) hc1
          have hcv : loadVal m1 i64 (env.m_consts + (rFind.2.1 - 1) * 32 + 24) = some ce.val_raw :=
            by rw [hciSub, ← hceEq]; exact loadVal_const_val hEnvWf hciLt hm1
          fsteps_straight; refine wp_load hcv ?_
          fguard_split hvnz hv0
          · have hcond : (ce.m_tag == 1#8 && ce.val_raw != 0#64) = true := by simp [hdef, hvnz]
            simp only [hcond, ↓reduceIte] at hRes
            fsteps_straight; refine wp_load hcv ?_
            fsteps_straight
            refine wp_load (by rw [hndEq] at *; exact loadVal_node_a1 hEnvWf hlt hm1) ?_
            rw [hndEq]
            rw [wp]; intro ⟨JSub, ⟨⟩⟩ ⟨hJSub, _⟩
            have hGoTail : ∀ body, body = substLevelsSpec ce.val_raw 0#64 nd.a1 →
                JSub (body, ()) m1 := fun body hsub => by
              refine hJSub (body, ()) m1 ?_; fsteps_straight
              exact wp_tail_whnf hWhnf hQ hfk' hfSub hEnvWf hLctxWf hm1 (by rwa [hsub])
            fguard_split hs1 hns1
            · fguard_split hs2 hns2
              · fguard_split hp1 hnp1
                · fguard_split hp2 hnp2
                  · fsteps_straight; exact hGoTail _ (substLevels_eq_param hs1 hs2 hp1 hp2)
                  · fsteps_straight
                    exact hGoTail _ (substLevels_eq_sort_noparam hs1 hs2 (fun ⟨_, h⟩ => hnp2 h))
                · fsteps_straight
                  exact hGoTail _ (substLevels_eq_sort_noparam hs1 hs2 (fun ⟨h, _⟩ => hnp1 h))
              · fsteps_straight; exact hGoTail _ (substLevels_eq_other (fun ⟨_, h⟩ => hns2 h))
            · fsteps_straight; exact hGoTail _ (substLevels_eq_other (fun ⟨h, _⟩ => h hns1))
          · simp only [show (ce.m_tag == 1#8 && ce.val_raw != 0#64) = false by simp [hv0],
              Bool.false_eq_true, ↓reduceIte] at hRes
            fsteps_straight; exact hRetOkC hRes
        · have hndef : ce.m_tag ≠ 1#8 := bv8_setWidth32_ne (by decide) hnc1
          simp only [show (ce.m_tag == 1#8 && ce.val_raw != 0#64) = false by simp [hndef],
            Bool.false_eq_true, ↓reduceIte] at hRes
          fsteps_straight; exact hRetOkC hRes
    -- Case 4.2: `LET` (`8`)
    fguard_split ht8 hn8
    · have htag : nd.m_tag = 8#8 := bv8_setWidth32_eq (by decide) ht8
      simp only [htag, beq_self_eq_true, ↓reduceIte,
        show (8#8 == 4#8) = false by decide, Bool.false_eq_true] at hRes
      fsteps_straight
      refine wp_load (by rw [hndEq] at *; exact loadVal_node_a1 hEnvWf hlt hm1) ?_
      rw [hndEq]; fsteps_straight
      refine wp_try_infer hInfer hQ hfk' hfSub hEnvWf hLctxWf hm1 hRes
        fun r1 m2 d2 hm2 hRes2 => ?_
      fsteps_straight
      refine wp_load (by rw [hndEq] at *; exact loadVal_node_a0 hEnvWf hlt hm2) ?_
      rw [hndEq]; fsteps_straight
      refine wp_try_defEq hDefEq hQ hfk' hfSub hEnvWf hLctxWf hm2 hRes2
        fun r2 m3 d3 hm3 hRes3 => ?_
      fguard_split heq0 heqNz
      · simp only [heq0, beq_self_eq_true, ↓reduceIte] at hRes3
        exact wp_raii_err hQ hm3 hRes3
      · simp only [beq_false_of_ne heqNz, Bool.false_eq_true, ↓reduceIte] at hRes3
        fsteps_straight
        refine wp_load (by rw [hndEq] at *; exact loadVal_node_a2 hEnvWf hlt hm3) ?_
        rw [hndEq]; fsteps_straight
        refine wp_load (by rw [hndEq] at *; exact loadVal_node_a1 hEnvWf hlt hm3) ?_
        rw [hndEq]
        rw [wp]; intro ⟨JInst, ⟨⟩⟩ ⟨hJInst, _⟩
        have hGoTail : ∀ red, red = instantiateBVar0Spec nd.a2 nd.a1 → JInst (red, ()) m3 := by
          intro red hred; refine hJInst (red, ()) m3 ?_; fsteps_straight
          exact wp_tail_whnf hWhnf hQ hfk' hfSub hEnvWf hLctxWf hm3 (by rwa [hred])
        fguard_split hb hnb
        · rw [bvar0_raw_eq] at hb; fsteps_straight
          exact hGoTail _ (by simp [instantiateBVar0Spec, hb])
        · rw [bvar0_raw_eq] at hnb; fsteps_straight
          exact hGoTail _ (by simp [instantiateBVar0Spec, hnb])
    -- Case 4.3: `APP` (`5`)
    fguard_split ht5 hn5
    · have htag : nd.m_tag = 5#8 := bv8_setWidth32_eq (by decide) ht5
      simp only [htag, beq_self_eq_true, ↓reduceIte,
        show (5#8 == 4#8) = false by decide,
        show (5#8 == 8#8) = false by decide, Bool.false_eq_true] at hRes
      fsteps_straight
      refine wp_load (by rw [hndEq] at *; exact loadVal_node_a0 hEnvWf hlt hm1) ?_
      rw [hndEq]; fsteps_straight
      refine wp_try_whnf hWhnf hQ hfk' hfSub hEnvWf hLctxWf hm1 hRes
        fun r1 m2 d2 hm2 hRes2 => ?_
      rw [wp]; intro ⟨JOk, ⟨⟩⟩ ⟨hJOk, _⟩
      have hRetOk : okRes e d2 = resSpec → JOk () m2 := fun hOk =>
        hJOk () m2 (wp_raii_ok hQ hm2 hOk)
      refine wp_isNode_branch (fun hfnNdB => ?_) (fun hnf => ?_)
      · fsteps_straight
        refine wp_load (loadVal_env_num_nodes hm2) ?_
        fguard_split hfnLt' hfnGe
        · have hfnLt : nodeIdx r1.2.1 < nodes.length := by
            unfold nodeIdx; rw [← hEnvWf.2.1]; exact hfnLt'
          have hfnGn := getNode?_eq_some hfnNdB hfnLt
          simp only [hfnGn] at hRes2
          fsteps_straight; refine wp_load (loadVal_env_nodes hm2) ?_; fsteps_straight
          refine wp_load (loadVal_node_tag hEnvWf hfnLt hm2) ?_
          generalize hfnEq : nodes[nodeIdx r1.2.1] = fnNd at hRes2 ⊢
          fguard_split hlam hnlam
          · have h6 : fnNd.m_tag = 6#8 := bv8_setWidth32_eq (by decide) hlam
            simp only [h6, beq_self_eq_true, ↓reduceIte] at hRes2
            fsteps_straight
            refine wp_load (by rw [hfnEq] at *; exact loadVal_node_a1 hEnvWf hfnLt hm2) ?_
            rw [hfnEq]; fsteps_straight
            refine wp_load (by rw [hndEq] at *; exact loadVal_node_a1 hEnvWf hlt hm2) ?_
            rw [hndEq]
            rw [wp]; intro ⟨JInst, ⟨⟩⟩ ⟨hJInst, _⟩
            have hGoTail : ∀ red, red = instantiateBVar0Spec fnNd.a1 nd.a1 →
                JInst (red, ()) m2 := by
              intro red hred; refine hJInst (red, ()) m2 ?_; fsteps_straight
              exact wp_tail_whnf hWhnf hQ hfk' hfSub hEnvWf hLctxWf hm2 (by rwa [hred])
            fguard_split hb hnb
            · rw [bvar0_raw_eq] at hb; fsteps_straight
              exact hGoTail _ (by simp [instantiateBVar0Spec, hb])
            · rw [bvar0_raw_eq] at hnb; fsteps_straight
              exact hGoTail _ (by simp [instantiateBVar0Spec, hnb])
          · have hbf := beq_false_of_ne (bv8_setWidth32_ne (c := 6) (by decide) hnlam)
            simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hRes2
            fsteps_straight; exact hRetOk hRes2
        · have hge : nodes.length ≤ nodeIdx r1.2.1 := by unfold nodeIdx; rw [← hEnvWf.2.1]; omega
          simp only [getNode?_eq_none_of_ge hge] at hRes2
          fsteps_straight; exact hRetOk hRes2
      · fsteps_straight; simp only [getNode?_eq_none_of_false hnf] at hRes2; exact hRetOk hRes2
    -- Cases 4.4 / 4.5 / invalid: `LAM` (`6`) || `FORALL` (`7`)
    rw [wp]; intro ⟨JLamForall, ⟨⟩⟩ ⟨hJLF, _⟩
    have hRetOkLF : (nd.m_tag = 6#8 ∨ nd.m_tag = 7#8) → JLamForall () m1 := by
      rintro (h6 | h7)
      · refine hJLF () m1 (wp_raii_ok hQ hm1 ?_)
        simp only [h6, show (6#8 == 4#8) = false by decide,
          show (6#8 == 8#8) = false by decide, show (6#8 == 5#8) = false by decide,
          show (6#8 == 6#8 || 6#8 == 7#8) = true by decide,
          Bool.false_eq_true, ↓reduceIte] at hRes; exact hRes
      · refine hJLF () m1 (wp_raii_ok hQ hm1 ?_)
        simp only [h7, show (7#8 == 4#8) = false by decide,
          show (7#8 == 8#8) = false by decide, show (7#8 == 5#8) = false by decide,
          show (7#8 == 6#8 || 7#8 == 7#8) = true by decide,
          Bool.false_eq_true, ↓reduceIte] at hRes; exact hRes
    fguard_split ht6 hn6
    · fsteps_straight; exact hRetOkLF (Or.inl (bv8_setWidth32_eq (by decide) ht6))
    fguard_split ht7 hn7
    · fsteps_straight; exact hRetOkLF (Or.inr (bv8_setWidth32_eq (by decide) ht7))
    have h4f := beq_false_of_ne (bv8_setWidth32_ne (c := 4) (by decide) hn4)
    have h8f := beq_false_of_ne (bv8_setWidth32_ne (c := 8) (by decide) hn8)
    have h5f := beq_false_of_ne (bv8_setWidth32_ne (c := 5) (by decide) hn5)
    have h6f := beq_false_of_ne (bv8_setWidth32_ne (c := 6) (by decide) hn6)
    have h7f := beq_false_of_ne (bv8_setWidth32_ne (c := 7) (by decide) hn7)
    simp only [h4f, h8f, h5f, h6f, h7f, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hRes
    exact wp_raii_err hQ hm1 hRes
  · fsteps_straight; exact hBadNode (getNode?_eq_none_of_false hnf)

/-! ## Step Lemma 2: `is_def_eq_step_wp` -/

/-- Polymorphic-`Γ` inductive WP step lemma for `lean__is_def_eq` at fuel budget `k`. -/
public theorem is_def_eq_step_wp (Γ : Env) (k : Nat)
    (hWhnf : ∀ k' < k, ∀ xs m Q X, WhnfSpec k' xs m Q X →
      Γ "lean__whnf" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hDefEq : ∀ k' < k, ∀ xs m Q X, IsDefEqSpec k' xs m Q X →
      Γ "lean__is_def_eq" [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hInfer : ∀ k' < k, ∀ xs m Q X, InferTypeSpec k' xs m Q X →
      Γ "lean__infer_type" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X) :
    ∀ xs m Q X, IsDefEqSpec k xs m Q X → Func.wp Γ lean__is_def_eq_body xs m Q X := by
  rintro ⟨pEnv, pLctx, a, b, fuel, pDiag, ⟨⟩⟩ m Q X
    ⟨hfuel, env, cs, nodes, lctx, ls, diag, R, hEnvWf, hLctxWf, hm, hQ0⟩
  let dOn : lean__Diagnostics := { diag with enabled := 1#32 }
  have hQ : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag diag.enabled R
        (isDefEq cs nodes ls a b dOn fuel.toNat) r m' → Q r m' :=
    fun r m' h => hQ0 r m'
      (raiiPost_to_kResPost (isDefEq_enabled_shift cs nodes ls a b diag 1#32 fuel.toNat) h)
  generalize hRes : isDefEq cs nodes ls a b dOn fuel.toNat = resSpec at hQ
  dsimp only [Func.wp, lean__is_def_eq_body]
  refine wp_raii_enter hm fun m0 hm0 => ?_
  fguard_split hf0 hfNe
  · subst hf0
    exact wp_raii_err hQ hm0 (by rw [← hRes, show (0#64 : BitVec 64).toNat = 0 from rfl]; rfl)
  obtain ⟨f', hf', hfSub⟩ := fuel_succ_of_ne_zero hfNe
  have hfk' : f' < k := by omega
  let d1 : lean__Diagnostics := { dOn with checks := diag.checks + 1#32 }
  refine wp_diag_inc_checks hm0 fun m1 hm1 => ?_
  fguard_split hab hnab
  · exact wp_raii_ok hQ hm1 (by
      rw [← hRes, hf']; unfold isDefEq; simp only [hab, beq_self_eq_true, ↓reduceIte]; rfl)
  rw [hf'] at hRes; unfold isDefEq at hRes
  simp only [beq_false_of_ne hnab, Bool.false_eq_true, ↓reduceIte] at hRes
  fsteps_straight
  refine wp_try_whnf hWhnf hQ hfk' hfSub hEnvWf hLctxWf hm1 hRes
    fun r1 m2 d2 hm2 hRes2 => ?_
  fsteps_straight
  refine wp_try_whnf hWhnf hQ hfk' hfSub hEnvWf hLctxWf hm2 hRes2
    fun r2 m3 d3 hm3 hRes3 => ?_
  fguard_split hwab hnwab
  · simp only [hwab, beq_self_eq_true, ↓reduceIte] at hRes3
    exact wp_raii_ok hQ hm3 hRes3
  simp only [beq_false_of_ne hnwab, Bool.false_eq_true, ↓reduceIte] at hRes3
  rw [wp]; intro ⟨JPI, ⟨⟩⟩ ⟨hJPI, _⟩
  have hRunPI : ∀ (dJ : lean__Diagnostics) (mJ : Mem 64),
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag dJ R mJ →
      proofIrrelStep
        (fun x dx => inferType cs nodes ls x dx f')
        (fun x dx => whnf cs nodes ls x dx f')
        (fun x y dx => isDefEq cs nodes ls x y dx f')
        r1.2.1 r2.2.1 dJ = resSpec →
      JPI () mJ := by
    intro dJ mJ hmJ hPi
    refine hJPI () mJ ?_; unfold proofIrrelStep at hPi; fsteps_straight
    refine wp_try_infer hInfer hQ hfk' hfSub hEnvWf hLctxWf hmJ hPi
      fun rTa mTa dTa hmTa hPi2 => ?_
    fsteps_straight
    refine wp_try_infer hInfer hQ hfk' hfSub hEnvWf hLctxWf hmTa hPi2
      fun rSa mSa dSa hmSa hPi3 => ?_
    fsteps_straight
    refine wp_try_whnf hWhnf hQ hfk' hfSub hEnvWf hLctxWf hmSa hPi3
      fun rSw mSw dSw hmSw hPi4 => ?_
    fguard_split hsz hnsz
    · rw [sortZero_raw_eq] at hsz; simp only [hsz, beq_self_eq_true, ↓reduceIte] at hPi4
      fsteps_straight
      refine wp_try_infer hInfer hQ hfk' hfSub hEnvWf hLctxWf hmSw hPi4
        fun rTb mTb dTb hmTb hPi5 => ?_
      fsteps_straight; exact wp_tail_defEq hDefEq hQ hfk' hfSub hEnvWf hLctxWf hmTb hPi5
    · rw [sortZero_raw_eq] at hnsz
      simp only [beq_false_of_ne hnsz, Bool.false_eq_true, ↓reduceIte] at hPi4
      exact wp_raii_ok hQ hmSw hPi4
  -- Structural check (`wa`, `wb` nodes)
  refine wp_isNode_branch (fun hntA => ?_) (fun hnfA => ?_)
  · fsteps_straight; refine wp_load (loadVal_env_num_nodes hm3) ?_
    fguard_split hwaLt' hwaGe
    · have hwaLt : nodeIdx r1.2.1 < nodes.length := by
        unfold nodeIdx; rw [← hEnvWf.2.1]; exact hwaLt'
      have hwaGn := getNode?_eq_some hntA hwaLt
      refine wp_isNode_branch (fun hntB => ?_) (fun hnfB => ?_)
      · fsteps_straight; refine wp_load (loadVal_env_num_nodes hm3) ?_
        fguard_split hwbLt' hwbGe
        · have hwbLt : nodeIdx r2.2.1 < nodes.length := by
            unfold nodeIdx; rw [← hEnvWf.2.1]; exact hwbLt'
          have hwbGn := getNode?_eq_some hntB hwbLt
          simp only [hwaGn, hwbGn] at hRes3
          fsteps_straight; refine wp_load (loadVal_env_nodes hm3) ?_; fsteps_straight
          refine wp_load (loadVal_env_nodes hm3) ?_; fsteps_straight
          rw [wp]; intro ⟨JPI2, ⟨⟩⟩ ⟨hJPI2, _⟩
          have hRunPI2 : ∀ dJ mJ, KernelMem pEnv env cs nodes pLctx lctx ls pDiag dJ R mJ →
              proofIrrelStep
                (fun x dx => inferType cs nodes ls x dx f')
                (fun x dx => whnf cs nodes ls x dx f')
                (fun x y dx => isDefEq cs nodes ls x y dx f')
                r1.2.1 r2.2.1 dJ = resSpec →
              JPI2 () mJ := fun dJ mJ hmJ hPi => by
            refine hJPI2 () mJ ?_; fsteps_straight; exact hRunPI dJ mJ hmJ hPi
          fsteps_straight
          refine wp_load (loadVal_node_tag hEnvWf hwaLt hm3) ?_
          generalize hnaEq : nodes[nodeIdx r1.2.1] = na at hRes3 ⊢
          fsteps_straight
          refine wp_load (loadVal_node_tag hEnvWf hwbLt hm3) ?_
          generalize hnbEq : nodes[nodeIdx r2.2.1] = nb at hRes3 ⊢
          fguard_split htagEq' htagNe'
          · have htagEq : na.m_tag = nb.m_tag := bv8_setWidth32_inj htagEq'
            simp only [← htagEq, beq_self_eq_true, ↓reduceIte] at hRes3
            rw [wp]; intro ⟨JPI3, ⟨⟩⟩ ⟨hJPI3, _⟩
            have hRunPI3 : ∀ dJ mJ, KernelMem pEnv env cs nodes pLctx lctx ls pDiag dJ R mJ →
                proofIrrelStep
                  (fun x dx => inferType cs nodes ls x dx f')
                  (fun x dx => whnf cs nodes ls x dx f')
                  (fun x y dx => isDefEq cs nodes ls x y dx f')
                  r1.2.1 r2.2.1 dJ = resSpec →
                JPI3 () mJ := fun dJ mJ hmJ hPi => by
              refine hJPI3 () mJ ?_; fsteps_straight; exact hRunPI2 dJ mJ hmJ hPi
            fsteps_straight
            refine wp_load (by rw [hnaEq] at *; exact loadVal_node_tag hEnvWf hwaLt hm3) ?_
            rw [hnaEq]
            fguard_split ht4 hn4
            · have h4 : na.m_tag = 4#8 := bv8_setWidth32_eq (by decide) ht4
              simp only [h4, beq_self_eq_true, ↓reduceIte] at hRes3
              fsteps_straight
              refine wp_load (by rw [hnaEq] at *; exact loadVal_node_a0 hEnvWf hwaLt hm3) ?_
              rw [hnaEq]; fsteps_straight
              refine wp_load (by rw [hnbEq] at *; exact loadVal_node_a0 hEnvWf hwbLt hm3) ?_
              rw [hnbEq]
              fguard_split ha0 hna0
              · fsteps_straight
                refine wp_load (by rw [hnaEq] at *; exact loadVal_node_a1 hEnvWf hwaLt hm3) ?_
                rw [hnaEq]; fsteps_straight
                refine wp_load (by rw [hnbEq] at *; exact loadVal_node_a1 hEnvWf hwbLt hm3) ?_
                rw [hnbEq]
                fguard_split ha1 hna1
                · simp only [ha0, ha1, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hRes3
                  exact wp_raii_ok hQ hm3 hRes3
                · simp only [beq_false_of_ne hna1, Bool.and_false,
                    Bool.false_eq_true, ↓reduceIte] at hRes3
                  fsteps_straight; exact hRunPI3 d3 m3 hm3 hRes3
              · simp only [beq_false_of_ne hna0, Bool.false_and,
                  Bool.false_eq_true, ↓reduceIte] at hRes3
                fsteps_straight; exact hRunPI3 d3 m3 hm3 hRes3
            · have h4f := beq_false_of_ne (bv8_setWidth32_ne (c := 4) (by decide) hn4)
              simp only [h4f, Bool.false_eq_true, ↓reduceIte] at hRes3
              rw [wp]; intro ⟨JElse, ⟨⟩⟩ ⟨hJElse, _⟩
              have hGoPI : ∀ dJ mJ, KernelMem pEnv env cs nodes pLctx lctx ls pDiag dJ R mJ →
                  proofIrrelStep
                    (fun x dx => inferType cs nodes ls x dx f')
                    (fun x dx => whnf cs nodes ls x dx f')
                    (fun x y dx => isDefEq cs nodes ls x y dx f')
                    r1.2.1 r2.2.1 dJ = resSpec →
                  JElse () mJ := fun dJ mJ hmJ hPi => by
                refine hJElse () mJ ?_; fsteps_straight; exact hRunPI3 dJ mJ hmJ hPi
              rw [wp]; intro ⟨JStruct, ⟨⟩⟩ ⟨hJStruct, _⟩
              have hStructTrue :
                  (na.m_tag == 5#8 || na.m_tag == 7#8 || na.m_tag == 6#8) = true →
                  JStruct () m3 := by
                intro hntS; refine hJStruct () m3 ?_
                simp only [hntS, ↓reduceIte] at hRes3
                fsteps_straight
                refine wp_load (by rw [hnaEq] at *; exact loadVal_node_a0 hEnvWf hwaLt hm3) ?_
                rw [hnaEq]; fsteps_straight
                refine wp_load (by rw [hnbEq] at *; exact loadVal_node_a0 hEnvWf hwbLt hm3) ?_
                rw [hnbEq]; fsteps_straight
                refine wp_try_defEq hDefEq hQ hfk' hfSub hEnvWf hLctxWf hm3 hRes3
                  fun rEq0 m4 d4 hm4 hRes4 => ?_
                fguard_split hnz0 hz0
                · simp only [bne_iff_ne.mpr hnz0, ↓reduceIte] at hRes4
                  fsteps_straight
                  refine wp_load (by rw [hnaEq] at *; exact loadVal_node_a1 hEnvWf hwaLt hm4) ?_
                  rw [hnaEq]; fsteps_straight
                  refine wp_load (by rw [hnbEq] at *; exact loadVal_node_a1 hEnvWf hwbLt hm4) ?_
                  rw [hnbEq]; fsteps_straight
                  refine wp_try_defEq hDefEq hQ hfk' hfSub hEnvWf hLctxWf hm4 hRes4
                    fun rEq1 m5 d5 hm5 hRes5 => ?_
                  fguard_split hnz1 hz1
                  · simp only [bne_iff_ne.mpr hnz1, ↓reduceIte] at hRes5
                    exact wp_raii_ok hQ hm5 hRes5
                  · simp only [hz1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hRes5
                    fsteps_straight; exact hGoPI d5 m5 hm5 hRes5
                · simp only [hz0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hRes4
                  fsteps_straight; exact hGoPI d4 m4 hm4 hRes4
              fsteps_straight
              refine wp_load (by rw [hnaEq] at *; exact loadVal_node_tag hEnvWf hwaLt hm3) ?_
              rw [hnaEq]
              fguard_split ht5 hn5
              · fsteps_straight; exact hStructTrue (by simp [bv8_setWidth32_eq (by decide) ht5])
              fsteps_straight
              refine wp_load (by rw [hnaEq] at *; exact loadVal_node_tag hEnvWf hwaLt hm3) ?_
              rw [hnaEq]
              fguard_split ht7 hn7
              · fsteps_straight; exact hStructTrue (by simp [bv8_setWidth32_eq (by decide) ht7])
              fsteps_straight
              refine wp_load (by rw [hnaEq] at *; exact loadVal_node_tag hEnvWf hwaLt hm3) ?_
              rw [hnaEq]
              fguard_split ht6 hn6
              · fsteps_straight; exact hStructTrue (by simp [bv8_setWidth32_eq (by decide) ht6])
              have h5f := beq_false_of_ne (bv8_setWidth32_ne (c := 5) (by decide) hn5)
              have h7f := beq_false_of_ne (bv8_setWidth32_ne (c := 7) (by decide) hn7)
              have h6f := beq_false_of_ne (bv8_setWidth32_ne (c := 6) (by decide) hn6)
              simp only [h5f, h7f, h6f, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hRes3
              fsteps_straight; exact hGoPI d3 m3 hm3 hRes3
          · have htagNe : na.m_tag ≠ nb.m_tag := fun h => htagNe' (by rw [h])
            simp only [beq_false_of_ne htagNe, Bool.false_eq_true, ↓reduceIte] at hRes3
            fsteps_straight; exact hRunPI2 d3 m3 hm3 hRes3
        · have hgeB : nodes.length ≤ nodeIdx r2.2.1 := by unfold nodeIdx; rw [← hEnvWf.2.1]; omega
          simp only [hwaGn, getNode?_eq_none_of_ge hgeB] at hRes3
          fsteps_straight; exact hRunPI d3 m3 hm3 hRes3
      · simp only [hwaGn, getNode?_eq_none_of_false hnfB] at hRes3
        fsteps_straight; exact hRunPI d3 m3 hm3 hRes3
    · have hgeA : nodes.length ≤ nodeIdx r1.2.1 := by unfold nodeIdx; rw [← hEnvWf.2.1]; omega
      simp only [getNode?_eq_none_of_ge hgeA] at hRes3
      fsteps_straight; exact hRunPI d3 m3 hm3 hRes3
  · simp only [getNode?_eq_none_of_false hnfA] at hRes3
    fsteps_straight; exact hRunPI d3 m3 hm3 hRes3

end LeanQbe.T.Examples.LeanKernelPrep.Proofs
