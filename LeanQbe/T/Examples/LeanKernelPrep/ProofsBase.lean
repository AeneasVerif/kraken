/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.WP
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Examples.LeanKernelPrep.Runtime
public import LeanQbe.T.Examples.LeanKernelPrep.Ast
public import LeanQbe.T.Examples.LeanKernelPrep.Spec
public import LeanQbe.T.Examples.LeanKernelPrep.TypeChecker
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# Shared WP Contracts, Spatial Framing & Leaf Proofs (`Examples/LeanKernelPrep/ProofsBase`)

Shared proof infrastructure for `ProofsWhnfDefEq`, `ProofsInfer`, and `Proofs`:
* `KernelMem`, `KResPost`, and measure-indexed contracts (`EnvFindSpec`, `LctxFindSpec`,
  `WhnfSpec`, `IsDefEqSpec`, `InferTypeSpec`, `CheckDeclSpec`, `CheckDeclEntrySpec`,
  `IsDefEqEntrySpec`, `CheckNativeSpec`).
* Opaque array-splitting helpers (`envAt_split_node`, `envAt_split_const`) avoiding repeated
  `bytes_append_split` boilerplate inside recursive proofs.
* Bit-predicate bridge lemmas (`isScalar_iff`, `isNode_iff`, `isSort_iff`, `getNode?_some_iff`,
  `bv64_sub1_toNat`, `levelSucc_eq`, `levelImax_eq`, `substLevels_eq`).
* FrameCalc WP proofs for the two Chunk-0 acyclic leaf helpers inside `tc_mod`
  (`tc_env_find_wp` and `tc_lctx_find_type_wp`), strictly `<= std3`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernelPrep.Proofs

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.LeanKernelPrep.Runtime
open LeanQbe.T.Examples.LeanKernelPrep.Ast
open LeanQbe.T.Examples.LeanKernelPrep.Spec
open LeanQbe.T.Examples.LeanKernelPrep.TypeChecker
open scoped LeanQbe.T.FC

public section

/-! ## 1. Joint Spatial Heap Predicate & Contracts -/

/-- Joint kernel memory footprint: read-only `Environment` (`EnvAt`), read-only `LocalCtx`
(`LocalCtxAt`), mutable `Diagnostics` (`DiagAt`), and arbitrary caller frame `R`. -/
@[expose] def KernelMem (pEnv : BitVec 64) (env : lean__Environment)
    (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (pLctx : BitVec 64) (lctx : lean__LocalCtx) (ls : List lean__LocalEntry)
    (pDiag : BitVec 64) (diag : lean__Diagnostics) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  EnvAt pEnv env cs nodes ⋆ LocalCtxAt pLctx lctx ls ⋆ DiagAt pDiag diag ⋆ R

/-- Canonical postcondition matching a pure `Spec` `KRes` return triple and updated `Diagnostics`,
preserving `EnvAt`, `LocalCtxAt`, and frame `R` untouched. -/
@[expose] def KResPost (pEnv : BitVec 64) (env : lean__Environment)
    (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (pLctx : BitVec 64) (lctx : lean__LocalCtx) (ls : List lean__LocalEntry)
    (pDiag : BitVec 64) (R : Mem 64 → Prop) (res : KRes) :
    Post [Ty.bool, i64, i32] :=
  fun r m' =>
    r.1 = res.1.1 ∧ r.2.1 = res.1.2.1 ∧ r.2.2.1 = res.1.2.2 ∧
    KernelMem pEnv env cs nodes pLctx lctx ls pDiag res.2 R m'

/-- Contract for Chunk-0 leaf `lean__Environment__find`. -/
@[expose] def EnvFindSpec : Spec [i64, i64] [Ty.bool, i64] :=
  fun (pEnv, key, ()) m Q _ =>
    ∃ (env : lean__Environment) (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
      (R : Mem 64 → Prop),
      EnvWf env cs nodes ∧
      (EnvAt pEnv env cs nodes ⋆ R) m ∧
      ∀ r,
        (match findConst cs key with
         | some idx => r.1 = true ∧ r.2.1 = BitVec.ofNat 64 (idx + 1)
         | none => r.1 = false ∧ r.2.1 = 0#64) →
        Q r m

/-- Contract for Chunk-0 leaf `lean__LocalCtx__find_type`. -/
@[expose] def LctxFindSpec : Spec [i64, i64] [Ty.bool, i64] :=
  fun (pLctx, fvarId, ()) m Q _ =>
    ∃ (lctx : lean__LocalCtx) (ls : List lean__LocalEntry) (R : Mem 64 → Prop),
      LocalCtxWf lctx ls ∧
      (LocalCtxAt pLctx lctx ls ⋆ R) m ∧
      ∀ r,
        (match findLocal ls fvarId with
         | some ty => r.1 = true ∧ r.2.1 = ty
         | none => r.1 = false ∧ r.2.1 = 0#64) →
        Q r m

/-- Measure-indexed contract for mutually recursive `lean__whnf`. -/
@[expose] def WhnfSpec (k : Nat) : Spec [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] :=
  fun (pEnv, pLctx, e, fuel, pDiag, ()) m Q _ =>
    fuel.toNat ≤ k ∧
    ∃ (env : lean__Environment) (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
      (lctx : lean__LocalCtx) (ls : List lean__LocalEntry)
      (diag : lean__Diagnostics) (R : Mem 64 → Prop),
      EnvWf env cs nodes ∧ LocalCtxWf lctx ls ∧
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag diag R m ∧
      ∀ r m',
        KResPost pEnv env cs nodes pLctx lctx ls pDiag R
          (Spec.whnf cs nodes ls e diag fuel.toNat) r m' → Q r m'

/-- Measure-indexed contract for mutually recursive `lean__is_def_eq`. -/
@[expose] def IsDefEqSpec (k : Nat) : Spec [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32] :=
  fun (pEnv, pLctx, a, b, fuel, pDiag, ()) m Q _ =>
    fuel.toNat ≤ k ∧
    ∃ (env : lean__Environment) (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
      (lctx : lean__LocalCtx) (ls : List lean__LocalEntry)
      (diag : lean__Diagnostics) (R : Mem 64 → Prop),
      EnvWf env cs nodes ∧ LocalCtxWf lctx ls ∧
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag diag R m ∧
      ∀ r m',
        KResPost pEnv env cs nodes pLctx lctx ls pDiag R
          (Spec.isDefEq cs nodes ls a b diag fuel.toNat) r m' → Q r m'

/-- Measure-indexed contract for mutually recursive `lean__infer_type`. -/
@[expose] def InferTypeSpec (k : Nat) : Spec [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] :=
  fun (pEnv, pLctx, e, fuel, pDiag, ()) m Q _ =>
    fuel.toNat ≤ k ∧
    ∃ (env : lean__Environment) (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
      (lctx : lean__LocalCtx) (ls : List lean__LocalEntry)
      (diag : lean__Diagnostics) (R : Mem 64 → Prop),
      EnvWf env cs nodes ∧ LocalCtxWf lctx ls ∧
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag diag R m ∧
      ∀ r m',
        KResPost pEnv env cs nodes pLctx lctx ls pDiag R
          (Spec.inferType cs nodes ls e diag fuel.toNat) r m' → Q r m'

/-- Contract for top-level `lean__check_decl` (with explicit fuel cap `k`). -/
@[expose] def CheckDeclSpec (k : Nat) : Spec [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32] :=
  fun (pEnv, pLctx, declName, e, fuel, pDiag, ()) m Q _ =>
    fuel.toNat ≤ k ∧
    ∃ (env : lean__Environment) (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
      (lctx : lean__LocalCtx) (ls : List lean__LocalEntry)
      (diag : lean__Diagnostics) (R : Mem 64 → Prop),
      EnvWf env cs nodes ∧ LocalCtxWf lctx ls ∧
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag diag R m ∧
      ∀ r m',
        KResPost pEnv env cs nodes pLctx lctx ls pDiag R
          (Spec.checkDecl cs nodes ls declName e diag fuel.toNat) r m' → Q r m'

/-- Contract for `extern "C" lean_kernel_check_decl_entry`. -/
@[expose] def CheckDeclEntrySpec (k : Nat) : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pEnv, pLctx, declName, e, fuel, pDiag, ()) m Q _ =>
    fuel.toNat ≤ k ∧
    ∃ (env : lean__Environment) (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
      (lctx : lean__LocalCtx) (ls : List lean__LocalEntry)
      (diag : lean__Diagnostics) (R : Mem 64 → Prop),
      EnvWf env cs nodes ∧ LocalCtxWf lctx ls ∧
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag diag R m ∧
      ∀ m',
        let (rc, diag') := Spec.checkDeclEntry cs nodes ls declName e diag fuel.toNat
        diag'.enabled = diag.enabled ∧
        KernelMem pEnv env cs nodes pLctx lctx ls pDiag diag' R m' →
        Q (rc, ()) m'

/-- Contract for `extern "C" lean_kernel_is_def_eq_entry`. -/
@[expose] def IsDefEqEntrySpec (k : Nat) : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pEnv, pLctx, a, b, fuel, pDiag, ()) m Q _ =>
    fuel.toNat ≤ k ∧
    ∃ (env : lean__Environment) (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
      (lctx : lean__LocalCtx) (ls : List lean__LocalEntry)
      (diag : lean__Diagnostics) (R : Mem 64 → Prop),
      EnvWf env cs nodes ∧ LocalCtxWf lctx ls ∧
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag diag R m ∧
      ∀ m',
        let (rc, diag') := Spec.isDefEqEntry cs nodes ls a b diag fuel.toNat
        diag'.enabled = diag.enabled ∧
        KernelMem pEnv env cs nodes pLctx lctx ls pDiag diag' R m' →
        Q (rc, ()) m'

/-- Contract for position-independent `extern "C" lean_kernel_check_native`. -/
@[expose] def CheckNativeSpec (k : Nat) : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pConsts, cBytes, pNodes, nBytes, pWork, packedReq, ()) m Q _ =>
    ((packedReq >>> 16) &&& 0xFF#64).toNat ≤ k ∧
    ∃ (cs : List lean__ConstEntry) (nodes : List lean__ExprNode) (R : Mem 64 → Prop),
      cBytes.toNat = 32 * cs.length ∧
      nBytes.toNat = 32 * nodes.length ∧
      32 * cs.length < 2 ^ 64 ∧
      32 * nodes.length < 2 ^ 64 ∧
      (ConstTableAt pConsts cs ⋆ ExprDagAt pNodes nodes ⋆ region pWork 64 ⋆ R) m ∧
      ∀ (env : lean__Environment) (lctx : lean__LocalCtx) m',
        let (rc, diag') := Spec.checkNative cs nodes packedReq
        diag'.enabled = BitVec.setWidth 32 ((packedReq >>> 24) &&& 0xFF#64) ∧
        (ConstTableAt pConsts cs ⋆ ExprDagAt pNodes nodes ⋆
          Eq (env.At pWork) ⋆ Eq (lctx.At (pWork + 32#64)) ⋆
          DiagAt (pWork + 48#64) diag' ⋆ R) m' →
        Q (rc, ()) m'

/-- Measure-indexed SCC environment for the 3-way mutually recursive kernel SCC `{whnf, is_def_eq,
infer_type}`. -/
@[expose] def tcSccEnv (k : Nat) : Env
  | "lean__whnf", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bool, .bits 64, .bits 32] =>
      WhnfSpec k
  | "lean__is_def_eq", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] =>
      IsDefEqSpec k
  | "lean__infer_type", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] =>
      InferTypeSpec k
  | _, _, _ => fun _ _ _ _ => False

/-- Fixed environment for Chunk-0 leaf helpers (`lean__Environment__find`, `lean__LocalCtx__find_type`). -/
@[expose] def tcLeafEnv : Env
  | "lean__Environment__find", [.bits 64, .bits 64], [.bool, .bits 64] => EnvFindSpec
  | "lean__LocalCtx__find_type", [.bits 64, .bits 64], [.bool, .bits 64] => LctxFindSpec
  | _, _, _ => fun _ _ _ _ => False

end

/-! ## 2. Arithmetic, Handle & Spatial Framing Helpers -/

public theorem bv64_sub1_toNat {n : BitVec 64} (hne : n ≠ 0#64) :
    0 < n.toNat ∧ (n - 1#64).toNat = n.toNat - 1 := by
  have hne0 : n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  refine ⟨by omega, ?_⟩
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h1]

public theorem isScalar_true_iff (e : BitVec 64) :
    isScalar e = true ↔ (e &&& 1#64) ≠ 0#64 := by
  simp [isScalar]

public theorem isScalar_false_iff (e : BitVec 64) :
    isScalar e = false ↔ (e &&& 1#64) = 0#64 := by
  simp [isScalar]

public theorem isNode_true_iff (e : BitVec 64) :
    isNode e = true ↔ e ≠ 0#64 ∧ (e &&& 7#64) = 0#64 := by
  simp [isNode]

public theorem isNode_false_iff (e : BitVec 64) :
    isNode e = false ↔ e = 0#64 ∨ (e &&& 7#64) ≠ 0#64 := by
  by_cases h0 : e = 0#64 <;> simp [isNode, h0]

public theorem isSort_true_iff (e : BitVec 64) :
    isSort e = true ↔ (e &&& 1#64) ≠ 0#64 ∧ ((e >>> 1) &&& 7#64) = 3#64 := by
  simp [isSort, isScalar, scalarTag]

public theorem getNode?_eq_none_of_false {nodes : List lean__ExprNode} {e : BitVec 64}
    (h : isNode e = false) : getNode? nodes e = none := by
  simp [getNode?, h]

public theorem getNode?_eq_none_of_ge {nodes : List lean__ExprNode} {e : BitVec 64}
    (h : nodes.length ≤ nodeIdx e) : getNode? nodes e = none := by
  unfold getNode?
  split
  · exact List.getElem?_eq_none h
  · rfl

public theorem getNode?_eq_some {nodes : List lean__ExprNode} {e : BitVec 64}
    (hn : isNode e = true) (hlt : nodeIdx e < nodes.length) :
    getNode? nodes e = some (nodes[nodeIdx e]'hlt) := by
  simp [getNode?, hn, List.getElem?_eq_getElem hlt]

public theorem mul32_of_lt {idx : BitVec 64} {len : Nat}
    (hlt : idx.toNat < len) (hfit : 32 * len < 2 ^ 64) :
    idx * 32#64 = BitVec.ofNat 64 (32 * idx.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

/-- Focus element `nodes[k]` out of `ExprDagAt p nodes` inside an arbitrary surrounding frame `F`,
returning both the focused separation hypothesis and a 1-line rejoin equality. -/
public theorem exprDagAt_focus (p : BitVec 64) (nodes : List lean__ExprNode)
    (k : Nat) (hk : k < nodes.length) (hfit : 32 * nodes.length < 2 ^ 64) :
    ∃ Rest : Mem 64 → Prop,
      ExprDagAt p nodes = (Eq (nodes[k].At (p + BitVec.ofNat 64 (32 * k))) ⋆ Rest) := by
  refine ⟨bytes p ((nodes.take k).flatMap lean__ExprNode.toBytes) ⋆
    bytes (p + BitVec.ofNat 64 (32 * (k + 1)))
      ((nodes.drop (k + 1)).flatMap lean__ExprNode.toBytes), ?_⟩
  rw [exprDagAt_split p nodes k hk hfit]
  funext m; apply propext; constructor <;> (intro h; framecalc)

/-- Focus element `cs[k]` out of `ConstTableAt p cs` inside an arbitrary surrounding frame `F`. -/
public theorem constTableAt_focus (p : BitVec 64) (cs : List lean__ConstEntry)
    (k : Nat) (hk : k < cs.length) (hfit : 32 * cs.length < 2 ^ 64) :
    ∃ Rest : Mem 64 → Prop,
      ConstTableAt p cs = (Eq (cs[k].At (p + BitVec.ofNat 64 (32 * k))) ⋆ Rest) := by
  refine ⟨bytes p ((cs.take k).flatMap lean__ConstEntry.toBytes) ⋆
    bytes (p + BitVec.ofNat 64 (32 * (k + 1)))
      ((cs.drop (k + 1)).flatMap lean__ConstEntry.toBytes), ?_⟩
  rw [constTableAt_split p cs k hk hfit]
  funext m; apply propext; constructor <;> (intro h; framecalc)

/-- Focus a single `ExprNode` at index `idx` from `KernelMem`, keeping `EnvAt` intact via
`hEq` so read-only loads return directly to `KernelMem` with ZERO manual byte-list rejoining! -/
public theorem kernelMem_focus_node {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {diag : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : EnvWf env cs nodes) {e : BitVec 64} (hlt : nodeIdx e < nodes.length)
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag diag R m) :
    ∃ Rest : Mem 64 → Prop,
      (Eq (nodes[nodeIdx e].At (env.m_nodes + ((e >>> 3) - 1#64) * 32#64)) ⋆ Rest) m := by
  rcases hwf with ⟨_, _, _, hfitN⟩
  obtain ⟨RestN, hEq⟩ := exprDagAt_focus env.m_nodes nodes (nodeIdx e) hlt hfitN
  have hmul : ((e >>> 3) - 1#64) * 32#64 = BitVec.ofNat 64 (32 * nodeIdx e) :=
    mul32_of_lt (idx := (e >>> 3) - 1#64) hlt hfitN
  refine ⟨Eq (env.At pEnv) ⋆ ConstTableAt env.m_consts cs ⋆ RestN ⋆
      LocalCtxAt pLctx lctx ls ⋆ DiagAt pDiag diag ⋆ R, ?_⟩
  rw [hmul]
  unfold KernelMem EnvAt at hm
  rw [hEq] at hm
  framecalc

/-- Focus a single `ConstEntry` at index `ci` from `KernelMem` for read-only loads. -/
public theorem kernelMem_focus_const {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {diag : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : EnvWf env cs nodes) {ci : Nat} (hlt : ci < cs.length)
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag diag R m) :
    ∃ Rest : Mem 64 → Prop,
      (Eq (cs[ci].At (env.m_consts + BitVec.ofNat 64 ci * 32#64)) ⋆ Rest) m := by
  rcases hwf with ⟨_, _, hfitC, _⟩
  obtain ⟨RestC, hEq⟩ := constTableAt_focus env.m_consts cs ci hlt hfitC
  have hmul : BitVec.ofNat 64 ci * 32#64 = BitVec.ofNat 64 (32 * ci) := by
    have hciLt : (BitVec.ofNat 64 ci).toNat = ci := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have := mul32_of_lt (idx := BitVec.ofNat 64 ci) (by omega) hfitC
    simpa [hciLt] using this
  refine ⟨Eq (env.At pEnv) ⋆ RestC ⋆ ExprDagAt env.m_nodes nodes ⋆
      LocalCtxAt pLctx lctx ls ⋆ DiagAt pDiag diag ⋆ R, ?_⟩
  rw [hmul]
  unfold KernelMem EnvAt at hm
  rw [hEq] at hm
  framecalc

/-- Helper translating `KResDiagShift` into the exact RAII postcondition after `~ScopedDiagnostics()`
restores `diag.enabled := origEn`. -/
public theorem kResPost_of_shift {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {R : Mem 64 → Prop} {res1 res2 : KRes} {en1 en2 : BitVec 32}
    {r : Tup Val [Ty.bool, i64, i32]} {m' : Mem 64}
    (hsh : KResDiagShift res1 res2 en1 en2)
    (hr1 : r.1 = res1.1.1) (hr2 : r.2.1 = res1.1.2.1) (hr3 : r.2.2.1 = res1.1.2.2)
    (hm' : KernelMem pEnv env cs nodes pLctx lctx ls pDiag { res1.2 with enabled := en2 } R m') :
    KResPost pEnv env cs nodes pLctx lctx ls pDiag R res2 r m' := by
  rcases hsh with ⟨heqR, _, _, hrest⟩
  refine ⟨by rw [hr1, heqR], by rw [hr2, heqR], by rw [hr3, heqR], ?_⟩
  rwa [hrest] at hm'

/-! ## 3. Chunk-0 Leaf Helper WP Proofs (`tc_mod`) -/

/-- FrameCalc WP proof for `TypeChecker.lean__Environment__find`. -/
public theorem tc_env_find_wp (Γ : Env) :
    ∀ xs m Q X, EnvFindSpec xs m Q X →
      Func.wp Γ TypeChecker.lean__Environment__find_body xs m Q X := by
  rintro ⟨pEnv, key, ⟨⟩⟩ m Q X ⟨env, cs, nodes, R, hwf, hm, hQ⟩
  exact wp_mono (fun r m' ⟨hr, hm'⟩ => hm' ▸ hQ r hr) (fun _ _ _ _ h => h) _ m
    (ast_env_find_wp Γ X pEnv env cs nodes key R m hwf hm)

/-- FrameCalc WP proof for `TypeChecker.lean__LocalCtx__find_type`. -/
public theorem tc_lctx_find_type_wp (Γ : Env) :
    ∀ xs m Q X, LctxFindSpec xs m Q X →
      Func.wp Γ TypeChecker.lean__LocalCtx__find_type_body xs m Q X := by
  rintro ⟨pLctx, fvarId, ⟨⟩⟩ m Q X ⟨lctx, ls, R, hwf, hm, hQ⟩
  exact wp_mono (fun r m' ⟨hr, hm'⟩ => hm' ▸ hQ r hr) (fun _ _ _ _ h => h) _ m
    (ast_lctx_find_type_wp Γ X pLctx lctx ls fvarId R m hwf hm)

end LeanQbe.T.Examples.LeanKernelPrep.Proofs
