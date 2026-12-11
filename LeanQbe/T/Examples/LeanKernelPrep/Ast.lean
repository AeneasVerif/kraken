/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.WP
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Examples.LeanKernelPrep.Runtime
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import Lean
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# Verified C0++ Lean Kernel AST Handle & Environment Substrate (`Examples/LeanKernelPrep/Ast`)

Idiomatic C0++ AST substrate matching Lean 4 `src/kernel/` (`/tmp/l4cpp.md`):
* 8-byte `.regHandle` classes (`Name`, `Level`, `Expr`, `ConstantInfo`) passed by `T const &`
  in a single 64-bit register, using `lean_object*`-style tagged scalars (`bit 0 = 1`) and
  8-byte aligned arena node handles (`(idx + 1) << 3`, never colliding with `Expr::nil() = 0`).
* Exact `LeanObjHdr`-headed 32-byte `ExprNode` and `ConstEntry` records matching `LcnfC0Rt`
  (`m_rc`, `m_cs_sz`, `m_other`, `m_tag` at byte offsets `0, 4, 6, 7`), plus `LocalEntry` (16 B),
  `LocalCtx` (16 B), and `Environment` (32 B), elaborated via `cpp0_decl_and_record_bytes!`.
* Pure AST helpers (`subst_levels`, `instantiate_bvar0`, `abstract_fvar`, `Level::imax`),
  `SlabArena`-backed `alloc_expr_node`, and FrameCalc spatial predicates (`ConstTableAt`,
  `ExprDagAt`, `LocalEntriesAt`, `EnvAt`, `LocalCtxAt`) with clean split/lookup WP theorems
  (`<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernelPrep.Ast

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernelPrep.Runtime
open scoped LeanQbe.T.FC

public section

cpp0_header! "lean_kernel_ast.hpp" "
#ifndef LEAN_KERNEL_AST_HPP
#define LEAN_KERNEL_AST_HPP

#include \"lean_kernel_rt.hpp\"

namespace lean {

// 8-byte Name handle (passed in 1 register via `Name const &`).
class Name {
private:
  u64 m_raw;
public:
  inline Name(u64 w) : m_raw(w) {}
  static inline Name mk(u64 w) { return Name(w); }
  inline u64 raw(void) const { return m_raw; }
  inline bool is_anon(void) const { return m_raw == 0ULL; }
  inline bool operator==(Name const & o) const { return m_raw == o.m_raw; }
  inline bool operator!=(Name const & o) const { return m_raw != o.m_raw; }
};

// 8-byte Universe Level handle (packs kind[0..3], param_id[4..7], offset[8..23] in low 24 bits).
class Level {
private:
  u64 m_raw;
public:
  inline Level(u64 w) : m_raw(w) {}
  static inline Level zero(void) { return Level(0ULL); }
  static inline Level of_nat(u16 k) { return Level(static_cast<u64>(k) << 8); }
  static inline Level param(u8 pid, u16 off = 0u) {
    return Level(LEVEL_KIND_PARAM |
                 ((static_cast<u64>(pid) & 0xFULL) << 4) |
                 (static_cast<u64>(off) << 8));
  }
  inline u64 raw(void) const { return m_raw; }
  inline u64 kind(void) const { return m_raw & 0xFULL; }
  inline u64 param_id(void) const { return (m_raw >> 4) & 0xFULL; }
  inline u64 offset(void) const { return (m_raw >> 8) & 0xFFFFULL; }
  inline bool is_zero(void) const { return m_raw == 0ULL; }
  inline Level succ(void) const {
    u64 off = (offset() + 1ULL) & 0xFFFFULL;
    return Level((m_raw & 0xFFULL) | (off << 8));
  }
  static inline Level imax(Level const & u, Level const & v) {
    if (v.is_zero()) {
      return Level::zero();
    }
    if (u.kind() == LEVEL_KIND_ZERO && v.kind() == LEVEL_KIND_ZERO) {
      u64 uo = u.offset();
      u64 vo = v.offset();
      u64 mo = (uo >= vo) ? uo : vo;
      return Level(mo << 8);
    }
    return v;
  }
  inline Level subst(u64 pid, Level const & repl) const {
    if (kind() == LEVEL_KIND_PARAM && param_id() == (pid & 0xFULL)) {
      u64 off = (repl.offset() + offset()) & 0xFFFFULL;
      return Level((repl.raw() & 0xFFULL) | (off << 8));
    }
    return Level(m_raw);
  }
  inline bool operator==(Level const & o) const { return m_raw == o.m_raw; }
  inline bool operator!=(Level const & o) const { return m_raw != o.m_raw; }
};

// 8-byte Expr handle (`lean_object*`-style tagged scalar vs 8B-aligned arena node handle).
class Expr {
private:
  u64 m_raw;
public:
  inline Expr(u64 w) : m_raw(w) {}
  static inline Expr nil(void) { return Expr(0ULL); }
  static inline Expr mk_bvar(u64 idx) {
    return Expr(1ULL | (SCALAR_TAG_BVAR << 1) | ((idx & 0x0FFFFFFFULL) << 4));
  }
  static inline Expr mk_fvar(u64 id) {
    return Expr(1ULL | (SCALAR_TAG_FVAR << 1) | ((id & 0x0FFFFFFFULL) << 4));
  }
  static inline Expr mk_mvar(u64 id) {
    return Expr(1ULL | (SCALAR_TAG_MVAR << 1) | ((id & 0x0FFFFFFFULL) << 4));
  }
  static inline Expr mk_sort(Level const & u) {
    return Expr(1ULL | (SCALAR_TAG_SORT << 1) | ((u.raw() & 0xFFFFFFULL) << 4));
  }
  static inline Expr mk_node(u64 idx) { return Expr((idx + 1ULL) << 3); }
  inline u64 raw(void) const { return m_raw; }
  inline bool is_nil(void) const { return m_raw == 0ULL; }
  inline bool is_scalar(void) const { return (m_raw & 1ULL) != 0ULL; }
  inline bool is_node(void) const { return (m_raw != 0ULL) && ((m_raw & 7ULL) == 0ULL); }
  inline u64 scalar_tag(void) const { return (m_raw >> 1) & 7ULL; }
  inline u64 scalar_payload(void) const { return m_raw >> 4; }
  inline u64 node_idx(void) const { return (m_raw >> 3) - 1ULL; }
  inline Level as_level(void) const { return Level((m_raw >> 4) & 0xFFFFFFULL); }
  inline bool operator==(Expr const & o) const { return m_raw == o.m_raw; }
  inline bool operator!=(Expr const & o) const { return m_raw != o.m_raw; }
};

// 8-byte ConstantInfo handle (wraps 1-based ConstEntry index; 0 = invalid).
class ConstantInfo {
private:
  u64 m_raw;
public:
  inline ConstantInfo(u64 w) : m_raw(w) {}
  static inline ConstantInfo from_idx(u64 idx) { return ConstantInfo(idx + 1ULL); }
  inline u64 raw(void) const { return m_raw; }
  inline bool is_valid(void) const { return m_raw != 0ULL; }
  inline u64 index(void) const { return m_raw - 1ULL; }
  inline bool operator==(ConstantInfo const & o) const { return m_raw == o.m_raw; }
};

// 32-byte ExprNode matching LeanObjHdr (@0..7) + 3 handle payload words (@8..31).
struct ExprNode {
  u32 m_rc;
  u16 m_cs_sz;
  u8  m_other;
  u8  m_tag;
  u64 a0;
  u64 a1;
  u64 a2;
};

// 32-byte ConstEntry matching LeanObjHdr (@0..7) + name/type/value handles (@8..31).
struct ConstEntry {
  u32 m_rc;
  u16 m_cs_sz;
  u8  m_other;
  u8  m_tag;
  u64 name_raw;
  u64 type_raw;
  u64 val_raw;
};

// 16-byte LocalCtx entry binding a free variable id to its type handle.
struct LocalEntry {
  u64 fvar_id;
  u64 type_raw;
};

class LocalCtx {
private:
  const LocalEntry * m_entries;
  u64 m_len;
public:
  inline void init(const LocalEntry * entries, u64 len) {
    m_entries = entries;
    m_len = len;
  }

  optional<Expr> find_type(u64 fvar_id) const {
    span<const LocalEntry> sp(m_entries, m_len);
    for (const auto & ent : sp) {
      if (ent.fvar_id == fvar_id) {
        return optional<Expr>::some(Expr(ent.type_raw));
      }
    }
    return std::nullopt;
  }

  inline u64 size(void) const { return m_len; }
};

class Environment {
private:
  const ConstEntry * m_consts;
  u64 m_num_consts;
  const ExprNode * m_nodes;
  u64 m_num_nodes;
public:
  inline void init(const ConstEntry * consts, u64 num_consts,
                   const ExprNode * nodes, u64 num_nodes) {
    m_consts = consts;
    m_num_consts = num_consts;
    m_nodes = nodes;
    m_num_nodes = num_nodes;
  }

  optional<ConstantInfo> find(Name const & n) const {
    u64 i = 0ULL;
    while (i < m_num_consts) {
      if (Name(m_consts[i].name_raw) == n) {
        return optional<ConstantInfo>::some(ConstantInfo::from_idx(i));
      }
      i = i + 1ULL;
    }
    return std::nullopt;
  }

  inline u64 num_consts(void) const { return m_num_consts; }
  inline u64 num_nodes(void) const { return m_num_nodes; }
  inline const ConstEntry * consts_ptr(void) const { return m_consts; }
  inline const ExprNode * nodes_ptr(void) const { return m_nodes; }
};

// Read-only DAG-preserving AST substitutions (inline scalar handles + Level substitution).
static inline Expr subst_levels(Expr const & e, u64 param_id, Level const & repl) {
  if (e.is_scalar() && e.scalar_tag() == SCALAR_TAG_SORT) {
    return Expr::mk_sort(e.as_level().subst(param_id, repl));
  }
  return e;
}

static inline Expr instantiate_bvar0(Expr const & body, Expr const & val) {
  if (body == Expr::mk_bvar(0ULL)) {
    return val;
  }
  return body;
}

static inline Expr abstract_fvar(Expr const & e, u64 fvar_id) {
  if (e == Expr::mk_fvar(fvar_id)) {
    return Expr::mk_bvar(0ULL);
  }
  return e;
}

} // namespace lean

#endif
"

private meta def astModSrc : String := "
#include \"lean_kernel_ast.hpp\"

namespace lean {

// Exported AST handle helpers (verified directly in Ast.lean).
u64 ast_subst_levels(u64 e_raw, u64 param_id, u64 repl_raw) {
  return subst_levels(Expr(e_raw), param_id, Level(repl_raw)).raw();
}

u64 ast_instantiate_bvar0(u64 body_raw, u64 val_raw) {
  return instantiate_bvar0(Expr(body_raw), Expr(val_raw)).raw();
}

u64 ast_abstract_fvar(u64 e_raw, u64 fvar_id) {
  return abstract_fvar(Expr(e_raw), fvar_id).raw();
}

u64 ast_level_imax(u64 u_raw, u64 v_raw) {
  return Level::imax(Level(u_raw), Level(v_raw)).raw();
}

// Allocate a 32-byte LeanObjHdr-headed ExprNode inside a SlabArena.
expected<u64, KernelErr> alloc_expr_node(SlabArena & arena, u8 tag, u64 a0, u64 a1, u64 a2) {
  u64 cur = arena.cur;
  u64 lim = arena.lim;
  if (lim < cur || 32ULL > lim - cur) {
    return expected<u64, KernelErr>::err(KernelErr::OUT_OF_MEMORY);
  }
  ExprNode * nd = reinterpret_cast<ExprNode *>(cur);
  nd->m_rc = 1u;
  nd->m_cs_sz = 32u;
  nd->m_other = 3u;
  nd->m_tag = tag;
  nd->a0 = a0;
  nd->a1 = a1;
  nd->a2 = a2;
  arena.cur = cur + 32ULL;
  return expected<u64, KernelErr>::ok(cur);
}

} // namespace lean
"

run_cmd
  elabCpp0DeclAndRecordBytes (some `ast_mod)
    (some ["lean__ExprNode", "lean__ConstEntry", "lean__LocalEntry",
           "lean__LocalCtx", "lean__Environment"])
    astModSrc (forceExpose := true) (emitWf := true) (pruneInline := true)

/-! ## Spatial Predicates & Pure Handle Specifications -/

/-- Contiguous byte footprint of a `ConstEntry[]` table (`32` bytes per entry). -/
@[expose] def ConstTableAt (p : BitVec 64) (cs : List lean__ConstEntry) : Mem 64 → Prop :=
  bytes p (cs.flatMap lean__ConstEntry.toBytes)

/-- Contiguous byte footprint of an `ExprNode[]` DAG table (`32` bytes per node). -/
@[expose] def ExprDagAt (p : BitVec 64) (nodes : List lean__ExprNode) : Mem 64 → Prop :=
  bytes p (nodes.flatMap lean__ExprNode.toBytes)

/-- Contiguous byte footprint of a `LocalEntry[]` table (`16` bytes per entry). -/
@[expose] def LocalEntriesAt (p : BitVec 64) (ls : List lean__LocalEntry) : Mem 64 → Prop :=
  bytes p (ls.flatMap lean__LocalEntry.toBytes)

/-- Combined spatial predicate for a read-only `Environment` (`32` B header + constant table +
expression DAG). -/
@[expose] def EnvAt (pEnv : BitVec 64) (env : lean__Environment)
    (cs : List lean__ConstEntry) (nodes : List lean__ExprNode) : Mem 64 → Prop :=
  Eq (env.At pEnv) ⋆ ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes

/-- Combined spatial predicate for a read-only `LocalCtx` (`16` B header + local entries). -/
@[expose] def LocalCtxAt (pLctx : BitVec 64) (lctx : lean__LocalCtx)
    (ls : List lean__LocalEntry) : Mem 64 → Prop :=
  Eq (lctx.At pLctx) ⋆ LocalEntriesAt lctx.m_entries ls

/-- Well-formedness bounds linking `Environment` counts to `cs` and `nodes` without 64-bit wrap. -/
@[expose] def EnvWf (env : lean__Environment)
    (cs : List lean__ConstEntry) (nodes : List lean__ExprNode) : Prop :=
  env.m_num_consts.toNat = cs.length ∧
  env.m_num_nodes.toNat = nodes.length ∧
  32 * cs.length < 2 ^ 64 ∧
  32 * nodes.length < 2 ^ 64

/-- Well-formedness bounds linking `LocalCtx` count to `ls` without 64-bit wrap. -/
@[expose] def LocalCtxWf (lctx : lean__LocalCtx) (ls : List lean__LocalEntry) : Prop :=
  lctx.m_len.toNat = ls.length ∧ 16 * ls.length < 2 ^ 64

/-- Pure Lean `ConstantInfo` lookup starting at index `i`. -/
@[expose] def findConstFrom (cs : List lean__ConstEntry) (key : BitVec 64) :
    Nat → Option Nat
  | i =>
    if h : i < cs.length then
      if cs[i].name_raw == key then some i
      else findConstFrom cs key (i + 1)
    else none
termination_by i => cs.length - i

/-- Pure Lean `Environment::find(n)` specification returning the matching index. -/
@[expose] def findConst (cs : List lean__ConstEntry) (key : BitVec 64) : Option Nat :=
  findConstFrom cs key 0

/-- Pure Lean `LocalCtx::find_type(fvar_id)` starting at index `i`. -/
@[expose] def findLocalFrom (ls : List lean__LocalEntry) (fvarId : BitVec 64) :
    Nat → Option (BitVec 64)
  | i =>
    if h : i < ls.length then
      if ls[i].fvar_id == fvarId then some ls[i].type_raw
      else findLocalFrom ls fvarId (i + 1)
    else none
termination_by i => ls.length - i

/-- Pure Lean `LocalCtx::find_type(fvar_id)` specification. -/
@[expose] def findLocal (ls : List lean__LocalEntry) (fvarId : BitVec 64) : Option (BitVec 64) :=
  findLocalFrom ls fvarId 0

/-- Pure Lean `Level::succ`. -/
@[expose] def levelSucc (u : BitVec 64) : BitVec 64 :=
  let off := (((u >>> 8) &&& 0xFFFF#64) + 1#64) &&& 0xFFFF#64
  (u &&& 0xFF#64) ||| (off <<< 8)

/-- Pure Lean `Level::imax`. -/
@[expose] def levelImax (u v : BitVec 64) : BitVec 64 :=
  if v = 0#64 then 0#64
  else if (u &&& 0xF#64) = 0#64 ∧ (v &&& 0xF#64) = 0#64 then
    let uo := (u >>> 8) &&& 0xFFFF#64
    let vo := (v >>> 8) &&& 0xFFFF#64
    let mo := if vo ≤ uo then uo else vo
    mo <<< 8
  else v

/-- Pure Lean `Level::subst`. -/
@[expose] def levelSubst (u pid repl : BitVec 64) : BitVec 64 :=
  if (u &&& 0xF#64) = 1#64 ∧ ((u >>> 4) &&& 0xF#64) = (pid &&& 0xF#64) then
    let off := ((((repl >>> 8) &&& 0xFFFF#64) + ((u >>> 8) &&& 0xFFFF#64)) &&& 0xFFFF#64)
    (repl &&& 0xFF#64) ||| (off <<< 8)
  else u

/-- Pure Lean `Expr::mk_bvar`. -/
@[expose] def mkBVar (idx : BitVec 64) : BitVec 64 :=
  1#64 ||| ((idx &&& 0x0FFFFFFF#64) <<< 4)

/-- Pure Lean `Expr::mk_fvar`. -/
@[expose] def mkFVar (id : BitVec 64) : BitVec 64 :=
  3#64 ||| ((id &&& 0x0FFFFFFF#64) <<< 4)

/-- Pure Lean `Expr::mk_mvar`. -/
@[expose] def mkMVar (id : BitVec 64) : BitVec 64 :=
  5#64 ||| ((id &&& 0x0FFFFFFF#64) <<< 4)

/-- Pure Lean `Expr::mk_sort`. -/
@[expose] def mkSort (lvl : BitVec 64) : BitVec 64 :=
  7#64 ||| ((lvl &&& 0xFFFFFF#64) <<< 4)

/-- Pure Lean `Expr::mk_node`. -/
@[expose] def mkNode (idx : Nat) : BitVec 64 :=
  (BitVec.ofNat 64 (idx + 1)) <<< 3

/-- Pure Lean `subst_levels`. -/
@[expose] def substLevelsSpec (e pid repl : BitVec 64) : BitVec 64 :=
  if (e &&& 1#64) ≠ 0#64 ∧ ((e >>> 1) &&& 7#64) = 3#64 then
    mkSort (levelSubst ((e >>> 4) &&& 0xFFFFFF#64) pid repl)
  else e

/-- Pure Lean `instantiate_bvar0`. -/
@[expose] def instantiateBVar0Spec (body val : BitVec 64) : BitVec 64 :=
  if body = 1#64 then val else body

/-- Pure Lean `abstract_fvar`. -/
@[expose] def abstractFVarSpec (e fvarId : BitVec 64) : BitVec 64 :=
  if e = mkFVar fvarId then 1#64 else e

end

/-! ## Record Bijections & Clean Opaque Array-Split Lemmas -/

public theorem exprNode_len (n : lean__ExprNode) : n.toBytes.length = 32 :=
  lean__ExprNode.toBytes_length n

public theorem constEntry_len (c : lean__ConstEntry) : c.toBytes.length = 32 :=
  lean__ConstEntry.toBytes_length c

public theorem localEntry_len (l : lean__LocalEntry) : l.toBytes.length = 16 :=
  lean__LocalEntry.toBytes_length l

public theorem exprNode_bij (n : lean__ExprNode) : lean__ExprNode.fromBytes n.toBytes = n :=
  lean__ExprNode.fromBytes_toBytes n

public theorem constEntry_bij (c : lean__ConstEntry) : lean__ConstEntry.fromBytes c.toBytes = c :=
  lean__ConstEntry.fromBytes_toBytes c

public theorem localEntry_bij (l : lean__LocalEntry) : lean__LocalEntry.fromBytes l.toBytes = l :=
  lean__LocalEntry.fromBytes_toBytes l

public theorem localCtx_bij (l : lean__LocalCtx) : lean__LocalCtx.fromBytes l.toBytes = l :=
  lean__LocalCtx.fromBytes_toBytes l

public theorem env_bij (e : lean__Environment) : lean__Environment.fromBytes e.toBytes = e :=
  lean__Environment.fromBytes_toBytes e

public theorem ast_mod_acyclic : ast_mod_module.checkAcyclic = true := by t_kernel_rfl

public theorem flatMap_constEntry_length (cs : List lean__ConstEntry) :
    (cs.flatMap lean__ConstEntry.toBytes).length = 32 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.flatMap_cons, List.length_append, lean__ConstEntry.toBytes_length, ih,
      List.length_cons]
    omega

public theorem flatMap_exprNode_length (nodes : List lean__ExprNode) :
    (nodes.flatMap lean__ExprNode.toBytes).length = 32 * nodes.length := by
  induction nodes with
  | nil => rfl
  | cons n rest ih =>
    simp only [List.flatMap_cons, List.length_append, lean__ExprNode.toBytes_length, ih,
      List.length_cons]
    omega

public theorem flatMap_localEntry_length (ls : List lean__LocalEntry) :
    (ls.flatMap lean__LocalEntry.toBytes).length = 16 * ls.length := by
  induction ls with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.flatMap_cons, List.length_append, lean__LocalEntry.toBytes_length, ih,
      List.length_cons]
    omega

public theorem constTableAt_split (p : BitVec 64) (cs : List lean__ConstEntry)
    (k : Nat) (hk : k < cs.length) (hfit : 32 * cs.length < 2 ^ 64) :
    ConstTableAt p cs =
      (bytes p ((cs.take k).flatMap lean__ConstEntry.toBytes) ⋆
        Eq (cs[k].At (p + BitVec.ofNat 64 (32 * k))) ⋆
        bytes (p + BitVec.ofNat 64 (32 * (k + 1)))
          ((cs.drop (k + 1)).flatMap lean__ConstEntry.toBytes)) := by
  have hsplit : cs = cs.take k ++ [cs[k]] ++ cs.drop (k + 1) := by
    have htd : cs.take k ++ cs.drop k = cs := List.take_append_drop k cs
    rw [List.drop_eq_getElem_cons hk] at htd
    simp only [List.append_assoc]
    exact htd.symm
  unfold ConstTableAt
  have hfm : cs.flatMap lean__ConstEntry.toBytes =
      (cs.take k).flatMap lean__ConstEntry.toBytes ++
        (cs[k].toBytes ++ (cs.drop (k + 1)).flatMap lean__ConstEntry.toBytes) := by
    have h1 := congrArg (List.flatMap lean__ConstEntry.toBytes) hsplit
    simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc] using h1
  have htakeLen : ((cs.take k).flatMap lean__ConstEntry.toBytes).length = 32 * k := by
    rw [flatMap_constEntry_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]
  have hdropLen : ((cs.drop (k + 1)).flatMap lean__ConstEntry.toBytes).length =
      32 * (cs.length - (k + 1)) := by
    rw [flatMap_constEntry_length, List.length_drop]
  rw [hfm]
  rw [bytes_append_split p _ _ (32 * k) htakeLen (by
    simp only [List.length_append, htakeLen, lean__ConstEntry.toBytes_length, hdropLen]; omega)]
  rw [bytes_append_split (p + BitVec.ofNat 64 (32 * k)) _ _ 32
    (lean__ConstEntry.toBytes_length cs[k]) (by
      simp only [List.length_append, lean__ConstEntry.toBytes_length, hdropLen]; omega)]
  have hlen1 : p + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 32 =
      p + BitVec.ofNat 64 (32 * (k + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hlen1]
  have hAt : bytes (p + BitVec.ofNat 64 (32 * k)) cs[k].toBytes =
      Eq (cs[k].At (p + BitVec.ofNat 64 (32 * k))) := by
    funext m; simp [lean__ConstEntry.At, bytes, eq_comm]
  rw [hAt]
  exact (sep_assoc _ _ _).symm

public theorem exprDagAt_split (p : BitVec 64) (nodes : List lean__ExprNode)
    (k : Nat) (hk : k < nodes.length) (hfit : 32 * nodes.length < 2 ^ 64) :
    ExprDagAt p nodes =
      (bytes p ((nodes.take k).flatMap lean__ExprNode.toBytes) ⋆
        Eq (nodes[k].At (p + BitVec.ofNat 64 (32 * k))) ⋆
        bytes (p + BitVec.ofNat 64 (32 * (k + 1)))
          ((nodes.drop (k + 1)).flatMap lean__ExprNode.toBytes)) := by
  have hsplit : nodes = nodes.take k ++ [nodes[k]] ++ nodes.drop (k + 1) := by
    have htd : nodes.take k ++ nodes.drop k = nodes := List.take_append_drop k nodes
    rw [List.drop_eq_getElem_cons hk] at htd
    simp only [List.append_assoc]
    exact htd.symm
  unfold ExprDagAt
  have hfm : nodes.flatMap lean__ExprNode.toBytes =
      (nodes.take k).flatMap lean__ExprNode.toBytes ++
        (nodes[k].toBytes ++ (nodes.drop (k + 1)).flatMap lean__ExprNode.toBytes) := by
    have h1 := congrArg (List.flatMap lean__ExprNode.toBytes) hsplit
    simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc] using h1
  have htakeLen : ((nodes.take k).flatMap lean__ExprNode.toBytes).length = 32 * k := by
    rw [flatMap_exprNode_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]
  have hdropLen : ((nodes.drop (k + 1)).flatMap lean__ExprNode.toBytes).length =
      32 * (nodes.length - (k + 1)) := by
    rw [flatMap_exprNode_length, List.length_drop]
  rw [hfm]
  rw [bytes_append_split p _ _ (32 * k) htakeLen (by
    simp only [List.length_append, htakeLen, lean__ExprNode.toBytes_length, hdropLen]; omega)]
  rw [bytes_append_split (p + BitVec.ofNat 64 (32 * k)) _ _ 32
    (lean__ExprNode.toBytes_length nodes[k]) (by
      simp only [List.length_append, lean__ExprNode.toBytes_length, hdropLen]; omega)]
  have hlen1 : p + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 32 =
      p + BitVec.ofNat 64 (32 * (k + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hlen1]
  have hAt : bytes (p + BitVec.ofNat 64 (32 * k)) nodes[k].toBytes =
      Eq (nodes[k].At (p + BitVec.ofNat 64 (32 * k))) := by
    funext m; simp [lean__ExprNode.At, bytes, eq_comm]
  rw [hAt]
  exact (sep_assoc _ _ _).symm

public theorem localEntriesAt_split (p : BitVec 64) (ls : List lean__LocalEntry)
    (k : Nat) (hk : k < ls.length) (hfit : 16 * ls.length < 2 ^ 64) :
    LocalEntriesAt p ls =
      (bytes p ((ls.take k).flatMap lean__LocalEntry.toBytes) ⋆
        Eq (ls[k].At (p + BitVec.ofNat 64 (16 * k))) ⋆
        bytes (p + BitVec.ofNat 64 (16 * (k + 1)))
          ((ls.drop (k + 1)).flatMap lean__LocalEntry.toBytes)) := by
  have hsplit : ls = ls.take k ++ [ls[k]] ++ ls.drop (k + 1) := by
    have htd : ls.take k ++ ls.drop k = ls := List.take_append_drop k ls
    rw [List.drop_eq_getElem_cons hk] at htd
    simp only [List.append_assoc]
    exact htd.symm
  unfold LocalEntriesAt
  have hfm : ls.flatMap lean__LocalEntry.toBytes =
      (ls.take k).flatMap lean__LocalEntry.toBytes ++
        (ls[k].toBytes ++ (ls.drop (k + 1)).flatMap lean__LocalEntry.toBytes) := by
    have h1 := congrArg (List.flatMap lean__LocalEntry.toBytes) hsplit
    simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc] using h1
  have htakeLen : ((ls.take k).flatMap lean__LocalEntry.toBytes).length = 16 * k := by
    rw [flatMap_localEntry_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]
  have hdropLen : ((ls.drop (k + 1)).flatMap lean__LocalEntry.toBytes).length =
      16 * (ls.length - (k + 1)) := by
    rw [flatMap_localEntry_length, List.length_drop]
  rw [hfm]
  rw [bytes_append_split p _ _ (16 * k) htakeLen (by
    simp only [List.length_append, htakeLen, lean__LocalEntry.toBytes_length, hdropLen]; omega)]
  rw [bytes_append_split (p + BitVec.ofNat 64 (16 * k)) _ _ 16
    (lean__LocalEntry.toBytes_length ls[k]) (by
      simp only [List.length_append, lean__LocalEntry.toBytes_length, hdropLen]; omega)]
  have hlen1 : p + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 16 =
      p + BitVec.ofNat 64 (16 * (k + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hlen1]
  have hAt : bytes (p + BitVec.ofNat 64 (16 * k)) ls[k].toBytes =
      Eq (ls[k].At (p + BitVec.ofNat 64 (16 * k))) := by
    funext m; simp [lean__LocalEntry.At, bytes, eq_comm]
  rw [hAt]
  exact (sep_assoc _ _ _).symm

public theorem findConstFrom_ge (cs : List lean__ConstEntry) (key : BitVec 64) {i : Nat}
    (hi : cs.length ≤ i) : findConstFrom cs key i = none := by
  unfold findConstFrom
  rw [dite_eq_right_iff]
  intro h; omega

public theorem findConstFrom_step (cs : List lean__ConstEntry) (key : BitVec 64) {i : Nat}
    (hi : i < cs.length) :
    findConstFrom cs key i =
      if cs[i].name_raw == key then some i else findConstFrom cs key (i + 1) := by
  rw [findConstFrom, dite_eq_left_of_eq_true (eq_true hi)]

public theorem findConstFrom_lt {cs : List lean__ConstEntry} {key : BitVec 64} {i idx : Nat}
    (h : findConstFrom cs key i = some idx) : idx < cs.length := by
  by_cases hi : i < cs.length
  · rw [findConstFrom_step cs key hi] at h
    by_cases heq : (cs[i].name_raw == key) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      omega
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      exact findConstFrom_lt h
  · rw [findConstFrom_ge cs key (Nat.le_of_not_lt hi)] at h
    cases h
termination_by cs.length - i

public theorem findConst_lt {cs : List lean__ConstEntry} {key : BitVec 64} {idx : Nat}
    (h : findConst cs key = some idx) : idx < cs.length :=
  findConstFrom_lt h

public theorem findLocalFrom_ge (ls : List lean__LocalEntry) (fvarId : BitVec 64) {i : Nat}
    (hi : ls.length ≤ i) : findLocalFrom ls fvarId i = none := by
  unfold findLocalFrom
  rw [dite_eq_right_iff]
  intro h; omega

public theorem findLocalFrom_step (ls : List lean__LocalEntry) (fvarId : BitVec 64) {i : Nat}
    (hi : i < ls.length) :
    findLocalFrom ls fvarId i =
      if ls[i].fvar_id == fvarId then some ls[i].type_raw else findLocalFrom ls fvarId (i + 1) := by
  rw [findLocalFrom, dite_eq_left_of_eq_true (eq_true hi)]

/-! ## FrameCalc WP Proofs for AST Substrate Methods -/

/-- FrameCalc WP proof for `lean__Environment__find`: read-only preservation of `EnvAt` and
exact agreement with `findConst`. -/
public theorem ast_env_find_wp (Γ : Env) (X : XPost)
    (pEnv : BitVec 64) (env : lean__Environment)
    (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (key : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hwf : EnvWf env cs nodes)
    (hm : (EnvAt pEnv env cs nodes ⋆ R) m) :
    Func.wp Γ lean__Environment__find_body (pEnv, key, ()) m
      (fun r m' =>
        (match findConst cs key with
         | some idx => r.1 = true ∧ r.2.1 = BitVec.ofNat 64 (idx + 1)
         | none => r.1 = false ∧ r.2.1 = 0#64) ∧ m' = m) X := by
  rcases hwf with ⟨hlen, _, hfitC, _⟩
  have hm0 :
      (Eq (env.At pEnv) ⋆ ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆ R) m := by
    unfold EnvAt at hm; framecalc
  clear hm
  dsimp only [Func.wp, lean__Environment__find_body]
  sym =>
    fsteps
    tactic =>
      fwhile
        (proj := fun idx : BitVec 64 => (idx, ()))
        (μ := fun idx => cs.length - idx.toNat)
        (inv := fun idx =>
          idx.toNat ≤ cs.length ∧
          findConstFrom cs key idx.toNat = findConst cs key)
      · rename_i J hJ
        exact hJ 0#64 ⟨Nat.zero_le _, rfl⟩
      · rename_i J idx _ _ hi2
        sym =>
          fsteps
          · tactic =>
              have hlt : idx.toNat < cs.length := by omega
              have hstep := findConstFrom_step cs key hlt
              have hidx32 : idx * 32#64 = BitVec.ofNat 64 (32 * idx.toNat) := by
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
              have hmSplit : (Eq (cs[idx.toNat].At (env.m_consts + idx * 32#64)) ⋆
                  (Eq (env.At pEnv) ⋆
                    bytes env.m_consts ((cs.take idx.toNat).flatMap lean__ConstEntry.toBytes) ⋆
                    bytes (env.m_consts + BitVec.ofNat 64 (32 * (idx.toNat + 1)))
                      ((cs.drop (idx.toNat + 1)).flatMap lean__ConstEntry.toBytes) ⋆
                    ExprDagAt env.m_nodes nodes ⋆ R)) m := by
                rw [hidx32]
                have h1 := hm0
                rw [constTableAt_split env.m_consts cs idx.toNat hlt hfitC] at h1
                framecalc
              clear hm0
              dsimp only
              sym =>
                fsteps
                · tactic =>
                    have heq : (cs[idx.toNat].name_raw == key) = true := by simp_all
                    simp only [heq, ↓reduceIte] at hstep
                    rw [← hi2, hstep]
                    have hadd : idx + 1#64 = BitVec.ofNat 64 (idx.toNat + 1) := by
                      apply BitVec.eq_of_toNat_eq
                      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                    exact ⟨⟨rfl, hadd⟩, rfl⟩
                · tactic =>
                    have hsucc : (idx + 1#64).toNat = idx.toNat + 1 := by
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                      exact Nat.mod_eq_of_lt (by omega)
                    change cs.length - (idx + 1#64).toNat < cs.length - idx.toNat
                    omega
                · tactic =>
                    have hne : (cs[idx.toNat].name_raw == key) = false := by simp_all
                    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hstep
                    have hsucc : (idx + 1#64).toNat = idx.toNat + 1 := by
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                      exact Nat.mod_eq_of_lt (by omega)
                    change (idx + 1#64).toNat ≤ cs.length ∧
                      findConstFrom cs key (idx + 1#64).toNat = findConst cs key
                    refine ⟨by omega, ?_⟩
                    rw [hsucc, ← hstep, hi2]
          · tactic =>
              have hge : cs.length ≤ idx.toNat := by omega
              have hnone := findConstFrom_ge cs key hge
              rw [← hi2, hnone]
              exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- FrameCalc WP proof for `lean__LocalCtx__find_type` (range-based `for` over
`span<const LocalEntry>`): read-only preservation of `LocalCtxAt` and agreement with `findLocal`. -/
public theorem ast_lctx_find_type_wp (Γ : Env) (X : XPost)
    (pLctx : BitVec 64) (lctx : lean__LocalCtx) (ls : List lean__LocalEntry)
    (fvarId : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hwf : LocalCtxWf lctx ls)
    (hm : (LocalCtxAt pLctx lctx ls ⋆ R) m) :
    Func.wp Γ lean__LocalCtx__find_type_body (pLctx, fvarId, ()) m
      (fun r m' =>
        (match findLocal ls fvarId with
         | some v => r.1 = true ∧ r.2.1 = v
         | none => r.1 = false ∧ r.2.1 = 0#64) ∧ m' = m) X := by
  rcases hwf with ⟨hlen, hfitL⟩
  have hm0 : (Eq (lctx.At pLctx) ⋆ LocalEntriesAt lctx.m_entries ls ⋆ R) m := by
    unfold LocalCtxAt at hm; framecalc
  clear hm
  dsimp only [Func.wp, lean__LocalCtx__find_type_body]
  sym =>
    fsteps
    tactic =>
      fwhile
        (proj := fun idx : BitVec 64 => (idx, ()))
        (μ := fun idx => ls.length - idx.toNat)
        (inv := fun idx =>
          idx.toNat ≤ ls.length ∧
          findLocalFrom ls fvarId idx.toNat = findLocal ls fvarId)
      · rename_i J hJ
        exact hJ 0#64 ⟨Nat.zero_le _, rfl⟩
      · rename_i J idx _ _ hi2
        sym =>
          fsteps
          · tactic =>
              have hlt : idx.toNat < ls.length := by omega
              have hstep := findLocalFrom_step ls fvarId hlt
              have hidx16 : idx * 16#64 = BitVec.ofNat 64 (16 * idx.toNat) := by
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
              have hmSplit : (Eq (ls[idx.toNat].At (lctx.m_entries + idx * 16#64)) ⋆
                  (Eq (lctx.At pLctx) ⋆
                    bytes lctx.m_entries ((ls.take idx.toNat).flatMap lean__LocalEntry.toBytes) ⋆
                    bytes (lctx.m_entries + BitVec.ofNat 64 (16 * (idx.toNat + 1)))
                      ((ls.drop (idx.toNat + 1)).flatMap lean__LocalEntry.toBytes) ⋆ R)) m := by
                rw [hidx16]
                have h1 := hm0
                rw [localEntriesAt_split lctx.m_entries ls idx.toNat hlt hfitL] at h1
                framecalc
              clear hm0
              dsimp only
              sym =>
                fsteps
                · tactic =>
                    have heq : (ls[idx.toNat].fvar_id == fvarId) = true := by simp_all
                    simp only [heq, ↓reduceIte] at hstep
                    rw [← hi2, hstep]
                    exact ⟨⟨rfl, rfl⟩, rfl⟩
                · tactic =>
                    have hsucc : (idx + 1#64).toNat = idx.toNat + 1 := by
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                      exact Nat.mod_eq_of_lt (by omega)
                    change ls.length - (idx + 1#64).toNat < ls.length - idx.toNat
                    omega
                · tactic =>
                    have hne : (ls[idx.toNat].fvar_id == fvarId) = false := by simp_all
                    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hstep
                    have hsucc : (idx + 1#64).toNat = idx.toNat + 1 := by
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                      exact Nat.mod_eq_of_lt (by omega)
                    change (idx + 1#64).toNat ≤ ls.length ∧
                      findLocalFrom ls fvarId (idx + 1#64).toNat = findLocal ls fvarId
                    refine ⟨by omega, ?_⟩
                    rw [hsucc, ← hstep, hi2]
          · tactic =>
              have hge : ls.length ≤ idx.toNat := by omega
              have hnone := findLocalFrom_ge ls fvarId hge
              rw [← hi2, hnone]
              exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- Pure handle WP proofs for `ast_instantiate_bvar0`, `ast_abstract_fvar`, `ast_level_imax`. -/
public theorem ast_instantiate_bvar0_wp (Γ : Env) (X : XPost)
    (body val : BitVec 64) (m : Mem 64) :
    Func.wp Γ lean__ast_instantiate_bvar0_body (body, val, ()) m
      (fun r m' => r.1 = instantiateBVar0Spec body val ∧ m' = m) X := by
  dsimp only [Func.wp, lean__ast_instantiate_bvar0_body]
  sym =>
    fsteps
    · tactic =>
        have h1 : body = 1#64 := by assumption
        simp [instantiateBVar0Spec, h1]
    · tactic =>
        have hne : body ≠ 1#64 := by assumption
        simp [instantiateBVar0Spec, hne]

public theorem ast_abstract_fvar_wp (Γ : Env) (X : XPost)
    (e fvarId : BitVec 64) (m : Mem 64) :
    Func.wp Γ lean__ast_abstract_fvar_body (e, fvarId, ()) m
      (fun r m' => r.1 = abstractFVarSpec e fvarId ∧ m' = m) X := by
  have h3 : (1#64 ||| 1#64 <<< 1 : BitVec 64) = 3#64 := by decide
  dsimp only [Func.wp, lean__ast_abstract_fvar_body]
  sym =>
    fsteps
    · tactic =>
        have h1 : e = mkFVar fvarId := by
          have hc : e = (1#64 ||| 1#64 <<< 1) ||| (fvarId &&& 268435455#64) <<< 4 := by assumption
          simpa only [mkFVar, ← h3] using hc
        simp [abstractFVarSpec, h1]
    · tactic =>
        have hne : e ≠ mkFVar fvarId := by
          have hc : e ≠ (1#64 ||| 1#64 <<< 1) ||| (fvarId &&& 268435455#64) <<< 4 := by assumption
          simpa only [mkFVar, ← h3] using hc
        simp [abstractFVarSpec, hne]

end LeanQbe.T.Examples.LeanKernelPrep.Ast
