/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.WP
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.Replace
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Frontend.C0.Cpp.Lower
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import Lean
meta import Lean.Elab.Command
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Module
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
meta import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
meta import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
meta import LeanQbe.T.Examples.LeanKernel.Core.Name
meta import LeanQbe.T.Examples.LeanKernel.Core.Level
meta import LeanQbe.T.Examples.LeanKernel.Core.Expr
meta import LeanQbe.T.Examples.LeanKernel.Core.Replace
meta import LeanQbe.T.Examples.LeanKernel.Env.Decl
meta import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
meta import LeanQbe.T.Examples.LeanKernel.Env.Environment

/-!
# LeanKernel Wave 4a.0 `c0++1` (`contextParam`) Contract Freeze & Prelude (`Env/C0pp1Prelude`)

Architecture-free (`0` ISA imports, `0` `Accel/` imports, `0` `TypeChecker` imports, `<= std3`)
foundation header, elaboration macro module, and 1-function outlined cleanup utility
(`lkC0pp1Util_fns`: `lk_env_erase_vec`) shared across all Wave 4a.1 shards (`W4-1`..`W4-4`):
1. **Elaboration Macros (`lk_c0pp1!`, `lk_c0pp1_cyclic!`, `elabLkC0pp1`)**:
   - Invokes `elabCpp0Module` with `forceExpose := true`, `emitWf := true`, `pruneInline := true`,
     and `contextParam? := some { name := "__lk_rt", tyStr := "LkRuntime *" }` (working around
     `cpp0_decl!`/`cpp0_file!` dropping `expose := true`).
2. **Header Guard Isolation (`cpp0_header! "lk_c0pp1_prelude.hpp"`)**:
   - Defines `LK_CORE_CPP_HPP` and `LK_DECL_CPP_HPP` before any transitive include so
     `namespace lean`'s `expr`/`name`/`level`/`constant_info`/`declaration` are unconditionally
     the `contextParam`-owning `lk_dec(__lk_rt, ...)` 8-byte `.regHandle` classes.
3. **Dual-Layer 8B `.regHandle` Value Hierarchy (`namespace lean`)**:
   - Zero-RC borrowed views (`needsDtor = false`, `0 lk_inc`/`0 lk_dec`): `bobj`, `blist`,
     `bname`, `blevel`, `bexpr`, `binduct_val`, `bctor_val`, `brec_rule`, `brec_val`, `bcinfo`,
     `bind_type`, `bdecl` with exact Lean `4.38.0` accessors.
   - Owned 8B `.regHandle` RAII handles (branchless `~owned_obj() { lk_dec(__lk_rt, m_obj); }`):
     `owned_obj` -> `obj`, `name`, `level`, `expr`, `constant_info`, `declaration`, `obj_list`.
4. **`KernelErr` (`u32`) & `adopt_*` Helpers**:
   - Supports `expected<expr, KernelErr>`, `expected<optional<expr>, KernelErr>`,
     `expected<bool, KernelErr>`, `expected<u32, KernelErr>`, `expected<void, KernelErr>` + `TRY`
     / `TRY_VOID`.
5. **`.sroa` RAII Helpers (`0 stackalloc`, `0 m_rt`, `0` inlined dtor loops)**:
   - `ExprPair` (`16B`), `NamePair` (`16B`), `ScopedLctxCtx` (`24B`, enabled when `lk_local_ctx.hpp`
     is included first), `ScopedObjVec` (`24B`), `ScopedU64Vec` (`24B`), `ScopedAxiomDecls`
     (`24B`), `ScopedEnvRollback` (`32B`).
6. **`lean::replace_expr(bexpr e, Fn fn, bool use_cache)`**:
   - `contextParam`-native template over `Core/Replace.lean`'s `LkReplaceCache` &
     `lk_expr_update_*` taking `3 + k` slots (`k <= 3` captures under the 6-slot C0 ABI cap).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp

-- Architecture, Accel, & TypeChecker isolation guard: 0 ISA / 0 Accel / 0 TypeChecker imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.TypeChecker"
  if !bad.isEmpty then
    throwError "Env.C0pp1Prelude leaked forbidden imports: {bad.toList}"

public section

/-- Canonical `c0++1` elaboration helper expanding to `elabCpp0Module` with
`forceExpose := true`, `emitWf := true`, `pruneInline := true`, and
`contextParam? := some { name := "__lk_rt", tyStr := "LkRuntime *" }`
(working around `cpp0_decl!`/`cpp0_file!` dropping `expose := true`). -/
scoped macro "elabLkC0pp1 " pfx:term:max src:term:max : term =>
  `(LeanQbe.T.Frontend.C0.Cpp.elabCpp0Module (some $pfx) $src
      (forceExpose := true) (emitWf := true) (pruneInline := true)
      (contextParam? := some { name := "__lk_rt", tyStr := "LkRuntime *" }))

scoped macro "elabLkC0pp1 " pfx:term:max src:term:max c:term:max : term =>
  `(LeanQbe.T.Frontend.C0.Cpp.elabCpp0Module (some $pfx) $src
      (forceExpose := true) (emitWf := true) (pruneInline := true) (cyclic := $c)
      (contextParam? := some { name := "__lk_rt", tyStr := "LkRuntime *" }))

scoped macro "elabLkC0pp1 " pfx:term:max src:term:max " (" &"cyclic" " := " c:term ")" : term =>
  `(LeanQbe.T.Frontend.C0.Cpp.elabCpp0Module (some $pfx) $src
      (forceExpose := true) (emitWf := true) (pruneInline := true) (cyclic := $c)
      (contextParam? := some { name := "__lk_rt", tyStr := "LkRuntime *" }))

scoped macro "elabLkC0pp1 " pfx:term:max src:term:max " (" &"cyclic" " := " c:term ")"
    " (" &"forceCompact" " := " fc:term ")" : term =>
  `(LeanQbe.T.Frontend.C0.Cpp.elabCpp0Module (some $pfx) $src
      (forceExpose := true) (emitWf := true) (pruneInline := true)
      (cyclic := $c) (forceCompact := $fc)
      (contextParam? := some { name := "__lk_rt", tyStr := "LkRuntime *" }))

scoped macro "lk_c0pp1! " pfx:ident src:str : command =>
  `(run_cmd
      LeanQbe.T.Frontend.C0.Cpp.elabCpp0Module (some $(Lean.quote pfx.getId)) $src
        (forceExpose := true) (emitWf := true) (pruneInline := true)
        (contextParam? := some { name := "__lk_rt", tyStr := "LkRuntime *" }))

scoped macro "lk_c0pp1_cyclic! " pfx:ident src:str : command =>
  `(run_cmd
      LeanQbe.T.Frontend.C0.Cpp.elabCpp0Module (some $(Lean.quote pfx.getId)) $src
        (forceExpose := true) (emitWf := true) (pruneInline := true) (cyclic := true)
        (contextParam? := some { name := "__lk_rt", tyStr := "LkRuntime *" }))

scoped macro "lk_c0pp1_src! " pfx:ident src:term : command =>
  `(run_cmd
      LeanQbe.T.Frontend.C0.Cpp.elabCpp0Module (some $(Lean.quote pfx.getId)) $src
        (forceExpose := true) (emitWf := true) (pruneInline := true)
        (contextParam? := some { name := "__lk_rt", tyStr := "LkRuntime *" }))

scoped macro "lk_c0pp1_cyclic_src! " pfx:ident src:term : command =>
  `(run_cmd
      LeanQbe.T.Frontend.C0.Cpp.elabCpp0Module (some $(Lean.quote pfx.getId)) $src
        (forceExpose := true) (emitWf := true) (pruneInline := true) (cyclic := true)
        (contextParam? := some { name := "__lk_rt", tyStr := "LkRuntime *" }))

end

public section

cpp0_header! "lk_c0pp1_prelude.hpp" "
#ifndef LK_C0PP1_PRELUDE_HPP
#define LK_C0PP1_PRELUDE_HPP

/* Isolate from legacy anchored `lk_core_cpp.hpp` / `lk_decl_cpp.hpp` BEFORE any transitive
   include (`lk_for_each.hpp`, `lk_replace_cpp.hpp`) can pull them in. */
#ifndef LK_CORE_CPP_HPP
#define LK_CORE_CPP_HPP
#endif
#ifndef LK_DECL_CPP_HPP
#define LK_DECL_CPP_HPP
#endif

#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_object_ref.hpp\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_replace.h\"
#include \"lk_decl.h\"
#include \"lk_env.h\"

#if !defined(LK_INDUCTIVE_HPP) && !defined(LK_OBJ_VEC_POD_DEFINED)
#define LK_OBJ_VEC_POD_DEFINED
struct LkIndObjVec {
  u64 *data;
  u64  size;
  u64  cap;
};
static_assert(sizeof(LkIndObjVec) == 24ULL, \"LkIndObjVec must be 24 bytes\");
#endif

extern \"C\" {
  /* Allocator / Runtime / MpzBridge */
  u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
  void c0_mheap_free(C0MultiHeap *mh, u64 p);
  u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
  u64 lk_box(u64 n);
  u64 lk_unbox(u64 o);
  u32 lk_ctor_get_uint8(u64 o, u32 off);
  u64 lk_nat_to_u64_sat(u64 o);

  /* Core: Name / Level / List / Expr */
  u64 lk_name_hash(u64 n);
  u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
  u64 lk_name_get_root(u64 n);
  u64 lk_list_nil(void);
  u64 lk_list_head(u64 l);
  u64 lk_list_tail(u64 l);
  u64 lk_list_length(u64 xs);
  u64 lk_level_data(u64 u);
  u64 lk_level_hash(u64 u);
  u32 lk_level_has_mvar(u64 u);
  u32 lk_level_has_param(u64 u);
  u32 lk_level_is_one(u64 u);
  u64 lk_expr_data(u64 e);
  u32 lk_expr_hash(u64 e);
  u32 lk_expr_approx_depth(u64 e);
  u32 lk_expr_has_fvar(u64 e);
  u32 lk_expr_has_expr_mvar(u64 e);
  u32 lk_expr_has_level_mvar(u64 e);
  u32 lk_expr_has_level_param(u64 e);
  u32 lk_expr_has_mvar(u64 e);
  u64 lk_expr_loose_bvar_range(u64 e);
  u32 lk_expr_has_loose_bvars(u64 e);
  u32 lk_expr_binder_info(u64 e);
  u32 lk_expr_let_nondep(u64 e);
  u32 lk_expr_is_atomic(u64 e);
  u64 lk_expr_get_app_fn(u64 e);
  u64 lk_expr_get_app_num_args(u64 e);
  u64 lk_expr_consume_type_annotations(u64 e);

  /* Core: Replace */
  u32 lk_is_likely_unshared(u64 e);
  void lk_rep_cache_init(LkReplaceCache *c);
  u64 lk_rep_cache_lookup(LkReplaceCache *c, u64 key, u32 off);
  u64 lk_rep_cache_insert(LkRuntime *rt, LkReplaceCache *c, u64 key, u32 off, u64 val);
  void lk_rep_cache_destroy(LkRuntime *rt, LkReplaceCache *c);
  u64 lk_expr_update_app(LkRuntime *rt, u64 orig, u64 nfn, u64 narg);
  u64 lk_expr_update_lam(LkRuntime *rt, u64 orig, u64 nty, u64 nbody);
  u64 lk_expr_update_forall(LkRuntime *rt, u64 orig, u64 nty, u64 nbody);
  u64 lk_expr_update_let(LkRuntime *rt, u64 orig, u64 nty, u64 nval, u64 nbody);
  u64 lk_expr_update_mdata(LkRuntime *rt, u64 orig, u64 ne);
  u64 lk_expr_update_proj(LkRuntime *rt, u64 orig, u64 ne);

  /* Env: Decl (Lean 4.38.0 accessors) */
  u64 lk_cval_name(u64 cv);
  u64 lk_cval_lparams(u64 cv);
  u64 lk_cval_type(u64 cv);
  u64 lk_induct_val_nparams(u64 v);
  u64 lk_induct_val_nindices(u64 v);
  u64 lk_induct_val_all(u64 v);
  u64 lk_induct_val_ctors(u64 v);
  u64 lk_induct_val_nnested(u64 v);
  u32 lk_induct_val_is_rec(u64 v);
  u32 lk_induct_val_is_unsafe(u64 v);
  u32 lk_induct_val_is_impredicative(u64 v);
  u32 lk_induct_val_is_k(u64 v);
  u32 lk_induct_val_has_projections(u64 v);
  u32 lk_induct_val_has_eta(u64 v);
  u32 lk_induct_val_has_large_elim(u64 v);
  u64 lk_induct_val_num_ctors(u64 v);
  u32 lk_induct_val_is_non_rec_structure(u64 v);
  u64 lk_ctor_val_induct(u64 v);
  u64 lk_ctor_val_cidx(u64 v);
  u64 lk_ctor_val_nparams(u64 v);
  u64 lk_ctor_val_nfields(u64 v);
  u32 lk_ctor_val_is_unsafe(u64 v);
  u64 lk_rec_rule_ctor(u64 r);
  u64 lk_rec_rule_nfields(u64 r);
  u64 lk_rec_rule_rhs(u64 r);
  u64 lk_rec_val_all(u64 v);
  u64 lk_rec_val_nparams(u64 v);
  u64 lk_rec_val_nindices(u64 v);
  u64 lk_rec_val_nmotives(u64 v);
  u64 lk_rec_val_nminors(u64 v);
  u64 lk_rec_val_rules(u64 v);
  u32 lk_rec_val_k(u64 v);
  u32 lk_rec_val_is_unsafe(u64 v);
  u64 lk_rec_val_get_first_minor_idx(u64 v);
  u64 lk_rec_val_get_first_index_idx(u64 v);
  u64 lk_rec_val_get_major_idx(u64 v);
  u64 lk_rec_val_get_major_induct(u64 v);
  u32 lk_cinfo_kind(u64 ci);
  u64 lk_cinfo_val(u64 ci);
  u64 lk_cinfo_name(u64 ci);
  u64 lk_cinfo_lparams(u64 ci);
  u64 lk_cinfo_type(u64 ci);
  u64 lk_cinfo_num_lparams(u64 ci);
  u32 lk_cinfo_has_value(u64 ci, u32 allow_opaque);
  u64 lk_cinfo_value_or_null(u64 ci, u32 allow_opaque);
  u64 lk_cinfo_hints(u64 ci);
  u32 lk_cinfo_is_unsafe(u64 ci);
  u32 lk_cinfo_is_partial(u64 ci);
  u32 lk_cinfo_is_ax(u64 ci);
  u32 lk_cinfo_is_defn(u64 ci);
  u32 lk_cinfo_is_thm(u64 ci);
  u32 lk_cinfo_is_opaque(u64 ci);
  u32 lk_cinfo_is_quot(u64 ci);
  u32 lk_cinfo_is_induct(u64 ci);
  u32 lk_cinfo_is_ctor(u64 ci);
  u32 lk_cinfo_is_rec(u64 ci);
  u64 lk_indtype_name(u64 it);
  u64 lk_indtype_type(u64 it);
  u64 lk_indtype_ctors(u64 it);
  u32 lk_indtype_is_impredicative(u64 it);
  u32 lk_indtype_is_k(u64 it);
  u32 lk_indtype_has_projections(u64 it);
  u32 lk_indtype_has_eta(u64 it);
  u32 lk_indtype_has_large_elim(u64 it);
  u32 lk_decl_kind(u64 d);
  u64 lk_decl_val(u64 d);
  u32 lk_decl_is_unsafe(u64 d);
  u32 lk_decl_is_unsafe_induct(u64 d);
  u64 lk_decl_induct_lparams(u64 d);
  u64 lk_decl_induct_nparams(u64 d);
  u64 lk_decl_induct_types(u64 d);

  /* Env / Outlined `.sroa` cleanup helpers (0 inline loop bloat in dtors) */
  u32 lk_env_erase(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 name);
  void lk_env_erase_vec(LkRuntime *rt, BiPool *pool, LkEnv *env, LkIndObjVec *names);
  void lk_tc_obj_vec_free(LkRuntime *rt, u64 *data, u64 size);
  void lk_tc_u64_vec_free(C0MultiHeap *mh, u64 *data);
  u64 lk_tc_vec_next_cap(u64 cap, u64 want);
  u64 lk_tc_u64_vec_alloc(C0MultiHeap *mh, u64 *data, u64 n);
  u64 lk_tc_u64_vec_fill_fwd(u64 e, u64 *data, u64 n);
  u64 lk_tc_u64_vec_fill_rev(u64 e, u64 *data, u64 n);
}

namespace lean {

/* ---- 1. Canonical Error Code Type ---- */

using KernelErr = u32;
static constexpr KernelErr KERR_OK = 0u;
static constexpr KernelErr KERR_OOM = 15u;
static constexpr KernelErr KERR_IND_OOM = 1u;

/* Forward declarations for `.to_owned()` on borrowed views */
class obj;
class name;
class level;
class expr;
class constant_info;
class declaration;
class obj_list;

/* ---- 2. Zero-RC Borrowed 8-Byte `.regHandle` Views (`needsDtor = false`) ---- */

class bobj {
private:
  u64 m_obj;
public:
  inline bobj() : m_obj(0ULL) {}
  inline bobj(u64 o) : m_obj(o) {}
  inline u64 raw(void) const { return m_obj; }
  inline u64 inc_raw(void) const { lk_inc(m_obj); return m_obj; }
  inline bool is_null(void) const { return m_obj == 0ULL; }
  inline bool is_scalar(void) const { return lk_is_scalar(m_obj) != 0u; }
  inline bool is_exclusive(void) const { return lk_is_exclusive(m_obj) != 0u; }
  inline bool is_shared(void) const { return lk_is_shared(m_obj) != 0u; }
  inline bool is_persistent(void) const { return lk_is_persistent(m_obj) != 0u; }
  inline u32 tag(void) const { return lk_obj_tag(m_obj); }
  inline bobj ctor_get(u32 i) const { return bobj(lk_ctor_get(m_obj, i)); }
  inline bool is_eqp(bobj o) const { return m_obj == o.m_obj; }
  inline obj to_owned(void) const;
};

class blist {
private:
  u64 m_obj;
public:
  inline blist() : m_obj(LK_LIST_NIL) {}
  inline blist(u64 o) : m_obj(o) {}
  inline u64 raw(void) const { return m_obj; }
  inline u64 inc_raw(void) const { lk_inc(m_obj); return m_obj; }
  inline bool is_null(void) const { return m_obj == 0ULL; }
  inline bool is_nil(void) const { return (m_obj & LK_SCALAR_MASK) != 0ULL; }
  inline bool is_cons(void) const { return m_obj != 0ULL && (m_obj & LK_SCALAR_MASK) == 0ULL; }
  inline bobj head(void) const { return bobj(lk_list_head(m_obj)); }
  inline u64 head_raw(void) const { return lk_list_head(m_obj); }
  inline blist tail(void) const { return blist(lk_list_tail(m_obj)); }
  inline u64 length(void) const { return lk_list_length(m_obj); }
  inline bool is_eqp(blist o) const { return m_obj == o.m_obj; }
  inline obj_list to_owned(void) const;
};

class bname {
private:
  u64 m_obj;
public:
  inline bname() : m_obj(LK_NAME_ANON) {}
  inline bname(u64 o) : m_obj(o) {}
  inline u64 raw(void) const { return m_obj; }
  inline u64 inc_raw(void) const { lk_inc(m_obj); return m_obj; }
  inline bool is_null(void) const { return m_obj == 0ULL; }
  inline bool is_anonymous(void) const { return (m_obj & LK_SCALAR_MASK) != 0ULL; }
  inline bool is_string(void) const {
    return m_obj != 0ULL && (m_obj & LK_SCALAR_MASK) == 0ULL &&
           lk_obj_tag(m_obj) == LK_NAME_TAG_STR;
  }
  inline bool is_numeral(void) const {
    return m_obj != 0ULL && (m_obj & LK_SCALAR_MASK) == 0ULL &&
           lk_obj_tag(m_obj) == LK_NAME_TAG_NUM;
  }
  inline u64 hash(void) const { return lk_name_hash(m_obj); }
  inline bool eq(BiPool *pool, bname other) const {
    return m_obj == other.m_obj || lk_name_eq(pool, m_obj, other.m_obj) != 0u;
  }
  inline bname prefix(void) const {
    return (m_obj == 0ULL || (m_obj & LK_SCALAR_MASK) != 0ULL)
      ? bname(m_obj) : bname(lk_ctor_get(m_obj, 0u));
  }
  inline bobj str_part(void) const { return bobj(lk_ctor_get(m_obj, 1u)); }
  inline bname root(void) const { return bname(lk_name_get_root(m_obj)); }
  inline bool is_eqp(bname o) const { return m_obj == o.m_obj; }
  inline name to_owned(void) const;
};

class blevel {
private:
  u64 m_obj;
public:
  inline blevel() : m_obj(LK_LEVEL_ZERO) {}
  inline blevel(u64 o) : m_obj(o) {}
  inline u64 raw(void) const { return m_obj; }
  inline u64 inc_raw(void) const { lk_inc(m_obj); return m_obj; }
  inline bool is_null(void) const { return m_obj == 0ULL; }
  inline bool is_zero(void) const { return (m_obj & LK_SCALAR_MASK) != 0ULL; }
  inline bool is_one(void) const { return lk_level_is_one(m_obj) != 0u; }
  inline u32 kind(void) const { return lk_obj_tag(m_obj); }
  inline u64 data(void) const { return lk_level_data(m_obj); }
  inline u64 hash(void) const { return lk_level_hash(m_obj); }
  inline bool has_mvar(void) const { return lk_level_has_mvar(m_obj) != 0u; }
  inline bool has_param(void) const { return lk_level_has_param(m_obj) != 0u; }
  inline bool is_eqp(blevel o) const { return m_obj == o.m_obj; }
  inline level to_owned(void) const;
};

class bexpr {
private:
  u64 m_obj;
public:
  inline bexpr() : m_obj(0ULL) {}
  inline bexpr(u64 o) : m_obj(o) {}
  inline u64 raw(void) const { return m_obj; }
  inline u64 inc_raw(void) const { lk_inc(m_obj); return m_obj; }
  inline bool is_null(void) const { return m_obj == 0ULL; }
  inline bool is_eqp(bexpr o) const { return m_obj == o.m_obj; }
  inline u32 kind(void) const { return lk_obj_tag(m_obj); }
  inline bool is_bvar(void) const { return kind() == LK_EXPR_BVAR; }
  inline bool is_fvar(void) const { return kind() == LK_EXPR_FVAR; }
  inline bool is_mvar(void) const { return kind() == LK_EXPR_MVAR; }
  inline bool is_sort(void) const { return kind() == LK_EXPR_SORT; }
  inline bool is_const(void) const { return kind() == LK_EXPR_CONST; }
  inline bool is_app(void) const { return kind() == LK_EXPR_APP; }
  inline bool is_lambda(void) const { return kind() == LK_EXPR_LAM; }
  inline bool is_pi(void) const { return kind() == LK_EXPR_FORALLE; }
  inline bool is_binding(void) const {
    u32 k = kind();
    return k == LK_EXPR_LAM || k == LK_EXPR_FORALLE;
  }
  inline bool is_let(void) const { return kind() == LK_EXPR_LETE; }
  inline bool is_lit(void) const { return kind() == LK_EXPR_LIT; }
  inline bool is_mdata(void) const { return kind() == LK_EXPR_MDATA; }
  inline bool is_proj(void) const { return kind() == LK_EXPR_PROJ; }
  inline bool is_atomic(void) const { return lk_expr_is_atomic(m_obj) != 0u; }
  inline u64 data(void) const { return lk_expr_data(m_obj); }
  inline u32 hash(void) const { return lk_expr_hash(m_obj); }
  inline u32 approx_depth(void) const { return lk_expr_approx_depth(m_obj); }
  inline bool has_fvar(void) const { return lk_expr_has_fvar(m_obj) != 0u; }
  inline bool has_expr_mvar(void) const { return lk_expr_has_expr_mvar(m_obj) != 0u; }
  inline bool has_level_mvar(void) const { return lk_expr_has_level_mvar(m_obj) != 0u; }
  inline bool has_level_param(void) const { return lk_expr_has_level_param(m_obj) != 0u; }
  inline bool has_mvar(void) const { return lk_expr_has_mvar(m_obj) != 0u; }
  inline u64 loose_bvar_range(void) const { return lk_expr_loose_bvar_range(m_obj); }
  inline bool has_loose_bvars(void) const { return lk_expr_has_loose_bvars(m_obj) != 0u; }
  inline u32 binder_info(void) const { return lk_expr_binder_info(m_obj); }
  inline bool let_nondep(void) const { return lk_expr_let_nondep(m_obj) != 0u; }
  inline u64 bvar_idx(void) const { return lk_ctor_get(m_obj, 0u); }
  inline bname fvar_name(void) const { return bname(lk_ctor_get(m_obj, 0u)); }
  inline bname mvar_name(void) const { return bname(lk_ctor_get(m_obj, 0u)); }
  inline blevel sort_level(void) const { return blevel(lk_ctor_get(m_obj, 0u)); }
  inline bname const_name(void) const { return bname(lk_ctor_get(m_obj, 0u)); }
  inline blist const_levels(void) const { return blist(lk_ctor_get(m_obj, 1u)); }
  inline bexpr app_fn(void) const { return bexpr(lk_ctor_get(m_obj, 0u)); }
  inline bexpr app_arg(void) const { return bexpr(lk_ctor_get(m_obj, 1u)); }
  inline bname binding_name(void) const { return bname(lk_ctor_get(m_obj, 0u)); }
  inline bexpr binding_domain(void) const { return bexpr(lk_ctor_get(m_obj, 1u)); }
  inline bexpr binding_body(void) const { return bexpr(lk_ctor_get(m_obj, 2u)); }
  inline bname let_name(void) const { return bname(lk_ctor_get(m_obj, 0u)); }
  inline bexpr let_type(void) const { return bexpr(lk_ctor_get(m_obj, 1u)); }
  inline bexpr let_value(void) const { return bexpr(lk_ctor_get(m_obj, 2u)); }
  inline bexpr let_body(void) const { return bexpr(lk_ctor_get(m_obj, 3u)); }
  inline bobj lit_val(void) const { return bobj(lk_ctor_get(m_obj, 0u)); }
  inline bobj mdata_data(void) const { return bobj(lk_ctor_get(m_obj, 0u)); }
  inline bexpr mdata_expr(void) const { return bexpr(lk_ctor_get(m_obj, 1u)); }
  inline bname proj_sname(void) const { return bname(lk_ctor_get(m_obj, 0u)); }
  inline u64 proj_idx_raw(void) const { return lk_ctor_get(m_obj, 1u); }
  inline bexpr proj_expr(void) const { return bexpr(lk_ctor_get(m_obj, 2u)); }
  inline bexpr get_app_fn(void) const { return bexpr(lk_expr_get_app_fn(m_obj)); }
  inline u64 get_app_num_args(void) const { return lk_expr_get_app_num_args(m_obj); }
  inline bexpr consume_type_annotations(void) const {
    return bexpr(lk_expr_consume_type_annotations(m_obj));
  }
  inline expr to_owned(void) const;
};

class binduct_val {
private:
  u64 m_obj;
public:
  inline binduct_val() : m_obj(0ULL) {}
  inline binduct_val(u64 o) : m_obj(o) {}
  inline u64 raw(void) const { return m_obj; }
  inline bool is_null(void) const { return m_obj == 0ULL; }
  inline bool is_eqp(binduct_val o) const { return m_obj == o.m_obj; }
  inline bobj cval(void) const { return bobj(lk_ctor_get(m_obj, 0u)); }
  inline bname name(void) const { return bname(lk_cval_name(lk_ctor_get(m_obj, 0u))); }
  inline blist lparams(void) const { return blist(lk_cval_lparams(lk_ctor_get(m_obj, 0u))); }
  inline bexpr type(void) const { return bexpr(lk_cval_type(lk_ctor_get(m_obj, 0u))); }
  inline u64 nparams(void) const { return lk_induct_val_nparams(m_obj); }
  inline u64 nparams_u64(void) const { return lk_nat_to_u64_sat(lk_induct_val_nparams(m_obj)); }
  inline u64 nindices(void) const { return lk_induct_val_nindices(m_obj); }
  inline u64 nindices_u64(void) const { return lk_nat_to_u64_sat(lk_induct_val_nindices(m_obj)); }
  inline blist all(void) const { return blist(lk_induct_val_all(m_obj)); }
  inline blist ctors(void) const { return blist(lk_induct_val_ctors(m_obj)); }
  inline u64 nnested(void) const { return lk_induct_val_nnested(m_obj); }
  inline u64 num_ctors(void) const { return lk_induct_val_num_ctors(m_obj); }
  inline bool is_rec(void) const { return lk_induct_val_is_rec(m_obj) != 0u; }
  inline bool is_unsafe(void) const { return lk_induct_val_is_unsafe(m_obj) != 0u; }
  inline bool is_impredicative(void) const { return lk_induct_val_is_impredicative(m_obj) != 0u; }
  inline bool is_k(void) const { return lk_induct_val_is_k(m_obj) != 0u; }
  inline bool has_projections(void) const { return lk_induct_val_has_projections(m_obj) != 0u; }
  inline bool has_eta(void) const { return lk_induct_val_has_eta(m_obj) != 0u; }
  inline bool has_large_elim(void) const { return lk_induct_val_has_large_elim(m_obj) != 0u; }
  inline bool is_non_rec_structure(void) const {
    return lk_induct_val_is_non_rec_structure(m_obj) != 0u;
  }
};

class bctor_val {
private:
  u64 m_obj;
public:
  inline bctor_val() : m_obj(0ULL) {}
  inline bctor_val(u64 o) : m_obj(o) {}
  inline u64 raw(void) const { return m_obj; }
  inline bool is_null(void) const { return m_obj == 0ULL; }
  inline bool is_eqp(bctor_val o) const { return m_obj == o.m_obj; }
  inline bobj cval(void) const { return bobj(lk_ctor_get(m_obj, 0u)); }
  inline bname induct(void) const { return bname(lk_ctor_val_induct(m_obj)); }
  inline u64 cidx(void) const { return lk_ctor_val_cidx(m_obj); }
  inline u64 nparams(void) const { return lk_ctor_val_nparams(m_obj); }
  inline u64 nparams_u64(void) const { return lk_nat_to_u64_sat(lk_ctor_val_nparams(m_obj)); }
  inline u64 nfields(void) const { return lk_ctor_val_nfields(m_obj); }
  inline u64 nfields_u64(void) const { return lk_nat_to_u64_sat(lk_ctor_val_nfields(m_obj)); }
  inline bool is_unsafe(void) const { return lk_ctor_val_is_unsafe(m_obj) != 0u; }
};

class brec_rule {
private:
  u64 m_obj;
public:
  inline brec_rule() : m_obj(0ULL) {}
  inline brec_rule(u64 o) : m_obj(o) {}
  inline u64 raw(void) const { return m_obj; }
  inline bool is_null(void) const { return m_obj == 0ULL; }
  inline bool is_eqp(brec_rule o) const { return m_obj == o.m_obj; }
  inline bname ctor(void) const { return bname(lk_rec_rule_ctor(m_obj)); }
  inline u64 nfields(void) const { return lk_rec_rule_nfields(m_obj); }
  inline u64 nfields_u64(void) const { return lk_nat_to_u64_sat(lk_rec_rule_nfields(m_obj)); }
  inline bexpr rhs(void) const { return bexpr(lk_rec_rule_rhs(m_obj)); }
};

class brec_val {
private:
  u64 m_obj;
public:
  inline brec_val() : m_obj(0ULL) {}
  inline brec_val(u64 o) : m_obj(o) {}
  inline u64 raw(void) const { return m_obj; }
  inline bool is_null(void) const { return m_obj == 0ULL; }
  inline bool is_eqp(brec_val o) const { return m_obj == o.m_obj; }
  inline bobj cval(void) const { return bobj(lk_ctor_get(m_obj, 0u)); }
  inline blist all(void) const { return blist(lk_rec_val_all(m_obj)); }
  inline u64 nparams(void) const { return lk_rec_val_nparams(m_obj); }
  inline u64 nindices(void) const { return lk_rec_val_nindices(m_obj); }
  inline u64 nmotives(void) const { return lk_rec_val_nmotives(m_obj); }
  inline u64 nminors(void) const { return lk_rec_val_nminors(m_obj); }
  inline blist rules(void) const { return blist(lk_rec_val_rules(m_obj)); }
  inline bool is_k(void) const { return lk_rec_val_k(m_obj) != 0u; }
  inline bool is_unsafe(void) const { return lk_rec_val_is_unsafe(m_obj) != 0u; }
  inline u64 first_minor_idx(void) const { return lk_rec_val_get_first_minor_idx(m_obj); }
  inline u64 first_index_idx(void) const { return lk_rec_val_get_first_index_idx(m_obj); }
  inline u64 major_idx(void) const { return lk_rec_val_get_major_idx(m_obj); }
  inline bname major_induct(void) const { return bname(lk_rec_val_get_major_induct(m_obj)); }
};

class bcinfo {
private:
  u64 m_obj;
public:
  inline bcinfo() : m_obj(0ULL) {}
  inline bcinfo(u64 o) : m_obj(o) {}
  inline u64 raw(void) const { return m_obj; }
  inline u64 inc_raw(void) const { lk_inc(m_obj); return m_obj; }
  inline bool is_null(void) const { return m_obj == 0ULL; }
  inline bool is_eqp(bcinfo o) const { return m_obj == o.m_obj; }
  inline u32 kind(void) const { return lk_cinfo_kind(m_obj); }
  inline bobj val(void) const { return bobj(lk_cinfo_val(m_obj)); }
  inline bname name(void) const { return bname(lk_cinfo_name(m_obj)); }
  inline blist lparams(void) const { return blist(lk_cinfo_lparams(m_obj)); }
  inline u64 num_lparams(void) const { return lk_cinfo_num_lparams(m_obj); }
  inline bexpr type(void) const { return bexpr(lk_cinfo_type(m_obj)); }
  inline bool has_value(bool allow_opaque) const {
    return lk_cinfo_has_value(m_obj, allow_opaque ? 1u : 0u) != 0u;
  }
  inline bexpr value_or_null(bool allow_opaque) const {
    return bexpr(lk_cinfo_value_or_null(m_obj, allow_opaque ? 1u : 0u));
  }
  inline bobj hints(void) const { return bobj(lk_cinfo_hints(m_obj)); }
  inline bool is_unsafe(void) const { return lk_cinfo_is_unsafe(m_obj) != 0u; }
  inline bool is_partial(void) const { return lk_cinfo_is_partial(m_obj) != 0u; }
  inline bool is_ax(void) const { return lk_cinfo_is_ax(m_obj) != 0u; }
  inline bool is_defn(void) const { return lk_cinfo_is_defn(m_obj) != 0u; }
  inline bool is_thm(void) const { return lk_cinfo_is_thm(m_obj) != 0u; }
  inline bool is_opaque(void) const { return lk_cinfo_is_opaque(m_obj) != 0u; }
  inline bool is_quot(void) const { return lk_cinfo_is_quot(m_obj) != 0u; }
  inline bool is_induct(void) const { return lk_cinfo_is_induct(m_obj) != 0u; }
  inline bool is_ctor(void) const { return lk_cinfo_is_ctor(m_obj) != 0u; }
  inline bool is_rec(void) const { return lk_cinfo_is_rec(m_obj) != 0u; }
  inline binduct_val to_induct_val(void) const { return binduct_val(lk_cinfo_val(m_obj)); }
  inline bctor_val to_ctor_val(void) const { return bctor_val(lk_cinfo_val(m_obj)); }
  inline brec_val to_rec_val(void) const { return brec_val(lk_cinfo_val(m_obj)); }
  inline constant_info to_owned(void) const;
};

class bind_type {
private:
  u64 m_obj;
public:
  inline bind_type() : m_obj(0ULL) {}
  inline bind_type(u64 o) : m_obj(o) {}
  inline u64 raw(void) const { return m_obj; }
  inline bool is_null(void) const { return m_obj == 0ULL; }
  inline bool is_eqp(bind_type o) const { return m_obj == o.m_obj; }
  inline bname name(void) const { return bname(lk_indtype_name(m_obj)); }
  inline bexpr type(void) const { return bexpr(lk_indtype_type(m_obj)); }
  inline blist ctors(void) const { return blist(lk_indtype_ctors(m_obj)); }
  inline bool is_impredicative(void) const { return lk_indtype_is_impredicative(m_obj) != 0u; }
  inline bool is_k(void) const { return lk_indtype_is_k(m_obj) != 0u; }
  inline bool has_projections(void) const { return lk_indtype_has_projections(m_obj) != 0u; }
  inline bool has_eta(void) const { return lk_indtype_has_eta(m_obj) != 0u; }
  inline bool has_large_elim(void) const { return lk_indtype_has_large_elim(m_obj) != 0u; }
};

class bdecl {
private:
  u64 m_obj;
public:
  inline bdecl() : m_obj(0ULL) {}
  inline bdecl(u64 o) : m_obj(o) {}
  inline u64 raw(void) const { return m_obj; }
  inline u64 inc_raw(void) const { lk_inc(m_obj); return m_obj; }
  inline bool is_null(void) const { return m_obj == 0ULL; }
  inline bool is_eqp(bdecl o) const { return m_obj == o.m_obj; }
  inline u32 kind(void) const { return lk_decl_kind(m_obj); }
  inline bobj val(void) const { return bobj(lk_decl_val(m_obj)); }
  inline bool is_unsafe(void) const { return lk_decl_is_unsafe(m_obj) != 0u; }
  inline bool is_unsafe_induct(void) const { return lk_decl_is_unsafe_induct(m_obj) != 0u; }
  inline blist induct_lparams(void) const { return blist(lk_decl_induct_lparams(m_obj)); }
  inline u64 induct_nparams_raw(void) const { return lk_decl_induct_nparams(m_obj); }
  inline blist induct_types(void) const { return blist(lk_decl_induct_types(m_obj)); }
  inline declaration to_owned(void) const;
};

static_assert(sizeof(bobj) == 8ULL, \"bobj must be 8B .regHandle\");
static_assert(sizeof(blist) == 8ULL, \"blist must be 8B .regHandle\");
static_assert(sizeof(bname) == 8ULL, \"bname must be 8B .regHandle\");
static_assert(sizeof(blevel) == 8ULL, \"blevel must be 8B .regHandle\");
static_assert(sizeof(bexpr) == 8ULL, \"bexpr must be 8B .regHandle\");
static_assert(sizeof(binduct_val) == 8ULL, \"binduct_val must be 8B .regHandle\");
static_assert(sizeof(bctor_val) == 8ULL, \"bctor_val must be 8B .regHandle\");
static_assert(sizeof(brec_rule) == 8ULL, \"brec_rule must be 8B .regHandle\");
static_assert(sizeof(brec_val) == 8ULL, \"brec_val must be 8B .regHandle\");
static_assert(sizeof(bcinfo) == 8ULL, \"bcinfo must be 8B .regHandle\");
static_assert(sizeof(bind_type) == 8ULL, \"bind_type must be 8B .regHandle\");
static_assert(sizeof(bdecl) == 8ULL, \"bdecl must be 8B .regHandle\");

/* ---- 3. Owned 8-Byte `.regHandle` RAII Handles (`~owned_obj() { lk_dec(__lk_rt, m_obj); }`) */

class owned_obj {
protected:
  u64 m_obj;
public:
  inline owned_obj() : m_obj(1ULL) {}
  inline owned_obj(u64 o, u32 _adopt_tag) : m_obj(o) { (void)_adopt_tag; }
  static inline owned_obj adopt(u64 o) { return owned_obj(o, 0u); }
  static inline owned_obj borrow(u64 o) { lk_inc(o); return owned_obj(o, 0u); }
  inline owned_obj(const owned_obj & o) : m_obj(o.m_obj) { lk_inc(m_obj); }
  inline owned_obj & operator=(const owned_obj & o) {
    lk_inc(o.m_obj);
    lk_dec(__lk_rt, m_obj);
    m_obj = o.m_obj;
    return *this;
  }
  inline owned_obj(owned_obj && o) : m_obj(o.m_obj) { o.m_obj = 1ULL; }
  inline owned_obj & operator=(owned_obj && o) {
    if (this != &o) {
      lk_dec(__lk_rt, m_obj);
      m_obj = o.m_obj;
      o.m_obj = 1ULL;
    }
    return *this;
  }
  inline ~owned_obj() { lk_dec(__lk_rt, m_obj); }
  inline u64 raw(void) const { return m_obj; }
  inline u64 inc_raw(void) const { lk_inc(m_obj); return m_obj; }
  inline bobj ref(void) const { return bobj(m_obj); }
  inline bool is_null(void) const { return m_obj == 0ULL; }
  inline bool is_scalar(void) const { return lk_is_scalar(m_obj) != 0u; }
  inline bool is_exclusive(void) const { return lk_is_exclusive(m_obj) != 0u; }
  inline bool is_shared(void) const { return lk_is_shared(m_obj) != 0u; }
  inline bool is_persistent(void) const { return lk_is_persistent(m_obj) != 0u; }
  inline u32 tag(void) const { return lk_obj_tag(m_obj); }
  inline u64 steal(void) { u64 r = m_obj; m_obj = 1ULL; return r; }
  inline void reset_adopt(u64 o) { lk_dec(__lk_rt, m_obj); m_obj = o; }
  inline void reset_borrow(u64 o) { lk_inc(o); lk_dec(__lk_rt, m_obj); m_obj = o; }
};

class obj : public owned_obj {
public:
  using owned_obj::owned_obj;
  static inline obj adopt(u64 o) { return obj(o, 0u); }
  static inline obj borrow(u64 o) { lk_inc(o); return obj(o, 0u); }
  inline bobj ref(void) const { return bobj(raw()); }
};

class name : public owned_obj {
public:
  using owned_obj::owned_obj;
  static inline name adopt(u64 o) { return name(o, 0u); }
  static inline name borrow(u64 o) { lk_inc(o); return name(o, 0u); }
  inline bname ref(void) const { return bname(raw()); }
  inline bool is_anonymous(void) const { return ref().is_anonymous(); }
  inline u64 hash(void) const { return ref().hash(); }
  inline bool eq(BiPool *pool, bname other) const { return ref().eq(pool, other); }
};

class level : public owned_obj {
public:
  using owned_obj::owned_obj;
  static inline level adopt(u64 o) { return level(o, 0u); }
  static inline level borrow(u64 o) { lk_inc(o); return level(o, 0u); }
  inline blevel ref(void) const { return blevel(raw()); }
  inline bool is_zero(void) const { return ref().is_zero(); }
  inline bool is_one(void) const { return ref().is_one(); }
  inline u32 kind(void) const { return ref().kind(); }
  inline u64 data(void) const { return ref().data(); }
  inline u64 hash(void) const { return ref().hash(); }
  inline bool has_mvar(void) const { return ref().has_mvar(); }
  inline bool has_param(void) const { return ref().has_param(); }
};

class expr : public owned_obj {
public:
  using owned_obj::owned_obj;
  static inline expr adopt(u64 o) { return expr(o, 0u); }
  static inline expr borrow(u64 o) { lk_inc(o); return expr(o, 0u); }
  inline bexpr ref(void) const { return bexpr(raw()); }
  inline u32 kind(void) const { return ref().kind(); }
  inline bool is_bvar(void) const { return ref().is_bvar(); }
  inline bool is_fvar(void) const { return ref().is_fvar(); }
  inline bool is_mvar(void) const { return ref().is_mvar(); }
  inline bool is_sort(void) const { return ref().is_sort(); }
  inline bool is_const(void) const { return ref().is_const(); }
  inline bool is_app(void) const { return ref().is_app(); }
  inline bool is_lambda(void) const { return ref().is_lambda(); }
  inline bool is_pi(void) const { return ref().is_pi(); }
  inline bool is_binding(void) const { return ref().is_binding(); }
  inline bool is_let(void) const { return ref().is_let(); }
  inline bool is_lit(void) const { return ref().is_lit(); }
  inline bool is_mdata(void) const { return ref().is_mdata(); }
  inline bool is_proj(void) const { return ref().is_proj(); }
  inline bool is_atomic(void) const { return ref().is_atomic(); }
  inline u32 hash(void) const { return ref().hash(); }
  inline bool has_fvar(void) const { return ref().has_fvar(); }
  inline bool has_mvar(void) const { return ref().has_mvar(); }
  inline bool has_loose_bvars(void) const { return ref().has_loose_bvars(); }
  inline u32 binder_info(void) const { return ref().binder_info(); }
  inline bool let_nondep(void) const { return ref().let_nondep(); }
  inline bexpr app_fn(void) const { return ref().app_fn(); }
  inline bexpr app_arg(void) const { return ref().app_arg(); }
  inline bname binding_name(void) const { return ref().binding_name(); }
  inline bexpr binding_domain(void) const { return ref().binding_domain(); }
  inline bexpr binding_body(void) const { return ref().binding_body(); }
  inline blevel sort_level(void) const { return ref().sort_level(); }
  inline bname const_name(void) const { return ref().const_name(); }
  inline blist const_levels(void) const { return ref().const_levels(); }
  inline bexpr get_app_fn(void) const { return ref().get_app_fn(); }
  inline u64 get_app_num_args(void) const { return ref().get_app_num_args(); }
};

class constant_info : public owned_obj {
public:
  using owned_obj::owned_obj;
  static inline constant_info adopt(u64 o) { return constant_info(o, 0u); }
  static inline constant_info borrow(u64 o) { lk_inc(o); return constant_info(o, 0u); }
  inline bcinfo ref(void) const { return bcinfo(raw()); }
  inline u32 kind(void) const { return ref().kind(); }
  inline bname name(void) const { return ref().name(); }
  inline bexpr type(void) const { return ref().type(); }
  inline bool is_unsafe(void) const { return ref().is_unsafe(); }
  inline bool has_value(bool allow_opaque) const { return ref().has_value(allow_opaque); }
};

class declaration : public owned_obj {
public:
  using owned_obj::owned_obj;
  static inline declaration adopt(u64 o) { return declaration(o, 0u); }
  static inline declaration borrow(u64 o) { lk_inc(o); return declaration(o, 0u); }
  inline bdecl ref(void) const { return bdecl(raw()); }
  inline u32 kind(void) const { return ref().kind(); }
  inline bool is_unsafe(void) const { return ref().is_unsafe(); }
  inline bool is_unsafe_induct(void) const { return ref().is_unsafe_induct(); }
};

class obj_list : public owned_obj {
public:
  using owned_obj::owned_obj;
  static inline obj_list adopt(u64 o) { return obj_list(o, 0u); }
  static inline obj_list borrow(u64 o) { lk_inc(o); return obj_list(o, 0u); }
  inline blist ref(void) const { return blist(raw()); }
  inline bool is_nil(void) const { return ref().is_nil(); }
  inline bobj head(void) const { return ref().head(); }
  inline blist tail(void) const { return ref().tail(); }
  inline u64 length(void) const { return ref().length(); }
};

static_assert(sizeof(owned_obj) == 8ULL, \"owned_obj must be 8B .regHandle\");
static_assert(sizeof(obj) == 8ULL, \"obj must be 8B .regHandle\");
static_assert(sizeof(name) == 8ULL, \"name must be 8B .regHandle\");
static_assert(sizeof(level) == 8ULL, \"level must be 8B .regHandle\");
static_assert(sizeof(expr) == 8ULL, \"expr must be 8B .regHandle\");
static_assert(sizeof(constant_info) == 8ULL, \"constant_info must be 8B .regHandle\");
static_assert(sizeof(declaration) == 8ULL, \"declaration must be 8B .regHandle\");
static_assert(sizeof(obj_list) == 8ULL, \"obj_list must be 8B .regHandle\");

inline obj bobj::to_owned(void) const { return obj::borrow(m_obj); }
inline obj_list blist::to_owned(void) const { return obj_list::borrow(m_obj); }
inline name bname::to_owned(void) const { return name::borrow(m_obj); }
inline level blevel::to_owned(void) const { return level::borrow(m_obj); }
inline expr bexpr::to_owned(void) const { return expr::borrow(m_obj); }
inline constant_info bcinfo::to_owned(void) const { return constant_info::borrow(m_obj); }
inline declaration bdecl::to_owned(void) const { return declaration::borrow(m_obj); }

static inline bool is_eqp(const owned_obj & a, const owned_obj & b) {
  return a.raw() == b.raw();
}

/* ---- 4. `expected<T, KernelErr>` Adoption Helpers ---- */

static inline expected<obj, KernelErr> adopt_obj_oom(u64 raw) {
  if (raw == 0ULL) {
    return expected<obj, KernelErr>::err(KERR_OOM);
  }
  return expected<obj, KernelErr>::ok(obj::adopt(raw));
}

static inline expected<expr, KernelErr> adopt_expr_oom(u64 raw) {
  if (raw == 0ULL) {
    return expected<expr, KernelErr>::err(KERR_OOM);
  }
  return expected<expr, KernelErr>::ok(expr::adopt(raw));
}

static inline expected<name, KernelErr> adopt_name_oom(u64 raw) {
  if (raw == 0ULL) {
    return expected<name, KernelErr>::err(KERR_OOM);
  }
  return expected<name, KernelErr>::ok(name::adopt(raw));
}

static inline expected<level, KernelErr> adopt_level_oom(u64 raw) {
  if (raw == 0ULL) {
    return expected<level, KernelErr>::err(KERR_OOM);
  }
  return expected<level, KernelErr>::ok(level::adopt(raw));
}

static inline expected<constant_info, KernelErr> adopt_cinfo_oom(u64 raw) {
  if (raw == 0ULL) {
    return expected<constant_info, KernelErr>::err(KERR_OOM);
  }
  return expected<constant_info, KernelErr>::ok(constant_info::adopt(raw));
}

static inline expected<obj_list, KernelErr> adopt_list_oom(u64 raw) {
  if (raw == 0ULL) {
    return expected<obj_list, KernelErr>::err(KERR_OOM);
  }
  return expected<obj_list, KernelErr>::ok(obj_list::adopt(raw));
}

static inline expected<expr, KernelErr> adopt_ind_expr(u64 raw) {
  if (raw == 0ULL) {
    return expected<expr, KernelErr>::err(KERR_IND_OOM);
  }
  return expected<expr, KernelErr>::ok(expr::adopt(raw));
}

static inline expected<name, KernelErr> adopt_ind_name(u64 raw) {
  if (raw == 0ULL) {
    return expected<name, KernelErr>::err(KERR_IND_OOM);
  }
  return expected<name, KernelErr>::ok(name::adopt(raw));
}

static inline expected<level, KernelErr> adopt_ind_level(u64 raw) {
  if (raw == 0ULL) {
    return expected<level, KernelErr>::err(KERR_IND_OOM);
  }
  return expected<level, KernelErr>::ok(level::adopt(raw));
}

static inline expected<obj, KernelErr> adopt_ind_obj(u64 raw) {
  if (raw == 0ULL) {
    return expected<obj, KernelErr>::err(KERR_IND_OOM);
  }
  return expected<obj, KernelErr>::ok(obj::adopt(raw));
}

/* ---- 5. `.sroa` RAII Helpers (`0 stackalloc`, `0 m_rt`, `0` inlined dtor loops) ---- */

/* 16B (2-reg) zero-malloc owning `(expr, expr)` pair for `DefEq` (closes P1-8). */
class ExprPair {
private:
  u64 m_first;
  u64 m_second;
public:
  inline ExprPair() : m_first(1ULL), m_second(1ULL) {}
  inline ExprPair(u64 a_owned, u64 b_owned) : m_first(a_owned), m_second(b_owned) {}
  ExprPair(const ExprPair &) = delete;
  ExprPair & operator=(const ExprPair &) = delete;
  inline ExprPair(ExprPair && o) : m_first(o.m_first), m_second(o.m_second) {
    o.m_first = 1ULL;
    o.m_second = 1ULL;
  }
  inline ExprPair & operator=(ExprPair && o) {
    if (this != &o) {
      lk_dec(__lk_rt, m_first);
      lk_dec(__lk_rt, m_second);
      m_first = o.m_first;
      m_second = o.m_second;
      o.m_first = 1ULL;
      o.m_second = 1ULL;
    }
    return *this;
  }
  inline ~ExprPair() {
    lk_dec(__lk_rt, m_first);
    lk_dec(__lk_rt, m_second);
  }
  static inline ExprPair adopt_raw(u64 a_owned, u64 b_owned) {
    return ExprPair(a_owned, b_owned);
  }
  static inline ExprPair borrow(bexpr a, bexpr b) {
    lk_inc(a.raw());
    lk_inc(b.raw());
    return ExprPair(a.raw(), b.raw());
  }
  inline bexpr first(void) const { return bexpr(m_first); }
  inline bexpr second(void) const { return bexpr(m_second); }
  inline u64 first_raw(void) const { return m_first; }
  inline u64 second_raw(void) const { return m_second; }
  inline void set_first_adopt(u64 a_owned) {
    lk_dec(__lk_rt, m_first);
    m_first = a_owned;
  }
  inline void set_second_adopt(u64 b_owned) {
    lk_dec(__lk_rt, m_second);
    m_second = b_owned;
  }
  inline void set_first(expr a) {
    lk_dec(__lk_rt, m_first);
    m_first = a.steal();
  }
  inline void set_second(expr b) {
    lk_dec(__lk_rt, m_second);
    m_second = b.steal();
  }
  inline void set_both(expr a, expr b) {
    lk_dec(__lk_rt, m_first);
    lk_dec(__lk_rt, m_second);
    m_first = a.steal();
    m_second = b.steal();
  }
  inline expr take_first(void) {
    u64 r = m_first;
    m_first = 1ULL;
    return expr::adopt(r);
  }
  inline expr take_second(void) {
    u64 r = m_second;
    m_second = 1ULL;
    return expr::adopt(r);
  }
  inline void swap_elems(void) {
    u64 tmp = m_first;
    m_first = m_second;
    m_second = tmp;
  }
};

static_assert(sizeof(ExprPair) == 16ULL, \"ExprPair must be 16B .sroa\");

/* 16B (2-reg) zero-malloc owning `(name, name)` pair for `Quot` / `InductiveNested`. */
class NamePair {
private:
  u64 m_first;
  u64 m_second;
public:
  inline NamePair() : m_first(LK_NAME_ANON), m_second(LK_NAME_ANON) {}
  inline NamePair(u64 a_owned, u64 b_owned) : m_first(a_owned), m_second(b_owned) {}
  NamePair(const NamePair &) = delete;
  NamePair & operator=(const NamePair &) = delete;
  inline NamePair(NamePair && o) : m_first(o.m_first), m_second(o.m_second) {
    o.m_first = LK_NAME_ANON;
    o.m_second = LK_NAME_ANON;
  }
  inline NamePair & operator=(NamePair && o) {
    if (this != &o) {
      lk_dec(__lk_rt, m_first);
      lk_dec(__lk_rt, m_second);
      m_first = o.m_first;
      m_second = o.m_second;
      o.m_first = LK_NAME_ANON;
      o.m_second = LK_NAME_ANON;
    }
    return *this;
  }
  inline ~NamePair() {
    lk_dec(__lk_rt, m_first);
    lk_dec(__lk_rt, m_second);
  }
  static inline NamePair adopt_raw(u64 a_owned, u64 b_owned) {
    return NamePair(a_owned, b_owned);
  }
  static inline NamePair borrow(bname a, bname b) {
    lk_inc(a.raw());
    lk_inc(b.raw());
    return NamePair(a.raw(), b.raw());
  }
  inline bname first(void) const { return bname(m_first); }
  inline bname second(void) const { return bname(m_second); }
  inline void set_first(name a) {
    lk_dec(__lk_rt, m_first);
    m_first = a.steal();
  }
  inline void set_second(name b) {
    lk_dec(__lk_rt, m_second);
    m_second = b.steal();
  }
  inline name take_first(void) {
    u64 r = m_first;
    m_first = LK_NAME_ANON;
    return name::adopt(r);
  }
  inline name take_second(void) {
    u64 r = m_second;
    m_second = LK_NAME_ANON;
    return name::adopt(r);
  }
};

static_assert(sizeof(NamePair) == 16ULL, \"NamePair must be 16B .sroa\");

#ifdef LK_LOCAL_CTX_HPP
/* 24B (3-reg) `contextParam`-native replacement for 32B `ScopedLctx(rt, lctx)`.
   Keeps legacy `ScopedLctx` in `lk_local_ctx.hpp` untouched for `LocalCtxProofs`. */
class ScopedLctxCtx {
private:
  LkLocalCtx *m_lctx;
  u64         m_saved_head;
  u64         m_saved_num;
public:
  inline ScopedLctxCtx(LkLocalCtx *lctx)
    : m_lctx(lctx), m_saved_head(lctx->head), m_saved_num(lctx->num_indices) {
    lk_inc(m_saved_head);
  }
  ScopedLctxCtx(const ScopedLctxCtx &) = delete;
  ScopedLctxCtx & operator=(const ScopedLctxCtx &) = delete;
  inline ~ScopedLctxCtx() {
    u64 cur = m_lctx->head;
    m_lctx->head = m_saved_head;
    m_lctx->num_indices = m_saved_num;
    lk_dec(__lk_rt, cur);
  }
  inline u64 saved_head(void) const { return m_saved_head; }
  inline u64 saved_num(void) const { return m_saved_num; }
};

static_assert(sizeof(ScopedLctxCtx) == 24ULL, \"ScopedLctxCtx must be 24B .sroa\");
#endif

#ifndef LK_SCOPED_OBJ_VEC_DEFINED
#define LK_SCOPED_OBJ_VEC_DEFINED
/* 24B (3-reg) heap-backed `.sroa` vector of RC-owned `LkObj` handles (0 m_rt, 0 inline loop). */
class ScopedObjVec {
private:
  u64 *m_data;
  u64  m_size;
  u64  m_cap;
public:
  inline ScopedObjVec() : m_data(nullptr), m_size(0ULL), m_cap(0ULL) {}
  ScopedObjVec(const ScopedObjVec &) = delete;
  ScopedObjVec & operator=(const ScopedObjVec &) = delete;
  inline ~ScopedObjVec() {
    lk_tc_obj_vec_free(__lk_rt, m_data, m_size);
    m_data = nullptr;
    m_size = 0ULL;
    m_cap = 0ULL;
  }
  inline u64 size(void) const { return m_size; }
  inline u64 *data(void) const { return m_data; }
  inline u64 get(u64 i) const { return m_data[i]; }
  inline bexpr get_expr(u64 i) const { return bexpr(m_data[i]); }
  inline u32 reserve(u64 want) {
    if (want <= m_cap) {
      return 1u;
    }
    u64 ncap = lk_tc_vec_next_cap(m_cap, want);
    if (ncap == 0ULL) {
      return 0u;
    }
    u64 raw = lk_tc_u64_vec_alloc(&__lk_rt->mh, m_data, ncap);
    if (raw == 0ULL) {
      return 0u;
    }
    m_data = reinterpret_cast<u64 *>(raw);
    m_cap = ncap;
    return 1u;
  }
  inline u32 push_owned(u64 o) {
    if (m_size == m_cap) {
      if (reserve(m_size + 1ULL) == 0u) {
        lk_dec(__lk_rt, o);
        return 0u;
      }
    }
    m_data[m_size] = o;
    m_size = m_size + 1ULL;
    return 1u;
  }
  inline u32 push_borrowed(u64 o) {
    lk_inc(o);
    return push_owned(o);
  }
  inline u32 push_expr(expr e) {
    return push_owned(e.steal());
  }
};

static_assert(sizeof(ScopedObjVec) == 24ULL, \"ScopedObjVec must be 24B .sroa\");
#endif

#ifndef LK_SCOPED_U64_VEC_DEFINED
#define LK_SCOPED_U64_VEC_DEFINED
/* 24B (3-reg) heap-backed `.sroa` vector of borrowed app-spine `u64` args (0 m_rt). */
class ScopedU64Vec {
private:
  u64 *m_data;
  u64  m_size;
  u64  m_cap;
public:
  inline ScopedU64Vec() : m_data(nullptr), m_size(0ULL), m_cap(0ULL) {}
  ScopedU64Vec(const ScopedU64Vec &) = delete;
  ScopedU64Vec & operator=(const ScopedU64Vec &) = delete;
  inline ~ScopedU64Vec() {
    lk_tc_u64_vec_free(&__lk_rt->mh, m_data);
    m_data = nullptr;
    m_size = 0ULL;
    m_cap = 0ULL;
  }
  inline u64 size(void) const { return m_size; }
  inline u64 *data(void) const { return m_data; }
  inline u64 get(u64 i) const { return m_data[i]; }
  inline bexpr get_expr(u64 i) const { return bexpr(m_data[i]); }
  inline void shrink(u64 n) {
    if (n < m_size) {
      m_size = n;
    }
  }
  inline u64 collect_app_args(u64 e) {
    u64 n = lk_expr_get_app_num_args(e);
    m_size = 0ULL;
    if (n == 0ULL) {
      return e;
    }
    if (n > m_cap) {
      u64 raw = lk_tc_u64_vec_alloc(&__lk_rt->mh, m_data, n);
      if (raw == 0ULL) {
        return 0ULL;
      }
      m_data = reinterpret_cast<u64 *>(raw);
      m_cap = n;
    }
    m_size = n;
    return lk_tc_u64_vec_fill_fwd(e, m_data, n);
  }
  inline u64 collect_app_rev_args(u64 e) {
    u64 n = lk_expr_get_app_num_args(e);
    m_size = 0ULL;
    if (n == 0ULL) {
      return e;
    }
    if (n > m_cap) {
      u64 raw = lk_tc_u64_vec_alloc(&__lk_rt->mh, m_data, n);
      if (raw == 0ULL) {
        return 0ULL;
      }
      m_data = reinterpret_cast<u64 *>(raw);
      m_cap = n;
    }
    m_size = n;
    return lk_tc_u64_vec_fill_rev(e, m_data, n);
  }
};

static_assert(sizeof(ScopedU64Vec) == 24ULL, \"ScopedU64Vec must be 24B .sroa\");
#endif

/* 24B (3-reg) `.sroa` guard for Lean issue 16649 temporary inductive `axInfo` decls:
   unconditionally erases every name in `m_names` on scope exit (normal or `TRY` error)
   via outlined `lk_env_erase_vec` (0 branches, 0 inlined loops). */
class ScopedAxiomDecls {
private:
  BiPool      *m_pool;
  LkEnv       *m_env;
  LkIndObjVec *m_names;
public:
  inline ScopedAxiomDecls(BiPool *pool, LkEnv *env, LkIndObjVec *names)
    : m_pool(pool), m_env(env), m_names(names) {}
  ScopedAxiomDecls(const ScopedAxiomDecls &) = delete;
  ScopedAxiomDecls & operator=(const ScopedAxiomDecls &) = delete;
  inline ~ScopedAxiomDecls() {
    lk_env_erase_vec(__lk_rt, m_pool, m_env, m_names);
  }
};

static_assert(sizeof(ScopedAxiomDecls) == 24ULL, \"ScopedAxiomDecls must be 24B .sroa\");

/* 32B (4-reg) transactional `.sroa` rollback guard for `Inductive` / `InductiveNested`:
   call `.commit()` before returning success; any early `TRY` exit erases all names in
   `m_added` in reverse order via outlined `lk_env_erase_vec`. */
class ScopedEnvRollback {
private:
  BiPool      *m_pool;
  LkEnv       *m_env;
  LkIndObjVec *m_added;
  u32          m_committed;
public:
  inline ScopedEnvRollback(BiPool *pool, LkEnv *env, LkIndObjVec *added)
    : m_pool(pool), m_env(env), m_added(added), m_committed(0u) {}
  ScopedEnvRollback(const ScopedEnvRollback &) = delete;
  ScopedEnvRollback & operator=(const ScopedEnvRollback &) = delete;
  inline ~ScopedEnvRollback() {
    if (m_committed == 0u) {
      lk_env_erase_vec(__lk_rt, m_pool, m_env, m_added);
    }
  }
  inline void commit(void) { m_committed = 1u; }
  inline bool committed(void) const { return m_committed != 0u; }
};

static_assert(sizeof(ScopedEnvRollback) == 32ULL, \"ScopedEnvRollback must be 32B .sroa\");

/* ---- 6. `contextParam`-Native `replace_expr(bexpr, Fn, bool)` (`3 + k` slots, `k <= 3`) ---- */

/* Iterative expression rewriter over `Core/Replace.lean`'s `LkReplaceCache` & `lk_expr_update_*`:
   - `fn(bexpr cur, u64 off)` returns `expected<optional<expr>, KernelErr>`:
     - `ok(std::nullopt)` descends into children,
     - `ok(optional<expr>(e'))` caches & substitutes `e'`,
     - `err(code)` aborts cleanly releasing all worklist & cache entries.
   - Slot budget: `__lk_rt` (1) + `e` (1) + `fn` (`k` captures) + `use_cache` (1) = `3 + k`
     (`<= 6` for `k <= 3` captures!), zero `stackalloc`, zero leaks on error/OOM. */
template <typename Fn>
inline expected<expr, KernelErr> replace_expr(bexpr e, Fn fn, bool use_cache) {
  u64 craw = 0ULL;
  LkReplaceCache *cache = nullptr;
  if (use_cache) {
    craw = c0_mheap_malloc(&__lk_rt->mh, 408ULL);
    if (craw == 0ULL) {
      return expected<expr, KernelErr>::err(KERR_OOM);
    }
    cache = reinterpret_cast<LkReplaceCache *>(craw);
    lk_rep_cache_init(cache);
  }
  u64 cap = 32ULL;
  u64 sraw = c0_mheap_malloc(&__lk_rt->mh, cap * 40ULL);
  if (sraw == 0ULL) {
    if (use_cache) {
      lk_rep_cache_destroy(__lk_rt, cache);
      c0_mheap_free(&__lk_rt->mh, craw);
    }
    return expected<expr, KernelErr>::err(KERR_OOM);
  }
  u64 *stk = reinterpret_cast<u64 *>(sraw);
  u64 top = 0ULL;
  u64 cur = e.raw();
  u64 off = 0ULL;
  u32 has_res = 0u;
  u64 res = 0ULL;
  KernelErr err_code = KERR_OK;

  while (err_code == KERR_OK) {
    if (has_res == 0u) {
      u32 shared = 0u;
      u64 hit = 0ULL;
      if (use_cache && lk_is_likely_unshared(cur) == 0u) {
        hit = lk_rep_cache_lookup(cache, cur, static_cast<u32>(off));
        shared = 1u;
      }
      if (hit != 0ULL) {
        lk_inc(hit);
        res = hit;
        has_res = 1u;
      } else {
        expected<optional<expr>, KernelErr> fres = fn(bexpr(cur), off);
        if (!fres.has_value()) {
          err_code = (fres.error() != KERR_OK) ? fres.error() : KERR_OOM;
        } else {
          optional<expr> fopt = std::move(fres).value();
          if (fopt.has_value()) {
            expr rep_e = std::move(fopt).value();
            u64 rep = rep_e.steal();
            if (shared != 0u) {
              u64 _ins = lk_rep_cache_insert(__lk_rt, cache, cur, static_cast<u32>(off), rep);
              (void)_ins;
            }
            res = rep;
            has_res = 1u;
          } else {
            u32 tag = lk_obj_tag(cur);
            if (tag <= LK_EXPR_CONST || tag == LK_EXPR_LIT) {
              lk_inc(cur);
              if (shared != 0u) {
                u64 _ins = lk_rep_cache_insert(__lk_rt, cache, cur, static_cast<u32>(off), cur);
                (void)_ins;
              }
              res = cur;
              has_res = 1u;
            } else {
              if (top == cap) {
                u64 ncap = cap << 1ULL;
                if (ncap <= cap || ncap > 0x01000000ULL) {
                  err_code = KERR_OOM;
                  continue;
                }
                u64 np = c0_mheap_realloc(&__lk_rt->mh, reinterpret_cast<u64>(stk), ncap * 40ULL);
                if (np == 0ULL) {
                  err_code = KERR_OOM;
                  continue;
                }
                stk = reinterpret_cast<u64 *>(np);
                cap = ncap;
              }
              u64 f = top * 5ULL;
              stk[f] = cur;
              stk[f + 1ULL] = off;
              stk[f + 2ULL] = 0ULL;
              stk[f + 3ULL] = 0ULL;
              stk[f + 4ULL] = 0ULL;
              top = top + 1ULL;
              if (tag == LK_EXPR_APP) {
                cur = lk_ctor_get(cur, 0u);
              } else if (tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE ||
                         tag == LK_EXPR_LETE || tag == LK_EXPR_MDATA) {
                cur = lk_ctor_get(cur, 1u);
              } else {
                cur = lk_ctor_get(cur, 2u);
              }
            }
          }
        }
      }
    } else {
      if (top == 0ULL) {
        break;
      }
      u64 f = (top - 1ULL) * 5ULL;
      u64 orig = stk[f];
      u64 foff = stk[f + 1ULL];
      u64 st = stk[f + 2ULL];
      u32 tag = lk_obj_tag(orig);
      if (tag == LK_EXPR_APP) {
        if (st == 0ULL) {
          stk[f + 2ULL] = 1ULL;
          stk[f + 3ULL] = res;
          cur = lk_ctor_get(orig, 1u);
          off = foff;
          res = 0ULL;
          has_res = 0u;
        } else {
          u64 nfn = stk[f + 3ULL];
          top = top - 1ULL;
          u32 was_shared = (use_cache && lk_is_likely_unshared(orig) == 0u) ? 1u : 0u;
          u64 out = lk_expr_update_app(__lk_rt, orig, nfn, res);
          res = 0ULL;
          if (out == 0ULL) {
            err_code = KERR_OOM;
          } else {
            if (was_shared != 0u) {
              u64 _ins = lk_rep_cache_insert(__lk_rt, cache, orig, static_cast<u32>(foff), out);
              (void)_ins;
            }
            res = out;
          }
        }
      } else if (tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE) {
        if (st == 0ULL) {
          stk[f + 2ULL] = 1ULL;
          stk[f + 3ULL] = res;
          cur = lk_ctor_get(orig, 2u);
          off = foff + 1ULL;
          res = 0ULL;
          has_res = 0u;
        } else {
          u64 nty = stk[f + 3ULL];
          top = top - 1ULL;
          u32 was_shared = (use_cache && lk_is_likely_unshared(orig) == 0u) ? 1u : 0u;
          u64 out = (tag == LK_EXPR_LAM)
            ? lk_expr_update_lam(__lk_rt, orig, nty, res)
            : lk_expr_update_forall(__lk_rt, orig, nty, res);
          res = 0ULL;
          if (out == 0ULL) {
            err_code = KERR_OOM;
          } else {
            if (was_shared != 0u) {
              u64 _ins = lk_rep_cache_insert(__lk_rt, cache, orig, static_cast<u32>(foff), out);
              (void)_ins;
            }
            res = out;
          }
        }
      } else if (tag == LK_EXPR_LETE) {
        if (st == 0ULL) {
          stk[f + 2ULL] = 1ULL;
          stk[f + 3ULL] = res;
          cur = lk_ctor_get(orig, 2u);
          off = foff;
          res = 0ULL;
          has_res = 0u;
        } else if (st == 1ULL) {
          stk[f + 2ULL] = 2ULL;
          stk[f + 4ULL] = res;
          cur = lk_ctor_get(orig, 3u);
          off = foff + 1ULL;
          res = 0ULL;
          has_res = 0u;
        } else {
          u64 nty = stk[f + 3ULL];
          u64 nval = stk[f + 4ULL];
          top = top - 1ULL;
          u32 was_shared = (use_cache && lk_is_likely_unshared(orig) == 0u) ? 1u : 0u;
          u64 out = lk_expr_update_let(__lk_rt, orig, nty, nval, res);
          res = 0ULL;
          if (out == 0ULL) {
            err_code = KERR_OOM;
          } else {
            if (was_shared != 0u) {
              u64 _ins = lk_rep_cache_insert(__lk_rt, cache, orig, static_cast<u32>(foff), out);
              (void)_ins;
            }
            res = out;
          }
        }
      } else {
        top = top - 1ULL;
        u32 was_shared = (use_cache && lk_is_likely_unshared(orig) == 0u) ? 1u : 0u;
        u64 out = (tag == LK_EXPR_MDATA)
          ? lk_expr_update_mdata(__lk_rt, orig, res)
          : lk_expr_update_proj(__lk_rt, orig, res);
        res = 0ULL;
        if (out == 0ULL) {
          err_code = KERR_OOM;
        } else {
          if (was_shared != 0u) {
            u64 _ins = lk_rep_cache_insert(__lk_rt, cache, orig, static_cast<u32>(foff), out);
            (void)_ins;
          }
          res = out;
        }
      }
    }
  }
  if (err_code != KERR_OK) {
    if (res != 0ULL) {
      lk_dec(__lk_rt, res);
      res = 0ULL;
    }
    while (top > 0ULL) {
      top = top - 1ULL;
      u64 f = top * 5ULL;
      u64 st = stk[f + 2ULL];
      if (st >= 1ULL) {
        lk_dec(__lk_rt, stk[f + 3ULL]);
      }
      if (st >= 2ULL) {
        lk_dec(__lk_rt, stk[f + 4ULL]);
      }
    }
  }
  c0_mheap_free(&__lk_rt->mh, reinterpret_cast<u64>(stk));
  if (use_cache) {
    lk_rep_cache_destroy(__lk_rt, cache);
    c0_mheap_free(&__lk_rt->mh, craw);
  }
  if (err_code != KERR_OK) {
    return expected<expr, KernelErr>::err(err_code);
  }
  return expected<expr, KernelErr>::ok(expr::adopt(res));
}

} // namespace lean

#endif
"

lk_c0pp1! lkC0pp1UtilSrc "
#include \"lk_c0pp1_prelude.hpp\"

/* Canonical outlined reverse-order environment erase backing `ScopedAxiomDecls` &
   `ScopedEnvRollback` (shared across `W4-3`, `W4-4`, `FullKernel`; zero inline dtor loops). */
extern \"C\" void lk_env_erase_vec(
    LkRuntime *rt, BiPool *pool, LkEnv *env, LkIndObjVec *names) {
  if ((u64)env == 0ULL || (u64)names == 0ULL || (u64)names->data == 0ULL) {
    return;
  }
  u64 k = names->size;
  while (k > 0ULL) {
    k = k - 1ULL;
    lk_env_erase(rt, pool, env, names->data[k]);
  }
}
"

/-- Canonical 1-function `c0++1` prelude utility module (`lk_env_erase_vec`). -/
@[expose] def lkC0pp1Util_fns : List Fn :=
  lkC0pp1UtilSrc_fns

end

#guard lkC0pp1Util_fns.length == 1
#guard lkC0pp1Util_fns.all Fn.noStackAlloc
#guard lkC0pp1Util_fns.all (fun f => f.as.length <= 6)

public section

theorem lkC0pp1Util_fns_wf : ∀ f ∈ lkC0pp1Util_fns, f.Wf :=
  lkC0pp1UtilSrc_fns_wf

end

#assert_std3 lkC0pp1Util_fns_wf

-- Private compile-time self-check:
-- verifies `sizeof`, `noStackAlloc`, `<= 6` param slots, and `TRY` lowering on `lk_c0pp1_prelude`.
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let hdrs := LeanQbe.T.Frontend.C0.c0HeaderExt.getState (← Lean.getEnv)
  let probeSrc : String := "
#include \"lk_c0pp1_prelude.hpp\"
namespace lean {
expected<expr, KernelErr> prelude_probe_step(bexpr e, u32 fail) {
  if (fail != 0u) { return expected<expr, KernelErr>::err(KERR_OOM); }
  return expected<expr, KernelErr>::ok(e.to_owned());
}
expected<expr, KernelErr> prelude_probe_try(bexpr e, u32 fail) {
  ExprPair p = ExprPair::borrow(e, e);
  NamePair np = NamePair::borrow(bname(), bname());
  (void)np.first();
  TRY(expr out, prelude_probe_step(p.first(), fail));
  return expected<expr, KernelErr>::ok(std::move(out));
}
}
extern \"C\" u64 prelude_probe_entry(LkRuntime * __lk_rt, u64 raw, u32 fail) {
  expected<lean::expr, lean::KernelErr> res = lean::prelude_probe_try(lean::bexpr(raw), fail);
  if (!res.has_value()) { return 0ULL; }
  lean::expr out = std::move(res).value();
  return out.steal();
}
"
  match compileCpp0ToFns probeSrc hdrs (pruneInline := true)
      (contextParam? := some { name := "__lk_rt", tyStr := "LkRuntime *" }) with
  | .error err => throwError "C0pp1Prelude self-check compile failed: {err}"
  | .ok fns =>
    for f in fns do
      if !f.noStackAlloc then
        throwError "C0pp1Prelude self-check: {f.name} emitted stackalloc"
      if f.as.length > 6 then
        throwError "C0pp1Prelude self-check: {f.name} has {f.as.length} > 6 params"

end LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
