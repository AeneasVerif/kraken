/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.WP
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Examples.LeanKernel.Env.Environment
meta import LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
meta import LeanQbe.T.Native.Std3Guard

/-!
# Position-Independent Single-File Decoder & Direct `LkEnv` Mode-V Gates (`SingleFile/Decode`)

100% architecture-free (`0` ISA imports, `<= std3`, `0` `stackalloc`, `<= 6` args, `0` `.exit`,
`0` `lk_up_*`, strictly acyclic Layer 1 helpers):
1. **Canonical `<= std3` Axiom Type-Shape Checker** (`lk_sf_check_canon_std3_axiom`):
   - Strictly read-only C0 AST verifier enforcing exact Lean `4.38.0` (`Spec/VDecl.lean`)
     `(name, isUnsafe = 0, levelParams arity, Expr AST)` for all three `std3` axioms (`propext`,
     `Quot.sound`, `Classical.choice`), unconditionally rejecting spoofed axioms such as
     `axiom propext : False` or `axiom propext : ∀ p i s, CallSafe p i s`!
2. **Direct Local-`LkEnv` Proof-Gate & Pin-Verifier** (eliminates split-view `ro_env_view` bypass!):
   - `lk_sf_check_expr_std3(rt, env, proof_o)`: iterative 3-color DFS directly over `env : LkEnv *`
     via `lk_sf_env_find_local`, fail-closed on non-null `env->upstream_env`, non-ground/loose-bvar
     expressions, `fvar`/`mvar`/`Level.mvar`, unknown constants, `opaque`/`partial`/`unsafe` decls,
     non-`std3` or non-canonical axioms (incl. `sorryAx` and spoofed `propext`), shadowing of
     `{Quot, Quot.mk, Quot.lift, Quot.ind}`, key/name mismatches, and `defn`/`thm` cycles!
   - `lk_sf_verify_env_pinned(rt, env, pins, num_pins)`: verifies every required `LkSfPinEntry`
     directly against `env : LkEnv *` via `lk_sf_env_find_local` + `lk_ro_check_pin_entry`,
     fail-closed on `num_pins == 0`, non-null `env->upstream_env`, or any mismatch.
3. **RC-Faithful Built-In Mode-V `CoreVM` Runner** (`lk_sf_nat_from_sized_bytes` +
   `lk_sf_corevm_exec_cb`): runs verified `CoreVM.lqb0_exec` directly over `LkRuntime *rt`,
   producing `live_objs`-tracked `LkNat`s for in-arena Mode-V execution.
4. **Strict Separation of Untrusted `LKSF` Declarations (`ins[0]`) vs. Trusted `LKMV` Pins
   (`ins[1]`)**:
   - `lk_sf_decode_file(rt, file_ptr, file_len, &out_decls, &out_n)`: decodes ONLY untrusted
     `LKSF` bottom-up `Name`/`Level`/`Expr`/`Declaration` streams into `rt->mh` (ZERO host
     pointers, ZERO Mode-V config/pin fields in `LKSF`!).
   - `lk_sf_decode_mode_v_blob(rt, trusted_mv_ptr, out_mv)`: decodes trusted `LKMV` Mode-V
     trigger/head/pin bundles strictly from caller-owned `ins[1]` (`u64 total_len` + `LKMV` magic,
     bounds-checked against header length + `16` MiB cap, fail-closed on `0` pins or leaks).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.Decode

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.Decode leaked arch imports: {arch.toList}"

public section

c0_header! "lk_sf_decode.h" "
#ifndef LK_SF_DECODE_H
#define LK_SF_DECODE_H

#include \"lk_env.h\"

/* Flat position-independent untrusted declaration stream (`LKSF` LE, ZERO Mode-V fields!). */
#define LK_SF_MAGIC               0x46534B4Cu
#define LK_SF_HDR_SIZE            20ULL
/* Separate caller-owned trusted Mode-V config/pins stream (`LKMV` LE, prefixed by u64 len). */
#define LK_MV_MAGIC               0x564D4B4Cu
#define LK_MV_HDR_SIZE            32ULL
#define LK_MV_MAX_BYTES           16777216ULL
#define LK_SF_MAX_TABLE_ITEMS     65536ULL
#define LK_SF_MAX_STR_LEN         65536ULL
#define LK_SF_MAX_LIST_LEN        256ULL
#define LK_SF_MAX_LIMBS           4096ULL
#define LK_SF_NO_IDX              0xFFFFFFFFu

/* Exact mirrors of `LkPinEntry` (32 B), `LkHookWorklist` (24 B),
 * `LkProofGateScratch` (80 B), and `LkWpHookConfig` (32 B). */
typedef struct {
  u64 name_obj;
  u64 expected_cinfo;
  u32 pin_kind;
  u32 _pad;
  u64 _reserved;
} LkSfPinEntry;

typedef struct {
  u64 *pairs;
  u64  cap_pairs;
  u64  max_steps;
} LkSfWorklist;

typedef struct {
  u64         *expr_stk;
  u64          expr_cap;
  u64          expr_sp;
  u64         *vis_buf;
  u64          vis_cap;
  u64          vis_len;
  u64          max_steps;
  LkSfWorklist wl;
} LkSfPgScratch;

typedef struct {
  u64           rsl_wp_name;
  u64           eval_wp_name;
  LkSfPinEntry *pins;
  u64           num_pins;
} LkSfHookCfg;

/* Binary stream cursor (`32` B, `0` stackalloc). */
typedef struct {
  u8  *buf;
  u64  len;
  u64  pos;
  u32  err;
  u32  _pad;
} LkSfCursor;

/* Temporary decoded bottom-up object tables (`48` B). */
typedef struct {
  u64 *names;
  u64  num_names;
  u64 *levels;
  u64  num_levels;
  u64 *exprs;
  u64  num_exprs;
} LkSfDecTables;

/* Decoded in-arena Mode-V configuration (`72` B, all objects RC-owned in `rt`). */
typedef struct {
  u64           rsl_wp_name;
  u64           eval_wp_name;
  u64           res_ok_head;
  u64           prod_mk_head;
  u64           cs_within_head;
  u64           cs_head;
  LkSfPinEntry *pins;
  u64           num_pins;
  u32           enabled;
  u32           _pad;
} LkSfModeVSpec;

/* Scratch header for built-in Mode-V CoreVM execution (`48` B). */
typedef struct {
  u64 prog_len;
  u64 in_len;
  u64 cfg_scr_len;
  u64 cfg_fuel;
  u64 cfg_work_len;
  u64 _pad;
} LkSfCoreVmHdr;

_Static_assert(sizeof(LkSfPinEntry) == 32, \"LkSfPinEntry size\");
_Static_assert(sizeof(LkSfWorklist) == 24, \"LkSfWorklist size\");
_Static_assert(sizeof(LkSfPgScratch) == 80, \"LkSfPgScratch size\");
_Static_assert(sizeof(LkSfHookCfg) == 32, \"LkSfHookCfg size\");
_Static_assert(sizeof(LkSfCursor) == 32, \"LkSfCursor size\");
_Static_assert(sizeof(LkSfDecTables) == 48, \"LkSfDecTables size\");
_Static_assert(sizeof(LkSfModeVSpec) == 72, \"LkSfModeVSpec size\");
_Static_assert(sizeof(LkSfCoreVmHdr) == 48, \"LkSfCoreVmHdr size\");

#endif
"

/-! ## 1. Canonical `std3` Axiom AST Checker, Direct `LkEnv` Gates, & CoreVM Runner -/

lk_c0! lkSfCanonAxiomSrc "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"lk_decl.h\"
#include \"lk_sf_decode.h\"

extern u32 lk_ro_is_ptr(u64 o);
extern u32 lk_ro_obj_tag(u64 o);
extern u64 lk_ro_ctor_get(u64 o, u32 i);
extern u32 lk_ro_ctor_get_u8(u64 o, u32 off);
extern u32 lk_ro_name_eq(u64 a, u64 b);
extern u32 lk_ro_str_eq_packed(u64 s_o, u64 sz, u64 w0, u64 w1);

u32 lk_sf_name_is_str1(u64 nm, u64 sz, u64 w0, u64 w1) {
  if (lk_ro_is_ptr(nm) == 0u || lk_ro_obj_tag(nm) != 1u) {
    return 0u;
  }
  if (lk_ro_ctor_get(nm, 0u) != 1ULL) {
    return 0u;
  }
  return lk_ro_str_eq_packed(lk_ro_ctor_get(nm, 1u), sz, w0, w1);
}

u32 lk_sf_name_is_str2(u64 nm, u64 p_sz, u64 p_w0, u64 p_w1, u64 s_sz, u64 s_w0) {
  if (lk_ro_is_ptr(nm) == 0u || lk_ro_obj_tag(nm) != 1u) {
    return 0u;
  }
  if (lk_sf_name_is_str1(lk_ro_ctor_get(nm, 0u), p_sz, p_w0, p_w1) == 0u) {
    return 0u;
  }
  return lk_ro_str_eq_packed(lk_ro_ctor_get(nm, 1u), s_sz, s_w0, 0ULL);
}

u32 lk_sf_lvl_is_one(u64 lv) {
  if (lk_ro_is_ptr(lv) == 0u || lk_ro_obj_tag(lv) != 1u) {
    return 0u;
  }
  return (lk_ro_ctor_get(lv, 0u) == 1ULL) ? 1u : 0u;
}

u32 lk_sf_lvl_is_param(u64 lv, u64 u_nm) {
  if (lk_ro_is_ptr(lv) == 0u || lk_ro_obj_tag(lv) != 4u) {
    return 0u;
  }
  return lk_ro_name_eq(lk_ro_ctor_get(lv, 0u), u_nm);
}

u32 lk_sf_lvl_is_max_one_param(u64 lv, u64 u_nm) {
  if (lk_ro_is_ptr(lv) == 0u || lk_ro_obj_tag(lv) != 2u) {
    return 0u;
  }
  if (lk_sf_lvl_is_one(lk_ro_ctor_get(lv, 0u)) == 0u) {
    return 0u;
  }
  return lk_sf_lvl_is_param(lk_ro_ctor_get(lv, 1u), u_nm);
}

u32 lk_sf_expr_is_bvar(u64 e, u64 idx) {
  if (lk_ro_is_ptr(e) == 0u || lk_ro_obj_tag(e) != 0u) {
    return 0u;
  }
  return (lk_ro_ctor_get(e, 0u) == ((idx << 1ULL) | 1ULL)) ? 1u : 0u;
}

u32 lk_sf_expr_is_sort_zero(u64 e) {
  if (lk_ro_is_ptr(e) == 0u || lk_ro_obj_tag(e) != 3u) {
    return 0u;
  }
  return (lk_ro_ctor_get(e, 0u) == 1ULL) ? 1u : 0u;
}

u32 lk_sf_expr_is_sort_param(u64 e, u64 u_nm) {
  if (lk_ro_is_ptr(e) == 0u || lk_ro_obj_tag(e) != 3u) {
    return 0u;
  }
  return lk_sf_lvl_is_param(lk_ro_ctor_get(e, 0u), u_nm);
}

u32 lk_sf_expr_is_const0(u64 e, u64 sz, u64 w0) {
  if (lk_ro_is_ptr(e) == 0u || lk_ro_obj_tag(e) != 4u) {
    return 0u;
  }
  if (lk_sf_name_is_str1(lk_ro_ctor_get(e, 0u), sz, w0, 0ULL) == 0u) {
    return 0u;
  }
  return (lk_ro_ctor_get(e, 1u) == 1ULL) ? 1u : 0u;
}

u32 lk_sf_expr_is_const1_lvl(u64 e, u64 sz, u64 w0, u32 lvl_kind, u64 u_nm) {
  if (lk_ro_is_ptr(e) == 0u || lk_ro_obj_tag(e) != 4u) {
    return 0u;
  }
  if (lk_sf_name_is_str1(lk_ro_ctor_get(e, 0u), sz, w0, 0ULL) == 0u) {
    return 0u;
  }
  u64 ls = lk_ro_ctor_get(e, 1u);
  if (lk_ro_is_ptr(ls) == 0u || lk_ro_obj_tag(ls) != 1u || lk_ro_ctor_get(ls, 1u) != 1ULL) {
    return 0u;
  }
  u64 lv = lk_ro_ctor_get(ls, 0u);
  if (lvl_kind == 0u) { return lk_sf_lvl_is_one(lv); }
  if (lvl_kind == 1u) { return lk_sf_lvl_is_param(lv, u_nm); }
  if (lvl_kind == 2u) { return lk_sf_lvl_is_max_one_param(lv, u_nm); }
  return 0u;
}

u32 lk_sf_expr_is_quot_mk_app(u64 e, u64 u_nm, u64 a_bvar) {
  if (lk_ro_is_ptr(e) == 0u || lk_ro_obj_tag(e) != 5u) { return 0u; }
  if (lk_sf_expr_is_bvar(lk_ro_ctor_get(e, 1u), a_bvar) == 0u) { return 0u; }
  u64 f1 = lk_ro_ctor_get(e, 0u);
  if (lk_ro_is_ptr(f1) == 0u || lk_ro_obj_tag(f1) != 5u) { return 0u; }
  if (lk_sf_expr_is_bvar(lk_ro_ctor_get(f1, 1u), 3ULL) == 0u) { return 0u; }
  u64 f2 = lk_ro_ctor_get(f1, 0u);
  if (lk_ro_is_ptr(f2) == 0u || lk_ro_obj_tag(f2) != 5u) { return 0u; }
  if (lk_sf_expr_is_bvar(lk_ro_ctor_get(f2, 1u), 4ULL) == 0u) { return 0u; }
  u64 hd = lk_ro_ctor_get(f2, 0u);
  if (lk_ro_is_ptr(hd) == 0u || lk_ro_obj_tag(hd) != 4u) { return 0u; }
  if (lk_sf_name_is_str2(lk_ro_ctor_get(hd, 0u),
        5ULL, 0x00000000746F7551ULL, 0ULL, 3ULL, 0x0000000000006B6DULL) == 0u) {
    return 0u;
  }
  u64 ls = lk_ro_ctor_get(hd, 1u);
  if (lk_ro_is_ptr(ls) == 0u || lk_ro_obj_tag(ls) != 1u || lk_ro_ctor_get(ls, 1u) != 1ULL) {
    return 0u;
  }
  return lk_sf_lvl_is_param(lk_ro_ctor_get(ls, 0u), u_nm);
}

/* Canonical Lean 4.38.0 propext: forall {a b : Prop}, Iff a b -> Eq.{1} Prop a b. */
u32 lk_sf_check_propext_type(u64 ty) {
  if (lk_ro_is_ptr(ty) == 0u || lk_ro_obj_tag(ty) != 7u) { return 0u; }
  if (lk_sf_expr_is_sort_zero(lk_ro_ctor_get(ty, 1u)) == 0u) { return 0u; }
  u64 b1 = lk_ro_ctor_get(ty, 2u);
  if (lk_ro_is_ptr(b1) == 0u || lk_ro_obj_tag(b1) != 7u) { return 0u; }
  if (lk_sf_expr_is_sort_zero(lk_ro_ctor_get(b1, 1u)) == 0u) { return 0u; }
  u64 b2 = lk_ro_ctor_get(b1, 2u);
  if (lk_ro_is_ptr(b2) == 0u || lk_ro_obj_tag(b2) != 7u) { return 0u; }
  u64 d_iff = lk_ro_ctor_get(b2, 1u);
  if (lk_ro_is_ptr(d_iff) == 0u || lk_ro_obj_tag(d_iff) != 5u) { return 0u; }
  if (lk_sf_expr_is_bvar(lk_ro_ctor_get(d_iff, 1u), 0ULL) == 0u) { return 0u; }
  u64 iff1 = lk_ro_ctor_get(d_iff, 0u);
  if (lk_ro_is_ptr(iff1) == 0u || lk_ro_obj_tag(iff1) != 5u) { return 0u; }
  if (lk_sf_expr_is_bvar(lk_ro_ctor_get(iff1, 1u), 1ULL) == 0u) { return 0u; }
  if (lk_sf_expr_is_const0(lk_ro_ctor_get(iff1, 0u), 4ULL, 0x0000000000666649ULL) == 0u) {
    return 0u;
  }
  u64 ret = lk_ro_ctor_get(b2, 2u);
  if (lk_ro_is_ptr(ret) == 0u || lk_ro_obj_tag(ret) != 5u) { return 0u; }
  if (lk_sf_expr_is_bvar(lk_ro_ctor_get(ret, 1u), 1ULL) == 0u) { return 0u; }
  u64 eq2 = lk_ro_ctor_get(ret, 0u);
  if (lk_ro_is_ptr(eq2) == 0u || lk_ro_obj_tag(eq2) != 5u) { return 0u; }
  if (lk_sf_expr_is_bvar(lk_ro_ctor_get(eq2, 1u), 2ULL) == 0u) { return 0u; }
  u64 eq1 = lk_ro_ctor_get(eq2, 0u);
  if (lk_ro_is_ptr(eq1) == 0u || lk_ro_obj_tag(eq1) != 5u) { return 0u; }
  if (lk_sf_expr_is_sort_zero(lk_ro_ctor_get(eq1, 1u)) == 0u) { return 0u; }
  return lk_sf_expr_is_const1_lvl(lk_ro_ctor_get(eq1, 0u), 3ULL, 0x0000000000007145ULL, 0u, 0ULL);
}

/* Canonical Lean 4.38.0 Classical.choice: forall {a : Sort u}, Nonempty.{u} a -> a. */
u32 lk_sf_check_choice_type(u64 ty, u64 u_nm) {
  if (lk_ro_is_ptr(ty) == 0u || lk_ro_obj_tag(ty) != 7u) { return 0u; }
  if (lk_sf_expr_is_sort_param(lk_ro_ctor_get(ty, 1u), u_nm) == 0u) { return 0u; }
  u64 b1 = lk_ro_ctor_get(ty, 2u);
  if (lk_ro_is_ptr(b1) == 0u || lk_ro_obj_tag(b1) != 7u) { return 0u; }
  if (lk_sf_expr_is_bvar(lk_ro_ctor_get(b1, 2u), 1ULL) == 0u) { return 0u; }
  u64 d_ne = lk_ro_ctor_get(b1, 1u);
  if (lk_ro_is_ptr(d_ne) == 0u || lk_ro_obj_tag(d_ne) != 5u) { return 0u; }
  if (lk_sf_expr_is_bvar(lk_ro_ctor_get(d_ne, 1u), 0ULL) == 0u) { return 0u; }
  return lk_sf_expr_is_const1_lvl(lk_ro_ctor_get(d_ne, 0u), 9ULL, 0x7974706D656E6F4EULL, 1u, u_nm);
}

/* Canonical Lean 4.38.0 Quot.sound:
 * forall {a : Sort u} {r : a -> a -> Prop} {x y : a}, r x y ->
 *   Eq.{max 1 u} (Quot.{u} a r) (Quot.mk.{u} a r x) (Quot.mk.{u} a r y). */
u32 lk_sf_check_quot_sound_type(u64 ty, u64 u_nm) {
  if (lk_ro_is_ptr(ty) == 0u || lk_ro_obj_tag(ty) != 7u) { return 0u; }
  if (lk_sf_expr_is_sort_param(lk_ro_ctor_get(ty, 1u), u_nm) == 0u) { return 0u; }
  u64 b1 = lk_ro_ctor_get(ty, 2u);
  if (lk_ro_is_ptr(b1) == 0u || lk_ro_obj_tag(b1) != 7u) { return 0u; }
  u64 r1 = lk_ro_ctor_get(b1, 1u);
  if (lk_ro_is_ptr(r1) == 0u || lk_ro_obj_tag(r1) != 7u) { return 0u; }
  if (lk_sf_expr_is_bvar(lk_ro_ctor_get(r1, 1u), 0ULL) == 0u) { return 0u; }
  u64 r2 = lk_ro_ctor_get(r1, 2u);
  if (lk_ro_is_ptr(r2) == 0u || lk_ro_obj_tag(r2) != 7u) { return 0u; }
  if (lk_sf_expr_is_bvar(lk_ro_ctor_get(r2, 1u), 1ULL) == 0u) { return 0u; }
  if (lk_sf_expr_is_sort_zero(lk_ro_ctor_get(r2, 2u)) == 0u) { return 0u; }
  u64 b2 = lk_ro_ctor_get(b1, 2u);
  if (lk_ro_is_ptr(b2) == 0u || lk_ro_obj_tag(b2) != 7u) { return 0u; }
  if (lk_sf_expr_is_bvar(lk_ro_ctor_get(b2, 1u), 1ULL) == 0u) { return 0u; }
  u64 b3 = lk_ro_ctor_get(b2, 2u);
  if (lk_ro_is_ptr(b3) == 0u || lk_ro_obj_tag(b3) != 7u) { return 0u; }
  if (lk_sf_expr_is_bvar(lk_ro_ctor_get(b3, 1u), 2ULL) == 0u) { return 0u; }
  u64 b4 = lk_ro_ctor_get(b3, 2u);
  if (lk_ro_is_ptr(b4) == 0u || lk_ro_obj_tag(b4) != 7u) { return 0u; }
  u64 h_ty = lk_ro_ctor_get(b4, 1u);
  if (lk_ro_is_ptr(h_ty) == 0u || lk_ro_obj_tag(h_ty) != 5u) { return 0u; }
  if (lk_sf_expr_is_bvar(lk_ro_ctor_get(h_ty, 1u), 0ULL) == 0u) { return 0u; }
  u64 h1 = lk_ro_ctor_get(h_ty, 0u);
  if (lk_ro_is_ptr(h1) == 0u || lk_ro_obj_tag(h1) != 5u) { return 0u; }
  if (lk_sf_expr_is_bvar(lk_ro_ctor_get(h1, 1u), 1ULL) == 0u) { return 0u; }
  if (lk_sf_expr_is_bvar(lk_ro_ctor_get(h1, 0u), 2ULL) == 0u) { return 0u; }
  u64 ret = lk_ro_ctor_get(b4, 2u);
  if (lk_ro_is_ptr(ret) == 0u || lk_ro_obj_tag(ret) != 5u) { return 0u; }
  if (lk_sf_expr_is_quot_mk_app(lk_ro_ctor_get(ret, 1u), u_nm, 1ULL) == 0u) { return 0u; }
  u64 eq2 = lk_ro_ctor_get(ret, 0u);
  if (lk_ro_is_ptr(eq2) == 0u || lk_ro_obj_tag(eq2) != 5u) { return 0u; }
  if (lk_sf_expr_is_quot_mk_app(lk_ro_ctor_get(eq2, 1u), u_nm, 2ULL) == 0u) { return 0u; }
  u64 eq1 = lk_ro_ctor_get(eq2, 0u);
  if (lk_ro_is_ptr(eq1) == 0u || lk_ro_obj_tag(eq1) != 5u) { return 0u; }
  u64 qt = lk_ro_ctor_get(eq1, 1u);
  if (lk_ro_is_ptr(qt) == 0u || lk_ro_obj_tag(qt) != 5u) { return 0u; }
  if (lk_sf_expr_is_bvar(lk_ro_ctor_get(qt, 1u), 3ULL) == 0u) { return 0u; }
  u64 qt1 = lk_ro_ctor_get(qt, 0u);
  if (lk_ro_is_ptr(qt1) == 0u || lk_ro_obj_tag(qt1) != 5u) { return 0u; }
  if (lk_sf_expr_is_bvar(lk_ro_ctor_get(qt1, 1u), 4ULL) == 0u) { return 0u; }
  if (lk_sf_expr_is_const1_lvl(lk_ro_ctor_get(qt1, 0u),
        5ULL, 0x00000000746F7551ULL, 1u, u_nm) == 0u) {
    return 0u;
  }
  return lk_sf_expr_is_const1_lvl(lk_ro_ctor_get(eq1, 0u),
      3ULL, 0x0000000000007145ULL, 2u, u_nm);
}

/* Strictly read-only canonical std3 axiom verifier (name + isUnsafe==0 + lparams + AST). */
u32 lk_sf_check_canon_std3_axiom(u64 ci_o) {
  if (lk_ro_is_ptr(ci_o) == 0u || lk_ro_obj_tag(ci_o) != LK_CINFO_AXIOM) {
    return 0u;
  }
  u64 v = lk_ro_ctor_get(ci_o, 0u);
  if (lk_ro_is_ptr(v) == 0u || lk_ro_ctor_get_u8(v, LK_AXVAL_IS_UNSAFE_OFF) != 0u) {
    return 0u;
  }
  u64 cval = lk_ro_ctor_get(v, 0u);
  if (lk_ro_is_ptr(cval) == 0u) {
    return 0u;
  }
  u64 nm = lk_ro_ctor_get(cval, 0u);
  u64 lps = lk_ro_ctor_get(cval, 1u);
  u64 ty = lk_ro_ctor_get(cval, 2u);
  if (lk_sf_name_is_str1(nm, 8ULL, 0x00747865706F7270ULL, 0ULL) != 0u) {
    if (lps != 1ULL) { return 0u; }
    return lk_sf_check_propext_type(ty);
  }
  if (lk_ro_is_ptr(lps) == 0u || lk_ro_obj_tag(lps) != 1u || lk_ro_ctor_get(lps, 1u) != 1ULL) {
    return 0u;
  }
  u64 u_nm = lk_ro_ctor_get(lps, 0u);
  if (lk_ro_is_ptr(u_nm) == 0u) {
    return 0u;
  }
  if (lk_sf_name_is_str2(nm, 5ULL, 0x00000000746F7551ULL, 0ULL,
        6ULL, 0x000000646E756F73ULL) != 0u) {
    return lk_sf_check_quot_sound_type(ty, u_nm);
  }
  if (lk_sf_name_is_str2(nm, 10ULL, 0x6163697373616C43ULL, 0x000000000000006CULL,
        7ULL, 0x00006563696F6863ULL) != 0u) {
    return lk_sf_check_choice_type(ty, u_nm);
  }
  return 0u;
}
"

lk_c0! lkSfGateSrc "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_decl.h\"
#include \"lk_sf_decode.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_nat_from_u64(LkRuntime *rt, u64 n);
extern u64 lk_finish_mpz_limbs(LkRuntime *rt, u64 lp, u64 nlimbs);
extern u64 lk_cinfo_name(u64 ci);
extern u64 lk_sf_env_find_local(BiPool *pool, LkEnv *env, u64 name);
extern u32 lk_env_clean_valid(LkEnv *env);
extern u32 lk_env_is_entry_clean(BiPool *pool, LkEnv *env, u64 name);
extern u32 lk_env_pins_cache_hit(LkEnv *env, u64 pins_ptr, u64 num_pins);
extern void lk_env_pins_cache_set(LkEnv *env, u64 pins_ptr, u64 num_pins);
extern u32 lk_ro_is_ptr(u64 o);
extern u32 lk_ro_obj_tag(u64 o);
extern u64 lk_ro_ctor_get(u64 o, u32 i);
extern u32 lk_ro_name_eq(u64 a, u64 b);
extern u32 lk_ro_expr_is_ground(u64 o);
extern u32 lk_sf_check_canon_std3_axiom(u64 ci_o);
extern u32 lk_ro_name_is_std_quot(u64 nm_o);
extern u32 lk_ro_cinfo_is_safe_decl(u64 ci_o);
extern u32 lk_ro_enqueue_cinfo_names(u64 ci_o, u64 *vis, u64 vis_cap, u64 *vis_len_out);
extern u32 lk_ro_push_cinfo_exprs(u64 ci_o, u64 *stk, u64 cap, u64 *sp_out);
extern u64 lk_ro_scan_expr_stk(LkSfPgScratch *sc, u64 data_mask, u64 steps);
extern u32 lk_ro_check_pin_entry(u64 got_ci, u64 exp_ci, u32 pin_kind, LkSfWorklist *wl);
extern u32 lk_ro_sized_bytes_len(u64 o, u64 *out_len);
extern u32 lk_ro_sized_bytes_copy(u64 o, u8 *dst, u64 cap, u64 *out_len);
extern u64 lqb0_validate_mod(u8 *mod_ptr, u64 mod_len);
extern u64 lqb0_load_le(u8 *buf, u64 addr, u64 w);
extern u64 lqb0_exec(
    u8 *mod_ptr, u64 mod_len, u8 *in_ptr, u64 in_len, u8 *work_ptr, u8 *cfg_ptr);

/* Look up `nm` in `seen[0..seen_len-1]` via `lk_ro_name_eq`, returning index or `seen_len`. */
u64 lk_sf_seen_find(u64 *seen, u64 seen_len, u64 nm) {
  u64 i = 0ULL;
  while (i < seen_len) {
    if (seen[i] == nm || lk_ro_name_eq(seen[i], nm) != 0u) {
      return i;
    }
    i = i + 1ULL;
  }
  return seen_len;
}

/* Phase-2 inner DFS dependency-push helper (`0` stackalloc; uses slab slots +13392/+13400):
 * pushes each `deps_buf[0..vis_len-1]` onto `dfs_stk`, failing closed on gray cycle
 * (`seen_state[j] == 1ULL`) or table capacity overflow (`seen_len >= 256 || dfs_sp >= 512`). */
u32 lk_sf_dfs_push_deps(u64 raw, u64 vis_len) {
  u64 *deps_buf = (u64 *)(raw + 2128ULL);
  u64 *seen_names = (u64 *)(raw + 5200ULL);
  u64 *seen_state = (u64 *)(raw + 7248ULL);
  u64 *dfs_stk = (u64 *)(raw + 9296ULL);
  u64 seen_len = *(u64 *)(raw + 13392ULL);
  u64 dfs_sp = *(u64 *)(raw + 13400ULL);
  u64 k = 0ULL;
  while (k < vis_len) {
    u64 dep = deps_buf[k];
    u64 j = lk_sf_seen_find(seen_names, seen_len, dep);
    if (j < seen_len) {
      if (seen_state[j] == 1ULL) {
        return 0u;
      }
      if (seen_state[j] == 0ULL) {
        if (dfs_sp >= 512ULL) {
          return 0u;
        }
        dfs_stk[dfs_sp] = j;
        dfs_sp = dfs_sp + 1ULL;
      }
    } else {
      if (seen_len >= 256ULL || dfs_sp >= 512ULL) {
        return 0u;
      }
      seen_names[seen_len] = dep;
      seen_state[seen_len] = 0ULL;
      dfs_stk[dfs_sp] = seen_len;
      dfs_sp = dfs_sp + 1ULL;
      seen_len = seen_len + 1ULL;
    }
    k = k + 1ULL;
  }
  *(u64 *)(raw + 13392ULL) = seen_len;
  *(u64 *)(raw + 13400ULL) = dfs_sp;
  return 1u;
}

/* Phase-2 per-declaration scan + dep-push helper (`0` stackalloc):
 * enqueues `ci`'s referenced names, pushes `ci`'s exprs, scans with `dmask` (checking
 * `hasLevelParam` when monomorphic), and invokes `lk_sf_dfs_push_deps`. Returns updated `steps`
 * on success or `0xFFFFFFFFFFFFFFFFULL` on any failure. */
u64 lk_sf_dfs_scan_cinfo(u64 raw, u64 ci, u64 steps) {
  LkSfPgScratch *sc = (LkSfPgScratch *)raw;
  u64 *expr_stk = (u64 *)(raw + 80ULL);
  u64 *deps_buf = (u64 *)(raw + 2128ULL);
  sc->vis_len = 0ULL;
  if (lk_ro_enqueue_cinfo_names(ci, deps_buf, 128ULL, &sc->vis_len) == 0u) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  sc->expr_sp = 0ULL;
  if (lk_ro_push_cinfo_exprs(ci, expr_stk, 256ULL, &sc->expr_sp) == 0u) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  u64 v = lk_ro_ctor_get(ci, 0u);
  u64 cval = lk_ro_ctor_get(v, 0u);
  u64 dmask = 0x0000070000000000ULL;
  if (lk_ro_ctor_get(cval, 1u) == 1ULL) {
    dmask = 0x00000F0000000000ULL;
  }
  u64 steps2 = lk_ro_scan_expr_stk(sc, dmask, steps);
  if (sc->expr_sp != 0ULL) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  if (lk_sf_dfs_push_deps(raw, sc->vis_len) == 0u) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  return steps2;
}

/* Direct local-`LkEnv` transitive `<= std3` + cycle-detecting proof-term gate (`0` split-view!):
 * - Inspects `env : LkEnv *` directly via `lk_sf_env_find_local` (rejects `upstream_env != 0`).
 * - Rejects non-ground exprs, loose bvars, fvar/mvar/Level.mvar, unknown constants,
 *   `opaque`/`partial`/`unsafe`, non-canonical/non-std3 axioms (incl. `sorryAx` & spoofed
 *   `propext`), shadowing of `{Quot, Quot.mk, Quot.lift, Quot.ind}`, key/cval.name spoofing,
 *   and `defn`/`thm` dependency cycles! */
u32 lk_sf_check_expr_std3(LkRuntime *rt, LkEnv *env, u64 proof_o) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL || env->upstream_env != 0ULL) {
    return 0u;
  }
  if (lk_ro_is_ptr(proof_o) == 0u || lk_ro_expr_is_ground(proof_o) == 0u) {
    return 0u;
  }
  /* [STD3-CLEAN-CACHE] O(1) top-level const fast path when clean_valid == 1. */
  if (lk_env_clean_valid(env) != 0u && lk_ro_obj_tag(proof_o) == 4u &&
      lk_ro_ctor_get(proof_o, 1u) == 1ULL &&
      lk_env_is_entry_clean((BiPool *)0ULL, env, lk_ro_ctor_get(proof_o, 0u)) != 0u) {
    return 1u;
  }
  /* Single 13408-byte scratch slab:
   * +0:     LkSfPgScratch (80 B)
   * +80:    expr_stk[256] (2048 B)
   * +2128:  deps_buf[128] (1024 B)
   * +3152:  wl.pairs[256] (2048 B, cap_pairs = 128)
   * +5200:  seen_names[256] (2048 B)
   * +7248:  seen_state[256] (2048 B: 0=unvisited, 1=gray/active, 2=black/done)
   * +9296:  dfs_stk[512] (4096 B, bit 63 = post-order close marker)
   * +13392: seen_len slot (8 B)
   * +13400: dfs_sp slot (8 B) */
  u64 raw = c0_mheap_malloc(&rt->mh, 13408ULL);
  if (raw == 0ULL) {
    return 0u;
  }
  LkSfPgScratch *sc = (LkSfPgScratch *)raw;
  u64 *expr_stk = (u64 *)(raw + 80ULL);
  u64 *deps_buf = (u64 *)(raw + 2128ULL);
  u64 *wl_pairs = (u64 *)(raw + 3152ULL);
  u64 *seen_names = (u64 *)(raw + 5200ULL);
  u64 *seen_state = (u64 *)(raw + 7248ULL);
  u64 *dfs_stk = (u64 *)(raw + 9296ULL);
  sc->expr_stk = expr_stk;
  sc->expr_cap = 256ULL;
  sc->expr_sp = 1ULL;
  sc->vis_buf = deps_buf;
  sc->vis_cap = 128ULL;
  sc->vis_len = 0ULL;
  sc->max_steps = 65536ULL;
  sc->wl.pairs = wl_pairs;
  sc->wl.cap_pairs = 128ULL;
  sc->wl.max_steps = 65536ULL;
  expr_stk[0ULL] = proof_o;
  u64 steps = lk_ro_scan_expr_stk(sc, 0x00000F0000000000ULL, 0ULL);
  if (sc->expr_sp != 0ULL) {
    c0_mheap_free(&rt->mh, raw);
    return 0u;
  }
  u64 seen_len = 0ULL;
  u64 dfs_sp = 0ULL;
  u64 k0 = 0ULL;
  while (k0 < sc->vis_len) {
    if (seen_len >= 256ULL || dfs_sp >= 512ULL) {
      c0_mheap_free(&rt->mh, raw);
      return 0u;
    }
    seen_names[seen_len] = deps_buf[k0];
    seen_state[seen_len] = 0ULL;
    dfs_stk[dfs_sp] = seen_len;
    dfs_sp = dfs_sp + 1ULL;
    seen_len = seen_len + 1ULL;
    k0 = k0 + 1ULL;
  }
  u32 ok = 1u;
  while (dfs_sp > 0ULL) {
    if (steps >= 65536ULL) {
      ok = 0u;
      break;
    }
    steps = steps + 1ULL;
    dfs_sp = dfs_sp - 1ULL;
    u64 item = dfs_stk[dfs_sp];
    if ((item & 0x8000000000000000ULL) != 0ULL) {
      u64 cidx = item & 0x7FFFFFFFFFFFFFFFULL;
      seen_state[cidx] = 2ULL;
      continue;
    }
    if (seen_state[item] == 2ULL) {
      continue;
    }
    if (seen_state[item] == 1ULL) {
      ok = 0u;
      break;
    }
    u64 nm = seen_names[item];
    /* [STD3-CLEAN-CACHE] O(1) leaf pruning for already-clean constants when clean_valid == 1. */
    if (lk_env_is_entry_clean((BiPool *)0ULL, env, nm) != 0u) {
      seen_state[item] = 2ULL;
      continue;
    }
    u64 ci = lk_sf_env_find_local((BiPool *)0ULL, env, nm);
    if (ci == 0ULL || lk_ro_cinfo_is_safe_decl(ci) == 0u) {
      ok = 0u;
      break;
    }
    if (lk_ro_name_eq(lk_cinfo_name(ci), nm) == 0u) {
      ok = 0u;
      break;
    }
    u32 ci_tag = lk_ro_obj_tag(ci);
    if (ci_tag == LK_CINFO_AXIOM) {
      if (lk_sf_check_canon_std3_axiom(ci) == 0u) {
        ok = 0u;
        break;
      }
    } else if (ci_tag == LK_CINFO_QUOT) {
      if (lk_ro_name_is_std_quot(nm) == 0u) {
        ok = 0u;
        break;
      }
    } else {
      if (lk_ro_name_is_std_quot(nm) != 0u) {
        ok = 0u;
        break;
      }
    }
    if (ci_tag == LK_CINFO_DEFN || ci_tag == LK_CINFO_THM) {
      if (dfs_sp >= 512ULL) {
        ok = 0u;
        break;
      }
      seen_state[item] = 1ULL;
      dfs_stk[dfs_sp] = item | 0x8000000000000000ULL;
      dfs_sp = dfs_sp + 1ULL;
    } else {
      seen_state[item] = 2ULL;
    }
    *(u64 *)(raw + 13392ULL) = seen_len;
    *(u64 *)(raw + 13400ULL) = dfs_sp;
    steps = lk_sf_dfs_scan_cinfo(raw, ci, steps);
    if (steps == 0xFFFFFFFFFFFFFFFFULL) {
      ok = 0u;
      break;
    }
    seen_len = *(u64 *)(raw + 13392ULL);
    dfs_sp = *(u64 *)(raw + 13400ULL);
  }
  c0_mheap_free(&rt->mh, raw);
  return ok;
}

/* Direct local-`LkEnv` pin verifier (fail-closed on `num_pins == 0`, `upstream_env != 0`,
 * missing constant, or pin mismatch). */
u32 lk_sf_verify_env_pinned(
    LkRuntime *rt, LkEnv *env, LkSfPinEntry *pins, u64 num_pins) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL || env->upstream_env != 0ULL) {
    return 0u;
  }
  if ((u64)pins == 0ULL || num_pins == 0ULL) {
    return 0u;
  }
  /* [STD3-CLEAN-CACHE] Content-hashed EnvPinned cache key (blocks pointer-reuse collisions). */
  u64 pin_key = 0ULL;
  if (lk_env_clean_valid(env) != 0u && num_pins <= 65535ULL) {
    pin_key = 0xCBF29CE484222325ULL ^ (u64)pins;
    u64 hi = 0ULL;
    while (hi < num_pins) {
      pin_key = (pin_key ^ pins[hi].name_obj) * 0x00000100000001B3ULL;
      pin_key = (pin_key ^ pins[hi].expected_cinfo) * 0x00000100000001B3ULL;
      pin_key = (pin_key ^ (u64)pins[hi].pin_kind) * 0x00000100000001B3ULL;
      hi = hi + 1ULL;
    }
    pin_key = pin_key | 1ULL;
    if (lk_env_pins_cache_hit(env, pin_key, num_pins) != 0u) {
      return 1u;
    }
  }
  u64 raw = c0_mheap_malloc(&rt->mh, 2072ULL);
  if (raw == 0ULL) {
    return 0u;
  }
  LkSfWorklist *wl = (LkSfWorklist *)raw;
  wl->pairs = (u64 *)(raw + 24ULL);
  wl->cap_pairs = 128ULL;
  wl->max_steps = 65536ULL;
  u64 i = 0ULL;
  u32 ok = 1u;
  while (i < num_pins) {
    u64 got_ci = lk_sf_env_find_local((BiPool *)0ULL, env, pins[i].name_obj);
    if (got_ci == 0ULL) {
      ok = 0u;
      break;
    }
    if (lk_ro_check_pin_entry(got_ci, pins[i].expected_cinfo, pins[i].pin_kind, wl) == 0u) {
      ok = 0u;
      break;
    }
    i = i + 1ULL;
  }
  c0_mheap_free(&rt->mh, raw);
  /* [STD3-CLEAN-CACHE] Cache verified EnvPinned monotonically when clean_valid == 1. */
  if (ok != 0u && pin_key != 0ULL) {
    lk_env_pins_cache_set(env, pin_key, num_pins);
  }
  return ok;
}

/* RC-faithful `SizedBytes -> LkNat` constructor (tracks `rt->live_objs` & `rt->live_mpz_limbs`). */
u64 lk_sf_nat_from_sized_bytes(LkRuntime *rt, u8 *buf, u64 len) {
  if ((u64)rt == 0ULL || len >= 268435456ULL) {
    return 0ULL;
  }
  if (len <= 7ULL) {
    u64 v = 1ULL << (len << 3ULL);
    u64 i = 0ULL;
    while (i < len) {
      v = v | (((u64)buf[i]) << (i << 3ULL));
      i = i + 1ULL;
    }
    return (v << 1ULL) | 1ULL;
  }
  u64 nlimbs = (len >> 3ULL) + 1ULL;
  u64 lp = c0_mheap_malloc(&rt->mh, nlimbs << 3ULL);
  if (lp == 0ULL) {
    return 0ULL;
  }
  u64 *limbs = (u64 *)lp;
  u64 full_words = len >> 3ULL;
  u64 w = 0ULL;
  while (w < full_words) {
    u64 base = w << 3ULL;
    limbs[w] = ((u64)buf[base]) |
               (((u64)buf[base + 1ULL]) << 8ULL) |
               (((u64)buf[base + 2ULL]) << 16ULL) |
               (((u64)buf[base + 3ULL]) << 24ULL) |
               (((u64)buf[base + 4ULL]) << 32ULL) |
               (((u64)buf[base + 5ULL]) << 40ULL) |
               (((u64)buf[base + 6ULL]) << 48ULL) |
               (((u64)buf[base + 7ULL]) << 56ULL);
    w = w + 1ULL;
  }
  u64 rem = len & 7ULL;
  u64 tail = 1ULL << (rem << 3ULL);
  u64 base = full_words << 3ULL;
  u64 b = 0ULL;
  while (b < rem) {
    tail = tail | (((u64)buf[base + b]) << (b << 3ULL));
    b = b + 1ULL;
  }
  limbs[full_words] = tail;
  return lk_finish_mpz_limbs(rt, lp, nlimbs);
}

/* Built-in verified Mode-V `CoreVM.lqb0_exec` runner (`<= 6` args, `0` stackalloc, RC-clean). */
u32 lk_sf_corevm_exec_cb(
    LkRuntime *rt, u64 prog_nat, u64 inbuf_nat, u64 scr_len,
    u64 *out_rc_nat, u64 *out_buf_nat) {
  if ((u64)rt == 0ULL || (u64)out_rc_nat == 0ULL || (u64)out_buf_nat == 0ULL) {
    return 0u;
  }
  if (scr_len > 16384ULL) {
    return 0u;
  }
  u64 hdr_raw = c0_mheap_malloc(&rt->mh, 48ULL);
  if (hdr_raw == 0ULL) {
    return 0u;
  }
  LkSfCoreVmHdr *hdr = (LkSfCoreVmHdr *)hdr_raw;
  hdr->prog_len = 0ULL;
  hdr->in_len = 0ULL;
  if (lk_ro_sized_bytes_len(prog_nat, &hdr->prog_len) == 0u ||
      lk_ro_sized_bytes_len(inbuf_nat, &hdr->in_len) == 0u) {
    c0_mheap_free(&rt->mh, hdr_raw);
    return 0u;
  }
  u64 plen = hdr->prog_len;
  u64 ilen = hdr->in_len;
  if (plen < 16ULL || plen > 16384ULL || ilen > 4096ULL) {
    c0_mheap_free(&rt->mh, hdr_raw);
    return 0u;
  }
  u64 pbuf_raw = c0_mheap_malloc(&rt->mh, plen);
  if (pbuf_raw == 0ULL) {
    c0_mheap_free(&rt->mh, hdr_raw);
    return 0u;
  }
  u64 ibuf_raw = c0_mheap_malloc(&rt->mh, (ilen > 0ULL) ? ilen : 1ULL);
  if (ibuf_raw == 0ULL) {
    c0_mheap_free(&rt->mh, pbuf_raw);
    c0_mheap_free(&rt->mh, hdr_raw);
    return 0u;
  }
  u8 *pbuf = (u8 *)pbuf_raw;
  u8 *ibuf = (u8 *)ibuf_raw;
  if (lk_ro_sized_bytes_copy(prog_nat, pbuf, plen, &hdr->prog_len) == 0u ||
      lk_ro_sized_bytes_copy(inbuf_nat, ibuf, (ilen > 0ULL) ? ilen : 1ULL, &hdr->in_len) == 0u) {
    c0_mheap_free(&rt->mh, ibuf_raw);
    c0_mheap_free(&rt->mh, pbuf_raw);
    c0_mheap_free(&rt->mh, hdr_raw);
    return 0u;
  }
  if (lqb0_validate_mod(pbuf, plen) == 0ULL) {
    c0_mheap_free(&rt->mh, ibuf_raw);
    c0_mheap_free(&rt->mh, pbuf_raw);
    c0_mheap_free(&rt->mh, hdr_raw);
    return 0u;
  }
  u64 w1 = lqb0_load_le(pbuf, 8ULL, 8ULL);
  u64 out_len = w1 & 0xFFFFFFFFULL;
  u64 max_depth = w1 >> 32ULL;
  if (out_len > 4096ULL || max_depth > 64ULL) {
    c0_mheap_free(&rt->mh, ibuf_raw);
    c0_mheap_free(&rt->mh, pbuf_raw);
    c0_mheap_free(&rt->mh, hdr_raw);
    return 0u;
  }
  u64 arena_len = ilen + out_len + scr_len;
  u64 arena_aligned = ((arena_len + 7ULL) >> 3ULL) << 3ULL;
  u64 need_work = 16ULL + arena_aligned + 64ULL + (max_depth + 1ULL) * 2080ULL;
  u64 wbuf_raw = c0_mheap_malloc(&rt->mh, need_work);
  if (wbuf_raw == 0ULL) {
    c0_mheap_free(&rt->mh, ibuf_raw);
    c0_mheap_free(&rt->mh, pbuf_raw);
    c0_mheap_free(&rt->mh, hdr_raw);
    return 0u;
  }
  u8 *wbuf = (u8 *)wbuf_raw;
  hdr->cfg_scr_len = scr_len;
  hdr->cfg_fuel = 1048576ULL;
  hdr->cfg_work_len = need_work;
  u64 st = lqb0_exec(pbuf, plen, ibuf, ilen, wbuf, (u8 *)&hdr->cfg_scr_len);
  u32 ret = 0u;
  if (st == 0ULL) {
    u64 rc_val = lqb0_load_le(wbuf, 0ULL, 8ULL);
    u64 res_len = lqb0_load_le(wbuf, 8ULL, 8ULL);
    if (res_len <= out_len) {
      u64 rc_nat = lk_nat_from_u64(rt, rc_val);
      if (rc_nat != 0ULL) {
        u64 buf_nat = lk_sf_nat_from_sized_bytes(rt, wbuf + 16ULL + ilen, res_len);
        if (buf_nat != 0ULL) {
          *out_rc_nat = rc_nat;
          *out_buf_nat = buf_nat;
          ret = 1u;
        } else {
          (void)lk_dec(rt, rc_nat);
        }
      }
    }
  }
  c0_mheap_free(&rt->mh, wbuf_raw);
  c0_mheap_free(&rt->mh, ibuf_raw);
  c0_mheap_free(&rt->mh, pbuf_raw);
  c0_mheap_free(&rt->mh, hdr_raw);
  return ret;
}
"

/-! ## 2. Position-Independent Flat `LKSF` Binary Stream Decoder (`0` Host Pointers) -/

lk_c0! lkSfDecPrimSrc "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_sf_decode.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_alloc_string(LkRuntime *rt, u64 sz, u64 cap, u64 utf8_len);
extern u64 lk_nat_from_u64(LkRuntime *rt, u64 n);
extern u64 lk_alloc_mpz_limbs(LkRuntime *rt, u64 *src, u64 nlimbs);
extern u64 lk_list_nil(void);
extern u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
extern u64 lk_name_anon(void);
extern u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
extern u64 lk_name_mk_num(LkRuntime *rt, u64 pre, u64 num);
extern u64 lk_level_zero(void);
extern u64 lk_level_mk_succ(LkRuntime *rt, u64 u);
extern u64 lk_level_mk_max_raw(LkRuntime *rt, u64 u, u64 v);
extern u64 lk_level_mk_imax_raw(LkRuntime *rt, u64 u, u64 v);
extern u64 lk_level_mk_param(LkRuntime *rt, u64 name);
extern u64 lk_lit_mk_nat(LkRuntime *rt, u64 n);
extern u64 lk_lit_mk_str(LkRuntime *rt, u64 s);
extern u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
extern u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
extern u64 lk_expr_mk_const(LkRuntime *rt, u64 name, u64 us);
extern u64 lk_expr_mk_app(LkRuntime *rt, u64 fn, u64 arg);
extern u64 lk_expr_mk_lam(LkRuntime *rt, u64 name, u64 ty, u64 body, u32 bi);
extern u64 lk_expr_mk_forall(LkRuntime *rt, u64 name, u64 ty, u64 body, u32 bi);
extern u64 lk_expr_mk_let(LkRuntime *rt, u64 name, u64 ty, u64 val, u64 body, u32 nondep);
extern u64 lk_expr_mk_lit(LkRuntime *rt, u64 lit);
extern u64 lk_expr_mk_mdata(LkRuntime *rt, u64 md, u64 e);
extern u64 lk_expr_mk_proj(LkRuntime *rt, u64 sname, u64 idx, u64 e);

u32 lk_sf_cur_u8(LkSfCursor *c) {
  if (c->err != 0u || c->pos >= c->len) {
    c->err = 1u;
    return 0u;
  }
  u32 v = (u32)c->buf[c->pos];
  c->pos = c->pos + 1ULL;
  return v;
}

u32 lk_sf_cur_u32(LkSfCursor *c) {
  if (c->err != 0u || c->pos > c->len || c->len - c->pos < 4ULL) {
    c->err = 1u;
    return 0u;
  }
  u8 *b = c->buf;
  u64 p = c->pos;
  u32 v = ((u32)b[p]) |
          (((u32)b[p + 1ULL]) << 8u) |
          (((u32)b[p + 2ULL]) << 16u) |
          (((u32)b[p + 3ULL]) << 24u);
  c->pos = p + 4ULL;
  return v;
}

u64 lk_sf_cur_u64(LkSfCursor *c) {
  if (c->err != 0u || c->pos > c->len || c->len - c->pos < 8ULL) {
    c->err = 1u;
    return 0ULL;
  }
  u8 *b = c->buf;
  u64 p = c->pos;
  u64 v = ((u64)b[p]) |
          (((u64)b[p + 1ULL]) << 8ULL) |
          (((u64)b[p + 2ULL]) << 16ULL) |
          (((u64)b[p + 3ULL]) << 24ULL) |
          (((u64)b[p + 4ULL]) << 32ULL) |
          (((u64)b[p + 5ULL]) << 40ULL) |
          (((u64)b[p + 6ULL]) << 48ULL) |
          (((u64)b[p + 7ULL]) << 56ULL);
  c->pos = p + 8ULL;
  return v;
}

void lk_sf_free_obj_array(LkRuntime *rt, u64 *arr, u64 len) {
  if ((u64)rt == 0ULL || (u64)arr == 0ULL) {
    return;
  }
  u64 i = 0ULL;
  while (i < len) {
    if (arr[i] != 0ULL) {
      (void)lk_dec(rt, arr[i]);
    }
    i = i + 1ULL;
  }
  c0_mheap_free(&rt->mh, (u64)arr);
}

u64 * lk_sf_alloc_zero_u64s(LkRuntime *rt, u64 count) {
  if (count == 0ULL) {
    return (u64 *)0ULL;
  }
  u64 raw = c0_mheap_malloc(&rt->mh, count << 3ULL);
  if (raw == 0ULL) {
    return (u64 *)0ULL;
  }
  u64 *arr = (u64 *)raw;
  u64 i = 0ULL;
  while (i < count) {
    arr[i] = 0ULL;
    i = i + 1ULL;
  }
  return arr;
}

u64 lk_sf_dec_string(LkRuntime *rt, LkSfCursor *c) {
  u64 slen = (u64)lk_sf_cur_u32(c);
  if (c->err != 0u || slen > LK_SF_MAX_STR_LEN || c->len - c->pos < slen) {
    c->err = 1u;
    return 0ULL;
  }
  u8 *src = c->buf + c->pos;
  u64 utf8_len = 0ULL;
  u64 i = 0ULL;
  while (i < slen) {
    if ((((u32)src[i]) & 0xC0u) != 0x80u) {
      utf8_len = utf8_len + 1ULL;
    }
    i = i + 1ULL;
  }
  u64 s = lk_alloc_string(rt, slen + 1ULL, slen + 1ULL, utf8_len);
  if (s == 0ULL) {
    c->err = 2u;
    return 0ULL;
  }
  u8 *dst = (u8 *)(s + 32ULL);
  i = 0ULL;
  while (i < slen) {
    dst[i] = src[i];
    i = i + 1ULL;
  }
  dst[slen] = (u8)0u;
  c->pos = c->pos + slen;
  return s;
}

u64 lk_sf_dec_idx_list(LkRuntime *rt, LkSfCursor *c, u64 *table, u64 table_len) {
  u64 cnt = (u64)lk_sf_cur_u32(c);
  if (c->err != 0u || cnt > LK_SF_MAX_LIST_LEN || c->len - c->pos < (cnt << 2ULL)) {
    c->err = 1u;
    return 0ULL;
  }
  u64 base = c->pos;
  u8 *b = c->buf;
  u64 acc = lk_list_nil();
  u64 k = cnt;
  while (k > 0ULL) {
    k = k - 1ULL;
    u64 p = base + (k << 2ULL);
    u64 idx = (u64)(((u32)b[p]) |
                    (((u32)b[p + 1ULL]) << 8u) |
                    (((u32)b[p + 2ULL]) << 16u) |
                    (((u32)b[p + 3ULL]) << 24u));
    if (idx >= table_len) {
      (void)lk_dec(rt, acc);
      c->err = 1u;
      return 0ULL;
    }
    u64 item = table[idx];
    lk_inc(item);
    acc = lk_list_cons(rt, item, acc);
    if (acc == 0ULL) {
      c->err = 2u;
      return 0ULL;
    }
  }
  c->pos = base + (cnt << 2ULL);
  return acc;
}

u32 lk_sf_dec_names(LkRuntime *rt, LkSfCursor *c, u64 *names, u64 num_names) {
  u64 i = 0ULL;
  while (i < num_names) {
    u32 tag = lk_sf_cur_u8(c);
    if (c->err != 0u) {
      return 0u;
    }
    if (tag == 0u) {
      names[i] = lk_name_anon();
    } else if (tag == 1u) {
      u64 pre = (u64)lk_sf_cur_u32(c);
      if (c->err != 0u || pre >= i) {
        c->err = 1u;
        return 0u;
      }
      u64 s = lk_sf_dec_string(rt, c);
      if (s == 0ULL) {
        return 0u;
      }
      lk_inc(names[pre]);
      u64 nm = lk_name_mk_str(rt, names[pre], s);
      if (nm == 0ULL) {
        c->err = 2u;
        return 0u;
      }
      names[i] = nm;
    } else if (tag == 2u) {
      u64 pre = (u64)lk_sf_cur_u32(c);
      u64 num_v = lk_sf_cur_u64(c);
      if (c->err != 0u || pre >= i) {
        c->err = 1u;
        return 0u;
      }
      u64 nv = lk_nat_from_u64(rt, num_v);
      if (nv == 0ULL) {
        c->err = 2u;
        return 0u;
      }
      lk_inc(names[pre]);
      u64 nm = lk_name_mk_num(rt, names[pre], nv);
      if (nm == 0ULL) {
        c->err = 2u;
        return 0u;
      }
      names[i] = nm;
    } else {
      c->err = 1u;
      return 0u;
    }
    i = i + 1ULL;
  }
  return 1u;
}

u32 lk_sf_dec_levels(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl) {
  u64 i = 0ULL;
  while (i < tbl->num_levels) {
    u32 tag = lk_sf_cur_u8(c);
    if (c->err != 0u) {
      return 0u;
    }
    u64 lv = 0ULL;
    if (tag == 0u) {
      lv = lk_level_zero();
    } else if (tag == 1u) {
      u64 u = (u64)lk_sf_cur_u32(c);
      if (c->err != 0u || u >= i) { c->err = 1u; return 0u; }
      lk_inc(tbl->levels[u]);
      lv = lk_level_mk_succ(rt, tbl->levels[u]);
    } else if (tag == 2u || tag == 3u) {
      u64 u = (u64)lk_sf_cur_u32(c);
      u64 v = (u64)lk_sf_cur_u32(c);
      if (c->err != 0u || u >= i || v >= i) { c->err = 1u; return 0u; }
      lk_inc(tbl->levels[u]);
      lk_inc(tbl->levels[v]);
      lv = (tag == 2u) ? lk_level_mk_max_raw(rt, tbl->levels[u], tbl->levels[v])
                       : lk_level_mk_imax_raw(rt, tbl->levels[u], tbl->levels[v]);
    } else if (tag == 4u) {
      u64 ni = (u64)lk_sf_cur_u32(c);
      if (c->err != 0u || ni >= tbl->num_names) { c->err = 1u; return 0u; }
      lk_inc(tbl->names[ni]);
      lv = lk_level_mk_param(rt, tbl->names[ni]);
    } else {
      c->err = 1u;
      return 0u;
    }
    if (lv == 0ULL) {
      c->err = 2u;
      return 0u;
    }
    tbl->levels[i] = lv;
    i = i + 1ULL;
  }
  return 1u;
}

u64 lk_sf_dec_nat_limbs_expr(LkRuntime *rt, LkSfCursor *c) {
  u64 nl = (u64)lk_sf_cur_u32(c);
  if (c->err != 0u || nl > LK_SF_MAX_LIMBS || c->len - c->pos < (nl << 3ULL)) {
    c->err = 1u;
    return 0ULL;
  }
  u64 nv = 1ULL;
  if (nl > 0ULL) {
    u64 lraw = c0_mheap_malloc(&rt->mh, nl << 3ULL);
    if (lraw == 0ULL) {
      c->err = 2u;
      return 0ULL;
    }
    u64 *limbs = (u64 *)lraw;
    u64 k = 0ULL;
    while (k < nl) {
      limbs[k] = lk_sf_cur_u64(c);
      k = k + 1ULL;
    }
    nv = lk_alloc_mpz_limbs(rt, limbs, nl);
    c0_mheap_free(&rt->mh, lraw);
    if (nv == 0ULL) {
      c->err = 2u;
      return 0ULL;
    }
  }
  u64 lit = lk_lit_mk_nat(rt, nv);
  if (lit == 0ULL) { c->err = 2u; return 0ULL; }
  u64 ex = lk_expr_mk_lit(rt, lit);
  if (ex == 0ULL) { c->err = 2u; return 0ULL; }
  return ex;
}

u64 lk_sf_dec_expr_one(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl, u64 cur_i) {
  u32 tag = lk_sf_cur_u8(c);
  if (c->err != 0u) {
    return 0ULL;
  }
  u64 ex = 0ULL;
  if (tag == 0u) {
    u64 bv = lk_sf_cur_u64(c);
    if (c->err != 0u) { return 0ULL; }
    u64 nv = lk_nat_from_u64(rt, bv);
    if (nv == 0ULL) { c->err = 2u; return 0ULL; }
    ex = lk_expr_mk_bvar(rt, nv);
  } else if (tag == 3u) {
    u64 li = (u64)lk_sf_cur_u32(c);
    if (c->err != 0u || li >= tbl->num_levels) { c->err = 1u; return 0ULL; }
    lk_inc(tbl->levels[li]);
    ex = lk_expr_mk_sort(rt, tbl->levels[li]);
  } else if (tag == 4u) {
    u64 ni = (u64)lk_sf_cur_u32(c);
    if (c->err != 0u || ni >= tbl->num_names) { c->err = 1u; return 0ULL; }
    u64 lvs = lk_sf_dec_idx_list(rt, c, tbl->levels, tbl->num_levels);
    if (lvs == 0ULL) { return 0ULL; }
    lk_inc(tbl->names[ni]);
    ex = lk_expr_mk_const(rt, tbl->names[ni], lvs);
  } else if (tag == 5u) {
    u64 fi = (u64)lk_sf_cur_u32(c);
    u64 ai = (u64)lk_sf_cur_u32(c);
    if (c->err != 0u || fi >= cur_i || ai >= cur_i) { c->err = 1u; return 0ULL; }
    lk_inc(tbl->exprs[fi]);
    lk_inc(tbl->exprs[ai]);
    ex = lk_expr_mk_app(rt, tbl->exprs[fi], tbl->exprs[ai]);
  } else if (tag == 6u || tag == 7u) {
    u64 ni = (u64)lk_sf_cur_u32(c);
    u64 ti = (u64)lk_sf_cur_u32(c);
    u64 bi_e = (u64)lk_sf_cur_u32(c);
    u32 binfo = lk_sf_cur_u8(c);
    if (c->err != 0u || ni >= tbl->num_names || ti >= cur_i || bi_e >= cur_i) {
      c->err = 1u;
      return 0ULL;
    }
    lk_inc(tbl->names[ni]);
    lk_inc(tbl->exprs[ti]);
    lk_inc(tbl->exprs[bi_e]);
    if (tag == 6u) {
      ex = lk_expr_mk_lam(rt, tbl->names[ni], tbl->exprs[ti], tbl->exprs[bi_e], binfo);
    } else {
      ex = lk_expr_mk_forall(rt, tbl->names[ni], tbl->exprs[ti], tbl->exprs[bi_e], binfo);
    }
  } else if (tag == 8u) {
    u64 ni = (u64)lk_sf_cur_u32(c);
    u64 ti = (u64)lk_sf_cur_u32(c);
    u64 vi = (u64)lk_sf_cur_u32(c);
    u64 bdi = (u64)lk_sf_cur_u32(c);
    u32 nd = lk_sf_cur_u8(c);
    if (c->err != 0u || ni >= tbl->num_names || ti >= cur_i || vi >= cur_i || bdi >= cur_i) {
      c->err = 1u;
      return 0ULL;
    }
    lk_inc(tbl->names[ni]);
    lk_inc(tbl->exprs[ti]);
    lk_inc(tbl->exprs[vi]);
    lk_inc(tbl->exprs[bdi]);
    ex = lk_expr_mk_let(rt, tbl->names[ni], tbl->exprs[ti], tbl->exprs[vi], tbl->exprs[bdi], nd);
  } else if (tag == 9u) {
    u64 v = lk_sf_cur_u64(c);
    if (c->err != 0u) { return 0ULL; }
    u64 nv = lk_nat_from_u64(rt, v);
    if (nv == 0ULL) { c->err = 2u; return 0ULL; }
    u64 lit = lk_lit_mk_nat(rt, nv);
    if (lit == 0ULL) { c->err = 2u; return 0ULL; }
    ex = lk_expr_mk_lit(rt, lit);
  } else if (tag == 10u) {
    u64 s = lk_sf_dec_string(rt, c);
    if (s == 0ULL) { return 0ULL; }
    u64 lit = lk_lit_mk_str(rt, s);
    if (lit == 0ULL) { c->err = 2u; return 0ULL; }
    ex = lk_expr_mk_lit(rt, lit);
  } else if (tag == 11u) {
    u64 ni = (u64)lk_sf_cur_u32(c);
    u64 fidx = lk_sf_cur_u64(c);
    u64 si = (u64)lk_sf_cur_u32(c);
    if (c->err != 0u || ni >= tbl->num_names || si >= cur_i) { c->err = 1u; return 0ULL; }
    u64 nv = lk_nat_from_u64(rt, fidx);
    if (nv == 0ULL) { c->err = 2u; return 0ULL; }
    lk_inc(tbl->names[ni]);
    lk_inc(tbl->exprs[si]);
    ex = lk_expr_mk_proj(rt, tbl->names[ni], nv, tbl->exprs[si]);
  } else if (tag == 12u) {
    return lk_sf_dec_nat_limbs_expr(rt, c);
  } else if (tag == 13u) {
    u64 ei = (u64)lk_sf_cur_u32(c);
    if (c->err != 0u || ei >= cur_i) { c->err = 1u; return 0ULL; }
    lk_inc(tbl->exprs[ei]);
    ex = lk_expr_mk_mdata(rt, lk_list_nil(), tbl->exprs[ei]);
  } else {
    c->err = 1u;
    return 0ULL;
  }
  if (ex == 0ULL) {
    c->err = 2u;
  }
  return ex;
}

u32 lk_sf_dec_exprs(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl) {
  u64 i = 0ULL;
  while (i < tbl->num_exprs) {
    u64 ex = lk_sf_dec_expr_one(rt, c, tbl, i);
    if (ex == 0ULL) {
      return 0u;
    }
    tbl->exprs[i] = ex;
    i = i + 1ULL;
  }
  return 1u;
}
"

lk_c0! lkSfDecDeclSrc "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"lk_decl.h\"
#include \"lk_sf_decode.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_nat_from_u64(LkRuntime *rt, u64 n);
extern u64 lk_list_nil(void);
extern u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
extern u64 lk_rh_opaque(void);
extern u64 lk_rh_abbrev(void);
extern u64 lk_rh_mk_regular(LkRuntime *rt, u32 height);
extern u64 lk_cval_mk(LkRuntime *rt, u64 name, u64 lparams, u64 ty);
extern u64 lk_ax_val_mk(LkRuntime *rt, u64 cval, u32 is_unsafe);
extern u64 lk_defn_val_mk(LkRuntime *rt, u64 cval, u64 val, u64 hints, u32 safety, u64 all);
extern u64 lk_thm_val_mk(LkRuntime *rt, u64 cval, u64 val, u64 all);
extern u64 lk_ctor_decl_mk(LkRuntime *rt, u64 name, u64 ty);
extern u64 lk_indtype_mk(LkRuntime *rt, u64 name, u64 ty, u64 ctors);
extern u64 lk_decl_mk_ax(LkRuntime *rt, u64 v);
extern u64 lk_decl_mk_defn(LkRuntime *rt, u64 v);
extern u64 lk_decl_mk_thm(LkRuntime *rt, u64 v);
extern u64 lk_decl_quot(void);
extern u64 lk_decl_mk_induct(LkRuntime *rt, u64 lparams, u64 nparams, u64 types, u32 is_unsafe);
extern u32 lk_sf_cur_u8(LkSfCursor *c);
extern u32 lk_sf_cur_u32(LkSfCursor *c);
extern u64 lk_sf_cur_u64(LkSfCursor *c);
extern void lk_sf_free_obj_array(LkRuntime *rt, u64 *arr, u64 len);
extern u64 * lk_sf_alloc_zero_u64s(LkRuntime *rt, u64 count);
extern u64 lk_sf_dec_idx_list(LkRuntime *rt, LkSfCursor *c, u64 *table, u64 table_len);
extern u32 lk_sf_dec_names(LkRuntime *rt, LkSfCursor *c, u64 *names, u64 num_names);
extern u32 lk_sf_dec_levels(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl);
extern u32 lk_sf_dec_exprs(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl);

u64 lk_sf_dec_hints(LkRuntime *rt, LkSfCursor *c) {
  u32 hk = lk_sf_cur_u8(c);
  u32 hh = lk_sf_cur_u32(c);
  if (c->err != 0u) {
    return 0ULL;
  }
  if (hk == 0u) {
    return lk_rh_opaque();
  }
  if (hk == 1u) {
    return lk_rh_abbrev();
  }
  if (hk == 2u) {
    u64 o = lk_rh_mk_regular(rt, hh);
    if (o == 0ULL) { c->err = 2u; }
    return o;
  }
  c->err = 1u;
  return 0ULL;
}

u64 lk_sf_dec_cval(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl) {
  u64 ni = (u64)lk_sf_cur_u32(c);
  if (c->err != 0u || ni >= tbl->num_names) {
    c->err = 1u;
    return 0ULL;
  }
  u64 lps = lk_sf_dec_idx_list(rt, c, tbl->names, tbl->num_names);
  if (lps == 0ULL) {
    return 0ULL;
  }
  u64 ti = (u64)lk_sf_cur_u32(c);
  if (c->err != 0u || ti >= tbl->num_exprs) {
    (void)lk_dec(rt, lps);
    c->err = 1u;
    return 0ULL;
  }
  lk_inc(tbl->names[ni]);
  lk_inc(tbl->exprs[ti]);
  u64 cv = lk_cval_mk(rt, tbl->names[ni], lps, tbl->exprs[ti]);
  if (cv == 0ULL) {
    c->err = 2u;
  }
  return cv;
}

u64 lk_sf_dec_indtype(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl) {
  u64 ni = (u64)lk_sf_cur_u32(c);
  u64 ti = (u64)lk_sf_cur_u32(c);
  u64 nc = (u64)lk_sf_cur_u32(c);
  if (c->err != 0u || ni >= tbl->num_names || ti >= tbl->num_exprs || nc > LK_SF_MAX_LIST_LEN) {
    c->err = 1u;
    return 0ULL;
  }
  u64 ctors = lk_list_nil();
  if (nc > 0ULL) {
    u64 *carr = lk_sf_alloc_zero_u64s(rt, nc);
    if ((u64)carr == 0ULL) {
      c->err = 2u;
      return 0ULL;
    }
    u64 i = 0ULL;
    while (i < nc) {
      u64 cni = (u64)lk_sf_cur_u32(c);
      u64 cti = (u64)lk_sf_cur_u32(c);
      if (c->err != 0u || cni >= tbl->num_names || cti >= tbl->num_exprs) {
        c->err = 1u;
        lk_sf_free_obj_array(rt, carr, nc);
        return 0ULL;
      }
      lk_inc(tbl->names[cni]);
      lk_inc(tbl->exprs[cti]);
      u64 cd = lk_ctor_decl_mk(rt, tbl->names[cni], tbl->exprs[cti]);
      if (cd == 0ULL) {
        c->err = 2u;
        lk_sf_free_obj_array(rt, carr, nc);
        return 0ULL;
      }
      carr[i] = cd;
      i = i + 1ULL;
    }
    u64 k = nc;
    while (k > 0ULL) {
      k = k - 1ULL;
      u64 cd = carr[k];
      carr[k] = 0ULL;
      ctors = lk_list_cons(rt, cd, ctors);
      if (ctors == 0ULL) {
        c->err = 2u;
        lk_sf_free_obj_array(rt, carr, nc);
        return 0ULL;
      }
    }
    c0_mheap_free(&rt->mh, (u64)carr);
  }
  lk_inc(tbl->names[ni]);
  lk_inc(tbl->exprs[ti]);
  u64 it = lk_indtype_mk(rt, tbl->names[ni], tbl->exprs[ti], ctors);
  if (it == 0ULL) {
    c->err = 2u;
  }
  return it;
}

u64 lk_sf_dec_decl_one(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl) {
  u32 tag = lk_sf_cur_u8(c);
  if (c->err != 0u) {
    return 0ULL;
  }
  if (tag == LK_DECL_QUOT_TAG) {
    return lk_decl_quot();
  }
  if (tag == LK_DECL_AXIOM) {
    u64 cv = lk_sf_dec_cval(rt, c, tbl);
    if (cv == 0ULL) { return 0ULL; }
    u32 iu = lk_sf_cur_u8(c);
    if (c->err != 0u) { (void)lk_dec(rt, cv); return 0ULL; }
    u64 av = lk_ax_val_mk(rt, cv, iu);
    if (av == 0ULL) { c->err = 2u; return 0ULL; }
    u64 d = lk_decl_mk_ax(rt, av);
    if (d == 0ULL) { c->err = 2u; }
    return d;
  }
  if (tag == LK_DECL_DEFN) {
    u64 cv = lk_sf_dec_cval(rt, c, tbl);
    if (cv == 0ULL) { return 0ULL; }
    u64 vi = (u64)lk_sf_cur_u32(c);
    if (c->err != 0u || vi >= tbl->num_exprs) { (void)lk_dec(rt, cv); c->err = 1u; return 0ULL; }
    u64 hints = lk_sf_dec_hints(rt, c);
    if (hints == 0ULL) { (void)lk_dec(rt, cv); return 0ULL; }
    u32 saf = lk_sf_cur_u8(c);
    if (c->err != 0u) { (void)lk_dec(rt, cv); (void)lk_dec(rt, hints); return 0ULL; }
    lk_inc(tbl->exprs[vi]);
    u64 dv = lk_defn_val_mk(rt, cv, tbl->exprs[vi], hints, saf, lk_list_nil());
    if (dv == 0ULL) { c->err = 2u; return 0ULL; }
    u64 d = lk_decl_mk_defn(rt, dv);
    if (d == 0ULL) { c->err = 2u; }
    return d;
  }
  if (tag == LK_DECL_THM) {
    u64 cv = lk_sf_dec_cval(rt, c, tbl);
    if (cv == 0ULL) { return 0ULL; }
    u64 vi = (u64)lk_sf_cur_u32(c);
    if (c->err != 0u || vi >= tbl->num_exprs) { (void)lk_dec(rt, cv); c->err = 1u; return 0ULL; }
    lk_inc(tbl->exprs[vi]);
    u64 tv = lk_thm_val_mk(rt, cv, tbl->exprs[vi], lk_list_nil());
    if (tv == 0ULL) { c->err = 2u; return 0ULL; }
    u64 d = lk_decl_mk_thm(rt, tv);
    if (d == 0ULL) { c->err = 2u; }
    return d;
  }
  if (tag == LK_DECL_INDUCT) {
    u64 lps = lk_sf_dec_idx_list(rt, c, tbl->names, tbl->num_names);
    if (lps == 0ULL) { return 0ULL; }
    u64 np = lk_sf_cur_u64(c);
    u32 iu = lk_sf_cur_u8(c);
    u64 nt = (u64)lk_sf_cur_u32(c);
    if (c->err != 0u || nt == 0ULL || nt > 64ULL) {
      (void)lk_dec(rt, lps);
      c->err = 1u;
      return 0ULL;
    }
    u64 *tarr = lk_sf_alloc_zero_u64s(rt, nt);
    if ((u64)tarr == 0ULL) { (void)lk_dec(rt, lps); c->err = 2u; return 0ULL; }
    u64 i = 0ULL;
    while (i < nt) {
      u64 it = lk_sf_dec_indtype(rt, c, tbl);
      if (it == 0ULL) {
        (void)lk_dec(rt, lps);
        lk_sf_free_obj_array(rt, tarr, nt);
        return 0ULL;
      }
      tarr[i] = it;
      i = i + 1ULL;
    }
    u64 tys = lk_list_nil();
    u64 k = nt;
    while (k > 0ULL) {
      k = k - 1ULL;
      u64 it = tarr[k];
      tarr[k] = 0ULL;
      tys = lk_list_cons(rt, it, tys);
      if (tys == 0ULL) {
        (void)lk_dec(rt, lps);
        lk_sf_free_obj_array(rt, tarr, nt);
        c->err = 2u;
        return 0ULL;
      }
    }
    c0_mheap_free(&rt->mh, (u64)tarr);
    u64 np_nat = lk_nat_from_u64(rt, np);
    if (np_nat == 0ULL) { (void)lk_dec(rt, lps); (void)lk_dec(rt, tys); c->err = 2u; return 0ULL; }
    u64 d = lk_decl_mk_induct(rt, lps, np_nat, tys, iu);
    if (d == 0ULL) { c->err = 2u; }
    return d;
  }
  c->err = 1u;
  return 0ULL;
}

/* Untrusted flat `LKSF` declaration-stream decoder (`0` host pointers, ZERO Mode-V fields!). */
u32 lk_sf_decode_file(
    LkRuntime *rt, u8 *in_ptr, u64 in_len, u64 **out_decls, u64 *out_n) {
  if ((u64)out_decls != 0ULL) { *out_decls = (u64 *)0ULL; }
  if ((u64)out_n != 0ULL) { *out_n = 0ULL; }
  if ((u64)rt == 0ULL || (u64)in_ptr == 0ULL ||
      (u64)out_decls == 0ULL || (u64)out_n == 0ULL || in_len < LK_SF_HDR_SIZE) {
    return 13u;
  }
  u64 st_raw = c0_mheap_malloc(&rt->mh, 80ULL);
  if (st_raw == 0ULL) {
    return 15u;
  }
  LkSfCursor *c = (LkSfCursor *)st_raw;
  LkSfDecTables *tbl = (LkSfDecTables *)(st_raw + 32ULL);
  c->buf = in_ptr;
  c->len = in_len;
  c->pos = 0ULL;
  c->err = 0u;
  c->_pad = 0u;
  tbl->names = (u64 *)0ULL;
  tbl->num_names = 0ULL;
  tbl->levels = (u64 *)0ULL;
  tbl->num_levels = 0ULL;
  tbl->exprs = (u64 *)0ULL;
  tbl->num_exprs = 0ULL;
  u32 magic = lk_sf_cur_u32(c);
  u64 n_names = (u64)lk_sf_cur_u32(c);
  u64 n_levels = (u64)lk_sf_cur_u32(c);
  u64 n_exprs = (u64)lk_sf_cur_u32(c);
  u64 n_decls = (u64)lk_sf_cur_u32(c);
  if (c->err != 0u || magic != LK_SF_MAGIC ||
      n_names > LK_SF_MAX_TABLE_ITEMS || n_levels > LK_SF_MAX_TABLE_ITEMS ||
      n_exprs > LK_SF_MAX_TABLE_ITEMS || n_decls > LK_SF_MAX_TABLE_ITEMS) {
    c0_mheap_free(&rt->mh, st_raw);
    return 13u;
  }
  tbl->num_names = n_names;
  tbl->num_levels = n_levels;
  tbl->num_exprs = n_exprs;
  if (n_names > 0ULL) {
    tbl->names = lk_sf_alloc_zero_u64s(rt, n_names);
    if ((u64)tbl->names == 0ULL) {
      c0_mheap_free(&rt->mh, st_raw);
      return 15u;
    }
  }
  if (n_levels > 0ULL) {
    tbl->levels = lk_sf_alloc_zero_u64s(rt, n_levels);
    if ((u64)tbl->levels == 0ULL) {
      lk_sf_free_obj_array(rt, tbl->names, n_names);
      c0_mheap_free(&rt->mh, st_raw);
      return 15u;
    }
  }
  if (n_exprs > 0ULL) {
    tbl->exprs = lk_sf_alloc_zero_u64s(rt, n_exprs);
    if ((u64)tbl->exprs == 0ULL) {
      lk_sf_free_obj_array(rt, tbl->levels, n_levels);
      lk_sf_free_obj_array(rt, tbl->names, n_names);
      c0_mheap_free(&rt->mh, st_raw);
      return 15u;
    }
  }
  u64 *decls = (u64 *)0ULL;
  if (n_decls > 0ULL) {
    decls = lk_sf_alloc_zero_u64s(rt, n_decls);
    if ((u64)decls == 0ULL) {
      lk_sf_free_obj_array(rt, tbl->exprs, n_exprs);
      lk_sf_free_obj_array(rt, tbl->levels, n_levels);
      lk_sf_free_obj_array(rt, tbl->names, n_names);
      c0_mheap_free(&rt->mh, st_raw);
      return 15u;
    }
  }
  u32 ok = lk_sf_dec_names(rt, c, tbl->names, n_names);
  if (ok != 0u) { ok = lk_sf_dec_levels(rt, c, tbl); }
  if (ok != 0u) { ok = lk_sf_dec_exprs(rt, c, tbl); }
  u64 di = 0ULL;
  while (ok != 0u && di < n_decls) {
    u64 d = lk_sf_dec_decl_one(rt, c, tbl);
    if (d == 0ULL) { ok = 0u; break; }
    decls[di] = d;
    di = di + 1ULL;
  }
  if (ok != 0u && c->pos != c->len) {
    c->err = 1u;
    ok = 0u;
  }
  u32 err = c->err;
  lk_sf_free_obj_array(rt, tbl->exprs, n_exprs);
  lk_sf_free_obj_array(rt, tbl->levels, n_levels);
  lk_sf_free_obj_array(rt, tbl->names, n_names);
  c0_mheap_free(&rt->mh, st_raw);
  if (ok == 0u) {
    lk_sf_free_obj_array(rt, decls, n_decls);
    return (err == 2u) ? 15u : 13u;
  }
  *out_decls = decls;
  *out_n = n_decls;
  return 0u;
}
"

/-! ## 3. Separate Caller-Owned Trusted `LKMV` Mode-V Config/Pins Decoder (`ins[1]`) -/

lk_c0! lkSfDecModeVSrc "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"lk_decl.h\"
#include \"lk_sf_decode.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_nat_from_u64(LkRuntime *rt, u64 n);
extern u64 lk_list_nil(void);
extern u64 lk_cval_mk(LkRuntime *rt, u64 name, u64 lparams, u64 ty);
extern u64 lk_defn_val_mk(LkRuntime *rt, u64 cval, u64 val, u64 hints, u32 safety, u64 all);
extern u64 lk_thm_val_mk(LkRuntime *rt, u64 cval, u64 val, u64 all);
extern u64 lk_quot_val_mk(LkRuntime *rt, u64 cval, u32 kind);
extern u64 lk_induct_val_mk(LkRuntime *rt, u64 cval, u64 nparams, u64 nindices, u64 all, u64 ctors);
extern u64 lk_induct_val_finish(LkRuntime *rt, u64 o, u64 nnested, u32 flags);
extern u64 lk_ctor_val_mk(LkRuntime *rt, u64 cval, u64 induct, u64 cidx, u64 nparams, u64 nfields);
extern u64 lk_ctor_val_set_unsafe(u64 o, u32 is_unsafe);
extern u64 lk_cinfo_mk_defn(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_thm(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_quot(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_induct(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_ctor(LkRuntime *rt, u64 v);
extern u32 lk_sf_cur_u8(LkSfCursor *c);
extern u32 lk_sf_cur_u32(LkSfCursor *c);
extern u64 lk_sf_cur_u64(LkSfCursor *c);
extern void lk_sf_free_obj_array(LkRuntime *rt, u64 *arr, u64 len);
extern u64 * lk_sf_alloc_zero_u64s(LkRuntime *rt, u64 count);
extern u64 lk_sf_dec_idx_list(LkRuntime *rt, LkSfCursor *c, u64 *table, u64 table_len);
extern u32 lk_sf_dec_names(LkRuntime *rt, LkSfCursor *c, u64 *names, u64 num_names);
extern u32 lk_sf_dec_levels(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl);
extern u32 lk_sf_dec_exprs(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl);
extern u64 lk_sf_dec_hints(LkRuntime *rt, LkSfCursor *c);

u32 lk_sf_dec_pin_one(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl, LkSfPinEntry *out) {
  u32 pk = lk_sf_cur_u8(c);
  if (c->err != 0u) {
    return 0u;
  }
  u64 ni = (u64)lk_sf_cur_u32(c);
  if (c->err != 0u || ni >= tbl->num_names) { c->err = 1u; return 0u; }
  u64 lps = lk_sf_dec_idx_list(rt, c, tbl->names, tbl->num_names);
  if (lps == 0ULL) { return 0u; }
  u64 ti = (u64)lk_sf_cur_u32(c);
  if (c->err != 0u || ti >= tbl->num_exprs) { (void)lk_dec(rt, lps); c->err = 1u; return 0u; }
  lk_inc(tbl->names[ni]);
  lk_inc(tbl->exprs[ti]);
  u64 cv = lk_cval_mk(rt, tbl->names[ni], lps, tbl->exprs[ti]);
  if (cv == 0ULL) { c->err = 2u; return 0u; }
  u64 ci = 0ULL;
  if (pk == 0u) {
    u64 vi = (u64)lk_sf_cur_u32(c);
    if (c->err != 0u || vi >= tbl->num_exprs) { (void)lk_dec(rt, cv); c->err = 1u; return 0u; }
    lk_inc(tbl->exprs[vi]);
    u64 tv = lk_thm_val_mk(rt, cv, tbl->exprs[vi], lk_list_nil());
    if (tv == 0ULL) { c->err = 2u; return 0u; }
    ci = lk_cinfo_mk_thm(rt, tv);
  } else if (pk == 1u) {
    u64 vi = (u64)lk_sf_cur_u32(c);
    if (c->err != 0u || vi >= tbl->num_exprs) { (void)lk_dec(rt, cv); c->err = 1u; return 0u; }
    u64 hints = lk_sf_dec_hints(rt, c);
    if (hints == 0ULL) { (void)lk_dec(rt, cv); return 0u; }
    u32 saf = lk_sf_cur_u8(c);
    if (c->err != 0u) { (void)lk_dec(rt, cv); (void)lk_dec(rt, hints); return 0u; }
    lk_inc(tbl->exprs[vi]);
    u64 dv = lk_defn_val_mk(rt, cv, tbl->exprs[vi], hints, saf, lk_list_nil());
    if (dv == 0ULL) { c->err = 2u; return 0u; }
    ci = lk_cinfo_mk_defn(rt, dv);
  } else if (pk == 2u) {
    u64 np = lk_sf_cur_u64(c);
    u64 nidx = lk_sf_cur_u64(c);
    u64 all = lk_sf_dec_idx_list(rt, c, tbl->names, tbl->num_names);
    if (all == 0ULL) { (void)lk_dec(rt, cv); return 0u; }
    u64 cts = lk_sf_dec_idx_list(rt, c, tbl->names, tbl->num_names);
    if (cts == 0ULL) { (void)lk_dec(rt, cv); (void)lk_dec(rt, all); return 0u; }
    u64 nn = lk_sf_cur_u64(c);
    u32 fl = lk_sf_cur_u8(c);
    if (c->err != 0u) {
      (void)lk_dec(rt, cv); (void)lk_dec(rt, all); (void)lk_dec(rt, cts);
      return 0u;
    }
    u64 np_n = lk_nat_from_u64(rt, np);
    u64 ni_n = lk_nat_from_u64(rt, nidx);
    u64 nn_n = lk_nat_from_u64(rt, nn);
    if (np_n == 0ULL || ni_n == 0ULL || nn_n == 0ULL) {
      if (np_n != 0ULL) { (void)lk_dec(rt, np_n); }
      if (ni_n != 0ULL) { (void)lk_dec(rt, ni_n); }
      if (nn_n != 0ULL) { (void)lk_dec(rt, nn_n); }
      (void)lk_dec(rt, cv); (void)lk_dec(rt, all); (void)lk_dec(rt, cts);
      c->err = 2u;
      return 0u;
    }
    u64 iv = lk_induct_val_mk(rt, cv, np_n, ni_n, all, cts);
    iv = lk_induct_val_finish(rt, iv, nn_n, fl);
    if (iv == 0ULL) { c->err = 2u; return 0u; }
    ci = lk_cinfo_mk_induct(rt, iv);
  } else if (pk == 3u) {
    u64 ind_i = (u64)lk_sf_cur_u32(c);
    u64 cidx = lk_sf_cur_u64(c);
    u64 np = lk_sf_cur_u64(c);
    u64 nf = lk_sf_cur_u64(c);
    u32 iu = lk_sf_cur_u8(c);
    if (c->err != 0u || ind_i >= tbl->num_names) { (void)lk_dec(rt, cv); c->err = 1u; return 0u; }
    u64 ci_n = lk_nat_from_u64(rt, cidx);
    u64 np_n = lk_nat_from_u64(rt, np);
    u64 nf_n = lk_nat_from_u64(rt, nf);
    if (ci_n == 0ULL || np_n == 0ULL || nf_n == 0ULL) {
      if (ci_n != 0ULL) { (void)lk_dec(rt, ci_n); }
      if (np_n != 0ULL) { (void)lk_dec(rt, np_n); }
      if (nf_n != 0ULL) { (void)lk_dec(rt, nf_n); }
      (void)lk_dec(rt, cv);
      c->err = 2u;
      return 0u;
    }
    lk_inc(tbl->names[ind_i]);
    u64 ct = lk_ctor_val_mk(rt, cv, tbl->names[ind_i], ci_n, np_n, nf_n);
    ct = lk_ctor_val_set_unsafe(ct, iu);
    if (ct == 0ULL) { c->err = 2u; return 0u; }
    ci = lk_cinfo_mk_ctor(rt, ct);
  } else if (pk == 5u) {
    u32 qk = lk_sf_cur_u8(c);
    if (c->err != 0u) { (void)lk_dec(rt, cv); return 0u; }
    u64 qv = lk_quot_val_mk(rt, cv, qk);
    if (qv == 0ULL) { c->err = 2u; return 0u; }
    ci = lk_cinfo_mk_quot(rt, qv);
  } else {
    (void)lk_dec(rt, cv);
    c->err = 1u;
    return 0u;
  }
  if (ci == 0ULL) {
    c->err = 2u;
    return 0u;
  }
  lk_inc(tbl->names[ni]);
  out->name_obj = tbl->names[ni];
  out->expected_cinfo = ci;
  out->pin_kind = pk;
  out->_pad = 0u;
  out->_reserved = 0ULL;
  return 1u;
}

void lk_sf_free_mode_v_spec(LkRuntime *rt, LkSfModeVSpec *mv) {
  if ((u64)rt == 0ULL || (u64)mv == 0ULL) {
    return;
  }
  if (mv->rsl_wp_name != 0ULL) { (void)lk_dec(rt, mv->rsl_wp_name); }
  if (mv->eval_wp_name != 0ULL) { (void)lk_dec(rt, mv->eval_wp_name); }
  if (mv->res_ok_head != 0ULL) { (void)lk_dec(rt, mv->res_ok_head); }
  if (mv->prod_mk_head != 0ULL) { (void)lk_dec(rt, mv->prod_mk_head); }
  if (mv->cs_within_head != 0ULL) { (void)lk_dec(rt, mv->cs_within_head); }
  if (mv->cs_head != 0ULL) { (void)lk_dec(rt, mv->cs_head); }
  if ((u64)mv->pins != 0ULL) {
    u64 i = 0ULL;
    while (i < mv->num_pins) {
      if (mv->pins[i].name_obj != 0ULL) { (void)lk_dec(rt, mv->pins[i].name_obj); }
      if (mv->pins[i].expected_cinfo != 0ULL) { (void)lk_dec(rt, mv->pins[i].expected_cinfo); }
      i = i + 1ULL;
    }
    c0_mheap_free(&rt->mh, (u64)mv->pins);
  }
  mv->rsl_wp_name = 0ULL;
  mv->eval_wp_name = 0ULL;
  mv->res_ok_head = 0ULL;
  mv->prod_mk_head = 0ULL;
  mv->cs_within_head = 0ULL;
  mv->cs_head = 0ULL;
  mv->pins = (LkSfPinEntry *)0ULL;
  mv->num_pins = 0ULL;
  mv->enabled = 0u;
}

u64 lk_sf_opt_table_get(u64 *table, u64 len, u32 idx, u32 *err_out) {
  if (idx == LK_SF_NO_IDX) {
    return 0ULL;
  }
  if ((u64)idx >= len) {
    *err_out = 1u;
    return 0ULL;
  }
  u64 o = table[(u64)idx];
  lk_inc(o);
  return o;
}

u32 lk_sf_dec_mode_v_spec(
    LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl, LkSfModeVSpec *mv, u64 num_pins) {
  if (num_pins == 0ULL || num_pins > LK_SF_MAX_LIST_LEN) {
    c->err = 1u;
    return 0u;
  }
  u32 rsl_i = lk_sf_cur_u32(c);
  u32 ev_i = lk_sf_cur_u32(c);
  u32 ro_i = lk_sf_cur_u32(c);
  u32 pm_i = lk_sf_cur_u32(c);
  u32 cw_i = lk_sf_cur_u32(c);
  u32 cs_i = lk_sf_cur_u32(c);
  if (c->err != 0u) {
    return 0u;
  }
  mv->rsl_wp_name = lk_sf_opt_table_get(tbl->names, tbl->num_names, rsl_i, &c->err);
  mv->eval_wp_name = lk_sf_opt_table_get(tbl->names, tbl->num_names, ev_i, &c->err);
  mv->res_ok_head = lk_sf_opt_table_get(tbl->exprs, tbl->num_exprs, ro_i, &c->err);
  mv->prod_mk_head = lk_sf_opt_table_get(tbl->exprs, tbl->num_exprs, pm_i, &c->err);
  mv->cs_within_head = lk_sf_opt_table_get(tbl->exprs, tbl->num_exprs, cw_i, &c->err);
  mv->cs_head = lk_sf_opt_table_get(tbl->exprs, tbl->num_exprs, cs_i, &c->err);
  if (c->err != 0u) {
    lk_sf_free_mode_v_spec(rt, mv);
    return 0u;
  }
  u64 praw = c0_mheap_malloc(&rt->mh, num_pins << 5ULL);
  if (praw == 0ULL) {
    c->err = 2u;
    lk_sf_free_mode_v_spec(rt, mv);
    return 0u;
  }
  LkSfPinEntry *parr = (LkSfPinEntry *)praw;
  u64 z = 0ULL;
  while (z < num_pins) {
    parr[z].name_obj = 0ULL;
    parr[z].expected_cinfo = 0ULL;
    parr[z].pin_kind = 0u;
    parr[z]._pad = 0u;
    parr[z]._reserved = 0ULL;
    z = z + 1ULL;
  }
  mv->pins = parr;
  mv->num_pins = num_pins;
  u64 i = 0ULL;
  while (i < num_pins) {
    if (lk_sf_dec_pin_one(rt, c, tbl, &parr[i]) == 0u) {
      lk_sf_free_mode_v_spec(rt, mv);
      return 0u;
    }
    i = i + 1ULL;
  }
  mv->enabled = 1u;
  return 1u;
}

/* Decode caller-owned trusted `LKMV` Mode-V config/pins buffer (`ins[1]`):
 * header = [u64 total_len, u32 LKMV, u32 n_names, u32 n_levels, u32 n_exprs,
 *           u32 n_pins, u32 reserved=0], bounds-checked against total_len & 16 MiB cap. */
u32 lk_sf_decode_mode_v_blob(LkRuntime *rt, u8 *mv_ptr, LkSfModeVSpec *out_mv) {
  if ((u64)rt == 0ULL || (u64)mv_ptr == 0ULL || (u64)out_mv == 0ULL) {
    return 13u;
  }
  u64 st_raw = c0_mheap_malloc(&rt->mh, 80ULL);
  if (st_raw == 0ULL) {
    return 15u;
  }
  LkSfCursor *c = (LkSfCursor *)st_raw;
  LkSfDecTables *tbl = (LkSfDecTables *)(st_raw + 32ULL);
  c->buf = mv_ptr;
  c->len = 8ULL;
  c->pos = 0ULL;
  c->err = 0u;
  c->_pad = 0u;
  tbl->names = (u64 *)0ULL;
  tbl->num_names = 0ULL;
  tbl->levels = (u64 *)0ULL;
  tbl->num_levels = 0ULL;
  tbl->exprs = (u64 *)0ULL;
  tbl->num_exprs = 0ULL;
  u64 total_len = lk_sf_cur_u64(c);
  if (c->err != 0u || total_len < LK_MV_HDR_SIZE || total_len > LK_MV_MAX_BYTES) {
    c0_mheap_free(&rt->mh, st_raw);
    return 13u;
  }
  c->len = total_len;
  u32 magic = lk_sf_cur_u32(c);
  u64 n_names = (u64)lk_sf_cur_u32(c);
  u64 n_levels = (u64)lk_sf_cur_u32(c);
  u64 n_exprs = (u64)lk_sf_cur_u32(c);
  u64 n_pins = (u64)lk_sf_cur_u32(c);
  u32 reserved = lk_sf_cur_u32(c);
  if (c->err != 0u || magic != LK_MV_MAGIC || reserved != 0u ||
      n_names > LK_SF_MAX_TABLE_ITEMS || n_levels > LK_SF_MAX_TABLE_ITEMS ||
      n_exprs > LK_SF_MAX_TABLE_ITEMS || n_pins == 0ULL || n_pins > LK_SF_MAX_LIST_LEN) {
    c0_mheap_free(&rt->mh, st_raw);
    return 13u;
  }
  tbl->num_names = n_names;
  tbl->num_levels = n_levels;
  tbl->num_exprs = n_exprs;
  if (n_names > 0ULL) {
    tbl->names = lk_sf_alloc_zero_u64s(rt, n_names);
    if ((u64)tbl->names == 0ULL) {
      c0_mheap_free(&rt->mh, st_raw);
      return 15u;
    }
  }
  if (n_levels > 0ULL) {
    tbl->levels = lk_sf_alloc_zero_u64s(rt, n_levels);
    if ((u64)tbl->levels == 0ULL) {
      lk_sf_free_obj_array(rt, tbl->names, n_names);
      c0_mheap_free(&rt->mh, st_raw);
      return 15u;
    }
  }
  if (n_exprs > 0ULL) {
    tbl->exprs = lk_sf_alloc_zero_u64s(rt, n_exprs);
    if ((u64)tbl->exprs == 0ULL) {
      lk_sf_free_obj_array(rt, tbl->levels, n_levels);
      lk_sf_free_obj_array(rt, tbl->names, n_names);
      c0_mheap_free(&rt->mh, st_raw);
      return 15u;
    }
  }
  u32 ok = lk_sf_dec_names(rt, c, tbl->names, n_names);
  if (ok != 0u) { ok = lk_sf_dec_levels(rt, c, tbl); }
  if (ok != 0u) { ok = lk_sf_dec_exprs(rt, c, tbl); }
  if (ok != 0u) { ok = lk_sf_dec_mode_v_spec(rt, c, tbl, out_mv, n_pins); }
  if (ok != 0u && c->pos != c->len) {
    c->err = 1u;
    lk_sf_free_mode_v_spec(rt, out_mv);
    ok = 0u;
  }
  u32 err = c->err;
  lk_sf_free_obj_array(rt, tbl->exprs, n_exprs);
  lk_sf_free_obj_array(rt, tbl->levels, n_levels);
  lk_sf_free_obj_array(rt, tbl->names, n_names);
  c0_mheap_free(&rt->mh, st_raw);
  if (ok == 0u) {
    return (err == 2u) ? 15u : 13u;
  }
  return 0u;
}
"

/-- All Layer 1 single-file canonical-axiom, direct-gate, CoreVM-runner, & split-stream decoders. -/
@[expose] def lkSfDecodeLayer1_fns : List Fn :=
  lkSfCanonAxiomSrc_fns ++ lkSfGateSrc_fns ++ lkSfDecPrimSrc_fns ++
  lkSfDecDeclSrc_fns ++ lkSfDecModeVSrc_fns

end

#guard lkSfCanonAxiomSrc_fns.length == 15
#guard lkSfGateSrc_fns.length == 7
#guard lkSfDecPrimSrc_fns.length == 12
#guard lkSfDecDeclSrc_fns.length == 5
#guard lkSfDecModeVSrc_fns.length == 5
#guard lkSfDecodeLayer1_fns.length == 44
#guard lkSfDecodeLayer1_fns.all Fn.noStackAlloc
#guard lkSfDecodeLayer1_fns.all (fun f => f.as.length <= 6)

public section

theorem lkSfCanonAxiomSrc_fns_wf : ∀ f ∈ lkSfCanonAxiomSrc_fns, f.Wf := by
  intro f hf
  simp only [lkSfCanonAxiomSrc_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact lk_sf_name_is_str1_wf
  · exact lk_sf_name_is_str2_wf
  · exact lk_sf_lvl_is_one_wf
  · exact lk_sf_lvl_is_param_wf
  · exact lk_sf_lvl_is_max_one_param_wf
  · exact lk_sf_expr_is_bvar_wf
  · exact lk_sf_expr_is_sort_zero_wf
  · exact lk_sf_expr_is_sort_param_wf
  · exact lk_sf_expr_is_const0_wf
  · exact lk_sf_expr_is_const1_lvl_wf
  · exact lk_sf_expr_is_quot_mk_app_wf
  · exact lk_sf_check_propext_type_wf
  · exact lk_sf_check_choice_type_wf
  · exact lk_sf_check_quot_sound_type_wf
  · exact lk_sf_check_canon_std3_axiom_wf

theorem lkSfGateSrc_fns_wf : ∀ f ∈ lkSfGateSrc_fns, f.Wf := by
  intro f hf
  simp only [lkSfGateSrc_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_sf_seen_find_wf
  · exact lk_sf_dfs_push_deps_wf
  · exact lk_sf_dfs_scan_cinfo_wf
  · exact lk_sf_check_expr_std3_wf
  · exact lk_sf_verify_env_pinned_wf
  · exact lk_sf_nat_from_sized_bytes_wf
  · exact lk_sf_corevm_exec_cb_wf

theorem lkSfDecPrimSrc_fns_wf : ∀ f ∈ lkSfDecPrimSrc_fns, f.Wf := by
  intro f hf
  simp only [lkSfDecPrimSrc_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_sf_cur_u8_wf
  · exact lk_sf_cur_u32_wf
  · exact lk_sf_cur_u64_wf
  · exact lk_sf_free_obj_array_wf
  · exact lk_sf_alloc_zero_u64s_wf
  · exact lk_sf_dec_string_wf
  · exact lk_sf_dec_idx_list_wf
  · exact lk_sf_dec_names_wf
  · exact lk_sf_dec_levels_wf
  · exact lk_sf_dec_nat_limbs_expr_wf
  · exact lk_sf_dec_expr_one_wf
  · exact lk_sf_dec_exprs_wf

theorem lkSfDecDeclSrc_fns_wf : ∀ f ∈ lkSfDecDeclSrc_fns, f.Wf := by
  intro f hf
  simp only [lkSfDecDeclSrc_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact lk_sf_dec_hints_wf
  · exact lk_sf_dec_cval_wf
  · exact lk_sf_dec_indtype_wf
  · exact lk_sf_dec_decl_one_wf
  · exact lk_sf_decode_file_wf

theorem lkSfDecModeVSrc_fns_wf : ∀ f ∈ lkSfDecModeVSrc_fns, f.Wf := by
  intro f hf
  simp only [lkSfDecModeVSrc_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact lk_sf_dec_pin_one_wf
  · exact lk_sf_free_mode_v_spec_wf
  · exact lk_sf_opt_table_get_wf
  · exact lk_sf_dec_mode_v_spec_wf
  · exact lk_sf_decode_mode_v_blob_wf

theorem lkSfDecodeLayer1_fns_wf : ∀ f ∈ lkSfDecodeLayer1_fns, f.Wf := by
  intro f hf
  simp only [lkSfDecodeLayer1_fns, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4 | h5
  · exact lkSfCanonAxiomSrc_fns_wf f h1
  · exact lkSfGateSrc_fns_wf f h2
  · exact lkSfDecPrimSrc_fns_wf f h3
  · exact lkSfDecDeclSrc_fns_wf f h4
  · exact lkSfDecModeVSrc_fns_wf f h5

end

private theorem lkSfDecode_std3_bundle : True := by
  let _ := @lkSfDecodeLayer1_fns_wf
  trivial

#assert_std3 lkSfDecode_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
