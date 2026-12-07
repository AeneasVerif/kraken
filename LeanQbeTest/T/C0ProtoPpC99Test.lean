module

import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.PrintCpp
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.PrintCpp

/-!
# C0 Extension 4 Prototype Tests: Preprocessor & C99 Conveniences

Verifies:
1. Full `#if` preprocessor expressions (`~`, `/`, `%`, `<<`, `>>`, `&`, `^`, `|`, `?:`),
   short-circuit `&&`/`||`, `Int64`/C99 `intmax_t`+`uintmax_t` semantics, macro precedence,
   and predefined `__LEANQBE_C0__`.
2. `enum E` type names (lowered as `i32`) and `typedef enum [Tag] { ... } Alias;`.
3. `c0_export_consts!` exporting `enum` and constant-integer `#define`s (with `sizeof`/`offsetof`).
4. `for (T a = 0, b = 1; ...)` multi-declaration initializers (including shadowing & pointer vars).
5. Constant-expression bitfield widths (`u32 f : EXPR;`).
6. `emitWf := true` auto-emitting `<fn>_wf` and opt-in `prune_inline := true` dead-def pruning,
   including `#print axioms` (`<= std3`) and a `Func.wp` proof.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.C0ProtoPpC99Test

open LeanQbe.T
open LeanQbe.T.Frontend.C0

/-! ## 1. `#if` Full Operators, Short-Circuit, Precedence & `intmax_t` Semantics -/

section PpTests

private def evalPpCase (hdrPrefix : String) (cond : String) : Option Bool :=
  let src := s!"{hdrPrefix}\n#if {cond}\nu32 ok() \{ return 1u; }\n#endif"
  (parseC0 src).toOption.map (·.decls.length == 1)

-- Short-circuit &&, ||, ?: (must not trap on RHS div/mod by 0)
#guard evalPpCase "" "0 && (1 / 0)" == some false
#guard evalPpCase "" "(0 && (1 / 0)) == 0" == some true
#guard evalPpCase "" "0 && (1 % 0)" == some false
#guard evalPpCase "" "(0 && (1 % 0)) == 0" == some true
#guard evalPpCase "" "1 || (1 / 0)" == some true
#guard evalPpCase "" "1 || (1 % 0)" == some true
#guard evalPpCase "" "(1 ? 42 : (1 / 0)) == 42" == some true
#guard evalPpCase "" "(0 ? (1 / 0) : 42) == 42" == some true
#guard evalPpCase "" "(1 && 0 && (1 / 0)) == 0" == some true
#guard evalPpCase "" "(1 || (0 && (1 / 0))) == 1" == some true

-- Eager error on non-short-circuited division/modulo by 0
#guard (evalPpCase "" "1 && (1 / 0)").isNone
#guard (evalPpCase "" "0 || (1 % 0)").isNone
#guard (evalPpCase "" "(1 ? (1 / 0) : 2)").isNone

-- Unary ~ and bitwise &, ^, |
#guard evalPpCase "" "(~0) == -1" == some true
#guard evalPpCase "" "(~1) == -2" == some true
#guard evalPpCase "" "(~(-1)) == 0" == some true
#guard evalPpCase "" "(~0 & 0xFF) == 0xFF" == some true
#guard evalPpCase ""
    "((0xF0 & 0x3C) == 0x30) && ((0xF0 | 0x0F) == 0xFF) && ((0xFF ^ 0x0F) == 0xF0)" == some true
#guard evalPpCase "" "(1 | 2 ^ 3 & 1) == (1 | (2 ^ (3 & 1)))" == some true
#guard evalPpCase "" "(1 & 1 == 1) == (1 & (1 == 1))" == some true

-- C99 truncated / and % on negative operands (matches clang: -7 / 2 == -3, -7 % 2 == -1)
#guard evalPpCase "" "(-7 / 2) == -3 && (-7 % 2) == -1" == some true
#guard evalPpCase "" "(-7 / 3) == -2 && (-7 % 3) == -1" == some true
#guard evalPpCase "" "(7 / -3) == -2 && (7 % -3) == 1" == some true
#guard evalPpCase "" "(-7 / -3) == 2 && (-7 % -3) == -1" == some true

-- Shifts (arithmetic vs logical, precedence vs +, 64-bit wraparound & shift >= 64)
#guard evalPpCase "" "(1 << 2 + 1) == 8" == some true
#guard evalPpCase "" "(8 >> 1 + 1) == 2" == some true
#guard evalPpCase "" "(-1 << 1) == -2" == some true
#guard evalPpCase "" "(-8 >> 2) == -2" == some true
#guard evalPpCase "" "(1 << 62 << 1) < 0" == some true
#guard evalPpCase "" "(1ULL << 63) > 0" == some true
#guard evalPpCase "" "(1 << 64) == 0 && (1 >> 64) == 0 && (-1 >> 64) == -1" == some true
#guard evalPpCase "" "((~0u) >> 1) == 0x7fffffffffffffffULL" == some true
#guard evalPpCase "" "((1 << 1U) - 3) < 0" == some true

-- C99 intmax_t vs uintmax_t promotion + ternary common type & right-assoc
#guard evalPpCase "" "(-1 > 1U)" == some true
#guard evalPpCase "" "(1 - 2U) > 0" == some true
#guard evalPpCase "" "(~0U) > 0 && (-1U) > 0" == some true
#guard evalPpCase "" "(0xFFFFFFFFFFFFFFFF > 0)" == some true
#guard evalPpCase "" "(1 ? -1 : 1U) > 0" == some true
#guard evalPpCase "" "(1 ? 2 : 3 ? 4 : 5) == 2" == some true
#guard evalPpCase "" "(0 ? 2 : 0 ? 4 : 5) == 5" == some true
#guard evalPpCase "" "(1 + 2 ? 3 : 4) == 3" == some true
#guard evalPpCase "" "(0 && 1 ? 2 : 3) == 3" == some true

-- Macro precedence & defined preservation
#guard evalPpCase "#define M 1 + 2" "(M * 3) == 7" == some true
#guard evalPpCase "#define BAD (1 / 0)" "(0 && BAD) == 0" == some true
#guard evalPpCase "#define FLAG 1" "defined(FLAG) && !defined(MISSING_FLAG)" == some true
#guard (evalPpCase "#define HAS(x) defined(x)\n#define FLAG 1" "HAS(FLAG)").isNone

-- Predefined __LEANQBE_C0__
#guard evalPpCase "" "defined(__LEANQBE_C0__) && __LEANQBE_C0__ == 1" == some true

end PpTests

/-! ## 2. `enum E` Type Names, `typedef enum`, `c0_export_consts!`, Bitfields & Multi-Init -/

section C99AndExport

c0_header! proto_hdr "
#define PROTO_MAGIC   0x43305052u
#define PROTO_VER     2u
#define PROTO_MASK64  (1ULL << 40)
#define PROTO_NEG     (-5)
#define PROTO_TAG_U8  ((u8)0x7f)
#define PROTO_FLAG    true
#define PROTO_BF_W    5
#define PROTO_NONCONST_TY u32
#define PROTO_EMPTY
#define PROTO_STR     \"ignored\"
#define PROTO_PTR     ((u8 *)0)
#define PROTO_ADD(x, y) ((x) + (y))

typedef enum {
  MODE_ZERO = 0,
  MODE_FAST = 1,
  MODE_SAFE = 4
} ProtoMode;

enum OpKind;
enum OpKind {
  OP_NOP = 0,
  OP_ADD,
  OP_SUB,
  OP_NEG = -1,
  OP_TDIV = (-7 / 2),
  OP_TMOD = (-7 % 2)
};

typedef enum TagE {
  TAG_A = 10,
  TAG_B = 20
} TagAlias;

#define PROTO_NEXT_OP (OP_SUB + 10)

typedef struct {
  enum OpKind kind;
  ProtoMode mode;
  u32 lo : PROTO_BF_W;
  u32 mid : (OP_SUB + 9);
  u32 hi : (32 - PROTO_BF_W - 11);
  u64 payload;
} ProtoHeader;

#define PROTO_HDR_SZ   sizeof(ProtoHeader)
#define PROTO_PAY_OFF  offsetof(ProtoHeader, payload)

_Static_assert(sizeof(enum OpKind) == 4, \"enum OpKind is i32\");
_Static_assert(sizeof(ProtoHeader) == 24, \"ProtoHeader size\");
_Static_assert(offsetof(ProtoHeader, payload) == 16, \"payload offset\");
_Static_assert((0 && (1 / 0)) == 0, \"_Static_assert short-circuit\");
_Static_assert((-7 / 2) == -3 && (-7 % 2) == -1, \"_Static_assert -7/2,-7%2\");
_Static_assert((-7 / 3) == -2 && (-7 % 3) == -1, \"_Static_assert tdiv/tmod\");
"

namespace ExportedConsts
c0_export_consts! "proto_hdr"

theorem check_magic : PROTO_MAGIC = 0x43305052#32 := rfl
theorem check_ver : PROTO_VER = 2#32 := rfl
theorem check_mask64 : PROTO_MASK64 = (1#64 <<< 40) := rfl
theorem check_neg : PROTO_NEG = BitVec.ofInt 32 (-5) := rfl
theorem check_tag_u8 : PROTO_TAG_U8 = 0x7f#8 := rfl
theorem check_flag : PROTO_FLAG = true := rfl
theorem check_mode_safe : MODE_SAFE = 4#32 := rfl
theorem check_op_neg : OP_NEG = BitVec.ofInt 32 (-1) := rfl
theorem check_op_tdiv : OP_TDIV = BitVec.ofInt 32 (-3) := rfl
theorem check_op_tmod : OP_TMOD = BitVec.ofInt 32 (-1) := rfl
theorem check_next_op : PROTO_NEXT_OP = 12#32 := rfl
theorem check_hdr_sz : PROTO_HDR_SZ = 24#64 := rfl
theorem check_pay_off : PROTO_PAY_OFF = 16#64 := rfl
theorem check_tag_b : TAG_B = 20#32 := rfl
end ExportedConsts

/-! ## 3. `emitWf := true` + Opt-In `prune_inline := true` + `for` Multi-Init -/

namespace ModPruned

c0_decl! (wf := true, prune_inline := true) proto_mod "
#include \"proto_hdr\"

static inline u32 dead_inline_helper(u32 a, u32 b) {
  return a + b + 1u;
}

static inline enum OpKind step_op(enum OpKind k) {
  if (k == OP_ADD) { return OP_SUB; }
  return k;
}

enum OpKind run_proto(enum OpKind init_op, ProtoMode mode, u32 n) {
  enum OpKind cur = step_op(init_op);
  u32 acc = (u32)cur;
  u32 i = 99u;
  for (u32 i = 0u, stride = (u32)mode + 1u; i < n; i++, stride += 2u) {
    acc = dead_inline_helper(acc, stride);
  }
  if (i != 99u) { return OP_NEG; }
  return (enum OpKind)acc;
}

u32 ptr_multi_for(u32 *a, u32 *b, u32 n) {
  u32 sum = 0u;
  for (u32 *p = a, *q = b; p != a + n; p++, q++) {
    sum += *p + *q;
  }
  return sum;
}

u32 pack_bf_proto(ProtoHeader *h, TagAlias t) {
  h->kind = (enum OpKind)t;
  h->lo = 7u;
  h->mid = 9u;
  h->hi = 3u;
  return h->lo + h->mid + h->hi + (u32)h->kind;
}

i32 enum_switch_two_loops(enum OpKind op, u32 n) {
  u32 acc = 0u;
  for (u32 i = 0u, j = i + 2u; i < n; i++, j += 3u) {
    acc += j;
  }
  for (u32 i = 1u, j = 5u; i < n; i++, j++) {
    acc += j;
  }
  switch (op) {
    case OP_ADD: return (i32)acc;
    case OP_SUB: return -(i32)acc;
    default: return 0;
  }
}
"

#guard proto_mod_fns.length == 4
#guard (proto_mod_fns.map Fn.name) ==
  ["run_proto", "ptr_multi_for", "pack_bf_proto", "enum_switch_two_loops"]
#guard (PrintCpp.ppModule proto_mod_fns).isOk

theorem proto_mod_nodup : proto_mod_module.namesNodup := by
  simp only [Module.namesNodup, Module.names, proto_mod_module, proto_mod_fns,
    run_proto, ptr_multi_for, pack_bf_proto, enum_switch_two_loops, List.map]
  decide

theorem run_proto_wf_check : Func.Wf run_proto_body := run_proto_wf
theorem ptr_multi_for_wf_check : Func.Wf ptr_multi_for_body := ptr_multi_for_wf
theorem pack_bf_proto_wf_check : Func.Wf pack_bf_proto_body := pack_bf_proto_wf
theorem enum_switch_two_loops_wf_check : Func.Wf enum_switch_two_loops_body :=
  enum_switch_two_loops_wf

end ModPruned

namespace ModLeanRcPruned

c0_file! (wf := true, prune_inline := true) leanrc_p "test/c0/lean_rc.c"

#guard leanrc_p_fns.length == 10
#guard !(leanrc_p_fns.map Fn.name).contains "lean_is_scalar_impl"
#guard (PrintCpp.ppModule leanrc_p_fns).isOk

theorem lean_is_scalar_wf_check : Func.Wf lean_is_scalar_body := lean_is_scalar_wf
theorem find_guarded_wf_check : Func.Wf find_guarded_body := find_guarded_wf

end ModLeanRcPruned

namespace ModNoPfxWf
c0_decl! (wf := true) "u32 nopfx_fn(u32 x) { return x + 1u; }"
theorem nopfx_fn_wf_check : Func.Wf nopfx_fn_body := nopfx_fn_wf
end ModNoPfxWf

namespace ModUnpruned

c0_decl! (wf := true) full_mod "
static inline u32 helper_fn(u32 x) { return x + 1u; }
u32 caller_fn(u32 x) { return helper_fn(x); }
"

#guard full_mod_fns.length == 2
#guard (full_mod_fns.map Fn.name) == ["helper_fn", "caller_fn"]
theorem helper_wf_check : Func.Wf helper_fn_body := helper_fn_wf
theorem caller_wf_check : Func.Wf caller_fn_body := caller_fn_wf

end ModUnpruned

/-! ## 4. WP Proof Using Exported Constants, `enum`, `for` Multi-Init, & Auto-`Wf` -/

namespace WpVerify

c0_decl! (wf := true, prune_inline := true) wp_mod "
#include \"proto_hdr\"

static inline u32 add_stride(u32 acc, u32 s) {
  return acc + s;
}

u32 sum_multi_init(u32 n, ProtoMode m) {
  u32 acc = 0u;
  for (u32 i = 0u, s = (u32)m; i < n; i++, s++) {
    acc = add_stride(acc, s);
  }
  return acc;
}
"

def multiSpecSum (n : Nat) (m : BitVec 32) : BitVec 32 :=
  (List.range n).foldl (fun acc k => acc + (m + BitVec.ofNat 32 k)) 0#32

theorem multiSpecSum_succ (k : Nat) (m : BitVec 32) :
    multiSpecSum (k + 1) m = multiSpecSum k m + (m + BitVec.ofNat 32 k) := by
  simp only [multiSpecSum, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem sum_multi_init_correct :
    ∀ (Γ : Env) (n m : BitVec 32) (mem : Mem 64) (Q : Post [i32]) (X : XPost),
      Q (multiSpecSum n.toNat m, ()) mem →
      Func.spec Γ sum_multi_init_body (n, m, ()) mem Q X := by
  intro Γ n m mem Q X hQ
  dsimp only [Func.spec, Func.wp, sum_multi_init_body]
  refine wp_loop_group
    (fun rem (acc, i, s, ()) m' =>
      i.toNat ≤ n.toNat ∧ rem = n.toNat - i.toNat ∧
        s = m + i ∧ acc = multiSpecSum i.toNat m ∧ m' = mem)
    ?_ (fun J hJ => ?_)
  · intro J rem ⟨acc, i, s, ⟨⟩⟩ m' hlt ⟨hile, hrem, hs, hacc, hm'⟩
    dsimp only [Blocks.get_here]
    wp_unfold
    refine ⟨fun hult => ?_, fun hnult => ?_⟩
    · have hiNat : i.toNat < n.toNat := by simpa [BitVec.ult] using hult
      have hiSucc : (i + 1#32).toNat = i.toNat + 1 := by
        have hlt2 : i.toNat + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt hiNat n.isLt
        simp [BitVec.toNat_add, Nat.mod_eq_of_lt hlt2]
      refine hlt (n.toNat - (i + 1#32).toNat) (acc + s, i + 1#32, s + 1#32, ()) m' (by omega) ?_
      refine ⟨by omega, rfl, ?_, ?_, hm'⟩
      · rw [hs]; ac_rfl
      · rw [hiSucc, multiSpecSum_succ, hacc, hs, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · have hnot : ¬ (i.toNat < n.toNat) := by simpa [BitVec.ult] using hnult
      have hieq : i.toNat = n.toNat := by omega
      rw [hm', hacc, hieq]
      exact hQ
  · wp_unfold
    exact hJ n.toNat (0#32, 0#32, m, ()) mem ⟨Nat.zero_le _, by simp, by simp, rfl, rfl⟩

#assert_std3 ModPruned.run_proto_wf
#assert_std3 sum_multi_init_wf
#assert_std3 sum_multi_init_correct

end WpVerify

/-! ## 5. Negative Diagnostics & Layout Sanity -/

#guard (parseC0 "typedef struct { u32 x : (1 - 3); } bad_bf;").isOk == false
#guard (parseC0 "void f(u32 n) { for (u32 i = 0u; i < n; u32 j = 0u) {} }").isOk == false
#guard (parseC0 "void f(u32 n) { for (i = 0u, u32 j = 0u; i < n; i++) {} }").isOk == false
#guard (parseC0 "enum Bad : ;").isOk == false

end C99AndExport

end LeanQbeTest.T.C0ProtoPpC99Test
