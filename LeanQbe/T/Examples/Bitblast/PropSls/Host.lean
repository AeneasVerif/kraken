/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Wasm.HostGuestLink
public import LeanQbe.T.Examples.Bitblast.Src.Header
public import LeanQbe.T.Examples.Bitblast.Src.Validate
public import LeanQbe.T.Examples.Bitblast.PropSls.GuestBytes
import LeanQbe.T.Examples.Bitblast.Src.HeaderElab
meta import LeanQbe.T.Examples.Bitblast.Src.Header

/-!
# Paradigm-C Bitwuzla `Prop` Wasm-SFI Host & Verified C0 `BVP1` Evaluator (`PropSls.Host`)

Implements:
1. **Verified C0 `BVP1` Concrete Model Checker (`bvp1_eval_model_bytes`)**: validates a `BVP1`
   program (all BV widths `≤ 64`) and a `BVM1` candidate bitvector assignment, evaluates all `32`
   `BVP1` opcodes bottom-up with exact Lean `BitVec` semantics, and returns `10ULL` iff the root
   evaluates to `true` (`0ULL` otherwise).
2. **Paradigm-C Wasm-SFI Short-Circuit (`bvprop_solve_bytes`)**: copies `BVP1` into Wasm linear
   memory, invokes the untrusted `T/Wasm`-lowered `bvprop_wasm_solve` guest (`0` solver WP LOC!),
   and verifies the proposed `BVM1` model using `bvp1_eval_model_bytes` before returning `10ULL`.
3. **Closed Linked Modules (`bvpropHostModule`, `bvpropAllModule`, `bvpropHostileModule`)** with
   kernel-verified PHOAS `Wf`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.PropSls.Host

open LeanQbe.T
open LeanQbe.T.Wasm.HostGuestLink
open LeanQbe.T.Examples.Bitblast.Src

@[expose] public section

/-- `BVM1` candidate model magic (`"BVM1"` little-endian = `0x314D5642`). -/
def bvmMagic : Nat := 0x314D5642

/-- `BVM1` candidate model format version (`1`). -/
def bvmVersion : Nat := 1

/-- External C ABI signature of lowered Wasm `bvprop_wasm_solve` (`5 ≤ 6` GPR args). -/
def bvprop_wasm_extern : Extern :=
  wasmI32x3GuestExtern "bvprop_wasm_solve"

bitblast_c0! bvprop "
#include \"bitblast_internal.h\"

#define BVM_MAGIC 0x314D5642u
#define BVM_VER   1u

typedef C0_RET3(u32, u64, u32) bvprop_wasm_ret;
extern bvprop_wasm_ret bvprop_wasm_solve(u64 vm_ctx, u64 fuel,
                                         u32 in_off, u32 out_off, u32 out_max);
extern bool bv_validate(u64 prog_ptr, u64 prog_len);

u32 ev_rd32(u64 ptr, u64 idx) {
  u8 *p = (u8 *)(ptr + (idx << 2));
  u32 b0 = (u32)p[0];
  u32 b1 = (u32)p[1];
  u32 b2 = (u32)p[2];
  u32 b3 = (u32)p[3];
  return b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
}

u64 ev_mask64(u32 w) {
  if (w == 0u) { return 0ULL; }
  if (w >= 64u) { return 0xFFFFFFFFFFFFFFFFULL; }
  return (1ULL << (u64)w) - 1ULL;
}

u64 ev_rotl64(u64 x, u32 w, u32 n) {
  if (w == 0u) { return 0ULL; }
  u64 m = ev_mask64(w);
  u64 v = x & m;
  u32 r = n % w;
  if (r == 0u) { return v; }
  return ((v << (u64)r) | (v >> (u64)(w - r))) & m;
}

u64 ev_rotr64(u64 x, u32 w, u32 n) {
  if (w == 0u) { return 0ULL; }
  u64 m = ev_mask64(w);
  u64 v = x & m;
  u32 r = n % w;
  if (r == 0u) { return v; }
  return ((v >> (u64)r) | (v << (u64)(w - r))) & m;
}

u64 ev_ashr64(u64 x, u32 w, u64 s) {
  if (w == 0u) { return 0ULL; }
  u64 m = ev_mask64(w);
  u64 v = x & m;
  u64 sign = (v >> (u64)(w - 1u)) & 1ULL;
  if (s >= (u64)w) {
    return (sign != 0ULL) ? m : 0ULL;
  }
  u64 res = v >> s;
  if (sign != 0ULL && s > 0ULL) {
    res = res | ((m << ((u64)w - s)) & m);
  }
  return res;
}

u64 ev_rev64(u64 x, u32 w) {
  u64 m = ev_mask64(w);
  u64 v = x & m;
  u64 r = 0ULL;
  u32 i = 0u;
  while (i < w) {
    if (((v >> (u64)i) & 1ULL) != 0ULL) {
      r = r | (1ULL << (u64)(w - 1u - i));
    }
    i = i + 1u;
  }
  return r;
}

u64 ev_clz64(u64 x, u32 w) {
  if (w == 0u) { return 0ULL; }
  u64 m = ev_mask64(w);
  u64 v = x & m;
  u64 c = 0ULL;
  u32 bit = w;
  while (bit > 0u) {
    bit = bit - 1u;
    if (((v >> (u64)bit) & 1ULL) != 0ULL) {
      return c & m;
    }
    c = c + 1ULL;
  }
  return c & m;
}

u64 ev_cpop64(u64 x, u32 w) {
  u64 m = ev_mask64(w);
  u64 v = x & m;
  u64 c = 0ULL;
  u32 i = 0u;
  while (i < w) {
    c = c + ((v >> (u64)i) & 1ULL);
    i = i + 1u;
  }
  return c & m;
}

bool ev_validate_bvp1(u64 prog_ptr, u64 prog_len) {
  if (!bv_validate(prog_ptr, prog_len)) { return false; }
  u32 n_vars = ev_rd32(prog_ptr, 2ULL);
  u32 n_nodes = ev_rd32(prog_ptr, 3ULL);
  u32 n_cwords = ev_rd32(prog_ptr, 4ULL);
  u32 k = 0u;
  while (k < n_vars) {
    u32 vw = ev_rd32(prog_ptr, BV_VARS_OFF + ((u64)k << 1) + 1ULL);
    if (vw > 64u) { return false; }
    k = k + 1u;
  }
  u64 nodes_w = BV_NODES_OFF(n_vars, n_cwords);
  u32 i = 0u;
  while (i < n_nodes) {
    u64 base = nodes_w + (u64)i * 5ULL;
    u32 op = ev_rd32(prog_ptr, base);
    u32 w = ev_rd32(prog_ptr, base + 1ULL);
    if (op < BV_OP_EQ && w > 64u) { return false; }
    i = i + 1u;
  }
  return true;
}

bool ev_load_bvm1(u64 prog_ptr, u32 n_vars, u64 model_ptr, u64 model_len, u64 *var_vals) {
  if (model_ptr == 0ULL || model_len < 16ULL || (model_len & 3ULL) != 0ULL) { return false; }
  if (model_len > 0xFFFFFFFFFFFFFFFFULL - model_ptr) { return false; }
  if (ev_rd32(model_ptr, 0ULL) != BVM_MAGIC || ev_rd32(model_ptr, 1ULL) != BVM_VER) {
    return false;
  }
  if (ev_rd32(model_ptr, 2ULL) != n_vars) { return false; }
  u32 tot_words = ev_rd32(model_ptr, 3ULL);
  if (((4ULL + (u64)tot_words) << 2) != model_len) { return false; }
  u64 pos = 4ULL;
  u32 k = 0u;
  while (k < n_vars) {
    u32 vw = ev_rd32(prog_ptr, BV_VARS_OFF + ((u64)k << 1) + 1ULL);
    u64 nw = ((u64)vw + 31ULL) >> 5;
    if (pos + nw > 4ULL + (u64)tot_words) { return false; }
    u64 v = 0ULL;
    if (nw >= 1ULL) { v = (u64)ev_rd32(model_ptr, pos); }
    if (nw >= 2ULL) { v = v | ((u64)ev_rd32(model_ptr, pos + 1ULL) << 32); }
    var_vals[k] = v & ev_mask64(vw);
    pos = pos + nw;
    k = k + 1u;
  }
  if (pos != 4ULL + (u64)tot_words) { return false; }
  /* Enforce consistency when duplicate bvIdx entries occur in var table. */
  u32 i = 0u;
  while (i < n_vars) {
    u32 bi = ev_rd32(prog_ptr, BV_VARS_OFF + ((u64)i << 1));
    u32 wi = ev_rd32(prog_ptr, BV_VARS_OFF + ((u64)i << 1) + 1ULL);
    u32 j = 0u;
    while (j < i) {
      u32 bj = ev_rd32(prog_ptr, BV_VARS_OFF + ((u64)j << 1));
      if (bj == bi) {
        u32 wj = ev_rd32(prog_ptr, BV_VARS_OFF + ((u64)j << 1) + 1ULL);
        if (wj != wi || var_vals[j] != var_vals[i]) { return false; }
      }
      j = j + 1u;
    }
    i = i + 1u;
  }
  return true;
}

u64 ev_bv_bin(u32 op, u32 w, u64 va, u64 vb) {
  u64 m = ev_mask64(w);
  if (op == BV_OP_AND) { return (va & vb) & m; }
  if (op == BV_OP_OR) { return (va | vb) & m; }
  if (op == BV_OP_XOR) { return (va ^ vb) & m; }
  if (op == BV_OP_ADD) { return (va + vb) & m; }
  if (op == BV_OP_MUL) { return (va * vb) & m; }
  u64 a = va & m;
  u64 b = vb & m;
  if (op == BV_OP_UDIV) { return (b == 0ULL) ? 0ULL : (a / b); }
  return (b == 0ULL) ? a : (a % b);
}

u64 ev_bv_un(u32 op, u32 w, u64 va, u32 arg) {
  u64 m = ev_mask64(w);
  if (op == BV_OP_NOT) { return (~va) & m; }
  if (op == BV_OP_ROTL) { return ev_rotl64(va, w, arg); }
  if (op == BV_OP_ROTR) { return ev_rotr64(va, w, arg); }
  if (op == BV_OP_ASHRC) { return ev_ashr64(va, w, (u64)arg); }
  if (op == BV_OP_REVERSE) { return ev_rev64(va, w); }
  if (op == BV_OP_CLZ) { return ev_clz64(va, w); }
  return ev_cpop64(va, w);
}

u64 ev_node_bv(u64 prog_ptr, u64 cw_off, u64 nd_off, u64 *var_vals, u64 *vals, u32 i) {
  u64 base = nd_off + (u64)i * 5ULL;
  u32 op = ev_rd32(prog_ptr, base);
  u32 w = ev_rd32(prog_ptr, base + 1ULL);
  u32 a = ev_rd32(prog_ptr, base + 2ULL);
  u32 b = ev_rd32(prog_ptr, base + 3ULL);
  u64 m = ev_mask64(w);
  if (op == BV_OP_VAR) { return var_vals[a] & m; }
  if (op == BV_OP_CONST) {
    u64 nw = ((u64)w + 31ULL) >> 5;
    u64 v = 0ULL;
    if (nw >= 1ULL) { v = (u64)ev_rd32(prog_ptr, cw_off + (u64)a); }
    if (nw >= 2ULL) { v = v | ((u64)ev_rd32(prog_ptr, cw_off + (u64)a + 1ULL) << 32); }
    return v & m;
  }
  if (op == BV_OP_EXTRACT) {
    if (a >= 64u) { return 0ULL; }
    return (vals[b] >> (u64)a) & m;
  }
  if (op <= BV_OP_UMOD) { return ev_bv_bin(op, w, vals[a], vals[b]); }
  if (op <= BV_OP_CPOP) { return ev_bv_un(op, w, vals[a], b); }
  if (op == BV_OP_APPEND) {
    u32 rw = ev_rd32(prog_ptr, nd_off + (u64)b * 5ULL + 1ULL);
    u64 hi = (rw >= 64u) ? 0ULL : (vals[a] << (u64)rw);
    return (hi | vals[b]) & m;
  }
  if (op == BV_OP_REPLICATE) {
    u32 aw = ev_rd32(prog_ptr, nd_off + (u64)a * 5ULL + 1ULL);
    u64 acc = 0ULL;
    if (aw > 0u) {
      u64 chunk = vals[a] & ev_mask64(aw);
      u32 k = 0u;
      while (k < b) {
        u64 sh = (u64)k * (u64)aw;
        if (sh < (u64)w) { acc = acc | (chunk << sh); }
        k = k + 1u;
      }
    }
    return acc & m;
  }
  if (op == BV_OP_SHL) {
    u64 s = vals[b];
    return (s >= (u64)w) ? 0ULL : ((vals[a] << s) & m);
  }
  if (op == BV_OP_USHR) {
    u64 s = vals[b];
    return (s >= (u64)w) ? 0ULL : ((vals[a] >> s) & m);
  }
  return ev_ashr64(vals[a], w, vals[b]);
}

u64 ev_node_bool(u64 prog_ptr, u64 nd_off, u64 *vals, u32 i) {
  u64 base = nd_off + (u64)i * 5ULL;
  u32 op = ev_rd32(prog_ptr, base);
  u32 a = ev_rd32(prog_ptr, base + 2ULL);
  u32 b = ev_rd32(prog_ptr, base + 3ULL);
  u32 c = ev_rd32(prog_ptr, base + 4ULL);
  if (op == BV_OP_EQ) { return (vals[a] == vals[b]) ? 1ULL : 0ULL; }
  if (op == BV_OP_ULT) { return (vals[a] < vals[b]) ? 1ULL : 0ULL; }
  if (op == BV_OP_GETLSBD) {
    u32 aw = ev_rd32(prog_ptr, nd_off + (u64)a * 5ULL + 1ULL);
    return (b < aw) ? ((vals[a] >> (u64)b) & 1ULL) : 0ULL;
  }
  if (op == BV_OP_BCONST) { return (u64)(a & 1u); }
  if (op == BV_OP_BNOT) { return vals[a] ^ 1ULL; }
  if (op == BV_OP_GATE_AND) { return vals[a] & vals[b]; }
  if (op == BV_OP_GATE_XOR) { return vals[a] ^ vals[b]; }
  if (op == BV_OP_GATE_BEQ) { return (vals[a] == vals[b]) ? 1ULL : 0ULL; }
  if (op == BV_OP_GATE_OR) { return vals[a] | vals[b]; }
  return (vals[a] != 0ULL) ? vals[b] : vals[c];
}

u64 ev_node_val(u64 prog_ptr, u64 cw_off, u64 nd_off, u64 *var_vals, u64 *vals, u32 i) {
  u32 op = ev_rd32(prog_ptr, nd_off + (u64)i * 5ULL);
  if (op < BV_OP_EQ) {
    return ev_node_bv(prog_ptr, cw_off, nd_off, var_vals, vals, i);
  }
  return ev_node_bool(prog_ptr, nd_off, vals, i);
}

u64 bvp1_eval_model_bytes(u64 prog_ptr, u64 prog_len, u64 model_ptr, u64 model_len,
                          u64 work_ptr, u64 work_cap) {
  if (!ev_validate_bvp1(prog_ptr, prog_len)) { return 0ULL; }
  if (work_ptr == 0ULL || work_cap > 0xFFFFFFFFFFFFFFFFULL - work_ptr) { return 0ULL; }
  u64 pad = (8ULL - (work_ptr & 7ULL)) & 7ULL;
  if (work_cap < pad) { return 0ULL; }
  u64 work_base = work_ptr + pad;
  u64 avail = work_cap - pad;
  u32 n_vars = ev_rd32(prog_ptr, 2ULL);
  u32 n_nodes = ev_rd32(prog_ptr, 3ULL);
  u32 n_cwords = ev_rd32(prog_ptr, 4ULL);
  u32 root = ev_rd32(prog_ptr, 5ULL);
  u64 need = ((u64)n_vars + (u64)n_nodes) << 3;
  if (need > avail) { return 0ULL; }
  u64 *var_vals = (u64 *)work_base;
  u64 *vals = (u64 *)(work_base + ((u64)n_vars << 3));
  if (!ev_load_bvm1(prog_ptr, n_vars, model_ptr, model_len, var_vals)) { return 0ULL; }
  u64 cw_off = BV_CWORDS_OFF(n_vars);
  u64 nd_off = BV_NODES_OFF(n_vars, n_cwords);
  u32 i = 0u;
  while (i < n_nodes) {
    vals[i] = ev_node_val(prog_ptr, cw_off, nd_off, var_vals, vals, i);
    i = i + 1u;
  }
  return (vals[root] == 1ULL) ? 10ULL : 0ULL;
}

void ev_copy_bytes(u64 dst, u64 src, u64 n) {
  u8 *d = (u8 *)dst;
  u8 *s = (u8 *)src;
  u64 i = 0ULL;
  while (i < n) {
    d[i] = s[i];
    i = i + 1ULL;
  }
}

u64 bvprop_solve_bytes(u64 prog_ptr, u64 prog_len, u64 vm_ctx,
                       u64 work_ptr, u64 work_cap, u64 wasm_fuel) {
  if (prog_ptr == 0ULL || prog_len < 32ULL || vm_ctx == 0ULL || wasm_fuel == 0ULL) {
    return 0ULL;
  }
  if (prog_len > 0x1000000ULL) { return 0ULL; }
  u64 *vm = (u64 *)vm_ctx;
  u64 mem_base = vm[0];
  u64 mem_len = vm[1];
  u64 mem_cap = vm[2];
  if (mem_base == 0ULL || mem_len < 65536ULL || mem_len > mem_cap) { return 0ULL; }
  u64 in_off = 16384ULL;
  u64 prog_al = (prog_len + 7ULL) & ~7ULL;
  if (in_off + prog_al + 16384ULL > mem_len) { return 0ULL; }
  u64 out_off = in_off + prog_al;
  u64 out_max = 16384ULL;
  ev_copy_bytes(mem_base + in_off, prog_ptr, prog_len);
  u32 w_st = 0u;
  u64 w_rem = 0ULL;
  u32 w_len = 0u;
  C0_TIE3(w_st, w_rem, w_len,
          bvprop_wasm_solve(vm_ctx, wasm_fuel, (u32)in_off, (u32)out_off, (u32)out_max));
  (void)w_rem;
  if (w_st != 0u || w_len < 16u || (u64)w_len > out_max) { return 0ULL; }
  return bvp1_eval_model_bytes(prog_ptr, prog_len, mem_base + out_off, (u64)w_len,
                               work_ptr, work_cap);
}
"

/-- Open `bvprop` host `Module` calling lowered Wasm via `bvprop_wasm_extern`. -/
def bvpropHostModule : LeanQbe.T.Module :=
  { fns := Validate.fns ++ fns, externs := [bvprop_wasm_extern], exits := [] }

def topoSortFnsAux (fuel : Nat) (allowed : List SigEntry)
    (acc rest : List Fn) : List Fn :=
  match fuel, rest with
  | 0, _ => acc ++ rest
  | _, [] => acc
  | k + 1, _ =>
    let ready := rest.filter (fun f => f.checkCallsOk allowed [])
    let later := rest.filter (fun f => !(f.checkCallsOk allowed []))
    if ready.isEmpty then
      acc ++ rest
    else
      let allowed' := allowed ++ ready.map Fn.sig
      topoSortFnsAux k allowed' (acc ++ ready) later

/-- Topological sort of an acyclic function list (callees before callers). -/
def topoSortFns (fns : List Fn) : List Fn :=
  topoSortFnsAux (fns.length + 1) [] [] fns

/-- Closed topological Wasm guest `Module` (`externs := []`, `exits := []`). -/
def topoGuestMod (guestFns : List Fn) : LeanQbe.T.Module :=
  { fns := topoSortFns guestFns, externs := [], exits := [] }

/-- Closed `bvprop` `Module` linking lowered guest `guestFns` (callees-first) below host fns. -/
def linkGuestWithHost (guestFns : List Fn) : LeanQbe.T.Module :=
  { fns := topoSortFns guestFns ++ Validate.fns ++ fns, externs := [], exits := [] }

/-- Closed `bvprop` module linked against `GuestBytes.validLoweredRes`. -/
def bvpropAllModule? : Except String LeanQbe.T.Module := do
  let (_, wmod) ← GuestBytes.validLoweredRes
  pure (linkGuestWithHost wmod.fns)

/-- Closed `bvprop` module linked with valid Wasm guest. -/
def bvpropAllModule : LeanQbe.T.Module :=
  match bvpropAllModule? with
  | .ok m => m
  | .error _ => bvpropHostModule

/-- Closed `bvprop` module linked against `GuestBytes.hostileLoweredRes`. -/
def bvpropHostileModule? : Except String LeanQbe.T.Module := do
  let (_, wmod) ← GuestBytes.hostileLoweredRes
  pure (linkGuestWithHost wmod.fns)

/-- Closed `bvprop` module linked with hostile Wasm guest. -/
def bvpropHostileModule : LeanQbe.T.Module :=
  match bvpropHostileModule? with
  | .ok m => m
  | .error _ => bvpropHostModule

end

public section

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

private theorem topoSortFnsAux_mem :
    ∀ fuel allowed acc rest (f : Fn),
      f ∈ topoSortFnsAux fuel allowed acc rest → f ∈ acc ∨ f ∈ rest
  | 0, _, acc, rest, _, hf => List.mem_append.mp hf
  | k + 1, allowed, acc, rest, f, hf => by
    cases hrest : rest with
    | nil =>
      rw [hrest] at hf; simp only [topoSortFnsAux] at hf; exact .inl hf
    | cons x xs =>
      rw [hrest] at hf; dsimp only [topoSortFnsAux] at hf
      split at hf
      · simpa [hrest] using List.mem_append.mp hf
      · have ih := topoSortFnsAux_mem k (allowed ++ _) (acc ++ _) _ f hf
        rcases ih with hacc | hlater
        · rcases List.mem_append.mp hacc with ha | hr
          · exact .inl ha
          · exact .inr (by simpa [hrest] using (List.mem_filter.mp hr).1)
        · exact .inr (by simpa [hrest] using (List.mem_filter.mp hlater).1)

theorem topoSortFns_mem {fs : List Fn} {f : Fn} (hf : f ∈ topoSortFns fs) : f ∈ fs := by
  rcases topoSortFnsAux_mem (fs.length + 1) [] [] fs f hf with hacc | hrest
  · cases hacc
  · exact hrest

theorem bvpropHostModule_wf : ∀ f ∈ bvpropHostModule.fns, f.Wf :=
  append_wf Validate.fns_wf fns_wf

theorem linkGuestWithHost_wf {guestFns : List Fn} (hg : ∀ f ∈ guestFns, f.Wf) :
    ∀ f ∈ (linkGuestWithHost guestFns).fns, f.Wf :=
  append_wf (append_wf (fun f hf => hg f (topoSortFns_mem hf)) Validate.fns_wf) fns_wf

end

end LeanQbe.T.Examples.Bitblast.PropSls.Host
