/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Linarith.Bytes
public import LeanQbe.T.Frontend.C0
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Module
public import LeanQbe.T.Wf
meta import LeanQbe.T.Frontend.C0

/-!
# `GrindCheckers.Linarith.OrderProgram`: Direct Verified C0 Bellman-Ford Negative-Cycle Solver

Pure C0, acyclic, `<= 6` args, `0` externs, `0` `malloc` difference-logic negative-cycle solver
on the `ORD1` binary wire format (`x_u ≤ x_v + Int.cast k`):
- `order_zero(dist, n)`: zero-initializes `dist[0..n-1]`.
- `order_relax_pass(edges, n_vars, n_edges, dist)`: performs one overflow-checked Bellman-Ford
  relaxation pass, returning `0` (fixed point), `1` (relaxed), or `2` (bad vertex / `i64` overflow).
- `order_check_words(prob, plen_w, work, wlen_w)`: runs `n_vars - 1` relaxation passes plus one
  final negative-cycle detection pass, returning `1` iff a negative cycle is detected.
- `order_check_unsat_bytes(prob, prob_len, aux, aux_len, work, work_len)`: canonical 3-buffer
  (`canon3BufAbi`) entry point compatible with BOTH `FastInterp` (`Verified6`) and `LeanQbeNative`
  JIT (`NativeProc`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Linarith

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Frontend.C0

@[expose] public section

local elab "order_c0! " pfx:ident src:str : command => do
  let srcId := Lean.mkIdent (pfx.getId.appendAfter "_src")
  Lean.Elab.Command.elabCommand (← `(def $srcId : String := $src))
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitWf := true)

order_c0! ordC0 "
void order_zero(u64 *dist, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    dist[i] = 0ULL;
    i = i + 1ULL;
  }
}

u64 order_relax_pass(u64 *edges, u64 n_vars, u64 n_edges, u64 *dist) {
  u64 changed = 0ULL;
  u64 e = 0ULL;
  while (e < n_edges) {
    u64 uv = edges[2ULL * e];
    u64 u = uv & 0xFFFFFFFFULL;
    u64 v = uv >> 32ULL;
    if (u >= n_vars) { return 2ULL; }
    if (v >= n_vars) { return 2ULL; }
    u64 k = edges[2ULL * e + 1ULL];
    u64 dv = dist[v];
    u64 du = dist[u];
    u64 s = dv + k;
    if ((((dv ^ s) & (k ^ s)) >> 63ULL) != 0ULL) { return 2ULL; }
    if ((i64)s < (i64)du) {
      dist[u] = s;
      changed = 1ULL;
    }
    e = e + 1ULL;
  }
  return changed;
}

u64 order_check_words(u64 *prob, u64 plen_w, u64 *work, u64 wlen_w) {
  if (plen_w < 2ULL) { return 0ULL; }
  u64 h0 = prob[0ULL];
  if ((h0 & 0xFFFFFFFFULL) != 0x3144524FULL) { return 0ULL; }
  u64 n_vars = h0 >> 32ULL;
  u64 n_edges = prob[1ULL];
  if (n_vars == 0ULL) { return 0ULL; }
  if (n_vars > 0x100000ULL) { return 0ULL; }
  if (n_edges > 0x1000000ULL) { return 0ULL; }
  if (plen_w != 2ULL + 2ULL * n_edges) { return 0ULL; }
  if (wlen_w < n_vars) { return 0ULL; }
  order_zero(work, n_vars);
  u64 rounds = n_vars - 1ULL;
  u64 r = 0ULL;
  while (r < rounds) {
    u64 st = order_relax_pass(prob + 2ULL, n_vars, n_edges, work);
    if (st != 1ULL) { return 0ULL; }
    r = r + 1ULL;
  }
  u64 fin = order_relax_pass(prob + 2ULL, n_vars, n_edges, work);
  if (fin == 1ULL) { return 1ULL; }
  return 0ULL;
}

u64 order_check_unsat_bytes(u64 *prob, u64 prob_len, u64 *aux, u64 aux_len,
                            u64 *work, u64 work_len) {
  if ((prob_len & 7ULL) != 0ULL) { return 0ULL; }
  return order_check_words(prob, prob_len >> 3ULL, work, work_len >> 3ULL);
}
"

/-! ## Specifications & Contracts -/

/-- Signed 64-bit distance value stored at index `u` in `ds`. -/
def distI (ds : List (BitVec 64)) (u : Nat) : Int :=
  (ds.getD u 0#64).toInt

/-- Every `u < nVars` holds the weight of some directed walk starting at `u`. -/
def AllWalks (edges : List OrdEdge) (nVars : Nat) (ds : List (BitVec 64)) : Prop :=
  ∀ u < nVars, ∃ t len, Nonempty (Walk edges u t len (distI ds u))

/-- Pure semantic witness established when `order_check_words` / `order_check_unsat_bytes`
returns `1#64`: the `ORD1` header parses cleanly, all edge endpoints are `< nVars`, and
Bellman-Ford finds an `nVars`-step negative-cycle witness. -/
def OrderUnsatWitness (ws : List (BitVec 64)) : Prop :=
  ∃ (nVars nEdges : Nat) (dist : List Int),
    let edges := decodeEdges ws 2 nEdges
    2 + 2 * nEdges ≤ ws.length ∧
    (ws.getD 1 0#64).toNat = nEdges ∧
    (∀ e ∈ edges, e.u < nVars ∧ e.v < nVars) ∧
    (∀ u < nVars, ∀ t len w, len < nVars → Nonempty (Walk edges u t len w) →
      dist.getD u 0 ≤ w) ∧
    (∃ e ∈ edges, ∃ t len dv du,
      Nonempty (Walk edges e.v t len dv) ∧ du ≤ dist.getD e.u 0 ∧ dv + e.k < du)

/-- Contract for `order_zero(dist, n)`. -/
def orderZeroSpec : Spec [i64, i64] [] :=
  fun (dist, n, ()) m Q _ =>
    ∃ (ds : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 dist ds ⋆ R) m ∧
      n.toNat ≤ ds.length ∧ ds.length < 2 ^ 60 ∧
      ∀ ds' m',
        ds'.length = ds.length →
        (∀ i < n.toNat, ds'.getD i 0#64 = 0#64) →
        (array64 dist ds' ⋆ R) m' →
        Q () m'

/-- Contract for `order_relax_pass(edges, n_vars, n_edges, dist)`. -/
def orderRelaxPassSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (edgesPtr, nVars, nEdges, distPtr, ()) m Q _ =>
    ∃ (es ds : List (BitVec 64)) (R : Mem 64 → Prop),
      let edges := decodeEdges es 0 nEdges.toNat
      (array64 edgesPtr es ⋆ array64 distPtr ds ⋆ R) m ∧
      es.length = 2 * nEdges.toNat ∧
      nVars.toNat ≤ ds.length ∧
      es.length < 2 ^ 58 ∧ ds.length < 2 ^ 58 ∧ nVars.toNat < 2 ^ 32 ∧
      AllWalks edges nVars.toNat ds ∧
      ∀ (rc : BitVec 64) (ds' : List (BitVec 64)) (m' : Mem 64),
        ds'.length = ds.length →
        (array64 edgesPtr es ⋆ array64 distPtr ds' ⋆ R) m' →
        (rc = 1#64 →
          (∀ e ∈ edges, e.u < nVars.toNat ∧ e.v < nVars.toNat) ∧
          AllWalks edges nVars.toNat ds' ∧
          (∀ u < nVars.toNat, distI ds' u ≤ distI ds u) ∧
          (∀ e ∈ edges, distI ds' e.u ≤ distI ds e.v + e.k) ∧
          (∃ e ∈ edges, ∃ t len dv du,
            Nonempty (Walk edges e.v t len dv) ∧ du ≤ distI ds e.u ∧ dv + e.k < du)) →
        Q (rc, ()) m'

/-- Contract for `order_check_words(prob, plen_w, work, wlen_w)`. -/
def orderCheckWordsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (probPtr, plenW, workPtr, wlenW, ()) m Q _ =>
    ∃ (pws wws : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 probPtr pws ⋆ array64 workPtr wws ⋆ R) m ∧
      plenW.toNat = pws.length ∧ wlenW.toNat = wws.length ∧
      pws.length < 2 ^ 58 ∧ wws.length < 2 ^ 58 ∧
      ∀ (rc : BitVec 64) (wws' : List (BitVec 64)) (m' : Mem 64),
        wws'.length = wws.length →
        (array64 probPtr pws ⋆ array64 workPtr wws' ⋆ R) m' →
        (rc = 1#64 → OrderUnsatWitness pws) →
        Q (rc, ()) m'

/-- Contract for `order_check_unsat_bytes(prob, prob_len, aux, aux_len, work, work_len)`. -/
def orderCheckBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, probLen, auxPtr, auxLen, workPtr, workLen, ()) m Q _ =>
    ∃ (pb ab wb : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ R) m ∧
      probLen.toNat = pb.length ∧ auxLen.toNat = ab.length ∧ workLen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ ab.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → ∃ pws : List (BitVec 64), bytes64 pws = pb ∧ OrderUnsatWitness pws) →
        Q (rc, ()) m'

/-- Canonical environment for `ordC0_module`. -/
def orderEnv : Env
  | "order_zero", [.bits 64, .bits 64], [] => orderZeroSpec
  | "order_relax_pass", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => orderRelaxPassSpec
  | "order_check_words", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => orderCheckWordsSpec
  | "order_check_unsat_bytes", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => orderCheckBytesSpec
  | _, _, _ => fun _ _ _ _ => False

end

end LeanQbe.T.Examples.GrindCheckers.Linarith
