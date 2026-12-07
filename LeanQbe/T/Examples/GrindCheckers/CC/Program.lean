/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CC.Wire
public import LeanQbe.T.Frontend.C0
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Module
public import LeanQbe.T.Wf
meta import LeanQbe.T.Frontend.C0

/-!
# `GrindCheckers.CC.Program`: Verified C0 Direct Multi-Sorted Congruence Closure (`CC1`)

Implements `cc_solve_bytes(prob, prob_len, cert, cert_len, work, work_len)` in pure acyclic C0
(`8` functions, `<= 6` arguments everywhere, `0` externs, `0` BigNum, pure `u32`/`u64`, empty
`cert`!):
* `cc_init_arrays`: initializes `parent[n]`, `uf_size[n]`, `use_head[n]`, `sig_bucket[n]`,
  `sig_next[n]`, and `sig_head[cap]`.
* `cc_build_uses`: populates singly-linked `use_list`s (`use_head[n]`, `use_node[2*n]`,
  `use_next[2*n]`) mapping each child node to its parent `APP1`/`APP2` nodes.
* `cc_find`: bounded path-halving Union-Find find preserving `SoundUFRel`.
* `cc_merge`: union-by-size merge pushing `old_root` onto worklist `wl[n]`.
* `cc_sig_unlink` & `cc_sig_probe`: separate-chaining congruence table with explicit soundness
  guard `(tag, sym, find(a0), find(a1))` before calling `cc_merge`.
* `cc_drain_wl`: drains the merge worklist, re-probing and splicing parent `use_list`s.
* `cc_solve_words` & `cc_solve_bytes`: validates `CC01` wire header + topological DAG, closes
  under asserted equalities & congruence, and checks either `find(goal_lhs) == find(goal_rhs)`
  (`n_diseqs = 0`) or `∃ j, find(dl_j) == find(dr_j)` (`n_diseqs > 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CC

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Frontend.C0

@[expose] public section

local elab "cc_c0! " pfx:ident src:str : command => do
  let srcId := Lean.mkIdent (pfx.getId.appendAfter "_src")
  Lean.Elab.Command.elabCommand (← `(def $srcId : String := $src))
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitWf := true)

cc_c0! cc "
void cc_init_arrays(u32 *work, u64 n, u64 cap) {
  u64 i = 0ULL;
  while (i < n) {
    work[i] = (u32)i;
    work[n + i] = 1u;
    work[2ULL * n + i] = 0xFFFFFFFFu;
    work[4ULL * n + i] = 0xFFFFFFFFu;
    work[5ULL * n + i] = 0xFFFFFFFFu;
    i = i + 1ULL;
  }
  u64 j = 0ULL;
  while (j < cap) {
    work[10ULL * n + j] = 0xFFFFFFFFu;
    j = j + 1ULL;
  }
}

u64 cc_push_use(u32 *work, u64 n, u64 child, u64 pnode, u64 edge_cnt) {
  if (child < n && edge_cnt < 2ULL * n) {
    work[6ULL * n + edge_cnt] = (u32)pnode;
    work[8ULL * n + edge_cnt] = work[2ULL * n + child];
    work[2ULL * n + child] = (u32)edge_cnt;
    return edge_cnt + 1ULL;
  }
  return edge_cnt;
}

void cc_build_uses(const u32 *prob, u32 *work, u64 n) {
  u64 edge_cnt = 0ULL;
  u64 i = 0ULL;
  while (i < n) {
    u64 pbase = 6ULL + 4ULL * i;
    u32 tag = prob[pbase];
    if (tag >= 1u) {
      u64 a0 = (u64)prob[pbase + 2ULL];
      edge_cnt = cc_push_use(work, n, a0, i, edge_cnt);
      if (tag == 2u) {
        u64 a1 = (u64)prob[pbase + 3ULL];
        if (a1 != a0) {
          edge_cnt = cc_push_use(work, n, a1, i, edge_cnt);
        }
      }
    }
    i = i + 1ULL;
  }
}

u64 cc_find(u32 *parent, u64 x, u64 n) {
  u64 cur = x;
  u64 steps = 0ULL;
  while (steps < n) {
    u64 p = (u64)parent[cur];
    if (p == cur) { return cur; }
    if (p >= n) { return cur; }
    u64 gp = (u64)parent[p];
    if (gp >= n) { return p; }
    parent[cur] = (u32)gp;
    cur = gp;
    steps = steps + 1ULL;
  }
  return cur;
}

u64 cc_merge(u32 *work, u64 n, u64 u, u64 v, u64 wl_tail) {
  u64 ru = cc_find(work, u, n);
  u64 rv = cc_find(work, v, n);
  if (ru == rv) { return wl_tail; }
  u32 su = work[n + ru];
  u32 sv = work[n + rv];
  if (su > sv) {
    u64 tmp = ru;
    ru = rv;
    rv = tmp;
    u32 stmp = su;
    su = sv;
    sv = stmp;
  }
  work[ru] = (u32)rv;
  work[n + rv] = su + sv;
  if (wl_tail < n) {
    work[3ULL * n + wl_tail] = (u32)ru;
    wl_tail = wl_tail + 1ULL;
  }
  return wl_tail;
}

void cc_sig_unlink(u32 *work, u64 n, u64 cap, u64 u) {
  u64 b = (u64)work[4ULL * n + u];
  if (b >= cap) { return; }
  work[4ULL * n + u] = 0xFFFFFFFFu;
  u64 cur = (u64)work[10ULL * n + b];
  if (cur == u) {
    work[10ULL * n + b] = work[5ULL * n + u];
    work[5ULL * n + u] = 0xFFFFFFFFu;
    return;
  }
  u64 steps = 0ULL;
  while (cur < n && steps < n) {
    u64 nxt = (u64)work[5ULL * n + cur];
    if (nxt == u) {
      work[5ULL * n + cur] = work[5ULL * n + u];
      work[5ULL * n + u] = 0xFFFFFFFFu;
      return;
    }
    cur = nxt;
    steps = steps + 1ULL;
  }
  work[5ULL * n + u] = 0xFFFFFFFFu;
}

u64 cc_sig_probe(const u32 *prob, u32 *work, u64 n, u64 mask, u64 u, u64 wl_tail) {
  u64 ubase = 6ULL + 4ULL * u;
  u32 tag = prob[ubase];
  if (tag == 0u || tag > 2u) { return wl_tail; }
  u32 sym = prob[ubase + 1ULL];
  u64 a0 = (u64)prob[ubase + 2ULL];
  if (a0 >= n) { return wl_tail; }
  u64 r0 = cc_find(work, a0, n);
  u64 r1 = 0ULL;
  if (tag == 2u) {
    u64 a1 = (u64)prob[ubase + 3ULL];
    if (a1 >= n) { return wl_tail; }
    r1 = cc_find(work, a1, n);
  }
  u64 cap = mask + 1ULL;
  cc_sig_unlink(work, n, cap, u);
  u64 h = ((u64)tag * 0x9E3779B97F4A7C15ULL) ^
          ((u64)sym * 0xBF58476D1CE4E5B9ULL) ^
          (r0 * 0x94D049BB133111EBULL) ^
          (r1 * 0xD6E8FEB86659FD93ULL);
  h = (h ^ (h >> 30ULL)) & mask;
  u64 cur = (u64)work[10ULL * n + h];
  u64 steps = 0ULL;
  while (cur < n && steps < n) {
    u64 cbase = 6ULL + 4ULL * cur;
    if (prob[cbase] == tag && prob[cbase + 1ULL] == sym) {
      u64 ca0 = (u64)prob[cbase + 2ULL];
      if (ca0 < n && cc_find(work, ca0, n) == r0) {
        if (tag == 1u) {
          return cc_merge(work, n, u, cur, wl_tail);
        } else {
          u64 ca1 = (u64)prob[cbase + 3ULL];
          if (ca1 < n && cc_find(work, ca1, n) == r1) {
            return cc_merge(work, n, u, cur, wl_tail);
          }
        }
      }
    }
    cur = (u64)work[5ULL * n + cur];
    steps = steps + 1ULL;
  }
  work[5ULL * n + u] = work[10ULL * n + h];
  work[10ULL * n + h] = (u32)u;
  work[4ULL * n + u] = (u32)h;
  return wl_tail;
}

u64 cc_drain_wl(const u32 *prob, u32 *work, u64 n, u64 mask, u64 wl_tail) {
  if (wl_tail > n) { return wl_tail; }
  u64 wl_head = 0ULL;
  while (wl_head < wl_tail) {
    u64 old_root = (u64)work[3ULL * n + wl_head];
    wl_head = wl_head + 1ULL;
    if (old_root < n) {
      u64 e = (u64)work[2ULL * n + old_root];
      work[2ULL * n + old_root] = 0xFFFFFFFFu;
      u64 steps = 0ULL;
      while (e < 2ULL * n && steps < 2ULL * n) {
        u64 nxt = (u64)work[8ULL * n + e];
        u64 p = (u64)work[6ULL * n + e];
        u64 nr = cc_find(work, old_root, n);
        work[8ULL * n + e] = work[2ULL * n + nr];
        work[2ULL * n + nr] = (u32)e;
        if (p < n) {
          wl_tail = cc_sig_probe(prob, work, n, mask, p, wl_tail);
        }
        e = nxt;
        steps = steps + 1ULL;
      }
    }
  }
  return wl_tail;
}

u64 cc_check_nodes(const u32 *prob, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    u64 base = 6ULL + 4ULL * i;
    u32 tag = prob[base];
    if (tag > 2u) { return 0ULL; }
    if (tag >= 1u) {
      if ((u64)prob[base + 2ULL] >= i) { return 0ULL; }
    }
    if (tag == 2u) {
      if ((u64)prob[base + 3ULL] >= i) { return 0ULL; }
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

u64 cc_check_pairs(const u32 *prob, u64 n, u64 off, u64 count) {
  u64 k = 0ULL;
  while (k < count) {
    u64 pbase = off + 2ULL * k;
    if ((u64)prob[pbase] >= n || (u64)prob[pbase + 1ULL] >= n) { return 0ULL; }
    k = k + 1ULL;
  }
  return 1ULL;
}

void cc_run_closure(const u32 *prob, u32 *work, u64 n, u64 mask) {
  u64 cap = mask + 1ULL;
  u64 n_eqs = (u64)prob[2ULL];
  u64 eqs_off = 6ULL + 4ULL * n;
  cc_init_arrays(work, n, cap);
  cc_build_uses(prob, work, n);
  u64 wl_tail = 0ULL;
  u64 i = 0ULL;
  while (i < n) {
    u32 tag = prob[6ULL + 4ULL * i];
    if (tag >= 1u) {
      wl_tail = cc_sig_probe(prob, work, n, mask, i, wl_tail);
    }
    i = i + 1ULL;
  }
  u64 k = 0ULL;
  while (k < n_eqs) {
    u64 ebase = eqs_off + 2ULL * k;
    wl_tail = cc_merge(work, n, (u64)prob[ebase], (u64)prob[ebase + 1ULL], wl_tail);
    k = k + 1ULL;
  }
  cc_drain_wl(prob, work, n, mask, wl_tail);
}

u64 cc_check_queries(const u32 *prob, u32 *work, u64 n) {
  u64 n_eqs = (u64)prob[2ULL];
  u64 n_diseqs = (u64)prob[3ULL];
  u64 goal_lhs = (u64)prob[4ULL];
  u64 goal_rhs = (u64)prob[5ULL];
  u64 diseqs_off = 6ULL + 4ULL * n + 2ULL * n_eqs;
  if (n_diseqs == 0ULL) {
    u64 rl = cc_find(work, goal_lhs, n);
    u64 rr = cc_find(work, goal_rhs, n);
    return (rl == rr) ? 1ULL : 0ULL;
  }
  u64 j = 0ULL;
  while (j < n_diseqs) {
    u64 dbase = diseqs_off + 2ULL * j;
    u64 rl = cc_find(work, (u64)prob[dbase], n);
    u64 rr = cc_find(work, (u64)prob[dbase + 1ULL], n);
    if (rl == rr) { return 1ULL; }
    j = j + 1ULL;
  }
  return 0ULL;
}

u64 cc_solve_words(const u32 *prob, u64 pwords, u32 *work, u64 wwords) {
  if (pwords < 6ULL) { return 0ULL; }
  if (prob[0ULL] != 0x31304343u) { return 0ULL; }
  u64 n = (u64)prob[1ULL];
  u64 n_eqs = (u64)prob[2ULL];
  u64 n_diseqs = (u64)prob[3ULL];
  u64 goal_lhs = (u64)prob[4ULL];
  u64 goal_rhs = (u64)prob[5ULL];
  if (n == 0ULL || n > 0x07FFFFFFULL) { return 0ULL; }
  if (n_eqs > 0x1FFFFFFFULL || n_diseqs > 0x1FFFFFFFULL) { return 0ULL; }
  u64 eqs_off = 6ULL + 4ULL * n;
  u64 diseqs_off = eqs_off + 2ULL * n_eqs;
  u64 exp_words = diseqs_off + 2ULL * n_diseqs;
  if (pwords != exp_words) { return 0ULL; }
  u64 cap = 2ULL;
  while (cap < 2ULL * n) {
    cap = cap + cap;
  }
  u64 mask = cap - 1ULL;
  if (wwords < 10ULL * n + cap) { return 0ULL; }
  if (n_diseqs == 0ULL && (goal_lhs >= n || goal_rhs >= n)) { return 0ULL; }
  if (cc_check_nodes(prob, n) == 0ULL) { return 0ULL; }
  if (cc_check_pairs(prob, n, eqs_off, n_eqs) == 0ULL) { return 0ULL; }
  if (cc_check_pairs(prob, n, diseqs_off, n_diseqs) == 0ULL) { return 0ULL; }
  cc_run_closure(prob, work, n, mask);
  return cc_check_queries(prob, work, n);
}

u64 cc_solve_bytes(const u32 *prob, u64 prob_len, const u32 *cert, u64 cert_len,
                   u32 *work, u64 work_len) {
  if ((prob_len & 3ULL) != 0ULL) { return 0ULL; }
  if (cert_len != 0ULL) { return 0ULL; }
  if ((work_len & 3ULL) != 0ULL) { return 0ULL; }
  u64 pwords = prob_len >> 2ULL;
  u64 wwords = work_len >> 2ULL;
  if (pwords > 0x3FFFFFFFULL || wwords > 0x3FFFFFFFULL) { return 0ULL; }
  return cc_solve_words(prob, pwords, work, wwords);
}
"

/-! ## Semantic Predicates & Function Contracts (`Spec`) -/

/-- Equivalence relation axioms for Union-Find soundness. -/
def EquivRel (R : Nat → Nat → Prop) : Prop :=
  (∀ x, R x x) ∧ (∀ x y, R x y → R y x) ∧ (∀ x y z, R x y → R y z → R x z)

/-- Congruence closure axioms for `APP1`/`APP2` nodes in `ps`. -/
def CongrRel (ps : List (BitVec 32)) (n : Nat) (R : Nat → Nat → Prop) : Prop :=
  (∀ u < n, ∀ v < n,
    ps.getD (6 + 4 * u) 0#32 = 1#32 → ps.getD (6 + 4 * v) 0#32 = 1#32 →
    ps.getD (6 + 4 * u + 1) 0#32 = ps.getD (6 + 4 * v + 1) 0#32 →
    R (ps.getD (6 + 4 * u + 2) 0#32).toNat (ps.getD (6 + 4 * v + 2) 0#32).toNat →
    R u v) ∧
  (∀ u < n, ∀ v < n,
    ps.getD (6 + 4 * u) 0#32 = 2#32 → ps.getD (6 + 4 * v) 0#32 = 2#32 →
    ps.getD (6 + 4 * u + 1) 0#32 = ps.getD (6 + 4 * v + 1) 0#32 →
    R (ps.getD (6 + 4 * u + 2) 0#32).toNat (ps.getD (6 + 4 * v + 2) 0#32).toNat →
    R (ps.getD (6 + 4 * u + 3) 0#32).toNat (ps.getD (6 + 4 * v + 3) 0#32).toNat →
    R u v)

/-- Single-line Union-Find soundness invariant: every `parent[i]` is `< n` and `R`-equivalent
to `i`. -/
def SoundUFRel (R : Nat → Nat → Prop) (n : Nat) (ws : List (BitVec 32)) : Prop :=
  n ≤ ws.length ∧
  ∀ i < n, (ws.getD i 0#32).toNat < n ∧ R i (ws.getD i 0#32).toNat

def initArraysSpec : Spec [i64, i64, i64] [] :=
  fun ⟨work, n, cap, ⟨⟩⟩ mem Q _ =>
    ∃ (ws : List (BitVec 32)) (F : Mem 64 → Prop),
      (array (t := i32) work ws ⋆ F) mem ∧
      1 ≤ n.toNat ∧ 1 ≤ cap.toNat ∧
      10 * n.toNat + cap.toNat ≤ ws.length ∧ ws.length < 2 ^ 60 ∧
      ∀ (ws' : List (BitVec 32)) (mem' : Mem 64),
        ws'.length = ws.length →
        (∀ i < n.toNat, ws'.getD i 0#32 = BitVec.ofNat 32 i) →
        (array (t := i32) work ws' ⋆ F) mem' →
        Q () mem'

def pushUseSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨work, n, _child, _pnode, edgeCnt, ⟨⟩⟩ mem Q _ =>
    ∃ (ws : List (BitVec 32)) (F : Mem 64 → Prop),
      (array (t := i32) work ws ⋆ F) mem ∧
      10 * n.toNat ≤ ws.length ∧ ws.length < 2 ^ 60 ∧ edgeCnt.toNat ≤ 2 * n.toNat ∧
      ∀ (edgeCnt' : BitVec 64) (ws' : List (BitVec 32)) (mem' : Mem 64),
        ws'.length = ws.length →
        edgeCnt'.toNat ≤ 2 * n.toNat →
        (∀ i < n.toNat, ws'.getD i 0#32 = ws.getD i 0#32) →
        (array (t := i32) work ws' ⋆ F) mem' →
        Q (edgeCnt', ()) mem'

def buildUsesSpec : Spec [i64, i64, i64] [] :=
  fun ⟨prob, work, n, ⟨⟩⟩ mem Q _ =>
    ∃ (ps ws : List (BitVec 32)) (F : Mem 64 → Prop),
      (array (t := i32) prob ps ⋆ array (t := i32) work ws ⋆ F) mem ∧
      6 + 4 * n.toNat ≤ ps.length ∧ ps.length < 2 ^ 60 ∧
      10 * n.toNat ≤ ws.length ∧ ws.length < 2 ^ 60 ∧
      ∀ (ws' : List (BitVec 32)) (mem' : Mem 64),
        ws'.length = ws.length →
        (∀ i < n.toNat, ws'.getD i 0#32 = ws.getD i 0#32) →
        (array (t := i32) prob ps ⋆ array (t := i32) work ws' ⋆ F) mem' →
        Q () mem'

def findSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨parent, x, n, ⟨⟩⟩ mem Q _ =>
    ∃ (ws : List (BitVec 32)) (R : Nat → Nat → Prop) (F : Mem 64 → Prop),
      (array (t := i32) parent ws ⋆ F) mem ∧
      EquivRel R ∧
      n.toNat ≤ ws.length ∧ ws.length < 2 ^ 60 ∧ x.toNat < n.toNat ∧
      SoundUFRel R n.toNat ws ∧
      ∀ (r : BitVec 64) (ws' : List (BitVec 32)) (mem' : Mem 64),
        ws'.length = ws.length →
        (∀ i, n.toNat ≤ i → ws'.getD i 0#32 = ws.getD i 0#32) →
        r.toNat < n.toNat →
        R x.toNat r.toNat →
        SoundUFRel R n.toNat ws' →
        (array (t := i32) parent ws' ⋆ F) mem' →
        Q (r, ()) mem'

def mergeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨work, n, u, v, wlTail, ⟨⟩⟩ mem Q _ =>
    ∃ (ws : List (BitVec 32)) (R : Nat → Nat → Prop) (F : Mem 64 → Prop),
      (array (t := i32) work ws ⋆ F) mem ∧
      EquivRel R ∧
      1 ≤ n.toNat ∧ n.toNat < 2 ^ 32 ∧ 4 * n.toNat ≤ ws.length ∧ ws.length < 2 ^ 60 ∧
      u.toNat < n.toNat ∧ v.toNat < n.toNat ∧ wlTail.toNat ≤ n.toNat ∧
      R u.toNat v.toNat ∧
      SoundUFRel R n.toNat ws ∧
      ∀ (wlTail' : BitVec 64) (ws' : List (BitVec 32)) (mem' : Mem 64),
        ws'.length = ws.length →
        wlTail'.toNat ≤ n.toNat →
        SoundUFRel R n.toNat ws' →
        (array (t := i32) work ws' ⋆ F) mem' →
        Q (wlTail', ()) mem'

def sigUnlinkSpec : Spec [i64, i64, i64, i64] [] :=
  fun ⟨work, n, cap, u, ⟨⟩⟩ mem Q _ =>
    ∃ (ws : List (BitVec 32)) (F : Mem 64 → Prop),
      (array (t := i32) work ws ⋆ F) mem ∧
      1 ≤ n.toNat ∧ 1 ≤ cap.toNat ∧
      10 * n.toNat + cap.toNat ≤ ws.length ∧ ws.length < 2 ^ 60 ∧
      u.toNat < n.toNat ∧
      ∀ (ws' : List (BitVec 32)) (mem' : Mem 64),
        ws'.length = ws.length →
        (∀ i < n.toNat, ws'.getD i 0#32 = ws.getD i 0#32) →
        (array (t := i32) work ws' ⋆ F) mem' →
        Q () mem'

def sigProbeSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, work, n, mask, u, wlTail, ⟨⟩⟩ mem Q _ =>
    ∃ (ps ws : List (BitVec 32)) (R : Nat → Nat → Prop) (F : Mem 64 → Prop),
      (array (t := i32) prob ps ⋆ array (t := i32) work ws ⋆ F) mem ∧
      EquivRel R ∧ CongrRel ps n.toNat R ∧
      6 + 4 * n.toNat ≤ ps.length ∧ ps.length < 2 ^ 60 ∧
      1 ≤ n.toNat ∧ n.toNat < 2 ^ 32 ∧
      10 * n.toNat + mask.toNat + 1 ≤ ws.length ∧ ws.length < 2 ^ 60 ∧
      u.toNat < n.toNat ∧ wlTail.toNat ≤ n.toNat ∧
      SoundUFRel R n.toNat ws ∧
      ∀ (wlTail' : BitVec 64) (ws' : List (BitVec 32)) (mem' : Mem 64),
        ws'.length = ws.length →
        wlTail'.toNat ≤ n.toNat →
        SoundUFRel R n.toNat ws' →
        (array (t := i32) prob ps ⋆ array (t := i32) work ws' ⋆ F) mem' →
        Q (wlTail', ()) mem'

def drainWlSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, work, n, mask, wlTail, ⟨⟩⟩ mem Q _ =>
    ∃ (ps ws : List (BitVec 32)) (R : Nat → Nat → Prop) (F : Mem 64 → Prop),
      (array (t := i32) prob ps ⋆ array (t := i32) work ws ⋆ F) mem ∧
      EquivRel R ∧ CongrRel ps n.toNat R ∧
      6 + 4 * n.toNat ≤ ps.length ∧ ps.length < 2 ^ 60 ∧
      1 ≤ n.toNat ∧ n.toNat < 2 ^ 32 ∧
      10 * n.toNat + mask.toNat + 1 ≤ ws.length ∧ ws.length < 2 ^ 60 ∧
      wlTail.toNat ≤ n.toNat ∧
      SoundUFRel R n.toNat ws ∧
      ∀ (wlTail' : BitVec 64) (ws' : List (BitVec 32)) (mem' : Mem 64),
        ws'.length = ws.length →
        SoundUFRel R n.toNat ws' →
        (array (t := i32) prob ps ⋆ array (t := i32) work ws' ⋆ F) mem' →
        Q (wlTail', ()) mem'

def checkNodesSpec : Spec [i64, i64] [i64] :=
  fun ⟨prob, n, ⟨⟩⟩ mem Q _ =>
    ∃ (ps : List (BitVec 32)) (F : Mem 64 → Prop),
      (array (t := i32) prob ps ⋆ F) mem ∧
      6 + 4 * n.toNat ≤ ps.length ∧ ps.length < 2 ^ 60 ∧
      1 ≤ n.toNat ∧ n.toNat < 2 ^ 32 ∧
      ∀ (r : BitVec 64) (mem' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (array (t := i32) prob ps ⋆ F) mem' →
        (r = 1#64 → ValidNodes ps n.toNat) →
        Q (r, ()) mem'

def checkPairsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨prob, n, off, count, ⟨⟩⟩ mem Q _ =>
    ∃ (ps : List (BitVec 32)) (F : Mem 64 → Prop),
      (array (t := i32) prob ps ⋆ F) mem ∧
      off.toNat + 2 * count.toNat ≤ ps.length ∧ ps.length < 2 ^ 60 ∧
      1 ≤ n.toNat ∧ n.toNat < 2 ^ 32 ∧ count.toNat < 2 ^ 29 ∧
      ∀ (r : BitVec 64) (mem' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (array (t := i32) prob ps ⋆ F) mem' →
        (r = 1#64 → ∀ k < count.toNat,
          (ps.getD (off.toNat + 2 * k) 0#32).toNat < n.toNat ∧
          (ps.getD (off.toNat + 2 * k + 1) 0#32).toNat < n.toNat) →
        Q (r, ()) mem'

def runClosureSpec : Spec [i64, i64, i64, i64] [] :=
  fun ⟨prob, work, n, mask, ⟨⟩⟩ mem Q _ =>
    ∃ (ps ws : List (BitVec 32)) (R : Nat → Nat → Prop) (F : Mem 64 → Prop),
      (array (t := i32) prob ps ⋆ array (t := i32) work ws ⋆ F) mem ∧
      EquivRel R ∧ CongrRel ps n.toNat R ∧
      6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat ≤ ps.length ∧ ps.length < 2 ^ 60 ∧
      1 ≤ n.toNat ∧ n.toNat < 2 ^ 27 ∧ (ps.getD 2 0#32).toNat < 2 ^ 29 ∧
      10 * n.toNat + mask.toNat + 1 ≤ ws.length ∧ ws.length < 2 ^ 60 ∧ mask.toNat < 2 ^ 60 ∧
      (∀ k < (ps.getD 2 0#32).toNat,
        (ps.getD (6 + 4 * n.toNat + 2 * k) 0#32).toNat < n.toNat ∧
        (ps.getD (6 + 4 * n.toNat + 2 * k + 1) 0#32).toNat < n.toNat ∧
        R (ps.getD (6 + 4 * n.toNat + 2 * k) 0#32).toNat
          (ps.getD (6 + 4 * n.toNat + 2 * k + 1) 0#32).toNat) ∧
      ∀ (ws' : List (BitVec 32)) (mem' : Mem 64),
        ws'.length = ws.length →
        SoundUFRel R n.toNat ws' →
        (array (t := i32) prob ps ⋆ array (t := i32) work ws' ⋆ F) mem' →
        Q () mem'

def checkQueriesSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨prob, work, n, ⟨⟩⟩ mem Q _ =>
    ∃ (ps ws : List (BitVec 32)) (R : Nat → Nat → Prop) (F : Mem 64 → Prop),
      (array (t := i32) prob ps ⋆ array (t := i32) work ws ⋆ F) mem ∧
      EquivRel R ∧
      6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * (ps.getD 3 0#32).toNat ≤ ps.length ∧
      ps.length < 2 ^ 60 ∧ 1 ≤ n.toNat ∧ n.toNat < 2 ^ 32 ∧
      n.toNat ≤ ws.length ∧ ws.length < 2 ^ 60 ∧
      ((ps.getD 3 0#32).toNat = 0 →
        (ps.getD 4 0#32).toNat < n.toNat ∧ (ps.getD 5 0#32).toNat < n.toNat) ∧
      (∀ j < (ps.getD 3 0#32).toNat,
        (ps.getD (6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j) 0#32).toNat < n.toNat ∧
        (ps.getD (6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j + 1) 0#32).toNat <
          n.toNat) ∧
      SoundUFRel R n.toNat ws ∧
      ∀ (r : BitVec 64) (ws' : List (BitVec 32)) (mem' : Mem 64),
        ws'.length = ws.length →
        (r = 0#64 ∨ r = 1#64) →
        SoundUFRel R n.toNat ws' →
        (array (t := i32) prob ps ⋆ array (t := i32) work ws' ⋆ F) mem' →
        (r = 1#64 →
          ((ps.getD 3 0#32).toNat = 0 ∧
            R (ps.getD 4 0#32).toNat (ps.getD 5 0#32).toNat) ∨
          (0 < (ps.getD 3 0#32).toNat ∧
            ∃ j < (ps.getD 3 0#32).toNat,
              R (ps.getD (6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j) 0#32).toNat
                (ps.getD (6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j + 1)
                  0#32).toNat)) →
        Q (r, ()) mem'

def solveWordsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨prob, pwords, work, wwords, ⟨⟩⟩ mem Q _ =>
    ∃ (ps ws : List (BitVec 32)) (F : Mem 64 → Prop),
      (array (t := i32) prob ps ⋆ array (t := i32) work ws ⋆ F) mem ∧
      pwords.toNat = ps.length ∧ wwords.toNat = ws.length ∧
      ps.length < 2 ^ 60 ∧ ws.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64) (ws' : List (BitVec 32)) (mem' : Mem 64),
        ws'.length = ws.length →
        (r = 0#64 ∨ r = 1#64) →
        (array (t := i32) prob ps ⋆ array (t := i32) work ws' ⋆ F) mem' →
        (r = 1#64 → CcCheckValid ps) →
        Q (r, ()) mem'

def solveBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, plen, cert, clen, work, wlen, ⟨⟩⟩ mem Q _ =>
    ∃ (pb cb wb : List UInt8) (F : Mem 64 → Prop),
      (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb ⋆ F) mem ∧
      plen.toNat = pb.length ∧ clen.toNat = cb.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ cb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64) (wb' : List UInt8) (mem' : Mem 64),
        wb'.length = wb.length →
        (r = 0#64 ∨ r = 1#64) →
        (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb' ⋆ F) mem' →
        (r = 1#64 → ∃ ps : List (BitVec 32), bytesOf (t := i32) ps = pb ∧ CcCheckValid ps) →
        Q (r, ()) mem'

end

end LeanQbe.T.Examples.GrindCheckers.CC
