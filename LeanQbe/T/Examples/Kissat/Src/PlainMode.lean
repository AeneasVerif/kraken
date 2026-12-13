/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Kissat.Src.Header
public import LeanQbe.T.Examples.Kissat.Src.Config
public import LeanQbe.T.Examples.Kissat.Src.Internal
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Examples.Kissat.Src.Reduce
public import LeanQbe.T.Examples.Kissat.Src.Learn
public import LeanQbe.T.Examples.Kissat.Src.Analyze
public import LeanQbe.T.Examples.Kissat.Src.Search
public import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.Src.HeaderElab
meta import LeanQbe.T.Module
meta import LeanQbe.T.Examples.Kissat.Src.Header
meta import LeanQbe.T.Examples.Kissat.Src.Config
meta import LeanQbe.T.Examples.Kissat.Src.Internal
meta import LeanQbe.T.Examples.Kissat.Src.Deduce
meta import LeanQbe.T.Examples.Kissat.Src.Reduce
meta import LeanQbe.T.Examples.Kissat.Src.Learn
meta import LeanQbe.T.Examples.Kissat.Src.Analyze
meta import LeanQbe.T.Examples.Kissat.Src.Search
meta import LeanQbe.T.Examples.Kissat.Src.Full

/-!
# Kissat 4.0.4 `--plain` (`cfgIdPlain`) C0 Wiring & Configured Solver Module (`Src/PlainMode.lean`)

Wires `Src.Config` (`kissat_set_configuration`, `kissat_config_plain`, `kissat_config_flag`,
`cfgIdPlain = 1#64`) end-to-end across all `13` options of upstream Kissat 4.0.4
`src/config.c:set_plain_options` without mutating `Src.Full.kissatModule` (`418` functions):
1. `tumble = 0`: `kissat_plain_calc_extend_cap` sets `extend_cap = 0`, disabling tumble remapping.
2. `bumpreasons = 0`: `kissat_plain_delaying` skips reason-side literal bumping.
3. `compact = 0`: `kissat_plain_no_compact` disables arena variable compaction during reduction.
4. `eagersubsume = 0`: `kissat_plain_no_eager_subsume` skips eager learned-clause subsumption.
5. `otfs = 0`: `kissat_plain_no_bin_otfs` / `kissat_plain_no_large_otfs` disable OTFS.
6. `jumpreasons = 0`: `kissat_plain_classify` clears `bigbig` bit `1` of `watermarks[4]`.
7. `stable = 2`: `kissat_plain_switch_mode` enters stable VSIDS+Luby mode and locks `mode_tick_lim`.
8. `restartreusetrail = 0`: `kissat_plain_restart` backtracks to decision level `0` on restart.
9. `reorder = 0`: `kissat_plain_reorder` skips queue reordering.
10. `rephase = 0`: `kissat_plain_rephase` + `rephase_limit = ~0ULL` skip phase resetting.
11. `simplify = 0`: `kissat_plain_simplify` + `probe_limit = elim_limit = ~0ULL` skip inprocessing.
12. `chrono = 0`: `kissat_plain_preprocess` sets `chrono_levels = ~0ULL` for non-chrono backjumping.
13. `preprocess = 0`: `kissat_plain_preprocess` applies `kissat_set_configuration(h, CFG_ID_PLAIN)`
    and runs root propagation only, skipping initial preprocessing rounds.

Exports `kissatCfgFns` (`462` functions = `Full.kissatFns ++ Config.fns ++ PlainMode.fns`) and
closed `kissatCfgModule` (`0` externs, `0` exits) exposing `kissat_solve_bytes`,
`kissat_solve_bytes_plain`, and `kissat_solve_bytes_cfg`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.PlainMode

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

/-- Pure structural byte-list equality avoiding `Quot.sound` in kernel `Wf` footprints. -/
def u8ListBeq : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x.toNat y.toNat && u8ListBeq xs ys
  | _, _ => false

/-- Pure structural symbol equality avoiding `Quot.sound` in kernel `Wf` footprints. -/
def symEq (a b : Sym) : Bool :=
  u8ListBeq a.toByteArray.data.toList b.toByteArray.data.toList

mutual
/-- Rename direct/table call targets via `ren` in a PHOAS `Expr`. -/
def renameCallExpr (ren : Sym → Sym) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Expr V L rs → Expr V L rs
  | .let_ op k => .let_ op fun v => renameCallExpr ren (k v)
  | .roAddr s k => .roAddr s fun v => renameCallExpr ren (k v)
  | .fnAddr s k => .fnAddr s fun v => renameCallExpr ren (k v)
  | .load t a k => .load t a fun v => renameCallExpr ren (k v)
  | .store v a k => .store v a (renameCallExpr ren k)
  | .call f args k h => .call (ren f) args (fun v => renameCallExpr ren (k v)) h
  | .callTable tbl idx args k =>
      .callTable { tbl with targets := tbl.targets.map ren } idx args
        fun v => renameCallExpr ren (k v)
  | .callInd fn args k => .callInd fn args fun v => renameCallExpr ren (k v)
  | .stackalloc sz al body k =>
      .stackalloc sz al (fun p d => renameCallExpr ren (body p d))
        (fun v => renameCallExpr ren (k v))
  | .jnz c t e => .jnz c (renameCallExpr ren t) (renameCallExpr ren e)
  | .jump j args => .jump j args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group bodies k =>
      .group (fun js => renameCallBlocks ren (bodies js))
        (fun js => renameCallExpr ren (k js))

/-- Rename direct/table call targets via `ren` across PHOAS `Blocks`. -/
def renameCallBlocks (ren : Sym → Sym) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {sig : List (List Ty)} → Blocks V L rs sig → Blocks V L rs sig
  | _, .nil => .nil
  | _, .cons b bs => .cons (fun xs => renameCallExpr ren (b xs)) (renameCallBlocks ren bs)
end

/-- Rename direct/table call targets via `ren` in a closed PHOAS `Func`. -/
def renameFuncCalls (ren : Sym → Sym) {as rs : List Ty} (f : Func as rs) : Func as rs :=
  fun V L xs => renameCallExpr ren (f V L xs)

/-- Call-redirection map wiring the 13 `--plain` option overrides into the CDCL pipeline. -/
def plainRen : Sym → Sym
  | "kissat_calc_extend_cap" => "kissat_plain_calc_extend_cap"
  | "kissat_init_state_impl" => "kissat_plain_init_state_impl"
  | "kissat_init_state" => "kissat_plain_init_state"
  | "kissat_init_workspace" => "kissat_plain_init_workspace"
  | "kissat_delaying" => "kissat_plain_delaying"
  | "kissat_compacting" => "kissat_plain_no_compact"
  | "kissat_eagerly_subsume_last_learned" => "kissat_plain_no_eager_subsume"
  | "kissat_binary_on_the_fly_strengthen" => "kissat_plain_no_bin_otfs"
  | "kissat_large_on_the_fly_strengthen" => "kissat_plain_no_large_otfs"
  | "kissat_classify" => "kissat_plain_classify"
  | "kissat_switch_search_mode" => "kissat_plain_switch_mode"
  | "kissat_restart" => "kissat_plain_restart"
  | "kissat_reorder" => "kissat_plain_reorder"
  | "kissat_rephase" => "kissat_plain_rephase"
  | "kissat_simplify" => "kissat_plain_simplify"
  | "kissat_deduce_first_uip_clause" => "kissat_plain_deduce_uip"
  | "kissat_reduce" => "kissat_plain_reduce"
  | "kissat_learn_clause" => "kissat_plain_learn_clause"
  | "kissat_analyze_reason_side_literals" => "kissat_plain_analyze_reasons"
  | "kissat_analyze_failed_literal" => "kissat_plain_analyze_failed"
  | "kissat_analyze_core" => "kissat_plain_analyze_core"
  | "kissat_analyze" => "kissat_plain_analyze"
  | "kissat_preprocess" => "kissat_plain_preprocess"
  | "kissat_search" => "kissat_plain_search"
  | "kissat_solve_bytes_seeded" => "kissat_plain_solve_bytes_seeded"
  | s => s

kissat_c0! (postlude := false) plainOwn "
#include \"kissat_internal.h\"

#define CFG_PREPROCESS  (1ULL << 6)
#define CFG_STABLE_ONLY (1ULL << 12)
#define CFG_ID_DEFAULT  0ULL
#define CFG_ID_PLAIN    1ULL

extern u64 kissat_get_watermark4(FullHdr *h);
extern void kissat_set_watermark4(FullHdr *h, u64 v);
extern void kissat_backtrack(FullHdr *h, u64 target_lvl);
extern void kissat_classify(FullHdr *h);
extern void kissat_switch_search_mode(FullHdr *h);
extern u64 kissat_search_propagate(FullHdr *h);
extern bool kissat_set_configuration(FullHdr *h, u64 cfg_id);
extern bool kissat_config_flag(FullHdr *h, u64 mask);
extern u64 kissat_solve_bytes(u64 cnf_ptr, u64 cnf_len, u64 work_ptr, u64 work_cap, u64 fuel);
extern u64 kissat_solve_bytes_plain(u64 cnf_ptr, u64 cnf_len, u64 work_ptr, u64 work_cap, u64 fuel);

u64 kissat_plain_calc_extend_cap(u64 rem) {
  (void)rem;
  return 0ULL;
}

bool kissat_plain_delaying(FullHdr *h, u64 id) {
  (void)h;
  (void)id;
  return true;
}

bool kissat_plain_no_compact(FullHdr *h) {
  (void)h;
  return false;
}

void kissat_plain_no_eager_subsume(FullHdr *h, u64 new_ref) {
  (void)h;
  (void)new_ref;
}

bool kissat_plain_no_bin_otfs(FullHdr *h, u32 cref, u32 uip) {
  (void)h;
  (void)cref;
  (void)uip;
  return false;
}

bool kissat_plain_no_large_otfs(FullHdr *h, u32 cref, u32 uip) {
  (void)h;
  (void)cref;
  (void)uip;
  return false;
}

void kissat_plain_classify(FullHdr *h) {
  kissat_classify(h);
  kissat_set_watermark4(h, kissat_get_watermark4(h) & (~2ULL));
}

void kissat_plain_switch_mode(FullHdr *h) {
  if (h->stable != 0ULL) { return; }
  kissat_switch_search_mode(h);
  h->switched = 0ULL;
  h->mode_count = 0ULL;
  h->mode_tick_lim = 0xFFFFFFFFFFFFFFFFULL;
}

void kissat_plain_restart(FullHdr *h) {
  h->restarts = h->restarts + 1ULL;
  kissat_backtrack(h, 0ULL);
}

u64 kissat_plain_reorder(FullHdr *h, u64 budget) {
  (void)h;
  (void)budget;
  return 1ULL;
}

void kissat_plain_rephase(FullHdr *h) {
  (void)h;
}

u64 kissat_plain_simplify(FullHdr *h, bool do_probe, bool do_elim) {
  (void)do_elim;
  if (do_probe && h->cur_level > 0ULL) {
    kissat_backtrack(h, 0ULL);
  }
  return 1ULL;
}

u64 kissat_plain_preprocess(FullHdr *h) {
  if (!kissat_set_configuration(h, CFG_ID_PLAIN)) { return 0ULL; }
  if (!kissat_config_flag(h, CFG_STABLE_ONLY) || kissat_config_flag(h, CFG_PREPROCESS)) {
    return 0ULL;
  }
  if (h->oom != 0ULL || h->fuel == 0ULL) { return 0ULL; }
  h->chrono_levels = 0xFFFFFFFFFFFFFFFFULL;
  h->mode_confl_lim = 0ULL;
  h->rephase_limit = 0xFFFFFFFFFFFFFFFFULL;
  h->probe_limit = 0xFFFFFFFFFFFFFFFFULL;
  h->elim_limit = 0xFFFFFFFFFFFFFFFFULL;
  if (h->inconsistent != 0ULL) { return 20ULL; }
  if (kissat_search_propagate(h) == 1ULL) { return 20ULL; }
  if (h->oom != 0ULL || h->fuel == 0ULL) { return 0ULL; }
  if (h->unassigned == 0ULL) { return 10ULL; }
  return 1ULL;
}

u64 kissat_solve_bytes_cfg(u64 cnf_ptr, u64 cnf_len, u64 work_ptr,
                           u64 work_cap, u64 fuel, u64 cfg_id) {
  if (cfg_id == CFG_ID_DEFAULT) {
    return kissat_solve_bytes(cnf_ptr, cnf_len, work_ptr, work_cap, fuel);
  }
  if (cfg_id == CFG_ID_PLAIN) {
    return kissat_solve_bytes_plain(cnf_ptr, cnf_len, work_ptr, work_cap, fuel);
  }
  return 0ULL;
}
"

def kissat_plain_init_state_impl_body : Func [i64, i64, i64, i64, i64] [.bool] :=
  renameFuncCalls plainRen Internal.kissat_init_state_impl_body

def kissat_plain_init_state_impl : Fn :=
  ⟨"kissat_plain_init_state_impl", [i64, i64, i64, i64, i64], [.bool],
    kissat_plain_init_state_impl_body⟩

def kissat_plain_init_state_body : Func [i64, i64, i64, i64, i64] [.bool] :=
  renameFuncCalls plainRen Internal.kissat_init_state_body

def kissat_plain_init_state : Fn :=
  ⟨"kissat_plain_init_state", [i64, i64, i64, i64, i64], [.bool], kissat_plain_init_state_body⟩

def kissat_plain_init_workspace_body : Func [i64, i64, i64, i64, i64] [i64] :=
  renameFuncCalls plainRen Internal.kissat_init_workspace_body

def kissat_plain_init_workspace : Fn :=
  ⟨"kissat_plain_init_workspace", [i64, i64, i64, i64, i64], [i64],
    kissat_plain_init_workspace_body⟩

def kissat_plain_deduce_uip_body : Func [i64] [i64] :=
  renameFuncCalls plainRen Deduce.kissat_deduce_first_uip_clause_body

def kissat_plain_deduce_uip : Fn :=
  ⟨"kissat_plain_deduce_uip", [i64], [i64], kissat_plain_deduce_uip_body⟩

def kissat_plain_reduce_body : Func [i64, .bool] [i64] :=
  renameFuncCalls plainRen Reduce.kissat_reduce_body

def kissat_plain_reduce : Fn :=
  ⟨"kissat_plain_reduce", [i64, .bool], [i64], kissat_plain_reduce_body⟩

def kissat_plain_learn_clause_body : Func [i64, i64] [i64] :=
  renameFuncCalls plainRen Learn.kissat_learn_clause_body

def kissat_plain_learn_clause : Fn :=
  ⟨"kissat_plain_learn_clause", [i64, i64], [i64], kissat_plain_learn_clause_body⟩

def kissat_plain_analyze_reasons_body : Func [i64] [] :=
  renameFuncCalls plainRen Analyze.kissat_analyze_reason_side_literals_body

def kissat_plain_analyze_reasons : Fn :=
  ⟨"kissat_plain_analyze_reasons", [i64], [], kissat_plain_analyze_reasons_body⟩

def kissat_plain_analyze_failed_body : Func [i64] [i64] :=
  renameFuncCalls plainRen Analyze.kissat_analyze_failed_literal_body

def kissat_plain_analyze_failed : Fn :=
  ⟨"kissat_plain_analyze_failed", [i64], [i64], kissat_plain_analyze_failed_body⟩

def kissat_plain_analyze_core_body : Func [i64] [i64] :=
  renameFuncCalls plainRen Analyze.kissat_analyze_core_body

def kissat_plain_analyze_core : Fn :=
  ⟨"kissat_plain_analyze_core", [i64], [i64], kissat_plain_analyze_core_body⟩

def kissat_plain_analyze_body : Func [i64] [i64] :=
  renameFuncCalls plainRen Analyze.kissat_analyze_body

def kissat_plain_analyze : Fn :=
  ⟨"kissat_plain_analyze", [i64], [i64], kissat_plain_analyze_body⟩

def kissat_plain_search_body : Func [i64] [i64] :=
  renameFuncCalls plainRen Search.kissat_search_body

def kissat_plain_search : Fn :=
  ⟨"kissat_plain_search", [i64], [i64], kissat_plain_search_body⟩

def kissat_plain_solve_bytes_seeded_body : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  renameFuncCalls plainRen Search.kissat_solve_bytes_seeded_body

def kissat_plain_solve_bytes_seeded : Fn :=
  ⟨"kissat_plain_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64],
    kissat_plain_solve_bytes_seeded_body⟩

def kissat_solve_bytes_plain_body : Func [i64, i64, i64, i64, i64] [i64] :=
  renameFuncCalls plainRen Search.kissat_solve_bytes_body

def kissat_solve_bytes_plain : Fn :=
  ⟨"kissat_solve_bytes_plain", [i64, i64, i64, i64, i64], [i64], kissat_solve_bytes_plain_body⟩

/-- Topological `27`-function `--plain` & preset-dispatch extension segment. -/
def fns : List Fn :=
  [ kissat_plain_calc_extend_cap
  , kissat_plain_init_state_impl
  , kissat_plain_init_state
  , kissat_plain_init_workspace
  , kissat_plain_delaying
  , kissat_plain_no_compact
  , kissat_plain_no_eager_subsume
  , kissat_plain_no_bin_otfs
  , kissat_plain_no_large_otfs
  , kissat_plain_classify
  , kissat_plain_switch_mode
  , kissat_plain_restart
  , kissat_plain_reorder
  , kissat_plain_rephase
  , kissat_plain_simplify
  , kissat_plain_deduce_uip
  , kissat_plain_reduce
  , kissat_plain_learn_clause
  , kissat_plain_analyze_reasons
  , kissat_plain_analyze_failed
  , kissat_plain_analyze_core
  , kissat_plain_analyze
  , kissat_plain_preprocess
  , kissat_plain_search
  , kissat_plain_solve_bytes_seeded
  , kissat_solve_bytes_plain
  , kissat_solve_bytes_cfg
  ]

/-- Combined `462`-function Kissat 4.0.4 default + `Config` + `--plain` function list. -/
def kissatCfgFns : List Fn :=
  Full.kissatFns ++ Config.fns ++ fns

/-- Closed `462`-function Kissat 4.0.4 `Module` with both `kissat_solve_bytes` and
`kissat_solve_bytes_plain` / `kissat_solve_bytes_cfg` (`0` externs, `0` exits). -/
def kissatCfgModule : LeanQbe.T.Module :=
  { fns := kissatCfgFns, externs := [], exits := [] }

end

#guard fns.length == 27
#guard kissatCfgModule.fns.length == 462
#guard (kissatCfgModule.fns.map Fn.name).eraseDups.length == 462
#guard kissatCfgModule.checkAcyclic == true
#guard kissatCfgModule.externs.isEmpty && kissatCfgModule.exits.isEmpty

public section

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

theorem fns_wf : ∀ f ∈ fns, f.Wf := by
  repeat (apply fns_wf_cons (by kissat_wf_reify))
  exact fns_wf_nil

theorem kissatCfgModule_fns : kissatCfgModule.fns = kissatCfgFns := rfl

theorem kissatCfgModule_noExterns : kissatCfgModule.externs = [] := rfl

theorem kissatCfgModule_noExit : kissatCfgModule.exits = [] := rfl

theorem kissatCfgModule_wf : ∀ f ∈ kissatCfgModule.fns, f.Wf :=
  append_wf (append_wf Full.kissatModule_wf Config.fns_wf) fns_wf

end

end LeanQbe.T.Examples.Kissat.Src.PlainMode
