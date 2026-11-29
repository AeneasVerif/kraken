/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
meta import Lean.Elab.Command
meta import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena

/-!
# Kissat Legacy `FullMem` ↔ Small-Footprint `FullHdr` Bridge (`Proof.Spec.LegacyBridge`)

Shared Wave 2/3 strangler infrastructure bridging monolithic `FullMem c s` to FrameCalc-native
`Eq ((toFullHdr c s).At c.hdr)` and individual typed `ArrayField` atoms:
1. `toFullHdr`, `fullHdr_bytes_sep`, `FullArrs`, `fullMem_eq_hdr`, `cfgEq_toFullHdr`, `cfgEq_check`.
2. `FullState.withHdr` (keep-trick for Nat fields, zero `< 2^64` bounds on untouched fields),
   `toFullHdr_withHdr`, `withHdr_toFullHdr`, `withHdr_get`, `FullArrs_withHdr`, `withHdr_set`,
   and projection `@[simp]` lemmas.
3. Generic-`k` array carving (`ArrayField.all`, `arrAt`, `sepL`, `sepL_with`, `hole`, `carve`,
   `hole_set`, `hole_withHdr`, `hole_congr`) supporting arbitrary `Nodup` subsets of the `41`
   `ArrayField`s (`k = 0..41`).
4. Ergonomic `legacy_open` / `legacy_close` macros and `LengthsOk` preservation helpers.
5. `LeanQbe.T.Env.Sat.of_le_rows` and `SegCert.of_le_deps` for lifting `deps` tables across
   row flips.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proof.Spec

/-! ## 1. Header View (`toFullHdr`) & `FullMem` Unpacking -/

/-- Construct a `KissatDimacs` record view from legacy 64-bit word fields. -/
@[expose] public def toKissatDimacs (mv nc cur val : BitVec 64) : KissatDimacs :=
  { mv := mv, nc := nc, cur := cur, val := val }

/-- Construct the `144`-field structural `FullHdr` record view matching `FullMem c s`. -/
@[expose] public def toFullHdr (c : FullCfg) (s : FullState) : FullHdr :=
  { d := toKissatDimacs (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s.core.d_cur s.core.d_val
    arena_cap := BitVec.ofNat 64 c.arena_cap, wcap := BitVec.ofNat 64 c.wcap
    arena_len := BitVec.ofNat 64 s.core.arena_len, wlen := BitVec.ofNat 64 s.core.wlen
    values := c.pVals, mark := c.pMark, level := c.pLevel, reason := c.pReason
    trail := c.pTrail, watch_vec := c.pWvec, arena := c.pArena, watch_stk := c.pWstk
    delayed := c.pDelayed, tmp_lits := c.pTmp
    trail_end := BitVec.ofNat 64 s.core.trail_end
    propagated := BitVec.ofNat 64 s.core.propagated
    cur_level := BitVec.ofNat 64 s.core.cur_level
    fuel := s.core.fuel, confl_ref := s.core.confl_ref
    tmp_cnt := BitVec.ofNat 64 s.core.tmp_cnt, tmp_len := BitVec.ofNat 64 s.core.tmp_len
    heap := c.pHeap, pos := c.pPos, score := c.pScore, phases := c.pPhases
    min_stk := c.pMinStk, min_clr := c.pMinClr
    heap_len := BitVec.ofNat 64 s.scratch.heap_len, scinc := s.scratch.scinc
    min_depth := BitVec.ofNat 64 c.minDepth
    min_clr_len := BitVec.ofNat 64 s.core.min_clr_len, min_clr_full := s.core.min_clr_full
    rel_period := s.scratch.rel_period, rel_limit := s.scratch.rel_limit
    rel_wait := s.scratch.rel_wait, rel_u := s.scratch.rel_u, rel_v := s.scratch.rel_v
    rel_trigger := s.scratch.rel_trigger, conflicts := s.scratch.conflicts
    learned_lits := s.scratch.learned_lits, min_removed := s.scratch.min_removed
    trail_pos := c.pTrailPos, q_prev := c.pQPrev, q_next := c.pQNext, q_stamp := c.pQStamp
    phases_target := c.pPhasesTarget, phases_best := c.pPhasesBest
    wsort := c.pWsort, shrink_stk := c.pShrinkStk, red_refs := c.pRedRefs
    glue_used := c.pGlueUsed
    red_cap := BitVec.ofNat 64 c.red_cap, delayed_cap := BitVec.ofNat 64 c.delayed_cap
    delayed_len := BitVec.ofNat 64 s.scratch.delayed_len
    wusable := s.core.wusable, arena_garbage := s.core.arena_garbage
    first_reducible := s.core.first_reducible, num_irred := s.core.num_irred
    num_redundant := s.core.num_redundant, num_binary := s.core.num_binary
    unflushed := s.core.unflushed, probing := s.core.probing
    confl_type := s.core.confl_type, confl_lit0 := s.core.confl_lit0
    confl_lit1 := s.core.confl_lit1
    stable := s.scratch.stable, switched := s.scratch.switched
    mode_count := s.scratch.mode_count, mode_confl_lim := s.scratch.mode_confl_lim
    mode_tick_lim := s.scratch.mode_tick_lim, mode_saved_ticks := s.scratch.mode_saved_ticks
    search_ticks := s.scratch.search_ticks
    q_first := s.scratch.q_first, q_last := s.scratch.q_last
    q_search_idx := s.scratch.q_search_idx, q_search_stamp := s.scratch.q_search_stamp
    q_cur_stamp := s.scratch.q_cur_stamp, target_assigned := s.scratch.target_assigned
    best_assigned := s.scratch.best_assigned, rephase_limit := s.scratch.rephase_limit
    rephased := s.scratch.rephased, reduce_limit := s.scratch.reduce_limit
    reductions := s.scratch.reductions, tier1 := s.scratch.tier1, tier2 := s.scratch.tier2
    restarts := s.scratch.restarts, restart_limit := s.scratch.restart_limit
    ema_fast_biased := s.scratch.ema_fast_biased, ema_fast_exp := s.scratch.ema_fast_exp
    ema_slow_biased := s.scratch.ema_slow_biased, ema_slow_exp := s.scratch.ema_slow_exp
    oom := s.core.oom
    max_vars := BitVec.ofNat 64 c.max_vars, cur_vars := BitVec.ofNat 64 s.core.cur_vars
    bva_cap := BitVec.ofNat 64 c.bva_cap, unassigned := s.core.unassigned
    flags := c.pFlags, lit_mark := c.pLitMark, repr := c.pRepr, sim_sig := c.pSimSig
    frame_trail := c.pFrameTrail, frame_dec := c.pFrameDec
    work_stk1 := c.pWorkStk1, work_stk2 := c.pWorkStk2
    tarjan_mark := c.pTarjanMark, tarjan_reach := c.pTarjanReach
    walk_vals := c.pWalkVals, walk_best := c.pWalkBest, extend_stk := c.pExtendStk
    extend_cap := BitVec.ofNat 64 c.extend_cap
    extend_len := BitVec.ofNat 64 s.scratch.extend_len
    scratch_buf := c.pScratchBuf, scratch_cap := BitVec.ofNat 64 c.scratch_cap
    last_learned := c.pLastLearned
    rng_state := s.scratch.rng_state, chrono_levels := s.scratch.chrono_levels
    otfs_cnt := s.scratch.otfs_cnt, eager_sub_cnt := s.scratch.eager_sub_cnt
    probe_limit := s.scratch.probe_limit, probings := s.scratch.probings
    elim_limit := s.scratch.elim_limit, eliminations := s.scratch.eliminations
    elim_bound := s.scratch.elim_bound, dense_mode := s.core.dense_mode
    inconsistent := s.core.inconsistent, iterating := s.scratch.iterating
    hbr_cnt := s.scratch.hbr_cnt, trans_cnt := s.scratch.trans_cnt
    viv_cnt := s.scratch.viv_cnt, subst_cnt := s.scratch.subst_cnt
    cong_cnt := s.scratch.cong_cnt, sweep_cnt := s.scratch.sweep_cnt
    bve_cnt := s.scratch.bve_cnt, bce_cnt := s.scratch.bce_cnt
    bva_cnt := s.scratch.bva_cnt, walk_cnt_stat := s.scratch.walk_cnt_stat
    fwd_sub_cnt := s.scratch.fwd_sub_cnt, fwd_str_cnt := s.scratch.fwd_str_cnt
    ant_sz := s.scratch.ant_sz, res_sz := s.scratch.res_sz }

private theorem array_i64_eq_bytes (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) :
    array64 a xs = bytes a (bytesOf (t := i64) xs) := by
  have hfit' : i64.bytes * xs.length ≤ 2 ^ 64 := by change 8 * xs.length ≤ 2 ^ 64; exact hfit
  rw [array64_eq_array]
  funext m; apply propext; constructor
  · intro hm; exact (array_eq_bytesOf (t := i64) a xs hfit' hm).symm
  · intro hm
    change (bytesOf (t := i64) xs).At a = m at hm
    rw [← hm]
    exact array_bytes (t := i64) a xs hfit'

private theorem dimacsState_bytesOf (mv nc cur val : BitVec 64) :
    bytesOf (t := i64) [mv, nc, cur, val] =
      KissatDimacs.toBytes (toKissatDimacs mv nc cur val) := by
  unfold bytesOf KissatDimacs.toBytes toKissatDimacs
  simp only [List.append_assoc]
  rfl

/-- Exact equality between legacy `dimacsState` and `KissatDimacs.toBytes`. -/
public theorem dimacsState_eq_toBytes (d mv nc cur val : BitVec 64) :
    dimacsState d mv nc cur val =
      bytes d (KissatDimacs.toBytes (toKissatDimacs mv nc cur val)) := by
  rw [← dimacsState_bytesOf mv nc cur val]
  exact array_i64_eq_bytes d [mv, nc, cur, val] (by change 8 * 4 ≤ 2 ^ 64; omega)

private theorem hdrTailWords_len (c : FullCfg) (s : FullState) :
    (hdrTailWords c s).length = 140 := by
  simp [hdrTailWords, HdrWordField.tailChunk0, HdrWordField.tailChunk1,
    HdrWordField.tailChunk2, HdrWordField.tailChunk3]

private theorem fullHdr_toBytes_tail_eq (c : FullCfg) (s : FullState) :
    FullHdr.toBytes (toFullHdr c s) =
      KissatDimacs.toBytes (toFullHdr c s).d ++ bytesOf (t := i64) (hdrTailWords c s) := by
  unfold FullHdr.toBytes KissatDimacs.toBytes toFullHdr hdrTailWords
    HdrWordField.tailChunk0 HdrWordField.tailChunk1 HdrWordField.tailChunk2
    HdrWordField.tailChunk3 bytesOf
  simp only [List.append_assoc]
  rfl

/-- Exact split between `dimacsState` (32B header prefix `h->d`) and trailing `140` header words,
producing the canonical `Eq ((toFullHdr c s).At c.hdr)` atom. -/
public theorem fullHdr_bytes_sep (c : FullCfg) (s : FullState) :
    (dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s.core.d_cur s.core.d_val ⋆
      array64 (c.hdr + 32) (hdrTailWords c s)) = Eq ((toFullHdr c s).At c.hdr) := by
  have hfit_tail : 8 * (hdrTailWords c s).length ≤ 2 ^ 64 := by
    rw [hdrTailWords_len]; decide
  have hlen_d : (KissatDimacs.toBytes (toFullHdr c s).d).length = 32 :=
    KissatDimacs.toBytes_length _
  have hle32 : 32 ≤ (FullHdr.toBytes (toFullHdr c s)).length := by
    rw [FullHdr.toBytes_length]; decide
  have hlen_tot : (FullHdr.toBytes (toFullHdr c s)).length ≤ 2 ^ 64 := by
    rw [FullHdr.toBytes_length]; decide
  have hsplit := bytes_prefix c.hdr (FullHdr.toBytes (toFullHdr c s)) 32 hle32 hlen_tot
  have hd_eq : (toFullHdr c s).d =
      toKissatDimacs (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s.core.d_cur s.core.d_val := rfl
  conv at hsplit =>
    rhs
    rw [fullHdr_toBytes_tail_eq, List.take_left' hlen_d, List.drop_left' hlen_d, hd_eq,
      show (BitVec.ofNat 64 32 : BitVec 64) = 32 from rfl]
  rw [dimacsState_eq_toBytes, array_i64_eq_bytes (c.hdr + 32) _ hfit_tail]
  exact hsplit.symm

/-- Exact equality between `(FullHdr.toBytes (toFullHdr c s)).drop 32` and `array64` tail. -/
public theorem fullHdr_drop32_eq_array64 (c : FullCfg) (s : FullState) :
    bytes (c.hdr + 32) ((FullHdr.toBytes (toFullHdr c s)).drop 32) =
      array64 (c.hdr + 32) (hdrTailWords c s) := by
  have hfit_tail : 8 * (hdrTailWords c s).length ≤ 2 ^ 64 := by rw [hdrTailWords_len]; decide
  have hlen_d : (KissatDimacs.toBytes (toFullHdr c s).d).length = 32 :=
    KissatDimacs.toBytes_length _
  rw [fullHdr_toBytes_tail_eq, List.drop_left' hlen_d,
    ← array_i64_eq_bytes (c.hdr + 32) _ hfit_tail]

/-- Combined array + padding footprint of `FullMem c s` (everything except the `1,152`-byte
header). -/
@[expose] public def FullArrs (c : FullCfg) (s : FullState) : Mem 64 → Prop :=
  FullCoreArrays c s.core ⋆ FullScratchArrays c s.scratch ⋆ c.pad

/-- Exact unpacking of `FullMem c s` into `Eq ((toFullHdr c s).At c.hdr) ⋆ FullArrs c s`. -/
public theorem fullMem_eq_hdr (c : FullCfg) (s : FullState) :
    FullMem c s = (Eq ((toFullHdr c s).At c.hdr) ⋆ FullArrs c s) := by
    unfold FullMem FullArrs
    rw [← fullHdr_bytes_sep c s]
    simp only [sep_assoc]

/-- Any two `FullState`s sharing `c : FullCfg` have `FullHdr.CfgEq`-related headers. -/
public theorem cfgEq_toFullHdr (c : FullCfg) (s s' : FullState) :
    (toFullHdr c s).CfgEq (toFullHdr c s') :=
  rfl

/-! ## 2. Reading a `FullHdr` Back Into `FullState` (`withHdr`) & `cfgEq_check` -/

private theorem ofNat_keep_eq (n : Nat) (x : BitVec 64) :
    BitVec.ofNat 64 (if BitVec.ofNat 64 n = x then n else x.toNat) = x := by
  by_cases h : BitVec.ofNat 64 n = x
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem keep_eq_of_lt {n : Nat} (hlt : n < 2 ^ 64) (x : BitVec 64) :
    (if BitVec.ofNat 64 n = x then n else x.toNat) = x.toNat := by
  by_cases h : BitVec.ofNat 64 n = x
  · simp only [h, ↓reduceIte]; rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  · simp only [h, ↓reduceIte]

private theorem bv64_ofNat_toNat (v : BitVec 64) : BitVec.ofNat 64 v.toNat = v := by
  simp [BitVec.ofNat_toNat]

private theorem kissatDimacs_ext (a b : KissatDimacs)
    (hmv : a.mv = b.mv) (hnc : a.nc = b.nc) (hcur : a.cur = b.cur) (hval : a.val = b.val) :
    a = b := by
  cases a; cases b; cases hmv; cases hnc; cases hcur; cases hval; rfl

private meta def elabBridgeCmd (tag src : String) : Lean.Elab.Command.CommandElabM Unit := do
  match Lean.Parser.runParserCategory (← Lean.getEnv) `command src tag with
  | .ok stx => Lean.Elab.Command.elabCommand stx
  | .error err => throwError "{tag}: generated code failed to parse: {err}\n{src}"

private meta def hdrFullHdrField (sp : HdrWordSpec) : String :=
  match sp.ctor with
  | "mv" => "d.mv"
  | "nc" => "d.nc"
  | "cur" => "d.cur"
  | "val" => "d.val"
  | s => if s.endsWith "_ptr" then (s.dropEnd 4).toString else s

private meta def hdrFullHdrSetName (sp : HdrWordSpec) : String :=
  match sp.ctor with
  | "mv" => "set_d_mv"
  | "nc" => "set_d_nc"
  | "cur" => "set_d_cur"
  | "val" => "set_d_val"
  | s => "set_" ++ (if s.endsWith "_ptr" then (s.dropEnd 4).toString else s)

local elab "gen_legacy_bridge_hdr!" : command => do
  let env ← Lean.getEnv
  let cfgFieldsFromStruct :=
    (Lean.getStructureFields env ``FullHdrCfg).toList.map (·.toString)
  let mut cfgFieldsFromSpecs : List String := []
  let mut coreAssigns : Array String := #[]
  let mut scrAssigns : Array String := #[]
  let mut getNatArms : Array String := #[]
  let mut setWordArms : Array String := #[]
  let mut projSimps : Array String := #[]
  let mut toFullHdrEqProofs : Array String := #[]
  let mut extParams : Array String := #[]
  let mut extCases : Array String := #[]
  let mut setWordCases : Array String := #[]
  let mut withHdrSetCases : Array String := #[]
  for sp in hdrWordSpecs do
    let hf := hdrFullHdrField sp
    let setNm := hdrFullHdrSetName sp
    if !hf.startsWith "d." then
      extParams := extParams.push s!"(h_{hf} : a.{hf} = b.{hf})"
      extCases := extCases.push s!"cases h_{hf}"
    match sp.kind with
    | .cfgNat _ | .cfgPtr _ =>
      let cfgName := if hf.startsWith "d." then (hf.drop 2).toString else hf
      cfgFieldsFromSpecs := cfgFieldsFromSpecs ++ [cfgName]
      if hf == "d.mv" || hf == "d.nc" then
        pure ()
      else
        toFullHdrEqProofs :=
          toFullHdrEqProofs.push s!"  · exact (congrArg FullHdrCfg.{cfgName} hc).symm"
      setWordCases := setWordCases.push s!"  | {sp.ctor} => exact absurd hf (by decide)"
      withHdrSetCases := withHdrSetCases.push s!"  | {sp.ctor} => exact absurd hf (by decide)"
    | .coreNat f =>
      let rhs := s!"if BitVec.ofNat 64 s.core.{f} = h.{hf} then s.core.{f} else h.{hf}.toNat"
      coreAssigns := coreAssigns.push s!"{f} := {rhs}"
      getNatArms := getNatArms.push s!"  | .{sp.ctor} => s.core.{f}"
      setWordArms := setWordArms.push s!"  | .{sp.ctor} => h.{setNm} v"
      projSimps := projSimps.push <|
        s!"@[simp] public theorem withHdr_core_{f} (s : FullState) (h : FullHdr) :\n" ++
        s!"    (s.withHdr h).core.{f} = {rhs} := rfl"
      toFullHdrEqProofs := toFullHdrEqProofs.push "  · exact ofNat_keep_eq _ _"
      setWordCases := setWordCases.push s!"  | {sp.ctor} => exact toFullHdr_set_{sp.ctor} c s v"
      withHdrSetCases := withHdrSetCases.push <|
        s!"  | {sp.ctor} => exact withHdr_set_{sp.ctor} c s v (hn rfl)"
    | .coreBv f =>
      coreAssigns := coreAssigns.push s!"{f} := h.{hf}"
      setWordArms := setWordArms.push s!"  | .{sp.ctor} => h.{setNm} v"
      projSimps := projSimps.push <|
        s!"@[simp] public theorem withHdr_core_{f} (s : FullState) (h : FullHdr) :\n" ++
        s!"    (s.withHdr h).core.{f} = h.{hf} := rfl"
      if hf != "d.cur" && hf != "d.val" then
        toFullHdrEqProofs := toFullHdrEqProofs.push "  · rfl"
      setWordCases := setWordCases.push s!"  | {sp.ctor} => exact toFullHdr_set_{sp.ctor} c s v"
      withHdrSetCases := withHdrSetCases.push <|
        s!"  | {sp.ctor} => exact withHdr_set_{sp.ctor} c s v"
    | .scrNat f =>
      let rhs := s!"if BitVec.ofNat 64 s.scratch.{f} = h.{hf} then s.scratch.{f} else h.{hf}.toNat"
      scrAssigns := scrAssigns.push s!"{f} := {rhs}"
      getNatArms := getNatArms.push s!"  | .{sp.ctor} => s.scratch.{f}"
      setWordArms := setWordArms.push s!"  | .{sp.ctor} => h.{setNm} v"
      projSimps := projSimps.push <|
        s!"@[simp] public theorem withHdr_scratch_{f} (s : FullState) (h : FullHdr) :\n" ++
        s!"    (s.withHdr h).scratch.{f} = {rhs} := rfl"
      toFullHdrEqProofs := toFullHdrEqProofs.push "  · exact ofNat_keep_eq _ _"
      setWordCases := setWordCases.push s!"  | {sp.ctor} => exact toFullHdr_set_{sp.ctor} c s v"
      withHdrSetCases := withHdrSetCases.push <|
        s!"  | {sp.ctor} => exact withHdr_set_{sp.ctor} c s v (hn rfl)"
    | .scrBv f =>
      scrAssigns := scrAssigns.push s!"{f} := h.{hf}"
      setWordArms := setWordArms.push s!"  | .{sp.ctor} => h.{setNm} v"
      projSimps := projSimps.push <|
        s!"@[simp] public theorem withHdr_scratch_{f} (s : FullState) (h : FullHdr) :\n" ++
        s!"    (s.withHdr h).scratch.{f} = h.{hf} := rfl"
      toFullHdrEqProofs := toFullHdrEqProofs.push "  · rfl"
      setWordCases := setWordCases.push s!"  | {sp.ctor} => exact toFullHdr_set_{sp.ctor} c s v"
      withHdrSetCases := withHdrSetCases.push <|
        s!"  | {sp.ctor} => exact withHdr_set_{sp.ctor} c s v"

  if cfgFieldsFromSpecs != cfgFieldsFromStruct then
    throwError "cfgEq_check mismatch:\nspecs={cfgFieldsFromSpecs}\nstruct={cfgFieldsFromStruct}"

  let mkLitList (xs : List String) : String :=
    "[" ++ String.intercalate ", " (xs.map fun x => s!"\"{x}\"") ++ "]"
  elabBridgeCmd "cfgWordsFromSpecs" <|
    s!"@[expose] public def cfgWordsFromSpecs : List String := {mkLitList cfgFieldsFromSpecs}"
  elabBridgeCmd "cfgWordsFromStruct" <|
    s!"@[expose] public def cfgWordsFromStruct : List String := {mkLitList cfgFieldsFromStruct}"
  elabBridgeCmd "cfgEq_check" <|
    "public theorem cfgEq_check : cfgWordsFromSpecs = cfgWordsFromStruct := rfl"

  elabBridgeCmd "FullState.withHdr" <|
    "@[expose] public def _root_.LeanQbe.T.Examples.Kissat.Proof.Spec.FullState.withHdr\n" ++
    "    (s : FullState) (h : FullHdr) : FullState :=\n" ++
    "  { core := { s.core with\n      " ++
    String.intercalate "\n      " coreAssigns.toList ++ " }\n" ++
    "    scratch := { s.scratch with\n      " ++
    String.intercalate "\n      " scrAssigns.toList ++ " } }"

  elabBridgeCmd "HdrWordField.getNat" <|
    "@[expose] public def _root_.LeanQbe.T.Examples.Kissat.Proof.Spec.HdrWordField.getNat\n" ++
    "    (f : HdrWordField) (s : FullState) : Nat :=\n" ++
    "  match f with\n" ++ String.intercalate "\n" getNatArms.toList ++ "\n  | _ => 0"

  elabBridgeCmd "FullHdr.setWord" <|
    "@[expose] public noncomputable def _root_.LeanQbe.T.Examples.Kissat.Spec.FullHdr.setWord\n" ++
    "    (h : FullHdr) (f : HdrWordField) (v : BitVec 64) : FullHdr :=\n" ++
    "  match f with\n" ++ String.intercalate "\n" setWordArms.toList ++ "\n  | _ => h"

  for ps in projSimps do
    elabBridgeCmd "withHdr_proj" ps

  elabBridgeCmd "fullHdr_ext" <|
    "private theorem fullHdr_ext (a b : FullHdr) (hd : a.d = b.d)\n    " ++
    String.intercalate " " extParams.toList ++ " : a = b := by\n" ++
    "  cases a; cases b; congr 1 <;> assumption"

  elabBridgeCmd "toFullHdr_withHdr" <|
    "public theorem toFullHdr_withHdr {c : FullCfg} {s : FullState} {h : FullHdr}\n" ++
    "    (hc : (toFullHdr c s).CfgEq h) : toFullHdr c (s.withHdr h) = h := by\n" ++
    "  apply fullHdr_ext\n" ++
    "  · exact kissatDimacs_ext _ _ (congrArg FullHdrCfg.mv hc).symm\n" ++
    "      (congrArg FullHdrCfg.nc hc).symm rfl rfl\n" ++
    String.intercalate "\n" toFullHdrEqProofs.toList

  elabBridgeCmd "withHdr_toFullHdr" <|
    "public theorem withHdr_toFullHdr (c : FullCfg) (s : FullState) :\n" ++
    "    s.withHdr (toFullHdr c s) = s := by\n" ++
    "  rcases s with ⟨core, scratch⟩\n" ++
    "  cases core; cases scratch\n" ++
    "  dsimp only [FullState.withHdr, toFullHdr, toKissatDimacs]\n" ++
    "  simp only [↓reduceIte]"

  for sp in hdrWordSpecs do
    let setNm := hdrFullHdrSetName sp
    match sp.kind with
    | .cfgNat _ | .cfgPtr _ => pure ()
    | .coreNat _ | .scrNat _ =>
      elabBridgeCmd s!"toFullHdr_set_{sp.ctor}" <|
        s!"private theorem toFullHdr_set_{sp.ctor}\n" ++
        s!"    (c : FullCfg) (s : FullState) (v : BitVec 64) :\n" ++
        s!"    (toFullHdr c s).setWord .{sp.ctor} v =\n" ++
        s!"      toFullHdr c (HdrWordField.{sp.ctor}.set s v) := by\n" ++
        s!"  simp only [FullHdr.setWord, toFullHdr, HdrWordField.set,\n" ++
        s!"    FullHdr.{setNm}, bv64_ofNat_toNat]"
    | .coreBv _ | .scrBv _ =>
      elabBridgeCmd s!"toFullHdr_set_{sp.ctor}" <|
        s!"private theorem toFullHdr_set_{sp.ctor}\n" ++
        s!"    (c : FullCfg) (s : FullState) (v : BitVec 64) :\n" ++
        s!"    (toFullHdr c s).setWord .{sp.ctor} v =\n" ++
        s!"      toFullHdr c (HdrWordField.{sp.ctor}.set s v) := rfl"

  elabBridgeCmd "toFullHdr_setWord" <|
    "public theorem toFullHdr_setWord (f : HdrWordField) (hf : f.isMutable = true)\n" ++
    "    (c : FullCfg) (s : FullState) (v : BitVec 64) :\n" ++
    "    (toFullHdr c s).setWord f v = toFullHdr c (f.set s v) := by\n" ++
    "  cases f with\n" ++
    String.intercalate "\n" setWordCases.toList

  for sp in hdrWordSpecs do
    match sp.kind with
    | .cfgNat _ | .cfgPtr _ => pure ()
    | .coreNat _ | .scrNat _ =>
      elabBridgeCmd s!"withHdr_set_{sp.ctor}" <|
        s!"private theorem withHdr_set_{sp.ctor} (c : FullCfg) (s : FullState) (v : BitVec 64)\n" ++
        s!"    (hb : HdrWordField.{sp.ctor}.getNat s < 2 ^ 64) :\n" ++
        s!"    s.withHdr ((toFullHdr c s).setWord .{sp.ctor} v) =\n" ++
        s!"      HdrWordField.{sp.ctor}.set s v := by\n" ++
        s!"  rw [toFullHdr_set_{sp.ctor} c s v]\n" ++
        "  rcases s with ⟨core, scratch⟩; cases core; cases scratch\n" ++
        "  dsimp only [HdrWordField.getNat] at hb\n" ++
        "  dsimp only [FullState.withHdr, toFullHdr, toKissatDimacs, HdrWordField.set]\n" ++
        "  rw [bv64_ofNat_toNat]\n" ++
        "  simp only [keep_eq_of_lt hb, ↓reduceIte]"
    | .coreBv _ | .scrBv _ =>
      elabBridgeCmd s!"withHdr_set_{sp.ctor}" <|
        s!"private theorem withHdr_set_{sp.ctor}\n" ++
        s!"    (c : FullCfg) (s : FullState) (v : BitVec 64) :\n" ++
        s!"    s.withHdr ((toFullHdr c s).setWord .{sp.ctor} v) =\n" ++
        s!"      HdrWordField.{sp.ctor}.set s v := by\n" ++
        s!"  rw [toFullHdr_set_{sp.ctor} c s v]\n" ++
        "  rcases s with ⟨core, scratch⟩; cases core; cases scratch\n" ++
        "  dsimp only [FullState.withHdr, toFullHdr, toKissatDimacs, HdrWordField.set]\n" ++
        "  simp only [↓reduceIte]"

  elabBridgeCmd "withHdr_setWord" <|
    "public theorem withHdr_setWord (f : HdrWordField) (hf : f.isMutable = true)\n" ++
    "    (c : FullCfg) (s : FullState) (v : BitVec 64)\n" ++
    "    (hn : f.isNat = true → f.getNat s < 2 ^ 64) :\n" ++
    "    s.withHdr ((toFullHdr c s).setWord f v) = f.set s v := by\n" ++
    "  cases f with\n" ++
    String.intercalate "\n" withHdrSetCases.toList

  let arrCtors := arrayFieldSpecs.toList.map fun sp => s!".{sp.ctor}"
  elabBridgeCmd "ArrayField.all" <|
    "@[expose] public def _root_.LeanQbe.T.Examples.Kissat.Proof.Spec.ArrayField.all :\n" ++
    "    List ArrayField :=\n  [" ++
    String.intercalate ", " arrCtors ++ "]"

  for sp in arrayFieldSpecs do
    let sub := if sp.isCore then "core" else "scratch"
    elabBridgeCmd s!"withHdr_arr_{sp.ctor}" <|
      s!"@[simp] public theorem withHdr_{sub}_{sp.ctor} (s : FullState) (h : FullHdr) :\n" ++
      s!"    (s.withHdr h).{sub}.{sp.ctor} = s.{sub}.{sp.ctor} := rfl"

gen_legacy_bridge_hdr!

public theorem withHdr_set (f : HdrWordField) (hf : f.isTailMut = true)
    (c : FullCfg) (s : FullState) (v : BitVec 64)
    (hn : f.isNat = true → f.getNat s < 2 ^ 64) :
    s.withHdr ((toFullHdr c s).setWord f v) = f.set s v := by
  have hmut : f.isMutable = true := by
    simp only [HdrWordField.isTailMut, Bool.and_eq_true] at hf
    exact hf.1
  exact withHdr_setWord f hmut c s v hn

public theorem withHdr_get (a : ArrayField) (s : FullState) (h : FullHdr) :
    a.get (s.withHdr h) = a.get s := by
  cases a <;> rfl

public theorem FullArrs_withHdr (c : FullCfg) (s : FullState) (h : FullHdr) :
    FullArrs c (s.withHdr h) = FullArrs c s := rfl

/-! ## 3. Generic-`k` Array Carving (`ArrayField.all`, `arrAt`, `sepL`, `hole`, `carve`) -/

/-- Spatial predicate for a single `ArrayField` in `FullMem c s`. -/
@[expose] public def arrAt (c : FullCfg) (s : FullState) (a : ArrayField) : Mem 64 → Prop :=
  array (t := a.elemTy) (a.ptr c) (a.get s)

/-- Right-fold separating conjunction of a list of heap predicates. -/
@[expose] public def sepL : List (Mem 64 → Prop) → Mem 64 → Prop
  | [] => emp
  | p :: ps => p ⋆ sepL ps

/-- Right-fold separating conjunction terminating in an explicit tail `base` (avoids `sep_emp`). -/
@[expose] public def sepL_with : List (Mem 64 → Prop) → (Mem 64 → Prop) → (Mem 64 → Prop)
  | [], base => base
  | p :: ps, base => p ⋆ sepL_with ps base

public theorem sepL_append (xs ys : List (Mem 64 → Prop)) :
    sepL (xs ++ ys) = (sepL xs ⋆ sepL ys) := by
  induction xs with
  | nil => simp only [List.nil_append, sepL, emp_sep]
  | cons x xs ih => simp only [List.cons_append, sepL, ih, sep_assoc]

public theorem sepL_sep_eq_sepL_with (xs : List (Mem 64 → Prop)) (base : Mem 64 → Prop) :
    (sepL xs ⋆ base) = sepL_with xs base := by
  induction xs with
  | nil => simp only [sepL, sepL_with, emp_sep]
  | cons x xs ih => simp only [sepL, sepL_with, sep_assoc, ih]

private theorem sepL_perm {xs ys : List (Mem 64 → Prop)} (hp : xs.Perm ys) :
    sepL xs = sepL ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sepL, ih]
  | swap x y l =>
    simp only [sepL]
    rw [← sep_assoc, sep_comm y x, sep_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

public theorem _root_.LeanQbe.T.Examples.Kissat.Proof.Spec.ArrayField.all_length :
    ArrayField.all.length = 41 := by decide

public theorem _root_.LeanQbe.T.Examples.Kissat.Proof.Spec.ArrayField.all_nodup :
    ArrayField.all.Nodup := by decide

public theorem _root_.LeanQbe.T.Examples.Kissat.Proof.Spec.ArrayField.mem_all
    (a : ArrayField) : a ∈ ArrayField.all := by
  cases a <;> decide

private theorem list_perm_filter_partition {α : Type _} (p : α → Bool) :
    ∀ (xs : List α), xs.Perm (xs.filter p ++ xs.filter (fun x => !p x))
  | [] => by simp
  | x :: xs => by
    have ih := list_perm_filter_partition p xs
    by_cases hx : p x = true
    · simp only [List.filter_cons, hx, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact .cons x ih
    · have hxf : p x = false := Bool.eq_false_iff.mpr hx
      simp only [List.filter_cons, hxf, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.Perm.cons x ih).trans List.perm_middle.symm

private theorem list_perm_of_nodup_mem_iff {α : Type _} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ a, a ∈ xs ↔ a ∈ ys) → xs.Perm ys
  | [], [], _, _, _ => .nil
  | [], y :: _, _, _, h => by
    have : y ∈ ([] : List α) := (h y).mpr List.mem_cons_self
    cases this
  | x :: xs, ys, hndx, hndy, h => by
    have hx_mem : x ∈ ys := (h x).mp List.mem_cons_self
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hndx).2
    have hx_nin : x ∉ xs := (List.nodup_cons.mp hndx).1
    have hnd_er : (ys.erase x).Nodup := hndy.erase x
    have hiff : ∀ a, a ∈ xs ↔ a ∈ ys.erase x := by
      intro a
      rw [hndy.mem_erase_iff]
      constructor
      · intro ha
        have hne : a ≠ x := fun heq => hx_nin (heq ▸ ha)
        exact ⟨hne, (h a).mp (List.mem_cons_of_mem x ha)⟩
      · rintro ⟨hne, hay⟩
        rcases List.mem_cons.mp ((h a).mpr hay) with rfl | hxs
        · exact absurd rfl hne
        · exact hxs
    have ih := list_perm_of_nodup_mem_iff hnd_xs hnd_er hiff
    exact (List.Perm.cons x ih).trans (List.perm_cons_erase hx_mem).symm

/-- Remainder of `FullArrs c s` after carving out all `ArrayField`s in `as`. -/
@[expose] public def hole (c : FullCfg) (s : FullState) (as : List ArrayField) : Mem 64 → Prop :=
  sepL ((ArrayField.all.filter (· ∉ as)).map (arrAt c s)) ⋆ c.pad

public theorem fullArrs_eq_sepL_all (c : FullCfg) (s : FullState) :
    FullArrs c s = (sepL (ArrayField.all.map (arrAt c s)) ⋆ c.pad) := by
  rw [sepL_sep_eq_sepL_with]
  unfold FullArrs FullCoreArrays FullCoreByteArrs FullCoreU32A FullCoreU32B FullCoreDynArrs
    FullScratchArrays FullScrByteArrs FullScrU32A FullScrWksArrs FullScrMetaArrs FullScrDynArrs
    ArrayField.all
  simp only [List.map, sepL_with, arrAt, ArrayField.elemTy,
    ArrayField.ptr, ArrayField.get, array64_eq_array, sep_assoc]

/-- Generic-`k` array carving theorem: splits any `Nodup` subset `as` of the `41` `ArrayField`s
out of `FullArrs c s` into `sepL (as.map (arrAt c s)) ⋆ hole c s as`. -/
public theorem carve (c : FullCfg) (s : FullState) (as : List ArrayField) (hnd : as.Nodup) :
    FullArrs c s = (sepL (as.map (arrAt c s)) ⋆ hole c s as) := by
  rw [fullArrs_eq_sepL_all]
  have hpart := list_perm_filter_partition (fun a => decide (a ∈ as)) ArrayField.all
  have hfilt : (ArrayField.all.filter (fun a => decide (a ∈ as))).Perm as := by
    refine list_perm_of_nodup_mem_iff (ArrayField.all_nodup.filter _) hnd ?_
    intro a
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨ArrayField.mem_all a, h⟩⟩
  have hperm : ArrayField.all.Perm (as ++ ArrayField.all.filter (· ∉ as)) := by
    refine hpart.trans (List.Perm.append hfilt ?_)
    have hnot : ArrayField.all.filter (fun x => !decide (x ∈ as)) =
        ArrayField.all.filter (· ∉ as) := by
      simp only [decide_not]
    rw [hnot]
  have hsep := sepL_perm (hperm.map (arrAt c s))
  rw [List.map_append, sepL_append] at hsep
  rw [hsep, sep_assoc]
  rfl

public theorem hole_congr {c : FullCfg} {s s' : FullState} {as : List ArrayField}
    (h : ∀ a ∉ as, a.get s' = a.get s) : hole c s' as = hole c s as := by
  unfold hole
  congr 1
  congr 1
  apply List.map_congr_left
  intro a ha
  have hna : a ∉ as := by
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    exact ha.2
  simp only [arrAt, h a hna]

public theorem _root_.LeanQbe.T.Examples.Kissat.Proof.Spec.ArrayField.get_set_ne
    {a b : ArrayField} (hne : b ≠ a) (s : FullState)
    (xs : List (Val a.elemTy)) : b.get (a.set s xs) = b.get s := by
  cases a <;> cases b <;> first | exact absurd rfl hne | rfl

public theorem hole_set {c : FullCfg} {s : FullState} {as : List ArrayField}
    {a : ArrayField} (ha : a ∈ as) (xs : List (Val a.elemTy)) :
    hole c (a.set s xs) as = hole c s as :=
  hole_congr fun b hnb =>
    ArrayField.get_set_ne (a := a) (b := b) (fun heq => hnb (heq ▸ ha)) s xs

public theorem hole_withHdr (c : FullCfg) (s : FullState) (h : FullHdr) (as : List ArrayField) :
    hole c (s.withHdr h) as = hole c s as :=
  hole_congr fun a _ => withHdr_get a s h

/-! ## 4. Ergonomic `legacy_open` / `legacy_close` & `LengthsOk` Helpers -/

public theorem fullMem_open (c : FullCfg) (s : FullState) (as : List ArrayField)
    (hnd : as.Nodup) (R : Mem 64 → Prop) :
    (FullMem c s ⋆ R) =
      (Eq ((toFullHdr c s).At c.hdr) ⋆ sepL_with (as.map (arrAt c s)) (hole c s as ⋆ R)) := by
  rw [fullMem_eq_hdr, carve c s as hnd, sep_assoc, sep_assoc, sepL_sep_eq_sepL_with]

public theorem fullMem_open_noFrame (c : FullCfg) (s : FullState) (as : List ArrayField)
    (hnd : as.Nodup) :
    FullMem c s =
      (Eq ((toFullHdr c s).At c.hdr) ⋆ sepL_with (as.map (arrAt c s)) (hole c s as)) := by
  rw [fullMem_eq_hdr, carve c s as hnd, sepL_sep_eq_sepL_with]

public theorem sep_eq_mp {P Q : Mem 64 → Prop} {m : Mem 64} (heq : P = Q) (h : P m) : Q m :=
  heq ▸ h

public theorem sep_congr_eq {P₁ Q₁ P₂ Q₂ : Mem 64 → Prop}
    (h₁ : P₁ = Q₁) (h₂ : P₂ = Q₂) : (P₁ ⋆ P₂) = (Q₁ ⋆ Q₂) :=
  h₁ ▸ h₂ ▸ rfl

public theorem eq_At_congr {h₁ h₂ : FullHdr} {a₁ a₂ : BitVec 64}
    (hh : h₁ = h₂) (ha : a₁ = a₂) : Eq (h₁.At a₁) = Eq (h₂.At a₂) :=
  hh ▸ ha ▸ rfl

public theorem array_congr_eq {t : Ty} {p₁ p₂ : BitVec 64} {xs₁ xs₂ : List (Val t)}
    (hp : p₁ = p₂) (hxs : xs₁ = xs₂) : array (t := t) p₁ xs₁ = array (t := t) p₂ xs₂ :=
  hp ▸ hxs ▸ rfl

public theorem array64_congr_eq {p₁ p₂ : BitVec 64} {xs₁ xs₂ : List (BitVec 64)}
    (hp : p₁ = p₂) (hxs : xs₁ = xs₂) : array64 p₁ xs₁ = array64 p₂ xs₂ :=
  hp ▸ hxs ▸ rfl

/-- Open `(FullMem c s ⋆ R) m` (or `FullMem c s m`) into `Eq ((toFullHdr c s).At c.hdr) ⋆ ...`
with all `ArrayField`s in `as` exposed in order and the rest packed in `hole c s as`. -/
syntax "legacy_open" term "at" ident : tactic

macro_rules
  | `(tactic| legacy_open $as:term at $hm:ident) =>
    `(tactic|
      (first
        | rw [fullMem_open _ _ $as (by decide) _] at $hm:ident
        | rw [fullMem_open_noFrame _ _ $as (by decide)] at $hm:ident
       dsimp only [sepL_with, List.map, arrAt, ArrayField.ptr, ArrayField.get,
         ArrayField.elemTy] at $hm:ident
       try simp only [← array64_eq_array] at $hm:ident))

/-- Close `(FullMem c s' ⋆ R) m'` (or `FullMem c s' m'`) from a split FrameCalc heap `hm'`
whose header, carved arrays `as`, and `hole` match `s'`. Leaves only genuine proof side goals. -/
syntax "legacy_close" term:max "(" ident ":=" term ")" "at" ident : tactic

macro_rules
  | `(tactic| legacy_close $as:term ($_:ident := $s':term) at $hm:ident) =>
    `(tactic|
      (first
        | rw [fullMem_open _ $s' $as (by decide) _]
        | rw [fullMem_open_noFrame _ $s' $as (by decide)]
       dsimp only [sepL_with, List.map, arrAt, ArrayField.ptr, ArrayField.get,
         ArrayField.elemTy]
       try simp only [← array64_eq_array]
       try simp only [sep_assoc] at $hm:ident
       refine sep_eq_mp ?_ $hm:ident
       refine sep_congr_eq (eq_At_congr ?_ ?_) ?_
       · repeat'
           (first
             | refine sep_congr_eq (array64_congr_eq ?_ ?_) ?_
             | refine sep_congr_eq (array_congr_eq ?_ ?_) ?_)
         first
           | exact sep_congr_eq (hole_congr ?_) rfl
           | exact hole_congr ?_
           | rfl
       all_goals
         (try first
           | rfl
           | (intro a ha; cases a <;> first | exact absurd (by decide) ha | rfl))))

syntax "legacy_close" term:max "(" ident ":=" term ")" "at" ident : term

macro_rules
  | `(term| legacy_close $as:term ($sv:ident := $s':term) at $hm:ident) =>
    `(term| (by legacy_close $as:term ($sv:ident := $s':term) at $hm:ident))

/-- Generic `FullState.LengthsOk` preservation from array-length equality + core Nat bounds.
Avoids referencing `c.mv` directly so `cur_vars_ge` changes in `r4a-bc` are transparent. -/
public theorem lengthsOk_of_arrays {c : FullCfg} {s s' : FullState}
    (hlen : s.LengthsOk c)
    (harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length)
    (hcv_ge : s.core.cur_vars ≤ s'.core.cur_vars)
    (hcv_le : s'.core.cur_vars ≤ c.max_vars)
    (hal_le : s'.core.arena_len ≤ c.arena_cap)
    (hwl_le : s'.core.wlen ≤ c.wcap)
    (hte_le : s'.core.trail_end ≤ s'.core.cur_vars)
    (hpr_le : s'.core.propagated ≤ s'.core.trail_end)
    (htl_le : s'.core.tmp_len ≤ c.max_vars)
    (hmc_le : s'.core.min_clr_len ≤ c.max_vars) :
    s'.LengthsOk c :=
  { core_ok :=
      { vals_len := (harr .vals).trans hlen.core_ok.vals_len
        lit_mark_len := (harr .lit_mark).trans hlen.core_ok.lit_mark_len
        mrk_len := (harr .mrk).trans hlen.core_ok.mrk_len
        flags_len := (harr .flags).trans hlen.core_ok.flags_len
        lvl_len := (harr .lvl).trans hlen.core_ok.lvl_len
        rsns_len := (harr .rsns).trans hlen.core_ok.rsns_len
        trl_len := (harr .trl).trans hlen.core_ok.trl_len
        trail_pos_len := (harr .trail_pos).trans hlen.core_ok.trail_pos_len
        tmp_len_arr := (harr .tmp).trans hlen.core_ok.tmp_len_arr
        min_clr_len_arr := (harr .min_clr).trans hlen.core_ok.min_clr_len_arr
        frame_trail_len := (harr .frame_trail).trans hlen.core_ok.frame_trail_len
        frame_dec_len := (harr .frame_dec).trans hlen.core_ok.frame_dec_len
        wvec_len := (harr .wvec).trans hlen.core_ok.wvec_len
        repr_len := (harr .repr).trans hlen.core_ok.repr_len
        min_stk_len := (harr .min_stk).trans hlen.core_ok.min_stk_len
        arena_len_arr := (harr .arena).trans hlen.core_ok.arena_len_arr
        wstk_len_arr := (harr .wstk).trans hlen.core_ok.wstk_len_arr
        cur_vars_ge := Nat.le_trans hlen.core_ok.cur_vars_ge hcv_ge
        cur_vars_le := hcv_le
        arena_len_le := hal_le
        wlen_le := hwl_le
        trail_end_le := hte_le
        propagated_le := hpr_le
        tmp_len_le := htl_le
        min_clr_len_le := hmc_le }
    scratch_ok :=
      { walk_vals_len := (harr .walk_vals).trans hlen.scratch_ok.walk_vals_len
        phases_len := (harr .phases).trans hlen.scratch_ok.phases_len
        phases_target_len := (harr .phases_target).trans hlen.scratch_ok.phases_target_len
        phases_best_len := (harr .phases_best).trans hlen.scratch_ok.phases_best_len
        walk_best_len := (harr .walk_best).trans hlen.scratch_ok.walk_best_len
        heap_len_arr := (harr .heap).trans hlen.scratch_ok.heap_len_arr
        pos_len := (harr .pos).trans hlen.scratch_ok.pos_len
        shrink_stk_len := (harr .shrink_stk).trans hlen.scratch_ok.shrink_stk_len
        q_prev_len := (harr .q_prev).trans hlen.scratch_ok.q_prev_len
        q_next_len := (harr .q_next).trans hlen.scratch_ok.q_next_len
        q_stamp_len := (harr .q_stamp).trans hlen.scratch_ok.q_stamp_len
        wsort_len := (harr .wsort).trans hlen.scratch_ok.wsort_len
        work_stk1_len := (harr .work_stk1).trans hlen.scratch_ok.work_stk1_len
        work_stk2_len := (harr .work_stk2).trans hlen.scratch_ok.work_stk2_len
        tarjan_mark_len := (harr .tarjan_mark).trans hlen.scratch_ok.tarjan_mark_len
        tarjan_reach_len := (harr .tarjan_reach).trans hlen.scratch_ok.tarjan_reach_len
        score_len := (harr .score).trans hlen.scratch_ok.score_len
        sim_sig_len := (harr .sim_sig).trans hlen.scratch_ok.sim_sig_len
        glue_used_len := (harr .glue_used).trans hlen.scratch_ok.glue_used_len
        last_learned_len := (harr .last_learned).trans hlen.scratch_ok.last_learned_len
        delayed_len_arr := (harr .delayed).trans hlen.scratch_ok.delayed_len_arr
        red_refs_len := (harr .red_refs).trans hlen.scratch_ok.red_refs_len
        extend_stk_len := (harr .extend_stk).trans hlen.scratch_ok.extend_stk_len
        scratch_buf_len := (harr .scratch_buf).trans hlen.scratch_ok.scratch_buf_len } }

public theorem LengthsOk.of_set {c : FullCfg} {s s' : FullState}
    (hlen : s.LengthsOk c)
    (harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length)
    (hcv_ge : s.core.cur_vars ≤ s'.core.cur_vars := by exact Nat.le_refl _)
    (hcv_le : s'.core.cur_vars ≤ c.max_vars := by exact hlen.core_ok.cur_vars_le)
    (hal_le : s'.core.arena_len ≤ c.arena_cap := by exact hlen.core_ok.arena_len_le)
    (hwl_le : s'.core.wlen ≤ c.wcap := by exact hlen.core_ok.wlen_le)
    (hte_le : s'.core.trail_end ≤ s'.core.cur_vars := by exact hlen.core_ok.trail_end_le)
    (hpr_le : s'.core.propagated ≤ s'.core.trail_end := by exact hlen.core_ok.propagated_le)
    (htl_le : s'.core.tmp_len ≤ c.max_vars := by exact hlen.core_ok.tmp_len_le)
    (hmc_le : s'.core.min_clr_len ≤ c.max_vars := by exact hlen.core_ok.min_clr_len_le) :
    s'.LengthsOk c :=
  lengthsOk_of_arrays hlen harr hcv_ge hcv_le hal_le hwl_le hte_le hpr_le htl_le hmc_le

end LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 5. `Env.Sat.of_le_rows` & `SegCert.of_le_deps` (Row-Flipping `deps` Adapters) -/

namespace LeanQbe.T

/-- Row-wise refinement between `SpecEntry` rows: any `Γ` honoring `new` honors `old`. -/
public structure SpecEntryLe (old new : SpecEntry) : Prop where
  name_eq : old.name = new.name
  as_eq : old.as = new.as
  rs_eq : old.rs = new.rs
  le : old.eff.Le (as_eq ▸ rs_eq ▸ new.eff)

public theorem SpecEntryLe.refl (e : SpecEntry) : SpecEntryLe e e :=
  ⟨rfl, rfl, rfl, Spec.Le.refl _⟩

public theorem SpecEntryLe.of_same {nm : Sym} {as rs : List Ty}
    {oldSpec newSpec : Spec as rs} {nx : Bool} (hle : oldSpec.Le newSpec) :
    SpecEntryLe ⟨nm, as, rs, oldSpec, nx⟩ ⟨nm, as, rs, newSpec, nx⟩ :=
  ⟨rfl, rfl, rfl, fun xs m Q _ hs => hle xs m Q _ hs⟩

public theorem SpecEntryLe.of_xfree {nm : Sym} {as rs : List Ty}
    {oldSpec newSpec : Spec as rs} {nx₁ nx₂ : Bool}
    (hle : oldSpec.Le newSpec) (hx : newSpec.XFree) :
    SpecEntryLe ⟨nm, as, rs, oldSpec, nx₁⟩ ⟨nm, as, rs, newSpec, nx₂⟩ :=
  ⟨rfl, rfl, rfl, fun xs m Q _ hs => by
    dsimp only [SpecEntry.eff] at hs ⊢
    exact hx xs m Q _ _ (hle xs m Q _ hs)⟩

/-- Lift `Γ.Sat newRows` to `Γ.Sat oldRows` whenever each row in `oldRows` refines some row in
`newRows` (`oldSpec.Le newSpec`). Used to adapt caller `deps` tables across row flips. -/
public theorem Env.Sat.of_le_rows {Γ : Env} {oldRows newRows : List SpecEntry}
    (hSat : Γ.Sat newRows)
    (hLe : ∀ old ∈ oldRows, ∃ new ∈ newRows, SpecEntryLe old new) :
    Γ.Sat oldRows := by
  intro old hmem
  obtain ⟨new, hnew, hle⟩ := hLe old hmem
  have hhas := hSat new hnew
  rcases hle with ⟨hnm, has, hrs, hspec⟩
  cases old; cases new
  dsimp only at hnm has hrs
  subst hnm; subst has; subst hrs
  exact fun xs m Q X hs => hhas xs m Q X (hspec xs m Q X hs)

/-- Pointwise inductive refinement between aligned lists of `SpecEntry` rows. -/
public inductive SpecRowsLe : List SpecEntry → List SpecEntry → Prop where
  | nil : SpecRowsLe [] []
  | cons {o n : SpecEntry} {os ns : List SpecEntry} :
      SpecEntryLe o n → SpecRowsLe os ns → SpecRowsLe (o :: os) (n :: ns)

/-- Pointwise `SpecRowsLe` specialization of `Env.Sat.of_le_rows`. -/
public theorem Env.Sat.of_le_rows_pw {Γ : Env} {oldRows newRows : List SpecEntry}
    (hSat : Γ.Sat newRows) (hLe : SpecRowsLe oldRows newRows) :
    Γ.Sat oldRows := by
  refine Env.Sat.of_le_rows hSat ?_
  clear hSat
  intro old hmem
  induction hLe generalizing old with
  | nil => cases hmem
  | @cons o n os ns h _ ih =>
    rcases List.mem_cons.mp hmem with rfl | hos
    · exact ⟨n, List.mem_cons_self, h⟩
    · obtain ⟨new, hnew, hle⟩ := ih old hos
      exact ⟨new, List.mem_cons_of_mem n hnew, hle⟩

/-- Lift a `SegCert` from `oldDeps` to `newDeps` across flipped small-footprint dependency rows. -/
public theorem SegCert.of_le_deps {oldDeps newDeps : List SpecEntry}
    {fns : List Fn} {rows : List SpecEntry}
    (hCert : SegCert oldDeps fns rows)
    (hLe : ∀ old ∈ oldDeps, ∃ new ∈ newDeps, SpecEntryLe old new) :
    SegCert newDeps fns rows :=
  fun Γ hNew hRows => hCert Γ (Env.Sat.of_le_rows hNew hLe) hRows

end LeanQbe.T
