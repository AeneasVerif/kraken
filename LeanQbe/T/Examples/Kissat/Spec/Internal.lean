/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_fixed_bytes
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_workspace
public import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Internal` (`Spec.Internal`)

Coalesced specification module defining `Internal` contracts and `specs` matching `Src.Internal.fns`
1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Internal

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Float64

/-- Small-footprint `FullHdr` contract for `kissat_zero_tables_part1(h)`. -/
@[expose] def kissatZeroTables1Spec : Spec [i64] [] := fun (hp, ()) m Q _ =>
  ∃ (h : FullHdr) (vals wvals lmrk : List (BitVec 8))
    (wvec repr tmk trc wstk mstk gu ll : List (BitVec 32)) (R : Mem 64 → Prop),
    let mx := h.max_vars.toNat
    let mdepth := h.min_depth.toNat
    let wcap := h.wcap.toNat
    mx < 2 * dimacsBound ∧ mdepth ≤ 1000 ∧ wcap < 2 * dimacsBound ∧
    vals.length = 2 * mx ∧ wvals.length = 2 * mx ∧ lmrk.length = 2 * mx ∧
    wvec.length = 4 * mx ∧ repr.length = 2 * mx ∧ tmk.length = 2 * mx ∧ trc.length = 2 * mx ∧
    wstk.length = wcap ∧ mstk.length = 2 * mdepth ∧ gu.length = 64 ∧ ll.length = 16 ∧
    (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.walk_vals wvals ⋆
      array (t := i8) h.lit_mark lmrk ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.repr repr ⋆ array (t := i32) h.tarjan_mark tmk ⋆
      array (t := i32) h.tarjan_reach trc ⋆ array (t := i32) h.watch_stk wstk ⋆
      array (t := i32) h.min_stk mstk ⋆ array (t := i32) h.glue_used gu ⋆
      array (t := i32) h.last_learned ll ⋆ R) m ∧
    ∀ m',
      let wstk' := if 0 < wcap then wstk.set 0 0#32 else wstk
      (Eq (h.At hp) ⋆ array (t := i8) h.values (List.replicate (2 * mx) 0#8) ⋆
        array (t := i8) h.walk_vals (List.replicate (2 * mx) 0#8) ⋆
        array (t := i8) h.lit_mark (List.replicate (2 * mx) 0#8) ⋆
        array (t := i32) h.watch_vec (List.replicate (4 * mx) 0#32) ⋆
        array (t := i32) h.repr ((List.range (2 * mx)).map (BitVec.ofNat 32)) ⋆
        array (t := i32) h.tarjan_mark (List.replicate (2 * mx) 0#32) ⋆
        array (t := i32) h.tarjan_reach (List.replicate (2 * mx) 0#32) ⋆
        array (t := i32) h.watch_stk wstk' ⋆
        array (t := i32) h.min_stk (List.replicate (2 * mdepth) 0#32) ⋆
        array (t := i32) h.glue_used (List.replicate 64 0#32) ⋆
        array (t := i32) h.last_learned (List.replicate 16 0xFFFFFFFF#32) ⋆ R) m' →
      Q () m'

/-- Small-footprint `FullHdr` contract for `kissat_zero_tables_part2(h)`. -/
@[expose] def kissatZeroTables2Spec : Spec [i64] [] := fun (hp, ()) m Q _ =>
  ∃ (h : FullHdr) (mrk ph ptgt pbst wbst : List (BitVec 8))
    (fl lvl rsns hpa pos qp qn qs ftrl fdec : List (BitVec 32))
    (sc sig : List (BitVec 64)) (R : Mem 64 → Prop),
    let mx := h.max_vars.toNat
    mx < 2 * dimacsBound ∧
    mrk.length = mx ∧ ph.length = mx ∧ ptgt.length = mx ∧ pbst.length = mx ∧
    wbst.length = mx ∧ fl.length = mx ∧ lvl.length = mx ∧ rsns.length = mx ∧
    hpa.length = mx ∧ pos.length = mx ∧ qp.length = mx ∧ qn.length = mx ∧
    qs.length = mx ∧ ftrl.length = mx + 1 ∧ fdec.length = mx + 1 ∧
    sc.length = mx ∧ sig.length = mx ∧
    (Eq (h.At hp) ⋆ array (t := i8) h.mark mrk ⋆ array (t := i8) h.phases ph ⋆
      array (t := i8) h.phases_target ptgt ⋆ array (t := i8) h.phases_best pbst ⋆
      array (t := i8) h.walk_best wbst ⋆ array (t := i32) h.flags fl ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.heap hpa ⋆ array (t := i32) h.pos pos ⋆
      array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
      array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.frame_trail ftrl ⋆
      array (t := i32) h.frame_dec fdec ⋆ array64 h.score sc ⋆
      array64 h.sim_sig sig ⋆ R) m ∧
    ∀ m',
      (Eq (h.At hp) ⋆ array (t := i8) h.mark (List.replicate mx 0#8) ⋆
        array (t := i8) h.phases (List.replicate mx 0#8) ⋆
        array (t := i8) h.phases_target (List.replicate mx 0#8) ⋆
        array (t := i8) h.phases_best (List.replicate mx 0#8) ⋆
        array (t := i8) h.walk_best (List.replicate mx 1#8) ⋆
        array (t := i32) h.flags (List.replicate mx 0#32) ⋆
        array (t := i32) h.level (List.replicate mx 0#32) ⋆
        array (t := i32) h.reason (List.replicate mx 0xFFFFFFFF#32) ⋆
        array (t := i32) h.heap (List.replicate mx 0#32) ⋆
        array (t := i32) h.pos (List.replicate mx 0xFFFFFFFF#32) ⋆
        array (t := i32) h.q_prev (List.replicate mx 0xFFFFFFFF#32) ⋆
        array (t := i32) h.q_next (List.replicate mx 0xFFFFFFFF#32) ⋆
        array (t := i32) h.q_stamp (List.replicate mx 0#32) ⋆
        array (t := i32) h.frame_trail (List.replicate (mx + 1) 0#32) ⋆
        array (t := i32) h.frame_dec (List.replicate (mx + 1) 0xFFFFFFFF#32) ⋆
        array64 h.score (List.replicate mx 0#64) ⋆
        array64 h.sim_sig (List.replicate mx 0#64) ⋆ R) m' → Q () m'

/-- Small-footprint `FullHdr` contract for `kissat_init_ptrs(h, hdr_addr, max_v)`. -/
@[expose] def kissatInitPtrsSpec : Spec [i64, i64, i64] [] :=
  fun (hp, hdr_addr, max_v, ()) m Q _ =>
    ∃ (hd : FullHdr) (R : Mem 64 → Prop),
      max_v.toNat < 2 * dimacsBound ∧
      (Eq (hd.At hp) ⋆ R) m ∧
      ∀ m', (Eq ((initPtrsUpd hd hdr_addr max_v.toNat).At hp) ⋆ R) m' → Q () m'

/-- Small-footprint `FullHdr` contract for `kissat_init_header(h, mv, max_v, fuel)`. -/
@[expose] def kissatInitHeaderSpec : Spec [i64, i64, i64, i64] [] :=
  fun (hp, mv, max_v, fuel, ()) m Q _ =>
    ∃ (hd : FullHdr) (R : Mem 64 → Prop),
      (Eq (hd.At hp) ⋆ R) m ∧
      ∀ m', (Eq ((initHeaderUpd hd mv max_v fuel).At hp) ⋆ R) m' → Q () m'

/-- Small-footprint contract for `kissat_calc_max_vars(avail, mv, nc, f0)`. -/
@[expose] def kissatCalcMaxVarsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (avail, mv, nc, f0, ()) m Q _ =>
    mv.toNat < dimacsBound ∧ nc.toNat < dimacsBound ∧
    f0.toNat = fullFixedBytes mv.toNat ∧ f0.toNat + nc.toNat * 40 + 136 ≤ avail.toNat ∧
    ∀ r : BitVec 64, mv.toNat ≤ r.toNat → r.toNat < 2 * dimacsBound →
      fullFixedBytes r.toNat + nc.toNat * 40 + 136 ≤ avail.toNat → Q (r, ()) m

/-- Small-footprint contract for `kissat_calc_extend_cap(rem)`. -/
@[expose] def kissatCalcExtendCapSpec : Spec [i64] [i64] := fun (rem, ()) m Q _ =>
  ∀ r : BitVec 64, r.toNat ≤ 4194304 → (rem.toNat < 8192 → r = 0#64) →
    4 * r.toNat ≤ rem.toNat / 8 → Q (r, ()) m

/-- Small-footprint contract for `kissat_calc_scratch_cap(rem)`. -/
@[expose] def kissatCalcScratchCapSpec : Spec [i64] [i64] := fun (rem, ()) m Q _ =>
  ∀ r : BitVec 64, r.toNat ≤ 67108864 → (rem.toNat < 8192 → r = 0#64) →
    4 * r.toNat ≤ rem.toNat / 4 → Q (r, ()) m

/-- Small-footprint `FullHdr` contract for `kissat_init_arenas(h, hdr_addr, max_v, avail_dyn)`. -/
@[expose] def kissatInitArenasSpec : Spec [i64, i64, i64, i64] [] :=
  fun (hp, hdr_addr, max_v, avail_dyn, ()) m Q _ =>
    ∃ (hd : FullHdr) (R : Mem 64 → Prop),
      max_v.toNat < 2 * dimacsBound ∧
      hd.delayed_cap.toNat < dimacsBound ∧
      hd.extend_cap.toNat < dimacsBound ∧
      (Eq (hd.At hp) ⋆ R) m ∧
      ∀ m',
        (Eq ((initArenasUpd hd hdr_addr max_v.toNat avail_dyn.toNat).At hp) ⋆ R) m' →
        Q () m'

/-- Small-footprint contract for `kissat_init_state_impl(cnf_ptr, cend, hdr_addr, avail, fuel)`. -/
@[expose] def kissatInitStateImplSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (cnf_ptr, cend, hdr_addr, avail, fuel, ()) m Q _ =>
    ∃ (cnfBytes : List UInt8) (R : Mem 64 → Prop),
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      hdr_addr.toNat + avail.toNat < 2 ^ 64 ∧
      1152 ≤ avail.toNat ∧
      (bytes cnf_ptr cnfBytes ⋆ region hdr_addr avail.toNat ⋆ R) m ∧
      (∀ m', (bytes cnf_ptr cnfBytes ⋆ region hdr_addr avail.toNat ⋆ R) m' →
        (∀ mv nc rest, parseHeader cnfBytes = some (mv, nc, rest) →
          initAvailInsufficient avail.toNat mv nc) →
        Q (false, ()) m') ∧
      (∀ (hd : FullHdr)
          (a : InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
            hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
          (j : Nat) (rest : List UInt8) (m' : Mem 64),
        InitStateHdrOk hd hdr_addr avail.toNat cnf_ptr cnfBytes j rest fuel →
        (bytes cnf_ptr cnfBytes ⋆ Eq (hd.At hdr_addr) ⋆
          initStateArrsMem hd avail.toNat a ⋆ R) m' →
        Q (true, ()) m')

/-- Small-footprint contract for `kissat_init_state(cnf_ptr, cend, hdr_addr, avail, fuel)`. -/
abbrev kissatInitStateSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  kissatInitStateImplSpec

/-- Spatial footprint of `kissat_init_fresh_variable(h, fv)`. -/
@[expose] def initFreshVarMem (p : BitVec 64) (h : FullHdr)
    (vals mrk ph ptgt pbst wbst : List (BitVec 8))
    (fl lvl rsns wvec qp qn qs hp ps gu : List (BitVec 32))
    (sc : List (BitVec 64)) : Mem 64 → Prop :=
  Eq (h.At p) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.mark mrk ⋆
  array (t := i8) h.phases ph ⋆ array (t := i8) h.phases_target ptgt ⋆
  array (t := i8) h.phases_best pbst ⋆ array (t := i8) h.walk_best wbst ⋆
  array (t := i32) h.flags fl ⋆ array (t := i32) h.level lvl ⋆
  array (t := i32) h.reason rsns ⋆ array (t := i32) h.watch_vec wvec ⋆
  array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
  array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.heap hp ⋆
  array (t := i32) h.pos ps ⋆ array (t := i32) h.glue_used gu ⋆ array64 h.score sc

/-- Small-footprint contract for `kissat_init_fresh_variable(h, fv)`: initializes literal
values, marks, phases, flags, level, reason, watch buckets, VMTF queue links, marks `fv << 1`
in `glue_used`, and pushes `fv` onto the VSIDS heap when `h.stable ≠ 0`. -/
@[expose] def kissatInitFreshVariableSpec : Spec [i64, i32] [] :=
  fun (p, fv, ()) m Q _ =>
    ∃ (h : FullHdr) (vals mrk ph ptgt pbst wbst : List (BitVec 8))
      (fl lvl rsns wvec qp qn qs hp ps gu : List (BitVec 32))
      (sc : List (BitVec 64)) (R : Mem 64 → Prop),
      h.cur_vars.toNat < 2 ^ 32 ∧ fv.toNat < h.cur_vars.toNat ∧
      2 * h.cur_vars.toNat ≤ vals.length ∧ 4 * h.cur_vars.toNat ≤ wvec.length ∧
      h.cur_vars.toNat ≤ mrk.length ∧ h.cur_vars.toNat ≤ ph.length ∧
      h.cur_vars.toNat ≤ ptgt.length ∧ h.cur_vars.toNat ≤ pbst.length ∧
      h.cur_vars.toNat ≤ wbst.length ∧ h.cur_vars.toNat ≤ fl.length ∧
      h.cur_vars.toNat ≤ lvl.length ∧ h.cur_vars.toNat ≤ rsns.length ∧
      h.cur_vars.toNat ≤ qp.length ∧ h.cur_vars.toNat ≤ qn.length ∧
      h.cur_vars.toNat ≤ qs.length ∧ h.cur_vars.toNat ≤ hp.length ∧
      h.cur_vars.toNat ≤ ps.length ∧ gu.length = 64 ∧ h.cur_vars.toNat ≤ sc.length ∧
      (initFreshVarMem p h vals mrk ph ptgt pbst wbst fl lvl rsns wvec qp qn qs hp ps gu sc ⋆
        R) m ∧
      ∀ unass' hl' qf' ql' vals' mrk' ph' ptgt' pbst' wbst'
        fl' lvl' rsns' wvec' qp' qn' qs' hp' ps' gu' sc' m',
        let h' := (((h.set_unassigned unass').set_heap_len hl').set_q_first qf').set_q_last ql'
        vals'.length = vals.length → mrk'.length = mrk.length → ph'.length = ph.length →
        ptgt'.length = ptgt.length → pbst'.length = pbst.length → wbst'.length = wbst.length →
        fl'.length = fl.length → lvl'.length = lvl.length → rsns'.length = rsns.length →
        wvec'.length = wvec.length → qp'.length = qp.length → qn'.length = qn.length →
        qs'.length = qs.length → hp'.length = hp.length → ps'.length = ps.length →
        gu'.length = 64 → gu'[23]? = gu[23]? → sc'.length = sc.length →
        vals'[2 * fv.toNat]?.getD 1#8 = 0#8 →
        vals'[2 * fv.toNat + 1]?.getD 1#8 = 0#8 →
        (∀ l < vals.length, l / 2 ≠ fv.toNat → vals'[l]? = vals[l]?) →
        mrk'[fv.toNat]?.getD 1#8 = 0#8 →
        (∀ v < mrk.length, v ≠ fv.toNat → mrk'[v]? = mrk[v]?) →
        lvl'[fv.toNat]?.getD 1#32 = 0#32 →
        (∀ v < lvl.length, v ≠ fv.toNat → lvl'[v]? = lvl[v]?) →
        rsns'[fv.toNat]?.getD 0#32 = 0xFFFFFFFF#32 →
        (∀ v < rsns.length, v ≠ fv.toNat → rsns'[v]? = rsns[v]?) →
        (∀ k < 4, wvec'[4 * fv.toNat + k]?.getD 1#32 = 0#32) →
        (∀ i < wvec.length, i / 4 ≠ fv.toNat → wvec'[i]? = wvec[i]?) →
        (initFreshVarMem p h' vals' mrk' ph' ptgt' pbst' wbst'
          fl' lvl' rsns' wvec' qp' qn' qs' hp' ps' gu' sc' ⋆ R) m' →
        Q () m'

/-- Small-footprint contract for `kissat_classify(h)`: reads `h.num_binary` and `h.num_irred`
and updates bit `1` (`bigbig`) of `watermark4` in `M6HdrExt`. -/
@[expose] def kissatClassifySpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (hd : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ (Eq (hd.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      let clauses := hd.num_binary + hd.num_irred
      let bigbig : Bool :=
        (100000#64).ult clauses && (clauses * 990#64).ule (hd.num_binary * 1000#64)
      let wm4 := wm4Read ext
      let wm4' := if bigbig then wm4 ||| 2#64 else wm4 &&& ~~~2#64
      ∀ ext' m',
        ext' = wm4Write ext wm4' →
        (Eq (hd.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q () m'

/-- Canonical `14`-row `SpecEntry` table matching `Src.Internal.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_zero_tables_part1", [i64], [], kissatZeroTables1Spec, true⟩
  , ⟨"kissat_zero_tables_part2", [i64], [], kissatZeroTables2Spec, true⟩
  , ⟨"kissat_fixed_bytes", [i64], [i64], kissatFixedBytesSpec, true⟩
  , ⟨"kissat_init_ptrs", [i64, i64, i64], [], kissatInitPtrsSpec, true⟩
  , ⟨"kissat_init_header", [i64, i64, i64, i64], [], kissatInitHeaderSpec, true⟩
  , ⟨"kissat_calc_max_vars", [i64, i64, i64, i64], [i64], kissatCalcMaxVarsSpec, true⟩
  , ⟨"kissat_calc_extend_cap", [i64], [i64], kissatCalcExtendCapSpec, true⟩
  , ⟨"kissat_calc_scratch_cap", [i64], [i64], kissatCalcScratchCapSpec, true⟩
  , ⟨"kissat_init_arenas", [i64, i64, i64, i64], [], kissatInitArenasSpec, true⟩
  , ⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool], kissatInitStateImplSpec, true⟩
  , ⟨"kissat_init_state", [i64, i64, i64, i64, i64], [.bool], kissatInitStateSpec, true⟩
  , ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64], kissatInitWorkspaceSpec, true⟩
  , ⟨"kissat_init_fresh_variable", [i64, i32], [], kissatInitFreshVariableSpec, true⟩
  , ⟨"kissat_classify", [i64], [], kissatClassifySpec, true⟩ ]

/-- Full-array variant of `Spec.Internal.specs` (replaces `kissat_init_workspace` row with
`kissatInitWorkspaceFullSpec`, keeping `Spec.Internal.specs` unchanged for `Cec`/`Proof/`). -/
@[expose] def fullSpecs : List SpecEntry :=
  [ ⟨"kissat_zero_tables_part1", [i64], [], kissatZeroTables1Spec, true⟩
  , ⟨"kissat_zero_tables_part2", [i64], [], kissatZeroTables2Spec, true⟩
  , ⟨"kissat_fixed_bytes", [i64], [i64], kissatFixedBytesSpec, true⟩
  , ⟨"kissat_init_ptrs", [i64, i64, i64], [], kissatInitPtrsSpec, true⟩
  , ⟨"kissat_init_header", [i64, i64, i64, i64], [], kissatInitHeaderSpec, true⟩
  , ⟨"kissat_calc_max_vars", [i64, i64, i64, i64], [i64], kissatCalcMaxVarsSpec, true⟩
  , ⟨"kissat_calc_extend_cap", [i64], [i64], kissatCalcExtendCapSpec, true⟩
  , ⟨"kissat_calc_scratch_cap", [i64], [i64], kissatCalcScratchCapSpec, true⟩
  , ⟨"kissat_init_arenas", [i64, i64, i64, i64], [], kissatInitArenasSpec, true⟩
  , ⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool], kissatInitStateImplSpec, true⟩
  , ⟨"kissat_init_state", [i64, i64, i64, i64, i64], [.bool], kissatInitStateSpec, true⟩
  , ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64], kissatInitWorkspaceFullSpec, true⟩
  , ⟨"kissat_init_fresh_variable", [i64, i32], [], kissatInitFreshVariableSpec, true⟩
  , ⟨"kissat_classify", [i64], [], kissatClassifySpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Internal
