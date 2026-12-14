/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base
public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Ref.Sweep
public import LeanQbe.T.Logic.CanonicalEnv
public import Std.Internal.Sat.CNF.Basic

/-!
# Shared Predicates & Layout Constants for `Spec.Definition` (`Spec.Definition.Base`)

Canonical `FullMem`-free vocabulary for `Src/Definition.lean` (`26` functions):
- M7 fallback K6 slab constants (`k6Base`, `k6Fixed`, `kh*`, `k6Cl*`) and `K6BufOk`.
- Fidelity K6 scratch-window constants (`fidK6Base`, `fkh*`, `m7*`, `m8*`), `fidK6MaxV`,
  and `FidK6BufOk`.
- Array footprints (`defExtractArrs`, `defUnitArrs`, `defGatesArrs`, `defGateCallArrs`,
  `defAssignArrs`), `DefHdrBounds`, `DefArrLensOk`, `TmkZeroArr`.
- Semantic BVE entry / level-0 value predicates (`DefEntryOk` extending `Spec.Gates.GateEntryOk`,
  `DefValsOk`) and the witness-free transition closure `DefUnitExt`.

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero theorems, zero `: Spec`
declarations.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates

/-! ## 1. M7 Fallback K6 Slab Constants & `K6BufOk` -/

/-- Base offset of the M7 fallback K6 micro-solver slab inside `scratch_buf`. -/
@[expose] def k6Base : Nat := 1096

/-- Fixed prefix length of the M7 fallback K6 `u32 *k` slab before its clause arena. -/
@[expose] def k6Fixed : Nat := 2912

@[expose] def khNv : Nat := 0
@[expose] def khNc : Nat := 1
@[expose] def khOrigNc : Nat := 2
@[expose] def khLvl : Nat := 3
@[expose] def khProp : Nat := 4
@[expose] def khTrlEnd : Nat := 5
@[expose] def khUnass : Nat := 6
@[expose] def khIncons : Nat := 7
@[expose] def khQfirst : Nat := 8
@[expose] def khQlast : Nat := 9
@[expose] def khQsearch : Nat := 10
@[expose] def khQstamp : Nat := 11
@[expose] def khTicks : Nat := 12
@[expose] def khTickLim : Nat := 13
@[expose] def khAlen : Nat := 14
@[expose] def khAcap : Nat := 15
@[expose] def khNana : Nat := 16
@[expose] def khNkl : Nat := 17
@[expose] def khNres : Nat := 18
@[expose] def khNunits : Nat := 19
@[expose] def khOpen : Nat := 20
@[expose] def khPhase : Nat := 21

@[expose] def k6ClOff : Nat := 1888
@[expose] def k6ClMeta : Nat := 2144
@[expose] def k6ClAux : Nat := 2400

/-- Length of the `FullHdr` trailing `u64` word array starting at `h + 32`. -/
@[expose] def hdrTailLen : Nat := 140

/-- Word index of `FullHdr.fuel` inside the `140`-word tail array starting at `h + 32`. -/
@[expose] def hdrFuelIdx : Nat := 17

/-- Structural and arena safety invariant on the M7 K6 micro-solver `u32 *k` slab. -/
@[expose] def K6BufOk (slab : List (BitVec 32)) : Prop :=
  let nc := slab[khNc]?.getD 0#32
  let alen := slab[khAlen]?.getD 0#32
  let acap := slab[khAcap]?.getD 0#32
  2912 + acap.toNat ≤ slab.length ∧ slab.length < 2 ^ 28 ∧
  nc.toNat ≤ 256 ∧ alen.toNat ≤ acap.toNat ∧
  ∀ cid < nc.toNat,
    let off := (slab[1888 + cid]?.getD 0#32).toNat
    let cm := slab[2144 + cid]?.getD 0#32
    let sz := (cm &&& 0xFFFF#32).toNat
    let aux := (slab[2400 + cid]?.getD 0#32).toNat
    off + sz ≤ acap.toNat ∧ ((cm &&& 0x40000000#32) ≠ 0#32 → off + sz + aux ≤ acap.toNat)

/-! ## 2. Fidelity K6 & BVE Scratch Window Constants, `fidK6MaxV`, & `FidK6BufOk` -/

@[expose] def m7NegOff : Nat := 512
@[expose] def m7PosMask : Nat := 1024
@[expose] def m7NegMask : Nat := 1040
@[expose] def m7GfIdx : Nat := 1056
@[expose] def m7RgIdx : Nat := 1057
@[expose] def m7MinCap : Nat := 1088
@[expose] def m7DefMinCap : Nat := 8192

@[expose] def m8NegOff : Nat := 2001
@[expose] def m8PosMask : Nat := 4002
@[expose] def m8NegMask : Nat := 4066
@[expose] def m8GfIdx : Nat := 4130
@[expose] def m8RgIdx : Nat := 4131
@[expose] def m8MinCap : Nat := 16384

@[expose] def fidK6Base : Nat := 4192
@[expose] def fidK6HdrEnd : Nat := 4224
@[expose] def fidK6MinLen : Nat := 16256
@[expose] def fidK6MinScr : Nat := 16384
@[expose] def fidK6MaxVCap : Nat := 8192

@[expose] def fkhInitCnt : Nat := 4188
@[expose] def fkhGenLo : Nat := 4189
@[expose] def fkhGenHi : Nat := 4190
@[expose] def fkhNv : Nat := 4192
@[expose] def fkhNc : Nat := 4193
@[expose] def fkhOrigNc : Nat := 4194
@[expose] def fkhLvl : Nat := 4195
@[expose] def fkhProp : Nat := 4196
@[expose] def fkhTrlEnd : Nat := 4197
@[expose] def fkhUnass : Nat := 4198
@[expose] def fkhIncons : Nat := 4199
@[expose] def fkhQfirst : Nat := 4200
@[expose] def fkhQlast : Nat := 4201
@[expose] def fkhQsearch : Nat := 4202
@[expose] def fkhQstamp : Nat := 4203
@[expose] def fkhTicks : Nat := 4204
@[expose] def fkhTickLim : Nat := 4205
@[expose] def fkhAlen : Nat := 4206
@[expose] def fkhAcap : Nat := 4207
@[expose] def fkhNana : Nat := 4208
@[expose] def fkhNkl : Nat := 4209
@[expose] def fkhNres : Nat := 4210
@[expose] def fkhNunits : Nat := 4211
@[expose] def fkhOpen : Nat := 4212
@[expose] def fkhPhase : Nat := 4213
@[expose] def fkhMaxV : Nat := 4214
@[expose] def fkhMaxCl : Nat := 4215
@[expose] def fkhMaxOrig : Nat := 4216

/-- Dynamic K6 variable capacity inside `scratch_buf[4192..)` (`[256, 8192]`, mult of `64`). -/
@[expose] def fidK6MaxV (cap : Nat) : Nat :=
  if cap < 16384 then 0
  else if 524288 ≤ cap then 8192
  else
    let raw := ((cap - 4224) / 64) / 64 * 64
    max 256 (min 8192 raw)

/-- Dynamic structural and arena bounds invariant for fidelity K6 inside `scr[4192..)`. -/
@[expose] def FidK6BufOk (scr : List (BitVec 32)) : Prop :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nc := (scr[fkhNc]?.getD 0#32).toNat
  let alen := (scr[fkhAlen]?.getD 0#32).toNat
  let acap := (scr[fkhAcap]?.getD 0#32).toNat
  256 ≤ mv ∧ mv ≤ 8192 ∧
  4224 + 47 * mv + acap ≤ scr.length ∧ scr.length < 2 ^ 30 ∧
  nc ≤ 4 * mv ∧ alen ≤ acap ∧
  ∀ cid < nc,
    let off := (scr[4224 + 29 * mv + cid]?.getD 0#32).toNat
    let cm := scr[4224 + 33 * mv + cid]?.getD 0#32
    let sz := (cm &&& 0xFFFF#32).toNat
    let aux := (scr[4224 + 37 * mv + cid]?.getD 0#32).toNat
    off + sz ≤ acap ∧ ((cm &&& 0x40000000#32) ≠ 0#32 → off + sz + aux ≤ acap)

/-! ## 3. Array Footprints, Header Bounds, & `TmkZeroArr` -/

/-- Zero-initialized `tarjan_mark[0 ..< nv)` invariant over the raw `tarjan_mark` array. -/
@[expose] def TmkZeroArr (tmk : List (BitVec 32)) (nv : Nat) : Prop :=
  ∀ v < nv, tmk[v]?.getD 0#32 = 0#32

/-- Exact `6`-array footprint of `kissat_def_kitten_extract_and_solve`. -/
@[expose] def defExtractArrs : List ArrayFieldTag :=
  [.values, .tmp_lits, .arena, .wsort, .tarjan_mark, .scratch_buf]

/-- Exact `13`-array footprint of level-0 `kissat_assign_at_level`. -/
@[expose] def defAssignArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .phases,
   .q_prev, .q_next, .q_stamp, .heap, .pos, .score]

/-- Exact `4`-array footprint of framed syntactic gate extractors (`Deps`). -/
@[expose] def defGateCallArrs : List ArrayFieldTag :=
  [.values, .lit_mark, .arena, .scratch_buf]

/-- Exact `19`-array footprint of `kissat_def_certify_unit` and `kissat_find_definition_dir`. -/
@[expose] def defUnitArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .q_prev, .q_next, .q_stamp, .heap,
   .pos, .score, .tmp_lits, .arena, .phases, .wsort, .tarjan_mark, .glue_used, .scratch_buf]

/-- Exact `20`-array footprint of `kissat_find_gates_dir` base (adds `lit_mark` for gate
extractors). -/
@[expose] def defGatesArrs : List ArrayFieldTag :=
  .lit_mark :: defUnitArrs

/-- Exact `24`-array footprint of `kissat_find_gates_dir` in V2
(`defGatesArrs` + BVE watch/work arrays `watch_vec`, `watch_stk`, `work_stk1`, `sim_sig`). -/
@[expose] def defGatesM8Arrs : List ArrayFieldTag :=
  defGatesArrs ++ [.watch_vec, .watch_stk, .work_stk1, .sim_sig]

/-- Expected element length of each `ArrayFieldTag` touched by `Definition`. -/
@[expose] def defArrLen (h : FullHdr) : ArrayFieldTag → Nat
  | .values | .lit_mark | .wsort | .work_stk1 | .tarjan_mark => 2 * h.max_vars.toNat
  | .watch_vec => 4 * h.max_vars.toNat
  | .arena => h.arena_cap.toNat
  | .watch_stk => h.wcap.toNat
  | .glue_used => 64
  | .scratch_buf => h.scratch_cap.toNat
  | _ => h.max_vars.toNat

/-- Every array tag `a ∈ as` has its expected length determined by `h.cfg`. -/
@[expose] def DefArrLensOk (h : FullHdr) (as : List ArrayFieldTag) (vs : ArrVals) : Prop :=
  ∀ a ∈ as, (vs a).length = defArrLen h a

/-- Witness-free level-0 header geometry bounds required by Definition entrypoints. -/
structure DefHdrBounds (h : FullHdr) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  cur_level_zero : h.cur_level = 0#64
  dense_mode_nz : h.dense_mode ≠ 0#64

/-! ## 4. Witness-Free Semantic Entry/Value Predicates & `DefUnitExt` -/

/-- Decoded literal list of an arena clause at offset `cr`. -/
@[expose] def defArenaClauseLits (ar : List (BitVec 32)) (cr : Nat) : List Nat :=
  let sz := (ar[cr + 2]?.getD 0#32).toNat
  ((ar.drop (cr + 3)).take sz).map BitVec.toNat

/-- Semantic BVE occurrence entry predicate extending G1's `Spec.Gates.GateEntryOk` with clause
entailment from the ghost formula `F` (witness-free). -/
@[expose] def DefEntryOk (F : List (List Nat)) (ar : List (BitVec 32)) (nv lit : Nat)
    (w : BitVec 32) : Prop :=
  GateEntryOk ar nv w ∧
  if (w &&& 0x80000000#32) ≠ 0#32 then
    (cnfOfClauses F).EntailsClause (cnfClause [lit, (w &&& 0x7FFFFFFF#32).toNat])
  else
    (cnfOfClauses F).EntailsClause (cnfClause (defArenaClauseLits ar w.toNat))

/-- Witness-free level-0 value-array soundness predicate over `vals` against ghost formula `F`. -/
@[expose] def DefValsOk (F : List (List Nat)) (nv trail_end : Nat) (vals : List (BitVec 8)) :
    Prop :=
  (∀ l < 2 * nv,
    let v := vals[l]?.getD 0#8
    v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) ∧
  (∀ l < 2 * nv, vals[l]?.getD 0#8 = 1#8 → (cnfOfClauses F).EntailsClause (cnfClause [l])) ∧
  (∀ l < 2 * nv, vals[l]?.getD 0#8 = 0xFF#8 →
    (cnfOfClauses F).EntailsClause (cnfClause [l ^^^ 1])) ∧
  (∀ l < 2 * nv, vals[l]?.getD 0#8 = 0#8 → trail_end < nv)

/-- Single witness-free array-level state transition performed by Definition / BVE gate functions:
- `assignL0`: level-0 assignment of an entailed unassigned literal (mirrors
  `assignLvl0_preserves_denseInvW`).
- `setInconsistent`: sets `h.inconsistent = 1#64` when an entailed literal is already false
  (mirrors `m6_denseInvW_set_inconsistent`).
- `workScr`: updates only scratch/work arrays (`tmp_lits`, `wsort`, `tarjan_mark`, `glue_used`,
  `scratch_buf`) and/or decrements `h.fuel`.
- `litMarkScr`: (only when `allowLm = true`) updates `lit_mark` (kept clear) and `scratch_buf`
  (gate extractor transitions). -/
inductive DefUnitStep (F : List (List Nat)) (allowLm : Bool) :
    (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop where
  | assignL0 {h : FullHdr} {vs : ArrVals} (lit : BitVec 32)
      (flags' qp' qn' qs' hp' ps' : List (BitVec 32))
      (sc' : List (BitVec 64)) (phases' : List (BitVec 8))
      (unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64)
      (hlit : lit.toNat < 2 * h.cur_vars.toNat)
      (hun : vs.values[lit.toNat]?.getD 0#8 = 0#8)
      (hent : (cnfOfClauses F).EntailsClause (cnfClause [lit.toNat]))
      (hfl : flags'.length = h.max_vars.toNat)
      (hqp : qp'.length = h.max_vars.toNat)
      (hqn : qn'.length = h.max_vars.toNat)
      (hqs : qs'.length = h.max_vars.toNat)
      (hhp : hp'.length = h.max_vars.toNat)
      (hps : ps'.length = h.max_vars.toNat)
      (hsc : sc'.length = h.max_vars.toNat)
      (hph : phases'.length = h.max_vars.toNat) :
      DefUnitStep F allowLm (h, vs)
        ((((((((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed
          unfl').set_q_search_idx qsi').set_q_search_stamp qss').set_q_first qf').set_q_last
          ql').set_heap_len hl',
         { vs with
           values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
           flags := flags'
           level := vs.level.set (lit.toNat / 2) 0#32
           reason := vs.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
           trail := vs.trail.set h.trail_end.toNat lit
           trail_pos := vs.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)
           phases := phases'
           q_prev := qp'
           q_next := qn'
           q_stamp := qs'
           heap := hp'
           pos := ps'
           score := sc' })
  | setInconsistent {h : FullHdr} {vs : ArrVals} (lit : BitVec 32)
      (hlit : lit.toNat < 2 * h.cur_vars.toNat)
      (hfalse : vs.values[lit.toNat]?.getD 0#8 = 0xFF#8)
      (hent : (cnfOfClauses F).EntailsClause (cnfClause [lit.toNat])) :
      DefUnitStep F allowLm (h, vs) (h.set_inconsistent 1#64, vs)
  | workScr {h : FullHdr} {vs : ArrVals} (fuel' : BitVec 64)
      (tmp' wsort' tmk' gu' scr' : List (BitVec 32))
      (hfuel : fuel'.toNat ≤ h.fuel.toNat)
      (htmp : tmp'.length = h.max_vars.toNat)
      (hwsort : wsort'.length = 2 * h.max_vars.toNat)
      (htmk : tmk'.length = 2 * h.max_vars.toNat)
      (hgu : gu'.length = 64)
      (hscr : scr'.length = h.scratch_cap.toNat)
      (hgu23 : gu'[23]? = vs.glue_used[23]?) :
      DefUnitStep F allowLm (h, vs)
        (h.set_fuel fuel',
         { vs with
           tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk',
           glue_used := gu', scratch_buf := scr' })
  | litMarkScr {h : FullHdr} {vs : ArrVals}
      (lm' : List (BitVec 8)) (scr' : List (BitVec 32))
      (hallow : allowLm = true)
      (hlm_len : lm'.length = 2 * h.max_vars.toNat)
      (hlm_clr : LitMarkClear lm')
      (hscr : scr'.length = h.scratch_cap.toNat) :
      DefUnitStep F allowLm (h, vs)
        (h, { vs with lit_mark := lm', scratch_buf := scr' })

/-- Reflexive-transitive closure of `DefUnitStep F allowLm`: array-level postcondition relation
for the witness-bearing Definition functions (`allowLm = false` for `defUnitArrs`, `true` for
`defGatesArrs`). -/
inductive DefUnitExt (F : List (List Nat)) (allowLm : Bool) :
    (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop where
  | refl (st : FullHdr × ArrVals) : DefUnitExt F allowLm st st
  | tail {st1 st2 st3 : FullHdr × ArrVals} :
      DefUnitExt F allowLm st1 st2 → DefUnitStep F allowLm st2 st3 → DefUnitExt F allowLm st1 st3

/-- Header bounds required by V2 `kissat_find_gates_dir`
(extends `DefHdrBounds` with watch-stack bounds and M8 scratch capacity). -/
structure DefGatesM8Bounds (h : FullHdr) : Prop where
  hdr : DefHdrBounds h
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  m8_cap : m8MinCap ≤ h.scratch_cap.toNat

/-- Non-overlapping arena clause-body invariant for non-binary occurrence entries in
`scr[0 ..< np)` and `scr[m8NegOff ..< m8NegOff + nn)`. -/
@[expose] def DefNonBinDisjoint (scr ar : List (BitVec 32)) (np nn : Nat) : Prop :=
  ∀ cr, ScrMaskNonBinBoth scr np nn cr →
    ¬ ScrMaskNonBinBoth scr np nn (cr + 2) ∧
    ∀ k < (ar[cr + 2]?.getD 0#32).toNat, ¬ ScrMaskNonBinBoth scr np nn (cr + 3 + k)

/-- Single witness-free transition performed by V2 `kissat_find_gates_dir`:
either a `DefUnitStep F true` transition or a `bve_elim_clause` step marking non-binary
occurrence clauses from `scr0` garbage and updating `flags`/`work_stk1`/`sim_sig`/heap length. -/
inductive DefGatesM8Step (F : List (List Nat)) (np nn : Nat) (scr0 : List (BitVec 32)) :
    (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop where
  | unit {st1 st2 : FullHdr × ArrVals} :
      DefUnitStep F true st1 st2 → DefGatesM8Step F np nn scr0 st1 st2
  | bveElim {h h' : FullHdr} {vs vs' : ArrVals} :
      GatesBveHdrRel h h' →
      vs'.values = vs.values → vs'.level = vs.level → vs'.reason = vs.reason →
      vs'.trail = vs.trail → vs'.trail_pos = vs.trail_pos → vs'.phases = vs.phases →
      vs'.tmp_lits = vs.tmp_lits → vs'.wsort = vs.wsort → vs'.tarjan_mark = vs.tarjan_mark →
      vs'.glue_used = vs.glue_used → vs'.watch_vec = vs.watch_vec →
      vs'.watch_stk = vs.watch_stk → vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
      vs'.q_prev = vs.q_prev → vs'.q_next = vs.q_next →
      vs'.heap = vs.heap → vs'.pos = vs.pos →
      vs'.lit_mark.length = vs.lit_mark.length → LitMarkClear vs'.lit_mark →
      BveFlagsRel vs.values vs.flags vs'.flags →
      GateClausesMarkedGarb (ScrMaskNonBinBoth scr0 np nn) vs.arena vs'.arena →
      vs'.work_stk1.length = 2 * h.max_vars.toNat →
      vs'.sim_sig.length = h.max_vars.toNat →
      vs'.scratch_buf.length = vs.scratch_buf.length →
      (∀ i < np, vs'.scratch_buf[i]? = scr0[i]?) →
      (∀ j < nn, vs'.scratch_buf[m8NegOff + j]? = scr0[m8NegOff + j]?) →
      (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
      DefGatesM8Step F np nn scr0 (h, vs) (h', vs')

/-- Reflexive-transitive closure of `DefGatesM8Step F np nn scr0`. -/
inductive DefGatesM8Ext (F : List (List Nat)) (np nn : Nat) (scr0 : List (BitVec 32)) :
    (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop where
  | refl (st : FullHdr × ArrVals) : DefGatesM8Ext F np nn scr0 st st
  | tail {st1 st2 st3 : FullHdr × ArrVals} :
      DefGatesM8Ext F np nn scr0 st1 st2 →
      DefGatesM8Step F np nn scr0 st2 st3 →
      DefGatesM8Ext F np nn scr0 st1 st3

/-! ## 5. Semantic Core-Soundness Predicates for Embedded Kitten (`DefK6Inv`) -/

@[expose] def dk6Off (scr : List (BitVec 32)) (cid : Nat) : Nat :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  (scr[4224 + 29 * mv + cid]?.getD 0#32).toNat

@[expose] def dk6Meta (scr : List (BitVec 32)) (cid : Nat) : BitVec 32 :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  scr[4224 + 33 * mv + cid]?.getD 0#32

@[expose] def dk6Sz (scr : List (BitVec 32)) (cid : Nat) : Nat :=
  (dk6Meta scr cid &&& 0xFFFF#32).toNat

@[expose] def dk6Aux (scr : List (BitVec 32)) (cid : Nat) : Nat :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  (scr[4224 + 37 * mv + cid]?.getD 0#32).toNat

@[expose] def dk6IsLrn (scr : List (BitVec 32)) (cid : Nat) : Prop :=
  (dk6Meta scr cid &&& 0x40000000#32) ≠ 0#32

@[expose] def dk6IsCore (scr : List (BitVec 32)) (cid : Nat) : Prop :=
  (dk6Meta scr cid &&& 0x80000000#32) ≠ 0#32

@[expose] def dk6Lit (scr : List (BitVec 32)) (cid k : Nat) : Nat :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  (scr[4224 + 47 * mv + dk6Off scr cid + k]?.getD 0#32).toNat

@[expose] def dk6Ant (scr : List (BitVec 32)) (cid j : Nat) : Nat :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  (scr[4224 + 47 * mv + dk6Off scr cid + dk6Sz scr cid + j]?.getD 0#32).toNat

@[expose] def dk6End (scr : List (BitVec 32)) (cid : Nat) : Nat :=
  dk6Off scr cid + dk6Sz scr cid +
    if (dk6Meta scr cid &&& 0x40000000#32) ≠ 0#32 then dk6Aux scr cid else 0

@[expose] def dk6Sat (β : Nat → Bool) (scr : List (BitVec 32)) (cid : Nat) : Prop :=
  ∃ k < dk6Sz scr cid, evalLitVal β (dk6Lit scr cid k) = true

/-- Clause-table structural & antecedent-entailment invariant for embedded Kitten. -/
@[expose] def DefK6ClausesOk (scr : List (BitVec 32)) : Prop :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nv := (scr[fkhNv]?.getD 0#32).toNat
  let nc := (scr[fkhNc]?.getD 0#32).toNat
  let onc := (scr[fkhOrigNc]?.getD 0#32).toNat
  let alen := (scr[fkhAlen]?.getD 0#32).toNat
  nv ≤ mv ∧ onc ≤ nc ∧
  (∀ cid < nc,
    dk6End scr cid ≤ alen ∧
    (∀ k < dk6Sz scr cid, dk6Lit scr cid k < 2 * nv) ∧
    (cid < onc ↔ ¬ dk6IsLrn scr cid) ∧
    (dk6IsLrn scr cid →
      (∀ j < dk6Aux scr cid, dk6Ant scr cid j < cid) ∧
      ∀ β : Nat → Bool,
        (∀ j < dk6Aux scr cid, dk6Sat β scr (dk6Ant scr cid j)) → dk6Sat β scr cid)) ∧
  (∀ c1 c2, c1 < c2 → c2 < nc → dk6End scr c1 ≤ dk6Off scr c2)

/-- Root-unit stack invariant for embedded Kitten. -/
@[expose] def DefK6UnitsOk (scr : List (BitVec 32)) : Prop :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nc := (scr[fkhNc]?.getD 0#32).toNat
  let nunits := (scr[fkhNunits]?.getD 0#32).toNat
  nunits ≤ 2 * mv ∧
  ∀ ui < nunits,
    let ucid := (scr[4224 + 41 * mv + ui]?.getD 0#32).toNat
    ucid < nc ∧ dk6Sz scr ucid = 1

/-- Intrusive singly-linked `0xFFFFFFFF#32`-terminated watch chain inside `scr[o_wnext..)`. -/
inductive DefK6WChain (scr : List (BitVec 32)) (mv : Nat) : BitVec 32 → List Nat → Prop where
  | nil : DefK6WChain scr mv 0xFFFFFFFF#32 []
  | cons {w : Nat} {ws : List Nat} (hw : w < 8 * mv) :
      DefK6WChain scr mv (scr[4224 + 13 * mv + w]?.getD 0xFFFFFFFF#32) ws →
      DefK6WChain scr mv (BitVec.ofNat 32 w) (w :: ws)

/-- Pure watch-chain update for `kissat_def_kitten_watch(h, cid, l0, l1, sz)`. -/
@[expose] def dk6WatchChains (chains : List (List Nat)) (l0 l1 cid : Nat) : List (List Nat) :=
  let c1 := chains.set l0 (chains[l0]?.getD [] ++ [2 * cid])
  c1.set l1 (c1[l1]?.getD [] ++ [2 * cid + 1])

/-- 2-watched-literal structural invariant parameterized by explicit watch chains. -/
@[expose] def DefK6WatchesOkWith (scr : List (BitVec 32)) (chains : List (List Nat)) : Prop :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nv := (scr[fkhNv]?.getD 0#32).toNat
  let nc := (scr[fkhNc]?.getD 0#32).toNat
  chains.length = 2 * nv ∧ chains.flatten.Nodup ∧
  (∀ l < 2 * nv,
    DefK6WChain scr mv (scr[4224 + 11 * mv + l]?.getD 0xFFFFFFFF#32) (chains[l]?.getD []) ∧
    scr[4224 + 45 * mv + l]?.getD 0xFFFFFFFF#32 =
      match (chains[l]?.getD []).getLast? with
      | none => 0xFFFFFFFF#32
      | some w => BitVec.ofNat 32 w) ∧
  (∀ l < 2 * nv, ∀ w ∈ chains[l]?.getD [],
    w < 2 * nc ∧ 2 ≤ dk6Sz scr (w / 2) ∧
    (l = dk6Lit scr (w / 2) 0 ∨ l = dk6Lit scr (w / 2) 1) ∧
    let wb := scr[4224 + 21 * mv + w]?.getD 0#32
    let bv := (wb &&& 0x7FFFFFFF#32).toNat
    ((wb &&& 0x80000000#32) ≠ 0#32 →
      dk6Sz scr (w / 2) = 2 ∧
      ((l = dk6Lit scr (w / 2) 0 ∧ bv = dk6Lit scr (w / 2) 1) ∨
       (l = dk6Lit scr (w / 2) 1 ∧ bv = dk6Lit scr (w / 2) 0)))) ∧
  (∀ l1 < 2 * nv, ∀ l2 < 2 * nv, ∀ w1 ∈ chains[l1]?.getD [], ∀ w2 ∈ chains[l2]?.getD [],
    w1 ≠ w2 → w1 / 2 = w2 / 2 →
    (l1 = dk6Lit scr (w1 / 2) 0 ∧ l2 = dk6Lit scr (w1 / 2) 1) ∨
    (l1 = dk6Lit scr (w1 / 2) 1 ∧ l2 = dk6Lit scr (w1 / 2) 0))

/-- Existential 2-watched-literal structural invariant for embedded Kitten. -/
@[expose] def DefK6WatchesOk (scr : List (BitVec 32)) : Prop :=
  ∃ chains, DefK6WatchesOkWith scr chains

/-- Trail, values, levels, reasons, and inconsistent-clause invariant (`lvl ≤ te + lvlSlack`). -/
@[expose] def DefK6TrailOkAt (scr : List (BitVec 32)) (lvlSlack : Nat) : Prop :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nv := (scr[fkhNv]?.getD 0#32).toNat
  let nc := (scr[fkhNc]?.getD 0#32).toNat
  let lvl := (scr[fkhLvl]?.getD 0#32).toNat
  let te := (scr[fkhTrlEnd]?.getD 0#32).toNat
  let inc := scr[fkhIncons]?.getD 0xFFFFFFFF#32
  te ≤ nv ∧ lvl ≤ te + lvlSlack ∧
  (∀ l < 2 * nv,
    let v := scr[4224 + 9 * mv + l]?.getD 0#32
    v = 0#32 ∨ v = 1#32 ∨ v = 2#32) ∧
  (∀ l < 2 * nv,
    scr[4224 + 9 * mv + l]?.getD 0#32 = 1#32 ↔
      scr[4224 + 9 * mv + (l ^^^ 1)]?.getD 0#32 = 2#32) ∧
  (∀ l < 2 * nv,
    scr[4224 + 9 * mv + l]?.getD 0#32 ≠ 0#32 ↔
      ∃ i < te, (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 = l / 2) ∧
  (∀ i < te,
    let l := (scr[4224 + 5 * mv + i]?.getD 0#32).toNat
    l < 2 * nv ∧
    scr[4224 + 9 * mv + l]?.getD 0#32 = 1#32 ∧
    scr[4224 + 9 * mv + (l ^^^ 1)]?.getD 0#32 = 2#32 ∧
    (scr[4224 + l / 2]?.getD 0#32).toNat ≤ lvl ∧
    (scr[4224 + l / 2]?.getD 0#32).toNat ≤ i + 1) ∧
  (∀ i j, i < j → j < te →
    let li := (scr[4224 + 5 * mv + i]?.getD 0#32).toNat
    let lj := (scr[4224 + 5 * mv + j]?.getD 0#32).toNat
    li / 2 ≠ lj / 2 ∧
    (scr[4224 + li / 2]?.getD 0#32).toNat ≤ (scr[4224 + lj / 2]?.getD 0#32).toNat) ∧
  (∀ v < nv, scr[4224 + 9 * mv + 2 * v]?.getD 0#32 = 0#32 →
    scr[4224 + v]?.getD 0#32 = 0#32 ∧ scr[4224 + mv + v]?.getD 0#32 = 0xFFFFFFFF#32) ∧
  (∀ i j, j < i → i < te →
    let li := (scr[4224 + 5 * mv + i]?.getD 0#32).toNat
    let lj := (scr[4224 + 5 * mv + j]?.getD 0#32).toNat
    0 < (scr[4224 + li / 2]?.getD 0#32).toNat →
    scr[4224 + lj / 2]?.getD 0#32 = scr[4224 + li / 2]?.getD 0#32 →
    scr[4224 + mv + li / 2]?.getD 0#32 ≠ 0xFFFFFFFF#32) ∧
  (∀ i < te,
    let l := (scr[4224 + 5 * mv + i]?.getD 0#32).toNat
    let r := scr[4224 + mv + l / 2]?.getD 0xFFFFFFFF#32
    (r = 0xFFFFFFFF#32 ∧ 0 < (scr[4224 + l / 2]?.getD 0#32).toNat) ∨
    (r.toNat < nc ∧ (∃ k < dk6Sz scr r.toNat, dk6Lit scr r.toNat k = l) ∧
      ∀ k < dk6Sz scr r.toNat, dk6Lit scr r.toNat k ≠ l →
        ∃ j < i, (scr[4224 + 5 * mv + j]?.getD 0#32).toNat = dk6Lit scr r.toNat k ^^^ 1)) ∧
  (inc ≠ 0xFFFFFFFF#32 →
    inc.toNat < nc ∧
    ∀ k < dk6Sz scr inc.toNat,
      ∃ i < te,
        (scr[4224 + 5 * mv + i]?.getD 0#32).toNat = dk6Lit scr inc.toNat k ^^^ 1 ∧
        scr[4224 + (dk6Lit scr inc.toNat k) / 2]?.getD 0#32 = 0#32)

/-- Standard trail invariant (`lvl ≤ te`). -/
@[expose] def DefK6TrailOk (scr : List (BitVec 32)) : Prop :=
  DefK6TrailOkAt scr 0

/-- Analyzed-mark bit 2 is clear for all active variables `v < nv`. -/
@[expose] def DefK6FlagsClean (scr : List (BitVec 32)) : Prop :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nv := (scr[fkhNv]?.getD 0#32).toNat
  ∀ v < nv, (scr[4224 + 6 * mv + v]?.getD 0#32 &&& 2#32) = 0#32

/-- Full semantic & structural invariant for embedded Kitten (`def_kitten`). -/
@[expose] def DefK6Inv (scr : List (BitVec 32)) : Prop :=
  FidK6BufOk scr ∧ DefK6ClausesOk scr ∧ DefK6UnitsOk scr ∧
  DefK6WatchesOk scr ∧ DefK6TrailOk scr ∧ DefK6FlagsClean scr

/-- Conditional watch-update postcondition for `kissat_def_kitten_watch`. -/
@[expose] def DefK6WatchPost (scr : List (BitVec 32)) (cid l0 l1 sz : BitVec 32)
    (scr' : List (BitVec 32)) : Prop :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nv := (scr[fkhNv]?.getD 0#32).toNat
  let nc := (scr[fkhNc]?.getD 0#32).toNat
  ∀ chains : List (List Nat),
    DefK6WatchesOkWith scr chains →
    nv ≤ mv → cid.toNat < nc → l0.toNat < 2 * nv → l1.toNat < 2 * nv →
    2 ≤ dk6Sz scr cid.toNat → sz.toNat = dk6Sz scr cid.toNat →
    l0.toNat = dk6Lit scr cid.toNat 0 → l1.toNat = dk6Lit scr cid.toNat 1 →
    (2 * cid.toNat ∉ chains.flatten) → (2 * cid.toNat + 1 ∉ chains.flatten) →
    DefK6WatchesOkWith scr' (dk6WatchChains chains l0.toNat l1.toNat cid.toNat)

/-- Frame relation preserved by `kissat_def_kitten_assign` (including `D7b` level-0 unit). -/
@[expose] def DefK6AssignFrame (scr scr' : List (BitVec 32)) : Prop :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nc := (scr[fkhNc]?.getD 0#32).toNat
  let alen := (scr[fkhAlen]?.getD 0#32).toNat
  scr'.length = scr.length ∧
  (∀ idx < 4224, idx ≠ fkhNc → idx ≠ fkhTrlEnd → idx ≠ fkhUnass → idx ≠ fkhTicks →
    idx ≠ fkhAlen → idx ≠ fkhNunits → scr'[idx]? = scr[idx]?) ∧
  nc ≤ (scr'[fkhNc]?.getD 0#32).toNat ∧
  alen ≤ (scr'[fkhAlen]?.getD 0#32).toNat ∧
  (∀ idx < scr.length, 4224 + 2 * mv ≤ idx → idx < 4224 + 5 * mv → scr'[idx]? = scr[idx]?) ∧
  (∀ idx < scr.length, 4224 + 7 * mv ≤ idx → idx < 4224 + 9 * mv → scr'[idx]? = scr[idx]?) ∧
  (∀ idx < scr.length, 4224 + 11 * mv ≤ idx → idx < 4224 + 29 * mv → scr'[idx]? = scr[idx]?) ∧
  (∀ idx < scr.length, 4224 + 43 * mv ≤ idx → idx < 4224 + 47 * mv → scr'[idx]? = scr[idx]?) ∧
  (∀ cid < nc,
    scr'[4224 + 29 * mv + cid]? = scr[4224 + 29 * mv + cid]? ∧
    scr'[4224 + 33 * mv + cid]? = scr[4224 + 33 * mv + cid]? ∧
    scr'[4224 + 37 * mv + cid]? = scr[4224 + 37 * mv + cid]?) ∧
  (∀ k < alen, scr'[4224 + 47 * mv + k]? = scr[4224 + 47 * mv + k]?)

/-- Precondition for semantic soundness of `kissat_def_kitten_assign(h, lit, rsn_cid)`. -/
@[expose] def DefK6AssignPre (scr : List (BitVec 32)) (lit rsn_cid : BitVec 32) : Prop :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nv := (scr[fkhNv]?.getD 0#32).toNat
  let nc := (scr[fkhNc]?.getD 0#32).toNat
  let lvl := (scr[fkhLvl]?.getD 0#32).toNat
  let te := (scr[fkhTrlEnd]?.getD 0#32).toNat
  DefK6ClausesOk scr ∧ DefK6UnitsOk scr ∧ DefK6WatchesOk scr ∧ DefK6FlagsClean scr ∧
  DefK6TrailOkAt scr (if rsn_cid = 0xFFFFFFFF#32 then 1 else 0) ∧
  lit.toNat < 2 * nv ∧ scr[4224 + 9 * mv + lit.toNat]?.getD 0#32 = 0#32 ∧
  ((rsn_cid = 0xFFFFFFFF#32 ∧ 0 < lvl ∧
      ∀ i < te, (scr[4224 + (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat <
        lvl) ∨
   (rsn_cid ≠ 0xFFFFFFFF#32 ∧ rsn_cid.toNat < nc ∧
      (∃ k < dk6Sz scr rsn_cid.toNat, dk6Lit scr rsn_cid.toNat k = lit.toNat) ∧
      ∀ k < dk6Sz scr rsn_cid.toNat, dk6Lit scr rsn_cid.toNat k ≠ lit.toNat →
        ∃ j < te, (scr[4224 + 5 * mv + j]?.getD 0#32).toNat = dk6Lit scr rsn_cid.toNat k ^^^ 1))

/-- Conditional semantic postcondition for `kissat_def_kitten_backtrack`. -/
@[expose] def DefK6BtPost (scr : List (BitVec 32)) (target_lvl : BitVec 32)
    (scr' : List (BitVec 32)) : Prop :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nv := (scr[fkhNv]?.getD 0#32).toNat
  let te := (scr[fkhTrlEnd]?.getD 0#32).toNat
  let te' := (scr'[fkhTrlEnd]?.getD 0#32).toNat
  DefK6ClausesOk scr → DefK6TrailOk scr →
  (target_lvl = 0#32 ∨
    ∃ i < te, (scr[4224 + (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2]?.getD 0#32) =
      target_lvl) →
  DefK6TrailOk scr' ∧
  scr'[fkhLvl]?.getD 0#32 = target_lvl ∧
  te' ≤ te ∧
  (∀ i < te', scr'[4224 + 5 * mv + i]? = scr[4224 + 5 * mv + i]?) ∧
  (∀ i < te,
    let l := (scr[4224 + 5 * mv + i]?.getD 0#32).toNat
    (scr[4224 + l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat ↔ i < te') ∧
  (∀ v < nv,
    (scr[4224 + v]?.getD 0#32).toNat > target_lvl.toNat →
      scr'[4224 + 9 * mv + 2 * v]?.getD 0#32 = 0#32 ∧
      scr'[4224 + 9 * mv + 2 * v + 1]?.getD 0#32 = 0#32)

/-- Preservation of original clauses (up to intra-clause literal permutation). -/
@[expose] def DefK6OrigPres (scr scr' : List (BitVec 32)) : Prop :=
  let onc := (scr[fkhOrigNc]?.getD 0#32).toNat
  scr'[fkhOrigNc]? = scr[fkhOrigNc]? ∧
  scr'[fkhMaxV]? = scr[fkhMaxV]? ∧
  ∀ cid < onc,
    dk6Aux scr' cid = dk6Aux scr cid ∧
    dk6Sz scr' cid = dk6Sz scr cid ∧
    ∀ k < dk6Sz scr cid, ∃ k' < dk6Sz scr' cid, dk6Lit scr' cid k' = dk6Lit scr cid k

/-- Every original clause `cid' < onc'` of `scr'` is a copy of some original clause of `scr`. -/
@[expose] def DefK6OrigSubset (scr scr' : List (BitVec 32)) : Prop :=
  let onc := (scr[fkhOrigNc]?.getD 0#32).toNat
  let onc' := (scr'[fkhOrigNc]?.getD 0#32).toNat
  ∀ cid' < onc', ∃ cid < onc,
    dk6Aux scr' cid' = dk6Aux scr cid ∧
    dk6Sz scr' cid' = dk6Sz scr cid ∧
    ∀ k < dk6Sz scr cid, ∃ k' < dk6Sz scr' cid', dk6Lit scr' cid' k' = dk6Lit scr cid k

/-- Conditional semantic postcondition for `kissat_def_kitten_propagate`. -/
@[expose] def DefK6PropPost (scr : List (BitVec 32)) (r : BitVec 32)
    (scr' : List (BitVec 32)) : Prop :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nc' := (scr'[fkhNc]?.getD 0#32).toNat
  let te' := (scr'[fkhTrlEnd]?.getD 0#32).toNat
  DefK6Inv scr →
  DefK6Inv scr' ∧ DefK6OrigPres scr scr' ∧
  (r ≠ 0xFFFFFFFF#32 →
    r.toNat < nc' ∧
    ∀ k < dk6Sz scr' r.toNat,
      ∃ i < te', (scr'[4224 + 5 * mv + i]?.getD 0#32).toNat = dk6Lit scr' r.toNat k ^^^ 1)

/-- Structural conflict-analysis invariant at trail cursor `idx` for
`analyze_clause` / `analyze`. -/
@[expose] def DefK6AnaInv (scr : List (BitVec 32)) (idx : Nat) : Prop :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nv := (scr[fkhNv]?.getD 0#32).toNat
  let nc := (scr[fkhNc]?.getD 0#32).toNat
  let clvl := (scr[fkhLvl]?.getD 0#32).toNat
  let te := (scr[fkhTrlEnd]?.getD 0#32).toNat
  let nana := (scr[fkhNana]?.getD 0#32).toNat
  let nkl := (scr[fkhNkl]?.getD 0#32).toNat
  let nres := (scr[fkhNres]?.getD 0#32).toNat
  let openC := (scr[fkhOpen]?.getD 0#32).toNat
  DefK6ClausesOk scr ∧ DefK6UnitsOk scr ∧ DefK6WatchesOk scr ∧ DefK6TrailOk scr ∧
  0 < clvl ∧ idx ≤ te ∧
  nana ≤ nv ∧ 1 ≤ nkl ∧
  (∀ ai < nana, (scr[4224 + 7 * mv + ai]?.getD 0#32).toNat < nv) ∧
  (∀ i j, i < j → j < nana →
    scr[4224 + 7 * mv + i]?.getD 0#32 ≠ scr[4224 + 7 * mv + j]?.getD 0#32) ∧
  (∀ v < nv, (scr[4224 + 6 * mv + v]?.getD 0#32 &&& 2#32) ≠ 0#32 ↔
    ∃ ai < nana, (scr[4224 + 7 * mv + ai]?.getD 0#32).toNat = v) ∧
  (nres ≤ 2 * mv → ∀ r < nres, (scr[4224 + 43 * mv + r]?.getD 0#32).toNat < nc) ∧
  (nkl ≤ mv →
    (∀ k, 1 ≤ k → k < nkl →
      let l := (scr[4224 + 8 * mv + k]?.getD 0#32).toNat
      l < 2 * nv ∧ (scr[4224 + l / 2]?.getD 0#32).toNat < clvl ∧
      ∃ j < te, (scr[4224 + 5 * mv + j]?.getD 0#32).toNat = l ^^^ 1) ∧
    (∀ v < nv, (scr[4224 + 6 * mv + v]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      (scr[4224 + v]?.getD 0#32).toNat < clvl →
      ∀ l, l / 2 = v → scr[4224 + 9 * mv + l]?.getD 0#32 = 2#32 →
        ∃ k, 1 ≤ k ∧ k < nkl ∧ (scr[4224 + 8 * mv + k]?.getD 0#32).toNat = l)) ∧
  openC = ((List.range idx).filter fun j =>
    let v := (scr[4224 + 5 * mv + j]?.getD 0#32).toNat / 2
    decide ((scr[4224 + v]?.getD 0#32).toNat = clvl ∧
      (scr[4224 + 6 * mv + v]?.getD 0#32 &&& 2#32) ≠ 0#32)).length

/-- Conditional structural postcondition for `kissat_def_kitten_analyze_clause`. -/
@[expose] def DefK6AnaClPost (scr : List (BitVec 32)) (cid skip_v : BitVec 32)
    (scr' : List (BitVec 32)) : Prop :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nv := (scr[fkhNv]?.getD 0#32).toNat
  let nc := (scr[fkhNc]?.getD 0#32).toNat
  let nkl := (scr[fkhNkl]?.getD 0#32).toNat
  let nkl' := (scr'[fkhNkl]?.getD 0#32).toNat
  let nres := (scr[fkhNres]?.getD 0#32).toNat
  let nres' := (scr'[fkhNres]?.getD 0#32).toNat
  ∀ idx : Nat,
    DefK6AnaInv scr idx → cid.toNat < nc →
    (∀ k < dk6Sz scr cid.toNat, dk6Lit scr cid.toNat k / 2 ≠ skip_v.toNat →
      ∃ j < idx, (scr[4224 + 5 * mv + j]?.getD 0#32).toNat = dk6Lit scr cid.toNat k ^^^ 1) →
    DefK6AnaInv scr' idx ∧
    (nres' ≤ 2 * mv →
      nres < nres' ∧ (∀ r < nres, scr'[4224 + 43 * mv + r]? = scr[4224 + 43 * mv + r]?) ∧
      (scr'[4224 + 43 * mv + nres]?.getD 0#32).toNat = cid.toNat) ∧
    (nkl' ≤ mv →
      nkl ≤ nkl' ∧ ∀ k, 1 ≤ k → k < nkl → scr'[4224 + 8 * mv + k]? = scr[4224 + 8 * mv + k]?) ∧
    (∀ v < nv, (scr[4224 + 6 * mv + v]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      (scr'[4224 + 6 * mv + v]?.getD 0#32 &&& 2#32) ≠ 0#32) ∧
    (∀ k < dk6Sz scr cid.toNat, dk6Lit scr cid.toNat k / 2 ≠ skip_v.toNat →
      (scr'[4224 + 6 * mv + dk6Lit scr cid.toNat k / 2]?.getD 0#32 &&& 2#32) ≠ 0#32)

/-- Conditional semantic postcondition for `kissat_def_kitten_analyze`. -/
@[expose] def DefK6AnaPost (scr : List (BitVec 32)) (confl_cid : BitVec 32)
    (scr' : List (BitVec 32)) : Prop :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nc := (scr[fkhNc]?.getD 0#32).toNat
  let te := (scr[fkhTrlEnd]?.getD 0#32).toNat
  DefK6Inv scr → 0 < (scr[fkhLvl]?.getD 0#32).toNat → confl_cid.toNat < nc →
  (∀ k < dk6Sz scr confl_cid.toNat,
    ∃ j < te, (scr[4224 + 5 * mv + j]?.getD 0#32).toNat = dk6Lit scr confl_cid.toNat k ^^^ 1) →
  DefK6Inv scr' ∧ DefK6OrigPres scr scr'

/-- Core unsatisfiability: no local assignment `β` satisfies all core-marked original clauses. -/
@[expose] def DefK6CoreUnsat (scr : List (BitVec 32)) : Prop :=
  let onc := (scr[fkhOrigNc]?.getD 0#32).toNat
  ∀ β : Nat → Bool, (∀ cid < onc, dk6IsCore scr cid → dk6Sat β scr cid) → False

/-- Every core-marked original clause has a nonzero mask word on its side (`M8_POS/NEG_MASK`). -/
@[expose] def DefK6MaskCoversCore (scr : List (BitVec 32)) : Prop :=
  let onc := (scr[fkhOrigNc]?.getD 0#32).toNat
  ∀ cid < onc, dk6IsCore scr cid →
    let eid := dk6Aux scr cid
    let idx := eid % 2048
    let mbase := if eid / 2048 = 0 then m8PosMask else m8NegMask
    idx < 2048 ∧ (scr[mbase + idx / 32]?.getD 0#32) ≠ 0#32

/-- Every original clause `cid < onc` of `scr` maps via `exp` to a side-`0`/`1` occurrence clause
in `scr0` / `ar` (with `2 * v` or `2 * v + 1` stripped). -/
@[expose] def DefK6OrigMapped (ar scr0 : List (BitVec 32)) (v np nn : Nat)
    (exp : Nat → Nat) (scr : List (BitVec 32)) : Prop :=
  let onc := (scr[fkhOrigNc]?.getD 0#32).toNat
  ∀ cid < onc,
    let eid := dk6Aux scr cid
    let side := eid / 2048
    let idx := eid % 2048
    (side = 0 ∨ side = 1) ∧
    (side = 0 → idx < np) ∧
    (side = 1 → idx < nn) ∧
    let w := scr0[if side = 0 then idx else m8NegOff + idx]?.getD 0#32
    let except := if side = 0 then 2 * v else 2 * v + 1
    if (w &&& 0x80000000#32) ≠ 0#32 then
      dk6Sz scr cid = 1 ∧
      let l := dk6Lit scr cid 0
      2 * exp (l / 2) + l % 2 = (w &&& 0x7FFFFFFF#32).toNat
    else
      ∀ l ∈ defArenaClauseLits ar w.toNat,
        l = except ∨ ∃ k < dk6Sz scr cid,
          2 * exp (dk6Lit scr cid k / 2) + dk6Lit scr cid k % 2 = l

/-- Semantic soundness of trivial `r = 2#64` return from `kissat_def_kitten_extract_and_solve`. -/
@[expose] def DefK6TrivOk (ar scr0 scr : List (BitVec 32)) (v np nn : Nat) : Prop :=
  ((∀ mi < 64, scr[m8PosMask + mi]?.getD 0#32 = 0#32) →
    ∃ j < nn, let w := scr0[m8NegOff + j]?.getD 0#32
      (w &&& 0x80000000#32) = 0#32 ∧ ∀ l ∈ defArenaClauseLits ar w.toNat, l = 2 * v + 1) ∧
  ((∀ mi < 64, scr[m8NegMask + mi]?.getD 0#32 = 0#32) →
    ∃ i < np, let w := scr0[i]?.getD 0#32
      (w &&& 0x80000000#32) = 0#32 ∧ ∀ l ∈ defArenaClauseLits ar w.toNat, l = 2 * v)

end LeanQbe.T.Examples.Kissat.Spec.Definition
