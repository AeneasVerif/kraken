/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Pure `FullMem`-Free State, Layout, and Invariants for `Kissat.Spec.Kitten` (`Spec.Kitten.Base`)

Provides pure workspace geometry (`KittenHdrOk`, `kittenWorkMem`), compact layout & serialization
(`KittenLayout`, `KittenSub`, `KittenState`), and semantic/structural CDCL invariants
(`KittenInv`, `KittenTrailSynced`, `KittenHwmClean`, `KittenLive`) using zero `Proof.*` imports,
zero `FullMem`/`FullCfg`/`FullState`, and zero theorems (`P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal

/-! ## 1. Pure Kitten Capacity & Dynamic Layout Geometry -/

/-- Minimum `scratch_cap` (`u32` words) required by Kitten (`96 KiB`). -/
@[expose] def kittenMinScr : Nat := 24576

/-- Maximum variable count supported by Kitten. -/
@[expose] def kittenMaxVCap : Nat := 8192

/-- Pure mathematical specification of `kitten_max_vars(cap)`. -/
@[expose] def kittenMaxVars (cap : Nat) : Nat :=
  if cap < kittenMinScr then 0
  else if 524288 ≤ cap then kittenMaxVCap
  else
    let raw := ((cap - 1312) / 45) / 64 * 64
    max 512 (min kittenMaxVCap raw)

/-- Compact Kitten scratchpad outer layout (`maxV`, arena capacity `acap`). -/
structure KittenLayout where
  maxV : Nat
  acap : Nat

@[expose] def KittenLayout.maxOrig (L : KittenLayout) : Nat := 3 * L.maxV
@[expose] def KittenLayout.maxCl (L : KittenLayout) : Nat := 4 * L.maxV
@[expose] def KittenLayout.phtMerged (L : KittenLayout) : Nat := 1280 + L.maxV
@[expose] def KittenLayout.k6Base (L : KittenLayout) : Nat := 1280 + 2 * L.maxV
@[expose] def KittenLayout.k6Fixed (L : KittenLayout) : Nat := 32 + 40 * L.maxV
@[expose] def KittenLayout.slabLen (L : KittenLayout) : Nat := L.k6Fixed + L.acap
@[expose] def KittenLayout.scrLen (L : KittenLayout) : Nat := L.k6Base + L.k6Fixed + L.acap
@[expose] def KittenLayout.mv32 (L : KittenLayout) : BitVec 32 := BitVec.ofNat 32 L.maxV

/-- Derive `KittenLayout` directly from `scratch_cap` (`u32` word count). -/
@[expose] def kittenLayoutOfCap (cap : Nat) : KittenLayout :=
  let mv := kittenMaxVars cap
  { maxV := mv
    acap := cap - (1280 + 2 * mv + 32 + 40 * mv) }

/-- Active compact Kitten sub-layout inside `KittenLayout` parameterized by dynamic `effV`. -/
structure KittenSub where
  cap : KittenLayout
  effV : Nat

@[expose] def KittenSub.maxV (E : KittenSub) : Nat := E.effV
@[expose] def KittenSub.maxOrig (E : KittenSub) : Nat := E.cap.maxOrig
@[expose] def KittenSub.maxCl (E : KittenSub) : Nat := min (4 * E.cap.maxV) (8 * E.effV)
@[expose] def KittenSub.effFixed (E : KittenSub) : Nat :=
  32 + 15 * E.effV + E.effV / 2 + 6 * E.maxCl
@[expose] def KittenSub.acap (E : KittenSub) : Nat := E.cap.slabLen - E.effFixed
@[expose] def KittenSub.oLvl (_E : KittenSub) : Nat := 32
@[expose] def KittenSub.oRsn (E : KittenSub) : Nat := 32 + E.effV
@[expose] def KittenSub.oQPrev (E : KittenSub) : Nat := 32 + 2 * E.effV
@[expose] def KittenSub.oQNext (E : KittenSub) : Nat := 32 + 3 * E.effV
@[expose] def KittenSub.oQStamp (E : KittenSub) : Nat := 32 + 4 * E.effV
@[expose] def KittenSub.oTrl (E : KittenSub) : Nat := 32 + 5 * E.effV
@[expose] def KittenSub.oFlags (E : KittenSub) : Nat := 32 + 6 * E.effV
@[expose] def KittenSub.oAna (E : KittenSub) : Nat := 32 + 7 * E.effV
@[expose] def KittenSub.oKl (E : KittenSub) : Nat := 32 + 8 * E.effV
@[expose] def KittenSub.oAssump (E : KittenSub) : Nat := 32 + 9 * E.effV
@[expose] def KittenSub.oVals (E : KittenSub) : Nat := 32 + 10 * E.effV
@[expose] def KittenSub.oWHead (E : KittenSub) : Nat := 32 + 10 * E.effV + E.effV / 2
@[expose] def KittenSub.oWLink (E : KittenSub) : Nat := 32 + 12 * E.effV + E.effV / 2
@[expose] def KittenSub.oClOff (E : KittenSub) : Nat := E.oWLink + 4 * E.maxCl
@[expose] def KittenSub.oClSz (E : KittenSub) : Nat := E.oClOff + E.maxCl
@[expose] def KittenSub.oWTail (E : KittenSub) : Nat := E.oClSz + E.maxCl
@[expose] def KittenSub.oUnits (E : KittenSub) : Nat := E.oWTail + 2 * E.effV
@[expose] def KittenSub.oArena (E : KittenSub) : Nat := E.oClSz + E.maxCl + 3 * E.effV
@[expose] def KittenSub.mv32 (E : KittenSub) : BitVec 32 := BitVec.ofNat 32 E.effV
@[expose] def KittenSub.mc32 (E : KittenSub) : BitVec 32 := BitVec.ofNat 32 E.maxCl

@[expose] def kittenSubOf (L : KittenLayout) (mv : Nat) : KittenSub :=
  if 256 ≤ mv ∧ mv ≤ L.maxV ∧ mv % 2 = 0 then ⟨L, mv⟩ else ⟨L, L.maxV⟩

@[expose] def kittenSubOfSlab (L : KittenLayout) (xs : List (BitVec 32)) : KittenSub :=
  kittenSubOf L (xs[21]?.getD 0#32).toNat

/-! ## 2. Workspace Header & Memory Predicates (`FullHdr` + `region` + `array`) -/

/-- `FullHdr` geometry, pointer-chain, cursor, and Kitten-capacity invariants required by
Kitten entrypoints (`0` `FullMem` / `FullCfg`). Mirrors `CecKittenHdrOk` 1-to-1. -/
structure KittenHdrOk (h : FullHdr) (hp : BitVec 64) (avail maxV : Nat) : Prop where
  mv_lt : h.d.mv.toNat < dimacsBound
  max_vars_eq : h.max_vars.toNat = h.d.mv.toNat + h.bva_cap.toNat
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  nc_lt : h.d.nc.toNat < dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  delayed_cap_lt : h.delayed_cap.toNat < dimacsBound
  red_cap_lt : h.red_cap.toNat < 2 * dimacsBound
  extend_cap_lt : h.extend_cap.toNat < dimacsBound
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  scr_ge : kittenMinScr ≤ h.scratch_cap.toNat
  maxV_eq : maxV = kittenMaxVars h.scratch_cap.toNat
  maxV_pos : 0 < maxV
  avail_ge : 1152 ≤ avail
  hp_fit : hp.toNat + avail < 2 ^ 64
  hsize :
    fullFixedBytes h.max_vars.toNat + 4 * h.arena_cap.toNat + 4 * h.wcap.toNat +
      12 * h.delayed_cap.toNat + 4 * h.red_cap.toNat +
      4 * h.extend_cap.toNat + 4 * h.scratch_cap.toNat ≤ avail
  ptrs_eq : initPtrsUpd h hp h.max_vars.toNat = h
  watch_stk_eq : h.watch_stk = h.arena + BitVec.ofNat 64 (4 * h.arena_cap.toNat)
  delayed_eq : h.delayed = h.watch_stk + BitVec.ofNat 64 (4 * h.wcap.toNat)
  red_refs_eq : h.red_refs = h.delayed + BitVec.ofNat 64 (12 * h.delayed_cap.toNat)
  extend_stk_eq : h.extend_stk = h.red_refs + BitVec.ofNat 64 (4 * h.red_cap.toNat)
  scratch_buf_eq : h.scratch_buf = h.extend_stk + BitVec.ofNat 64 (4 * h.extend_cap.toNat)
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  propagated_le : h.propagated.toNat ≤ h.trail_end.toNat
  tmp_len_le : h.tmp_len.toNat ≤ h.max_vars.toNat
  min_clr_len_le : h.min_clr_len.toNat ≤ h.max_vars.toNat

/-- Spatial separation of `[hp + 1152, hp + avail)` exposing `h.glue_used` (`u32[64]`) and
`h.scratch_buf` (`u32[h.scratch_cap]`) while framing all surrounding workspace regions. -/
@[expose] def kittenWorkMem (h : FullHdr) (hp : BitVec 64) (avail : Nat)
    (gu scr : List (BitVec 32)) : Mem 64 → Prop :=
  region (hp + 1152#64) (h.glue_used.toNat - (hp.toNat + 1152)) ⋆
  array (t := i32) h.glue_used gu ⋆
  region (h.glue_used + 256#64) (h.scratch_buf.toNat - (h.glue_used.toNat + 256)) ⋆
  array (t := i32) h.scratch_buf scr ⋆
  region (h.scratch_buf + BitVec.ofNat 64 (4 * h.scratch_cap.toNat))
    ((hp.toNat + avail) - (h.scratch_buf.toNat + 4 * h.scratch_cap.toNat))

/-! ## 3. Pure `u8`↔`u32` Packing, `wlink` Deinterleaving, and `KittenState` -/

@[expose] def kittenUnpackWord (w : BitVec 32) : List (BitVec 8) :=
  [w.setWidth 8, (w >>> 8).setWidth 8, (w >>> 16).setWidth 8, (w >>> 24).setWidth 8]

@[expose] def kittenUnpackU8x4 : List (BitVec 32) → List (BitVec 8)
  | [] => []
  | w :: ws => kittenUnpackWord w ++ kittenUnpackU8x4 ws

@[expose] def kittenDeinterleaveEven : List (BitVec 32) → List (BitVec 32)
  | a :: _ :: rest => a :: kittenDeinterleaveEven rest
  | _ => []

@[expose] def kittenDeinterleaveOdd : List (BitVec 32) → List (BitVec 32)
  | _ :: b :: rest => b :: kittenDeinterleaveOdd rest
  | _ => []

/-- Abstract logical state of the embedded Kitten sub-solver. -/
structure KittenState where
  nv : BitVec 32
  nc : BitVec 32
  lvl : BitVec 32
  prop : BitVec 32
  trl_end : BitVec 32
  unass : BitVec 32
  incons : BitVec 32
  qfirst : BitVec 32
  qlast : BitVec 32
  qsearch : BitVec 32
  qstamp : BitVec 32
  ticks : BitVec 32
  tick_lim : BitVec 32
  alen : BitVec 32
  acap : BitVec 32
  nassump : BitVec 32
  nkl : BitVec 32
  nana : BitVec 32
  status : BitVec 32
  phase : BitVec 32
  openCnt : BitVec 32
  max_v : BitVec 32
  max_orig : BitVec 32
  max_cl : BitVec 32
  neq : BitVec 32
  hdrTail : List (BitVec 32)
  lvlArr : List (BitVec 32)
  rsn : List (BitVec 32)
  qprev : List (BitVec 32)
  qnext : List (BitVec 32)
  qstampArr : List (BitVec 32)
  trl : List (BitVec 32)
  flags : List (BitVec 32)
  ana : List (BitVec 32)
  kl : List (BitVec 32)
  assump : List (BitVec 32)
  vals : List (BitVec 8)
  whead : List (BitVec 32)
  wnext : List (BitVec 32)
  wblit : List (BitVec 32)
  clOff : List (BitVec 32)
  clSz : List (BitVec 32)
  wtail : List (BitVec 32)
  units : List (BitVec 32)
  arena : List (BitVec 32)

structure KittenState.ShapesOk (E : KittenSub) (ks : KittenState) : Prop where
  hdrTail_len : ks.hdrTail.length = 7
  lvlArr_len : ks.lvlArr.length = E.effV
  rsn_len : ks.rsn.length = E.effV
  qprev_len : ks.qprev.length = E.effV
  qnext_len : ks.qnext.length = E.effV
  qstampArr_len : ks.qstampArr.length = E.effV
  trl_len : ks.trl.length = E.effV
  flags_len : ks.flags.length = E.effV
  ana_len : ks.ana.length = E.effV
  kl_len : ks.kl.length = E.effV
  assump_len : ks.assump.length = E.effV
  vals_len : ks.vals.length = 2 * E.effV
  whead_len : ks.whead.length = 2 * E.effV
  wnext_len : ks.wnext.length = 2 * E.maxCl
  wblit_len : ks.wblit.length = 2 * E.maxCl
  clOff_len : ks.clOff.length = E.maxCl
  clSz_len : ks.clSz.length = E.maxCl
  wtail_len : ks.wtail.length = 2 * E.effV
  units_len : ks.units.length = E.effV
  arena_len : ks.arena.length = E.acap

@[expose] def KittenState.ofSlabAt (E : KittenSub) (xs : List (BitVec 32)) : KittenState where
  nv := xs[0]?.getD 0#32
  nc := xs[1]?.getD 0#32
  lvl := xs[2]?.getD 0#32
  prop := xs[3]?.getD 0#32
  trl_end := xs[4]?.getD 0#32
  unass := xs[5]?.getD 0#32
  incons := xs[6]?.getD 0#32
  qfirst := xs[7]?.getD 0#32
  qlast := xs[8]?.getD 0#32
  qsearch := xs[9]?.getD 0#32
  qstamp := xs[10]?.getD 0#32
  ticks := xs[11]?.getD 0#32
  tick_lim := xs[12]?.getD 0#32
  alen := xs[13]?.getD 0#32
  acap := xs[14]?.getD 0#32
  nassump := xs[15]?.getD 0#32
  nkl := xs[16]?.getD 0#32
  nana := xs[17]?.getD 0#32
  status := xs[18]?.getD 0#32
  phase := xs[19]?.getD 0#32
  openCnt := xs[20]?.getD 0#32
  max_v := xs[21]?.getD 0#32
  max_orig := xs[22]?.getD 0#32
  max_cl := xs[23]?.getD 0#32
  neq := xs[24]?.getD 0#32
  hdrTail := (xs.drop 25).take 7
  lvlArr := (xs.drop E.oLvl).take E.effV
  rsn := (xs.drop E.oRsn).take E.effV
  qprev := (xs.drop E.oQPrev).take E.effV
  qnext := (xs.drop E.oQNext).take E.effV
  qstampArr := (xs.drop E.oQStamp).take E.effV
  trl := (xs.drop E.oTrl).take E.effV
  flags := (xs.drop E.oFlags).take E.effV
  ana := (xs.drop E.oAna).take E.effV
  kl := (xs.drop E.oKl).take E.effV
  assump := (xs.drop E.oAssump).take E.effV
  vals := kittenUnpackU8x4 ((xs.drop E.oVals).take (E.effV / 2))
  whead := (xs.drop E.oWHead).take (2 * E.effV)
  wnext := kittenDeinterleaveEven ((xs.drop E.oWLink).take (4 * E.maxCl))
  wblit := kittenDeinterleaveOdd ((xs.drop E.oWLink).take (4 * E.maxCl))
  clOff := (xs.drop E.oClOff).take E.maxCl
  clSz := (xs.drop E.oClSz).take E.maxCl
  wtail := (xs.drop E.oWTail).take (2 * E.effV)
  units := (xs.drop E.oUnits).take E.effV
  arena := xs.drop E.oArena

@[expose] def KittenState.ofSlab (L : KittenLayout) (xs : List (BitVec 32)) : KittenState :=
  KittenState.ofSlabAt (kittenSubOfSlab L xs) xs

@[expose] def kittenStateOfScratch (L : KittenLayout) (scr : List (BitVec 32)) : KittenState :=
  KittenState.ofSlab L (scr.drop L.k6Base)

/-! ## 4. Semantic Model-Set Entailment, 2WL Chains, & Structural Invariants -/

/-- Model-set semantic entailment: every assignment `β` in `P` satisfies clause `cl`. -/
@[expose] def kittenSemEntails (P : (Nat → Bool) → Prop) (cl : List Nat) : Prop :=
  ∀ β, P β → (cnfClause cl).Sat β

/-- Intrusive singly-linked `0xFFFFFFFF#32`-terminated watch chain. -/
inductive KittenWChain (wnext : List (BitVec 32)) : BitVec 32 → List Nat → Prop where
  | nil : KittenWChain wnext 0xFFFFFFFF#32 []
  | cons {w : Nat} {ws : List Nat} (hw : w < wnext.length) :
      KittenWChain wnext (wnext[w]'hw) ws → KittenWChain wnext (BitVec.ofNat 32 w) (w :: ws)

@[expose] def kittenClauseOff (ks : KittenState) (cid : Nat) : Nat :=
  (ks.clOff[cid]?.getD 0#32).toNat

@[expose] def kittenClauseSize (ks : KittenState) (cid : Nat) : Nat :=
  ((ks.clSz[cid]?.getD 0#32) &&& 0x3FFF#32).toNat

@[expose] def kittenClauseLits (ks : KittenState) (cid : Nat) : List Nat :=
  ((ks.arena.drop (kittenClauseOff ks cid)).take (kittenClauseSize ks cid)).map BitVec.toNat

@[expose] def kittenAssumpLits (ks : KittenState) : List Nat :=
  (ks.assump.take ks.nassump.toNat).map BitVec.toNat

@[expose] def kittenTrailLits (ks : KittenState) : List Nat :=
  (ks.trl.take ks.trl_end.toNat).map BitVec.toNat

@[expose] def KittenWatchesOk (ks : KittenState) : Prop :=
  ∃ (chains : List (List Nat)) (wslot : Nat → Nat),
    chains.length = 2 * ks.nv.toNat ∧ chains.flatten.Nodup ∧
    (∀ cid < ks.nc.toNat, wslot (2 * cid) + wslot (2 * cid + 1) = 1) ∧
    (∀ l < 2 * ks.nv.toNat,
      KittenWChain ks.wnext (ks.whead[l]?.getD 0xFFFFFFFF#32) (chains[l]?.getD []) ∧
      ks.wtail[l]?.getD 0xFFFFFFFF#32 =
        match (chains[l]?.getD []).getLast? with
        | none => 0xFFFFFFFF#32
        | some w => BitVec.ofNat 32 w) ∧
    (∀ l < 2 * ks.nv.toNat, ∀ w ∈ chains[l]?.getD [],
      w < 2 * ks.nc.toNat ∧ 2 ≤ kittenClauseSize ks (w / 2) ∧
      (ks.arena[kittenClauseOff ks (w / 2) + wslot w]?.getD 0#32).toNat = l ∧
      let wb := ks.wblit[w]?.getD 0#32
      let bv := (wb &&& 0x7FFFFFFF#32).toNat
      bv < 2 * ks.nv.toNat ∧ bv ∈ kittenClauseLits ks (w / 2) ∧
      ((wb &&& 0x80000000#32) ≠ 0#32 ↔ kittenClauseSize ks (w / 2) = 2) ∧
      (kittenClauseSize ks (w / 2) = 2 →
        bv = (ks.arena[kittenClauseOff ks (w / 2) + (wslot w ^^^ 1)]?.getD 0#32).toNat))

theorem KittenWatchesOk.ofPositional {ks : KittenState}
    (h : ∃ chains : List (List Nat),
      chains.length = 2 * ks.nv.toNat ∧ chains.flatten.Nodup ∧
      (∀ l < 2 * ks.nv.toNat,
        KittenWChain ks.wnext (ks.whead[l]?.getD 0xFFFFFFFF#32) (chains[l]?.getD []) ∧
        ks.wtail[l]?.getD 0xFFFFFFFF#32 =
          match (chains[l]?.getD []).getLast? with
          | none => 0xFFFFFFFF#32
          | some w => BitVec.ofNat 32 w) ∧
      (∀ l < 2 * ks.nv.toNat, ∀ w ∈ chains[l]?.getD [],
        w < 2 * ks.nc.toNat ∧ 2 ≤ kittenClauseSize ks (w / 2) ∧
        (ks.arena[kittenClauseOff ks (w / 2) + (w % 2)]?.getD 0#32).toNat = l ∧
        let wb := ks.wblit[w]?.getD 0#32
        let bv := (wb &&& 0x7FFFFFFF#32).toNat
        bv < 2 * ks.nv.toNat ∧ bv ∈ kittenClauseLits ks (w / 2) ∧
        ((wb &&& 0x80000000#32) ≠ 0#32 ↔ kittenClauseSize ks (w / 2) = 2) ∧
        (kittenClauseSize ks (w / 2) = 2 →
          bv = (ks.arena[kittenClauseOff ks (w / 2) + (w % 2 ^^^ 1)]?.getD 0#32).toNat))) :
    KittenWatchesOk ks :=
  let ⟨chains, h1, h2, h3, h4⟩ := h
  ⟨chains, fun w => w % 2, h1, h2, fun cid _ => by dsimp only; omega, h3, h4⟩

structure KittenClausesOk (E : KittenSub) (P : (Nat → Bool) → Prop) (ks : KittenState) : Prop where
  acap_eq : ks.acap = BitVec.ofNat 32 E.acap
  max_v_eq : ks.max_v = BitVec.ofNat 32 E.effV
  max_orig_eq : ks.max_orig = BitVec.ofNat 32 E.maxOrig
  max_cl_eq : ks.max_cl = BitVec.ofNat 32 E.maxCl
  nv_le : ks.nv.toNat ≤ E.effV
  nc_le : ks.nc.toNat ≤ E.maxCl
  alen_le : ks.alen.toNat ≤ E.acap
  nassump_le : ks.nassump.toNat ≤ E.effV
  nkl_le : ks.nkl.toNat ≤ E.effV
  nana_le : ks.nana.toNat ≤ E.effV
  nunits_le : (ks.hdrTail[4]?.getD 0#32).toNat ≤ E.effV
  cl_wf : ∀ cid < ks.nc.toNat,
    kittenClauseOff ks cid + kittenClauseSize ks cid ≤ ks.alen.toNat ∧
    (∀ l ∈ kittenClauseLits ks cid, l < 2 * ks.nv.toNat) ∧
    kittenSemEntails P (kittenClauseLits ks cid) ∧
    ((ks.clSz[cid]?.getD 0#32 &&& 0x8000#32) = 0#32) ∧
    ((ks.clSz[cid]?.getD 0#32 &&& 0x4000#32) ≠ 0#32 →
      let nant := (ks.clSz[cid]?.getD 0#32 >>> 16).toNat
      nant ≤ kittenClauseOff ks cid ∧
      (∀ c1 < cid, kittenClauseOff ks c1 + kittenClauseSize ks c1 ≤ kittenClauseOff ks cid - nant) ∧
      ∀ j < nant, (ks.arena[kittenClauseOff ks cid - nant + j]?.getD 0#32).toNat < cid)
  cl_mono : ∀ c1 c2, c1 < c2 → c2 < ks.nc.toNat →
    kittenClauseOff ks c1 + kittenClauseSize ks c1 ≤ kittenClauseOff ks c2
  units_ok : ∀ i < (ks.hdrTail[4]?.getD 0#32).toNat,
    (ks.units[i]?.getD 0#32).toNat < ks.nc.toNat ∧
    kittenClauseSize ks (ks.units[i]?.getD 0#32).toNat = 1
  fail_cid_ok : ks.hdrTail[1]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
    (ks.hdrTail[1]?.getD 0#32).toNat < ks.nc.toNat
  incons_ok : ks.incons ≠ 0#32 → ∀ β, ¬ P β
  assump_ok : ∀ i < ks.nassump.toNat, (ks.assump[i]?.getD 0#32).toNat < 2 * ks.nv.toNat
  flags_clean : ∀ v < ks.nv.toNat, (ks.flags[v]?.getD 0#32 &&& 2#32) = 0#32

structure KittenBaseAssignOk (P : (Nat → Bool) → Prop) (ks : KittenState) : Prop where
  trl_end_le : ks.trl_end.toNat ≤ ks.nv.toNat
  prop_le : ks.prop.toNat ≤ ks.trl_end.toNat
  unass_eq : ks.unass.toNat + ks.trl_end.toNat = ks.nv.toNat
  vals_dom : ∀ l < 2 * ks.nv.toNat,
    let v := ks.vals[l]?.getD 0#8; v = 0#8 ∨ v = 1#8 ∨ v = 2#8
  vals_neg_iff : ∀ l < 2 * ks.nv.toNat,
    ks.vals[l]?.getD 0#8 = 1#8 ↔ ks.vals[l ^^^ 1]?.getD 0#8 = 2#8
  vals_nz_iff_trl : ∀ l < 2 * ks.nv.toNat,
    ks.vals[l]?.getD 0#8 ≠ 0#8 ↔
      ∃ i < ks.trl_end.toNat, (ks.trl[i]?.getD 0#32).toNat / 2 = l / 2
  trl_nodup : (kittenTrailLits ks |>.map (· / 2)).Nodup
  trl_lt : ∀ l ∈ kittenTrailLits ks, l < 2 * ks.nv.toNat
  trl_lvl_le : ∀ v < ks.nv.toNat, (ks.lvlArr[v]?.getD 0#32).toNat ≤ ks.lvl.toNat
  unass_lvl_zero : ∀ v < ks.nv.toNat, ks.vals[2 * v]?.getD 0#8 = 0#8 →
    ks.lvlArr[v]?.getD 0#32 = 0#32 ∧ ks.rsn[v]?.getD 0#32 = 0xFFFFFFFF#32
  trl_lvl_mono : ∀ i j, i ≤ j → j < ks.trl_end.toNat →
    (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
    (ks.lvlArr[(ks.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
  dec_earliest : ∀ i j, j < i → i < ks.trl_end.toNat →
    0 < (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat →
    ks.lvlArr[(ks.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32 =
      ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 →
    ks.rsn[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 ≠ 0xFFFFFFFF#32
  lvl0_ok : ∀ i < ks.trl_end.toNat,
    let l := (ks.trl[i]?.getD 0#32).toNat
    ks.lvlArr[l / 2]?.getD 0#32 = 0#32 →
    ks.vals[l]? = some 1#8 ∧ ks.vals[l ^^^ 1]? = some 2#8 ∧ kittenSemEntails P [l]

@[expose] def KittenTrailSynced (ks : KittenState) : Prop :=
  ∀ i < ks.trl_end.toNat,
    let l := (ks.trl[i]?.getD 0#32).toNat
    ks.vals[l]? = some 1#8 ∧ ks.vals[l ^^^ 1]? = some 2#8

@[expose] def KittenReasonOk (ks : KittenState) : Prop :=
  ∀ i < ks.trl_end.toNat,
    let l := (ks.trl[i]?.getD 0#32).toNat
    let r := ks.rsn[l / 2]?.getD 0xFFFFFFFF#32
    r = 0xFFFFFFFF#32 ∨
    (r.toNat < ks.nc.toNat ∧ l ∈ kittenClauseLits ks r.toNat ∧
     ∀ x ∈ kittenClauseLits ks r.toNat, x ≠ l → ∃ j < i, (ks.trl[j]?.getD 0#32).toNat = x ^^^ 1)

structure KittenInv (L : KittenLayout) (P : (Nat → Bool) → Prop) (ks : KittenState) : Prop where
  heff : 256 ≤ ks.max_v.toNat ∧ ks.max_v.toNat ≤ L.maxV ∧ ks.max_v.toNat % 2 = 0
  shapes : ks.ShapesOk (kittenSubOf L ks.max_v.toNat)
  clauses : KittenClausesOk (kittenSubOf L ks.max_v.toNat) P ks
  watches : KittenWatchesOk ks
  assign : KittenBaseAssignOk P ks
  reasons : KittenReasonOk ks

@[expose] def KittenHwmClean (L : KittenLayout) (hw : BitVec 32) (ks : KittenState) : Prop :=
  hw = 0xFFFFFFFF#32 ∨
  (256 ≤ ks.max_v.toNat ∧ ks.max_v.toNat ≤ L.maxV ∧ ks.max_v.toNat % 2 = 0 ∧
    hw.toNat ≤ ks.max_v.toNat ∧
    ∀ v, hw.toNat ≤ v → v < ks.max_v.toNat →
      ks.lvlArr[v]?.getD 0#32 = 0#32 ∧
      ks.rsn[v]?.getD 0#32 = 0xFFFFFFFF#32 ∧
      ks.flags[v]?.getD 0#32 = 0#32 ∧
      ks.vals[2 * v]?.getD 0#8 = 0#8 ∧
      ks.vals[2 * v + 1]?.getD 0#8 = 0#8 ∧
      ks.whead[2 * v]?.getD 0#32 = 0xFFFFFFFF#32 ∧
      ks.whead[2 * v + 1]?.getD 0#32 = 0xFFFFFFFF#32 ∧
      ks.wtail[2 * v]?.getD 0#32 = 0xFFFFFFFF#32 ∧
      ks.wtail[2 * v + 1]?.getD 0#32 = 0xFFFFFFFF#32)

/-- Combined caller-facing Kitten invariant bundled across `kitten_init` / `kitten_add_clause` /
`kitten_solve`. Holds for `lvl = 0`, zero assumptions, and sound `glue_used[33]` HWM tracking. -/
structure KittenLive (P : (Nat → Bool) → Prop) (h : FullHdr) (hp : BitVec 64)
    (avail maxV nv : Nat) (gu scr : List (BitVec 32)) : Prop where
  hdrOk : KittenHdrOk h hp avail maxV
  nv_le : nv ≤ maxV
  gu_len : gu.length = 64
  scr_len : scr.length = h.scratch_cap.toNat
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
  trailSynced : KittenTrailSynced
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
  lvl_zero : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).lvl = 0#32
  nv_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv =
    BitVec.ofNat 32 nv
  nassump_zero :
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nassump = 0#32
  hwmClean : KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat)
    (gu[33]?.getD 0#32) (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)

end LeanQbe.T.Examples.Kissat.Spec.Kitten
