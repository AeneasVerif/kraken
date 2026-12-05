/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Pure `FullMem`-Free Internal Helpers & Invariants for K1 (`Spec.Kitten.InternalBase`)

Provides layout validity (`KittenLayout.Valid`, `KittenSub.Valid`), flat separation-logic
slab ownership (`kittenMem`), pure transition helpers (`kittenAddTicksVal`, `kittenWatchStep`,
`kittenAssignStep`), and K1 preservation/analysis predicates (`kittenTailEq`, `kittenBtPreserved`,
`kittenPropPreserved`, `kittenAnaPreserved`, `kittenResolventLits`, `kittenAnaInv`) using zero
`Proof.*` imports, zero `FullMem`/`FullCfg`/`FullState`, and zero theorems (`P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-! ## 1. Layout Validity & Flat Slab Ownership (`kittenMem`) -/

/-- Well-formedness bounds on a `KittenLayout`. -/
@[expose] def KittenLayout.Valid (L : KittenLayout) : Prop :=
  512 ≤ L.maxV ∧ L.maxV ≤ 8192 ∧
  1536 ≤ L.acap ∧ L.acap < dimacsBound ∧
  L.maxV % 2 = 0 ∧
  1280 + 2 * L.maxV + 32 + 40 * L.maxV + L.acap < dimacsBound

/-- Pointer to the `K6` state header inside `scratch_buf`. -/
@[expose] def KittenLayout.kPtr (L : KittenLayout) (pScr : BitVec 64) : BitVec 64 :=
  pScr + BitVec.ofNat 64 (4 * L.k6Base)

/-- Well-formedness bounds on a dynamic `KittenSub`. -/
@[expose] def KittenSub.Valid (E : KittenSub) : Prop :=
  E.cap.Valid ∧ 256 ≤ E.effV ∧ E.effV ≤ E.cap.maxV ∧ E.effV % 2 = 0

/-- 32-word header prefix of `KittenState`. -/
@[expose] def kittenHdrWords (ks : KittenState) : List (BitVec 32) :=
  [ ks.nv, ks.nc, ks.lvl, ks.prop, ks.trl_end, ks.unass, ks.incons,
    ks.qfirst, ks.qlast, ks.qsearch, ks.qstamp, ks.ticks, ks.tick_lim,
    ks.alen, ks.acap, ks.nassump, ks.nkl, ks.nana, ks.status, ks.phase,
    ks.openCnt, ks.max_v, ks.max_orig, ks.max_cl, ks.neq ] ++ ks.hdrTail

/-- Interleave `wnext` and `wblit` into `wlink` (`2 * E.maxCl` pairs). -/
@[expose] def kittenInterleave : List (BitVec 32) → List (BitVec 32) → List (BitVec 32)
  | x :: xs, y :: ys => x :: y :: kittenInterleave xs ys
  | _, _ => []

/-- Flat 17-atom separation-logic heap predicate for `KittenState` at `kPtr`. -/
@[expose] def kittenMem (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ks) ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
  array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
    (kittenInterleave ks.wnext ks.wblit) ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena

/-! ## 2. Pure State Transition Helpers (`add_ticks`, `watch_clause`, `assign`) -/

/-- Saturating `u32` tick addition matching `kitten_add_ticks`. -/
@[expose] def kittenAddTicksVal (cur : BitVec 32) (delta : BitVec 64) : BitVec 32 :=
  let rem := 0xFFFFFFFF - cur.toNat
  if delta.toNat ≥ rem then 0xFFFFFFFF#32 else BitVec.ofNat 32 (cur.toNat + delta.toNat)

@[expose] def kittenWatchStep0 (ks : KittenState) (w l valOther : BitVec 32) : KittenState :=
  let wi := w.toNat; let li := l.toNat
  let tl := ks.wtail[li]?.getD 0xFFFFFFFF#32
  let whead' := if tl = 0xFFFFFFFF#32 then ks.whead.set li w else ks.whead
  let wnext' := (if tl = 0xFFFFFFFF#32 then ks.wnext else ks.wnext.set tl.toNat w).set wi
    0xFFFFFFFF#32
  { ks with
    wblit := ks.wblit.set wi valOther
    wnext := wnext'
    whead := whead'
    wtail := ks.wtail.set li w }

@[expose] def kittenWatchStep (ks : KittenState) (cid l0 l1 : BitVec 32) : KittenState :=
  let w0 := cid <<< 1; let w1 := w0 ||| 1#32
  let sz := ((ks.clSz[cid.toNat]?.getD 0#32) &&& 0x3FFF#32).toNat
  let bf := if sz = 2 then 0x80000000#32 else 0#32
  kittenWatchStep0 (kittenWatchStep0 ks w0 l0 (l1 ||| bf)) w1 l1 (l0 ||| bf)

@[expose] def kittenAssignStep (ks : KittenState) (lit rsn : BitVec 32) : KittenState :=
  let v := (lit >>> 1).toNat; let li := lit.toNat; let nli := (lit ^^^ 1#32).toNat
  let te := ks.trl_end.toNat
  let unass' := if ks.unass.toNat > 0 then ks.unass - 1#32 else ks.unass
  let fl := ks.flags[v]?.getD 0#32
  let fl' := if (lit &&& 1#32) ≠ 0#32 then fl ||| 1#32 else fl &&& ~~~1#32
  { ks with
    vals := (ks.vals.set li 1#8).set nli 2#8
    lvlArr := ks.lvlArr.set v ks.lvl
    rsn := ks.rsn.set v rsn
    trl := ks.trl.set te lit
    trl_end := ks.trl_end + 1#32
    unass := unass'
    flags := ks.flags.set v fl' }

/-! ## 3. Preservation Predicates & Conflict-Analysis Invariants -/

/-- Equality of `nv`, `max_v`, and all `7` `KittenHwmClean` arrays across `[nv ..< max_v)`. -/
@[expose] def kittenTailEq (_L : KittenLayout) (ks ks' : KittenState) : Prop :=
  ks'.nv = ks.nv ∧ ks'.max_v = ks.max_v ∧
  ∀ v, ks.nv.toNat ≤ v → v < ks.max_v.toNat →
    ks'.lvlArr[v]? = ks.lvlArr[v]? ∧
    ks'.rsn[v]? = ks.rsn[v]? ∧
    ks'.flags[v]? = ks.flags[v]? ∧
    ks'.vals[2 * v]? = ks.vals[2 * v]? ∧
    ks'.vals[2 * v + 1]? = ks.vals[2 * v + 1]? ∧
    ks'.whead[2 * v]? = ks.whead[2 * v]? ∧
    ks'.whead[2 * v + 1]? = ks.whead[2 * v + 1]? ∧
    ks'.wtail[2 * v]? = ks.wtail[2 * v]? ∧
    ks'.wtail[2 * v + 1]? = ks.wtail[2 * v + 1]?

structure KittenBtPreserved (ks ks' : KittenState) : Prop where
  nv : ks'.nv = ks.nv
  nc : ks'.nc = ks.nc
  incons : ks'.incons = ks.incons
  alen : ks'.alen = ks.alen
  acap : ks'.acap = ks.acap
  nassump : ks'.nassump = ks.nassump
  nkl : ks'.nkl = ks.nkl
  nana : ks'.nana = ks.nana
  status : ks'.status = ks.status
  phase : ks'.phase = ks.phase
  openCnt : ks'.openCnt = ks.openCnt
  max_v : ks'.max_v = ks.max_v
  max_orig : ks'.max_orig = ks.max_orig
  max_cl : ks'.max_cl = ks.max_cl
  neq : ks'.neq = ks.neq
  hdrTail : ks'.hdrTail = ks.hdrTail
  assump : ks'.assump = ks.assump
  ana : ks'.ana = ks.ana
  kl : ks'.kl = ks.kl
  whead : ks'.whead = ks.whead
  wnext : ks'.wnext = ks.wnext
  wblit : ks'.wblit = ks.wblit
  clOff : ks'.clOff = ks.clOff
  clSz : ks'.clSz = ks.clSz
  wtail : ks'.wtail = ks.wtail
  units : ks'.units = ks.units
  arena : ks'.arena = ks.arena
  flags2_eq : ∀ v < ks.nv.toNat,
    (ks'.flags[v]?.getD 0#32 &&& 2#32) = (ks.flags[v]?.getD 0#32 &&& 2#32)
  lvlArr_kept : ∀ i < ks'.trl_end.toNat,
    ks'.lvlArr[(ks'.trl[i]?.getD 0#32).toNat / 2]? =
      ks.lvlArr[(ks'.trl[i]?.getD 0#32).toNat / 2]?

structure KittenPropPreserved (ks ks' : KittenState) : Prop where
  nv : ks'.nv = ks.nv
  nc_ge : ks.nc.toNat ≤ ks'.nc.toNat
  lvl : ks'.lvl = ks.lvl
  incons : ks'.incons = ks.incons
  alen_ge : ks.alen.toNat ≤ ks'.alen.toNat
  lvl_pos_unchanged : ks.lvl ≠ 0#32 → ks'.nc = ks.nc ∧ ks'.alen = ks.alen
  acap : ks'.acap = ks.acap
  nassump : ks'.nassump = ks.nassump
  status : ks'.status = ks.status
  openCnt : ks'.openCnt = ks.openCnt
  max_v : ks'.max_v = ks.max_v
  max_orig : ks'.max_orig = ks.max_orig
  max_cl : ks'.max_cl = ks.max_cl
  neq : ks'.neq = ks.neq
  assump : ks'.assump = ks.assump

structure KittenAnaPreserved (ks ks' : KittenState) : Prop where
  nv : ks'.nv = ks.nv
  nc : ks'.nc = ks.nc
  lvl : ks'.lvl = ks.lvl
  prop : ks'.prop = ks.prop
  trl_end : ks'.trl_end = ks.trl_end
  unass : ks'.unass = ks.unass
  incons : ks'.incons = ks.incons
  alen_ge : ks.alen.toNat ≤ ks'.alen.toNat
  acap : ks'.acap = ks.acap
  nassump : ks'.nassump = ks.nassump
  status : ks'.status = ks.status
  max_v : ks'.max_v = ks.max_v
  max_orig : ks'.max_orig = ks.max_orig
  max_cl : ks'.max_cl = ks.max_cl
  neq : ks'.neq = ks.neq
  lvlArr : ks'.lvlArr = ks.lvlArr
  rsn : ks'.rsn = ks.rsn
  trl : ks'.trl = ks.trl
  vals : ks'.vals = ks.vals
  assump : ks'.assump = ks.assump
  whead : ks'.whead = ks.whead
  wnext : ks'.wnext = ks.wnext
  wblit : ks'.wblit = ks.wblit
  clOff : ks'.clOff = ks.clOff
  clSz : ks'.clSz = ks.clSz
  wtail : ks'.wtail = ks.wtail
  units : ks'.units = ks.units
  arena_prefix : ∀ i < ks.alen.toNat, ks'.arena[i]? = ks.arena[i]?

@[expose] def kittenResolventLits (ks : KittenState) (idx : Nat) : List Nat :=
  let seenTop := ((List.range idx).filterMap fun j =>
    let l := (ks.trl[j]?.getD 0#32).toNat
    if ks.lvlArr[l / 2]?.getD 0#32 = ks.lvl ∧ (ks.flags[l / 2]?.getD 0#32 &&& 2#32) ≠ 0#32
    then some (l ^^^ 1) else none)
  let klLits := ((ks.kl.take ks.nkl.toNat).drop 1).map BitVec.toNat
  seenTop ++ klLits

structure KittenAnaInv (E : KittenSub) (P : (Nat → Bool) → Prop)
    (ks : KittenState) (idx : Nat) : Prop where
  shapes : ks.ShapesOk E
  acap_eq : ks.acap = BitVec.ofNat 32 E.acap
  max_v_eq : ks.max_v = BitVec.ofNat 32 E.effV
  max_orig_eq : ks.max_orig = BitVec.ofNat 32 E.maxOrig
  max_cl_eq : ks.max_cl = BitVec.ofNat 32 E.maxCl
  nv_le : ks.nv.toNat ≤ E.effV
  nc_le : ks.nc.toNat ≤ E.maxCl
  alen_le : ks.alen.toNat ≤ E.acap
  nassump_le : ks.nassump.toNat ≤ E.effV
  nunits_le : (ks.hdrTail[4]?.getD 0#32).toNat ≤ E.effV
  lvl_pos : 0 < ks.lvl.toNat
  idx_le : idx ≤ ks.trl_end.toNat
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
  watches : KittenWatchesOk ks
  assign : KittenBaseAssignOk P ks
  synced : KittenTrailSynced ks
  reasons : KittenReasonOk ks
  nkl_pos : 1 ≤ ks.nkl.toNat
  nkl_le : ks.nkl.toNat ≤ ks.nv.toNat
  nana_le : ks.nana.toNat ≤ ks.nv.toNat
  ana_nodup : ((ks.ana.take ks.nana.toNat).map BitVec.toNat).Nodup
  ana_lt : ∀ i < ks.nana.toNat, (ks.ana[i]?.getD 0#32).toNat < ks.nv.toNat
  flags_seen : ∀ v < ks.nv.toNat,
    ((ks.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32) ↔
      ∃ i < ks.nana.toNat, (ks.ana[i]?.getD 0#32).toNat = v
  kl_nonTop : ∀ i, 1 ≤ i → i < ks.nkl.toNat →
    let l := (ks.kl[i]?.getD 0#32).toNat
    l < 2 * ks.nv.toNat ∧ (ks.flags[l / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
    (ks.lvlArr[l / 2]?.getD 0#32).toNat < ks.lvl.toNat ∧
    ks.vals[l]? = some 2#8
  kl_injective : ∀ v < ks.nv.toNat, (ks.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32 →
    (ks.lvlArr[v]?.getD 0#32).toNat < ks.lvl.toNat →
    ∃ i, 1 ≤ i ∧ i < ks.nkl.toNat ∧ (ks.kl[i]?.getD 0#32).toNat / 2 = v
  kl_nodup : (((ks.kl.take ks.nkl.toNat).drop 1).map (fun l => l.toNat / 2)).Nodup
  open_eq : ks.openCnt.toNat =
    ((List.range idx).filter fun j =>
      let v := (ks.trl[j]?.getD 0#32).toNat / 2
      decide (ks.lvlArr[v]?.getD 0#32 = ks.lvl ∧ (ks.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32)).length
  seen_in_trl : ∀ v < ks.nv.toNat, (ks.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32 →
    ks.lvlArr[v]?.getD 0#32 = ks.lvl →
    ∃ j < ks.trl_end.toNat, (ks.trl[j]?.getD 0#32).toNat / 2 = v
  nant_le : ks.alen.toNat + (ks.hdrTail[3]?.getD 0#32).toNat ≤ E.acap
  ant_ok : ∀ j < (ks.hdrTail[3]?.getD 0#32).toNat,
    (ks.arena[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat

/-- Trail decision literals (`lvl > 0`, `rsn = 0xFFFFFFFF`). -/
@[expose] def kittenTrailDecisions (ks : KittenState) : List Nat :=
  (ks.trl.take ks.trl_end.toNat).filterMap fun l =>
    if 0 < (ks.lvlArr[l.toNat / 2]?.getD 0#32).toNat ∧
       ks.rsn[l.toNat / 2]?.getD 0#32 = 0xFFFFFFFF#32
    then some l.toNat else none

/-- Bound on all clause literals and watch blockers (`< 2 * M`). -/
@[expose] def KittenLitsBounded (M : Nat) (ks : KittenState) : Prop :=
  (∀ cid < ks.nc.toNat, ∀ l ∈ kittenClauseLits ks cid, l < 2 * M) ∧
  (∀ w < 2 * ks.nc.toNat, 2 ≤ kittenClauseSize ks (w / 2) →
    (ks.wblit[w]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat < 2 * M)

/-! ## 4. Full-Strength `FullMem`-Free Pre/Post Bundles (`init`, `add_clause`, `solve`) -/

/-- Full-strength `FullMem`-free postcondition bundle for `kitten_init(hp, nv)`. -/
structure KittenInitFullPost (h : FullHdr) (nv : BitVec 32)
    (gu scr gu' scr' : List (BitVec 32)) : Prop where
  gu_len : gu'.length = 64
  scr_len : scr'.length = h.scratch_cap.toNat
  prefix_eq : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr'[i]? = scr[i]?
  gu_other : ∀ i < 64, i ≠ 5 → i ≠ 33 → gu'[i]? = gu[i]?
  gu5_zero : gu'[5]? = some 0#32
  hw_eq_max : nv.toNat =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').max_v.toNat →
    gu'[33]? = some 0#32
  hw_lt_max : nv.toNat <
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').max_v.toNat →
    gu'[33]? = some 0xFFFFFFFF#32 ∨ nv.toNat ≤ (gu'[33]?.getD 0#32).toNat
  hwmClean : KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu'[33]?.getD 0#32)
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  inv : ∀ P, KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  sync : KittenTrailSynced (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  nv_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv = nv
  nc_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nc = 0#32
  lvl_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').lvl = 0#32
  prop_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').prop = 0#32
  te_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').trl_end = 0#32
  unass_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').unass = nv
  incons_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').incons = 0#32
  nassump_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump = 0#32
  status_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').status = 0#32
  open_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').openCnt = 0#32
  neq_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').neq = 0#32

/-- Full-strength `FullMem`-free postcondition bundle for `kitten_add_clause(hp, lits_ptr, sz)`. -/
structure KittenAddClauseFullPost (P : (Nat → Bool) → Prop) (cap : BitVec 64)
    (gu scr xs gu' scr' : List (BitVec 32)) (sz : BitVec 32) (ok : Bool) : Prop where
  gu_len : gu'.length = 64
  scr_len : scr'.length = cap.toNat
  prefix_eq : ∀ i < (kittenLayoutOfCap cap.toNat).k6Base, scr'[i]? = scr[i]?
  gu_other : ∀ i < 64, i ≠ 5 → i ≠ 33 → gu'[i]? = gu[i]?
  hwmClean : KittenHwmClean (kittenLayoutOfCap cap.toNat) (gu'[33]?.getD 0#32)
    (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr')
  inv : KittenInv (kittenLayoutOfCap cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr')
  sync : KittenTrailSynced (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr')
  lvl_zero : (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr').lvl = 0#32
  nv_eq : (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr').nv =
    (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr).nv
  nassump_eq : (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr').nassump =
    (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr).nassump
  assump_eq : kittenAssumpLits (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr') =
    kittenAssumpLits (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr)
  false_eq : ok = false →
    kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr' =
      kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr
  ge2_pres : 2 ≤ sz.toNat →
    (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr').trl_end =
      (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr).trl_end ∧
    (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr').prop =
      (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr).prop ∧
    (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr').unass =
      (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr).unass ∧
    (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr').incons =
      (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr).incons
  lits_bounded : ∀ M, (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * M) →
    KittenLitsBounded M (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr) →
    (∀ l ∈ kittenTrailLits (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr), l < 2 * M) →
    KittenLitsBounded M (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr') ∧
    (∀ l ∈ kittenTrailLits (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr'), l < 2 * M)
  hwm_mono :
    (gu[33]? = some 0xFFFFFFFF#32 ∧ gu'[33]? = some 0xFFFFFFFF#32) ∨
    (gu[33]? ≠ some 0xFFFFFFFF#32 ∧ gu'[33]? ≠ some 0xFFFFFFFF#32 ∧
      (gu[33]?.getD 0#32).toNat ≤ (gu'[33]?.getD 0#32).toNat ∧
      (gu'[33]?.getD 0#32).toNat ≤
        (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr).max_v.toNat ∧
      ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ (gu'[33]?.getD 0#32).toNat)

/-- Full-strength `FullMem`-free precondition bundle for `kitten_solve(hp, tick_lim)`. -/
structure KittenSolveFullPre (P : (Nat → Bool) → Prop) (h : FullHdr)
    (scr : List (BitVec 32)) : Prop where
  scr_ge : kittenMinScr ≤ h.scratch_cap.toNat
  scr_lt : h.scratch_cap.toNat < dimacsBound
  scr_len : scr.length = h.scratch_cap.toNat
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)

/-- Full-strength `FullMem`-free postcondition bundle for `kitten_solve(hp, tick_lim)`. -/
structure KittenSolveFullPost (P : (Nat → Bool) → Prop) (h : FullHdr)
    (scr scr' : List (BitVec 32)) (r fuel' : BitVec 64) : Prop where
  scr_len : scr'.length = h.scratch_cap.toNat
  fuel_le : fuel'.toNat ≤ h.fuel.toNat
  prefix_eq : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr'[i]? = scr[i]?
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  sync : KittenTrailSynced (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  nv_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv
  tail_eq : kittenTailEq (kittenLayoutOfCap h.scratch_cap.toNat)
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  nassump_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nassump
  assump_eq : kittenAssumpLits (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') =
    kittenAssumpLits (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
  neq_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').neq =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).neq
  res_dom : r = 0#64 ∨ r = 10#64 ∨ r = 20#64
  incons_det :
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).lvl = 0#32 ∧
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).incons ≠ 0#32 →
    r = 20#64
  unsat_ok : r = 20#64 → ∀ β, P β →
    ¬ (unitsCnf (kittenAssumpLits
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr'))).Sat β

end LeanQbe.T.Examples.Kissat.Spec.Kitten
