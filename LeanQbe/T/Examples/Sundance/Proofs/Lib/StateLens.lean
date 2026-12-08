/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Spec.Check.Base
public import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `StateLens` Workspace & Buffer-Carving Library (`Sundance.Proofs.Lib.StateLens`)

Instantiates `FrameCalcExt.StateLens` over the 7-slice `CheckMem` layout
(`[hdr | prob | cert | facts | scope | litMap | subWork]`) so every per-function Sundance WP proof
focuses at most 2–3 active slices and keeps untouched slices inside an opaque `Ws.Rest` atom
(`< 40k` heartbeats, `0` `maxHeartbeats` bumps, `<= std3`).

Also provides:
- `SundanceStateView` 16-word `array64` field read/update lemmas,
- Single-slice and two-disjoint-slice `bytes` splitting (`bytes_slice_eq`, `bytes_two_disjoint`),
- Full `region workPtr workLen` ↔ `CheckMem` carving & collapse for `sundance_check_bytes`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Lib

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec.Check
open scoped LeanQbe.T.FC

@[expose] public section

/-! ## 1. 7-Slice `StateLens` Schema for `CheckMem` -/

/-- The 7 logical memory slices of `CheckMem`. -/
inductive CheckSlice where
  | hdr
  | prob
  | cert
  | facts
  | scope
  | litMap
  | subWork
  deriving DecidableEq, Repr

/-- Canonical slice order matching `CheckMem`. -/
def CheckSlice.all : List CheckSlice :=
  [.hdr, .prob, .cert, .facts, .scope, .litMap, .subWork]

/-- Value type stored in each `CheckSlice`. -/
@[reducible] def CheckSlice.Val : CheckSlice → Type
  | .hdr     => SundanceStateView
  | .prob    => List UInt8
  | .cert    => List UInt8
  | .facts   => List (BitVec 32)
  | .scope   => List (BitVec 32)
  | .litMap  => List (BitVec 32)
  | .subWork => Nat

/-- Concrete 7-slice workspace state matching `CheckMem`. -/
structure CheckWs where
  hdr     : SundanceStateView
  prob    : List UInt8
  cert    : List UInt8
  facts   : List (BitVec 32)
  scope   : List (BitVec 32)
  litMap  : List (BitVec 32)
  subWork : Nat

/-- Project a slice value from `CheckWs`. -/
def CheckWs.get (w : CheckWs) : (i : CheckSlice) → CheckSlice.Val i
  | .hdr     => w.hdr
  | .prob    => w.prob
  | .cert    => w.cert
  | .facts   => w.facts
  | .scope   => w.scope
  | .litMap  => w.litMap
  | .subWork => w.subWork

/-- Update one slice in `CheckWs`. -/
def CheckWs.set (w : CheckWs) : (i : CheckSlice) → CheckSlice.Val i → CheckWs
  | .hdr,     v => { w with hdr := v }
  | .prob,    v => { w with prob := v }
  | .cert,    v => { w with cert := v }
  | .facts,   v => { w with facts := v }
  | .scope,   v => { w with scope := v }
  | .litMap,  v => { w with litMap := v }
  | .subWork, v => { w with subWork := v }

/-- Address anchor tuple for `CheckMem` slices (fixed across a checker call). -/
structure CheckAddrs where
  workPtr    : BitVec 64
  probPtr    : BitVec 64
  certPtr    : BitVec 64
  factPtr    : BitVec 64
  scopePtr   : BitVec 64
  litMapPtr  : BitVec 64
  subWorkPtr : BitVec 64

/-- Extract fixed `CheckAddrs` from a `SundanceStateView`. -/
def CheckAddrs.ofState (st : SundanceStateView) : CheckAddrs :=
  { workPtr    := st.workPtr
    probPtr    := st.probPtr
    certPtr    := st.certPtr
    factPtr    := st.workPtr + st.factOff
    scopePtr   := st.workPtr + st.scopeOff
    litMapPtr  := st.workPtr + st.litMapOff
    subWorkPtr := st.workPtr + st.subWorkOff }

/-- Build a `CheckWs` from `CheckMem` arguments. -/
def CheckWs.ofArgs (st : SundanceStateView) (probBytes certBytes : List UInt8)
    (factTerms scopeWs litMapWs : List (BitVec 32)) : CheckWs :=
  { hdr := st, prob := probBytes, cert := certBytes,
    facts := factTerms, scope := scopeWs, litMap := litMapWs,
    subWork := st.subWorkLen.toNat }

/-- `SetLens` for `CheckMem` over `CheckSlice` and `CheckWs`. -/
def checkSetLens (a : CheckAddrs) : SetLens CheckSlice CheckWs where
  tags := CheckSlice.all
  nodup := by decide
  Val := CheckSlice.Val
  get := CheckWs.get
  set := CheckWs.set
  pred := fun
    | .hdr,     st => SundanceStateAt a.workPtr st
    | .prob,    bs => bytes a.probPtr bs
    | .cert,    bs => bytes a.certPtr bs
    | .facts,   ws => array (t := i32) a.factPtr ws
    | .scope,   ws => array (t := i32) a.scopePtr ws
    | .litMap,  ws => array (t := i32) a.litMapPtr ws
    | .subWork, n  => region a.subWorkPtr n
  get_set_self := by intro s i v; cases i <;> rfl
  get_set_ne := by intro s i j v hne; cases i <;> cases j <;> first | exact absurd rfl hne | rfl

/-- Generic `StateLens` view of `checkSetLens`. -/
abbrev checkStateLens (a : CheckAddrs) : StateLens CheckSlice CheckWs :=
  (checkSetLens a).toStateLens

end -- @[expose] public section

public section

theorem CheckSlice.mem_all (i : CheckSlice) : i ∈ CheckSlice.all := by
  cases i <;> decide

/-- `CheckMem` is spatially identical to `Ws.At (checkStateLens (CheckAddrs.ofState st))`. -/
theorem checkMem_eq_wsAt (st : SundanceStateView) (probBytes certBytes : List UInt8)
    (factTerms scopeWs litMapWs : List (BitVec 32)) :
    CheckMem st probBytes certBytes factTerms scopeWs litMapWs =
      Ws.At (checkStateLens (CheckAddrs.ofState st))
        (CheckWs.ofArgs st probBytes certBytes factTerms scopeWs litMapWs) := by
  funext m
  apply propext
  unfold CheckMem Ws.At checkStateLens checkSetLens SetLens.toStateLens
    CheckSlice.all CheckAddrs.ofState CheckWs.ofArgs CheckWs.get
  simp only [List.map_cons, List.map_nil, Ws.sepL]
  constructor
  · intro hm; framecalc using hm
  · intro hm; framecalc using hm

private theorem atom_hdr (a : CheckAddrs) (w : CheckWs) :
    (checkStateLens a).atom .hdr w = SundanceStateAt a.workPtr w.hdr := rfl
private theorem atom_prob (a : CheckAddrs) (w : CheckWs) :
    (checkStateLens a).atom .prob w = bytes a.probPtr w.prob := rfl
private theorem atom_cert (a : CheckAddrs) (w : CheckWs) :
    (checkStateLens a).atom .cert w = bytes a.certPtr w.cert := rfl
private theorem atom_facts (a : CheckAddrs) (w : CheckWs) :
    (checkStateLens a).atom .facts w = array (t := i32) a.factPtr w.facts := rfl
private theorem atom_subWork (a : CheckAddrs) (w : CheckWs) :
    (checkStateLens a).atom .subWork w = region a.subWorkPtr w.subWork := rfl

/-- Focus `hdr` alone inside `CheckMem`. -/
theorem checkMem_focus_hdr {st : SundanceStateView} {probBytes certBytes : List UInt8}
    {factTerms scopeWs litMapWs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m) :
    (SundanceStateAt st.workPtr st ⋆
      (Ws.Rest (checkStateLens (CheckAddrs.ofState st))
        (CheckWs.ofArgs st probBytes certBytes factTerms scopeWs litMapWs) [.hdr] ⋆ R)) m := by
  rw [checkMem_eq_wsAt] at hm
  have h := Ws.focus1_mem (L := checkStateLens (CheckAddrs.ofState st)) (i := .hdr)
    (CheckSlice.mem_all .hdr) hm
  rwa [atom_hdr] at h

/-- Unfocus `hdr` back into `CheckMem` after updating `st` (preserving all base addresses). -/
theorem checkMem_unfocus_hdr {st st' : SundanceStateView} {probBytes certBytes : List UInt8}
    {factTerms scopeWs litMapWs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (haddr : CheckAddrs.ofState st' = CheckAddrs.ofState st)
    (hsub : st'.subWorkLen = st.subWorkLen)
    (hm : (SundanceStateAt st.workPtr st' ⋆
      (Ws.Rest (checkStateLens (CheckAddrs.ofState st))
        (CheckWs.ofArgs st probBytes certBytes factTerms scopeWs litMapWs) [.hdr] ⋆ R)) m) :
    (CheckMem st' probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m := by
  rw [checkMem_eq_wsAt, haddr]
  let w := CheckWs.ofArgs st probBytes certBytes factTerms scopeWs litMapWs
  let w' := CheckWs.ofArgs st' probBytes certBytes factTerms scopeWs litMapWs
  have hag : Ws.AgreeOutside (checkStateLens (CheckAddrs.ofState st)) [.hdr] w w' := by
    intro k _ hne
    cases k with
    | hdr => exact absurd List.mem_cons_self hne
    | prob | cert | facts | scope | litMap => rfl
    | subWork => simp [checkStateLens, checkSetLens, SetLens.toStateLens, w, w', CheckWs.ofArgs,
        CheckWs.get, hsub]
  have hm' : ((checkStateLens (CheckAddrs.ofState st)).atom .hdr w' ⋆
      (Ws.Rest (checkStateLens (CheckAddrs.ofState st)) w [.hdr] ⋆ R)) m := hm
  exact Ws.unfocus1_mem (L := checkStateLens (CheckAddrs.ofState st)) (i := .hdr)
    (CheckSlice.mem_all .hdr) hag hm'

/-- Focus `subWork` alone inside `CheckMem` (keeping all other 6 slices inside `Ws.Rest`). -/
theorem checkMem_focus_subWork {st : SundanceStateView} {probBytes certBytes : List UInt8}
    {factTerms scopeWs litMapWs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m) :
    (region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
      (Ws.Rest (checkStateLens (CheckAddrs.ofState st))
        (CheckWs.ofArgs st probBytes certBytes factTerms scopeWs litMapWs) [.subWork] ⋆ R)) m := by
  rw [checkMem_eq_wsAt] at hm
  have h := Ws.focus1_mem (L := checkStateLens (CheckAddrs.ofState st)) (i := .subWork)
    (CheckSlice.mem_all .subWork) hm
  rwa [atom_subWork] at h

/-- Unfocus `subWork` back into `CheckMem`. -/
theorem checkMem_unfocus_subWork {st : SundanceStateView} {probBytes certBytes : List UInt8}
    {factTerms scopeWs litMapWs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
      (Ws.Rest (checkStateLens (CheckAddrs.ofState st))
        (CheckWs.ofArgs st probBytes certBytes factTerms scopeWs litMapWs) [.subWork] ⋆ R)) m) :
    (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m := by
  rw [checkMem_eq_wsAt]
  let w := CheckWs.ofArgs st probBytes certBytes factTerms scopeWs litMapWs
  have hm' : ((checkStateLens (CheckAddrs.ofState st)).atom .subWork w ⋆
      (Ws.Rest (checkStateLens (CheckAddrs.ofState st)) w [.subWork] ⋆ R)) m := hm
  exact Ws.unfocus1_mem (L := checkStateLens (CheckAddrs.ofState st)) (i := .subWork)
    (CheckSlice.mem_all .subWork)
    (Ws.AgreeOutside.refl (checkStateLens (CheckAddrs.ofState st)) [.subWork] w) hm'

/-- Focus `(hdr, prob, cert)` inside `CheckMem` (hiding `facts, scope, litMap, subWork`). -/
theorem checkMem_focus3_hpc {st : SundanceStateView} {probBytes certBytes : List UInt8}
    {factTerms scopeWs litMapWs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m) :
    (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆
      (Ws.Rest (checkStateLens (CheckAddrs.ofState st))
        (CheckWs.ofArgs st probBytes certBytes factTerms scopeWs litMapWs)
        [.hdr, .prob, .cert] ⋆ R)) m := by
  rw [checkMem_eq_wsAt] at hm
  have h := Ws.focus3_mem (L := checkStateLens (CheckAddrs.ofState st))
    (i := .hdr) (j := .prob) (k := .cert)
    (CheckSlice.mem_all .hdr) (CheckSlice.mem_all .prob) (CheckSlice.mem_all .cert)
    (by decide) (by decide) (by decide) hm
  rw [atom_hdr, atom_prob, atom_cert] at h
  framecalc using h

/-- Unfocus `(hdr, prob, cert)` back into `CheckMem` (unchanged state). -/
theorem checkMem_unfocus3_hpc {st : SundanceStateView} {probBytes certBytes : List UInt8}
    {factTerms scopeWs litMapWs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆
      (Ws.Rest (checkStateLens (CheckAddrs.ofState st))
        (CheckWs.ofArgs st probBytes certBytes factTerms scopeWs litMapWs)
        [.hdr, .prob, .cert] ⋆ R)) m) :
    (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m := by
  rw [checkMem_eq_wsAt]
  let w := CheckWs.ofArgs st probBytes certBytes factTerms scopeWs litMapWs
  have hm' : ((checkStateLens (CheckAddrs.ofState st)).atom .hdr w ⋆
      ((checkStateLens (CheckAddrs.ofState st)).atom .prob w ⋆
        ((checkStateLens (CheckAddrs.ofState st)).atom .cert w ⋆
          (Ws.Rest (checkStateLens (CheckAddrs.ofState st)) w
            [.hdr, .prob, .cert] ⋆ R)))) m := by
    rw [atom_hdr, atom_prob, atom_cert]
    framecalc using hm
  exact Ws.unfocus3_mem (L := checkStateLens (CheckAddrs.ofState st))
    (i := .hdr) (j := .prob) (k := .cert)
    (CheckSlice.mem_all .hdr) (CheckSlice.mem_all .prob) (CheckSlice.mem_all .cert)
    (by decide) (by decide) (by decide)
    (Ws.AgreeOutside.refl (checkStateLens (CheckAddrs.ofState st)) [.hdr, .prob, .cert] w) hm'

/-- Focus `facts` alone inside `CheckMem`. -/
theorem checkMem_focus_facts {st : SundanceStateView} {probBytes certBytes : List UInt8}
    {factTerms scopeWs litMapWs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m) :
    (array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      (Ws.Rest (checkStateLens (CheckAddrs.ofState st))
        (CheckWs.ofArgs st probBytes certBytes factTerms scopeWs litMapWs) [.facts] ⋆ R)) m := by
  rw [checkMem_eq_wsAt] at hm
  have h := Ws.focus1_mem (L := checkStateLens (CheckAddrs.ofState st)) (i := .facts)
    (CheckSlice.mem_all .facts) hm
  rwa [atom_facts] at h

/-- Unfocus updated `factTerms'` back into `CheckMem`. -/
theorem checkMem_unfocus_facts {st : SundanceStateView} {probBytes certBytes : List UInt8}
    {factTerms factTerms' scopeWs litMapWs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) (st.workPtr + st.factOff) factTerms' ⋆
      (Ws.Rest (checkStateLens (CheckAddrs.ofState st))
        (CheckWs.ofArgs st probBytes certBytes factTerms scopeWs litMapWs) [.facts] ⋆ R)) m) :
    (CheckMem st probBytes certBytes factTerms' scopeWs litMapWs ⋆ R) m := by
  rw [checkMem_eq_wsAt]
  let w := CheckWs.ofArgs st probBytes certBytes factTerms scopeWs litMapWs
  let w' := CheckWs.ofArgs st probBytes certBytes factTerms' scopeWs litMapWs
  have hag : Ws.AgreeOutside (checkStateLens (CheckAddrs.ofState st)) [.facts] w w' := by
    intro k _ hne
    cases k with
    | facts => exact absurd List.mem_cons_self hne
    | _ => rfl
  have hm' : ((checkStateLens (CheckAddrs.ofState st)).atom .facts w' ⋆
      (Ws.Rest (checkStateLens (CheckAddrs.ofState st)) w [.facts] ⋆ R)) m := hm
  exact Ws.unfocus1_mem (L := checkStateLens (CheckAddrs.ofState st)) (i := .facts)
    (CheckSlice.mem_all .facts) hag hm'

/-! ## 2. `SundanceStateView` 16-Word Header Lemmas -/

/-- Reconstruct a `SundanceStateView` from any 16-element `List (BitVec 64)`. -/
@[expose] def SundanceStateView.ofWords64 (ws : List (BitVec 64)) : SundanceStateView :=
  { probPtr    := ws.getD 0 0#64
    probLen    := ws.getD 1 0#64
    certPtr    := ws.getD 2 0#64
    certLen    := ws.getD 3 0#64
    workPtr    := ws.getD 4 0#64
    workLen    := ws.getD 5 0#64
    nProbNodes := ws.getD 6 0#64
    nCertNodes := ws.getD 7 0#64
    nSteps     := ws.getD 8 0#64
    maxDepth   := ws.getD 9 0#64
    factOff    := ws.getD 10 0#64
    scopeOff   := ws.getD 11 0#64
    litMapOff  := ws.getD 12 0#64
    subWorkOff := ws.getD 13 0#64
    subWorkLen := ws.getD 14 0#64
    curStep    := ws.getD 15 0#64 }

theorem SundanceStateView.toWords64_ofWords64 {ws : List (BitVec 64)} (h : ws.length = 16) :
    (SundanceStateView.ofWords64 ws).toWords64 = ws := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ |
    ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | ⟨w12, _ | ⟨w13, _ | ⟨w14, _ |
    ⟨w15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  rfl

theorem SundanceStateAt_eq_array64 (p : BitVec 64) (st : SundanceStateView) :
    SundanceStateAt p st = array64 p st.toWords64 := by
  unfold SundanceStateAt
  rw [array64_eq_array]

theorem SundanceStateAt_of_array64 {p : BitVec 64} {ws : List (BitVec 64)} (hlen : ws.length = 16)
    {m : Mem 64} (hm : array64 p ws m) :
    SundanceStateAt p (SundanceStateView.ofWords64 ws) m := by
  rw [SundanceStateAt_eq_array64, SundanceStateView.toWords64_ofWords64 hlen]
  exact hm

theorem SundanceStateView.set_curStep (st : SundanceStateView) (s : BitVec 64) :
    st.toWords64.set 15 s = ({ st with curStep := s }).toWords64 := rfl

theorem SundanceStateView.set_probFields (st : SundanceStateView) (pp pl np : BitVec 64) :
    ((st.toWords64.set 0 pp).set 1 pl).set 6 np =
      ({ st with probPtr := pp, probLen := pl, nProbNodes := np }).toWords64 := rfl

theorem SundanceStateView.set_certFields (st : SundanceStateView) (cp cl ns : BitVec 64) :
    ((st.toWords64.set 2 cp).set 3 cl).set 8 ns =
      ({ st with certPtr := cp, certLen := cl, nSteps := ns }).toWords64 := rfl

/-! ## 3. Single-Slice & Two-Disjoint-Slice `bytes` Splitting -/

/-- Split a contiguous `sliceBytes bs off len` out of `bytes p bs`. -/
theorem bytes_split_sliceBytes (p : BitVec 64) (bs : List UInt8) (off len : Nat)
    (hle : off + len ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    bytes p bs =
      (bytes (p + BitVec.ofNat 64 off) (sliceBytes bs off len) ⋆
        (bytes p (bs.take off) ⋆
         bytes (p + BitVec.ofNat 64 (off + len)) (bs.drop (off + len)))) :=
  bytes_slice p bs off len hle hfit

/-- Split two disjoint slices `[aOff, aOff + aLen)` and `[bOff, bOff + bLen)` out of `bytes p bs`
into an existential frame `F` so external sub-checkers (`lfk_check_bytes`, `bvpoly_check_bytes`,
`lrat_check_bytes`) can be invoked directly with zero overlap. -/
theorem bytes_split_two_disjoint (p : BitVec 64) (bs : List UInt8)
    (aOff aLen bOff bLen : Nat)
    (ha : aOff + aLen ≤ bs.length) (hb : bOff + bLen ≤ bs.length)
    (hdisj : aOff + aLen ≤ bOff ∨ bOff + bLen ≤ aOff)
    (hfit : bs.length ≤ 2 ^ 64) :
    ∃ F : Mem 64 → Prop,
      bytes p bs =
        (bytes (p + BitVec.ofNat 64 aOff) (sliceBytes bs aOff aLen) ⋆
          bytes (p + BitVec.ofNat 64 bOff) (sliceBytes bs bOff bLen) ⋆ F) := by
  rcases hdisj with hab | hba
  · have h1 := bytes_slice p bs aOff aLen ha hfit
    have hdLen : (bs.drop (aOff + aLen)).length = bs.length - (aOff + aLen) := List.length_drop
    have h2 := bytes_slice (p + BitVec.ofNat 64 (aOff + aLen)) (bs.drop (aOff + aLen))
      (bOff - (aOff + aLen)) bLen (by omega) (by omega)
    have haddr : p + BitVec.ofNat 64 (aOff + aLen) + BitVec.ofNat 64 (bOff - (aOff + aLen)) =
        p + BitVec.ofNat 64 bOff := by
      rw [ptr_add_ofNat_assoc, show aOff + aLen + (bOff - (aOff + aLen)) = bOff by omega]
    have hslice : ((bs.drop (aOff + aLen)).drop (bOff - (aOff + aLen))).take bLen =
        sliceBytes bs bOff bLen := by
      rw [List.drop_drop, show aOff + aLen + (bOff - (aOff + aLen)) = bOff by omega]
      rfl
    rw [haddr, hslice] at h2
    refine ⟨bytes p (bs.take aOff) ⋆
      bytes (p + BitVec.ofNat 64 (aOff + aLen))
        ((bs.drop (aOff + aLen)).take (bOff - (aOff + aLen))) ⋆
      bytes (p + BitVec.ofNat 64 (aOff + aLen) +
          BitVec.ofNat 64 (bOff - (aOff + aLen) + bLen))
        ((bs.drop (aOff + aLen)).drop (bOff - (aOff + aLen) + bLen)), ?_⟩
    funext m; apply propext
    rw [h1, h2]
    simp only [sliceBytes]
    exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩
  · have h1 := bytes_slice p bs bOff bLen hb hfit
    have hdLen : (bs.drop (bOff + bLen)).length = bs.length - (bOff + bLen) := List.length_drop
    have h2 := bytes_slice (p + BitVec.ofNat 64 (bOff + bLen)) (bs.drop (bOff + bLen))
      (aOff - (bOff + bLen)) aLen (by omega) (by omega)
    have haddr : p + BitVec.ofNat 64 (bOff + bLen) + BitVec.ofNat 64 (aOff - (bOff + bLen)) =
        p + BitVec.ofNat 64 aOff := by
      rw [ptr_add_ofNat_assoc, show bOff + bLen + (aOff - (bOff + bLen)) = aOff by omega]
    have hslice : ((bs.drop (bOff + bLen)).drop (aOff - (bOff + bLen))).take aLen =
        sliceBytes bs aOff aLen := by
      rw [List.drop_drop, show bOff + bLen + (aOff - (bOff + bLen)) = aOff by omega]
      rfl
    rw [haddr, hslice] at h2
    refine ⟨bytes p (bs.take bOff) ⋆
      bytes (p + BitVec.ofNat 64 (bOff + bLen))
        ((bs.drop (bOff + bLen)).take (aOff - (bOff + bLen))) ⋆
      bytes (p + BitVec.ofNat 64 (bOff + bLen) +
          BitVec.ofNat 64 (aOff - (bOff + bLen) + aLen))
        ((bs.drop (bOff + bLen)).drop (aOff - (bOff + bLen) + aLen)), ?_⟩
    funext m; apply propext
    rw [h1, h2]
    simp only [sliceBytes]
    exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

/-! ## 4. Full `region workPtr workLen` ↔ `CheckMem` Carving & Collapse -/

/-- Carve `region workPtr workLen` into the 128B header `SundanceStateAt` plus trailing region. -/
theorem region_carve_state_hdr {workPtr : BitVec 64} {workLen : Nat}
    (h128 : 128 ≤ workLen) (hfit : workLen ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region workPtr workLen ⋆ R) m) :
    ∃ st : SundanceStateView,
      (SundanceStateAt workPtr st ⋆
        region (workPtr + 128#64) (workLen - 128) ⋆ R) m := by
  have hstep : 8 * 16 ≤ workLen := by omega
  obtain ⟨ws, hwsLen, hm1⟩ := region_carve_array64_frame hstep hfit hm
  refine ⟨SundanceStateView.ofWords64 ws, ?_⟩
  have h128eq : BitVec.ofNat 64 (8 * 16) = 128#64 := rfl
  rw [h128eq] at hm1
  have hst : SundanceStateAt workPtr (SundanceStateView.ofWords64 ws) = array64 workPtr ws := by
    rw [SundanceStateAt_eq_array64, SundanceStateView.toWords64_ofWords64 hwsLen]
  rw [hst]
  framecalc using hm1

/-- Collapse `SundanceStateAt` plus trailing region back into `region workPtr workLen`. -/
theorem state_hdr_collapse_region {workPtr : BitVec 64} {workLen : Nat}
    {st : SundanceStateView} (h128 : 128 ≤ workLen) (hfit : workLen ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SundanceStateAt workPtr st ⋆
      region (workPtr + 128#64) (workLen - 128) ⋆ R) m) :
    (region workPtr workLen ⋆ R) m := by
  rw [SundanceStateAt_eq_array64] at hm
  have hmA : (array64 workPtr st.toWords64 ⋆
      (region (workPtr + 128#64) (workLen - 128) ⋆ R)) m := by
    framecalc using hm
  have hreg : (region workPtr 128 ⋆ (region (workPtr + 128#64) (workLen - 128) ⋆ R)) m :=
    sep_mono (P := array64 workPtr st.toWords64) (P' := region workPtr 128)
      (fun _ h => array64_to_region_len (n := 16)
        (sundanceStateView_toWords64_length st) (by omega) h) hmA
  have h2 : ((region workPtr 128 ⋆ region (workPtr + 128#64) (workLen - 128)) ⋆ R) m := by
    framecalc using hreg
  rwa [region_merge_of_sum rfl (by omega : 128 + (workLen - 128) = workLen) hfit] at h2

/-- Carve the post-header scratch region `[128, workLen)` into `factTerms`, `scopeWs`,
`litMapWs = []`, `subWork`, plus padding/tail remainder `remPred`. -/
theorem region_carve_work_slices {workPtr : BitVec 64} {workLen nSteps maxDepth subWorkLen : Nat}
    (hlay : (computeSundanceWorkLayout nSteps maxDepth 0 subWorkLen).totalBytes ≤ workLen)
    (hsubAligned : subWorkLen % 8 = 0)
    (hfit : workLen ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region (workPtr + 128#64) (workLen - 128) ⋆ R) m) :
    let lay := computeSundanceWorkLayout nSteps maxDepth 0 subWorkLen
    ∃ (factTerms scopeWs : List (BitVec 32)) (Pad : Mem 64 → Prop),
      factTerms.length = nSteps ∧
      scopeWs.length = 2 * maxDepth ∧
      (∀ (ft' sc' : List (BitVec 32)) (m' : Mem 64),
        ft'.length = nSteps → sc'.length = 2 * maxDepth →
        (array (t := i32) (workPtr + BitVec.ofNat 64 lay.factOff) ft' ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 lay.scopeOff) sc' ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 lay.litMapOff) ([] : List (BitVec 32)) ⋆
          region (workPtr + BitVec.ofNat 64 lay.subWorkOff) subWorkLen ⋆ Pad ⋆ R) m' →
        (region (workPtr + 128#64) (workLen - 128) ⋆ R) m') ∧
      (array (t := i32) (workPtr + BitVec.ofNat 64 lay.factOff) factTerms ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 lay.scopeOff) scopeWs ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 lay.litMapOff) ([] : List (BitVec 32)) ⋆
        region (workPtr + BitVec.ofNat 64 lay.subWorkOff) subWorkLen ⋆ Pad ⋆ R) m := by
  intro lay
  have hlay' : lay.totalBytes ≤ workLen := hlay
  have hfactOff : lay.factOff = 128 := rfl
  have hscopeGe : 128 + 4 * nSteps ≤ lay.scopeOff := by
    simp only [lay, computeSundanceWorkLayout, sundanceStateHeaderBytes,
      LeanQbe.T.Examples.Cpc.Wire.cpcStateHeaderBytes,
      LeanQbe.T.Examples.Cpc.Wire.align8]
    omega
  have hscopeMod : lay.scopeOff % 8 = 0 := by
    simp only [lay, computeSundanceWorkLayout, sundanceStateHeaderBytes,
      LeanQbe.T.Examples.Cpc.Wire.cpcStateHeaderBytes,
      LeanQbe.T.Examples.Cpc.Wire.align8]
    omega
  have hlitEq : lay.litMapOff = lay.scopeOff + 8 * maxDepth := by
    have h1 : lay.litMapOff =
        LeanQbe.T.Examples.Cpc.Wire.align8
          (lay.scopeOff + maxDepth * LeanQbe.T.Examples.Cpc.Wire.scopeEntryBytes) := rfl
    rw [h1]
    simp only [LeanQbe.T.Examples.Cpc.Wire.scopeEntryBytes,
      LeanQbe.T.Examples.Cpc.Wire.align8]
    omega
  have hsubEq : lay.subWorkOff = lay.litMapOff := by
    have h1 : lay.subWorkOff =
        LeanQbe.T.Examples.Cpc.Wire.align8
          (lay.litMapOff + 0 * litMapEntryBytes) := rfl
    rw [h1]
    simp only [Nat.zero_mul, Nat.add_zero, LeanQbe.T.Examples.Cpc.Wire.align8]
    omega
  have htotEq : lay.totalBytes = lay.subWorkOff + subWorkLen := by
    have h1 : lay.totalBytes =
        LeanQbe.T.Examples.Cpc.Wire.align8 (lay.subWorkOff + subWorkLen) := rfl
    rw [h1]
    simp only [LeanQbe.T.Examples.Cpc.Wire.align8]
    omega
  have h128le : 128 ≤ workLen := by omega
  -- Split [128, workLen) into [128, 128 + 4*nSteps) + pad1 + [scopeOff, scopeOff + 8*maxDepth)
  -- + [subWorkOff, subWorkOff + subWorkLen) + tail
  let pad1 := lay.scopeOff - (128 + 4 * nSteps)
  let tail := workLen - (lay.subWorkOff + subWorkLen)
  have hsum1 : 4 * nSteps + (workLen - 128 - 4 * nSteps) = workLen - 128 := by omega
  obtain ⟨ft, hftLen, hm1⟩ :=
    region_carve_array32_frame (cnt := nSteps) (by omega) (by omega) hm
  have hptr1 : workPtr + 128#64 + BitVec.ofNat 64 (4 * nSteps) =
      workPtr + BitVec.ofNat 64 (128 + 4 * nSteps) := by
    change workPtr + BitVec.ofNat 64 128 + BitVec.ofNat 64 (4 * nSteps) = _
    exact ptr_add_ofNat_assoc workPtr 128 (4 * nSteps)
  rw [hptr1] at hm1
  have hsp1 := region_split_eq (a := workPtr + BitVec.ofNat 64 (128 + 4 * nSteps))
    (n1 := pad1) (n2 := workLen - lay.scopeOff) (n := workLen - 128 - 4 * nSteps)
    (by omega) (by omega)
  have hptr2 : workPtr + BitVec.ofNat 64 (128 + 4 * nSteps) + BitVec.ofNat 64 pad1 =
      workPtr + BitVec.ofNat 64 lay.scopeOff := by
    rw [ptr_add_ofNat_assoc]
    exact congrArg (workPtr + BitVec.ofNat 64 ·) (by omega)
  rw [hptr2] at hsp1
  have hm2 : (region (workPtr + BitVec.ofNat 64 lay.scopeOff) (workLen - lay.scopeOff) ⋆
      (array (t := i32) (workPtr + 128#64) ft ⋆
        region (workPtr + BitVec.ofNat 64 (128 + 4 * nSteps)) pad1 ⋆ R)) m := by
    rw [hsp1] at hm1
    framecalc using hm1
  obtain ⟨sc, hscLen, hm3⟩ :=
    region_carve_array32_frame (cnt := 2 * maxDepth) (by omega) (by omega) hm2
  have hptr3 : workPtr + BitVec.ofNat 64 lay.scopeOff + BitVec.ofNat 64 (4 * (2 * maxDepth)) =
      workPtr + BitVec.ofNat 64 lay.subWorkOff := by
    rw [ptr_add_ofNat_assoc]
    exact congrArg (workPtr + BitVec.ofNat 64 ·) (by omega)
  rw [hptr3] at hm3
  have hsp2 := region_split_eq (a := workPtr + BitVec.ofNat 64 lay.subWorkOff)
    (n1 := subWorkLen) (n2 := tail) (n := workLen - lay.scopeOff - 4 * (2 * maxDepth))
    (by omega) (by omega)
  let Pad : Mem 64 → Prop :=
    region (workPtr + BitVec.ofNat 64 (128 + 4 * nSteps)) pad1 ⋆
    region (workPtr + BitVec.ofNat 64 lay.subWorkOff + BitVec.ofNat 64 subWorkLen) tail
  refine ⟨ft, sc, Pad, hftLen, hscLen, ?_, ?_⟩
  · intro ft' sc' m' hft' hsc' hm'
    rw [array_nil] at hm'
    have h1 : (region (workPtr + 128#64) (4 * nSteps) ⋆
        region (workPtr + BitVec.ofNat 64 (128 + 4 * nSteps)) pad1 ⋆
        region (workPtr + BitVec.ofNat 64 lay.scopeOff) (4 * (2 * maxDepth)) ⋆
        region (workPtr + BitVec.ofNat 64 lay.subWorkOff) subWorkLen ⋆
        region (workPtr + BitVec.ofNat 64 lay.subWorkOff + BitVec.ofNat 64 subWorkLen) tail ⋆
        R) m' := by
      have ha : (array (t := i32) (workPtr + 128#64) ft' ⋆
          (array (t := i32) (workPtr + BitVec.ofNat 64 lay.scopeOff) sc' ⋆
            (region (workPtr + BitVec.ofNat 64 (128 + 4 * nSteps)) pad1 ⋆
              region (workPtr + BitVec.ofNat 64 lay.subWorkOff) subWorkLen ⋆
              region (workPtr + BitVec.ofNat 64 lay.subWorkOff + BitVec.ofNat 64 subWorkLen) tail ⋆
              R))) m' := by
        dsimp only [Pad] at hm'
        rw [hfactOff] at hm'
        framecalc using hm'
      have hb : (region (workPtr + 128#64) (4 * nSteps) ⋆
          (array (t := i32) (workPtr + BitVec.ofNat 64 lay.scopeOff) sc' ⋆
            (region (workPtr + BitVec.ofNat 64 (128 + 4 * nSteps)) pad1 ⋆
              region (workPtr + BitVec.ofNat 64 lay.subWorkOff) subWorkLen ⋆
              region (workPtr + BitVec.ofNat 64 lay.subWorkOff + BitVec.ofNat 64 subWorkLen) tail ⋆
              R))) m' :=
        sep_mono (fun _ h => array_i32_to_region_len hft' (by omega) h) ha
      have hc : (array (t := i32) (workPtr + BitVec.ofNat 64 lay.scopeOff) sc' ⋆
          (region (workPtr + 128#64) (4 * nSteps) ⋆
            region (workPtr + BitVec.ofNat 64 (128 + 4 * nSteps)) pad1 ⋆
            region (workPtr + BitVec.ofNat 64 lay.subWorkOff) subWorkLen ⋆
            region (workPtr + BitVec.ofNat 64 lay.subWorkOff + BitVec.ofNat 64 subWorkLen) tail ⋆
            R)) m' := by
        framecalc using hb
      have hd : (region (workPtr + BitVec.ofNat 64 lay.scopeOff) (4 * (2 * maxDepth)) ⋆
          (region (workPtr + 128#64) (4 * nSteps) ⋆
            region (workPtr + BitVec.ofNat 64 (128 + 4 * nSteps)) pad1 ⋆
            region (workPtr + BitVec.ofNat 64 lay.subWorkOff) subWorkLen ⋆
            region (workPtr + BitVec.ofNat 64 lay.subWorkOff + BitVec.ofNat 64 subWorkLen) tail ⋆
            R)) m' :=
        sep_mono (fun _ h => array_i32_to_region_len hsc' (by omega) h) hc
      framecalc using hd
    have h2 : ((region (workPtr + 128#64) (4 * nSteps) ⋆
        region (workPtr + BitVec.ofNat 64 (128 + 4 * nSteps)) pad1) ⋆
        (region (workPtr + BitVec.ofNat 64 lay.scopeOff) (4 * (2 * maxDepth)) ⋆
        (region (workPtr + BitVec.ofNat 64 lay.subWorkOff) subWorkLen ⋆
        region (workPtr + BitVec.ofNat 64 lay.subWorkOff + BitVec.ofNat 64 subWorkLen) tail)) ⋆
        R) m' := by
      framecalc using h1
    rw [region_merge_of_sum rfl (by omega : subWorkLen + tail =
          workLen - lay.scopeOff - 4 * (2 * maxDepth)) (by omega)] at h2
    rw [region_merge_of_sum hptr3.symm (by omega : 4 * (2 * maxDepth) +
          (workLen - lay.scopeOff - 4 * (2 * maxDepth)) = workLen - lay.scopeOff) (by omega)] at h2
    rw [region_merge_of_sum hptr1.symm (by omega : 4 * nSteps + pad1 = lay.scopeOff - 128)
          (by omega)] at h2
    have h3 : ((region (workPtr + 128#64) (lay.scopeOff - 128) ⋆
        region (workPtr + BitVec.ofNat 64 lay.scopeOff) (workLen - lay.scopeOff)) ⋆ R) m' := by
      framecalc using h2
    have hptrMid : workPtr + BitVec.ofNat 64 lay.scopeOff =
        workPtr + 128#64 + BitVec.ofNat 64 (lay.scopeOff - 128) := by
      change _ = workPtr + BitVec.ofNat 64 128 + BitVec.ofNat 64 (lay.scopeOff - 128)
      rw [ptr_add_ofNat_assoc]
      exact congrArg (workPtr + BitVec.ofNat 64 ·) (by omega)
    rwa [region_merge_of_sum hptrMid (by omega : lay.scopeOff - 128 + (workLen - lay.scopeOff) =
          workLen - 128) (by omega)] at h3
  · rw [array_nil, hfactOff]
    rw [hsp2] at hm3
    dsimp only [Pad]
    framecalc using hm3

end

end LeanQbe.T.Examples.Sundance.Proofs.Lib
