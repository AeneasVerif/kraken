/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Arf
public import LeanQbe.T.Examples.Flint.Src.Arb
public import LeanQbe.T.Examples.Flint.Src.Acb
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.Mag
public import LeanQbe.T.Examples.Flint.Spec.ArfOom
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
public import LeanQbe.T.Examples.Flint.Proofs.AcbMath
import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
import LeanQbe.T.Examples.Flint.Proofs.ArfOom
import LeanQbe.T.Examples.Flint.Proofs.ArbModule
import LeanQbe.T.Examples.Flint.Proofs.AcbCore
import LeanQbe.T.Examples.Flint.Proofs.AcbArith
import LeanQbe.T.Examples.Flint.Proofs.AcbPolar
import LeanQbe.T.Examples.Flint.Proofs.AcbTrans
import LeanQbe.T.Examples.Flint.Proofs.AcbModule
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Flat
import LeanQbe.T.FlatLemmas
import LeanQbe.T.GroupLfpLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Core `RoRemap` Engine, Free-Block Finder, & Domain Lemmas (`CaDepsBridgeAcbCore.lean`)

Reusable zero-`sorry`, `<= std3` infrastructure supporting `CaDepsBridgeAcb.lean`:
* 3-way read-only pointer-remapping specification transformer `Spec.roLiftMask`, static `RoTag`
  checker, and kernel-checked `wp_roLiftMask_of_checked` + `42` `roChecked_*` proofs (`Arf`/`Arb`/
  `Acb`).
* Constructive free-256B-block finder (`find_two_free_blocks`), `exact_dom_cancel`,
  `roLift_sep_split`, exact-domain & uniqueness lemmas, and byte-copy builders (`acbReads_copy_at`,
  `bigRatReads_copy_at`, `caArbCtx_free_blocks`, `acbSlot_free_blocks`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Arf
open LeanQbe.T.Examples.Flint.Src.Arb
open LeanQbe.T.Examples.Flint.Src.Acb
open LeanQbe.T.Examples.Flint.Spec

/-! ## 1. Kernel-Checked Read-Only Pointer-Remapping Engine (`RoRemap`) -/

@[expose] public section

/-- One read-only byte-block remapping `(pC1, pC2, pR, sz)`: `sz` bytes at `pC1` in `mC1` and
`pC2` in `mC2` are exact copies of the `sz` bytes at `pR` in `mR`. -/
structure RoEntry where
  pC1 : BitVec 64
  pC2 : BitVec 64
  pR : BitVec 64
  sz : Nat

/-- Three-way read-only heap configuration (`mC1 ∩ mC2 = ∅`, byte-exact copies of `mR`). -/
structure RoCfg where
  mC1 : Mem 64
  mC2 : Mem 64
  mR : Mem 64
  entries : List RoEntry

/-- Structural invariant on `RoCfg`: the two clean copies `mC1, mC2` are disjoint from each other
and every entry's `sz` bytes match `mR` byte-for-byte (and are mapped in `mR`). -/
def RoCfg.Wf (cfg : RoCfg) : Prop :=
  cfg.mC1.inter cfg.mC2 = ∅ ∧
  ∀ e ∈ cfg.entries, ∀ j : Nat, j < e.sz →
    cfg.mC1[e.pC1 + BitVec.ofNat 64 j]? = cfg.mR[e.pR + BitVec.ofNat 64 j]? ∧
    cfg.mC2[e.pC2 + BitVec.ofNat 64 j]? = cfg.mR[e.pR + BitVec.ofNat 64 j]? ∧
    (cfg.mR[e.pR + BitVec.ofNat 64 j]?).isSome

/-- Typed relation asserting a 64-bit value tuple matches a read-only entry `e`. -/
def ValRelEntry : (t : Ty) → Val t → Val t → Val t → RoEntry → Prop
  | .bits 64, x1, x2, xR, e => x1 = e.pC1 ∧ x2 = e.pC2 ∧ xR = e.pR
  | _, _, _, _, _ => False

/-- Argument relation matching a read-only mask `mask : List (Option Nat)`: each position is
either identical (`x1 = x2 = xR`) or (when `mask[i] = some sz`) a `sz`-byte entry in `cfg`. -/
def ArgsRelMask (cfg : RoCfg) :
    {ts : List Ty} → List (Option Nat) → Tup Val ts → Tup Val ts → Tup Val ts → Prop
  | [], _, (), (), () => True
  | t :: _, m :: ms, (x1, xs1), (x2, xs2), (xR, xsR) =>
      ((x1 = xR ∧ x2 = xR) ∨
        ∃ (sz : Nat) (e : RoEntry),
          m = some sz ∧ e ∈ cfg.entries ∧ sz ≤ e.sz ∧ ValRelEntry t x1 x2 xR e) ∧
      ArgsRelMask cfg ms xs1 xs2 xsR
  | _ :: _, [], _, _, _ => False

/-- Mask-indexed 3-way read-only lift of any specification `S : Spec as bs`. -/
def Spec.roLiftMask {as bs : List Ty} (S : Spec as bs) (mask : List (Option Nat)) :
    Spec as bs :=
  fun xsR m Q X =>
    ∃ (cfg : RoCfg) (mW : Mem 64) (xs1 xs2 : Tup Val as) (P1 P2 : Post bs) (E1 E2 : XPost),
      cfg.Wf ∧ m = mW.union cfg.mR ∧
      mW.inter cfg.mR = ∅ ∧ mW.inter cfg.mC1 = ∅ ∧ mW.inter cfg.mC2 = ∅ ∧
      ArgsRelMask cfg mask xs1 xs2 xsR ∧
      S xs1 (mW.union cfg.mC1) P1 E1 ∧
      S xs2 (mW.union cfg.mC2) P2 E2 ∧
      (∀ r (mW' : Mem 64), mW'.inter cfg.mR = ∅ → mW'.inter cfg.mC1 = ∅ → mW'.inter cfg.mC2 = ∅ →
        P1 r (mW'.union cfg.mC1) → P2 r (mW'.union cfg.mC2) → Q r (mW'.union cfg.mR)) ∧
      (∀ g cs ys (mW' : Mem 64), mW'.inter cfg.mR = ∅ → mW'.inter cfg.mC1 = ∅ →
        mW'.inter cfg.mC2 = ∅ →
        E1 g cs ys (mW'.union cfg.mC1) → E2 g cs ys (mW'.union cfg.mC2) →
        X g cs ys (mW'.union cfg.mR))

/-- All-`none` mask of length `n` (all arguments identical, no remapped pointers). -/
def allNoneMask (n : Nat) : List (Option Nat) := List.replicate n none

end

/-! ### Private Static `RoTag` Checker & `denote_roRemap` Soundness Proof -/

private inductive RoTag : Type
  | same (const? : Option (BitVec 64))
  | ro (idx : Nat) (off : Nat)
  deriving DecidableEq

private def roArgTag (tags : List (Ty × RoTag)) {t : Ty} : Arg K t → Option RoTag
  | .var i =>
    match listGet? tags i with
    | some (t', tg) =>
      match tyDecEq t' t with
      | isTrue _ => some tg
      | isFalse _ => none
    | none => none
  | .imm c =>
    match t, c with
    | .bits 64, v => some (.same (some v))
    | _, _ => some (.same none)

private def allArgsSame (tags : List (Ty × RoTag)) : {ts : List Ty} → Tup (Arg K) ts → Bool
  | [], () => true
  | _ :: _, (a, as) =>
    match roArgTag tags a with
    | some (.same _) => allArgsSame tags as
    | _ => false

private def pushSameTags : (ts : List Ty) → List (Ty × RoTag) → List (Ty × RoTag)
  | [], acc => acc
  | t :: ts, acc => pushSameTags ts ((t, .same none) :: acc)

private def checkOpCodeTags (tags : List (Ty × RoTag)) {sig ts : List Ty}
    (code : OpCode sig ts) : Tup (Arg K) sig → Option (List (Ty × RoTag)) :=
  match code with
  | .copy (.bits 64) => fun (a, ()) =>
    match roArgTag tags a with
    | some tg => some ((i64, tg) :: tags)
    | none => none
  | .add (.bits 64) => fun (a, b, ()) =>
    match roArgTag tags a, roArgTag tags b with
    | some (.ro idx off), some (.same (some k)) =>
      some ((i64, .ro idx (off + k.toNat)) :: tags)
    | some (.same (some k)), some (.ro idx off) =>
      some ((i64, .ro idx (off + k.toNat)) :: tags)
    | some (.same _), some (.same _) =>
      some ((i64, .same none) :: tags)
    | _, _ => none
  | _ => fun args =>
    if allArgsSame tags args then some (pushSameTags ts tags) else none

private def checkOpTags (tags : List (Ty × RoTag)) {ts : List Ty} (op : Op K ts) :
    Option (List (Ty × RoTag)) :=
  checkOpCodeTags tags op.code op.args

private def checkCallArgs (sizes : List Nat) (tags : List (Ty × RoTag)) :
    {ts : List Ty} → List (Option Nat) → Tup (Arg K) ts → Bool
  | [], _, () => true
  | t :: _, m :: ms, (a, as) =>
    let okHead : Bool :=
      match roArgTag tags a with
      | some (.same _) => true
      | some (.ro idx off) =>
        match tyDecEq t i64, m, listGet? sizes idx with
        | isTrue _, some sz, some cap => decide (off + sz ≤ cap)
        | _, _, _ => false
      | none => false
    okHead && checkCallArgs sizes tags ms as
  | _ :: _, [], _ => false

private noncomputable def checkRo (calleeMask : Sym → List (Option Nat)) (sizes : List Nat)
    (tags : List (Ty × RoTag)) (ltys : List (List Ty)) {rs : List Ty} (tf : TFlat rs) : Bool :=
  @TFlat.rec rs
    (fun _ => List (Ty × RoTag) → List (List Ty) → Bool)
    (fun _ _ => List (Ty × RoTag) → List (List Ty) → Bool)
    (fun {_} op _ ih tags ltys =>
      match checkOpTags tags op with
      | some tags' => ih tags' ltys
      | none => false)
    (fun _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false)
    (fun t a _ ih tags ltys =>
      match roArgTag tags a with
      | some (.same _) => ih ((t, .same none) :: tags) ltys
      | some (.ro idx off) =>
        match listGet? sizes idx with
        | some cap => decide (off + t.bytes ≤ cap) && ih ((t, .same none) :: tags) ltys
        | none => false
      | none => false)
    (fun {_} v a _ ih tags ltys =>
      match roArgTag tags v, roArgTag tags a with
      | some (.same _), some (.same _) => ih tags ltys
      | _, _ => false)
    (fun f {_} bs args _ _ ih tags ltys =>
      checkCallArgs sizes tags (calleeMask f) args && ih (pushSameTags bs tags) ltys)
    (fun _ {_} _ _ _ _ _ _ _ => false)
    (fun _ {_} _ _ _ _ _ _ => false)
    (fun _ _ _ _ _ _ _ _ _ => false)
    (fun c _ _ iht ihe tags ltys =>
      match roArgTag tags c with
      | some (.same _) => iht tags ltys && ihe tags ltys
      | _ => false)
    (fun {ts} j args tags ltys =>
      match listGet? ltys j with
      | some ts' =>
        match listTyDecEq ts' ts with
        | isTrue _ => allArgsSame tags args
        | isFalse _ => false
      | none => false)
    (fun vs tags _ => allArgsSame tags vs)
    (fun _ {_} args tags _ => allArgsSame tags args)
    (fun _ _ => true)
    (fun {sig} _ _ ihb ihk tags ltys =>
      let ltys' := pushTypes sig ltys
      ihb tags ltys' && ihk tags ltys')
    (fun _ _ => true)
    (fun {ts} {_} _ _ ihb ihbs tags ltys =>
      ihb (pushSameTags ts tags) ltys && ihbs tags ltys)
    tf tags ltys

private noncomputable def checkRoB (calleeMask : Sym → List (Option Nat)) (sizes : List Nat)
    (tags : List (Ty × RoTag)) (ltys : List (List Ty))
    {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig) : Bool :=
  @TBlocks.rec rs
    (fun _ => List (Ty × RoTag) → List (List Ty) → Bool)
    (fun _ _ => List (Ty × RoTag) → List (List Ty) → Bool)
    (fun {_} op _ ih tags ltys =>
      match checkOpTags tags op with
      | some tags' => ih tags' ltys
      | none => false)
    (fun _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false)
    (fun t a _ ih tags ltys =>
      match roArgTag tags a with
      | some (.same _) => ih ((t, .same none) :: tags) ltys
      | some (.ro idx off) =>
        match listGet? sizes idx with
        | some cap => decide (off + t.bytes ≤ cap) && ih ((t, .same none) :: tags) ltys
        | none => false
      | none => false)
    (fun {_} v a _ ih tags ltys =>
      match roArgTag tags v, roArgTag tags a with
      | some (.same _), some (.same _) => ih tags ltys
      | _, _ => false)
    (fun f {_} bs args _ _ ih tags ltys =>
      checkCallArgs sizes tags (calleeMask f) args && ih (pushSameTags bs tags) ltys)
    (fun _ {_} _ _ _ _ _ _ _ => false)
    (fun _ {_} _ _ _ _ _ _ => false)
    (fun _ _ _ _ _ _ _ _ _ => false)
    (fun c _ _ iht ihe tags ltys =>
      match roArgTag tags c with
      | some (.same _) => iht tags ltys && ihe tags ltys
      | _ => false)
    (fun {ts} j args tags ltys =>
      match listGet? ltys j with
      | some ts' =>
        match listTyDecEq ts' ts with
        | isTrue _ => allArgsSame tags args
        | isFalse _ => false
      | none => false)
    (fun vs tags _ => allArgsSame tags vs)
    (fun _ {_} args tags _ => allArgsSame tags args)
    (fun _ _ => true)
    (fun {sig} _ _ ihb ihk tags ltys =>
      let ltys' := pushTypes sig ltys
      ihb tags ltys' && ihk tags ltys')
    (fun _ _ => true)
    (fun {ts} {_} _ _ ihb ihbs tags ltys =>
      ihb (pushSameTags ts tags) ltys && ihbs tags ltys)
    sig tb tags ltys

/-- Build initial `(tags, sizes)` from a concrete pattern `pat : List (Option Nat)`. -/
private def initRoTagsAux :
    (as : List Ty) → List (Option Nat) → Nat → List (Ty × RoTag) → List Nat →
    Option (List (Ty × RoTag) × List Nat)
  | [], [], _, accT, accS => some (accT, accS)
  | t :: as, none :: ps, idx, accT, accS =>
    initRoTagsAux as ps idx ((t, .same none) :: accT) accS
  | t :: as, some sz :: ps, idx, accT, accS =>
    match tyDecEq t i64 with
    | isTrue _ => initRoTagsAux as ps (idx + 1) ((i64, .ro idx 0) :: accT) (accS ++ [sz])
    | isFalse _ => none
  | _, _, _, _, _ => none

/-- Enumerate all concrete sub-patterns refining a mask `mask : List (Option Nat)`. -/
private def expandMask : List (Option Nat) → List (List (Option Nat))
  | [] => [[]]
  | none :: ms => (expandMask ms).map (none :: ·)
  | some sz :: ms =>
    let rest := expandMask ms
    rest.map (none :: ·) ++ rest.map (some sz :: ·)

/-- Decidable check that `fn` passes `checkRo` under every concrete sub-pattern of `mask`. -/
private noncomputable def checkFuncRoMask {as rs : List Ty} (calleeMask : Sym → List (Option Nat))
    (mask : List (Option Nat)) (fn : Func as rs) : Bool :=
  let tf := reifyFunc fn
  (expandMask mask).all fun pat =>
    match initRoTagsAux as pat 0 [] [] with
    | some (tags, sizes) => checkRo calleeMask sizes tags [] tf
    | none => false

/-! ### Memory Lemmas for `RoRemap` -/

public theorem not_mem_of_inter_empty {m1 m2 : Mem 64} (hd : m1.inter m2 = ∅)
    {k : BitVec 64} (h1 : k ∈ m1) : k ∉ m2 := fun h2 =>
  eq_empty_iff_forall_not_mem.mp hd k (by rw [inter_eq, mem_inter_iff]; exact ⟨h1, h2⟩)

public theorem mem_of_two_disjoint_ro {mW mC1 mC2 : Mem 64} (h12 : mC1.inter mC2 = ∅)
    {k : BitVec 64} (h1 : k ∈ mW.union mC1) (h2 : k ∈ mW.union mC2) : k ∈ mW := by
  rw [union_eq, mem_union_iff] at h1 h2
  rcases h1 with hw | hc1
  · exact hw
  · rcases h2 with hw | hc2
    · exact hw
    · exact False.elim (not_mem_of_inter_empty h12 hc1 hc2)

public theorem storeOk_of_two_disjoint_ro {mW mC1 mC2 : Mem 64} {t : Ty} {a : BitVec 64}
    (h12 : mC1.inter mC2 = ∅)
    (hok1 : storeOk (mW.union mC1) t a) (hok2 : storeOk (mW.union mC2) t a) :
    storeOk mW t a := by
  obtain ⟨i1, hi1⟩ := hok1
  obtain ⟨i2, hi2⟩ := hok2
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hi1 hi2
  obtain ⟨bs1, hbs1, -⟩ := hi1
  obtain ⟨bs2, hbs2, -⟩ := hi2
  have hmem : ∀ j < t.bytes, a + BitVec.ofNat 64 j ∈ mW := fun j hj =>
    mem_of_two_disjoint_ro h12 (Mem.mem_of_loadBytes hbs1 hj) (Mem.mem_of_loadBytes hbs2 hj)
  have hmap : ∀ j ∈ List.range t.bytes, (mW.get? (a + BitVec.ofNat 64 j)).isSome := by
    intro j hj
    rw [get?_eq_getElem?, ← mem_iff_isSome_getElem?]
    exact hmem j (List.mem_range.mp hj)
  have hsome : ∃ bs, ((List.range t.bytes).map (fun j => mW.get? (a + BitVec.ofNat 64 j))).mapM id
      = some bs := by
    suffices ∀ l : List (Option UInt8), (∀ x ∈ l, x.isSome) → ∃ bs, l.mapM id = some bs by
      exact this _ (fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx; exact hmap j hj)
    intro l hl
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons x xs ih =>
      have hx : x.isSome := hl x List.mem_cons_self
      cases x with
      | none => simp at hx
      | some b =>
        obtain ⟨bs, hbs⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        exact ⟨b :: bs, by simp [hbs]⟩
  obtain ⟨bs, hbs⟩ := hsome
  exact ⟨Int.ofBytes bs, by rw [mem_loadInt_def, mem_loadBytes_def, hbs]; rfl⟩

public theorem loadVal_of_two_disjoint_ro {mW mC1 mC2 : Mem 64} {t : Ty} {a : BitVec 64}
    {v1 v2 : Val t} (hd1 : mW.inter mC1 = ∅) (hd2 : mW.inter mC2 = ∅) (h12 : mC1.inter mC2 = ∅)
    (hl1 : loadVal (mW.union mC1) t a = some v1)
    (hl2 : loadVal (mW.union mC2) t a = some v2) :
    loadVal mW t a = some v1 ∧ v1 = v2 := by
  have hok : storeOk mW t a :=
    storeOk_of_two_disjoint_ro h12
      (by rw [loadVal, Option.bind_eq_some_iff] at hl1; obtain ⟨i, hi, _⟩ := hl1; exact ⟨i, hi⟩)
      (by rw [loadVal, Option.bind_eq_some_iff] at hl2; obtain ⟨i, hi, _⟩ := hl2; exact ⟨i, hi⟩)
  obtain ⟨iW, hiW⟩ := hok
  have hiEq1 : Mem.loadInt (mW.union mC1) a t.bytes = some iW := by
    rw [mem_loadInt_def, Option.map_eq_some_iff] at hiW
    obtain ⟨bs, hbs, rfl⟩ := hiW
    have hmem : ∀ j < t.bytes, a + BitVec.ofNat 64 j ∈ mW :=
      fun j hj => Mem.mem_of_loadBytes hbs hj
    have hb1 : Mem.loadBytes (mW.union mC1) a t.bytes = some bs := by
      rw [← hbs, mem_loadBytes_def, mem_loadBytes_def]
      congr 1; apply List.map_congr_left; intro j hj
      have hm := hmem j (List.mem_range.mp hj)
      have hn := not_mem_of_inter_empty hd1 hm
      rw [get?_eq_getElem?, get?_eq_getElem?, union_eq, getElem?_union, getElem?_eq_none hn]
      simp
    rw [mem_loadInt_def, hb1]; rfl
  have hiEq2 : Mem.loadInt (mW.union mC2) a t.bytes = some iW := by
    rw [mem_loadInt_def, Option.map_eq_some_iff] at hiW
    obtain ⟨bs, hbs, rfl⟩ := hiW
    have hmem : ∀ j < t.bytes, a + BitVec.ofNat 64 j ∈ mW :=
      fun j hj => Mem.mem_of_loadBytes hbs hj
    have hb2 : Mem.loadBytes (mW.union mC2) a t.bytes = some bs := by
      rw [← hbs, mem_loadBytes_def, mem_loadBytes_def]
      congr 1; apply List.map_congr_left; intro j hj
      have hm := hmem j (List.mem_range.mp hj)
      have hn := not_mem_of_inter_empty hd2 hm
      rw [get?_eq_getElem?, get?_eq_getElem?, union_eq, getElem?_union, getElem?_eq_none hn]
      simp
    rw [mem_loadInt_def, hb2]; rfl
  have h1 : loadVal mW t a = loadVal (mW.union mC1) t a := by
    simp only [loadVal, hiW, hiEq1]
  have h2 : loadVal mW t a = loadVal (mW.union mC2) t a := by
    simp only [loadVal, hiW, hiEq2]
  rw [h1] at h2
  exact ⟨h1.trans hl1, Option.some.inj (hl1.symm.trans (h2.trans hl2))⟩

public theorem loadVal_ro_entry {cfg : RoCfg} (hwf : cfg.Wf) {e : RoEntry}
    (he : e ∈ cfg.entries) {mW : Mem 64}
    (hdR : mW.inter cfg.mR = ∅) (hd1 : mW.inter cfg.mC1 = ∅) (hd2 : mW.inter cfg.mC2 = ∅)
    {t : Ty} {off : Nat} (hle : off + t.bytes ≤ e.sz) :
    loadVal (mW.union cfg.mC1) t (e.pC1 + BitVec.ofNat 64 off) =
      loadVal (mW.union cfg.mR) t (e.pR + BitVec.ofNat 64 off) ∧
    loadVal (mW.union cfg.mC2) t (e.pC2 + BitVec.ofNat 64 off) =
      loadVal (mW.union cfg.mR) t (e.pR + BitVec.ofNat 64 off) := by
  have hbytes : ∀ (mC : Mem 64) (pC : BitVec 64),
      mW.inter mC = ∅ →
      (∀ j < e.sz, mC[pC + BitVec.ofNat 64 j]? = cfg.mR[e.pR + BitVec.ofNat 64 j]? ∧
        (cfg.mR[e.pR + BitVec.ofNat 64 j]?).isSome) →
      Mem.loadBytes (mW.union mC) (pC + BitVec.ofNat 64 off) t.bytes =
        Mem.loadBytes (mW.union cfg.mR) (e.pR + BitVec.ofNat 64 off) t.bytes := by
    intro mC pC hdC hmatch
    rw [mem_loadBytes_def, mem_loadBytes_def]
    congr 1
    apply List.map_congr_left
    intro j hj
    have hjlt : j < t.bytes := List.mem_range.mp hj
    have hlt : off + j < e.sz := by omega
    obtain ⟨heq, hsome⟩ := hmatch (off + j) hlt
    have haddC : pC + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
        pC + BitVec.ofNat 64 (off + j) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have haddR : e.pR + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
        e.pR + BitVec.ofNat 64 (off + j) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    rw [haddC, haddR, get?_eq_getElem?, get?_eq_getElem?,
      union_eq, union_eq, getElem?_union, getElem?_union]
    have hmemR : e.pR + BitVec.ofNat 64 (off + j) ∈ cfg.mR :=
      mem_iff_isSome_getElem?.mpr hsome
    have hmemC : pC + BitVec.ofNat 64 (off + j) ∈ mC :=
      mem_iff_isSome_getElem?.mpr (heq ▸ hsome)
    have hnotR : e.pR + BitVec.ofNat 64 (off + j) ∉ mW :=
      fun hw => not_mem_of_inter_empty hdR hw hmemR
    have hnotC : pC + BitVec.ofNat 64 (off + j) ∉ mW :=
      fun hw => not_mem_of_inter_empty hdC hw hmemC
    rw [getElem?_eq_none hnotC, getElem?_eq_none hnotR]
    simp [heq]
  have hb1 := hbytes cfg.mC1 e.pC1 hd1 (fun j hj => ⟨(hwf.2 e he j hj).1, (hwf.2 e he j hj).2.2⟩)
  have hb2 := hbytes cfg.mC2 e.pC2 hd2 (fun j hj => ⟨(hwf.2 e he j hj).2.1, (hwf.2 e he j hj).2.2⟩)
  exact ⟨by simp only [loadVal, mem_loadInt_def, hb1], by simp only [loadVal, mem_loadInt_def, hb2]⟩

/-! ### 3-Way Value / Label Relations & `denote_roRemap` -/

private def ValRel (cfg : RoCfg) : (t : Ty) → RoTag → Val t → Val t → Val t → Prop
  | t, .same c?, v1, v2, vR =>
      v1 = vR ∧ v2 = vR ∧
      match c?, t with
      | some c, .bits 64 => vR = c
      | _, _ => True
  | .bits 64, .ro idx off, v1, v2, vR =>
      ∃ e, listGet? cfg.entries idx = some e ∧
        v1 = e.pC1 + BitVec.ofNat 64 off ∧
        v2 = e.pC2 + BitVec.ofNat 64 off ∧
        vR = e.pR + BitVec.ofNat 64 off
  | _, .ro _ _, _, _, _ => False

private theorem valRel_same_eq {cfg : RoCfg} {t : Ty} {c? : Option (BitVec 64)}
    {v1 v2 vR : Val t} (h : ValRel cfg t (.same c?) v1 v2 vR) :
    v1 = vR ∧ v2 = vR :=
  ⟨h.1, h.2.1⟩

private inductive RoVs (cfg : RoCfg) :
    List (Ty × RoTag) →
    List ((t : Ty) × Val t) → List ((t : Ty) × Val t) → List ((t : Ty) × Val t) → Prop
  | nil : RoVs cfg [] [] [] []
  | cons {t : Ty} {tg : RoTag} {v1 v2 vR : Val t} {tgs vs1 vs2 vsR} :
      ValRel cfg t tg v1 v2 vR →
      RoVs cfg tgs vs1 vs2 vsR →
      RoVs cfg ((t, tg) :: tgs) (⟨t, v1⟩ :: vs1) (⟨t, v2⟩ :: vs2) (⟨t, vR⟩ :: vsR)

private theorem roVs_pushSame {cfg : RoCfg} :
    {ts : List Ty} → (xs : Tup Val ts) →
    {tgs : List (Ty × RoTag)} → {vs1 vs2 vsR : List ((t : Ty) × Val t)} →
    RoVs cfg tgs vs1 vs2 vsR →
    RoVs cfg (pushSameTags ts tgs) (pushTup xs vs1) (pushTup xs vs2) (pushTup xs vsR)
  | [], (), _, _, _, _, h => h
  | _ :: _, (_, xs), _, _, _, _, h =>
    roVs_pushSame xs (.cons ⟨rfl, rfl, trivial⟩ h)

private inductive RoLs (cfg : RoCfg) :
    List (List Ty) →
    List ((ts : List Ty) × Cont ts) → List ((ts : List Ty) × Cont ts) →
    List ((ts : List Ty) × Cont ts) → Prop
  | nil : RoLs cfg [] [] [] []
  | cons {ts : List Ty} {j1 j2 jR : Cont ts} {ltys ls1 ls2 lsR} :
      (∀ xs (mW : Mem 64), mW.inter cfg.mR = ∅ → mW.inter cfg.mC1 = ∅ → mW.inter cfg.mC2 = ∅ →
        j1 xs (mW.union cfg.mC1) → j2 xs (mW.union cfg.mC2) → jR xs (mW.union cfg.mR)) →
      RoLs cfg ltys ls1 ls2 lsR →
      RoLs cfg (ts :: ltys) (⟨ts, j1⟩ :: ls1) (⟨ts, j2⟩ :: ls2) (⟨ts, jR⟩ :: lsR)

private theorem roLs_pushTup {cfg : RoCfg} :
    {sig : List (List Ty)} → (Js1 Js2 JsR : Tup Cont sig) →
    (∀ {ts} (i : Member ts sig) xs (mW : Mem 64),
      mW.inter cfg.mR = ∅ → mW.inter cfg.mC1 = ∅ → mW.inter cfg.mC2 = ∅ →
      Js1.get i xs (mW.union cfg.mC1) → Js2.get i xs (mW.union cfg.mC2) →
      JsR.get i xs (mW.union cfg.mR)) →
    {ltys : List (List Ty)} → {ls1 ls2 lsR : List ((ts : List Ty) × Cont ts)} →
    RoLs cfg ltys ls1 ls2 lsR →
    RoLs cfg (pushTypes sig ltys) (pushTup Js1 ls1) (pushTup Js2 ls2) (pushTup JsR lsR)
  | [], (), (), (), _, _, _, _, _, h => h
  | _ :: _, (_, js1), (_, js2), (_, jsR), hJ, _, _, _, _, h =>
    roLs_pushTup js1 js2 jsR (fun i => hJ (.there i)) (.cons (hJ .here) h)

private theorem listGet?_mem {α : Type} :
    ∀ {xs : List α} {i : Nat} {a : α}, listGet? xs i = some a → a ∈ xs
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (listGet?_mem h)

private theorem roVs_lookup {cfg : RoCfg} {tgs vs1 vs2 vsR} (h : RoVs cfg tgs vs1 vs2 vsR)
    (t : Ty) (idx : Nat) :
    match listGet? tgs idx with
    | some (t', tg) =>
      match tyDecEq t' t with
      | isTrue _ =>
        ∃ v1 v2 vR,
          lookupV vs1 t idx = some v1 ∧ lookupV vs2 t idx = some v2 ∧ lookupV vsR t idx = some vR ∧
          ValRel cfg t tg v1 v2 vR
      | isFalse _ => True
    | none => True := by
  induction h generalizing idx with
  | nil => cases idx <;> trivial
  | @cons t' tg v1 v2 vR _ _ _ _ hrel _ ih =>
    cases idx with
    | zero =>
      dsimp only [listGet?, lookupV]
      cases hdec : tyDecEq t' t with
      | isFalse _ => trivial
      | isTrue heq =>
        subst heq
        have hcast : ∀ v : Val t', castTy t' t' v = some v := by
          intro v; cases t' with
          | bool => rfl
          | bits _ => simp [castTy]
          | float _ => simp [castTy]
          | pair a b =>
            dsimp only [castTy]
            cases h1 : tyDecEq a a with
            | isFalse hn => exact absurd rfl hn
            | isTrue e1 =>
              cases h2 : tyDecEq b b with
              | isFalse hn => exact absurd rfl hn
              | isTrue e2 => cases e1; cases e2; rfl
        exact ⟨v1, v2, vR, hcast v1, hcast v2, hcast vR, hrel⟩
    | succ idx => exact ih idx

private theorem roArgTag_rel {cfg : RoCfg} {tgs vs1 vs2 vsR} (h : RoVs cfg tgs vs1 vs2 vsR)
    {t : Ty} (a : Arg K t) {tg : RoTag} (htg : roArgTag tgs a = some tg) :
    ∃ a1 a2 aR,
      denoteArg vs1 a = some a1 ∧ denoteArg vs2 a = some a2 ∧ denoteArg vsR a = some aR ∧
      ValRel cfg t tg a1.val a2.val aR.val := by
  cases a with
  | var idx =>
    dsimp only [roArgTag] at htg
    have hlk := roVs_lookup h t idx
    cases hg : listGet? tgs idx with
    | none => rw [hg] at htg; cases htg
    | some p =>
      rcases p with ⟨t', tg'⟩
      rw [hg] at htg hlk; dsimp only at htg hlk
      cases hdec : tyDecEq t' t with
      | isFalse _ => rw [hdec] at htg; cases htg
      | isTrue heq =>
        rw [hdec] at htg hlk
        cases htg
        obtain ⟨v1, v2, vR, h1, h2, hR, hrel⟩ := hlk
        exact ⟨.var v1, .var v2, .var vR, by simp [denoteArg, h1],
          by simp [denoteArg, h2], by simp [denoteArg, hR], hrel⟩
  | imm c =>
    dsimp only [roArgTag] at htg
    cases t with
    | bits n =>
      cases n with
      | zero => cases htg; exact ⟨.imm c, .imm c, .imm c, rfl, rfl, rfl, ⟨rfl, rfl, trivial⟩⟩
      | succ n =>
        by_cases h64 : n + 1 = 64
        · have hn : n = 63 := by omega
          subst hn; cases htg
          exact ⟨.imm c, .imm c, .imm c, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩
        · have htg' : tg = .same none := by
            split at htg
            · exfalso; exact h64 (by rename_i hEq _; cases hEq; rfl)
            · exact (Option.some.inj htg).symm
          subst htg'
          exact ⟨.imm c, .imm c, .imm c, rfl, rfl, rfl, ⟨rfl, rfl, trivial⟩⟩
    | bool | float _ | pair _ _ =>
      cases htg; exact ⟨.imm c, .imm c, .imm c, rfl, rfl, rfl, ⟨rfl, rfl, trivial⟩⟩

private theorem allArgsSame_rel {cfg : RoCfg} {tgs vs1 vs2 vsR} (h : RoVs cfg tgs vs1 vs2 vsR) :
    {ts : List Ty} → (as : Tup (Arg K) ts) → allArgsSame tgs as = true →
    ∃ as1 as2 asR,
      denoteArgs vs1 as = some as1 ∧ denoteArgs vs2 as = some as2 ∧ denoteArgs vsR as = some asR ∧
      vals as1 = vals asR ∧ vals as2 = vals asR
  | [], (), _ => ⟨(), (), (), rfl, rfl, rfl, rfl, rfl⟩
  | _ :: _, (a, as), hok => by
    dsimp only [allArgsSame] at hok
    cases htg : roArgTag tgs a with
    | none => rw [htg] at hok; cases hok
    | some tg =>
      rw [htg] at hok
      cases tg with
      | ro _ _ => cases hok
      | same c? =>
        obtain ⟨a1, a2, aR, ha1, ha2, haR, hrel⟩ := roArgTag_rel h a htg
        obtain ⟨heq1, heq2⟩ := valRel_same_eq hrel
        obtain ⟨as1, as2, asR, hs1, hs2, hsR, hseq1, hseq2⟩ := allArgsSame_rel h as hok
        exact ⟨(a1, as1), (a2, as2), (aR, asR),
          by simp [denoteArgs, ha1, hs1], by simp [denoteArgs, ha2, hs2],
          by simp [denoteArgs, haR, hsR],
          Prod.ext heq1 hseq1, Prod.ext heq2 hseq2⟩

private theorem roLs_lookup {cfg : RoCfg} {ltys ls1 ls2 lsR} (h : RoLs cfg ltys ls1 ls2 lsR)
    (ts : List Ty) (idx : Nat) :
    match listGet? ltys idx with
    | some ts' =>
      match listTyDecEq ts' ts with
      | isTrue _ =>
        ∃ j1 j2 jR,
          lookupL ls1 ts idx = some j1 ∧ lookupL ls2 ts idx = some j2 ∧
          lookupL lsR ts idx = some jR ∧
          (∀ xs (mW : Mem 64), mW.inter cfg.mR = ∅ → mW.inter cfg.mC1 = ∅ → mW.inter cfg.mC2 = ∅ →
            j1 xs (mW.union cfg.mC1) → j2 xs (mW.union cfg.mC2) → jR xs (mW.union cfg.mR))
      | isFalse _ => True
    | none => True := by
  induction h generalizing idx with
  | nil => cases idx <;> trivial
  | @cons ts' j1 j2 jR _ _ _ _ hj _ ih =>
    cases idx with
    | zero =>
      dsimp only [listGet?, lookupL]
      cases hdec : listTyDecEq ts' ts with
      | isFalse _ => trivial
      | isTrue heq =>
        subst heq
        have hcast : ∀ j : Cont ts', castListTy ts' ts' j = some j := by
          intro j; dsimp only [castListTy]
          cases h1 : listTyDecEq ts' ts' with
          | isFalse hn => exact absurd rfl hn
          | isTrue e => cases e; rfl
        exact ⟨j1, j2, jR, hcast j1, hcast j2, hcast jR, hj⟩
    | succ idx => exact ih idx

private theorem checkCallArgs_rel {cfg : RoCfg} (hwf : cfg.Wf)
    {tgs vs1 vs2 vsR} (hvs : RoVs cfg tgs vs1 vs2 vsR)
    (hsizes : ∀ idx sz, listGet? (cfg.entries.map RoEntry.sz) idx = some sz →
      ∃ e, listGet? cfg.entries idx = some e ∧ e.sz = sz) :
    {ts : List Ty} → (mask : List (Option Nat)) → (args : Tup (Arg K) ts) →
    checkCallArgs (cfg.entries.map RoEntry.sz) tgs mask args = true →
    ∃ (es' : List RoEntry) (a1 a2 aR : Tup (Arg Val) ts),
      denoteArgs vs1 args = some a1 ∧ denoteArgs vs2 args = some a2 ∧
      denoteArgs vsR args = some aR ∧
      (⟨cfg.mC1, cfg.mC2, cfg.mR, es'⟩ : RoCfg).Wf ∧
      ArgsRelMask ⟨cfg.mC1, cfg.mC2, cfg.mR, es'⟩ mask (vals a1) (vals a2) (vals aR)
  | [], _, (), _ =>
    ⟨[], (), (), (), rfl, rfl, rfl, ⟨hwf.1, fun _ h => nomatch h⟩, trivial⟩
  | t :: ts, m :: ms, (a, as), hok => by
    dsimp only [checkCallArgs] at hok
    rw [Bool.and_eq_true] at hok
    obtain ⟨hhead, htail⟩ := hok
    obtain ⟨es2, as1, as2, asR, hs1, hs2, hsR, hwf2, hrel2⟩ :=
      checkCallArgs_rel hwf hvs hsizes ms as htail
    cases htg : roArgTag tgs a with
    | none => rw [htg] at hhead; cases hhead
    | some tg =>
      rw [htg] at hhead
      obtain ⟨a1, a2, aR, ha1, ha2, haR, hrelA⟩ := roArgTag_rel hvs a htg
      cases tg with
      | same c? =>
        obtain ⟨heq1, heq2⟩ := valRel_same_eq hrelA
        exact ⟨es2, (a1, as1), (a2, as2), (aR, asR),
          by simp [denoteArgs, ha1, hs1], by simp [denoteArgs, ha2, hs2],
          by simp [denoteArgs, haR, hsR], hwf2, ⟨Or.inl ⟨heq1, heq2⟩, hrel2⟩⟩
      | ro idx off =>
        dsimp only at hhead
        cases hdec : tyDecEq t i64 with
        | isFalse _ => rw [hdec] at hhead; cases hhead
        | isTrue ht =>
          subst ht; rw [hdec] at hhead
          cases hm : m with
          | none => rw [hm] at hhead; cases hhead
          | some sz =>
            rw [hm] at hhead
            cases hsz : listGet? (cfg.entries.map RoEntry.sz) idx with
            | none => rw [hsz] at hhead; cases hhead
            | some cap =>
              rw [hsz, decide_eq_true_eq] at hhead
              obtain ⟨e, heGet, heSz⟩ := hsizes idx cap hsz
              obtain ⟨e', heGet', h1, h2, hR⟩ := hrelA
              rw [heGet] at heGet'; cases heGet'
              let eShift : RoEntry :=
                ⟨e.pC1 + BitVec.ofNat 64 off, e.pC2 + BitVec.ofNat 64 off,
                 e.pR + BitVec.ofNat 64 off, sz⟩
              have heWf : ∀ j < sz,
                  cfg.mC1[eShift.pC1 + BitVec.ofNat 64 j]? =
                    cfg.mR[eShift.pR + BitVec.ofNat 64 j]? ∧
                  cfg.mC2[eShift.pC2 + BitVec.ofNat 64 j]? =
                    cfg.mR[eShift.pR + BitVec.ofNat 64 j]? ∧
                  (cfg.mR[eShift.pR + BitVec.ofNat 64 j]?).isSome := by
                intro j hj
                have hlt : off + j < e.sz := by omega
                have h0 := hwf.2 e (listGet?_mem heGet) (off + j) hlt
                simpa only [eShift, BitVec.add_assoc, BitVec.ofNat_add] using h0
              have hwf' : (⟨cfg.mC1, cfg.mC2, cfg.mR, eShift :: es2⟩ : RoCfg).Wf :=
                ⟨hwf.1, fun e0 he0 => by
                  rcases List.mem_cons.mp he0 with rfl | hmem
                  · exact heWf
                  · exact hwf2.2 e0 hmem⟩
              have hrel2' : ArgsRelMask ⟨cfg.mC1, cfg.mC2, cfg.mR, eShift :: es2⟩ ms
                  (vals as1) (vals as2) (vals asR) := by
                clear htail hhead h1 h2 hR heWf hwf' ha1 ha2 haR htg hsz heGet heSz as hs1 hs2 hsR
                induction ts generalizing ms with
                | nil => trivial
                | cons u us ih =>
                  cases ms with
                  | nil => exact hrel2
                  | cons m' ms' =>
                    rcases as1 with ⟨u1, us1⟩; rcases as2 with ⟨u2, us2⟩; rcases asR with ⟨uR, usR⟩
                    refine ⟨?_, ih ms' us1 us2 usR hrel2.2⟩
                    rcases hrel2.1 with hsame | ⟨sz', e'', hm', hmem', hle', hve'⟩
                    · exact Or.inl hsame
                    · exact Or.inr ⟨sz', e'', hm', List.mem_cons_of_mem _ hmem', hle', hve'⟩
              refine ⟨eShift :: es2, (a1, as1), (a2, as2), (aR, asR),
                by simp [denoteArgs, ha1, hs1], by simp [denoteArgs, ha2, hs2],
                by simp [denoteArgs, haR, hsR], hwf', ?_, hrel2'⟩
              exact Or.inr ⟨sz, eShift, rfl, List.mem_cons_self, Nat.le_refl _, ⟨h1, h2, hR⟩⟩
  | _ :: _, [], _, hok => by simp [checkCallArgs] at hok

private theorem lfp_unfold {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {sig : List (List Ty)} {G : Ctx Val Val} {D : Ctx Cont Cont}
    {bodies : Tup Cont sig → Blocks Val Cont rs sig}
    (hG : DiagV G) (hD : MonoD D)
    (hwf : ∀ Js₁ Js₂, WfB G (Tup.zip Js₁ Js₂ ++ D) (bodies Js₁) (bodies Js₂)) :
    ∀ {ts} (i : Member ts sig) xs m,
      (lfp Γ Q X bodies).get i xs m → wp Γ Q X ((bodies (lfp Γ Q X bodies)).get i xs) m := by
  intro ts i xs m h
  let Js' : Tup Cont sig := Tup.ofMember sig fun j ys m' =>
    wp Γ Q X ((bodies (lfp Γ Q X bodies)).get j ys) m'
  have hle : ∀ {us} (j : Member us sig) ys m',
      Js'.get j ys m' → (lfp Γ Q X bodies).get j ys m' := by
    intro us j ys m' hj
    rw [Tup.get_ofMember] at hj
    exact (closed_iff Γ Q X _ _).mp (lfp_closed hG hD hwf) j ys m' hj
  have hcl' : Closed Γ Q X (bodies Js') Js' := by
    rw [closed_iff]
    intro us j ys m' hb
    rw [Tup.get_ofMember]
    exact wp_label_mono ((hwf Js' (lfp Γ Q X bodies)).get j ys ys) (hG.append ys)
      ((mono_zip _ _ hle).append hD) m' hb
  have hres := lfp_le hcl' i xs m h
  rwa [Tup.get_ofMember] at hres

private def diagCtxV' (vs : List ((t : Ty) × Val t)) : Ctx Val Val :=
  vs.map fun ⟨t, v⟩ => ⟨t, v, v⟩

private def diagCtxL' (ls : List ((ts : List Ty) × Cont ts)) : Ctx Cont Cont :=
  ls.map fun ⟨ts, l⟩ => ⟨ts, l, l⟩

private theorem diagV_diagCtxV' : (vs : List ((t : Ty) × Val t)) → DiagV (diagCtxV' vs)
  | [] => DiagV.nil
  | ⟨_, _⟩ :: vs => fun p hp => by
    cases hp with
    | head => rfl
    | tail _ hp => exact diagV_diagCtxV' vs p hp

private theorem monoD_diagCtxL' : (ls : List ((ts : List Ty) × Cont ts)) → MonoD (diagCtxL' ls)
  | [] => MonoD.nil
  | ⟨_, _⟩ :: ls => fun p hp => by
    cases hp with
    | head => intro _ _ h; exact h
    | tail _ hp => exact monoD_diagCtxL' ls p hp

private theorem ctxRel_diagCtxV' :
    (vs : List ((t : Ty) × Val t)) → CtxRel (diagCtxV' vs) vs vs
  | [] => .nil
  | ⟨_, _⟩ :: vs =>
    .cons List.mem_cons_self
      ((ctxRel_diagCtxV' vs).mono fun _ hp => List.mem_cons_of_mem _ hp)

private theorem ctxRel_diagCtxL' :
    (ls : List ((ts : List Ty) × Cont ts)) → CtxRel (diagCtxL' ls) ls ls
  | [] => .nil
  | ⟨_, _⟩ :: ls =>
    .cons List.mem_cons_self
      ((ctxRel_diagCtxL' ls).mono fun _ hp => List.mem_cons_of_mem _ hp)

private theorem listGet?_map_sz :
    ∀ (es : List RoEntry) (idx sz : Nat),
      listGet? (es.map RoEntry.sz) idx = some sz →
      ∃ e, listGet? es idx = some e ∧ e.sz = sz
  | [], _, _, h => by cases h
  | e :: _, 0, _, h => ⟨e, rfl, Option.some.inj h⟩
  | _ :: es, idx + 1, sz, h => listGet?_map_sz es idx sz h

private theorem roRemap_op_step {cfg : RoCfg} {tgs : List (Ty × RoTag)}
    {vs1 vs2 vsR : List ((t : Ty) × Val t)} (hvs : RoVs cfg tgs vs1 vs2 vsR)
    {sig ts : List Ty} (code : OpCode sig ts) (args : Tup (Arg K) sig)
    {tags' : List (Ty × RoTag)}
    (hop : checkOpCodeTags tgs code args = some tags')
    {k1 k2 kR : Tup Val ts → Prop}
    (hk : ∀ r1 r2 rR,
      RoVs cfg tags' (pushTup r1 vs1) (pushTup r2 vs2) (pushTup rR vsR) →
      k1 r1 → k2 r2 → kR rR)
    (h1 : match denoteArgs vs1 args with
          | some a1 => code.wp (vals a1) k1 | none => False)
    (h2 : match denoteArgs vs2 args with
          | some a2 => code.wp (vals a2) k2 | none => False) :
    match denoteArgs vsR args with
    | some aR => code.wp (vals aR) kR | none => False := by
  unfold checkOpCodeTags at hop
  split at hop
  · rcases args with ⟨a, ⟨⟩⟩
    dsimp only at hop
    cases htg : roArgTag tgs a with
    | none => rw [htg] at hop; cases hop
    | some tg =>
      rw [htg] at hop; cases hop
      obtain ⟨a1, a2, aR, ha1, ha2, haR, hrel⟩ := roArgTag_rel hvs a htg
      rw [show denoteArgs (ts := [i64]) vs1 (a, PUnit.unit) = some (a1, PUnit.unit) by
        simp [denoteArgs, ha1]] at h1
      rw [show denoteArgs (ts := [i64]) vs2 (a, PUnit.unit) = some (a2, PUnit.unit) by
        simp [denoteArgs, ha2]] at h2
      rw [show denoteArgs (ts := [i64]) vsR (a, PUnit.unit) = some (aR, PUnit.unit) by
        simp [denoteArgs, haR]]
      dsimp only [OpCode.wp, vals] at h1 h2 ⊢
      exact hk (a1.val, PUnit.unit) (a2.val, PUnit.unit) (aR.val, PUnit.unit)
        (.cons hrel hvs) h1 h2
  · rcases args with ⟨a, b, ⟨⟩⟩
    dsimp only at hop
    cases htga : roArgTag tgs a with
    | none => rw [htga] at hop; cases hop
    | some tga =>
      cases htgb : roArgTag tgs b with
      | none =>
        rw [htga, htgb] at hop
        cases tga with
        | ro _ _ => cases hop
        | same ca? => cases ca? <;> cases hop
      | some tgb =>
        rw [htga, htgb] at hop
        obtain ⟨a1, a2, aR, ha1, ha2, haR, hrela⟩ := roArgTag_rel hvs a htga
        obtain ⟨b1, b2, bR, hb1, hb2, hbR, hrelb⟩ := roArgTag_rel hvs b htgb
        rw [show denoteArgs (ts := [i64, i64]) vs1 (a, b, PUnit.unit) = some (a1, b1, PUnit.unit) by
          simp [denoteArgs, ha1, hb1]] at h1
        rw [show denoteArgs (ts := [i64, i64]) vs2 (a, b, PUnit.unit) = some (a2, b2, PUnit.unit) by
          simp [denoteArgs, ha2, hb2]] at h2
        rw [show denoteArgs (ts := [i64, i64]) vsR (a, b, PUnit.unit) = some (aR, bR, PUnit.unit) by
          simp [denoteArgs, haR, hbR]]
        dsimp only [OpCode.wp, lift2, vals] at h1 h2 ⊢
        cases tga with
        | ro idxa offa =>
          cases tgb with
          | ro _ _ => cases hop
          | same c? =>
            cases c? with
            | none => cases hop
            | some c =>
              cases hop
              obtain ⟨e, he, hp1, hp2, hpR⟩ := hrela
              obtain ⟨hb1', hb2', hcR⟩ := hrelb
              have hrelSum : ValRel cfg i64 (.ro idxa (offa + c.toNat))
                  (a1.val + b1.val) (a2.val + b2.val) (aR.val + bR.val) := by
                refine ⟨e, he, ?_, ?_, ?_⟩
                · rw [hp1, hb1', hcR, BitVec.add_assoc, BitVec.ofNat_add,
                    BitVec.ofNat_toNat, BitVec.setWidth_eq]
                · rw [hp2, hb2', hcR, BitVec.add_assoc, BitVec.ofNat_add,
                    BitVec.ofNat_toNat, BitVec.setWidth_eq]
                · rw [hpR, hcR, BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat,
                    BitVec.setWidth_eq]
              exact hk _ _ _ (.cons hrelSum hvs) h1 h2
        | same ca? =>
          cases tgb with
          | ro idxb offb =>
            cases ca? with
            | none => cases hop
            | some c =>
              cases hop
              obtain ⟨ha1', ha2', hcR⟩ := hrela
              obtain ⟨e, he, hp1, hp2, hpR⟩ := hrelb
              have hrelSum : ValRel cfg i64 (.ro idxb (offb + c.toNat))
                  (a1.val + b1.val) (a2.val + b2.val) (aR.val + bR.val) := by
                refine ⟨e, he, ?_, ?_, ?_⟩
                · rw [ha1', hcR, hp1, BitVec.add_comm, BitVec.add_assoc, BitVec.ofNat_add,
                    BitVec.ofNat_toNat, BitVec.setWidth_eq]
                · rw [ha2', hcR, hp2, BitVec.add_comm, BitVec.add_assoc, BitVec.ofNat_add,
                    BitVec.ofNat_toNat, BitVec.setWidth_eq]
                · rw [hcR, hpR, BitVec.add_comm, BitVec.add_assoc, BitVec.ofNat_add,
                    BitVec.ofNat_toNat, BitVec.setWidth_eq]
              exact hk _ _ _ (.cons hrelSum hvs) h1 h2
          | same cb? =>
            have hteq : tags' = (i64, .same none) :: tgs := by
              cases ca? <;> cases cb? <;> exact (Option.some.inj hop).symm
            subst hteq
            obtain ⟨ha1', ha2'⟩ := valRel_same_eq hrela
            obtain ⟨hb1', hb2'⟩ := valRel_same_eq hrelb
            have hrelSum : ValRel cfg i64 (.same none)
                (a1.val + b1.val) (a2.val + b2.val) (aR.val + bR.val) :=
              ⟨by rw [ha1', hb1'], by rw [ha2', hb2'], trivial⟩
            exact hk _ _ _ (.cons hrelSum hvs) h1 h2
  · dsimp only at hop
    split at hop <;> rename_i hs
    · have hteq := (Option.some.inj hop).symm
      obtain ⟨a1, a2, aR, ha1, ha2, haR, heq1, heq2⟩ := allArgsSame_rel hvs args hs
      rw [ha1] at h1; rw [ha2] at h2; rw [haR]
      dsimp only at h1 h2 ⊢
      rw [heq1] at h1; rw [heq2] at h2
      refine OpCode.wp_mono code _ (fun r ⟨hr1, hr2⟩ => ?_) (OpCode.wp_conj code _ h1 h2)
      subst hteq
      exact hk r r r (roVs_pushSame r hvs) hr1 hr2
    · cases hop

mutual
private theorem denote_roRemap {cfg : RoCfg} (hwf : cfg.Wf)
    {calleeMask : Sym → List (Option Nat)} {Γ1 Γ2 ΓR : Env}
    (hΓ : ∀ f as bs args1 args2 argsR (cfg' : RoCfg) (mW : Mem 64) P1 E1 P2 E2,
      cfg'.Wf → mW.inter cfg'.mR = ∅ → mW.inter cfg'.mC1 = ∅ → mW.inter cfg'.mC2 = ∅ →
      ArgsRelMask cfg' (calleeMask f) args1 args2 argsR →
      Γ1 f as bs args1 (mW.union cfg'.mC1) P1 E1 →
      Γ2 f as bs args2 (mW.union cfg'.mC2) P2 E2 →
      ΓR f as bs argsR (mW.union cfg'.mR)
        (fun r m' => ∃ mW' : Mem 64, m' = mW'.union cfg'.mR ∧
          mW'.inter cfg'.mR = ∅ ∧ mW'.inter cfg'.mC1 = ∅ ∧ mW'.inter cfg'.mC2 = ∅ ∧
          P1 r (mW'.union cfg'.mC1) ∧ P2 r (mW'.union cfg'.mC2))
        (fun g cs ys m' => ∃ mW' : Mem 64, m' = mW'.union cfg'.mR ∧
          mW'.inter cfg'.mR = ∅ ∧ mW'.inter cfg'.mC1 = ∅ ∧ mW'.inter cfg'.mC2 = ∅ ∧
          E1 g cs ys (mW'.union cfg'.mC1) ∧ E2 g cs ys (mW'.union cfg'.mC2)))
    {rs : List Ty} :
    (tf : TFlat rs) →
    {Q1 Q2 QR : Post rs} → {X1 X2 XR : XPost} →
    (∀ r (mW : Mem 64), mW.inter cfg.mR = ∅ → mW.inter cfg.mC1 = ∅ → mW.inter cfg.mC2 = ∅ →
      Q1 r (mW.union cfg.mC1) → Q2 r (mW.union cfg.mC2) → QR r (mW.union cfg.mR)) →
    (∀ g cs ys (mW : Mem 64), mW.inter cfg.mR = ∅ → mW.inter cfg.mC1 = ∅ → mW.inter cfg.mC2 = ∅ →
      X1 g cs ys (mW.union cfg.mC1) → X2 g cs ys (mW.union cfg.mC2) →
      XR g cs ys (mW.union cfg.mR)) →
    {tgs : List (Ty × RoTag)} → {ltys : List (List Ty)} →
    {vs1 vs2 vsR : List ((t : Ty) × Val t)} →
    {ls1 ls2 lsR : List ((ts : List Ty) × Cont ts)} →
    RoVs cfg tgs vs1 vs2 vsR → RoLs cfg ltys ls1 ls2 lsR →
    checkRo calleeMask (cfg.entries.map RoEntry.sz) tgs ltys tf = true →
    ∀ mW : Mem 64, mW.inter cfg.mR = ∅ → mW.inter cfg.mC1 = ∅ → mW.inter cfg.mC2 = ∅ →
      wp Γ1 Q1 X1 (denote Val Cont tf vs1 ls1) (mW.union cfg.mC1) →
      wp Γ2 Q2 X2 (denote Val Cont tf vs2 ls2) (mW.union cfg.mC2) →
      wp ΓR QR XR (denote Val Cont tf vsR lsR) (mW.union cfg.mR)
  | .let_ op k, Q1, Q2, QR, X1, X2, XR, hQ, hX, tgs, ltys, vs1, vs2, vsR, ls1, ls2, lsR,
      hvs, hls, hchk, mW, hdR, hd1, hd2, h1, h2 => by
    dsimp only [checkRo] at hchk
    cases hop : checkOpTags tgs op with
    | none => rw [hop] at hchk; cases hchk
    | some tags' =>
      rw [hop] at hchk
      cases op with | mk code args =>
      have h1' : match denoteArgs vs1 args with
          | some a1 => code.wp (vals a1) (fun r =>
              wp Γ1 Q1 X1 (denote Val Cont k (pushTup r vs1) ls1) (mW.union cfg.mC1))
          | none => False := by
        dsimp only [denote] at h1
        cases ha : denoteArgs vs1 args <;> simp only [ha] at h1 ⊢ <;> exact h1
      have h2' : match denoteArgs vs2 args with
          | some a2 => code.wp (vals a2) (fun r =>
              wp Γ2 Q2 X2 (denote Val Cont k (pushTup r vs2) ls2) (mW.union cfg.mC2))
          | none => False := by
        dsimp only [denote] at h2
        cases ha : denoteArgs vs2 args <;> simp only [ha] at h2 ⊢ <;> exact h2
      have hR' := roRemap_op_step hvs code args hop
        (fun r1 r2 rR hvs' hk1 hk2 =>
          denote_roRemap hwf hΓ k hQ hX hvs' hls hchk mW hdR hd1 hd2 hk1 hk2) h1' h2'
      dsimp only [denote]
      cases ha : denoteArgs vsR args <;> simp only [ha] at hR' ⊢ <;> exact hR'
  | .roAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _, _, _, _, _, _ => by
    dsimp only [checkRo] at hchk; cases hchk
  | .fnAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _, _, _, _, _, _ => by
    dsimp only [checkRo] at hchk; cases hchk
  | .load t a k, _, _, _, _, _, _, hQ, hX, tgs, ltys, vs1, vs2, vsR, ls1, ls2, lsR,
      hvs, hls, hchk, mW, hdR, hd1, hd2, h1, h2 => by
    dsimp only [checkRo] at hchk
    cases htg : roArgTag tgs a with
    | none => rw [htg] at hchk; cases hchk
    | some tg =>
      rw [htg] at hchk
      obtain ⟨a1, a2, aR, ha1, ha2, haR, hrel⟩ := roArgTag_rel hvs a htg
      dsimp only [denote] at h1 h2 ⊢
      rw [ha1] at h1; rw [ha2] at h2; rw [haR]
      dsimp only [wp] at h1 h2 ⊢
      obtain ⟨v1, hl1, hk1⟩ := h1
      obtain ⟨v2, hl2, hk2⟩ := h2
      cases tg with
      | same c? =>
        obtain ⟨heq1, heq2⟩ := valRel_same_eq hrel
        rw [heq1] at hl1; rw [heq2] at hl2
        obtain ⟨hlW, hv12⟩ := loadVal_of_two_disjoint_ro hd1 hd2 hwf.1 hl1 hl2
        subst hv12
        have hlR : loadVal (mW.union cfg.mR) t aR.val = some v1 :=
          loadVal_frame (sep_iff.mpr ⟨mW, cfg.mR, rfl, hdR, rfl, rfl⟩) hlW
        exact ⟨v1, hlR, denote_roRemap hwf hΓ k hQ hX
          (.cons (tg := .same none) ⟨rfl, rfl, trivial⟩ hvs) hls hchk mW hdR hd1 hd2 hk1 hk2⟩
      | ro idx off =>
        dsimp only at hchk
        cases hsz : listGet? (cfg.entries.map RoEntry.sz) idx with
        | none => rw [hsz] at hchk; cases hchk
        | some cap =>
          rw [hsz, Bool.and_eq_true, decide_eq_true_eq] at hchk
          obtain ⟨hle, hchkK⟩ := hchk
          obtain ⟨e, heGet, heSz⟩ := listGet?_map_sz cfg.entries idx cap hsz
          obtain ⟨e', heGet', hp1, hp2, hpR⟩ := hrel
          rw [heGet] at heGet'; cases heGet'
          rw [hp1] at hl1; rw [hp2] at hl2; rw [hpR]
          obtain ⟨hlEq1, hlEq2⟩ :=
            loadVal_ro_entry hwf (listGet?_mem heGet) hdR hd1 hd2 (t := t) (off := off) (by omega)
          rw [hlEq1] at hl1; rw [hlEq2] at hl2
          have hv12 : v1 = v2 := Option.some.inj (hl1.symm.trans hl2)
          subst hv12
          exact ⟨v1, hl1, denote_roRemap hwf hΓ k hQ hX
            (.cons (tg := .same none) ⟨rfl, rfl, trivial⟩ hvs) hls hchkK mW hdR hd1 hd2 hk1 hk2⟩
  | .store v a k, _, _, _, _, _, _, hQ, hX, tgs, ltys, vs1, vs2, vsR, ls1, ls2, lsR,
      hvs, hls, hchk, mW, hdR, hd1, hd2, h1, h2 => by
    dsimp only [checkRo] at hchk
    cases htgv : roArgTag tgs v with
    | none => rw [htgv] at hchk; cases hchk
    | some tgv =>
      cases htga : roArgTag tgs a with
      | none => rw [htgv, htga] at hchk; cases tgv <;> cases hchk
      | some tga =>
        rw [htgv, htga] at hchk
        cases tgv with
        | ro _ _ => dsimp only at hchk; cases hchk
        | same _ =>
          cases tga with
          | ro _ _ => dsimp only at hchk; cases hchk
          | same _ =>
            obtain ⟨v1, v2, vR, hv1, hv2, hvR, hrelv⟩ := roArgTag_rel hvs v htgv
            obtain ⟨a1, a2, aR, ha1, ha2, haR, hrela⟩ := roArgTag_rel hvs a htga
            obtain ⟨hvEq1, hvEq2⟩ := valRel_same_eq hrelv
            obtain ⟨haEq1, haEq2⟩ := valRel_same_eq hrela
            dsimp only [denote] at h1 h2 ⊢
            rw [hv1, ha1] at h1; rw [hv2, ha2] at h2; rw [hvR, haR]
            dsimp only [wp] at h1 h2 ⊢
            obtain ⟨hok1, hk1⟩ := h1
            obtain ⟨hok2, hk2⟩ := h2
            rw [haEq1] at hok1 hk1; rw [hvEq1] at hk1
            rw [haEq2] at hok2 hk2; rw [hvEq2] at hk2
            have hokW := storeOk_of_two_disjoint_ro hwf.1 hok1 hok2
            have hokR := storeOk_frame (sep_iff.mpr ⟨mW, cfg.mR, rfl, hdR, rfl, rfl⟩) hokW
            have hstR := storeMem_frame (sep_iff.mpr ⟨mW, cfg.mR, rfl, hdR, rfl, rfl⟩) hokW vR.val
            have hst1 := storeMem_frame (sep_iff.mpr ⟨mW, cfg.mC1, rfl, hd1, rfl, rfl⟩) hokW vR.val
            have hst2 := storeMem_frame (sep_iff.mpr ⟨mW, cfg.mC2, rfl, hd2, rfl, rfl⟩) hokW vR.val
            rcases sep_iff.mp hstR with ⟨_, _, huR, hdR', rfl, rfl⟩
            rcases sep_iff.mp hst1 with ⟨_, _, hu1, hd1', rfl, rfl⟩
            rcases sep_iff.mp hst2 with ⟨_, _, hu2, hd2', rfl, rfl⟩
            rw [← hu1] at hk1; rw [← hu2] at hk2; rw [← huR]
            exact ⟨hokR, denote_roRemap hwf hΓ k hQ hX hvs hls hchk _ hdR' hd1' hd2' hk1 hk2⟩
  | .call f bs args k _, _, _, _, _, _, _, hQ, hX, tgs, ltys, vs1, vs2, vsR, ls1, ls2, lsR,
      hvs, hls, hchk, mW, hdR, hd1, hd2, h1, h2 => by
    dsimp only [checkRo] at hchk
    rw [Bool.and_eq_true] at hchk
    obtain ⟨hcargs, hchkK⟩ := hchk
    obtain ⟨es', a1, a2, aR, ha1, ha2, haR, hwf', hrelA⟩ :=
      checkCallArgs_rel hwf hvs (listGet?_map_sz cfg.entries) (calleeMask f) args hcargs
    dsimp only [denote] at h1 h2 ⊢
    rw [ha1] at h1; rw [ha2] at h2; rw [haR]
    dsimp only [wp] at h1 h2 ⊢
    obtain ⟨P1, E1, hG1, hk1, he1⟩ := h1
    obtain ⟨P2, E2, hG2, hk2, he2⟩ := h2
    refine ⟨_, _, hΓ f _ _ (vals a1) (vals a2) (vals aR) ⟨cfg.mC1, cfg.mC2, cfg.mR, es'⟩
        mW P1 E1 P2 E2 hwf' hdR hd1 hd2 hrelA hG1 hG2, ?_, ?_⟩
    · rintro r m' ⟨mW', rfl, hdR', hd1', hd2', hp1, hp2⟩
      exact denote_roRemap hwf hΓ k hQ hX (roVs_pushSame r hvs) hls hchkK mW'
        hdR' hd1' hd2' (hk1 r _ hp1) (hk2 r _ hp2)
    · rintro g cs ys m' ⟨mW', rfl, hdR', hd1', hd2', hex1, hex2⟩
      exact hX g cs ys mW' hdR' hd1' hd2' (he1 g cs ys _ hex1) (he2 g cs ys _ hex2)
  | .callTable _ _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hchk, _, _, _, _, _, _ => by
    dsimp only [checkRo] at hchk; cases hchk
  | .callInd _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hchk, _, _, _, _, _, _ => by
    dsimp only [checkRo] at hchk; cases hchk
  | .stackalloc _ _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hchk, _, _, _, _, _, _ => by
    dsimp only [checkRo] at hchk; cases hchk
  | .jnz c t e, _, _, _, _, _, _, hQ, hX, tgs, ltys, vs1, vs2, vsR, ls1, ls2, lsR,
      hvs, hls, hchk, mW, hdR, hd1, hd2, h1, h2 => by
    dsimp only [checkRo] at hchk
    cases htg : roArgTag tgs c with
    | none => rw [htg] at hchk; cases hchk
    | some tg =>
      rw [htg] at hchk
      cases tg with
      | ro _ _ => cases hchk
      | same _ =>
        rw [Bool.and_eq_true] at hchk
        obtain ⟨hct, hce⟩ := hchk
        obtain ⟨c1, c2, cR, hc1, hc2, hcR, hrel⟩ := roArgTag_rel hvs c htg
        obtain ⟨heq1, heq2⟩ := valRel_same_eq hrel
        dsimp only [denote] at h1 h2 ⊢
        rw [hc1] at h1; rw [hc2] at h2; rw [hcR]
        dsimp only [wp] at h1 h2 ⊢
        rw [heq1] at h1; rw [heq2] at h2
        exact ⟨fun ht =>
            denote_roRemap hwf hΓ t hQ hX hvs hls hct mW hdR hd1 hd2 (h1.1 ht) (h2.1 ht),
          fun hf =>
            denote_roRemap hwf hΓ e hQ hX hvs hls hce mW hdR hd1 hd2 (h1.2 hf) (h2.2 hf)⟩
  | .jump (ts := ts) j args, _, _, _, _, _, _, _, _, tgs, ltys, vs1, vs2, vsR, ls1, ls2, lsR,
      hvs, hls, hchk, mW, hdR, hd1, hd2, h1, h2 => by
    dsimp only [checkRo] at hchk
    have hlk := roLs_lookup hls ts j
    cases hg : listGet? ltys j with
    | none => rw [hg] at hchk; cases hchk
    | some ts' =>
      rw [hg] at hchk hlk; dsimp only at hchk hlk
      cases hdec : listTyDecEq ts' ts with
      | isFalse _ => rw [hdec] at hchk; cases hchk
      | isTrue heq =>
        rw [hdec] at hchk hlk; dsimp only at hchk hlk
        obtain ⟨j1, j2, jR, hj1, hj2, hjR, hjRel⟩ := hlk
        obtain ⟨a1, a2, aR, ha1, ha2, haR, heq1, heq2⟩ := allArgsSame_rel hvs args hchk
        dsimp only [denote] at h1 h2 ⊢
        rw [hj1, ha1] at h1; rw [hj2, ha2] at h2; rw [hjR, haR]
        dsimp only [wp] at h1 h2 ⊢
        rw [heq1] at h1; rw [heq2] at h2
        exact hjRel (vals aR) mW hdR hd1 hd2 h1 h2
  | .ret vs', _, _, _, _, _, _, hQ, _, tgs, _, vs1, vs2, vsR, _, _, _,
      hvs, _, hchk, mW, hdR, hd1, hd2, h1, h2 => by
    dsimp only [checkRo] at hchk
    obtain ⟨a1, a2, aR, ha1, ha2, haR, heq1, heq2⟩ := allArgsSame_rel hvs vs' hchk
    dsimp only [denote] at h1 h2 ⊢
    rw [ha1] at h1; rw [ha2] at h2; rw [haR]
    dsimp only [wp] at h1 h2 ⊢
    rw [heq1] at h1; rw [heq2] at h2
    exact hQ (vals aR) mW hdR hd1 hd2 h1 h2
  | .exit f args, _, _, _, _, _, _, _, hX, tgs, _, vs1, vs2, vsR, _, _, _,
      hvs, _, hchk, mW, hdR, hd1, hd2, h1, h2 => by
    dsimp only [checkRo] at hchk
    obtain ⟨a1, a2, aR, ha1, ha2, haR, heq1, heq2⟩ := allArgsSame_rel hvs args hchk
    dsimp only [denote] at h1 h2 ⊢
    rw [ha1] at h1; rw [ha2] at h2; rw [haR]
    dsimp only [wp] at h1 h2 ⊢
    rw [heq1] at h1; rw [heq2] at h2
    exact hX f _ (vals aR) mW hdR hd1 hd2 h1 h2
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _ => by
    exact False.elim h1
  | .group (sig := sig) bodies k, Q1, Q2, QR, X1, X2, XR, hQ, hX,
      tgs, ltys, vs1, vs2, vsR, ls1, ls2, lsR, hvs, hls, hchk, mW, hdR, hd1, hd2, h1, h2 => by
    dsimp only [checkRo] at hchk
    rw [Bool.and_eq_true] at hchk
    obtain ⟨hchkB, hchkK⟩ := hchk
    dsimp only [denote, wp] at h1 h2 ⊢
    intro JsR hclR
    let bodies2 : Tup Cont sig → Blocks Val Cont rs sig :=
      fun Js2 => denoteB Val Cont bodies vs2 (pushTup Js2 ls2)
    have hwfB2 : ∀ Ja Jb, WfB (diagCtxV' vs2) (Tup.zip Ja Jb ++ diagCtxL' ls2)
        (bodies2 Ja) (bodies2 Jb) := fun Ja Jb =>
      denoteB_wf bodies (ctxRel_diagCtxV' vs2) (ctxRel_pushTup Ja Jb (ctxRel_diagCtxL' ls2))
    let Js2 := lfp Γ2 Q2 X2 bodies2
    have hcl2 : Closed Γ2 Q2 X2 (bodies2 Js2) Js2 :=
      lfp_closed (diagV_diagCtxV' vs2) (monoD_diagCtxL' ls2) hwfB2
    let Js1 : Tup Cont sig := Tup.ofMember sig fun i xs m1 =>
      ∀ mW' : Mem 64, m1 = mW'.union cfg.mC1 →
        mW'.inter cfg.mR = ∅ → mW'.inter cfg.mC1 = ∅ → mW'.inter cfg.mC2 = ∅ →
        Js2.get i xs (mW'.union cfg.mC2) → JsR.get i xs (mW'.union cfg.mR)
    have hJrel : ∀ {ts} (i : Member ts sig) xs (mW' : Mem 64),
        mW'.inter cfg.mR = ∅ → mW'.inter cfg.mC1 = ∅ → mW'.inter cfg.mC2 = ∅ →
        Js1.get i xs (mW'.union cfg.mC1) → Js2.get i xs (mW'.union cfg.mC2) →
        JsR.get i xs (mW'.union cfg.mR) := by
      intro ts i xs mW' hdR' hd1' hd2' hj1 hj2
      rw [Tup.get_ofMember] at hj1
      exact hj1 mW' rfl hdR' hd1' hd2' hj2
    have hls' : RoLs cfg (pushTypes sig ltys) (pushTup Js1 ls1) (pushTup Js2 ls2)
        (pushTup JsR lsR) :=
      roLs_pushTup Js1 Js2 JsR hJrel hls
    have hcl1 : Closed Γ1 Q1 X1 (denoteB Val Cont bodies vs1 (pushTup Js1 ls1)) Js1 := by
      rw [closed_iff]
      intro ts i xs m1 hb1
      rw [Tup.get_ofMember]
      rintro mW' rfl hdR' hd1' hd2' hj2
      have hb2 : wp Γ2 Q2 X2 ((bodies2 Js2).get i xs) (mW'.union cfg.mC2) :=
        lfp_unfold (diagV_diagCtxV' vs2) (monoD_diagCtxL' ls2) hwfB2 i xs _ hj2
      have hbR := denoteB_get_roRemap hwf hΓ bodies hQ hX i hvs hls' hchkB xs mW'
        hdR' hd1' hd2' hb1 hb2
      exact (closed_iff ΓR QR XR _ JsR).mp hclR i xs _ hbR
    exact denote_roRemap hwf hΓ k hQ hX hvs hls' hchkK mW hdR hd1 hd2 (h1 Js1 hcl1) (h2 Js2 hcl2)

private theorem denoteB_get_roRemap {cfg : RoCfg} (hwf : cfg.Wf)
    {calleeMask : Sym → List (Option Nat)} {Γ1 Γ2 ΓR : Env}
    (hΓ : ∀ f as bs args1 args2 argsR (cfg' : RoCfg) (mW : Mem 64) P1 E1 P2 E2,
      cfg'.Wf → mW.inter cfg'.mR = ∅ → mW.inter cfg'.mC1 = ∅ → mW.inter cfg'.mC2 = ∅ →
      ArgsRelMask cfg' (calleeMask f) args1 args2 argsR →
      Γ1 f as bs args1 (mW.union cfg'.mC1) P1 E1 →
      Γ2 f as bs args2 (mW.union cfg'.mC2) P2 E2 →
      ΓR f as bs argsR (mW.union cfg'.mR)
        (fun r m' => ∃ mW' : Mem 64, m' = mW'.union cfg'.mR ∧
          mW'.inter cfg'.mR = ∅ ∧ mW'.inter cfg'.mC1 = ∅ ∧ mW'.inter cfg'.mC2 = ∅ ∧
          P1 r (mW'.union cfg'.mC1) ∧ P2 r (mW'.union cfg'.mC2))
        (fun g cs ys m' => ∃ mW' : Mem 64, m' = mW'.union cfg'.mR ∧
          mW'.inter cfg'.mR = ∅ ∧ mW'.inter cfg'.mC1 = ∅ ∧ mW'.inter cfg'.mC2 = ∅ ∧
          E1 g cs ys (mW'.union cfg'.mC1) ∧ E2 g cs ys (mW'.union cfg'.mC2)))
    {rs : List Ty} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) →
    {Q1 Q2 QR : Post rs} → {X1 X2 XR : XPost} →
    (∀ r (mW : Mem 64), mW.inter cfg.mR = ∅ → mW.inter cfg.mC1 = ∅ → mW.inter cfg.mC2 = ∅ →
      Q1 r (mW.union cfg.mC1) → Q2 r (mW.union cfg.mC2) → QR r (mW.union cfg.mR)) →
    (∀ g cs ys (mW : Mem 64), mW.inter cfg.mR = ∅ → mW.inter cfg.mC1 = ∅ → mW.inter cfg.mC2 = ∅ →
      X1 g cs ys (mW.union cfg.mC1) → X2 g cs ys (mW.union cfg.mC2) →
      XR g cs ys (mW.union cfg.mR)) →
    {ts : List Ty} → (i : Member ts sig) →
    {tgs : List (Ty × RoTag)} → {ltys : List (List Ty)} →
    {vs1 vs2 vsR : List ((t : Ty) × Val t)} →
    {ls1 ls2 lsR : List ((ts : List Ty) × Cont ts)} →
    RoVs cfg tgs vs1 vs2 vsR → RoLs cfg ltys ls1 ls2 lsR →
    checkRoB calleeMask (cfg.entries.map RoEntry.sz) tgs ltys tb = true →
    (xs : Tup Val ts) → ∀ mW : Mem 64,
      mW.inter cfg.mR = ∅ → mW.inter cfg.mC1 = ∅ → mW.inter cfg.mC2 = ∅ →
      wp Γ1 Q1 X1 ((denoteB Val Cont tb vs1 ls1).get i xs) (mW.union cfg.mC1) →
      wp Γ2 Q2 X2 ((denoteB Val Cont tb vs2 ls2).get i xs) (mW.union cfg.mC2) →
      wp ΓR QR XR ((denoteB Val Cont tb vsR lsR).get i xs) (mW.union cfg.mR)
  | _ :: _, .cons b _, _, _, _, _, _, _, hQ, hX, _, .here, _, _, _, _, _, _, _, _,
      hvs, hls, hchk, xs, mW, hdR, hd1, hd2, h1, h2 => by
    dsimp only [checkRoB] at hchk; rw [Bool.and_eq_true] at hchk
    exact denote_roRemap hwf hΓ b hQ hX (roVs_pushSame xs hvs) hls hchk.1 mW hdR hd1 hd2 h1 h2
  | _ :: _, .cons _ bs, _, _, _, _, _, _, hQ, hX, _, .there i, _, _, _, _, _, _, _, _,
      hvs, hls, hchk, xs, mW, hdR, hd1, hd2, h1, h2 => by
    dsimp only [checkRoB] at hchk; rw [Bool.and_eq_true] at hchk
    exact denoteB_get_roRemap hwf hΓ bs hQ hX i hvs hls hchk.2 xs mW hdR hd1 hd2 h1 h2
end

private theorem func_renorm_wp_iff {as rs : List Ty} {Γ : Env} {f : Func as rs} (h : f.Wf)
    (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost) :
    Func.wp Γ (Func.renorm f) xs m Q X ↔ Func.wp Γ f xs m Q X := by
  rw [Func.wp_iff_wpGen (Func.renorm_wf f), Func.wp_iff_wpGen h]
  exact Func.renorm_wpGen_iff ObsSem.plain_mono h

private theorem argsRelMask_build_pat {cfg : RoCfg} (hwf : cfg.Wf) :
    {as : List Ty} → (mask : List (Option Nat)) →
    mask.length = as.length →
    (xs1 xs2 xsR : Tup Val as) →
    ArgsRelMask cfg mask xs1 xs2 xsR →
    ∀ (idx : Nat) (accT : List (Ty × RoTag)) (accE : List RoEntry)
      (vs1 vs2 vsR : List ((t : Ty) × Val t)),
      RoVs ⟨cfg.mC1, cfg.mC2, cfg.mR, accE⟩ accT vs1 vs2 vsR →
      accE.length = idx →
      (⟨cfg.mC1, cfg.mC2, cfg.mR, accE⟩ : RoCfg).Wf →
      ∃ (pat : List (Option Nat)) (tgs : List (Ty × RoTag)) (es : List RoEntry),
        pat ∈ expandMask mask ∧
        initRoTagsAux as pat idx accT (accE.map RoEntry.sz) = some (tgs, es.map RoEntry.sz) ∧
        (⟨cfg.mC1, cfg.mC2, cfg.mR, es⟩ : RoCfg).Wf ∧
        RoVs ⟨cfg.mC1, cfg.mC2, cfg.mR, es⟩ tgs
          (pushTup xs1 vs1) (pushTup xs2 vs2) (pushTup xsR vsR)
  | [], [], _, (), (), (), _, _, accT, accE, _, _, _, hvs, _, hwfA =>
    ⟨[], accT, accE, List.mem_cons_self, rfl, hwfA, hvs⟩
  | [], _ :: _, hmlen, (), (), (), _, _, _, _, _, _, _, _, _, _ => nomatch hmlen
  | _ :: _, [], hmlen, _, _, _, _, _, _, _, _, _, _, _, _, _ => nomatch hmlen
  | t :: as, m :: ms, hmlen, (x1, xs1), (x2, xs2), (xR, xsR), ⟨hhead, htail⟩,
      idx, accT, accE, vs1, vs2, vsR, hvs, hlen, hwfA => by
    have hms : ms.length = as.length := Nat.succ.inj hmlen
    cases m with
    | none =>
      rcases hhead with ⟨hx1, hx2⟩ | ⟨_, _, hm, _⟩
      · have hrelX : ValRel ⟨cfg.mC1, cfg.mC2, cfg.mR, accE⟩ t (.same none) x1 x2 xR :=
          ⟨hx1, hx2, trivial⟩
        obtain ⟨pat, tgs, es, hmem, hinit, hwfE, hvsE⟩ :=
          argsRelMask_build_pat hwf ms hms xs1 xs2 xsR htail idx
            ((t, .same none) :: accT) accE (⟨t, x1⟩ :: vs1) (⟨t, x2⟩ :: vs2) (⟨t, xR⟩ :: vsR)
            (.cons hrelX hvs) hlen hwfA
        exact ⟨none :: pat, tgs, es, List.mem_map_of_mem hmem, hinit, hwfE, hvsE⟩
      · cases hm
    | some sz =>
      rcases hhead with ⟨hx1, hx2⟩ | ⟨sz', e, hm, heMem, hszLe, hve⟩
      · have hrelX : ValRel ⟨cfg.mC1, cfg.mC2, cfg.mR, accE⟩ t (.same none) x1 x2 xR :=
          ⟨hx1, hx2, trivial⟩
        obtain ⟨pat, tgs, es, hmem, hinit, hwfE, hvsE⟩ :=
          argsRelMask_build_pat hwf ms hms xs1 xs2 xsR htail idx
            ((t, .same none) :: accT) accE (⟨t, x1⟩ :: vs1) (⟨t, x2⟩ :: vs2) (⟨t, xR⟩ :: vsR)
            (.cons hrelX hvs) hlen hwfA
        exact ⟨none :: pat, tgs, es,
          List.mem_append_left _ (List.mem_map_of_mem hmem), hinit, hwfE, hvsE⟩
      · cases Option.some.inj hm
        have ht : t = i64 := by
          cases t with
          | bits n =>
            cases n with
            | zero => cases hve
            | succ n =>
              by_cases h64 : n + 1 = 64
              · have hn : n = 63 := by omega
                subst hn; rfl
              · dsimp only [ValRelEntry] at hve
                split at hve
                · omega
                · exact False.elim hve
          | bool | float _ | pair _ _ => cases hve
        subst ht
        obtain ⟨hp1, hp2, hpR⟩ := hve
        let e' : RoEntry := ⟨e.pC1, e.pC2, e.pR, sz⟩
        have hwfA' : (⟨cfg.mC1, cfg.mC2, cfg.mR, accE ++ [e']⟩ : RoCfg).Wf :=
          ⟨hwf.1, fun e0 he0 => by
            rcases List.mem_append.mp he0 with hl | hr
            · exact hwfA.2 e0 hl
            · rcases List.mem_singleton.mp hr with rfl
              intro j hj; exact hwf.2 e heMem j (Nat.lt_of_lt_of_le hj hszLe)⟩
        have hget : listGet? (accE ++ [e']) idx = some e' := by
          have : ∀ (l : List RoEntry) (k : Nat), l.length = k →
              listGet? (l ++ [e']) k = some e' := by
            intro l; induction l with
            | nil => intro k hk; subst hk; rfl
            | cons a l ih =>
              intro k hk; cases k with
              | zero => simp at hk
              | succ k => exact ih k (by simpa using hk)
          exact this accE idx hlen
        have hvsMono : ∀ {tgs' vs1' vs2' vsR'},
            RoVs ⟨cfg.mC1, cfg.mC2, cfg.mR, accE⟩ tgs' vs1' vs2' vsR' →
            RoVs ⟨cfg.mC1, cfg.mC2, cfg.mR, accE ++ [e']⟩ tgs' vs1' vs2' vsR' := by
          intro tgs' vs1' vs2' vsR' hv
          induction hv with
          | nil => exact .nil
          | @cons u tg' u1 u2 uR _ _ _ _ hr _ ih =>
            refine .cons ?_ ih
            cases tg' with
            | same _ => exact hr
            | ro i off =>
              have hgetApp : ∀ (l : List RoEntry) (k : Nat) (e0 : RoEntry),
                  listGet? l k = some e0 → listGet? (l ++ [e']) k = some e0 := by
                intro l; induction l with
                | nil => intro _ _ h; cases h
                | cons a l ihl =>
                  intro k e0 hk; cases k with
                  | zero => exact hk
                  | succ k => exact ihl k e0 hk
              cases u with
              | bits n =>
                cases n with
                | zero => exact hr
                | succ n =>
                  by_cases h64 : n + 1 = 64
                  · have hn : n = 63 := by omega
                    subst hn
                    obtain ⟨e0, he0, hp1', hp2', hpR'⟩ := hr
                    exact ⟨e0, hgetApp accE i e0 he0, hp1', hp2', hpR'⟩
                  · dsimp only [ValRel] at hr ⊢
                    split at hr
                    · exact hr
                    · exfalso; exact h64 (by rename_i hEq _ _ _ _; cases hEq; rfl)
                    · exact False.elim hr
              | bool | float _ | pair _ _ => exact hr
        have hrelX : ValRel ⟨cfg.mC1, cfg.mC2, cfg.mR, accE ++ [e']⟩ i64 (.ro idx 0) x1 x2 xR :=
          ⟨e', hget, by simpa [e'] using hp1, by simpa [e'] using hp2, by simpa [e'] using hpR⟩
        have hlen' : (accE ++ [e']).length = idx + 1 := by simp [hlen]
        obtain ⟨pat, tgs, es, hmem, hinit, hwfE, hvsE⟩ :=
          argsRelMask_build_pat hwf ms hms xs1 xs2 xsR htail (idx + 1)
            ((i64, .ro idx 0) :: accT) (accE ++ [e'])
            (⟨i64, x1⟩ :: vs1) (⟨i64, x2⟩ :: vs2) (⟨i64, xR⟩ :: vsR)
            (.cons hrelX (hvsMono hvs)) hlen' hwfA'
        have hinit' : initRoTagsAux (i64 :: as) (some sz :: pat) idx accT (accE.map RoEntry.sz) =
            some (tgs, es.map RoEntry.sz) := by
          dsimp only [initRoTagsAux]
          have hdec : tyDecEq i64 i64 = isTrue rfl := rfl
          rw [hdec]
          simpa only [List.map_append, List.map_cons, List.map_nil] using hinit
        exact ⟨some sz :: pat, tgs, es,
          List.mem_append_right _ (List.mem_map_of_mem hmem), hinit', hwfE, hvsE⟩

/-- Master kernel-checked theorem: if `fn.Wf`, `fn` implements `S` under `Γ1`, `checkFuncRoMask`
passes (`decide +kernel`), and `ΓR` honors `roLiftMask` on every callee, then `Func.wp ΓR fn`
honors `Spec.roLiftMask S mask`! -/
private theorem wp_roLiftMask_of_checkRo {as rs : List Ty}
    {calleeMask : Sym → List (Option Nat)} {Γ1 ΓR : Env}
    {fn : Func as rs} {S : Spec as rs} {mask : List (Option Nat)}
    (hmlen : mask.length = as.length)
    (hwfFn : fn.Wf)
    (hImpl : ∀ xs m Q X, S xs m Q X → Func.wp Γ1 fn xs m Q X)
    (hChk : checkFuncRoMask calleeMask mask fn = true)
    (hΓ : ∀ f as' bs' args1 args2 argsR (cfg' : RoCfg) (mW : Mem 64) P1 E1 P2 E2,
      cfg'.Wf → mW.inter cfg'.mR = ∅ → mW.inter cfg'.mC1 = ∅ → mW.inter cfg'.mC2 = ∅ →
      ArgsRelMask cfg' (calleeMask f) args1 args2 argsR →
      Γ1 f as' bs' args1 (mW.union cfg'.mC1) P1 E1 →
      Γ1 f as' bs' args2 (mW.union cfg'.mC2) P2 E2 →
      ΓR f as' bs' argsR (mW.union cfg'.mR)
        (fun r m' => ∃ mW' : Mem 64, m' = mW'.union cfg'.mR ∧
          mW'.inter cfg'.mR = ∅ ∧ mW'.inter cfg'.mC1 = ∅ ∧ mW'.inter cfg'.mC2 = ∅ ∧
          P1 r (mW'.union cfg'.mC1) ∧ P2 r (mW'.union cfg'.mC2))
        (fun g cs ys m' => ∃ mW' : Mem 64, m' = mW'.union cfg'.mR ∧
          mW'.inter cfg'.mR = ∅ ∧ mW'.inter cfg'.mC1 = ∅ ∧ mW'.inter cfg'.mC2 = ∅ ∧
          E1 g cs ys (mW'.union cfg'.mC1) ∧ E2 g cs ys (mW'.union cfg'.mC2))) :
    ∀ xs m Q X, Spec.roLiftMask S mask xs m Q X → Func.wp ΓR fn xs m Q X := by
  rintro xsR m Q X ⟨cfg, mW, xs1, xs2, P1, P2, E1, E2, hcfgWf, rfl, hdR, hd1, hd2,
    hrel, hs1, hs2, hQ, hX⟩
  obtain ⟨pat, tgs, es, hpatMem, hinit, hwfE, hvsE⟩ :=
    argsRelMask_build_pat hcfgWf mask hmlen xs1 xs2 xsR hrel 0 [] [] [] [] [] .nil rfl
      ⟨hcfgWf.1, fun _ h => nomatch h⟩
  have hchkPat : checkRo calleeMask (es.map RoEntry.sz) tgs [] (reifyFunc fn) = true := by
    have hall := List.all_eq_true.mp hChk pat hpatMem
    simp only [List.map_nil] at hinit
    rw [hinit] at hall
    exact hall
  have hwp1 : Func.wp Γ1 (Func.renorm fn) xs1 (mW.union cfg.mC1) P1 E1 :=
    (func_renorm_wp_iff hwfFn xs1 _ P1 E1).mpr (hImpl xs1 _ P1 E1 hs1)
  have hwp2 : Func.wp Γ1 (Func.renorm fn) xs2 (mW.union cfg.mC2) P2 E2 :=
    (func_renorm_wp_iff hwfFn xs2 _ P2 E2).mpr (hImpl xs2 _ P2 E2 hs2)
  have hwpR : Func.wp ΓR (Func.renorm fn) xsR (mW.union cfg.mR) Q X :=
    denote_roRemap (cfg := ⟨cfg.mC1, cfg.mC2, cfg.mR, es⟩) hwfE hΓ (reifyFunc fn)
      hQ hX hvsE .nil hchkPat mW hdR hd1 hd2 hwp1 hwp2
  exact (func_renorm_wp_iff hwfFn xsR _ Q X).mp hwpR

/-! ## 2. Callee Read-Only Mask Table & Kernel-Checked `RoChecked` Proofs -/

@[expose] public def caAcbCalleeMask (s : Sym) : List (Option Nat) :=
  match s with
  -- BigNum
  | "bi_is_neg" | "bi_from_i64" | "bi_neg" => [none, none]
  | "bi_cmp" | "bi_add" | "bi_sub" | "bi_mul" => [none, none, none]
  | "bi_divmod" => [none, none, none, none]
  -- Mag
  | "mag_zero" | "mag_one" | "mag_inf" => [none]
  | "mag_is_zero" | "mag_is_finite" => [some 16]
  | "mag_set" | "mag_sqrt" => [none, some 16]
  | "mag_set_ui" | "mag_set_ui_lower" => [none, none]
  | "mag_set_ui_2exp_si" => [none, none, none]
  | "mag_mul_2exp_si" | "mag_pow_ui" | "mag_geom_series" => [none, some 16, none]
  | "mag_add" | "mag_sub_lower" | "mag_mul" | "mag_div" => [none, some 16, some 16]
  -- Arf
  | "arb_ctx_alloc" | "arf_bi_bitlen" | "arf_bi_top64" | "arf_set_fmpz" => [none, none]
  | "arf_bi_shl" | "arf_set_si" => [none, none, none]
  | "arf_bi_shr_rnd" => [none, none, none, none]
  | "arf_zero" | "arf_one" | "arf_pos_inf" | "arf_neg_inf" | "arf_nan" => [none]
  | "arf_is_zero" | "arf_is_finite" | "arf_is_nan" => [some 24]
  | "arf_sgn" | "arf_get_si_floor" => [none, some 24]
  | "arf_set" => [none, some 24]
  | "arf_neg" | "arf_get_mag" | "arf_get_mag_lower" => [none, none, some 24]
  | "arf_cmp_abs_mag" => [none, some 24, some 16]
  | "arf_set_round_fmpz_err" => [none, none, none, none, none, none]
  | "arf_add_err" | "arf_sub_err" | "arf_mul_err" | "arf_div_err" =>
      [none, none, none, some 24, some 24, none]
  | "arf_set_fmpq_err" => [none, none, none, some 16, none]
  | "arf_sqrt_err" => [none, none, none, some 24, none]
  -- Arb
  | "arb_is_finite" | "arb_is_zero" => [some 40]
  | "arb_zero" | "arb_one" | "arb_indeterminate" => [none]
  | "arb_set" => [none, some 40]
  | "arb_set_si" | "arb_mul_2exp_si" | "arb_const_pi" | "arb_const_log2" => [none, none, none]
  | "arb_set_fmpq" => [none, none, some 16, none]
  | "arb_set_round" | "arb_inv" | "arb_atan" | "arb_atan_small" | "arb_atanh_small" =>
      [none, none, none, none]
  | "arb_neg" => [none, none, some 40]
  | "arb_contains_zero" | "arb_is_positive" | "arb_is_negative" => [none, some 40]
  | "arb_add" | "arb_sub" | "arb_mul" | "arb_div" | "arb_hypot" =>
      [none, none, some 40, some 40, none]
  | "arb_cmp_prec" | "arb_overlaps" => [none, some 40, some 40]
  | "arb_sqr" | "arb_sqrt" | "arb_exp" | "arb_log" => [none, none, some 40, none]
  | "arb_mul_si" | "arb_div_si" => [none, none, none, none, none]
  | "arb_mag_expm1_upper" => [none, none]
  | "arb_sin_cos" => [none, none, none, some 40, none]
  -- Acb
  | "acb_is_finite" | "acb_is_zero" | "acb_is_real" => [some 80]
  | "acb_zero" | "acb_one" | "acb_onei" | "acb_indeterminate" => [none]
  | "acb_set" => [none, some 80]
  | "acb_set_fmpq" => [none, none, some 16, none]
  | "acb_set_round" => [none, none, none, none]
  | "acb_contains_zero" => [none, some 80]
  | "acb_overlaps" => [none, some 80, some 80]
  | "acb_add" | "acb_sub" | "acb_mul" | "acb_div" => [none, none, some 80, some 80, none]
  | "acb_mul_arb" | "acb_pow_ui" => [none, none, some 80, none, none]
  | "acb_abs" | "acb_arg" | "acb_sqrt" | "acb_exp" | "acb_log" => [none, none, some 80, none]
  | _ => []

/-- Abstract predicate witnessing that `fn` passes the static read-only checker for `mask`. -/
public def RoChecked {as rs : List Ty} (mask : List (Option Nat)) (fn : Func as rs) : Prop :=
  checkFuncRoMask caAcbCalleeMask mask fn = true

public theorem wp_roLiftMask_of_checked {as rs : List Ty} {Γ1 ΓR : Env}
    {fn : Func as rs} {S : Spec as rs} {mask : List (Option Nat)}
    (hmlen : mask.length = as.length) (hwfFn : fn.Wf)
    (hImpl : ∀ xs m Q X, S xs m Q X → Func.wp Γ1 fn xs m Q X)
    (hChk : RoChecked mask fn)
    (hΓ : ∀ f as' bs' args1 args2 argsR (cfg' : RoCfg) (mW : Mem 64) P1 E1 P2 E2,
      cfg'.Wf → mW.inter cfg'.mR = ∅ → mW.inter cfg'.mC1 = ∅ → mW.inter cfg'.mC2 = ∅ →
      ArgsRelMask cfg' (caAcbCalleeMask f) args1 args2 argsR →
      Γ1 f as' bs' args1 (mW.union cfg'.mC1) P1 E1 →
      Γ1 f as' bs' args2 (mW.union cfg'.mC2) P2 E2 →
      ΓR f as' bs' argsR (mW.union cfg'.mR)
        (fun r m' => ∃ mW' : Mem 64, m' = mW'.union cfg'.mR ∧
          mW'.inter cfg'.mR = ∅ ∧ mW'.inter cfg'.mC1 = ∅ ∧ mW'.inter cfg'.mC2 = ∅ ∧
          P1 r (mW'.union cfg'.mC1) ∧ P2 r (mW'.union cfg'.mC2))
        (fun g cs ys m' => ∃ mW' : Mem 64, m' = mW'.union cfg'.mR ∧
          mW'.inter cfg'.mR = ∅ ∧ mW'.inter cfg'.mC1 = ∅ ∧ mW'.inter cfg'.mC2 = ∅ ∧
          E1 g cs ys (mW'.union cfg'.mC1) ∧ E2 g cs ys (mW'.union cfg'.mC2))) :
    ∀ xs m Q X, Spec.roLiftMask S mask xs m Q X → Func.wp ΓR fn xs m Q X :=
  wp_roLiftMask_of_checkRo hmlen hwfFn hImpl hChk hΓ

public section

theorem checkRo_arf_one : RoChecked (caAcbCalleeMask "arf_one") arf_one.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arf_set_fmpz : RoChecked (caAcbCalleeMask "arf_set_fmpz") arf_set_fmpz.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arf_set : RoChecked (caAcbCalleeMask "arf_set") arf_set.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arf_neg : RoChecked (caAcbCalleeMask "arf_neg") arf_neg.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arf_get_si_floor :
    RoChecked (caAcbCalleeMask "arf_get_si_floor") arf_get_si_floor.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arf_add_err : RoChecked (caAcbCalleeMask "arf_add_err") arf_add_err.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arf_sub_err : RoChecked (caAcbCalleeMask "arf_sub_err") arf_sub_err.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arf_mul_err : RoChecked (caAcbCalleeMask "arf_mul_err") arf_mul_err.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arf_div_err : RoChecked (caAcbCalleeMask "arf_div_err") arf_div_err.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arf_set_fmpq_err :
    RoChecked (caAcbCalleeMask "arf_set_fmpq_err") arf_set_fmpq_err.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arf_sqrt_err : RoChecked (caAcbCalleeMask "arf_sqrt_err") arf_sqrt_err.body := by
  unfold RoChecked; decide +kernel

theorem checkRo_arb_one : RoChecked (caAcbCalleeMask "arb_one") arb_one.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arb_indeterminate :
    RoChecked (caAcbCalleeMask "arb_indeterminate") arb_indeterminate.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arb_mul_2exp_si :
    RoChecked (caAcbCalleeMask "arb_mul_2exp_si") arb_mul_2exp_si.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arb_set : RoChecked (caAcbCalleeMask "arb_set") arb_set.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arb_set_fmpq : RoChecked (caAcbCalleeMask "arb_set_fmpq") arb_set_fmpq.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arb_neg : RoChecked (caAcbCalleeMask "arb_neg") arb_neg.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arb_add : RoChecked (caAcbCalleeMask "arb_add") arb_add.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arb_sub : RoChecked (caAcbCalleeMask "arb_sub") arb_sub.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arb_overlaps : RoChecked (caAcbCalleeMask "arb_overlaps") arb_overlaps.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arb_mul : RoChecked (caAcbCalleeMask "arb_mul") arb_mul.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arb_sqr : RoChecked (caAcbCalleeMask "arb_sqr") arb_sqr.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arb_div : RoChecked (caAcbCalleeMask "arb_div") arb_div.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arb_sqrt : RoChecked (caAcbCalleeMask "arb_sqrt") arb_sqrt.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arb_hypot : RoChecked (caAcbCalleeMask "arb_hypot") arb_hypot.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arb_exp : RoChecked (caAcbCalleeMask "arb_exp") arb_exp.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arb_log : RoChecked (caAcbCalleeMask "arb_log") arb_log.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_arb_sin_cos : RoChecked (caAcbCalleeMask "arb_sin_cos") arb_sin_cos.body := by
  unfold RoChecked; decide +kernel

theorem checkRo_acb_one : RoChecked (caAcbCalleeMask "acb_one") acb_one.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_acb_onei : RoChecked (caAcbCalleeMask "acb_onei") acb_onei.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_acb_indeterminate :
    RoChecked (caAcbCalleeMask "acb_indeterminate") acb_indeterminate.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_acb_set : RoChecked (caAcbCalleeMask "acb_set") acb_set.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_acb_set_fmpq : RoChecked (caAcbCalleeMask "acb_set_fmpq") acb_set_fmpq.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_acb_overlaps : RoChecked (caAcbCalleeMask "acb_overlaps") acb_overlaps.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_acb_add : RoChecked (caAcbCalleeMask "acb_add") acb_add.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_acb_sub : RoChecked (caAcbCalleeMask "acb_sub") acb_sub.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_acb_mul : RoChecked (caAcbCalleeMask "acb_mul") acb_mul.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_acb_mul_arb : RoChecked (caAcbCalleeMask "acb_mul_arb") acb_mul_arb.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_acb_div : RoChecked (caAcbCalleeMask "acb_div") acb_div.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_acb_pow_ui : RoChecked (caAcbCalleeMask "acb_pow_ui") acb_pow_ui.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_acb_abs : RoChecked (caAcbCalleeMask "acb_abs") acb_abs.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_acb_arg : RoChecked (caAcbCalleeMask "acb_arg") acb_arg.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_acb_sqrt : RoChecked (caAcbCalleeMask "acb_sqrt") acb_sqrt.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_acb_exp : RoChecked (caAcbCalleeMask "acb_exp") acb_exp.body := by
  unfold RoChecked; decide +kernel
theorem checkRo_acb_log : RoChecked (caAcbCalleeMask "acb_log") acb_log.body := by
  unfold RoChecked; decide +kernel

end

/-! ## 4. Constructive Free-Block Finder, Byte Shifting, & Exact-Domain `roLift_sep_split` -/

@[expose] public def inByteIv (a : BitVec 64) (len : Nat) (k : BitVec 64) : Prop :=
  ∃ j : Nat, j < len ∧ k = a + BitVec.ofNat 64 j

private def blockForbOfIv (a : BitVec 64) (len : Nat) : List (Nat × Nat) :=
  if a.toNat + len ≤ 2 ^ 64 then
    [(a.toNat / 256, (a.toNat + len + 255) / 256)]
  else
    [(a.toNat / 256, 2 ^ 56), (0, (a.toNat + len - 2 ^ 64 + 255) / 256)]

private theorem pow64_eq_256_mul_pow56 : (2 ^ 64 : Nat) = 256 * 2 ^ 56 := by
  have h0 : (64 : Nat) = 8 + 56 := by decide
  have h2 : (2 : Nat) ^ 8 = 256 := by decide
  calc (2 ^ 64 : Nat) = 2 ^ (8 + 56) := congrArg (2 ^ ·) h0
    _ = 2 ^ 8 * 2 ^ 56 := Nat.pow_add 2 8 56
    _ = 256 * 2 ^ 56 := congrArg (· * 2 ^ 56) h2

private theorem pow63_eq_128_mul_pow56 : (2 ^ 63 : Nat) = 128 * 2 ^ 56 := by
  have h0 : (63 : Nat) = 7 + 56 := by decide
  have h2 : (2 : Nat) ^ 7 = 128 := by decide
  calc (2 ^ 63 : Nat) = 2 ^ (7 + 56) := congrArg (2 ^ ·) h0
    _ = 2 ^ 7 * 2 ^ 56 := Nat.pow_add 2 7 56
    _ = 128 * 2 ^ 56 := congrArg (· * 2 ^ 56) h2

private theorem blockForbOfIv_sum_nat (an len P : Nat) (ha : an < 256 * P) :
    ((if an + len ≤ 256 * P then
        [(an / 256, (an + len + 255) / 256)]
      else
        [(an / 256, P), (0, (an + len - 256 * P + 255) / 256)]).map
      (fun p => p.2 - p.1)).sum ≤ len / 256 + 3 := by
  by_cases h : an + len ≤ 256 * P
  · simp only [h, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · simp only [h, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

private theorem blockForbOfIv_sum (a : BitVec 64) (len : Nat) :
    ((blockForbOfIv a len).map (fun p => p.2 - p.1)).sum ≤ len / 256 + 3 := by
  unfold blockForbOfIv
  have h64 := pow64_eq_256_mul_pow56
  have ha : a.toNat < 256 * 2 ^ 56 := h64 ▸ a.isLt
  rw [h64]
  exact blockForbOfIv_sum_nat a.toNat len (2 ^ 56) ha

private theorem blockForbOfIv_hit {a : BitVec 64} {len b r : Nat}
    (hlen : len ≤ 2 ^ 63) (hb : b < 2 ^ 56) (hr : r < 256)
    (hin : inByteIv a len (BitVec.ofNat 64 (256 * b + r))) :
    ∃ p ∈ blockForbOfIv a len, p.1 ≤ b ∧ b < p.2 := by
  obtain ⟨j, hj, heq⟩ := hin
  have hnat := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have h64 := pow64_eq_256_mul_pow56
  have h63 := pow63_eq_128_mul_pow56
  rw [h64] at ha hnat
  rw [h63] at hlen
  unfold blockForbOfIv
  rw [h64]
  generalize (2 ^ 56 : Nat) = P at ha hnat hlen hb ⊢
  have hjlt : j < 256 * P := by omega
  have hbr : 256 * b + r < 256 * P := by omega
  rw [Nat.mod_eq_of_lt hbr, Nat.mod_eq_of_lt hjlt] at hnat
  split
  · refine ⟨(a.toNat / 256, (a.toNat + len + 255) / 256), List.mem_cons_self, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)] at hnat
    omega
  · by_cases hwrap : a.toNat + j < 256 * P
    · rw [Nat.mod_eq_of_lt hwrap] at hnat
      refine ⟨(a.toNat / 256, P), List.mem_cons_self, ?_⟩
      omega
    · have hmod : (a.toNat + j) % (256 * P) = a.toNat + j - 256 * P := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hnat
      refine ⟨(0, (a.toNat + len - 256 * P + 255) / 256),
        List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      omega

private theorem list_sum_erase_eq {α : Type} [BEq α] [LawfulBEq α] (f : α → Nat) :
    ∀ {l : List α} {x : α}, x ∈ l → (l.map f).sum = f x + ((l.erase x).map f).sum
  | [], _, h => nomatch h
  | a :: l, x, h => by
    by_cases hax : a == x
    · have heq : a = x := beq_iff_eq.mp hax
      subst heq; simp [List.erase_cons_head]
    · have hne : a ≠ x := fun e => hax (beq_iff_eq.mpr e)
      have hmem : x ∈ l := (List.mem_cons.mp h).resolve_left (fun e => hne e.symm)
      rw [List.erase_cons_tail (by simp [hax])]
      simp only [List.map_cons, List.sum_cons]
      have ih := list_sum_erase_eq f hmem
      omega

private theorem exists_not_in_intervals (N : Nat) :
    ∀ (k : Nat) (forb : List (Nat × Nat)) (c : Nat),
      forb.length ≤ k →
      c + (forb.map (fun p => p.2 - p.1)).sum < N →
      ∃ b : Nat, c ≤ b ∧ b < N ∧ ∀ p ∈ forb, ¬ (p.1 ≤ b ∧ b < p.2)
  | 0, forb, c, hlen, hsum => by
    have hnil : forb = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨c, Nat.le_refl c, by simpa using hsum, fun _ h => nomatch h⟩
  | k + 1, forb, c, hlen, hsum => by
    cases hfind : forb.find? (fun p => decide (p.1 ≤ c ∧ c < p.2)) with
    | none =>
      refine ⟨c, Nat.le_refl c, by omega, fun p hp hpc => ?_⟩
      have hn := List.find?_eq_none.mp hfind p hp
      simp [hpc] at hn
    | some p =>
      have hpMem : p ∈ forb := List.mem_of_find?_eq_some hfind
      have hpC : p.1 ≤ c ∧ c < p.2 := by simpa using List.find?_some hfind
      have hsumEq := list_sum_erase_eq (fun q : Nat × Nat => q.2 - q.1) hpMem
      have hlenE : (forb.erase p).length ≤ k := by
        rw [List.length_erase_of_mem hpMem]; omega
      have hsumE : p.2 + ((forb.erase p).map (fun q => q.2 - q.1)).sum < N := by omega
      obtain ⟨b, hb1, hb2, hbAvoid⟩ := exists_not_in_intervals N k (forb.erase p) p.2 hlenE hsumE
      refine ⟨b, by omega, hb2, fun q hq hqb => ?_⟩
      by_cases hqp : q = p
      · subst hqp; omega
      · exact hbAvoid q ((List.mem_erase_of_ne hqp).mpr hq) hqb

private theorem flatMap_blockForb_sum :
    ∀ (ivs : List (BitVec 64 × Nat)),
      ((ivs.flatMap (fun iv => blockForbOfIv iv.1 iv.2)).map (fun p => p.2 - p.1)).sum ≤
        (ivs.map (fun iv => iv.2 / 256 + 3)).sum
  | [] => Nat.le_refl 0
  | iv :: ivs => by
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have h1 := blockForbOfIv_sum iv.1 iv.2
    have h2 := flatMap_blockForb_sum ivs
    omega

public theorem find_two_free_blocks {ivs : List (BitVec 64 × Nat)}
    (hlen : ∀ iv ∈ ivs, iv.2 ≤ 2 ^ 63)
    (hsum : (ivs.map (fun iv => iv.2 / 256 + 3)).sum < 2 ^ 55) :
    ∃ b1 b2 : Nat,
      1 ≤ b1 ∧ b1 < 2 ^ 56 ∧ 1 ≤ b2 ∧ b2 < 2 ^ 56 ∧ b1 ≠ b2 ∧
      (∀ r < 256, ∀ iv ∈ ivs, ¬ inByteIv iv.1 iv.2 (BitVec.ofNat 64 (256 * b1 + r))) ∧
      (∀ r < 256, ∀ iv ∈ ivs, ¬ inByteIv iv.1 iv.2 (BitVec.ofNat 64 (256 * b2 + r))) := by
  let forb := ivs.flatMap (fun iv => blockForbOfIv iv.1 iv.2)
  have hfs : (forb.map (fun p => p.2 - p.1)).sum < 2 ^ 55 :=
    Nat.lt_of_le_of_lt (flatMap_blockForb_sum ivs) hsum
  obtain ⟨b1, hb1Lo, hb1Hi, hb1Av⟩ :=
    exists_not_in_intervals (2 ^ 56) forb.length forb 1 (Nat.le_refl _) (by omega)
  obtain ⟨b2, hb2Lo, hb2Hi, hb2Av⟩ :=
    exists_not_in_intervals (2 ^ 56) (((b1, b1 + 1) :: forb).length)
      ((b1, b1 + 1) :: forb) 1 (Nat.le_refl _) (by simp only [List.map_cons, List.sum_cons]; omega)
  have hne : b1 ≠ b2 := fun heq => by
    subst heq
    exact hb2Av (b1, b1 + 1) List.mem_cons_self ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  refine ⟨b1, b2, hb1Lo, hb1Hi, hb2Lo, hb2Hi, hne, ?_, ?_⟩
  · intro r hr iv hiv hin
    obtain ⟨p, hp, hpb⟩ := blockForbOfIv_hit (hlen iv hiv) hb1Hi hr hin
    exact hb1Av p (List.mem_flatMap.mpr ⟨iv, hiv, hp⟩) hpb
  · intro r hr iv hiv hin
    obtain ⟨p, hp, hpb⟩ := blockForbOfIv_hit (hlen iv hiv) hb2Hi hr hin
    exact hb2Av p (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨iv, hiv, hp⟩)) hpb

public theorem exact_dom_cancel {A B : Mem 64 → Prop} {mW mC : Mem 64}
    (hdisj : mW.inter mC = ∅)
    (hdom : ∀ mB, B mB → ∀ k, k ∈ mB ↔ k ∈ mC)
    (hm : (A ⋆ B) (mW.union mC)) : A mW := by
  obtain ⟨mA, mB, hu, hdAB, hA, hB⟩ := sep_iff.mp hm
  have hEq : mA = mW := by
    apply ext_getElem?
    intro k
    by_cases hk : k ∈ mC
    · have hkB : k ∈ mB := (hdom mB hB k).mpr hk
      have hna : k ∉ mA := fun ha => not_mem_of_inter_empty hdAB ha hkB
      have hnw : k ∉ mW := fun hw => not_mem_of_inter_empty hdisj hw hk
      rw [getElem?_eq_none hna, getElem?_eq_none hnw]
    · have hnb : k ∉ mB := fun hb => hk ((hdom mB hB k).mp hb)
      have huK := congrArg (fun m : Mem 64 => m[k]?) hu
      rw [union_eq, union_eq, getElem?_union, getElem?_union,
        getElem?_eq_none hnb, getElem?_eq_none hk] at huK
      simpa using huK
  exact hEq ▸ hA

public theorem inter_union_l_empty {a b c : Mem 64}
    (hac : a.inter c = ∅) (hbc : b.inter c = ∅) : (a.union b).inter c = ∅ :=
  eq_empty_iff_forall_not_mem.mpr fun k hk => by
    rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at hk
    rcases hk.1 with h1 | h2
    · exact not_mem_of_inter_empty hac h1 hk.2
    · exact not_mem_of_inter_empty hbc h2 hk.2

public theorem inter_union_r_empty {a b c : Mem 64}
    (hab : a.inter b = ∅) (hac : a.inter c = ∅) : a.inter (b.union c) = ∅ :=
  eq_empty_iff_forall_not_mem.mpr fun k hk => by
    rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at hk
    rcases hk.2 with h1 | h2
    · exact not_mem_of_inter_empty hab hk.1 h1
    · exact not_mem_of_inter_empty hac hk.1 h2

public theorem roLift_sep_split {D : BitVec 64 → Prop} {mW mR mC1 mC2 : Mem 64}
    {F1 F2 R1 R2 : Mem 64 → Prop}
    (hdR : mW.inter mR = ∅) (hd1 : mW.inter mC1 = ∅) (hd2 : mW.inter mC2 = ∅)
    (h12 : mC1.inter mC2 = ∅)
    (hD1 : ∀ mF, F1 mF → ∀ k, k ∈ mF ↔ D k)
    (hD2 : ∀ mF, F2 mF → ∀ k, k ∈ mF ↔ D k)
    (h1 : (F1 ⋆ R1) (mW.union mC1))
    (h2 : (F2 ⋆ R2) (mW.union mC2)) :
    ∃ mF mW_rest : Mem 64,
      mF.union mW_rest = mW ∧ mF.inter mW_rest = ∅ ∧
      (∀ k, k ∈ mF ↔ D k) ∧
      F1 mF ∧ F2 mF ∧
      R1 (mW_rest.union mC1) ∧ R2 (mW_rest.union mC2) ∧
      (Eq mF ⋆ Eq (mW_rest.union mR)) (mW.union mR) ∧
      ∀ (mF' m' : Mem 64),
        (∀ k, k ∈ mF' ↔ D k) →
        (Eq mF' ⋆ Eq (mW_rest.union mR)) m' →
        ∃ mW' : Mem 64,
          m' = mW'.union mR ∧
          mW'.inter mR = ∅ ∧ mW'.inter mC1 = ∅ ∧ mW'.inter mC2 = ∅ ∧
          (Eq mF' ⋆ R1) (mW'.union mC1) ∧ (Eq mF' ⋆ R2) (mW'.union mC2) := by
  obtain ⟨mF1, mR1, hu1, hdF1, hF1, hR1⟩ := sep_iff.mp h1
  obtain ⟨mF2, mR2, hu2, hdF2, hF2, hR2⟩ := sep_iff.mp h2
  have hDF1 := hD1 mF1 hF1
  have hDF2 := hD2 mF2 hF2
  have hDsubW : ∀ k, D k → k ∈ mW := fun k hk => by
    have hk1 : k ∈ mW.union mC1 := by
      rw [← hu1, union_eq, mem_union_iff]; exact Or.inl ((hDF1 k).mpr hk)
    have hk2 : k ∈ mW.union mC2 := by
      rw [← hu2, union_eq, mem_union_iff]; exact Or.inl ((hDF2 k).mpr hk)
    exact mem_of_two_disjoint_ro h12 hk1 hk2
  have hFEq : mF1 = mF2 := by
    apply ext_getElem?
    intro k
    by_cases hk : D k
    · have h1m : k ∈ mF1 := (hDF1 k).mpr hk
      have h2m : k ∈ mF2 := (hDF2 k).mpr hk
      have h1r : k ∉ mR1 := not_mem_of_inter_empty hdF1 h1m
      have h2r : k ∉ mR2 := not_mem_of_inter_empty hdF2 h2m
      have hw : k ∈ mW := hDsubW k hk
      have hc1 : k ∉ mC1 := not_mem_of_inter_empty hd1 hw
      have hc2 : k ∉ mC2 := not_mem_of_inter_empty hd2 hw
      have hu1k := congrArg (fun m : Mem 64 => m[k]?) hu1
      have hu2k := congrArg (fun m : Mem 64 => m[k]?) hu2
      rw [union_eq, union_eq, getElem?_union, getElem?_union,
        getElem?_eq_none h1r, getElem?_eq_none hc1] at hu1k
      rw [union_eq, union_eq, getElem?_union, getElem?_union,
        getElem?_eq_none h2r, getElem?_eq_none hc2] at hu2k
      simp only [Option.none_or] at hu1k hu2k
      exact hu1k.trans hu2k.symm
    · rw [getElem?_eq_none (fun hm => hk ((hDF1 k).mp hm)),
        getElem?_eq_none (fun hm => hk ((hDF2 k).mp hm))]
  subst hFEq
  let mW_rest : Mem 64 := mW.filter (fun k _ => !mF1.contains k)
  have hmemRest : ∀ k, k ∈ mW_rest ↔ k ∈ mW ∧ ¬ D k := fun k => by
    have hcf : mF1.contains k = false ↔ ¬ D k := by
      rw [← Bool.not_eq_true, contains_iff_mem, hDF1]
    simp only [mW_rest, mem_filter, getKey_eq, Bool.not_eq_true', hcf]
    exact ⟨fun ⟨hm, hnd⟩ => ⟨hm, hnd⟩, fun ⟨hm, hnd⟩ => ⟨hm, hnd⟩⟩
  have hdisjFW : mF1.inter mW_rest = ∅ :=
    eq_empty_iff_forall_not_mem.mpr fun k hk => by
      rw [inter_eq, mem_inter_iff] at hk
      exact ((hmemRest k).mp hk.2).2 ((hDF1 k).mp hk.1)
  have huFW : mF1.union mW_rest = mW := by
    apply ext_getElem?
    intro k
    rw [union_eq, getElem?_union]
    by_cases hk : D k
    · have h1m : k ∈ mF1 := (hDF1 k).mpr hk
      have hnr : k ∉ mW_rest := fun hr => ((hmemRest k).mp hr).2 hk
      have h1r : k ∉ mR1 := not_mem_of_inter_empty hdF1 h1m
      have hw : k ∈ mW := hDsubW k hk
      have hc1 : k ∉ mC1 := not_mem_of_inter_empty hd1 hw
      have hu1k := congrArg (fun m : Mem 64 => m[k]?) hu1
      rw [union_eq, union_eq, getElem?_union, getElem?_union,
        getElem?_eq_none h1r, getElem?_eq_none hc1] at hu1k
      simp only [Option.none_or] at hu1k
      rw [getElem?_eq_none hnr, Option.none_or, hu1k]
    · have hn1 : k ∉ mF1 := fun h => hk ((hDF1 k).mp h)
      rw [getElem?_eq_none hn1, Option.or_none]
      dsimp only [mW_rest]
      rw [getElem?_filter]
      have hcf : mF1.contains k = false := by
        rw [← Bool.not_eq_true, contains_iff_mem]; exact hn1
      simp only [getKey_eq, hcf, Bool.not_false]
      cases mW[k]? <;> rfl
  have hR1Eq : mR1 = mW_rest.union mC1 := by
    apply ext_getElem?
    intro k
    by_cases hk : D k
    · have h1m : k ∈ mF1 := (hDF1 k).mpr hk
      have h1r : k ∉ mR1 := not_mem_of_inter_empty hdF1 h1m
      have hnr : k ∉ mW_rest := fun hr => ((hmemRest k).mp hr).2 hk
      have hc1 : k ∉ mC1 := not_mem_of_inter_empty hd1 (hDsubW k hk)
      rw [getElem?_eq_none h1r, union_eq, getElem?_union,
        getElem?_eq_none hnr, getElem?_eq_none hc1]; rfl
    · have hn1 : k ∉ mF1 := fun h => hk ((hDF1 k).mp h)
      have hu1k := congrArg (fun m : Mem 64 => m[k]?) hu1
      rw [← huFW] at hu1k
      rw [union_eq, union_eq, union_eq, getElem?_union, getElem?_union, getElem?_union,
        getElem?_eq_none hn1, Option.or_none, Option.or_none] at hu1k
      rw [union_eq, getElem?_union]
      exact hu1k
  have hR2Eq : mR2 = mW_rest.union mC2 := by
    apply ext_getElem?
    intro k
    by_cases hk : D k
    · have h2m : k ∈ mF1 := (hDF2 k).mpr hk
      have h2r : k ∉ mR2 := not_mem_of_inter_empty hdF2 h2m
      have hnr : k ∉ mW_rest := fun hr => ((hmemRest k).mp hr).2 hk
      have hc2 : k ∉ mC2 := not_mem_of_inter_empty hd2 (hDsubW k hk)
      rw [getElem?_eq_none h2r, union_eq, getElem?_union,
        getElem?_eq_none hnr, getElem?_eq_none hc2]; rfl
    · have hn1 : k ∉ mF1 := fun h => hk ((hDF2 k).mp h)
      have hu2k := congrArg (fun m : Mem 64 => m[k]?) hu2
      rw [← huFW] at hu2k
      rw [union_eq, union_eq, union_eq, getElem?_union, getElem?_union, getElem?_union,
        getElem?_eq_none hn1, Option.or_none, Option.or_none] at hu2k
      rw [union_eq, getElem?_union]
      exact hu2k
  have hR1' : R1 (mW_rest.union mC1) := hR1Eq ▸ hR1
  have hR2' : R2 (mW_rest.union mC2) := hR2Eq ▸ hR2
  have hdisjF1R : mF1.inter mR = ∅ :=
    eq_empty_iff_forall_not_mem.mpr fun k hk => by
      rw [inter_eq, mem_inter_iff] at hk
      exact not_mem_of_inter_empty hdR (hDsubW k ((hDF1 k).mp hk.1)) hk.2
  have huAssoc : ∀ a b c : Mem 64, (a.union b).union c = a.union (b.union c) := fun a b c => by
    apply ext_getElem?; intro k
    simpa only [union_eq, getElem?_union] using (Option.or_assoc).symm
  refine ⟨mF1, mW_rest, huFW, hdisjFW, hDF1, hF1, hF2, hR1', hR2',
    sep_iff.mpr ⟨mF1, mW_rest.union mR, by rw [← huAssoc, huFW],
      inter_union_r_empty hdisjFW hdisjF1R, rfl, rfl⟩, ?_⟩
  intro mF' m' hDF' hm'
  obtain ⟨_, _, rfl, _, rfl, rfl⟩ := sep_iff.mp hm'
  have hF'D : ∀ {mX : Mem 64}, mW.inter mX = ∅ → mF'.inter mX = ∅ := fun hdx =>
    eq_empty_iff_forall_not_mem.mpr fun k hk => by
      rw [inter_eq, mem_inter_iff] at hk
      exact not_mem_of_inter_empty hdx (hDsubW k ((hDF' k).mp hk.1)) hk.2
  have hRestD : ∀ {mX : Mem 64}, mW.inter mX = ∅ → mW_rest.inter mX = ∅ := fun hdx =>
    eq_empty_iff_forall_not_mem.mpr fun k hk => by
      rw [inter_eq, mem_inter_iff] at hk
      exact not_mem_of_inter_empty hdx ((hmemRest k).mp hk.1).1 hk.2
  have hdisjF'Rest : mF'.inter mW_rest = ∅ :=
    eq_empty_iff_forall_not_mem.mpr fun k hk => by
      rw [inter_eq, mem_inter_iff] at hk
      exact ((hmemRest k).mp hk.2).2 ((hDF' k).mp hk.1)
  exact ⟨mF'.union mW_rest, (huAssoc mF' mW_rest mR).symm,
    inter_union_l_empty (hF'D hdR) (hRestD hdR),
    inter_union_l_empty (hF'D hd1) (hRestD hd1),
    inter_union_l_empty (hF'D hd2) (hRestD hd2),
    sep_iff.mpr ⟨mF', mW_rest.union mC1, (huAssoc mF' mW_rest mC1).symm,
      inter_union_r_empty hdisjF'Rest (hF'D hd1), rfl, hR1'⟩,
    sep_iff.mpr ⟨mF', mW_rest.union mC2, (huAssoc mF' mW_rest mC2).symm,
      inter_union_r_empty hdisjF'Rest (hF'D hd2), rfl, hR2'⟩⟩

/-! ### Exact-Domain, Uniqueness, & Byte-Copy Helpers -/

public theorem inByteIv_split {a : BitVec 64} {n1 n2 : Nat} {k : BitVec 64} :
    inByteIv a (n1 + n2) k ↔ inByteIv a n1 k ∨ inByteIv (a + BitVec.ofNat 64 n1) n2 k := by
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases h1 : j < n1
    · exact Or.inl ⟨j, h1, rfl⟩
    · refine Or.inr ⟨j - n1, by omega, ?_⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)]
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨j, by omega, rfl⟩
    · refine ⟨n1 + j, by omega, ?_⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]

public theorem cell64_dom {a v : BitVec 64} {m : Mem 64} (hm : cell64 a v m) :
    ∀ k, k ∈ m ↔ inByteIv a 8 k := fun k => by
  have heq : m = (Int.toBytes 8 v.toInt).At a := hm.symm
  rw [heq, mem_At_iff, Int.toBytes_length]
  exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, h⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, h⟩⟩

public theorem region_dom {a : BitVec 64} {n : Nat} {m : Mem 64} (hm : region a n m) :
    ∀ k, k ∈ m ↔ inByteIv a n k := fun k => by
  obtain ⟨bs, hlen, rfl⟩ := hm
  rw [mem_At_iff, hlen]
  exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, h⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, h⟩⟩

public theorem sep_dom {P Q : Mem 64 → Prop} {DP DQ : BitVec 64 → Prop} {m : Mem 64}
    (hP : ∀ m1, P m1 → ∀ k, k ∈ m1 ↔ DP k) (hQ : ∀ m2, Q m2 → ∀ k, k ∈ m2 ↔ DQ k)
    (hm : (P ⋆ Q) m) : ∀ k, k ∈ m ↔ DP k ∨ DQ k := fun k => by
  obtain ⟨m1, m2, rfl, _, hp, hq⟩ := sep_iff.mp hm
  rw [union_eq, mem_union_iff, hP m1 hp k, hQ m2 hq k]

public theorem array64_dom :
    ∀ {a : BitVec 64} {xs : List (BitVec 64)} {m : Mem 64},
      array64 a xs m → ∀ k, k ∈ m ↔ inByteIv a (8 * xs.length) k
  | _, [], m, hm, k => by
    have h0 : m = ∅ := emp_iff.mp hm; subst h0
    simp only [List.length_nil, Nat.mul_zero, inByteIv]
    exact ⟨fun h => False.elim (not_mem_empty h), fun ⟨_, hj, _⟩ => by omega⟩
  | a, v :: xs, m, hm, k => by
    rw [array64_cons] at hm
    have h := sep_dom (fun _ h1 => cell64_dom h1) (fun _ h2 => array64_dom h2) hm k
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, inByteIv_split]
    exact h

public theorem optCell64_dom {a w : BitVec 64} {m : Mem 64} (hm : optCell64 a w m) :
    ∀ k, k ∈ m ↔ (a ≠ 0#64 ∧ inByteIv a 8 k) := fun k => by
  unfold optCell64 at hm
  by_cases h0 : a = 0#64
  · simp only [h0, ↓reduceIte] at hm
    have he : m = ∅ := emp_iff.mp hm; subst he
    exact ⟨fun h => False.elim (not_mem_empty h), fun ⟨hn, _⟩ => absurd h0 hn⟩
  · simp only [h0, ↓reduceIte] at hm
    rw [cell64_dom hm k]; exact ⟨fun h => ⟨h0, h⟩, fun h => h.2⟩

public theorem magSlot_dom {p : BitVec 64} {m : Mem 64} (hm : MagSlot p m) :
    ∀ k, k ∈ m ↔ inByteIv p 16 k := fun k => by
  obtain ⟨w0, w1, h⟩ := hm
  rw [show (16 : Nat) = 8 + 8 by decide, inByteIv_split]
  exact sep_dom (fun _ => cell64_dom) (fun _ => cell64_dom) h k

public theorem magAt_dom {p : BitVec 64} {v : Option Rat} {m : Mem 64} (hm : MagAt p v m) :
    ∀ k, k ∈ m ↔ inByteIv p 16 k :=
  magSlot_dom (magAt_to_slot hm)

public theorem arfSlot_dom {p : BitVec 64} {m : Mem 64} (hm : ArfSlot p m) :
    ∀ k, k ∈ m ↔ inByteIv p 24 k :=
  region_dom (arfSlot_to_region24 hm)

public theorem arfAt_dom {st : PoolState} {p : BitVec 64} {v : ArfVal} {m : Mem 64}
    (hm : ArfAt st p v m) : ∀ k, k ∈ m ↔ inByteIv p 24 k :=
  arfSlot_dom (arfAt_to_slot hm)

public theorem arbSlot_dom {p : BitVec 64} {m : Mem 64} (hm : ArbSlot p m) :
    ∀ k, k ∈ m ↔ inByteIv p 40 k :=
  region_dom (arbSlot_to_region40 hm)

public theorem arbAt_dom {st : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (hm : ArbAt st p v m) : ∀ k, k ∈ m ↔ inByteIv p 40 k :=
  arbSlot_dom (arbAt_to_slot hm)

public theorem acbSlot_dom {p : BitVec 64} {m : Mem 64} (hm : AcbSlot p m) :
    ∀ k, k ∈ m ↔ inByteIv p 80 k :=
  region_dom (acbSlot_to_region80 hm)

public theorem acbAt_dom {st : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (hm : AcbAt st p v m) : ∀ k, k ∈ m ↔ inByteIv p 80 k :=
  acbSlot_dom (acbAt_to_slot hm)

public theorem bigRatSlot_dom {p : BitVec 64} {m : Mem 64} (hm : BigRat.Slot p m) :
    ∀ k, k ∈ m ↔ inByteIv p 16 k := fun k => by
  obtain ⟨w0, w1, h⟩ := hm
  rw [show (16 : Nat) = 8 + 8 by decide, inByteIv_split]
  exact sep_dom (fun _ => cell64_dom) (fun _ => cell64_dom) h k

public theorem bigRatAtRat_dom {st : PoolState} {p : BitVec 64} {q : Rat} {m : Mem 64}
    (hm : BigRat.AtRat st p q m) : ∀ k, k ∈ m ↔ inByteIv p 16 k := by
  obtain ⟨hn, hd, hc, _, _⟩ := hm
  exact bigRatSlot_dom ⟨hn, hd, hc⟩

@[expose] public def biPoolDom (pool : BitVec 64) (lPtr sPtr : BitVec 64) (lLen sLen : Nat)
    (k : BitVec 64) : Prop :=
  inByteIv pool 40 k ∨ inByteIv lPtr (8 * lLen) k ∨ inByteIv sPtr (8 * sLen) k

public theorem biPoolAt_dom {pool : BitVec 64} {st : PoolState} {m : Mem 64}
    (hm : BiPool.At pool st m) :
    ∀ k, k ∈ m ↔ biPoolDom pool st.limbsPtr st.scratchPtr st.limbs.length st.scratch.length k := by
  unfold BiPool.At BiPool.LimbsAt at hm
  have h40 : ∀ k, inByteIv pool 40 k ↔
      inByteIv pool 8 k ∨ inByteIv (pool + 8#64) 8 k ∨ inByteIv (pool + 16#64) 8 k ∨
      inByteIv (pool + 24#64) 8 k ∨ inByteIv (pool + 32#64) 8 k := fun k => by
    rw [show (40 : Nat) = 8 + (8 + (8 + (8 + 8))) by decide]
    simp only [inByteIv_split, BitVec.add_assoc]; rfl
  intro k
  have h1 := sep_dom
    (fun _ h => sep_dom
      (fun _ h => sep_dom
        (fun _ h => sep_dom
          (fun _ h => sep_dom (fun _ => cell64_dom) (fun _ => cell64_dom) h)
          (fun _ => cell64_dom) h)
        (fun _ => cell64_dom) h)
      (fun _ => array64_dom) h)
    (fun _ h => sep_dom (fun _ => cell64_dom) (fun _ => array64_dom) h)
    (fperm% hm :
      (((((cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len)) ⋆
          cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length)) ⋆
         cell64 (pool + 24#64) st.scratchPtr) ⋆
        array64 st.limbsPtr st.limbs) ⋆
       (cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
        array64 st.scratchPtr st.scratch)) m) k
  unfold biPoolDom; rw [h40 k]; grind

@[expose] public def arbCtxDom (ctx pool scr lPtr sPtr : BitVec 64) (cap lLen sLen : Nat)
    (k : BitVec 64) : Prop :=
  inByteIv ctx 24 k ∨ biPoolDom pool lPtr sPtr lLen sLen k ∨ inByteIv scr cap k

public theorem acbCtxPtrs_dom {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    {m : Mem 64} (hm : AcbCtxPtrs ctx pool st scr cap m) :
    ∀ k, k ∈ m ↔
      arbCtxDom ctx pool scr st.limbsPtr st.scratchPtr cap st.limbs.length st.scratch.length k := by
  have h24 : ∀ k, inByteIv ctx 24 k ↔
      inByteIv ctx 8 k ∨ inByteIv (ctx + 8#64) 8 k ∨ inByteIv (ctx + 16#64) 8 k := fun k => by
    rw [show (24 : Nat) = 8 + (8 + 8) by decide]
    simp only [inByteIv_split, BitVec.add_assoc]; rfl
  intro k
  unfold AcbCtxPtrs at hm
  have h1 := sep_dom
    (fun _ h => sep_dom (fun _ h => sep_dom (fun _ => cell64_dom) (fun _ => cell64_dom) h)
      (fun _ => cell64_dom) h)
    (fun _ h => sep_dom (fun _ => biPoolAt_dom) (fun _ => region_dom) h)
    (fperm% hm :
      (((cell64 ctx pool ⋆ cell64 (ctx + 8#64) scr) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 cap)) ⋆
       (BiPool.At pool st ⋆ region scr cap)) m) k
  unfold arbCtxDom; rw [h24 k]; grind

public theorem arbCtxPtrs_dom {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    {m : Mem 64} (hm : ArbCtxPtrs ctx pool st scr cap m) :
    ∀ k, k ∈ m ↔
      arbCtxDom ctx pool scr st.limbsPtr st.scratchPtr cap st.limbs.length st.scratch.length k :=
  acbCtxPtrs_dom hm.2.2.2

/-! ### Uniqueness Lemmas Across Two Disjoint-RO Heaps -/

public theorem cell64_eq_both {mW mC1 mC2 : Mem 64} {a v1 v2 : BitVec 64}
    {R1 R2 : Mem 64 → Prop} (hd1 : mW.inter mC1 = ∅) (hd2 : mW.inter mC2 = ∅)
    (h12 : mC1.inter mC2 = ∅)
    (h1 : (cell64 a v1 ⋆ R1) (mW.union mC1)) (h2 : (cell64 a v2 ⋆ R2) (mW.union mC2)) :
    v1 = v2 :=
  (loadVal_of_two_disjoint_ro hd1 hd2 h12 (loadVal_cell64 h1) (loadVal_cell64 h2)).2

private theorem array64_eq_both {mW mC1 mC2 : Mem 64} {a : BitVec 64}
    {xs1 xs2 : List (BitVec 64)} {R1 R2 : Mem 64 → Prop}
    (hd1 : mW.inter mC1 = ∅) (hd2 : mW.inter mC2 = ∅) (h12 : mC1.inter mC2 = ∅)
    (hlen : xs1.length = xs2.length)
    (h1 : (array64 a xs1 ⋆ R1) (mW.union mC1)) (h2 : (array64 a xs2 ⋆ R2) (mW.union mC2)) :
    xs1 = xs2 := by
  apply List.ext_getElem hlen
  intro i hi1 hi2
  exact (loadVal_of_two_disjoint_ro hd1 hd2 h12
    (loadVal_array64 hi1 h1) (loadVal_array64 hi2 h2)).2

private theorem bv64_ofNat_inj_lt58 {a b : Nat} (ha : a < 2 ^ 58) (hb : b < 2 ^ 58)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have ht := congrArg BitVec.toNat h
  have h58 : (2 ^ 58 : Nat) < 2 ^ 64 := by
    have h0 : (64 : Nat) = 6 + 58 := by decide
    have h2 : (2 : Nat) ^ 6 = 64 := by decide
    have h64 : (2 ^ 64 : Nat) = 64 * 2 ^ 58 :=
      calc (2 ^ 64 : Nat) = 2 ^ (6 + 58) := congrArg (2 ^ ·) h0
        _ = 2 ^ 6 * 2 ^ 58 := Nat.pow_add 2 6 58
        _ = 64 * 2 ^ 58 := congrArg (· * 2 ^ 58) h2
    have hpos : 0 < 2 ^ 58 := Nat.pow_pos (by decide)
    omega
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at ht
  exact ht

public theorem biPoolAt_eq_both {mW mC1 mC2 : Mem 64} {pool : BitVec 64}
    {st1 st2 : PoolState} {R1 R2 : Mem 64 → Prop}
    (hd1 : mW.inter mC1 = ∅) (hd2 : mW.inter mC2 = ∅) (h12 : mC1.inter mC2 = ∅)
    (hwf1 : st1.Wf) (hwf2 : st2.Wf)
    (h1 : (BiPool.At pool st1 ⋆ R1) (mW.union mC1))
    (h2 : (BiPool.At pool st2 ⋆ R2) (mW.union mC2)) : st1 = st2 := by
  unfold BiPool.At BiPool.LimbsAt at h1 h2
  have hlp : st1.limbsPtr = st2.limbsPtr :=
    cell64_eq_both hd1 hd2 h12 (a := pool) (fperm% h1) (fperm% h2)
  have hlen : st1.len = st2.len :=
    bv64_ofNat_inj_lt58 (by have := hwf1.1; have := hwf1.2.1; omega)
      (by have := hwf2.1; have := hwf2.2.1; omega)
      (cell64_eq_both hd1 hd2 h12 (a := pool + 8#64)
        (fperm% h1) (fperm% h2))
  have hll : st1.limbs.length = st2.limbs.length :=
    bv64_ofNat_inj_lt58 hwf1.2.1 hwf2.2.1
      (cell64_eq_both hd1 hd2 h12 (a := pool + 16#64)
        (fperm% h1) (fperm% h2))
  have hsp : st1.scratchPtr = st2.scratchPtr :=
    cell64_eq_both hd1 hd2 h12 (a := pool + 24#64)
      (fperm% h1) (fperm% h2)
  have hsl : st1.scratch.length = st2.scratch.length :=
    bv64_ofNat_inj_lt58 hwf1.2.2 hwf2.2.2
      (cell64_eq_both hd1 hd2 h12 (a := pool + 32#64)
        (fperm% h1) (fperm% h2))
  have hl : st1.limbs = st2.limbs :=
    array64_eq_both hd1 hd2 h12 hll (fperm% h1) (by rw [hlp]; fperm h2)
  have hs : st1.scratch = st2.scratch :=
    array64_eq_both hd1 hd2 h12 hsl (fperm% h1) (by rw [hsp]; fperm h2)
  cases st1; cases st2; simp only at hlp hlen hsp hl hs; subst hlp hlen hsp hl hs; rfl

public theorem acbCtxPtrs_eq_both {mW mC1 mC2 : Mem 64}
    {ctx pool1 pool2 scr1 scr2 : BitVec 64} {st1 st2 : PoolState} {cap1 cap2 : Nat}
    {R1 R2 : Mem 64 → Prop}
    (hd1 : mW.inter mC1 = ∅) (hd2 : mW.inter mC2 = ∅) (h12 : mC1.inter mC2 = ∅)
    (hwf1 : st1.Wf) (hwf2 : st2.Wf) (hc1 : cap1 < 2 ^ 58) (hc2 : cap2 < 2 ^ 58)
    (h1 : (AcbCtxPtrs ctx pool1 st1 scr1 cap1 ⋆ R1) (mW.union mC1))
    (h2 : (AcbCtxPtrs ctx pool2 st2 scr2 cap2 ⋆ R2) (mW.union mC2)) :
    pool1 = pool2 ∧ scr1 = scr2 ∧ cap1 = cap2 ∧ st1 = st2 := by
  unfold AcbCtxPtrs at h1 h2
  have hp : pool1 = pool2 :=
    cell64_eq_both hd1 hd2 h12 (a := ctx) (fperm% h1) (fperm% h2)
  have hs : scr1 = scr2 :=
    cell64_eq_both hd1 hd2 h12 (a := ctx + 8#64) (fperm% h1) (fperm% h2)
  have hc : cap1 = cap2 :=
    bv64_ofNat_inj_lt58 hc1 hc2
      (cell64_eq_both hd1 hd2 h12 (a := ctx + 16#64)
        (fperm% h1) (fperm% h2))
  subst hp
  have hst : st1 = st2 :=
    biPoolAt_eq_both hd1 hd2 h12 hwf1 hwf2 (fperm% h1) (fperm% h2)
  exact ⟨rfl, hs, hc, hst⟩

public theorem arbCtxPtrs_eq_both {mW mC1 mC2 : Mem 64}
    {ctx pool1 pool2 scr1 scr2 : BitVec 64} {st1 st2 : PoolState} {cap1 cap2 : Nat}
    {R1 R2 : Mem 64 → Prop}
    (hd1 : mW.inter mC1 = ∅) (hd2 : mW.inter mC2 = ∅) (h12 : mC1.inter mC2 = ∅)
    (hwf1 : st1.Wf) (hwf2 : st2.Wf)
    (h1 : (ArbCtxPtrs ctx pool1 st1 scr1 cap1 ⋆ R1) (mW.union mC1))
    (h2 : (ArbCtxPtrs ctx pool2 st2 scr2 cap2 ⋆ R2) (mW.union mC2)) :
    pool1 = pool2 ∧ scr1 = scr2 ∧ cap1 = cap2 ∧ st1 = st2 := by
  obtain ⟨m1a, m1b, hu1, hd1', ⟨hc1, _, _, hm1⟩, hr1⟩ := sep_iff.mp h1
  obtain ⟨m2a, m2b, hu2, hd2', ⟨hc2, _, _, hm2⟩, hr2⟩ := sep_iff.mp h2
  exact acbCtxPtrs_eq_both hd1 hd2 h12 hwf1 hwf2 hc1 hc2
    (sep_iff.mpr ⟨m1a, m1b, hu1, hd1', hm1, hr1⟩) (sep_iff.mpr ⟨m2a, m2b, hu2, hd2', hm2, hr2⟩)

private theorem bigInt_denotes_unique {st : PoolState} {h : BitVec 64} {z1 z2 : Int}
    (h1 : BigInt.Denotes st h z1) (h2 : BigInt.Denotes st h z2) : z1 = z2 :=
  BigInt.Denotes.eq_unique h1 h2

public theorem arfWord_wf_unique {st : PoolState} {m e s : BitVec 64} {v1 v2 : ArfVal}
    (h1 : ArfWord.Wf st m e s v1) (h2 : ArfWord.Wf st m e s v2) : v1 = v2 := by
  cases v1 with
  | finite q1 =>
    cases v2 with
    | finite q2 =>
      obtain ⟨_, z1, hd1, _, _, _, rfl⟩ := h1
      obtain ⟨_, z2, hd2, _, _, _, rfl⟩ := h2
      rw [bigInt_denotes_unique hd1 hd2]
    | posInf => exact absurd (h1.1.symm.trans h2.1) (by decide)
    | negInf => exact absurd (h1.1.symm.trans h2.1) (by decide)
    | nan => exact absurd (h1.1.symm.trans h2.1) (by decide)
  | posInf =>
    cases v2 with
    | posInf => rfl
    | finite _ => exact absurd (h1.1.symm.trans h2.1) (by decide)
    | negInf => exact absurd (h1.1.symm.trans h2.1) (by decide)
    | nan => exact absurd (h1.1.symm.trans h2.1) (by decide)
  | negInf =>
    cases v2 with
    | negInf => rfl
    | finite _ => exact absurd (h1.1.symm.trans h2.1) (by decide)
    | posInf => exact absurd (h1.1.symm.trans h2.1) (by decide)
    | nan => exact absurd (h1.1.symm.trans h2.1) (by decide)
  | nan =>
    cases v2 with
    | nan => rfl
    | finite _ => exact absurd (h1.1.symm.trans h2.1) (by decide)
    | posInf => exact absurd (h1.1.symm.trans h2.1) (by decide)
    | negInf => exact absurd (h1.1.symm.trans h2.1) (by decide)

public theorem magAt_val_unique {p : BitVec 64} {v1 v2 : Option Rat} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (h1 : (MagAt p v1 ⋆ R1) m) (h2 : (MagAt p v2 ⋆ R2) m) : v1 = v2 := by
  obtain ⟨m1, e1, _, rfl, l10, l11, _⟩ := magAt_load_pair_ops h1
  obtain ⟨m2, e2, _, rfl, l20, l21, _⟩ := magAt_load_pair_ops h2
  have hm := Option.some.inj (l10.symm.trans l20)
  have he := Option.some.inj (l11.symm.trans l21)
  subst hm; subst he; rfl

public theorem arfReads_unique {st : PoolState} {p : BitVec 64} {v1 v2 : ArfVal} {m : Mem 64}
    (h1 : ArfReads st m p v1) (h2 : ArfReads st m p v2) : v1 = v2 := by
  obtain ⟨m1, e1, s1, w1, l10, l11, l12⟩ := h1
  obtain ⟨m2, e2, s2, w2, l20, l21, l22⟩ := h2
  have hm := Option.some.inj (l10.symm.trans l20)
  have he := Option.some.inj (l11.symm.trans l21)
  have hs := Option.some.inj (l12.symm.trans l22)
  subst hm; subst he; subst hs
  exact arfWord_wf_unique w1 w2

public theorem arbReads_unique {st : PoolState} {p : BitVec 64} {v1 v2 : ArbVal} {m : Mem 64}
    (h1 : ArbReads st m p v1) (h2 : ArbReads st m p v2) : v1 = v2 := by
  obtain ⟨mv1, rv1, hr1, hf1, ⟨Rm1, hm1⟩⟩ := h1
  obtain ⟨mv2, rv2, hr2, hf2, ⟨Rm2, hm2⟩⟩ := h2
  have hmv : mv1 = mv2 := arfReads_unique hf1 hf2
  have hrv : rv1 = rv2 := magAt_val_unique hm1 hm2
  subst hmv; subst hrv
  cases v1 with
  | ball b1 =>
    cases v2 with
    | ball b2 =>
      obtain ⟨h1m, h1r⟩ := hr1; obtain ⟨h2m, h2r⟩ := hr2
      have hm := ArfVal.finite.inj (h1m.symm.trans h2m)
      have hr := Option.some.inj (h1r.symm.trans h2r)
      cases b1; cases b2; dsimp only at hm hr; subst hm; subst hr; rfl
    | indet =>
      rcases hr2 with hnf | hrn
      · exact False.elim (hnf b1.mid hr1.1)
      · exact nomatch (hr1.2.symm.trans hrn)
  | indet =>
    cases v2 with
    | indet => rfl
    | ball b2 =>
      rcases hr1 with hnf | hrn
      · exact False.elim (hnf b2.mid hr2.1)
      · exact nomatch (hr2.2.symm.trans hrn)

public theorem arbReads_of_arbAt_self {st : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (hm : ArbAt st p v m) : ArbReads st m p v := by
  have hme : (ArbAt st p v ⋆ emp) m := by rwa [sep_emp]
  obtain ⟨mv, rv, hr, hu⟩ := arbAt_unpack hme
  obtain ⟨man, exp, sp, hwf, hc⟩ := arfAt_unpack (fperm% hu : (ArfAt st p mv ⋆ _) m)
  have hrf : ArfReads st m p mv :=
    ⟨man, exp, sp, hwf, loadVal_cell64 (fperm% hc),
      loadVal_cell64 (fperm% hc), loadVal_cell64 (fperm% hc)⟩
  have hrm : MagReads m (p + 24#64) rv := ⟨ArfAt st p mv ⋆ emp, fperm% hu⟩
  cases v with
  | ball _ => exact ⟨mv, rv, hr, hrf, hrm⟩
  | indet => exact ⟨mv, rv, hr, hrf, hrm⟩

public theorem arbAt_eq_both {mW mC1 mC2 : Mem 64} {st : PoolState} {p : BitVec 64}
    {v1 v2 : ArbVal} {R1 R2 : Mem 64 → Prop}
    (hd1 : mW.inter mC1 = ∅) (hd2 : mW.inter mC2 = ∅) (h12 : mC1.inter mC2 = ∅)
    (h1 : (ArbAt st p v1 ⋆ R1) (mW.union mC1)) (h2 : (ArbAt st p v2 ⋆ R2) (mW.union mC2)) :
    v1 = v2 := by
  obtain ⟨mF, _, _, _, _, hF1, hF2, _, _, _, _⟩ :=
    roLift_sep_split (mR := ∅) (eq_empty_iff_forall_not_mem.mpr fun _ h => by
      rw [inter_eq, mem_inter_iff] at h; exact not_mem_empty h.2)
      hd1 hd2 h12 (fun _ => arbAt_dom) (fun _ => arbAt_dom) h1 h2
  exact arbReads_unique (arbReads_of_arbAt_self hF1) (arbReads_of_arbAt_self hF2)

public theorem arfAt_eq_both {mW mC1 mC2 : Mem 64} {st : PoolState} {p : BitVec 64}
    {v1 v2 : ArfVal} {R1 R2 : Mem 64 → Prop}
    (hd1 : mW.inter mC1 = ∅) (hd2 : mW.inter mC2 = ∅) (h12 : mC1.inter mC2 = ∅)
    (h1 : (ArfAt st p v1 ⋆ R1) (mW.union mC1)) (h2 : (ArfAt st p v2 ⋆ R2) (mW.union mC2)) :
    v1 = v2 := by
  obtain ⟨m1, e1, s1, w1, hc1⟩ := arfAt_unpack h1
  obtain ⟨m2, e2, s2, w2, hc2⟩ := arfAt_unpack h2
  have hm := cell64_eq_both hd1 hd2 h12 (a := p) (fperm% hc1) (fperm% hc2)
  have he := cell64_eq_both hd1 hd2 h12 (a := p + 8#64)
    (fperm% hc1) (fperm% hc2)
  have hs := cell64_eq_both hd1 hd2 h12 (a := p + 16#64)
    (fperm% hc1) (fperm% hc2)
  subst hm; subst he; subst hs
  exact arfWord_wf_unique w1 w2

public theorem acbAt_eq_both {mW mC1 mC2 : Mem 64} {st : PoolState} {p : BitVec 64}
    {v1 v2 : AcbVal} {R1 R2 : Mem 64 → Prop}
    (hd1 : mW.inter mC1 = ∅) (hd2 : mW.inter mC2 = ∅) (h12 : mC1.inter mC2 = ∅)
    (h1 : (AcbAt st p v1 ⋆ R1) (mW.union mC1)) (h2 : (AcbAt st p v2 ⋆ R2) (mW.union mC2)) :
    v1 = v2 := by
  have hu1 := acbAt_unpack h1; have hu2 := acbAt_unpack h2
  exact Prod.ext
    (arbAt_eq_both hd1 hd2 h12 (fperm% hu1) (fperm% hu2))
    (arbAt_eq_both hd1 hd2 h12 (fperm% hu1) (fperm% hu2))

/-! ## 3. Free-Block & Disjointness Builders (`free_blocks_of_cover`, `caArbCtx_free_blocks`) -/

public section

theorem pow64_eq_256_mul_pow56_pub : (2 ^ 64 : Nat) = 256 * 2 ^ 56 :=
  pow64_eq_256_mul_pow56

theorem free_blocks_of_cover {mW : Mem 64} {ivs : List (BitVec 64 × Nat)}
    (hcov : ∀ k ∈ mW, ∃ iv ∈ ivs, inByteIv iv.1 iv.2 k)
    (hlen : ∀ iv ∈ ivs, iv.2 ≤ 2 ^ 63)
    (hsum : (ivs.map (fun iv => iv.2 / 256 + 3)).sum < 2 ^ 55) :
    ∃ p1 p2 : BitVec 64,
      (∀ r < 256, p1 + BitVec.ofNat 64 r ∉ mW) ∧
      (∀ r < 256, p2 + BitVec.ofNat 64 r ∉ mW) ∧
      (∀ r1 < 256, ∀ r2 < 256, p1 + BitVec.ofNat 64 r1 ≠ p2 + BitVec.ofNat 64 r2) := by
  obtain ⟨b1, b2, _, hb1Hi, _, hb2Hi, hne, hav1, hav2⟩ := find_two_free_blocks hlen hsum
  refine ⟨BitVec.ofNat 64 (256 * b1), BitVec.ofNat 64 (256 * b2), ?_, ?_, ?_⟩
  · intro r hr hm
    rw [← BitVec.ofNat_add] at hm
    obtain ⟨iv, hiv, hin⟩ := hcov _ hm
    exact hav1 r hr iv hiv hin
  · intro r hr hm
    rw [← BitVec.ofNat_add] at hm
    obtain ⟨iv, hiv, hin⟩ := hcov _ hm
    exact hav2 r hr iv hiv hin
  · intro r1 hr1 r2 hr2 heq
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add] at heq
    have ht := congrArg BitVec.toNat heq
    have h64 := pow64_eq_256_mul_pow56
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at ht
    rw [h64] at ht
    have hlt1 : 256 * b1 + r1 < 256 * 2 ^ 56 := by omega
    have hlt2 : 256 * b2 + r2 < 256 * 2 ^ 56 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at ht
    exact hne (by omega)

theorem caArbCtx_free_blocks {ctx pool scr : BitVec 64} {cap : Nat} {st : PoolState}
    {mW : Mem 64} {extraIvs : List (BitVec 64 × Nat)}
    (hwf : st.Wf) (hcap : cap < 2 ^ 58)
    (hcov : ∀ k ∈ mW,
      arbCtxDom ctx pool scr st.limbsPtr st.scratchPtr cap st.limbs.length st.scratch.length k ∨
      ∃ iv ∈ extraIvs, inByteIv iv.1 iv.2 k)
    (hexLen : ∀ iv ∈ extraIvs, iv.2 ≤ 2 ^ 58)
    (hexSum : (extraIvs.map (fun iv => iv.2 / 256 + 3)).sum < 2 ^ 50) :
    ∃ p1 p2 : BitVec 64,
      (∀ r < 256, p1 + BitVec.ofNat 64 r ∉ mW) ∧
      (∀ r < 256, p2 + BitVec.ofNat 64 r ∉ mW) ∧
      (∀ r1 < 256, ∀ r2 < 256, p1 + BitVec.ofNat 64 r1 ≠ p2 + BitVec.ofNat 64 r2) := by
  let ivs : List (BitVec 64 × Nat) :=
    (ctx, 24) :: (pool, 40) :: (st.limbsPtr, 8 * st.limbs.length) ::
    (st.scratchPtr, 8 * st.scratch.length) :: (scr, cap) :: extraIvs
  have h58_63 : (2 ^ 58 : Nat) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by decide)
  have h61_63 : 8 * (2 ^ 58 : Nat) ≤ 2 ^ 63 := by
    have h0 : (63 : Nat) = 5 + 58 := by decide
    have h2 : (2 : Nat) ^ 5 = 32 := by decide
    have h63 : (2 ^ 63 : Nat) = 32 * 2 ^ 58 :=
      calc (2 ^ 63 : Nat) = 2 ^ (5 + 58) := congrArg (2 ^ ·) h0
        _ = 2 ^ 5 * 2 ^ 58 := Nat.pow_add 2 5 58
        _ = 32 * 2 ^ 58 := congrArg (· * 2 ^ 58) h2
    omega
  have h55 : (2 ^ 55 : Nat) = 32 * 2 ^ 50 := by
    have h0 : (55 : Nat) = 5 + 50 := by decide
    have h2 : (2 : Nat) ^ 5 = 32 := by decide
    calc (2 ^ 55 : Nat) = 2 ^ (5 + 50) := congrArg (2 ^ ·) h0
      _ = 2 ^ 5 * 2 ^ 50 := Nat.pow_add 2 5 50
      _ = 32 * 2 ^ 50 := congrArg (· * 2 ^ 50) h2
  have h58_50 : (2 ^ 58 : Nat) = 256 * 2 ^ 50 := by
    have h0 : (58 : Nat) = 8 + 50 := by decide
    have h2 : (2 : Nat) ^ 8 = 256 := by decide
    calc (2 ^ 58 : Nat) = 2 ^ (8 + 50) := congrArg (2 ^ ·) h0
      _ = 2 ^ 8 * 2 ^ 50 := Nat.pow_add 2 8 50
      _ = 256 * 2 ^ 50 := congrArg (· * 2 ^ 50) h2
  have hp50 : 100 ≤ 2 ^ 50 := by
    have h1 : (2 ^ 7 : Nat) ≤ 2 ^ 50 := Nat.pow_le_pow_right (by decide) (by decide)
    have h2 : (2 ^ 7 : Nat) = 128 := by decide
    omega
  refine free_blocks_of_cover (ivs := ivs) ?_ ?_ ?_
  · intro k hk
    rcases hcov k hk with (h1 | (h2 | h3 | h4) | h5) | ⟨iv, hiv, hin⟩
    · exact ⟨(ctx, 24), by simp [ivs], h1⟩
    · exact ⟨(pool, 40), by simp [ivs], h2⟩
    · exact ⟨(st.limbsPtr, 8 * st.limbs.length), by simp [ivs], h3⟩
    · exact ⟨(st.scratchPtr, 8 * st.scratch.length), by simp [ivs], h4⟩
    · exact ⟨(scr, cap), by simp [ivs], h5⟩
    · exact ⟨iv, by simp [ivs, hiv], hin⟩
  · intro iv hiv
    simp only [ivs, List.mem_cons] at hiv
    have hl := hwf.2.1; have hs := hwf.2.2
    rcases hiv with rfl | rfl | rfl | rfl | rfl | hex
    · have : (24 : Nat) ≤ 2 ^ 58 := by omega
      omega
    · have : (40 : Nat) ≤ 2 ^ 58 := by omega
      omega
    · omega
    · omega
    · omega
    · have := hexLen iv hex; omega
  · simp only [ivs, List.map_cons, List.sum_cons]
    have hl := hwf.2.1; have hs := hwf.2.2
    have hdivL : 8 * st.limbs.length / 256 ≤ 8 * 2 ^ 50 := by
      have : 8 * st.limbs.length < 256 * (8 * 2 ^ 50) := by omega
      exact Nat.le_of_lt (Nat.div_lt_of_lt_mul this)
    have hdivS : 8 * st.scratch.length / 256 ≤ 8 * 2 ^ 50 := by
      have : 8 * st.scratch.length < 256 * (8 * 2 ^ 50) := by omega
      exact Nat.le_of_lt (Nat.div_lt_of_lt_mul this)
    have hdivC : cap / 256 ≤ 2 ^ 50 := by
      have : cap < 256 * 2 ^ 50 := by omega
      exact Nat.le_of_lt (Nat.div_lt_of_lt_mul this)
    omega

theorem disjoint_of_inByteIv_not_mem {m1 m2 : Mem 64} {p : BitVec 64} {sz : Nat}
    (hdom : ∀ k, k ∈ m2 ↔ inByteIv p sz k)
    (hnot : ∀ j < sz, p + BitVec.ofNat 64 j ∉ m1) : m1.inter m2 = ∅ :=
  eq_empty_iff_forall_not_mem.mpr fun k hk => by
    rw [inter_eq, mem_inter_iff, hdom k] at hk
    obtain ⟨j, hj, rfl⟩ := hk.2
    exact hnot j hj hk.1

#assert_std3 wp_roLiftMask_of_checked
#assert_std3 find_two_free_blocks
#assert_std3 exact_dom_cancel
#assert_std3 roLift_sep_split
#assert_std3 free_blocks_of_cover
#assert_std3 caArbCtx_free_blocks

end

end LeanQbe.T.Examples.Flint.Proofs
