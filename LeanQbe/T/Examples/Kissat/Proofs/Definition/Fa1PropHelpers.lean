/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_propagate
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb

/-!
# Helpers for `kissat_def_kitten_propagate` (`Proofs.Definition.Fa1PropHelpers`)

Provides:
1. Frame-parameterized specs `defKittenAddTicksSpecWith`, `fa1KittenAssignSpecWith`, and
   `fa1KittenPropagateSpecWith` over
   `Fa1Frame := BitVec 64 → FullHdr → Nat → (Mem 64 → Prop) → Prop`.
2. `FidPropKeep` footprint invariant, `PropWatchSem` semantic watch-cursor invariant,
   `D7d` clause-3-perm / watch-move soundness lemmas, and callee wrappers.
3. Long-clause watch replacement helper `fidPropReplExpr` & `fidProp_repl_wp` (`D7d`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. Frame-Parameterized Specs -/

/-- Abstract heap-frame predicate for `DFa1` legacy shim adaptation. -/
public abbrev Fa1Frame := BitVec 64 → FullHdr → Nat → (Mem 64 → Prop) → Prop

/-- Frame-parameterized contract for `kissat_def_kitten_add_ticks`. -/
@[expose] public def defKittenAddTicksSpecWith (Fr : Fa1Frame) : Spec [i64, i64] [] :=
  fun (hp, _delta, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      fidK6MinLen ≤ scr.length ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (tk' : BitVec 32) (m' : Mem 64),
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf (scr.set fkhTicks tk') ⋆ R) m' →
        Q () m'

/-- Frame-parameterized contract for `kissat_def_kitten_assign`. -/
@[expose] public def fa1KittenAssignSpecWith (Fr : Fa1Frame) : Spec [i64, i32, i32] [] :=
  fun (hp, lit, rsn_cid, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      FidK6BufOk scr ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        FidK6BufOk scr' →
        DefK6AssignFrame scr scr' →
        (DefK6AssignPre scr lit rsn_cid →
          DefK6Inv scr' ∧
          ∀ l < 2 * (scr[fkhNv]?.getD 0#32).toNat,
            scr[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]?.getD 0#32 ≠ 0#32 →
            scr'[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]? =
              scr[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]?) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

/-- Frame-parameterized contract for `kissat_def_kitten_propagate`. -/
@[expose] public def fa1KittenPropagateSpecWith (Fr : Fa1Frame) : Spec [i64] [i32] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (r : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        FidK6BufOk scr' → scr'.length = scr.length →
        (∀ i < 4193, scr'[i]? = scr[i]?) →
        scr'[fkhOrigNc]? = scr[fkhOrigNc]? →
        scr'[fkhLvl]? = scr[fkhLvl]? →
        (∀ i, 4199 ≤ i → i < 4204 → scr'[i]? = scr[i]?) →
        scr'[fkhTickLim]? = scr[fkhTickLim]? →
        scr'[fkhAcap]? = scr[fkhAcap]? →
        (∀ i, 4208 ≤ i → i < 4211 → scr'[i]? = scr[i]?) →
        (∀ i, 4212 ≤ i → i < 4224 → scr'[i]? = scr[i]?) →
        (scr[fkhNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat →
        (∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
          scr'[4224 + 37 * mv + cid]? = scr[4224 + 37 * mv + cid]?) →
        DefK6PropPost scr r scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (r, ()) m'

public theorem defKittenPropagateSpec_le_with :
    defKittenPropagateSpec.Le (fa1KittenPropagateSpecWith (fun _ _ _ _ => True)) :=
  fun _ _ _ _ ⟨h, scr, R, hok, hm, hQ⟩ => ⟨h, scr, R, hok, trivial, hm, hQ⟩

/-! ## 2. `FidPropKeep` Preservation & Call Helpers -/

public structure FidPropKeep (scr0 : List (BitVec 32)) (mv : Nat)
    (scr : List (BitVec 32)) : Prop where
  buf : FidK6BufOk scr
  len : scr.length = scr0.length
  lo : ∀ i < 4193, scr[i]? = scr0[i]?
  origNc : scr[fkhOrigNc]? = scr0[fkhOrigNc]?
  lvl : scr[fkhLvl]? = scr0[fkhLvl]?
  mid1 : ∀ i, 4199 ≤ i → i < 4204 → scr[i]? = scr0[i]?
  tlim : scr[fkhTickLim]? = scr0[fkhTickLim]?
  acap : scr[fkhAcap]? = scr0[fkhAcap]?
  mid2 : ∀ i, 4208 ≤ i → i < 4211 → scr[i]? = scr0[i]?
  hi : ∀ i, 4212 ≤ i → i < 4224 → scr[i]? = scr0[i]?
  nc_le : (scr0[fkhNc]?.getD 0#32).toNat ≤ (scr[fkhNc]?.getD 0#32).toNat
  cl_old : ∀ cid < (scr0[fkhNc]?.getD 0#32).toNat,
    scr[4224 + 29 * mv + cid]? = scr0[4224 + 29 * mv + cid]? ∧
    scr[4224 + 33 * mv + cid]? = scr0[4224 + 33 * mv + cid]? ∧
    scr[4224 + 37 * mv + cid]? = scr0[4224 + 37 * mv + cid]?

public theorem fidPropKeep_refl {scr0 : List (BitVec 32)} {mv : Nat}
    (hok : FidK6BufOk scr0) : FidPropKeep scr0 mv scr0 :=
  ⟨hok, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ _ => rfl, rfl, rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

public theorem fidPropKeep_mv {scr0 scra : List (BitVec 32)} {mv : BitVec 32}
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) (hk : FidPropKeep scr0 mv.toNat scra) :
    scra[fkhMaxV]?.getD 0#32 = mv := by
  rw [hk.hi fkhMaxV (by decide) (by decide), hmv_eq]

public theorem fidPropKeep_set_noncl {scr0 scra : List (BitVec 32)} {mv : BitVec 32} {idx : Nat}
    {v : BitVec 32} (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (hk : FidPropKeep scr0 mv.toNat scra)
    (hidx : idx = fkhProp ∨ idx = fkhTicks ∨
      (4224 + 11 * mv.toNat ≤ idx ∧ idx < 4224 + 29 * mv.toNat) ∨
      4224 + 45 * mv.toNat ≤ idx) :
    FidPropKeep scr0 mv.toNat (scra.set idx v) := by
  have hmva := fidPropKeep_mv hmv_eq hk
  have hnc_a := hk.buf.2.2.2.2.1; rw [hmva] at hnc_a
  have heq_hdr : ∀ i, i < 4224 → i ≠ fkhProp → i ≠ fkhTicks →
      (scra.set idx v)[i]? = scra[i]? := fun i hi h1 h2 =>
    List.getElem?_set_ne (by
      rcases hidx with rfl | rfl | ⟨_, _⟩ | _ <;> unfold fkhProp fkhTicks at * <;> omega)
  have hne_cl : ∀ c < 4 * mv.toNat,
      idx ≠ 4224 + 29 * mv.toNat + c ∧ idx ≠ 4224 + 33 * mv.toNat + c ∧
      idx ≠ 4224 + 37 * mv.toNat + c := fun c hc => by
    rcases hidx with rfl | rfl | ⟨_, _⟩ | _ <;> unfold fkhProp fkhTicks at * <;> omega
  have hbuf' : FidK6BufOk (scra.set idx v) :=
    fidK6BufOk_of_pres hk.buf List.length_set
      (heq_hdr fkhMaxV (by decide) (by decide) (by decide))
      (heq_hdr fkhNc (by decide) (by decide) (by decide))
      (heq_hdr fkhAlen (by decide) (by decide) (by decide))
      (heq_hdr fkhAcap (by decide) (by decide) (by decide))
      fun c hc => by
        rw [hmva]; have h := hne_cl c (by omega)
        exact ⟨List.getElem?_set_ne h.1, by rw [List.getElem?_set_ne h.2.1],
          by rw [List.getElem?_set_ne h.2.1], List.getElem?_set_ne h.2.2⟩
  refine ⟨hbuf', by rw [List.length_set, hk.len],
    fun i hi => by
      rw [heq_hdr i (by omega) (by unfold fkhProp; omega) (by unfold fkhTicks; omega)]
      exact hk.lo i hi,
    by rw [heq_hdr fkhOrigNc (by decide) (by decide) (by decide)]; exact hk.origNc,
    by rw [heq_hdr fkhLvl (by decide) (by decide) (by decide)]; exact hk.lvl,
    fun i h1 h2 => by
      rw [heq_hdr i (by omega) (by unfold fkhProp; omega) (by unfold fkhTicks; omega)]
      exact hk.mid1 i h1 h2,
    by rw [heq_hdr fkhTickLim (by decide) (by decide) (by decide)]; exact hk.tlim,
    by rw [heq_hdr fkhAcap (by decide) (by decide) (by decide)]; exact hk.acap,
    fun i h1 h2 => by
      rw [heq_hdr i (by omega) (by unfold fkhProp; omega) (by unfold fkhTicks; omega)]
      exact hk.mid2 i h1 h2,
    fun i h1 h2 => by
      rw [heq_hdr i (by omega) (by unfold fkhProp; omega) (by unfold fkhTicks; omega)]
      exact hk.hi i h1 h2,
    by rw [heq_hdr fkhNc (by decide) (by decide) (by decide)]; exact hk.nc_le,
    fun c hc => by
      have h := hne_cl c (by have := hk.nc_le; omega)
      rw [List.getElem?_set_ne h.1, List.getElem?_set_ne h.2.1, List.getElem?_set_ne h.2.2]
      exact hk.cl_old c hc⟩

private theorem fidPropKeep_of_assign {scr0 scra scrb : List (BitVec 32)} {mv : BitVec 32}
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) (hk : FidPropKeep scr0 mv.toNat scra)
    (hbufb : FidK6BufOk scrb) (hfr : DefK6AssignFrame scra scrb) :
    FidPropKeep scr0 mv.toNat scrb := by
  have hmva := fidPropKeep_mv hmv_eq hk
  have hhdr : ∀ i < 4224, i ≠ fkhNc → i ≠ fkhTrlEnd → i ≠ fkhUnass → i ≠ fkhTicks →
      i ≠ fkhAlen → i ≠ fkhNunits → scrb[i]? = scra[i]? := hfr.2.1
  refine ⟨hbufb, hfr.1.trans hk.len,
    fun i hi => (hhdr i (by omega) (by unfold fkhNc; omega) (by unfold fkhTrlEnd; omega)
      (by unfold fkhUnass; omega) (by unfold fkhTicks; omega) (by unfold fkhAlen; omega)
      (by unfold fkhNunits; omega)).trans (hk.lo i hi),
    (hhdr fkhOrigNc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hk.origNc,
    (hhdr fkhLvl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hk.lvl,
    fun i h1 h2 => (hhdr i (by omega) (by unfold fkhNc; omega) (by unfold fkhTrlEnd; omega)
      (by unfold fkhUnass; omega) (by unfold fkhTicks; omega) (by unfold fkhAlen; omega)
      (by unfold fkhNunits; omega)).trans (hk.mid1 i h1 h2),
    (hhdr fkhTickLim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hk.tlim,
    (hhdr fkhAcap (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hk.acap,
    fun i h1 h2 => (hhdr i (by omega) (by unfold fkhNc; omega) (by unfold fkhTrlEnd; omega)
      (by unfold fkhUnass; omega) (by unfold fkhTicks; omega) (by unfold fkhAlen; omega)
      (by unfold fkhNunits; omega)).trans (hk.mid2 i h1 h2),
    fun i h1 h2 => (hhdr i (by omega) (by unfold fkhNc; omega) (by unfold fkhTrlEnd; omega)
      (by unfold fkhUnass; omega) (by unfold fkhTicks; omega) (by unfold fkhAlen; omega)
      (by unfold fkhNunits; omega)).trans (hk.hi i h1 h2),
    Nat.le_trans hk.nc_le hfr.2.2.1,
    fun c hc => by
      have hc_a : c < (scra[fkhNc]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hc hk.nc_le
      have h1 := hfr.2.2.2.2.2.2.2.2.1 c hc_a; rw [hmva] at h1
      have h0 := hk.cl_old c hc
      exact ⟨h1.1.trans h0.1, h1.2.1.trans h0.2.1, h1.2.2.trans h0.2.2⟩⟩

/-! ## 3. Semantic Watch-Cursor State (`PropWatchSem`) & `D7d` Soundness Lemmas -/

public structure PropWatchSemWith (scr0 scra : List (BitVec 32))
    (mv nc0 flit prev w : BitVec 32)
    (chains : List (List Nat)) (pre suf : List Nat) : Prop where
  inv : DefK6Inv scra
  orig : DefK6OrigPres scr0 scra
  flit_false : scra[4224 + 9 * mv.toNat + flit.toNat]?.getD 0#32 = 2#32
  w_ok : DefK6WatchesOkWith scra chains
  split : chains[flit.toNat]?.getD [] = pre ++ suf
  prev_ok : (pre = [] ∧ 2 * nc0.toNat ≤ prev.toNat) ∨
    (pre ≠ [] ∧ pre.getLast? = some prev.toNat ∧ prev.toNat < 2 * nc0.toNat)
  suf_chain : DefK6WChain scra mv.toNat w suf

public structure PropWatchSem (scr0 scra : List (BitVec 32))
    (mv nc0 flit prev w : BitVec 32) : Prop where
  ex : ∃ chains pre suf, PropWatchSemWith scr0 scra mv nc0 flit prev w chains pre suf

public theorem propWatchSem_inv {scr0 scra : List (BitVec 32)} {mv nc0 flit prev w : BitVec 32}
    (h : PropWatchSem scr0 scra mv nc0 flit prev w) :
    DefK6Inv scra ∧ DefK6OrigPres scr0 scra := by
  rcases h.ex with ⟨_, _, _, hw⟩; exact ⟨hw.inv, hw.orig⟩

private theorem propWatchSem_flit_false {scr0 scra : List (BitVec 32)}
    {mv nc0 flit prev w : BitVec 32} (h : PropWatchSem scr0 scra mv nc0 flit prev w) :
    scra[4224 + 9 * mv.toNat + flit.toNat]?.getD 0#32 = 2#32 := by
  rcases h.ex with ⟨_, _, _, hw⟩; exact hw.flit_false

public theorem propWatchSem_init {scr0 scra : List (BitVec 32)} {mv nc0 flit : BitVec 32}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hnc0_le : nc0.toNat ≤ 4 * mv.toNat)
    (hmv_hi : mv.toNat ≤ 8192)
    (hinv : DefK6Inv scra) (horig : DefK6OrigPres scr0 scra)
    (hflit : flit.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hfalse : scra[4224 + 9 * mv.toNat + flit.toNat]?.getD 0#32 = 2#32) :
    PropWatchSem scr0 scra mv nc0 flit 0xFFFFFFFF#32
      (scra[4224 + 11 * mv.toNat + flit.toNat]?.getD 0#32) := by
  rcases hinv.2.2.2.1 with ⟨chains, hw⟩
  have hch := hw.2.2.1 flit.toNat hflit
  rw [hmv_eq] at hch
  have h4224 : 4224 + 11 * mv.toNat + flit.toNat < scra.length := by
    have hfit := fidK6BufOk_fit hinv.1; have hnv := hinv.2.1.1; rw [hmv_eq] at hfit hnv; omega
  have hhd_eq : scra[4224 + 11 * mv.toNat + flit.toNat]?.getD 0xFFFFFFFF#32 =
      scra[4224 + 11 * mv.toNat + flit.toNat]?.getD 0#32 := by
    rw [List.getElem?_eq_getElem h4224]; rfl
  rw [hhd_eq] at hch
  exact ⟨⟨chains, [], chains[flit.toNat]?.getD [], hinv, horig, hfalse, hw, rfl,
    Or.inl ⟨rfl, by show 2 * nc0.toNat ≤ 4294967295; omega⟩, hch.1⟩⟩

private theorem propWatchSemWith_cons {scr0 scra : List (BitVec 32)}
    {mv nc0 flit prev w : BitVec 32} {chains : List (List Nat)} {pre suf : List Nat}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hnc0_le : nc0.toNat ≤ 4 * mv.toNat)
    (hw_lt : w.toNat < 2 * nc0.toNat)
    (hsem : PropWatchSemWith scr0 scra mv nc0 flit prev w chains pre suf) :
    ∃ suf' : List Nat,
      suf = w.toNat :: suf' ∧
      DefK6WChain scra mv.toNat (scra[4224 + 13 * mv.toNat + w.toNat]?.getD 0#32) suf' ∧
      w.toNat ∈ chains[flit.toNat]?.getD [] := by
  have h4224 : 4224 + 13 * mv.toNat + w.toNat < scra.length := by
    have hfit := fidK6BufOk_fit hsem.inv.1; rw [hmv_eq] at hfit; omega
  have hnx_eq : scra[4224 + 13 * mv.toNat + w.toNat]?.getD 0xFFFFFFFF#32 =
      scra[4224 + 13 * mv.toNat + w.toNat]?.getD 0#32 := by
    rw [List.getElem?_eq_getElem h4224]; rfl
  have hch := hsem.suf_chain
  generalize hwe : w = w' at hch
  cases hch with
  | nil =>
    have h1 := congrArg BitVec.toNat hwe; change w.toNat = 4294967295 at h1; omega
  | @cons hd tl hlt hrest =>
    have hhd : hd = w.toNat := by
      have h1 := congrArg BitVec.toNat hwe
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1.symm
    subst hhd
    have hbv : (BitVec.ofNat 32 w.toNat).toNat = w.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hnx_eq] at hrest
    refine ⟨tl, by rw [hbv], by rw [hbv]; exact hrest, ?_⟩
    rw [hsem.split, hbv]; simp

public theorem propWatchSem_step_keep {scr0 scra : List (BitVec 32)}
    {mv nc0 flit prev w nxt : BitVec 32}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hnc0_le : nc0.toNat ≤ 4 * mv.toNat)
    (hw_lt : w.toNat < 2 * nc0.toNat)
    (hnxt : nxt = scra[4224 + 13 * mv.toNat + w.toNat]?.getD 0#32)
    (hsem : PropWatchSem scr0 scra mv nc0 flit prev w) :
    PropWatchSem scr0 scra mv nc0 flit w nxt := by
  rcases hsem.ex with ⟨chains, pre, suf, hsem⟩
  obtain ⟨suf', hsuf, hrest, _⟩ := propWatchSemWith_cons hmv_eq hmv_hi hnc0_le hw_lt hsem
  exact ⟨⟨chains, pre ++ [w.toNat], suf', hsem.inv, hsem.orig, hsem.flit_false, hsem.w_ok,
    by rw [hsem.split, hsuf, List.append_assoc]; rfl,
    Or.inr ⟨by simp, by simp, hw_lt⟩, hnxt ▸ hrest⟩⟩

public theorem propWatchSem_wblit_ok {scr0 scra : List (BitVec 32)}
    {mv nc0 flit prev w other : BitVec 32}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hnc0_le : nc0.toNat ≤ 4 * mv.toNat)
    (hflit : flit.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hw_lt : w.toNat < 2 * nc0.toNat)
    (hother : other.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hsem : PropWatchSem scr0 scra mv nc0 flit prev w) :
    PropWatchSem scr0 (scra.set (4224 + 21 * mv.toNat + w.toNat) other) mv nc0 flit prev w := by
  rcases hsem.ex with ⟨chains, pre, suf, hsem⟩
  have hok := hsem.inv.1
  have hfit := fidK6BufOk_fit hok; have hmv_lo := fidK6BufOk_mv_lo hok
  have hnc_le := hok.2.2.2.2.1; have hnv_le := hsem.inv.2.1.1
  rw [hmv_eq] at hfit hmv_lo hnc_le hnv_le
  let scr' := scra.set (4224 + 21 * mv.toNat + w.toNat) other
  have hne : ∀ idx, idx ≠ 4224 + 21 * mv.toNat + w.toNat → scr'[idx]? = scra[idx]? :=
    fun _ h => List.getElem?_set_ne h.symm
  have hmv' : scr'[fkhMaxV]? = scra[fkhMaxV]? := hne fkhMaxV (by unfold fkhMaxV; omega)
  have hnv' : scr'[fkhNv]? = scra[fkhNv]? := hne fkhNv (by unfold fkhNv; omega)
  have hnc' : scr'[fkhNc]? = scra[fkhNc]? := hne fkhNc (by unfold fkhNc; omega)
  have honc' : scr'[fkhOrigNc]? = scra[fkhOrigNc]? := hne fkhOrigNc (by unfold fkhOrigNc; omega)
  have hal' : scr'[fkhAlen]? = scra[fkhAlen]? := hne fkhAlen (by unfold fkhAlen; omega)
  have hcl_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? =
        scra[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr'[4224 + 33 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? =
        scra[4224 + 33 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr'[4224 + 37 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? =
        scra[4224 + 37 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? := fun c _ => by
    rw [hmv_eq]; exact ⟨hne _ (by omega), hne _ (by omega), hne _ (by omega)⟩
  have har_eq : ∀ k < (scra[fkhAlen]?.getD 0#32).toNat,
      scr'[4224 + 47 * (scra[fkhMaxV]?.getD 0#32).toNat + k]? =
        scra[4224 + 47 * (scra[fkhMaxV]?.getD 0#32).toNat + k]? := fun _ _ => by
    rw [hmv_eq]; exact hne _ (by omega)
  have hsz_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, dk6Sz scr' c = dk6Sz scra c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv', (hcl_eq c hc).2.1]
  have hlit_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scra c,
      dk6Lit scr' c k = dk6Lit scra c k := fun c hc k hk => by
    have hlt := (hsem.inv.2.1.2.2.1 c hc).1
    have hka : dk6Off scra c + k < (scra[fkhAlen]?.getD 0#32).toNat := by
      unfold dk6End at hlt; split at hlt <;> omega
    dsimp only [dk6Lit, dk6Off]; rw [hmv', (hcl_eq c hc).1]
    have heq : 4224 + 47 * (scra[fkhMaxV]?.getD 0#32).toNat +
        (scra[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k =
        4224 + 47 * (scra[fkhMaxV]?.getD 0#32).toNat + (dk6Off scra c + k) := by
      dsimp only [dk6Off]; omega
    rw [heq, har_eq _ hka]
  have hbuf' : FidK6BufOk scr' :=
    fidK6BufOk_of_pres hok List.length_set hmv' hnc' hal' (hne fkhAcap (by unfold fkhAcap; omega))
      fun c hc => ⟨(hcl_eq c hc).1, by rw [(hcl_eq c hc).2.1], by rw [(hcl_eq c hc).2.1],
        (hcl_eq c hc).2.2⟩
  have hoth_nobin : (other &&& 0x80000000#32) = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 from rfl,
      show (0#32 : BitVec 32).toNat = 0 from rfl]
    have hlt31 : other.toNat < 2 ^ 31 := by omega
    have hdiv : other.toNat / 2 ^ 31 = 0 := Nat.div_eq_of_lt hlt31
    have : ∀ a : Nat, a < 2 ^ 31 → a &&& 2 ^ 31 = 0 := fun a ha => by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hk : 31 = k
      · subst hk; simp [Nat.testBit_lt_two_pow ha]
      · simp [hk]
    exact this other.toNat hlt31
  have hw_ok' : DefK6WatchesOkWith scr' chains := by
    refine ⟨by rw [hnv']; exact hsem.w_ok.1, hsem.w_ok.2.1, fun l hl => ?_, fun l hl u hu => ?_,
      fun l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne hdiv => ?_⟩
    · rw [hnv'] at hl; have h0 := hsem.w_ok.2.2.1 l hl; rw [hmv_eq] at h0; rw [hmv', hmv_eq]
      refine ⟨dk6_wchain_congr (fun u hu => hne _ (by
        have := (hsem.w_ok.2.2.2.1 l hl u hu).1; omega))
        (by rw [hne _ (by omega)]; exact h0.1), by rw [hne _ (by omega)]; exact h0.2⟩
    · rw [hnv'] at hl; have h0 := hsem.w_ok.2.2.2.1 l hl u hu
      have hc_lt : u / 2 < (scra[fkhNc]?.getD 0#32).toNat := by omega
      refine ⟨by rw [hnc']; exact h0.1, by rw [hsz_eq _ hc_lt]; exact h0.2.1,
        by rw [hlit_eq _ hc_lt 0 (by omega), hlit_eq _ hc_lt 1 (by omega)]; exact h0.2.2.1,
        fun hbin => ?_⟩
      rw [hmv', hmv_eq] at hbin
      by_cases huw : u = w.toNat
      · subst huw
        rw [List.getElem?_set_self (by omega), Option.getD_some] at hbin
        exact absurd hoth_nobin hbin
      · rw [hne _ (by omega)] at hbin
        have hb0 := h0.2.2.2 (by rw [hmv_eq]; exact hbin)
        rw [hmv', hmv_eq, hne _ (by omega), hsz_eq _ hc_lt,
          hlit_eq _ hc_lt 0 (by omega), hlit_eq _ hc_lt 1 (by omega)]
        simpa only [hmv_eq] using hb0
    · rw [hnv'] at hl1 hl2
      have hw1' := hsem.w_ok.2.2.2.1 l1 hl1 w1 hw1
      have hc_lt : w1 / 2 < (scra[fkhNc]?.getD 0#32).toNat := by omega
      rw [hlit_eq _ hc_lt 0 (by omega), hlit_eq _ hc_lt 1 (by omega)]
      exact hsem.w_ok.2.2.2.2 l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne hdiv
  have hinv' : DefK6Inv scr' :=
    ⟨hbuf',
     dk6_clauses_congr hmv' hnv' hnc' honc' hal' hcl_eq har_eq hsem.inv.2.1,
     dk6_units_congr hmv' (by rw [hnc']; exact Nat.le_refl _)
       (hne fkhNunits (by unfold fkhNunits; omega))
       (fun _ _ => by rw [hmv_eq]; exact hne _ (by omega))
       (fun c hc => by rw [(hcl_eq c hc).2.1]) hsem.inv.2.2.1,
     ⟨chains, hw_ok'⟩,
     dk6_trail_congr hmv' hnv' (by rw [hnc']; exact Nat.le_refl _)
       (hne fkhLvl (by unfold fkhLvl; omega))
       (hne fkhTrlEnd (by unfold fkhTrlEnd; omega))
       (hne fkhIncons (by unfold fkhIncons; omega))
       (fun _ _ => ⟨hne _ (by omega), by rw [hmv_eq]; exact hne _ (by omega)⟩)
       (fun i hi => by have := hsem.inv.2.2.2.2.1.1; rw [hmv_eq]; exact hne _ (by omega))
       (fun _ _ => by rw [hmv_eq]; exact hne _ (by omega))
       (fun c hc => ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j hj⟩,
         fun l ⟨m, hm, hlm⟩ =>
           ⟨m, by rw [hsz_eq c hc]; exact hm, by rw [hlit_eq c hc m hm]; exact hlm⟩⟩)
       hsem.inv.2.2.2.2.1,
     dk6_flagsClean_congr hmv' hnv' (fun _ _ => by rw [hmv_eq, hne _ (by omega)])
       hsem.inv.2.2.2.2.2⟩
  have horig' : DefK6OrigPres scra scr' :=
    ⟨honc', hmv', fun c hc => by
      have hcc : c < (scra[fkhNc]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hc hsem.inv.2.1.2.1
      exact ⟨by dsimp only [dk6Aux]; rw [hmv', (hcl_eq c hcc).2.2], hsz_eq c hcc,
        fun k hk => ⟨k, by rw [hsz_eq c hcc]; exact hk, hlit_eq c hcc k hk⟩⟩⟩
  exact ⟨⟨chains, pre, suf, hinv', dk6_origPres_trans hsem.orig horig',
    by rw [hne _ (by omega)]; exact hsem.flit_false,
    hw_ok', hsem.split, hsem.prev_ok,
    dk6_wchain_congr (fun u hu => hne _ (by
      have := (hsem.w_ok.2.2.2.1 flit.toNat hflit u
        (by rw [hsem.split]; exact List.mem_append_right _ hu)).1
      omega)) hsem.suf_chain⟩⟩

public theorem propWatchSem_assign_step {scr0 scra scrb : List (BitVec 32)}
    {mv nc0 flit prev w : BitVec 32}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv)
    (hflit : flit.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hsem : PropWatchSem scr0 scra mv nc0 flit prev w)
    (hfr : DefK6AssignFrame scra scrb) (hinvb : DefK6Inv scrb)
    (hvals_nz : ∀ l < 2 * (scra[fkhNv]?.getD 0#32).toNat,
      scra[4224 + 9 * mv.toNat + l]?.getD 0#32 ≠ 0#32 →
      scrb[4224 + 9 * mv.toNat + l]? = scra[4224 + 9 * mv.toNat + l]?) :
    PropWatchSem scr0 scrb mv nc0 flit prev w := by
  rcases hsem.ex with ⟨chains, pre, suf, hsem⟩
  have hok := hsem.inv.1
  have hmv_lo := fidK6BufOk_mv_lo hok; have hfit := fidK6BufOk_fit hok
  have hnc_le := hok.2.2.2.2.1; have hnv_le := hsem.inv.2.1.1
  rw [hmv_eq] at hmv_lo hfit hnc_le hnv_le
  have hmv' : scrb[fkhMaxV]? = scra[fkhMaxV]? :=
    hfr.2.1 fkhMaxV (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hnv' : scrb[fkhNv]? = scra[fkhNv]? :=
    hfr.2.1 fkhNv (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have honc' : scrb[fkhOrigNc]? = scra[fkhOrigNc]? :=
    hfr.2.1 fkhOrigNc (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hcl_eq := hfr.2.2.2.2.2.2.2.2.1
  have har_eq := hfr.2.2.2.2.2.2.2.2.2
  have hsz_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, dk6Sz scrb c = dk6Sz scra c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv', (hcl_eq c hc).2.1]
  have hlit_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scra c,
      dk6Lit scrb c k = dk6Lit scra c k := fun c hc k hk => by
    have hlt := (hsem.inv.2.1.2.2.1 c hc).1
    have hka : dk6Off scra c + k < (scra[fkhAlen]?.getD 0#32).toNat := by
      unfold dk6End at hlt; split at hlt <;> omega
    dsimp only [dk6Lit, dk6Off]; rw [hmv', (hcl_eq c hc).1]
    have heq : 4224 + 47 * (scra[fkhMaxV]?.getD 0#32).toNat +
        (scra[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k =
        4224 + 47 * (scra[fkhMaxV]?.getD 0#32).toNat + (dk6Off scra c + k) := by
      dsimp only [dk6Off]; omega
    rw [heq, har_eq _ hka]
  have horig_ab : DefK6OrigPres scra scrb :=
    ⟨honc', hmv', fun c hc => by
      have hcc : c < (scra[fkhNc]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hc hsem.inv.2.1.2.1
      exact ⟨by dsimp only [dk6Aux]; rw [hmv', (hcl_eq c hcc).2.2], hsz_eq c hcc,
        fun k hk => ⟨k, by rw [hsz_eq c hcc]; exact hk, hlit_eq c hcc k hk⟩⟩⟩
  have hwn_eq : ∀ u < 8 * mv.toNat,
      scrb[4224 + 13 * mv.toNat + u]? = scra[4224 + 13 * mv.toNat + u]? := fun u hu => by
    have := hfr.2.2.2.2.2.2.1 (4224 + 13 * mv.toNat + u) (by omega)
    rw [hmv_eq] at this; exact this (by omega) (by omega)
  have hw_ok' : DefK6WatchesOkWith scrb chains :=
    dk6_watches_congr hmv' hnv' hfr.2.2.1
      (fun l hl => by
        rw [hmv_eq]
        have h1 := hfr.2.2.2.2.2.2.1 (4224 + 11 * mv.toNat + l) (by omega)
        have h2 := hfr.2.2.2.2.2.2.2.1 (4224 + 45 * mv.toNat + l) (by omega)
        rw [hmv_eq] at h1 h2; exact ⟨h1 (by omega) (by omega), h2 (by omega) (by omega)⟩)
      (fun u hu => by
        rw [hmv_eq]
        have h1 := hfr.2.2.2.2.2.2.1 (4224 + 13 * mv.toNat + u) (by omega)
        have h2 := hfr.2.2.2.2.2.2.1 (4224 + 21 * mv.toNat + u) (by omega)
        rw [hmv_eq] at h1 h2; exact ⟨h1 (by omega) (by omega), h2 (by omega) (by omega)⟩)
      (fun c hc => ⟨hsz_eq c hc, fun h2 => ⟨hlit_eq c hc 0 (by omega), hlit_eq c hc 1 (by omega)⟩⟩)
      hsem.w_ok
  have hfalse' : scrb[4224 + 9 * mv.toNat + flit.toNat]?.getD 0#32 = 2#32 := by
    rw [hvals_nz flit.toNat hflit (by rw [hsem.flit_false]; decide)]; exact hsem.flit_false
  exact ⟨⟨chains, pre, suf, hinvb, dk6_origPres_trans hsem.orig horig_ab, hfalse', hw_ok',
    hsem.split, hsem.prev_ok,
    dk6_wchain_congr (fun u hu => hwn_eq u (by
      have := (hsem.w_ok.2.2.2.1 flit.toNat hflit u
        (by rw [hsem.split]; exact List.mem_append_right _ hu)).1
      omega)) hsem.suf_chain⟩⟩

private theorem dk6_val2_on_trail {scr : List (BitVec 32)} {mv l : Nat}
    (hmv_eq : (scr[fkhMaxV]?.getD 0#32).toNat = mv)
    (htr : DefK6TrailOk scr) (hl : l < 2 * (scr[fkhNv]?.getD 0#32).toNat)
    (hv2 : scr[4224 + 9 * mv + l]?.getD 0#32 = 2#32) :
    ∃ i < (scr[fkhTrlEnd]?.getD 0#32).toNat,
      (scr[4224 + 5 * mv + i]?.getD 0#32).toNat = l ^^^ 1 := by
  have hnz : scr[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]?.getD 0#32 ≠ 0#32 := by
    rw [hmv_eq, hv2]; decide
  obtain ⟨i, hi, hdiv⟩ := (htr.2.2.2.2.1 l hl).mp hnz
  refine ⟨i, hi, ?_⟩
  have hti := htr.2.2.2.2.2.1 i hi
  rw [hmv_eq] at hti hdiv
  let li := (scr[4224 + 5 * mv + i]?.getD 0#32).toNat
  have hcases : li = l ∨ li = l ^^^ 1 := by have := fa1_nat_xor1_eq l; omega
  rcases hcases with heq | heq
  · have h1 := hti.2.1; change scr[4224 + 9 * mv + li]?.getD 0#32 = 1#32 at h1
    rw [heq, hv2] at h1; cases h1
  · exact heq

public theorem propWatchSem_bin_conflict {scr0 scra : List (BitVec 32)}
    {mv nc0 flit prev w bv : BitVec 32}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hnc0_le : nc0.toNat ≤ 4 * mv.toNat)
    (hflit : flit.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hw_lt : w.toNat < 2 * nc0.toNat)
    (hbin : (scra[4224 + 21 * mv.toNat + w.toNat]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32)
    (hbv : bv = scra[4224 + 21 * mv.toNat + w.toNat]?.getD 0#32 &&& 0x7FFFFFFF#32)
    (hbv_lt : bv.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hbvv : scra[4224 + 9 * mv.toNat + bv.toNat]?.getD 0#32 = 2#32)
    (hsem : PropWatchSem scr0 scra mv nc0 flit prev w) :
    (w >>> (1 : Nat)).toNat < (scra[fkhNc]?.getD 0#32).toNat ∧
    ∀ k < dk6Sz scra (w >>> (1 : Nat)).toNat,
      ∃ i < (scra[fkhTrlEnd]?.getD 0#32).toNat,
        (scra[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat =
          dk6Lit scra (w >>> (1 : Nat)).toNat k ^^^ 1 := by
  rcases hsem.ex with ⟨chains, pre, suf, hsem⟩
  have hmv_hi := fidK6BufOk_mv_hi hsem.inv.1; rw [hmv_eq] at hmv_hi
  obtain ⟨_, _, _, hw_mem⟩ := propWatchSemWith_cons hmv_eq hmv_hi hnc0_le hw_lt hsem
  have hwinfo := hsem.w_ok.2.2.2.1 flit.toNat hflit w.toNat hw_mem
  have hbi := hwinfo.2.2.2 (by rw [hmv_eq]; exact hbin)
  rw [hmv_eq, ← hbv] at hbi
  rw [scr_bv32_lshr1_nat]
  refine ⟨by omega, fun k hk => ?_⟩
  rw [hbi.1] at hk
  have hk01 : k = 0 ∨ k = 1 := by omega
  have htr_f := dk6_val2_on_trail (congrArg BitVec.toNat hmv_eq)
    hsem.inv.2.2.2.2.1 hflit hsem.flit_false
  have htr_b := dk6_val2_on_trail (congrArg BitVec.toNat hmv_eq) hsem.inv.2.2.2.2.1 hbv_lt hbvv
  rcases hbi.2 with ⟨hl0, hl1⟩ | ⟨hl1, hl0⟩
  · rcases hk01 with rfl | rfl
    · rw [← hl0]; exact htr_f
    · rw [← hl1]; exact htr_b
  · rcases hk01 with rfl | rfl
    · rw [← hl0]; exact htr_b
    · rw [← hl1]; exact htr_f

public theorem propWatchSem_bin_assign_pre {scr0 scra : List (BitVec 32)}
    {mv nc0 flit prev w bv : BitVec 32}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hnc0_le : nc0.toNat ≤ 4 * mv.toNat)
    (hflit : flit.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hw_lt : w.toNat < 2 * nc0.toNat)
    (hbin : (scra[4224 + 21 * mv.toNat + w.toNat]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32)
    (hbv : bv = scra[4224 + 21 * mv.toNat + w.toNat]?.getD 0#32 &&& 0x7FFFFFFF#32)
    (hbv_lt : bv.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hbvv : scra[4224 + 9 * mv.toNat + bv.toNat]?.getD 0#32 = 0#32)
    (hsem : PropWatchSem scr0 scra mv nc0 flit prev w) :
    DefK6AssignPre scra bv (w >>> (1 : Nat)) := by
  rcases hsem.ex with ⟨chains, pre, suf, hsem⟩
  have hmv_hi := fidK6BufOk_mv_hi hsem.inv.1; rw [hmv_eq] at hmv_hi
  obtain ⟨_, _, _, hw_mem⟩ := propWatchSemWith_cons hmv_eq hmv_hi hnc0_le hw_lt hsem
  have hwinfo := hsem.w_ok.2.2.2.1 flit.toNat hflit w.toNat hw_mem
  have hbi := hwinfo.2.2.2 (by rw [hmv_eq]; exact hbin)
  rw [hmv_eq, ← hbv] at hbi
  have hcid_ne : (w >>> (1 : Nat)) ≠ 0xFFFFFFFF#32 := by
    intro h; have := congrArg BitVec.toNat h
    rw [scr_bv32_lshr1_nat] at this
    have hmv_hi := fidK6BufOk_mv_hi hsem.inv.1; rw [hmv_eq] at hmv_hi
    change w.toNat / 2 = 4294967295 at this; omega
  have hflit_tr := dk6_val2_on_trail (congrArg BitVec.toNat hmv_eq)
    hsem.inv.2.2.2.2.1 hflit hsem.flit_false
  refine ⟨hsem.inv.2.1, hsem.inv.2.2.1, hsem.inv.2.2.2.1, hsem.inv.2.2.2.2.2,
    by simp only [hcid_ne, ite_false]; exact hsem.inv.2.2.2.2.1, hbv_lt,
    by rw [hmv_eq]; exact hbvv, Or.inr ⟨hcid_ne, by rw [scr_bv32_lshr1_nat]; omega, ?_, ?_⟩⟩
  · rw [scr_bv32_lshr1_nat]
    rcases hbi.2 with ⟨_, hl1⟩ | ⟨_, hl0⟩
    · exact ⟨1, by omega, hl1.symm⟩
    · exact ⟨0, by omega, hl0.symm⟩
  · intro k hk hne; rw [scr_bv32_lshr1_nat] at hk hne ⊢
    rw [hbi.1] at hk; have hk01 : k = 0 ∨ k = 1 := by omega
    rw [hmv_eq]
    rcases hbi.2 with ⟨hl0, hl1⟩ | ⟨hl1, hl0⟩
    · rcases hk01 with rfl | rfl
      · rw [← hl0]; exact hflit_tr
      · exact absurd hl1.symm hne
    · rcases hk01 with rfl | rfl
      · exact absurd hl0.symm hne
      · rw [← hl1]; exact hflit_tr

private theorem bv32_xor_other {l0 l1 fl : BitVec 32} (h : fl = l0 ∨ fl = l1) :
    (l0 ^^^ l1 ^^^ fl = l1 ∧ fl = l0) ∨ (l0 ^^^ l1 ^^^ fl = l0 ∧ fl = l1) := by
  rcases h with rfl | rfl
  · refine Or.inl ⟨?_, rfl⟩
    rw [BitVec.xor_comm fl l1, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · refine Or.inr ⟨?_, rfl⟩
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem propWatchSem_long_conflict {scr0 scra : List (BitVec 32)}
    {mv nc0 flit prev w other : BitVec 32}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hnc0_le : nc0.toNat ≤ 4 * mv.toNat)
    (hflit : flit.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hw_lt : w.toNat < 2 * nc0.toNat)
    (hoth_eq : other =
      BitVec.ofNat 32 (dk6Lit scra (w.toNat / 2) 0) ^^^
      BitVec.ofNat 32 (dk6Lit scra (w.toNat / 2) 1) ^^^ flit)
    (hother_lt : other.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hov2 : scra[4224 + 9 * mv.toNat + other.toNat]?.getD 0#32 = 2#32)
    (htail : ∀ r, 2 ≤ r → r < dk6Sz scra (w.toNat / 2) →
      scra[4224 + 9 * mv.toNat + dk6Lit scra (w.toNat / 2) r]?.getD 0#32 = 2#32)
    (hsem : PropWatchSem scr0 scra mv nc0 flit prev w) :
    (w >>> (1 : Nat)).toNat < (scra[fkhNc]?.getD 0#32).toNat ∧
    ∀ k < dk6Sz scra (w >>> (1 : Nat)).toNat,
      ∃ i < (scra[fkhTrlEnd]?.getD 0#32).toNat,
        (scra[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat =
          dk6Lit scra (w >>> (1 : Nat)).toNat k ^^^ 1 := by
  rcases hsem.ex with ⟨chains, pre, suf, hsem⟩
  have hmv_hi := fidK6BufOk_mv_hi hsem.inv.1; rw [hmv_eq] at hmv_hi
  obtain ⟨_, _, _, hw_mem⟩ := propWatchSemWith_cons hmv_eq hmv_hi hnc0_le hw_lt hsem
  have hwinfo := hsem.w_ok.2.2.2.1 flit.toNat hflit w.toNat hw_mem
  have hcid_lt : w.toNat / 2 < (scra[fkhNc]?.getD 0#32).toNat := by omega
  have hnv_le := hsem.inv.2.1.1; rw [hmv_eq] at hnv_le
  have hl0_lt := (hsem.inv.2.1.2.2.1 (w.toNat / 2) hcid_lt).2.1 0 (by omega)
  have hl1_lt := (hsem.inv.2.1.2.2.1 (w.toNat / 2) hcid_lt).2.1 1 (by omega)
  have hfl_bv : flit = BitVec.ofNat 32 (dk6Lit scra (w.toNat / 2) 0) ∨
      flit = BitVec.ofNat 32 (dk6Lit scra (w.toNat / 2) 1) := by
    rcases hwinfo.2.2.1 with h0 | h1
    · left; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h0
    · right; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h1
  have hpair := bv32_xor_other hfl_bv
  rw [← hoth_eq] at hpair
  rw [scr_bv32_lshr1_nat]
  refine ⟨hcid_lt, fun k hk => ?_⟩
  by_cases hk2 : k < 2
  · have hk01 : k = 0 ∨ k = 1 := by omega
    have htr_f := dk6_val2_on_trail (congrArg BitVec.toNat hmv_eq)
      hsem.inv.2.2.2.2.1 hflit hsem.flit_false
    have htr_o := dk6_val2_on_trail (congrArg BitVec.toNat hmv_eq)
      hsem.inv.2.2.2.2.1 hother_lt hov2
    rcases hpair with ⟨ho1, hf0⟩ | ⟨ho0, hf1⟩
    · have ho1' : other.toNat = dk6Lit scra (w.toNat / 2) 1 := by
        rw [ho1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hf0' : flit.toNat = dk6Lit scra (w.toNat / 2) 0 := by
        rw [hf0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rcases hk01 with rfl | rfl
      · rw [← hf0']; exact htr_f
      · rw [← ho1']; exact htr_o
    · have ho0' : other.toNat = dk6Lit scra (w.toNat / 2) 0 := by
        rw [ho0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hf1' : flit.toNat = dk6Lit scra (w.toNat / 2) 1 := by
        rw [hf1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rcases hk01 with rfl | rfl
      · rw [← ho0']; exact htr_o
      · rw [← hf1']; exact htr_f
  · have hlk_lt := (hsem.inv.2.1.2.2.1 (w.toNat / 2) hcid_lt).2.1 k hk
    exact dk6_val2_on_trail (congrArg BitVec.toNat hmv_eq) hsem.inv.2.2.2.2.1 hlk_lt
      (htail k (by omega) hk)

private theorem propWatchSem_long_assign_pre {scr0 scra : List (BitVec 32)}
    {mv nc0 flit prev w other : BitVec 32}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hnc0_le : nc0.toNat ≤ 4 * mv.toNat)
    (hflit : flit.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hw_lt : w.toNat < 2 * nc0.toNat)
    (hoth_eq : other =
      BitVec.ofNat 32 (dk6Lit scra (w.toNat / 2) 0) ^^^
      BitVec.ofNat 32 (dk6Lit scra (w.toNat / 2) 1) ^^^ flit)
    (hother_lt : other.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hov0 : scra[4224 + 9 * mv.toNat + other.toNat]?.getD 0#32 = 0#32)
    (htail : ∀ r, 2 ≤ r → r < dk6Sz scra (w.toNat / 2) →
      scra[4224 + 9 * mv.toNat + dk6Lit scra (w.toNat / 2) r]?.getD 0#32 = 2#32)
    (hsem : PropWatchSem scr0 scra mv nc0 flit prev w) :
    DefK6AssignPre scra other (w >>> (1 : Nat)) := by
  rcases hsem.ex with ⟨chains, pre, suf, hsem⟩
  have hmv_hi := fidK6BufOk_mv_hi hsem.inv.1; rw [hmv_eq] at hmv_hi
  obtain ⟨_, _, _, hw_mem⟩ := propWatchSemWith_cons hmv_eq hmv_hi hnc0_le hw_lt hsem
  have hwinfo := hsem.w_ok.2.2.2.1 flit.toNat hflit w.toNat hw_mem
  have hcid_lt : w.toNat / 2 < (scra[fkhNc]?.getD 0#32).toNat := by omega
  have hnv_le := hsem.inv.2.1.1; rw [hmv_eq] at hnv_le
  have hl0_lt := (hsem.inv.2.1.2.2.1 (w.toNat / 2) hcid_lt).2.1 0 (by omega)
  have hl1_lt := (hsem.inv.2.1.2.2.1 (w.toNat / 2) hcid_lt).2.1 1 (by omega)
  have hfl_bv : flit = BitVec.ofNat 32 (dk6Lit scra (w.toNat / 2) 0) ∨
      flit = BitVec.ofNat 32 (dk6Lit scra (w.toNat / 2) 1) := by
    rcases hwinfo.2.2.1 with h0 | h1
    · left; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h0
    · right; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h1
  have hpair := bv32_xor_other hfl_bv; rw [← hoth_eq] at hpair
  have hcid_ne : (w >>> (1 : Nat)) ≠ 0xFFFFFFFF#32 := by
    intro h; have := congrArg BitVec.toNat h; rw [scr_bv32_lshr1_nat] at this
    change w.toNat / 2 = 4294967295 at this; omega
  have hflit_tr := dk6_val2_on_trail (congrArg BitVec.toNat hmv_eq)
    hsem.inv.2.2.2.2.1 hflit hsem.flit_false
  refine ⟨hsem.inv.2.1, hsem.inv.2.2.1, hsem.inv.2.2.2.1, hsem.inv.2.2.2.2.2,
    by simp only [hcid_ne, ite_false]; exact hsem.inv.2.2.2.2.1, hother_lt,
    by rw [hmv_eq]; exact hov0, Or.inr ⟨hcid_ne, by rw [scr_bv32_lshr1_nat]; exact hcid_lt, ?_, ?_⟩⟩
  · rw [scr_bv32_lshr1_nat]
    rcases hpair with ⟨ho1, _⟩ | ⟨ho0, _⟩
    · exact ⟨1, by omega, by rw [ho1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩
    · exact ⟨0, by omega, by rw [ho0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩
  · intro k hk hne; rw [scr_bv32_lshr1_nat] at hk hne ⊢; rw [hmv_eq]
    by_cases hk2 : k < 2
    · have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hpair with ⟨ho1, hf0⟩ | ⟨ho0, hf1⟩
      · have ho1' : other.toNat = dk6Lit scra (w.toNat / 2) 1 := by
          rw [ho1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hf0' : flit.toNat = dk6Lit scra (w.toNat / 2) 0 := by
          rw [hf0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rcases hk01 with rfl | rfl
        · rw [← hf0']; exact hflit_tr
        · exact absurd ho1'.symm hne
      · have ho0' : other.toNat = dk6Lit scra (w.toNat / 2) 0 := by
          rw [ho0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hf1' : flit.toNat = dk6Lit scra (w.toNat / 2) 1 := by
          rw [hf1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rcases hk01 with rfl | rfl
        · exact absurd ho0'.symm hne
        · rw [← hf1']; exact hflit_tr
    · have hlk_lt := (hsem.inv.2.1.2.2.1 (w.toNat / 2) hcid_lt).2.1 k hk
      exact dk6_val2_on_trail (congrArg BitVec.toNat hmv_eq) hsem.inv.2.2.2.2.1 hlk_lt
        (htail k (by omega) hk)

/-! ## 4. `D7d` Watch-Move & 3-Literal Permutation Soundness -/

private theorem dk6_wchain_unlink {scr scr' : List (BitVec 32)} {mv : Nat}
    {hd : BitVec 32} {pre suf' : List Nat} {w prev : Nat}
    (hpre : pre ≠ []) (hlast : pre.getLast? = some prev)
    (hnd : (pre ++ w :: suf').Nodup)
    (hprev_nx : scr'[4224 + 13 * mv + prev]?.getD 0xFFFFFFFF#32 =
      scr[4224 + 13 * mv + w]?.getD 0xFFFFFFFF#32)
    (hoth : ∀ u ∈ pre ++ suf', u ≠ prev →
      scr'[4224 + 13 * mv + u]? = scr[4224 + 13 * mv + u]?)
    (hc : DefK6WChain scr mv hd (pre ++ w :: suf')) :
    DefK6WChain scr' mv hd (pre ++ suf') := by
  induction pre generalizing hd with
  | nil => exact absurd rfl hpre
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp only [List.cons_append, List.nil_append] at hc hnd ⊢
      cases hc with
      | @cons _ _ hlt hrest =>
        generalize hnx : scr[4224 + 13 * mv + a]?.getD 0xFFFFFFFF#32 = nx at hrest
        cases hrest with
        | @cons _ _ _ hrest2 =>
          refine .cons hlt ?_
          rw [hprev_nx]
          have hnd2 := (List.nodup_cons.mp hnd)
          refine dk6_wchain_congr (fun u hu => hoth u (List.mem_cons_of_mem _ hu)
            (fun heq => hnd2.1 (heq ▸ List.mem_cons_of_mem _ hu))) hrest2
    | cons a2 as2 =>
      simp only [List.cons_append] at hc hnd ⊢
      have hgl : (a :: a2 :: as2).getLast? = (a2 :: as2).getLast? := by simp
      have hnd' := List.nodup_cons.mp hnd
      have ha_ne : a ≠ prev := fun heq => by
        subst heq; rw [hgl] at hlast
        exact hnd'.1 (List.mem_append_left _ (List.mem_of_getLast? hlast))
      cases hc with
      | @cons _ _ hlt hrest =>
        refine .cons hlt ?_
        rw [hoth a (List.mem_cons_self ..) ha_ne]
        exact ih (by simp) (hgl ▸ hlast) hnd'.2
          (fun u hu hne => hoth u (List.mem_cons_of_mem _ hu) hne) hrest

private theorem dk6_chains_flatten_unlink :
    ∀ {chains : List (List Nat)} {l : Nat} {pre suf' : List Nat} {w : Nat},
      l < chains.length → chains.flatten.Nodup →
      chains[l]?.getD [] = pre ++ w :: suf' →
      (chains.set l (pre ++ suf')).flatten.Nodup ∧
      w ∉ (chains.set l (pre ++ suf')).flatten
  | [], _, _, _, _, hl, _, _ => absurd hl (by simp)
  | hd :: tl, 0, pre, suf', w, _, hnd, hsp => by
    simp only [List.getElem?_cons_zero, Option.getD_some] at hsp
    subst hsp
    simp only [List.set_cons_zero, List.flatten_cons]
    rw [List.flatten_cons, List.nodup_append] at hnd
    have hnd_hd := List.nodup_append.mp hnd.1
    have hnd_w := List.nodup_cons.mp hnd_hd.2.1
    refine ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd_hd.1, hnd_w.2,
      fun a ha b hb => hnd_hd.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩, hnd.2.1,
      fun a ha b hb => hnd.2.2 a (by
        rcases List.mem_append.mp ha with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)) b hb⟩, ?_⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · rcases List.mem_append.mp h1 with hpre | hsuf
      · exact hnd_hd.2.2 w hpre w (List.mem_cons_self ..) rfl
      · exact hnd_w.1 hsuf
    · exact hnd.2.2 w (List.mem_append_right _ (List.mem_cons_self ..)) w h2 rfl
  | hd :: tl, l + 1, pre, suf', w, hl, hnd, hsp => by
    simp only [List.getElem?_cons_succ] at hsp
    simp only [List.set_cons_succ, List.flatten_cons]
    rw [List.flatten_cons, List.nodup_append] at hnd
    have hl' : l < tl.length := by simpa using hl
    obtain ⟨hnd_tl, hnot_tl⟩ := dk6_chains_flatten_unlink hl' hnd.2.1 hsp
    have hsub : ∀ x ∈ (tl.set l (pre ++ suf')).flatten, x ∈ tl.flatten := fun x hx => by
      rcases List.mem_flatten.mp hx with ⟨c, hc, hxc⟩
      rcases List.mem_iff_getElem.mp hc with ⟨j, hj, rfl⟩
      rw [List.length_set] at hj
      by_cases hjl : j = l
      · subst hjl; rw [List.getElem_set_self] at hxc
        have hj' : j < tl.length := by simpa [List.length_set] using hj
        have heq : tl[j]'hj' = pre ++ w :: suf' := by
          rwa [List.getElem?_eq_getElem hj', Option.getD_some] at hsp
        refine List.mem_flatten.mpr ⟨tl[j]'hj', List.getElem_mem hj', ?_⟩
        rw [heq]; rcases List.mem_append.mp hxc with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      · rw [List.getElem_set_ne (Ne.symm hjl)] at hxc
        have hj' : j < tl.length := by simpa [List.length_set] using hj
        exact List.mem_flatten.mpr ⟨tl[j]'hj', List.getElem_mem hj', hxc⟩
    refine ⟨List.nodup_append.mpr ⟨hnd.1, hnd_tl, fun a ha b hb => hnd.2.2 a ha b (hsub b hb)⟩, ?_⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · have hw_tl : w ∈ tl.flatten := by
        have heq : tl[l]'hl' = pre ++ w :: suf' := by
          rwa [List.getElem?_eq_getElem hl', Option.getD_some] at hsp
        exact List.mem_flatten.mpr ⟨tl[l]'hl', List.getElem_mem hl', by rw [heq]; simp⟩
      exact hnd.2.2 w h1 w hw_tl rfl
    · exact hnot_tl h2

private structure D7dClausePermRes (scra scr' : List (BitVec 32))
    (cid : Nat) (other repl : BitVec 32) : Prop where
  buf : FidK6BufOk scr'
  cl : DefK6ClausesOk scr'
  units : DefK6UnitsOk scr'
  trail : DefK6TrailOk scr'
  flags : DefK6FlagsClean scr'
  orig : DefK6OrigPres scra scr'
  sz_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, dk6Sz scr' c = dk6Sz scra c
  lit_oth : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, c ≠ cid →
    ∀ k < dk6Sz scra c, dk6Lit scr' c k = dk6Lit scra c k
  l0 : dk6Lit scr' cid 0 = other.toNat
  l1 : dk6Lit scr' cid 1 = repl.toNat

private theorem d7d_clause_perm_ok {scra scr' : List (BitVec 32)}
    {mv flit other repl ri off sz : BitVec 32} {cid : Nat}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hinv : DefK6Inv scra) (hcid_lt : cid < (scra[fkhNc]?.getD 0#32).toNat)
    (hsz2 : 2 ≤ dk6Sz scra cid)
    (hoff : off = scra[4224 + 29 * mv.toNat + cid]?.getD 0#32)
    (hsz : sz = scra[4224 + 33 * mv.toNat + cid]?.getD 0#32 &&& 0xFFFF#32)
    (hoth_is : (other.toNat = dk6Lit scra cid 1 ∧ flit.toNat = dk6Lit scra cid 0) ∨
      (other.toNat = dk6Lit scra cid 0 ∧ flit.toNat = dk6Lit scra cid 1))
    (hri_ge : 2 ≤ ri.toNat) (hri_lt : ri.toNat < sz.toNat)
    (hrepl_eq : repl = scra[4224 + 47 * mv.toNat + off.toNat + ri.toNat]?.getD 0#32)
    (hlen : scr'.length = scra.length)
    (hpres : ∀ idx < scra.length,
      (idx < 4224 + 11 * mv.toNat ∨
        (4224 + 29 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
        (4224 + 47 * mv.toNat ≤ idx ∧
          idx ≠ 4224 + 47 * mv.toNat + off.toNat ∧
          idx ≠ 4224 + 47 * mv.toNat + off.toNat + 1 ∧
          idx ≠ 4224 + 47 * mv.toNat + off.toNat + ri.toNat)) →
      scr'[idx]? = scra[idx]?)
    (har0 : scr'[4224 + 47 * mv.toNat + off.toNat]?.getD 0#32 = other)
    (har1 : scr'[4224 + 47 * mv.toNat + off.toNat + 1]?.getD 0#32 = repl)
    (harri : scr'[4224 + 47 * mv.toNat + off.toNat + ri.toNat]?.getD 0#32 = flit) :
    D7dClausePermRes scra scr' cid other repl := by
  have hok := hinv.1
  have hmv_lo := fidK6BufOk_mv_lo hok; have hfit := fidK6BufOk_fit hok
  have hnc_le := hok.2.2.2.2.1; have hnv_le := hinv.2.1.1; have hal_le := hok.2.2.2.2.2.1
  rw [hmv_eq] at hmv_lo hfit hnc_le hnv_le
  have hsz_dk : dk6Sz scra cid = sz.toNat := by dsimp only [dk6Sz, dk6Meta]; rw [hmv_eq, ← hsz]
  have hoff_dk : dk6Off scra cid = off.toNat := by dsimp only [dk6Off]; rw [hmv_eq, ← hoff]
  have hpr_lo : ∀ idx < 4224 + 11 * mv.toNat, scr'[idx]? = scra[idx]? :=
    fun idx hi => hpres idx (by omega) (Or.inl hi)
  have hmv' : scr'[fkhMaxV]? = scra[fkhMaxV]? := hpr_lo fkhMaxV (by unfold fkhMaxV; omega)
  have hnv' : scr'[fkhNv]? = scra[fkhNv]? := hpr_lo fkhNv (by unfold fkhNv; omega)
  have hnc' : scr'[fkhNc]? = scra[fkhNc]? := hpr_lo fkhNc (by unfold fkhNc; omega)
  have honc' : scr'[fkhOrigNc]? = scra[fkhOrigNc]? := hpr_lo fkhOrigNc (by unfold fkhOrigNc; omega)
  have hal' : scr'[fkhAlen]? = scra[fkhAlen]? := hpr_lo fkhAlen (by unfold fkhAlen; omega)
  have hcl_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? =
        scra[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr'[4224 + 33 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? =
        scra[4224 + 33 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr'[4224 + 37 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? =
        scra[4224 + 37 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? := fun c hc => by
    rw [hmv_eq]
    exact ⟨hpres _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)),
      hpres _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)),
      hpres _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
  have hsz_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, dk6Sz scr' c = dk6Sz scra c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv', (hcl_eq c hc).2.1]
  have hoff_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, dk6Off scr' c = dk6Off scra c :=
    fun c hc => by dsimp only [dk6Off]; rw [hmv', (hcl_eq c hc).1]
  have hbuf' : FidK6BufOk scr' :=
    fidK6BufOk_of_pres hok hlen hmv' hnc' hal' (hpr_lo fkhAcap (by unfold fkhAcap; omega))
      fun c hc => ⟨(hcl_eq c hc).1, by rw [(hcl_eq c hc).2.1], by rw [(hcl_eq c hc).2.1],
        (hcl_eq c hc).2.2⟩
  have hrepl_dk : repl.toNat = dk6Lit scra cid ri.toNat := by
    dsimp only [dk6Lit]; rw [hmv_eq, hoff_dk, ← hrepl_eq]
  have hdisj_c : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, c ≠ cid →
      ∀ k < dk6End scra c - dk6Off scra c,
        dk6Off scra c + k ≠ off.toNat ∧ dk6Off scra c + k ≠ off.toNat + 1 ∧
        dk6Off scra c + k ≠ off.toNat + ri.toNat := fun c hc hne k hk => by
    have hnd := hinv.2.1.2.2.2
    have hdisj : dk6End scra c ≤ dk6Off scra cid ∨ dk6End scra cid ≤ dk6Off scra c := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (hnd c cid hlt hcid_lt)
      · exact Or.inr (hnd cid c hgt hc)
    have hle_end : off.toNat + sz.toNat ≤ dk6End scra cid := by
      dsimp only [dk6End]; rw [hoff_dk, hsz_dk]; split <;> omega
    rw [hoff_dk] at hdisj; omega
  have hlit_other_c : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, c ≠ cid →
      ∀ k < dk6Sz scra c, dk6Lit scr' c k = dk6Lit scra c k := fun c hc hne k hk => by
    have hlt_c := (hinv.2.1.2.2.1 c hc).1
    have hkd : k < dk6End scra c - dk6Off scra c := by unfold dk6End at *; split <;> omega
    have hdj := hdisj_c c hc hne k hkd
    have hfit_k : dk6Off scra c + k < (scra[fkhAlen]?.getD 0#32).toNat := by
      unfold dk6End at hlt_c; split at hlt_c <;> omega
    dsimp only [dk6Lit]; rw [hmv', hmv_eq, hoff_eq c hc]
    rw [hpres _ (by omega) (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩))]
  have hant_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, dk6IsLrn scra c →
      ∀ j < dk6Aux scra c, dk6Ant scr' c j = dk6Ant scra c j := fun c hc hlrn j hj => by
    have hlt_c := (hinv.2.1.2.2.1 c hc).1
    have hfit_j : dk6Off scra c + dk6Sz scra c + j < (scra[fkhAlen]?.getD 0#32).toNat := by
      unfold dk6End at hlt_c; split at hlt_c
      · omega
      · exact absurd hlrn (by assumption)
    dsimp only [dk6Ant]; rw [hmv', hmv_eq, hoff_eq c hc, hsz_eq c hc]
    by_cases hceq : c = cid
    · subst hceq; rw [hoff_dk, hsz_dk]
      rw [hpres _ (by omega) (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩))]
    · have hdj := hdisj_c c hc hceq (dk6Sz scra c + j) (by
        unfold dk6End; split
        · omega
        · exact absurd hlrn (by assumption))
      rw [hpres _ (by omega) (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩))]
  have hcid_l0 : dk6Lit scr' cid 0 = other.toNat := by
    dsimp only [dk6Lit]; rw [hmv', hmv_eq, hoff_eq _ hcid_lt, hoff_dk, Nat.add_zero, har0]
  have hcid_l1 : dk6Lit scr' cid 1 = repl.toNat := by
    dsimp only [dk6Lit]; rw [hmv', hmv_eq, hoff_eq _ hcid_lt, hoff_dk, har1]
  have hcid_lri : dk6Lit scr' cid ri.toNat = flit.toNat := by
    dsimp only [dk6Lit]; rw [hmv', hmv_eq, hoff_eq _ hcid_lt, hoff_dk, harri]
  have hcid_loth : ∀ k < dk6Sz scra cid, k ≠ 0 → k ≠ 1 → k ≠ ri.toNat →
      dk6Lit scr' cid k = dk6Lit scra cid k := fun k hk h0 h1 hri => by
    have hlt_c := (hinv.2.1.2.2.1 cid hcid_lt).1
    have hfit_k : off.toNat + k < (scra[fkhAlen]?.getD 0#32).toNat := by
      unfold dk6End at hlt_c; rw [hoff_dk, hsz_dk] at hlt_c; split at hlt_c <;> omega
    dsimp only [dk6Lit]; rw [hmv', hmv_eq, hoff_eq _ hcid_lt, hoff_dk]
    rw [hpres _ (by omega) (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩))]
  have hcid_perm_fwd : ∀ k < dk6Sz scra cid,
      ∃ k' < dk6Sz scr' cid, dk6Lit scr' cid k' = dk6Lit scra cid k := by
    intro k hk; rw [hsz_eq _ hcid_lt]
    by_cases h0 : k = 0
    · subst h0; rcases hoth_is with ⟨_, hf0⟩ | ⟨ho0, _⟩
      · exact ⟨ri.toNat, by omega, by rw [hcid_lri, hf0]⟩
      · exact ⟨0, by omega, by rw [hcid_l0, ho0]⟩
    · by_cases h1 : k = 1
      · subst h1; rcases hoth_is with ⟨ho1, _⟩ | ⟨_, hf1⟩
        · exact ⟨0, by omega, by rw [hcid_l0, ho1]⟩
        · exact ⟨ri.toNat, by omega, by rw [hcid_lri, hf1]⟩
      · by_cases hri : k = ri.toNat
        · subst hri; exact ⟨1, by omega, by rw [hcid_l1, hrepl_dk]⟩
        · exact ⟨k, hk, hcid_loth k hk h0 h1 hri⟩
  have hcid_perm_bwd : ∀ k' < dk6Sz scr' cid,
      ∃ k < dk6Sz scra cid, dk6Lit scra cid k = dk6Lit scr' cid k' := by
    intro k' hk'; rw [hsz_eq _ hcid_lt] at hk'
    by_cases h0 : k' = 0
    · subst h0; rw [hcid_l0]; rcases hoth_is with ⟨ho1, _⟩ | ⟨ho0, _⟩
      · exact ⟨1, by omega, ho1.symm⟩
      · exact ⟨0, by omega, ho0.symm⟩
    · by_cases h1 : k' = 1
      · subst h1; rw [hcid_l1]; exact ⟨ri.toNat, by omega, hrepl_dk.symm⟩
      · by_cases hri : k' = ri.toNat
        · subst hri; rw [hcid_lri]; rcases hoth_is with ⟨_, hf0⟩ | ⟨_, hf1⟩
          · exact ⟨0, by omega, hf0.symm⟩
          · exact ⟨1, by omega, hf1.symm⟩
        · exact ⟨k', hk', (hcid_loth k' hk' h0 h1 hri).symm⟩
  have hsat_iff : ∀ β c, c < (scra[fkhNc]?.getD 0#32).toNat →
      (dk6Sat β scr' c ↔ dk6Sat β scra c) := fun β c hc => by
    by_cases hceq : c = cid
    · subst hceq
      constructor
      · rintro ⟨k', hk', hsat⟩
        obtain ⟨k, hk, heq⟩ := hcid_perm_bwd k' hk'; exact ⟨k, hk, heq.symm ▸ hsat⟩
      · rintro ⟨k, hk, hsat⟩
        obtain ⟨k', hk', heq⟩ := hcid_perm_fwd k hk; exact ⟨k', hk', heq.symm ▸ hsat⟩
    · constructor
      · rintro ⟨k, hk, hsat⟩; rw [hsz_eq c hc] at hk
        rw [hlit_other_c c hc hceq k hk] at hsat; exact ⟨k, hk, hsat⟩
      · rintro ⟨k, hk, hsat⟩
        exact ⟨k, by rw [hsz_eq c hc]; exact hk,
          by rw [hlit_other_c c hc hceq k hk]; exact hsat⟩
  have hcl' : DefK6ClausesOk scr' := by
    have hcl0 := hinv.2.1
    refine ⟨by rw [hnv', hmv']; exact hcl0.1, by rw [honc', hnc']; exact hcl0.2.1,
      fun c hc => ?_, fun a b hab hb => ?_⟩
    · rw [hnc'] at hc; have hc0 := hcl0.2.2.1 c hc
      have hlrn_iff : dk6IsLrn scr' c ↔ dk6IsLrn scra c := by
        dsimp only [dk6IsLrn, dk6Meta]; rw [hmv', (hcl_eq c hc).2.1]
      have haux_eq : dk6Aux scr' c = dk6Aux scra c := by
        dsimp only [dk6Aux]; rw [hmv', (hcl_eq c hc).2.2]
      have hend_eq : dk6End scr' c = dk6End scra c := by
        dsimp only [dk6End]; rw [hoff_eq c hc, hsz_eq c hc, haux_eq]
        split <;> split
        · rfl
        · exact absurd (hlrn_iff.mp (by assumption)) (by assumption)
        · exact absurd (hlrn_iff.mpr (by assumption)) (by assumption)
        · rfl
      refine ⟨by rw [hend_eq, hal']; exact hc0.1, fun k hk => ?_,
        by rw [honc']; exact hc0.2.2.1.trans (not_congr hlrn_iff).symm, fun hlrn => ?_⟩
      · rw [hnv']
        by_cases hceq : c = cid
        · subst hceq; obtain ⟨k0, hk0, heq⟩ := hcid_perm_bwd k hk; rw [← heq]; exact hc0.2.1 k0 hk0
        · rw [hsz_eq c hc] at hk; rw [hlit_other_c c hc hceq k hk]; exact hc0.2.1 k hk
      · have hlrn0 := hlrn_iff.mp hlrn; have hlr := hc0.2.2.2 hlrn0
        refine ⟨fun j hj => by rw [haux_eq] at hj; rw [hant_eq c hc hlrn0 j hj]; exact hlr.1 j hj,
          fun β hant => (hsat_iff β c hc).mpr (hlr.2 β fun j hj => by
            have hlt_a := hlr.1 j hj
            have h1 := hant j (by rw [haux_eq]; exact hj)
            rw [hant_eq c hc hlrn0 j hj] at h1
            exact (hsat_iff β _ (Nat.lt_trans hlt_a hc)).mp h1)⟩
    · rw [hnc'] at hb
      have haux_eq : dk6Aux scr' a = dk6Aux scra a := by
        dsimp only [dk6Aux]; rw [hmv', (hcl_eq a (Nat.lt_trans hab hb)).2.2]
      have hlrn_iff : dk6IsLrn scr' a ↔ dk6IsLrn scra a := by
        dsimp only [dk6IsLrn, dk6Meta]; rw [hmv', (hcl_eq a (Nat.lt_trans hab hb)).2.1]
      have hend_eq : dk6End scr' a = dk6End scra a := by
        dsimp only [dk6End]
        rw [hoff_eq a (Nat.lt_trans hab hb), hsz_eq a (Nat.lt_trans hab hb), haux_eq]
        split <;> split
        · rfl
        · exact absurd (hlrn_iff.mp (by assumption)) (by assumption)
        · exact absurd (hlrn_iff.mpr (by assumption)) (by assumption)
        · rfl
      rw [hend_eq, hoff_eq b hb]; exact hcl0.2.2.2 a b hab hb
  have hu' : DefK6UnitsOk scr' :=
    dk6_units_congr hmv' (by rw [hnc']; exact Nat.le_refl _)
      (hpr_lo fkhNunits (by unfold fkhNunits; omega))
      (fun ui hui => by
        have := hinv.2.2.1.1; rw [hmv_eq] at this ⊢
        exact hpres _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      (fun c hc => by rw [(hcl_eq c hc).2.1]) hinv.2.2.1
  have htr' : DefK6TrailOk scr' :=
    dk6_trail_congr hmv' hnv' (by rw [hnc']; exact Nat.le_refl _)
      (hpr_lo fkhLvl (by unfold fkhLvl; omega))
      (hpr_lo fkhTrlEnd (by unfold fkhTrlEnd; omega))
      (hpr_lo fkhIncons (by unfold fkhIncons; omega))
      (fun v hv => by rw [hmv_eq]; exact ⟨hpr_lo _ (by omega), hpr_lo _ (by omega)⟩)
      (fun i hi => by have := hinv.2.2.2.2.1.1; rw [hmv_eq]; exact hpr_lo _ (by omega))
      (fun l hl => by rw [hmv_eq]; exact hpr_lo _ (by omega))
      (fun c hc => ⟨hsz_eq c hc,
        fun j hj => by
          by_cases hceq : c = cid
          · subst hceq
            obtain ⟨k, hk, heq⟩ := hcid_perm_bwd j (by rw [hsz_eq _ hcid_lt]; exact hj)
            exact ⟨k, hk, heq.symm⟩
          · exact ⟨j, hj, hlit_other_c c hc hceq j hj⟩,
        fun l ⟨m, hm, hlm⟩ => by
          by_cases hceq : c = cid
          · subst hceq; obtain ⟨k', hk', heq⟩ := hcid_perm_fwd m hm
            exact ⟨k', hk', heq.trans hlm⟩
          · exact ⟨m, by rw [hsz_eq c hc]; exact hm,
              by rw [hlit_other_c c hc hceq m hm]; exact hlm⟩⟩)
      hinv.2.2.2.2.1
  have hfl' : DefK6FlagsClean scr' :=
    dk6_flagsClean_congr hmv' hnv' (fun v hv => by rw [hmv_eq, hpr_lo _ (by omega)])
      hinv.2.2.2.2.2
  have horig_ab : DefK6OrigPres scra scr' :=
    ⟨honc', hmv', fun c hc => by
      have hcc : c < (scra[fkhNc]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hc hinv.2.1.2.1
      refine ⟨by dsimp only [dk6Aux]; rw [hmv', (hcl_eq c hcc).2.2], hsz_eq c hcc, fun k hk => ?_⟩
      by_cases hceq : c = cid
      · subst hceq; exact hcid_perm_fwd k hk
      · exact ⟨k, by rw [hsz_eq c hcc]; exact hk, hlit_other_c c hcc hceq k hk⟩⟩
  exact ⟨hbuf', hcl', hu', htr', hfl', horig_ab, hsz_eq, hlit_other_c, hcid_l0, hcid_l1⟩

private theorem propWatchSem_d7d_replace {scr0 scra scr' : List (BitVec 32)}
    {mv nc0 flit prev w nxt other repl ri off sz : BitVec 32}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hnc0_le : nc0.toNat ≤ 4 * mv.toNat)
    (hflit : flit.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hw_lt : w.toNat < 2 * nc0.toNat)
    (hnxt : nxt = scra[4224 + 13 * mv.toNat + w.toNat]?.getD 0#32)
    (hoff : off = scra[4224 + 29 * mv.toNat + w.toNat / 2]?.getD 0#32)
    (hsz : sz = scra[4224 + 33 * mv.toNat + w.toNat / 2]?.getD 0#32 &&& 0xFFFF#32)
    (hoth_eq : other = BitVec.ofNat 32 (dk6Lit scra (w.toNat / 2) 0) ^^^
      BitVec.ofNat 32 (dk6Lit scra (w.toNat / 2) 1) ^^^ flit)
    (hother_lt : other.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hri_ge : 2 ≤ ri.toNat) (hri_lt : ri.toNat < sz.toNat)
    (hrepl_eq : repl = scra[4224 + 47 * mv.toNat + off.toNat + ri.toNat]?.getD 0#32)
    (hrepl_lt : repl.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hrepl_nf : scra[4224 + 9 * mv.toNat + repl.toNat]?.getD 0#32 ≠ 2#32)
    (hsem : PropWatchSem scr0 scra mv nc0 flit prev w)
    (hlen : scr'.length = scra.length)
    (hpres : ∀ idx < scra.length,
      (idx < 4224 + 11 * mv.toNat ∨
        (4224 + 29 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
        (4224 + 47 * mv.toNat ≤ idx ∧ idx ≠ 4224 + 47 * mv.toNat + off.toNat ∧
          idx ≠ 4224 + 47 * mv.toNat + off.toNat + 1 ∧
          idx ≠ 4224 + 47 * mv.toNat + off.toNat + ri.toNat)) →
      scr'[idx]? = scra[idx]?)
    (har0 : scr'[4224 + 47 * mv.toNat + off.toNat]?.getD 0#32 = other)
    (har1 : scr'[4224 + 47 * mv.toNat + off.toNat + 1]?.getD 0#32 = repl)
    (harri : scr'[4224 + 47 * mv.toNat + off.toNat + ri.toNat]?.getD 0#32 = flit)
    (hwhead_eq : ∀ l < 2 * (scra[fkhNv]?.getD 0#32).toNat,
      if l = repl.toNat then
        if 8 * mv.toNat ≤ (scra[4224 + 45 * mv.toNat + repl.toNat]?.getD 0#32).toNat then
          scr'[4224 + 11 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = w
        else scr'[4224 + 11 * mv.toNat + l]? = scra[4224 + 11 * mv.toNat + l]?
      else if l = flit.toNat ∧ 2 * nc0.toNat ≤ prev.toNat then
        scr'[4224 + 11 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = nxt
      else scr'[4224 + 11 * mv.toNat + l]? = scra[4224 + 11 * mv.toNat + l]?)
    (hwtail_eq : ∀ l < 2 * (scra[fkhNv]?.getD 0#32).toNat,
      if l = repl.toNat then
        scr'[4224 + 45 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = w
      else if l = flit.toNat ∧ scra[4224 + 45 * mv.toNat + flit.toNat]?.getD 0#32 = w then
        scr'[4224 + 45 * mv.toNat + l]?.getD 0xFFFFFFFF#32 =
          (if 2 * nc0.toNat ≤ prev.toNat then 0xFFFFFFFF#32 else prev)
      else scr'[4224 + 45 * mv.toNat + l]? = scra[4224 + 45 * mv.toNat + l]?)
    (hwnext_eq : ∀ u < 8 * mv.toNat,
      if (scra[4224 + 45 * mv.toNat + repl.toNat]?.getD 0#32).toNat < 8 * mv.toNat ∧
          u = (scra[4224 + 45 * mv.toNat + repl.toNat]?.getD 0#32).toNat then
        scr'[4224 + 13 * mv.toNat + u]?.getD 0xFFFFFFFF#32 = w
      else if u = w.toNat then
        scr'[4224 + 13 * mv.toNat + u]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
      else if prev.toNat < 2 * nc0.toNat ∧ u = prev.toNat then
        scr'[4224 + 13 * mv.toNat + u]?.getD 0xFFFFFFFF#32 = nxt
      else scr'[4224 + 13 * mv.toNat + u]? = scra[4224 + 13 * mv.toNat + u]?)
    (hwblk_eq : ∀ u < 8 * mv.toNat,
      if u = w.toNat then scr'[4224 + 21 * mv.toNat + u]?.getD 0#32 = other
      else scr'[4224 + 21 * mv.toNat + u]? = scra[4224 + 21 * mv.toNat + u]?) :
    PropWatchSem scr0 scr' mv nc0 flit prev nxt := by
  rcases hsem.ex with ⟨chains, pre, suf, hsem⟩
  have hok := hsem.inv.1; have hmv_lo := fidK6BufOk_mv_lo hok; have hfit := fidK6BufOk_fit hok
  have hnc_le := hok.2.2.2.2.1; have hnv_le := hsem.inv.2.1.1
  rw [hmv_eq] at hmv_lo hfit hnc_le hnv_le
  obtain ⟨suf', hsuf, hrest, hw_mem⟩ := propWatchSemWith_cons hmv_eq hmv_hi hnc0_le hw_lt hsem
  have hwinfo := hsem.w_ok.2.2.2.1 flit.toNat hflit w.toNat hw_mem
  have hcid_lt : w.toNat / 2 < (scra[fkhNc]?.getD 0#32).toNat := by omega
  have hrepl_ne_flit : repl.toNat ≠ flit.toNat := fun heq => hrepl_nf (heq ▸ hsem.flit_false)
  have hsz_dk : dk6Sz scra (w.toNat / 2) = sz.toNat := by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv_eq, ← hsz]
  have hpr_lo : ∀ idx < 4224 + 11 * mv.toNat, scr'[idx]? = scra[idx]? :=
    fun idx hi => hpres idx (by omega) (Or.inl hi)
  have hmv' : scr'[fkhMaxV]? = scra[fkhMaxV]? := hpr_lo fkhMaxV (by unfold fkhMaxV; omega)
  have hnv' : scr'[fkhNv]? = scra[fkhNv]? := hpr_lo fkhNv (by unfold fkhNv; omega)
  have hnc' : scr'[fkhNc]? = scra[fkhNc]? := hpr_lo fkhNc (by unfold fkhNc; omega)
  have hl0_lt := (hsem.inv.2.1.2.2.1 (w.toNat / 2) hcid_lt).2.1 0 (by omega)
  have hl1_lt := (hsem.inv.2.1.2.2.1 (w.toNat / 2) hcid_lt).2.1 1 (by omega)
  have hfl_bv : flit = BitVec.ofNat 32 (dk6Lit scra (w.toNat / 2) 0) ∨
      flit = BitVec.ofNat 32 (dk6Lit scra (w.toNat / 2) 1) := by
    rcases hwinfo.2.2.1 with h0 | h1
    · left; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h0
    · right; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h1
  have hpair := bv32_xor_other hfl_bv; rw [← hoth_eq] at hpair
  have hoth_is :
      (other.toNat = dk6Lit scra (w.toNat / 2) 1 ∧ flit.toNat = dk6Lit scra (w.toNat / 2) 0) ∨
      (other.toNat = dk6Lit scra (w.toNat / 2) 0 ∧ flit.toNat = dk6Lit scra (w.toNat / 2) 1) := by
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
        by rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩
    · exact Or.inr ⟨by rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
        by rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩
  have hcp := d7d_clause_perm_ok hmv_eq hmv_hi hsem.inv hcid_lt hwinfo.2.1 hoff hsz hoth_is
    hri_ge hri_lt hrepl_eq hlen hpres har0 har1 harri
  have hsz_eq := hcp.sz_eq; have hlit_other_c := hcp.lit_oth
  have hcid_l0 := hcp.l0; have hcid_l1 := hcp.l1
  have hbuf' := hcp.buf; have hcl' := hcp.cl; have hu' := hcp.units
  have htr' := hcp.trail; have hfl' := hcp.flags; have horig_ab := hcp.orig
  -- Watch lists: unlink `w` from `flit`, append `w` to `repl`
  have hflit_ch : flit.toNat < chains.length := by rw [hsem.w_ok.1]; exact hflit
  have hrepl_ch : repl.toNat < chains.length := by rw [hsem.w_ok.1]; exact hrepl_lt
  let chains1 := chains.set flit.toNat (pre ++ suf')
  have ⟨hnd1, hnot_w1⟩ := dk6_chains_flatten_unlink (pre := pre) (suf' := suf') (w := w.toNat)
    hflit_ch hsem.w_ok.2.1 (by rw [hsem.split, hsuf])
  have hrepl_ch1 : repl.toNat < chains1.length := by rw [List.length_set]; exact hrepl_ch
  have hch1_repl : chains1[repl.toNat]?.getD [] = chains[repl.toNat]?.getD [] := by
    dsimp only [chains1]; rw [List.getElem?_set_ne hrepl_ne_flit.symm]
  let chains2 := chains1.set repl.toNat (chains1[repl.toNat]?.getD [] ++ [w.toNat])
  have hnd2 : chains2.flatten.Nodup := dk6_chains_flatten_nodup_append hrepl_ch1 hnd1 hnot_w1
  have hch2_len : chains2.length = 2 * (scra[fkhNv]?.getD 0#32).toNat := by
    dsimp only [chains2, chains1]; rw [List.length_set, List.length_set, hsem.w_ok.1]
  have hch2_flit : chains2[flit.toNat]?.getD [] = pre ++ suf' := by
    dsimp only [chains2, chains1]
    rw [List.getElem?_set_ne hrepl_ne_flit, List.getElem?_set_self hflit_ch, Option.getD_some]
  have hch2_repl : chains2[repl.toNat]?.getD [] = chains[repl.toNat]?.getD [] ++ [w.toNat] := by
    dsimp only [chains2]; rw [List.getElem?_set_self hrepl_ch1, Option.getD_some, hch1_repl]
  have hch2_oth : ∀ l, l ≠ flit.toNat → l ≠ repl.toNat →
      chains2[l]?.getD [] = chains[l]?.getD [] := fun l h1 h2 => by
    dsimp only [chains2, chains1]
    rw [List.getElem?_set_ne (Ne.symm h2), List.getElem?_set_ne (Ne.symm h1)]
  -- Tail of repl
  have hrepl_info := hsem.w_ok.2.2.1 repl.toNat hrepl_lt; rw [hmv_eq] at hrepl_info
  have hwt_repl_4224 : 4224 + 45 * mv.toNat + repl.toNat < scra.length := by omega
  have hwt_repl_gd : scra[4224 + 45 * mv.toNat + repl.toNat]?.getD 0xFFFFFFFF#32 =
      scra[4224 + 45 * mv.toNat + repl.toNat]?.getD 0#32 := by
    rw [List.getElem?_eq_getElem hwt_repl_4224]; rfl
  let tr := scra[4224 + 45 * mv.toNat + repl.toNat]?.getD 0#32
  have htr_spec : tr = match (chains[repl.toNat]?.getD []).getLast? with
      | none => 0xFFFFFFFF#32 | some t => BitVec.ofNat 32 t := by
    dsimp only [tr]; rw [← hwt_repl_gd]; exact hrepl_info.2
  have htr_mem_repl : tr.toNat < 8 * mv.toNat → tr.toNat ∈ chains[repl.toNat]?.getD [] := by
    intro htr_lt
    cases hgl : (chains[repl.toNat]?.getD []).getLast? with
    | none =>
      rw [hgl] at htr_spec; rw [htr_spec] at htr_lt
      change 4294967295 < 8 * mv.toNat at htr_lt; omega
    | some t =>
      have ht_mem := List.mem_of_getLast? hgl
      have ht_lt := (hsem.w_ok.2.2.2.1 repl.toNat hrepl_lt t ht_mem).1
      rw [hgl] at htr_spec
      rw [htr_spec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ht_mem
  have htr_not_flit : tr.toNat < 8 * mv.toNat →
      ∀ u ∈ chains[flit.toNat]?.getD [], u ≠ tr.toNat := fun htr_lt u hu heq =>
    dk6_chains_disjoint_at hrepl_ch hflit_ch hrepl_ne_flit hsem.w_ok.2.1
      (htr_mem_repl htr_lt) (heq ▸ hu)
  have htr_ne_w : tr.toNat < 8 * mv.toNat → tr.toNat ≠ w.toNat :=
    fun hlt heq => htr_not_flit hlt w.toNat hw_mem heq.symm
  have hprev_in_flit : prev.toNat < 2 * nc0.toNat → prev.toNat ∈ pre := fun hplt =>
    hsem.prev_ok.elim (fun ⟨_, hge⟩ => by omega) (fun ⟨_, hgl, _⟩ => List.mem_of_getLast? hgl)
  have hflit_nd : (pre ++ w.toNat :: suf').Nodup := by
    rw [← hsuf, ← hsem.split]; exact dk6_chains_nodup_at hflit_ch hsem.w_ok.2.1
  have hprev_ne_w : prev.toNat < 2 * nc0.toNat → prev.toNat ≠ w.toNat := fun hplt heq => by
    have hp := hprev_in_flit hplt
    exact (List.nodup_append.mp hflit_nd).2.2 prev.toNat hp w.toNat (List.mem_cons_self ..) heq
  have hprev_not_repl : prev.toNat < 2 * nc0.toNat →
      ∀ u ∈ chains[repl.toNat]?.getD [], u ≠ prev.toNat :=
    fun hplt u hu heq =>
      dk6_chains_disjoint_at hrepl_ch hflit_ch hrepl_ne_flit hsem.w_ok.2.1 hu
        (by rw [hsem.split, hsuf]; exact List.mem_append_left _ (heq ▸ hprev_in_flit hplt))
  -- Verify DefK6WatchesOkWith scr' chains2
  have hoth_nobin : (other &&& 0x80000000#32) = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 from rfl,
      show (0#32 : BitVec 32).toNat = 0 from rfl]
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hk : 31 = k
    · subst hk; simp [Nat.testBit_lt_two_pow (show other.toNat < 2 ^ 31 by omega)]
    · simp [hk]
  have hw_ok' : DefK6WatchesOkWith scr' chains2 := by
    have hmem2_old : ∀ {li u}, li < 2 * (scra[fkhNv]?.getD 0#32).toNat →
        u ∈ chains2[li]?.getD [] → u ≠ w.toNat → u ∈ chains[li]?.getD [] :=
      fun {li u} _ hu huw => by
        by_cases hlr : li = repl.toNat
        · subst hlr; rw [hch2_repl] at hu
          rcases List.mem_append.mp hu with h1 | h2
          · exact h1
          · simp only [List.mem_singleton] at h2; exact absurd h2 huw
        · by_cases hlf : li = flit.toNat
          · subst hlf; rw [hch2_flit] at hu; rw [hsem.split, hsuf]
            rcases List.mem_append.mp hu with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
          · rwa [hch2_oth li hlf hlr] at hu
    have hother_of_pair : ∀ {li u}, li < 2 * (scra[fkhNv]?.getD 0#32).toNat →
        u ∈ chains[li]?.getD [] → u ≠ w.toNat → u / 2 = w.toNat / 2 → li = other.toNat :=
      fun {li u} hli hu huw hdiv => by
        have hp := hsem.w_ok.2.2.2.2 flit.toNat hflit li hli w.toNat hw_mem u hu huw.symm hdiv.symm
        rcases hoth_is with ⟨ho1, hf0⟩ | ⟨ho0, hf1⟩
        · rcases hp with ⟨_, hl1⟩ | ⟨hf1', hl0⟩
          · rw [hl1, ← ho1]
          · rw [hl0, ← hf0, hf1', ← ho1]
        · rcases hp with ⟨hf0', hl1⟩ | ⟨_, hl0⟩
          · rw [hl1, ← hf1, hf0', ← ho0]
          · rw [hl0, ← ho0]
    refine ⟨by rw [hnv']; exact hch2_len, hnd2, fun l hl => ?_, fun l hl u hu => ?_,
      fun l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne hdiv => ?_⟩
    · rw [hnv'] at hl; rw [hmv', hmv_eq]
      have hwh := hwhead_eq l hl; have hwt := hwtail_eq l hl
      by_cases hlr : l = repl.toNat
      · subst hlr; rw [hch2_repl]
        simp only [ite_true] at hwh hwt
        refine ⟨?_, by rw [hwt]; simp⟩
        cases hch_r : chains[repl.toNat]?.getD [] with
        | nil =>
          rw [hch_r] at htr_spec
          have hge : 8 * mv.toNat ≤ tr.toNat := by
            rw [htr_spec]; show 8 * mv.toNat ≤ 4294967295; omega
          dsimp only [tr] at hge; simp only [hge, ite_true] at hwh
          rw [hwh]; simp only [List.nil_append]
          have hw8 : w.toNat < 8 * mv.toNat := by omega
          have hw_bv : w = BitVec.ofNat 32 w.toNat :=
            BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt])
          have hch_w : DefK6WChain scr' mv.toNat (BitVec.ofNat 32 w.toNat) [w.toNat] := by
            refine DefK6WChain.cons hw8 ?_
            have hwn_w := hwnext_eq w.toNat (by omega)
            have hnot_tr : ¬ (tr.toNat < 8 * mv.toNat ∧ w.toNat = tr.toNat) := by
              dsimp only [tr]; omega
            dsimp only [tr] at hnot_tr
            simp only [hnot_tr, ite_false, ite_true] at hwn_w
            rw [hwn_w]; exact .nil
          rwa [← hw_bv] at hch_w
        | cons r0 rs =>
          rw [hch_r] at htr_spec hrepl_info
          cases hgl : (r0 :: rs).getLast? with
          | none => simp at hgl
          | some t =>
            rw [hgl] at htr_spec
            have ht_mem : t ∈ chains[repl.toNat]?.getD [] := by
              rw [hch_r]; exact List.mem_of_getLast? hgl
            have ht_lt : t < 2 * (scra[fkhNc]?.getD 0#32).toNat :=
              (hsem.w_ok.2.2.2.1 repl.toNat hrepl_lt t ht_mem).1
            have htr_eq : tr.toNat = t := by
              rw [htr_spec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hlt_tr : ¬ 8 * mv.toNat ≤ tr.toNat := by omega
            dsimp only [tr] at hlt_tr; simp only [hlt_tr, ite_false] at hwh; rw [hwh]
            refine dk6_wchain_append (w := w.toNat) (by omega)
              (by rw [← hch_r]; exact dk6_chains_nodup_at hrepl_ch hsem.w_ok.2.1)
              (fun hm => dk6_chains_disjoint_at hrepl_ch hflit_ch hrepl_ne_flit hsem.w_ok.2.1
                (hch_r ▸ hm) hw_mem)
              (by
                have h1 := hwnext_eq w.toNat (by omega)
                have hnot_tr : ¬ (tr.toNat < 8 * mv.toNat ∧ w.toNat = tr.toNat) := fun ⟨hlt, heq⟩ =>
                  htr_ne_w hlt heq.symm
                dsimp only [tr] at hnot_tr
                simp only [hnot_tr, ite_false, ite_true] at h1; exact h1)
              (fun t' ht' => by
                rw [hgl, Option.some.injEq] at ht'; subst ht'
                have h1 := hwnext_eq t (by omega)
                have ht_8 : t < 8 * mv.toNat := by omega
                dsimp only [tr] at htr_eq
                simp only [htr_eq, ht_8, and_self, ite_true] at h1
                rw [h1]; apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
              (fun u hu hne_gl => by
                have hu_lt : u < 2 * (scra[fkhNc]?.getD 0#32).toNat :=
                  (hsem.w_ok.2.2.2.1 repl.toNat hrepl_lt u (hch_r ▸ hu)).1
                have huw : u ≠ w.toNat := fun heq =>
                  dk6_chains_disjoint_at hrepl_ch hflit_ch hrepl_ne_flit hsem.w_ok.2.1
                    (hch_r ▸ hu) (heq ▸ hw_mem)
                have hut : u ≠ tr.toNat := fun heq => hne_gl (by rw [hgl, ← htr_eq, heq])
                have hup : ¬ (prev.toNat < 2 * nc0.toNat ∧ u = prev.toNat) := fun ⟨hplt, heq⟩ =>
                  hprev_not_repl hplt u (hch_r ▸ hu) heq
                have h1 := hwnext_eq u (by omega)
                dsimp only [tr] at hut; simp only [huw, hut, and_false, hup, ite_false] at h1
                exact h1)
              hrepl_info.1 (by simp)
      · by_cases hlf : l = flit.toNat
        · subst hlf; rw [hch2_flit]
          simp only [hrepl_ne_flit.symm, ite_false] at hwh hwt
          have hflit_info := hsem.w_ok.2.2.1 flit.toNat hflit; rw [hmv_eq] at hflit_info
          have hwt_flit_gd : scra[4224 + 45 * mv.toNat + flit.toNat]?.getD 0xFFFFFFFF#32 =
              scra[4224 + 45 * mv.toNat + flit.toNat]?.getD 0#32 := by
            rw [List.getElem?_eq_getElem (by omega)]; rfl
          have hwn_not_tr_w : ∀ u ∈ pre ++ suf', (prev.toNat < 2 * nc0.toNat → u ≠ prev.toNat) →
              scr'[4224 + 13 * mv.toNat + u]? = scra[4224 + 13 * mv.toNat + u]? :=
            fun u hu hne_p => by
              have hu_mem : u ∈ chains[flit.toNat]?.getD [] := by
                rw [hsem.split, hsuf]; rcases List.mem_append.mp hu with h1 | h2
                · exact List.mem_append_left _ h1
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
              have hu_lt : u < 2 * (scra[fkhNc]?.getD 0#32).toNat :=
                (hsem.w_ok.2.2.2.1 flit.toNat hflit u hu_mem).1
              have huw : u ≠ w.toNat := fun heq => by
                subst heq; rcases List.mem_append.mp hu with h1 | h2
                · exact (List.nodup_append.mp hflit_nd).2.2 _ h1 _ (List.mem_cons_self ..) rfl
                · exact (List.nodup_cons.mp (List.nodup_append.mp hflit_nd).2.1).1 h2
              have hut : ¬ (tr.toNat < 8 * mv.toNat ∧ u = tr.toNat) := fun ⟨hlt, heq⟩ =>
                htr_not_flit hlt u hu_mem heq
              have hup : ¬ (prev.toNat < 2 * nc0.toNat ∧ u = prev.toNat) := fun ⟨hlt, heq⟩ =>
                hne_p hlt heq
              have h1 := hwnext_eq u (by omega)
              dsimp only [tr] at hut; simp only [huw, hut, hup, ite_false] at h1; exact h1
          refine ⟨?_, ?_⟩
          · rcases hsem.prev_ok with ⟨hpre_nil, hge⟩ | ⟨hpre_ne, hgl, hplt⟩
            · subst hpre_nil; simp only [List.nil_append]
              simp only [true_and, hge, ite_true] at hwh; rw [hwh]
              refine dk6_wchain_congr
                (fun u hu => hwn_not_tr_w u (by simp [hu]) (fun hlt => by omega))
                (hnxt ▸ hrest)
            · have hnge : ¬ 2 * nc0.toNat ≤ prev.toNat := by omega
              simp only [true_and, hnge, ite_false] at hwh; rw [hwh]
              refine dk6_wchain_unlink hpre_ne hgl hflit_nd ?_
                (fun u hu hne_p => hwn_not_tr_w u hu (fun _ => hne_p))
                (by rw [← hsuf, ← hsem.split]; exact hflit_info.1)
              have h1 := hwnext_eq prev.toNat (by omega)
              have hpw := hprev_ne_w hplt
              have hpt : ¬ (tr.toNat < 8 * mv.toNat ∧ prev.toNat = tr.toNat) := fun ⟨hlt, heq⟩ =>
                htr_not_flit hlt prev.toNat
                  (by
                    rw [hsem.split, hsuf]
                    exact List.mem_append_left _ (List.mem_of_getLast? hgl))
                  heq
              dsimp only [tr] at hpt
              simp only [hpw, hpt, hplt, and_self, ite_false, ite_true] at h1
              rw [h1, hnxt, List.getElem?_eq_getElem (by omega)]; rfl
          · cases hsuf_c : suf' with
            | nil =>
              have hgl_old : (chains[flit.toNat]?.getD []).getLast? = some w.toNat := by
                rw [hsem.split, hsuf, hsuf_c]; simp
              have hwt_old : scra[4224 + 45 * mv.toNat + flit.toNat]?.getD 0#32 = w := by
                rw [← hwt_flit_gd, hflit_info.2, hgl_old]; apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              simp only [true_and, hwt_old, ite_true] at hwt; rw [hwt]
              rcases hsem.prev_ok with ⟨hpre_nil, hge⟩ | ⟨hpre_ne, hgl, hplt⟩
              · subst hpre_nil; simp [hge]
              · have hnge : ¬ 2 * nc0.toNat ≤ prev.toNat := by omega
                simp only [hnge, ite_false, List.append_nil, hgl]
                apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            | cons s0 ss =>
              have hgl_old : (chains[flit.toNat]?.getD []).getLast? = (s0 :: ss).getLast? := by
                rw [hsem.split, hsuf, hsuf_c, List.getLast?_append, List.getLast?_cons_cons]
                cases h : (s0 :: ss).getLast? <;> simp at h ⊢
              have hgl_new : (pre ++ s0 :: ss).getLast? = (s0 :: ss).getLast? := by
                rw [List.getLast?_append]
                cases h : (s0 :: ss).getLast? <;> simp at h ⊢
              cases hgl_s : (s0 :: ss).getLast? with
              | none => simp at hgl_s
              | some t =>
                have ht_mem : t ∈ s0 :: ss := List.mem_of_getLast? hgl_s
                have ht_ne_w : t ≠ w.toNat := fun heq =>
                  (List.nodup_cons.mp (List.nodup_append.mp hflit_nd).2.1).1 (hsuf_c ▸ heq ▸ ht_mem)
                have ht_lt : t < 2 * (scra[fkhNc]?.getD 0#32).toNat :=
                  (hsem.w_ok.2.2.2.1 flit.toNat hflit t
                    (by rw [hsem.split, hsuf, hsuf_c]; simp [ht_mem])).1
                have hwt_ne : scra[4224 + 45 * mv.toNat + flit.toNat]?.getD 0#32 ≠ w :=
                  fun heq => by
                    rw [← hwt_flit_gd, hflit_info.2, hgl_old, hgl_s] at heq
                    have := congrArg BitVec.toNat heq
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact ht_ne_w this
                simp only [true_and, hwt_ne, ite_false] at hwt
                rw [hwt, hflit_info.2, hgl_old, hgl_new]
        · rw [hch2_oth l hlf hlr]
          simp only [hlr, hlf, false_and, ite_false] at hwh hwt
          have hl_info := hsem.w_ok.2.2.1 l hl; rw [hmv_eq] at hl_info
          have hl_ch : l < chains.length := by rw [hsem.w_ok.1]; exact hl
          refine ⟨dk6_wchain_congr (fun u hu => ?_) (by rw [hwh]; exact hl_info.1),
            by rw [hwt]; exact hl_info.2⟩
          have hu_lt := (hsem.w_ok.2.2.2.1 l hl u hu).1
          have huw : u ≠ w.toNat := fun heq =>
            dk6_chains_disjoint_at hl_ch hflit_ch hlf hsem.w_ok.2.1 hu (heq ▸ hw_mem)
          have hut : ¬ (tr.toNat < 8 * mv.toNat ∧ u = tr.toNat) := fun ⟨hlt, heq⟩ =>
            dk6_chains_disjoint_at hl_ch hrepl_ch hlr hsem.w_ok.2.1 hu (heq.symm ▸ htr_mem_repl hlt)
          have hup : ¬ (prev.toNat < 2 * nc0.toNat ∧ u = prev.toNat) := fun ⟨hplt, heq⟩ =>
            dk6_chains_disjoint_at hl_ch hflit_ch hlf hsem.w_ok.2.1 hu
              (by rw [hsem.split, hsuf]; exact List.mem_append_left _ (heq ▸ hprev_in_flit hplt))
          have h1 := hwnext_eq u (by omega)
          dsimp only [tr] at hut; simp only [huw, hut, hup, ite_false] at h1; exact h1
    · rw [hnv'] at hl; rw [hnc']
      by_cases huw : u = w.toNat
      · subst huw
        have hlr : l = repl.toNat := Classical.byContradiction fun hne =>
          dk6_chains_disjoint_at (by rw [hch2_len]; exact hl) (by rw [hch2_len]; exact hrepl_lt)
            hne hnd2 hu (by rw [hch2_repl]; simp)
        subst hlr
        have hwb := hwblk_eq w.toNat (by omega); simp only [ite_true] at hwb
        refine ⟨hwinfo.1, by rw [hsz_eq _ hcid_lt]; exact hwinfo.2.1,
          Or.inr hcid_l1.symm, fun hbin => ?_⟩
        rw [hmv', hmv_eq, hwb] at hbin; exact absurd hoth_nobin hbin
      · have hu_old := hmem2_old hl hu huw
        have hu0 := hsem.w_ok.2.2.2.1 l hl u hu_old
        have huc_lt : u / 2 < (scra[fkhNc]?.getD 0#32).toNat := by omega
        have hwb := hwblk_eq u (by omega); simp only [huw, ite_false] at hwb
        refine ⟨hu0.1, by rw [hsz_eq _ huc_lt]; exact hu0.2.1, ?_, fun hbin => ?_⟩
        · by_cases hsame : u / 2 = w.toNat / 2
          · rw [hsame, hcid_l0, hcid_l1]
            exact Or.inl (hother_of_pair hl hu_old huw hsame)
          · rw [hlit_other_c _ huc_lt hsame 0 (by omega), hlit_other_c _ huc_lt hsame 1 (by omega)]
            exact hu0.2.2.1
        · rw [hmv', hmv_eq, hwb] at hbin
          have hb0 := hu0.2.2.2 (by rw [hmv_eq]; exact hbin)
          have hne_c : u / 2 ≠ w.toNat / 2 := fun hsame => by
            have := hb0.1; rw [hsame, hsz_dk] at this; omega
          rw [hmv', hmv_eq, hwb, hsz_eq _ huc_lt,
            hlit_other_c _ huc_lt hne_c 0 (by omega), hlit_other_c _ huc_lt hne_c 1 (by omega)]
          simpa only [hmv_eq] using hb0
    · rw [hnv'] at hl1 hl2
      have hloc_w : ∀ {li}, li < 2 * (scra[fkhNv]?.getD 0#32).toNat →
          w.toNat ∈ chains2[li]?.getD [] → li = repl.toNat := fun {li} hli hw_in =>
        Classical.byContradiction fun heq =>
          dk6_chains_disjoint_at (by rw [hch2_len]; exact hli) (by rw [hch2_len]; exact hrepl_lt)
            heq hnd2 hw_in (by rw [hch2_repl]; simp)
      by_cases hw1_eq : w1 = w.toNat
      · subst hw1_eq
        have hl1_r := hloc_w hl1 hw1; have hw2_old := hmem2_old hl2 hw2 hne.symm
        have hl2_o := hother_of_pair hl2 hw2_old hne.symm hdiv.symm
        rw [hcid_l0, hcid_l1]; exact Or.inr ⟨hl1_r, hl2_o⟩
      · by_cases hw2_eq : w2 = w.toNat
        · subst hw2_eq
          have hl2_r := hloc_w hl2 hw2; have hw1_old := hmem2_old hl1 hw1 hw1_eq
          have hl1_o := hother_of_pair hl1 hw1_old hw1_eq hdiv
          rw [hdiv, hcid_l0, hcid_l1]; exact Or.inl ⟨hl1_o, hl2_r⟩
        · have hw1_old := hmem2_old hl1 hw1 hw1_eq; have hw2_old := hmem2_old hl2 hw2 hw2_eq
          have hne_c : w1 / 2 ≠ w.toNat / 2 := fun hsame => by omega
          have hw1_info := hsem.w_ok.2.2.2.1 l1 hl1 w1 hw1_old
          have hwc_lt : w1 / 2 < (scra[fkhNc]?.getD 0#32).toNat := by omega
          rw [hlit_other_c _ hwc_lt hne_c 0 (by omega), hlit_other_c _ hwc_lt hne_c 1 (by omega)]
          exact hsem.w_ok.2.2.2.2 l1 hl1 l2 hl2 w1 hw1_old w2 hw2_old hne hdiv
  refine ⟨⟨chains2, pre, suf', ⟨hbuf', hcl', hu', ⟨chains2, hw_ok'⟩, htr', hfl'⟩,
    dk6_origPres_trans hsem.orig horig_ab, by rw [hpr_lo _ (by omega)]; exact hsem.flit_false,
    hw_ok', hch2_flit, hsem.prev_ok, ?_⟩⟩
  refine dk6_wchain_congr (fun u hu => ?_) (hnxt ▸ hrest)
  have hu_mem : u ∈ chains[flit.toNat]?.getD [] := by rw [hsem.split, hsuf]; simp [hu]
  have hu_lt := (hsem.w_ok.2.2.2.1 flit.toNat hflit u hu_mem).1
  have huw : u ≠ w.toNat := fun heq =>
    (List.nodup_cons.mp (List.nodup_append.mp hflit_nd).2.1).1 (heq ▸ hu)
  have hut : ¬ (tr.toNat < 8 * mv.toNat ∧ u = tr.toNat) := fun ⟨hlt, heq⟩ =>
    htr_not_flit hlt u hu_mem heq
  have hup : ¬ (prev.toNat < 2 * nc0.toNat ∧ u = prev.toNat) := fun ⟨hplt, heq⟩ =>
    (List.nodup_append.mp hflit_nd).2.2 prev.toNat (hprev_in_flit hplt) u
      (List.mem_cons_of_mem _ hu) heq.symm
  have h1 := hwnext_eq u (by omega)
  dsimp only [tr] at hut; simp only [huw, hut, hup, ite_false] at h1; exact h1

/-! ## 5. Callee Call Wrappers (`add_ticks` & `assign`) -/

public theorem fidProp_call_add_ticks {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {scr0 scra : List (BitVec 32)}
    {mv rv : BitVec 32} {delta : BitVec 64} {ma : Mem 64}
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" (defKittenAddTicksSpecWith Fr))
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (hFr : Fr hp h scr0.length R) (hmin : fidK6MinLen ≤ scr0.length)
    (hma : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) ma)
    (hk : FidPropKeep scr0 mv.toNat scra)
    (hcont : ∀ (tk' : BitVec 32) (mb : Mem 64),
      FidPropKeep scr0 mv.toNat (scra.set fkhTicks tk') →
      (scra.set fkhTicks tk')[4196]? = scra[4196]? →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf (scra.set fkhTicks tk') ⋆ R) mb →
      Q (rv, ()) mb) :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := []) "kissat_def_kitten_add_ticks"
        (Arg.var hp, Arg.var delta, PUnit.unit) fun _ =>
        Expr.ret (Arg.var rv, ())) ma := by
  refine wp_call_of_spec _ _ (hTicks (hp, delta, ()) ma _ X
    ⟨h, scra, R, by rw [hk.len]; exact hmin, by rw [hk.len]; exact hFr, hma, fun tk' mb hmb => ?_⟩)
  refine head_wp_ret rfl ?_
  have hkeep := fidPropKeep_set_noncl hmv_eq hk (Or.inr (Or.inl rfl)) (v := tk')
  have h4196 : (scra.set fkhTicks tk')[4196]? = scra[4196]? :=
    List.getElem?_set_ne (by unfold fkhTicks; decide)
  exact hcont tk' mb hkeep h4196 hmb

public theorem fidProp_call_assign {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {scr0 scra : List (BitVec 32)}
    {mv lit rsn_cid : BitVec 32} {ma : Mem 64} {J : Cont []}
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr))
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (hFr : Fr hp h scr0.length R)
    (hma : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) ma)
    (hk : FidPropKeep scr0 mv.toNat scra)
    (hcont : ∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidPropKeep scr0 mv.toNat scrb →
      DefK6AssignFrame scra scrb →
      (DefK6AssignPre scra lit rsn_cid →
        DefK6Inv scrb ∧
        ∀ l < 2 * (scra[fkhNv]?.getD 0#32).toNat,
          scra[4224 + 9 * mv.toNat + l]?.getD 0#32 ≠ 0#32 →
          scrb[4224 + 9 * mv.toNat + l]? = scra[4224 + 9 * mv.toNat + l]?) →
      scrb[4196]? = scra[4196]? →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb →
      wp Γ Q X (Expr.jump J ()) mb) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
        (Arg.var hp, Arg.var lit, Arg.var rsn_cid, PUnit.unit) fun _ =>
        Expr.jump J ()) ma := by
  have hmva := fidPropKeep_mv hmv_eq hk
  refine wp_call_of_spec _ _ (hAssign (hp, lit, rsn_cid, ()) ma _ X
    ⟨h, scra, R, hk.buf, by rw [hk.len]; exact hFr, hma, fun scrb mb hbufb hfr hsem hmb => ?_⟩)
  have hkeep := fidPropKeep_of_assign hmv_eq hk hbufb hfr
  have h4196 : scrb[4196]? = scra[4196]? :=
    hfr.2.1 4196 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact hcont scrb mb hkeep hfr (by simpa only [hmva] using hsem) h4196 hmb

/-! ## 6. Long-Clause Replacement Block (`D7d`: `fidPropReplExpr` & `fidProp_repl_wp`) -/

public noncomputable abbrev fidPropReplMoveExpr (pScr : BitVec 64)
    (mv mv4 nc flit cid prev next wsteps' other off ri repl : BitVec 32)
    (ticks1 props' : BitVec 64)
    (J_loop : Cont [i64, i64, i32, i32, i32]) : Expr Val Cont [i32] :=
  let o_whead : BitVec 32 := 4224 + 11 * mv
  let o_wnext : BitVec 32 := 4224 + 13 * mv
  let o_wblk : BitVec 32 := 4224 + 21 * mv
  let o_wtail : BitVec 32 := 4224 + 45 * mv
  let o_arena : BitVec 32 := 4224 + 47 * mv
  scrOffPtr pScr (Arg.var o_arena) (Arg.var off) fun p =>
  Expr.store (Arg.var (t := i32) other) (Arg.var p.fst)
    (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                 args := (Arg.var o_arena, Arg.var off, ()) } fun p0 =>
     scrOffPtr pScr (Arg.var p0.fst) (Arg.imm 1) fun p =>
     Expr.store (Arg.var (t := i32) repl) (Arg.var p.fst)
       (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var o_arena, Arg.var off, ()) } fun p0 =>
        scrOffPtr pScr (Arg.var p0.fst) (Arg.var ri) fun p =>
        Expr.store (Arg.var (t := i32) flit) (Arg.var p.fst)
          (Expr.group (sig := [[]]) (fun _ =>
             Blocks.cons (fun _ =>
               Expr.group (sig := [[]]) (fun _ =>
                 Blocks.cons (fun _ =>
                   scrOffPtr pScr (Arg.var o_wblk) (Arg.var cid) fun p =>
                   Expr.store (Arg.var (t := i32) other) (Arg.var p.fst)
                     (scrOffPtr pScr (Arg.var o_wnext) (Arg.var cid) fun p =>
                      Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.fst)
                        (scrOffPtr pScr (Arg.var o_wtail) (Arg.var repl) fun p =>
                         Expr.load i32 (Arg.var p.fst) fun ld_19 =>
                         Expr.group (sig := [[]]) (fun _ =>
                           Blocks.cons (fun _ =>
                             scrOffPtr pScr (Arg.var o_wtail) (Arg.var repl) fun p =>
                             Expr.store (Arg.var (t := i32) cid) (Arg.var p.fst)
                               (Expr.jump J_loop (Arg.var ticks1, Arg.var props',
                                 Arg.var prev, Arg.var next, Arg.var wsteps', ())))
                             Blocks.nil) fun Js =>
                         Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                                     args := (Arg.var mv4, Arg.imm 1, ()) } fun p =>
                         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32
                                       Ty.bool (by decide),
                                     args := (Arg.var ld_19, Arg.var p.fst, ()) } fun p =>
                         Expr.jnz (Arg.var p.fst)
                           (scrOffPtr pScr (Arg.var o_whead) (Arg.var repl) fun p =>
                            Expr.store (Arg.var (t := i32) cid) (Arg.var p.fst)
                              (Expr.jump Js.fst ()))
                           (scrOffPtr pScr (Arg.var o_wnext) (Arg.var ld_19) fun p =>
                            Expr.store (Arg.var (t := i32) cid) (Arg.var p.fst)
                              (Expr.jump Js.fst ()))))) Blocks.nil) fun Js =>
               scrOffPtr pScr (Arg.var o_wtail) (Arg.var flit) fun p =>
               Expr.load i32 (Arg.var p.fst) fun ld_19 =>
               Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool
                             (by decide),
                           args := (Arg.var ld_19, Arg.var cid, ()) } fun p =>
               Expr.jnz (Arg.var p.fst)
                 (scrOffPtr pScr (Arg.var o_wtail) (Arg.var flit) fun p =>
                  Expr.group (sig := [[i32]]) (fun _ =>
                    Blocks.cons (fun p_124 =>
                      Expr.store (Arg.var (t := i32) p_124.fst) (Arg.var p.fst)
                        (Expr.jump Js.fst ())) Blocks.nil) fun Js =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                              args := (Arg.var nc, Arg.imm 1, ()) } fun p =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool
                                (by decide),
                              args := (Arg.var prev, Arg.var p.fst, ()) } fun p =>
                  Expr.jnz (Arg.var p.fst)
                    (Expr.jump Js.fst (Arg.imm 4294967295, ()))
                    (Expr.jump Js.fst (Arg.var prev, ())))
                 (Expr.jump Js.fst ())) Blocks.nil) fun Js =>
             Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                         args := (Arg.var nc, Arg.imm 1, ()) } fun p =>
             Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool
                           (by decide),
                         args := (Arg.var prev, Arg.var p.fst, ()) } fun p =>
             Expr.jnz (Arg.var p.fst)
               (scrOffPtr pScr (Arg.var o_whead) (Arg.var flit) fun p =>
                Expr.store (Arg.var (t := i32) next) (Arg.var p.fst) (Expr.jump Js.fst ()))
               (scrOffPtr pScr (Arg.var o_wnext) (Arg.var prev) fun p =>
                Expr.store (Arg.var (t := i32) next) (Arg.var p.fst) (Expr.jump Js.fst ())))))

@[expose] public noncomputable def fidPropReplExpr (pScr hp : BitVec 64)
    (mv mv4 nv nc flit cid prev next wsteps' other off sz c_id : BitVec 32)
    (ticks1 props' : BitVec 64)
    (J_loop : Cont [i64, i64, i32, i32, i32]) : Expr Val Cont [i32] :=
  let o_vals : BitVec 32 := 4224 + 9 * mv
  let o_wblk : BitVec 32 := 4224 + 21 * mv
  let o_arena : BitVec 32 := 4224 + 47 * mv
  Expr.group (sig := [[i32, i32, i32]]) (fun _ =>
    Blocks.cons (fun p_122 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                  args := (Arg.var p_122.snd.fst, Arg.imm 4294967295, ()) } fun p_123 =>
      Expr.jnz (Arg.var p_123.fst)
        (fidPropReplMoveExpr pScr mv mv4 nc flit cid prev next wsteps' other off
          p_122.snd.fst p_122.snd.snd.fst ticks1 props' J_loop)
        (scrOffPtr pScr (Arg.var o_wblk) (Arg.var cid) fun p_127 =>
         Expr.store (Arg.var (t := i32) other) (Arg.var p_127.fst)
           (scrOffPtr pScr (Arg.var o_vals) (Arg.var other) fun p_131 =>
            Expr.load i32 (Arg.var p_131.fst) fun ld =>
            Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                        args := (Arg.var ld, Arg.imm 2, ()) } fun p_132 =>
            Expr.jnz (Arg.var p_132.fst)
              (Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                           args := (Arg.imm 4, ()) } fun p_133 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                           args := (Arg.var props', Arg.var p_133.fst, ()) } fun p_134 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var ticks1, Arg.var p_134.fst, ()) } fun p_135 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var p_135.fst, Arg.imm 1, ()) } fun p_136 =>
               Expr.call (as := [i64, i64]) (bs := []) "kissat_def_kitten_add_ticks"
                 (Arg.var hp, Arg.var p_136.fst, PUnit.unit) fun _ =>
                 Expr.ret (Arg.var c_id, ()))
              (Expr.group (sig := [[]]) (fun _ =>
                 Blocks.cons (fun _ =>
                   Expr.jump J_loop (Arg.var ticks1, Arg.var props',
                     Arg.var cid, Arg.var next, Arg.var wsteps', ())) Blocks.nil) fun Js =>
               Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool
                             (by decide),
                           args := (Arg.var ld, Arg.imm 0, ()) } fun p_133 =>
               Expr.jnz (Arg.var p_133.fst)
                 (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
                    (Arg.var hp, Arg.var other, Arg.var c_id, PUnit.unit) fun _ =>
                    Expr.jump Js.fst ())
                 (Expr.jump Js.fst ()))))) Blocks.nil) fun Js =>
  Expr.group (sig := [[i32]]) (fun Js_3 =>
    Blocks.cons (fun p =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                  args := (Arg.var p.fst, Arg.var sz, ()) } fun p_122 =>
      Expr.jnz (Arg.var p_122.fst)
        (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var o_arena, Arg.var off, ()) } fun p_123 =>
         scrOffPtr pScr (Arg.var p_123.fst) (Arg.var p.fst) fun p_127 =>
         Expr.load i32 (Arg.var p_127.fst) fun ld_19 =>
         Expr.group (sig := [[]]) (fun _ =>
           Blocks.cons (fun _ =>
             Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                         args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
             Expr.jump Js_3.fst (Arg.var p.fst, ())) Blocks.nil) fun Js_4 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                     args := (Arg.var nv, Arg.imm 1, ()) } fun p_128 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                     args := (Arg.var ld_19, Arg.var p_128.fst, ()) } fun p_129 =>
         Expr.jnz (Arg.var p_129.fst)
           (scrOffPtr pScr (Arg.var o_vals) (Arg.var ld_19) fun p_133 =>
            Expr.load i32 (Arg.var p_133.fst) fun ld =>
            Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                        args := (Arg.var ld, Arg.imm 2, ()) } fun p_134 =>
            Expr.jnz (Arg.var p_134.fst)
              (Expr.jump Js.fst (Arg.var p.fst, Arg.var p.fst, Arg.var ld_19, ()))
              (Expr.jump Js_4.fst ()))
           (Expr.jump Js_4.fst ()))
        (Expr.jump Js.fst (Arg.var p.fst, Arg.imm 4294967295, Arg.imm 0, ()))) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 2, ())

private theorem fidProp_repl_move_wp (Γ : Env) (h : FullHdr) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [i32]) (X : XPost) (scr0 scra : List (BitVec 32))
    (mv mv4 nv nc acap flit cid prev next wsteps' other off sz ri repl : BitVec 32)
    (ticks1 props' : BitVec 64) (J_loop : Cont [i64, i64, i32, i32, i32]) (ma : Mem 64)
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) (hnv_eq : scr0[fkhNv]?.getD 0#32 = nv)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192) (hnv_le : nv.toNat ≤ mv.toNat)
    (hnc_le : nc.toNat ≤ 4 * mv.toNat) (hlen_scr : 4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length)
    (hbge : 4224 + 47 * mv.toNat ≤ scr0.length) (hcap_lt : scr0.length < 2 ^ 30)
    (hmv4 : mv4.toNat = 4 * mv.toNat)
    (hflit : flit.toNat < 2 * nv.toNat) (hcid : cid.toNat < 2 * nc.toNat)
    (hnext : next = scra[4224 + 13 * mv.toNat + cid.toNat]?.getD 0#32)
    (hoff : off = scra[4224 + 29 * mv.toNat + cid.toNat / 2]?.getD 0#32)
    (hsz : sz = scra[4224 + 33 * mv.toNat + cid.toNat / 2]?.getD 0#32 &&& 0xFFFF#32)
    (hoth_eq : other = BitVec.ofNat 32 (dk6Lit scra (cid.toNat / 2) 0) ^^^
      BitVec.ofNat 32 (dk6Lit scra (cid.toNat / 2) 1) ^^^ flit)
    (hother : other.toNat < 2 * nv.toNat)
    (hsz_ge : 2 ≤ sz.toNat) (hsz_le : sz.toNat ≤ 65535) (hos_le : off.toNat + sz.toNat ≤ acap.toNat)
    (hri_ge : 2 ≤ ri.toNat) (hri_lt : ri.toNat < sz.toNat) (hrepl_lt : repl.toNat < 2 * nv.toNat)
    (hrepl_eq : repl = scra[4224 + 47 * mv.toNat + off.toNat + ri.toNat]?.getD 0#32)
    (hrepl_nf : scra[4224 + 9 * mv.toNat + repl.toNat]?.getD 0#32 ≠ 2#32)
    (hka : FidPropKeep scr0 mv.toNat scra)
    (hsema : DefK6Inv scr0 → PropWatchSem scr0 scra mv nc flit prev cid)
    (hma : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) ma)
    (hJloop : ∀ (scrb : List (BitVec 32)) (prev' : BitVec 32) (mb : Mem 64),
      FidPropKeep scr0 mv.toNat scrb →
      (DefK6Inv scr0 → PropWatchSem scr0 scrb mv nc flit prev' next) → scrb[4196]? = scra[4196]? →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb →
      wp Γ Q X (Expr.jump J_loop (Arg.var ticks1, Arg.var props', Arg.var prev',
        Arg.var next, Arg.var wsteps', ())) mb) :
    wp Γ Q X (fidPropReplMoveExpr h.scratch_buf mv mv4 nc flit cid prev next wsteps' other off
      ri repl ticks1 props' J_loop) ma := by
  have hmva : scra[fkhMaxV]?.getD 0#32 = mv := fidPropKeep_mv hmv_eq hka
  have hnva : scra[fkhNv]?.getD 0#32 = nv := by rw [hka.lo fkhNv (by decide), hnv_eq]
  have hla : scra.length = scr0.length := hka.len
  have hnc2 : (nc <<< (1 : Nat)).toNat = 2 * nc.toNat := scr_bv32_shl1_nat (by omega)
  have hmc2 : (mv4 <<< (1 : Nat)).toNat = 8 * mv.toNat := by
    rw [scr_bv32_shl1_nat (by omega), hmv4]; omega
  have hflit_2mv : flit.toNat < 2 * mv.toNat := by omega
  have hother_2mv : other.toNat < 2 * mv.toNat := by omega
  have har0_lt : 4224 + 47 * mv.toNat + off.toNat < scra.length := by rw [hla]; omega
  refine scr_off_store_wp (scr_off_k_add_lt 47 har0_lt (hla ▸ hcap_lt)) har0_lt hma fun m1 hm1 => ?_
  have har1_lt : 4224 + 47 * mv.toNat + off.toNat + 1 <
      (scra.set (4224 + 47 * mv.toNat + off.toNat) other).length := by
    rw [List.length_set, hla]; omega
  refine head_wp_add rfl rfl <| head_wp_add rfl rfl <|
    scr_ptr_wp (by
      dsimp only [Arg.val]
      exact scr_off_k_add2 (mv := mv) (a := off) (b := 1#32) 47
        (by change 4224 + 47 * mv.toNat + off.toNat + 1 < 2 ^ 32; omega)) <|
    scr_store_at_wp har1_lt hm1 fun m2 hm2 => ?_
  have harri_lt : 4224 + 47 * mv.toNat + off.toNat + ri.toNat <
      ((scra.set (4224 + 47 * mv.toNat + off.toNat) other).set
        (4224 + 47 * mv.toNat + off.toNat + 1) repl).length := by
    rw [List.length_set, List.length_set, hla]; omega
  refine scr_add2_store_wp (scr_off_k_add2 (mv := mv) (a := off) (b := ri) 47 (by omega))
    harri_lt hm2 fun m3 hm3 => ?_
  let scr3 := ((scra.set (4224 + 47 * mv.toNat + off.toNat) other).set
    (4224 + 47 * mv.toNat + off.toNat + 1) repl).set
    (4224 + 47 * mv.toNat + off.toNat + ri.toNat) flit
  have hl3 : scr3.length = scr0.length := by simp [scr3, hla]
  have hk3 : FidPropKeep scr0 mv.toNat scr3 :=
    fidPropKeep_set_noncl hmv_eq (fidPropKeep_set_noncl hmv_eq
      (fidPropKeep_set_noncl hmv_eq hka (Or.inr (Or.inr (Or.inr (by omega)))))
      (Or.inr (Or.inr (Or.inr (by omega))))) (Or.inr (Or.inr (Or.inr (by omega))))
  have hscr3_ne : ∀ idx, idx ≠ 4224 + 47 * mv.toNat + off.toNat ∧
      idx ≠ 4224 + 47 * mv.toNat + off.toNat + 1 ∧
      idx ≠ 4224 + 47 * mv.toNat + off.toNat + ri.toNat → scr3[idx]? = scra[idx]? :=
    fun _ ⟨h1, h2, h3⟩ => by
      dsimp only [scr3]
      rw [List.getElem?_set_ne h3.symm, List.getElem?_set_ne h2.symm, List.getElem?_set_ne h1.symm]
  have har0_3 : scr3[4224 + 47 * mv.toNat + off.toNat]?.getD 0#32 = other := by
    dsimp only [scr3]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self har0_lt, Option.getD_some]
  have har1_3 : scr3[4224 + 47 * mv.toNat + off.toNat + 1]?.getD 0#32 = repl := by
    dsimp only [scr3]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self har1_lt, Option.getD_some]
  have harri_3 : scr3[4224 + 47 * mv.toNat + off.toNat + ri.toNat]?.getD 0#32 = flit := by
    dsimp only [scr3]; rw [List.getElem?_set_self harri_lt, Option.getD_some]
  -- After unlink (J1): whead[flit] / wnext[prev] updated
  refine wp_join0 (fun mj1 => ∃ scrj1, FidPropKeep scr0 mv.toNat scrj1 ∧
      (∀ idx < scra.length,
        (idx < 4224 + 11 * mv.toNat ∨
          (4224 + 29 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
          (4224 + 47 * mv.toNat ≤ idx ∧ idx ≠ 4224 + 47 * mv.toNat + off.toNat ∧
            idx ≠ 4224 + 47 * mv.toNat + off.toNat + 1 ∧
            idx ≠ 4224 + 47 * mv.toNat + off.toNat + ri.toNat)) →
        scrj1[idx]? = scra[idx]?) ∧
      scrj1[4224 + 47 * mv.toNat + off.toNat]?.getD 0#32 = other ∧
      scrj1[4224 + 47 * mv.toNat + off.toNat + 1]?.getD 0#32 = repl ∧
      scrj1[4224 + 47 * mv.toNat + off.toNat + ri.toNat]?.getD 0#32 = flit ∧
      (∀ l < 2 * nv.toNat,
        if l = flit.toNat ∧ 2 * nc.toNat ≤ prev.toNat then
          scrj1[4224 + 11 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = next
        else scrj1[4224 + 11 * mv.toNat + l]? = scra[4224 + 11 * mv.toNat + l]?) ∧
      (∀ l < 2 * nv.toNat, scrj1[4224 + 45 * mv.toNat + l]? = scra[4224 + 45 * mv.toNat + l]?) ∧
      (∀ u < 8 * mv.toNat,
        if prev.toNat < 2 * nc.toNat ∧ u = prev.toNat then
          scrj1[4224 + 13 * mv.toNat + u]?.getD 0xFFFFFFFF#32 = next
        else scrj1[4224 + 13 * mv.toNat + u]? = scra[4224 + 13 * mv.toNat + u]?) ∧
      (∀ u < 8 * mv.toNat, scrj1[4224 + 21 * mv.toNat + u]? = scra[4224 + 21 * mv.toNat + u]?) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrj1 ⋆ R) mj1)
    (fun _ mj1
      ⟨scrj1, hkj1, hprj1, har0j1, har1j1, harrij1, hwhj1, hwtj1, hwnj1, hwbj1, hmj1⟩ => ?_)
    (fun J1 hJ1 => ?_)
  · rw [Blocks.get_here]
    -- After wtail[flit] update (J2)
    refine wp_join0 (fun mj2 => ∃ scrj2, FidPropKeep scr0 mv.toNat scrj2 ∧
        (∀ idx < scra.length,
          (idx < 4224 + 11 * mv.toNat ∨
            (4224 + 29 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
            (4224 + 47 * mv.toNat ≤ idx ∧ idx ≠ 4224 + 47 * mv.toNat + off.toNat ∧
              idx ≠ 4224 + 47 * mv.toNat + off.toNat + 1 ∧
              idx ≠ 4224 + 47 * mv.toNat + off.toNat + ri.toNat)) →
          scrj2[idx]? = scra[idx]?) ∧
        scrj2[4224 + 47 * mv.toNat + off.toNat]?.getD 0#32 = other ∧
        scrj2[4224 + 47 * mv.toNat + off.toNat + 1]?.getD 0#32 = repl ∧
        scrj2[4224 + 47 * mv.toNat + off.toNat + ri.toNat]?.getD 0#32 = flit ∧
        (∀ l < 2 * nv.toNat,
          if l = flit.toNat ∧ 2 * nc.toNat ≤ prev.toNat then
            scrj2[4224 + 11 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = next
          else scrj2[4224 + 11 * mv.toNat + l]? = scra[4224 + 11 * mv.toNat + l]?) ∧
        (∀ l < 2 * nv.toNat,
          if l = flit.toNat ∧ scra[4224 + 45 * mv.toNat + flit.toNat]?.getD 0#32 = cid then
            scrj2[4224 + 45 * mv.toNat + l]?.getD 0xFFFFFFFF#32 =
              (if 2 * nc.toNat ≤ prev.toNat then 0xFFFFFFFF#32 else prev)
          else scrj2[4224 + 45 * mv.toNat + l]? = scra[4224 + 45 * mv.toNat + l]?) ∧
        (∀ u < 8 * mv.toNat,
          if prev.toNat < 2 * nc.toNat ∧ u = prev.toNat then
            scrj2[4224 + 13 * mv.toNat + u]?.getD 0xFFFFFFFF#32 = next
          else scrj2[4224 + 13 * mv.toNat + u]? = scra[4224 + 13 * mv.toNat + u]?) ∧
        (∀ u < 8 * mv.toNat, scrj2[4224 + 21 * mv.toNat + u]? = scra[4224 + 21 * mv.toNat + u]?) ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrj2 ⋆ R) mj2)
      (fun _ mj2
        ⟨scrj2, hkj2, hprj2, har0j2, har1j2, harrij2, hwhj2, hwtj2, hwnj2, hwbj2, hmj2⟩ => ?_)
      (fun J2 hJ2 => ?_)
    · rw [Blocks.get_here]; have hl2 : scrj2.length = scr0.length := hkj2.len
      have hi21 := scr_reg_lt 21 8 (x := cid.toNat) (by omega) (hl2 ▸ hbge)
      refine scr_off_store_wp (scr_off_k_add_lt 21 hi21 (hl2 ▸ hcap_lt)) hi21 hmj2 fun m4 hm4 => ?_
      have hi13 := scr_reg_lt 13 8 (mv := mv.toNat) (x := cid.toNat)
        (len := (scrj2.set (4224 + 21 * mv.toNat + cid.toNat) other).length)
        (by omega) (by rw [List.length_set, hl2]; exact hbge)
      refine head_wp_add rfl rfl <|
        scr_ptr_wp (scr_off_k_add_lt 13 hi13 (by rw [List.length_set, hl2]; exact hcap_lt)) <|
        wp_store_array (t := i32) (by decide) rfl hi13 (by framecalc) fun m5 hm5_raw => ?_
      dsimp only [Arg.val] at hm5_raw
      have hm5 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf
          ((scrj2.set (4224 + 21 * mv.toNat + cid.toNat) other).set
            (4224 + 13 * mv.toNat + cid.toNat) 0xFFFFFFFF#32) ⋆ R) m5 := by framecalc
      let scr5 := (scrj2.set (4224 + 21 * mv.toNat + cid.toNat) other).set
        (4224 + 13 * mv.toNat + cid.toNat) 0xFFFFFFFF#32
      have hl5 : scr5.length = scr0.length := by simp [scr5, hl2]
      have hk5 : FidPropKeep scr0 mv.toNat scr5 :=
        fidPropKeep_set_noncl hmv_eq
          (fidPropKeep_set_noncl hmv_eq hkj2 (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
          (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      have hi45_r := scr_reg_lt 45 2 (x := repl.toNat) (by omega) (hl5 ▸ hbge)
      refine scr_off_load_wp (scr_off_k_add_lt 45 hi45_r (hl5 ▸ hcap_lt)) hi45_r hm5 ?_
      let tr := scr5[4224 + 45 * mv.toNat + repl.toNat]'hi45_r
      have htr_eq : repl.toNat ≠ flit.toNat →
          tr = scra[4224 + 45 * mv.toNat + repl.toNat]?.getD 0#32 := fun hne_rf => by
        have h1 : scr5[4224 + 45 * mv.toNat + repl.toNat]? =
            scrj2[4224 + 45 * mv.toNat + repl.toNat]? := by
          dsimp only [scr5]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        have h2 := hwtj2 repl.toNat hrepl_lt; simp only [hne_rf, false_and, ite_false] at h2
        rw [← Option.some_inj, ← List.getElem?_eq_getElem hi45_r, h1, h2,
          List.getElem?_eq_getElem (by rw [hla]; omega), Option.getD_some]
      -- Join J3 before storing wtail[repl] = cid
      refine wp_join0 (fun mj3 => ∃ scrj3, FidPropKeep scr0 mv.toNat scrj3 ∧
          (∀ idx < scra.length,
            (idx < 4224 + 11 * mv.toNat ∨
              (4224 + 29 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
              (4224 + 47 * mv.toNat ≤ idx ∧ idx ≠ 4224 + 47 * mv.toNat + off.toNat ∧
                idx ≠ 4224 + 47 * mv.toNat + off.toNat + 1 ∧
                idx ≠ 4224 + 47 * mv.toNat + off.toNat + ri.toNat)) →
            scrj3[idx]? = scra[idx]?) ∧
          scrj3[4224 + 47 * mv.toNat + off.toNat]?.getD 0#32 = other ∧
          scrj3[4224 + 47 * mv.toNat + off.toNat + 1]?.getD 0#32 = repl ∧
          scrj3[4224 + 47 * mv.toNat + off.toNat + ri.toNat]?.getD 0#32 = flit ∧
          (repl.toNat ≠ flit.toNat →
            (∀ l < 2 * nv.toNat,
              if l = repl.toNat then
                if 8 * mv.toNat ≤ (scra[4224 + 45 * mv.toNat + repl.toNat]?.getD 0#32).toNat then
                  scrj3[4224 + 11 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = cid
                else scrj3[4224 + 11 * mv.toNat + l]? = scra[4224 + 11 * mv.toNat + l]?
              else if l = flit.toNat ∧ 2 * nc.toNat ≤ prev.toNat then
                scrj3[4224 + 11 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = next
              else scrj3[4224 + 11 * mv.toNat + l]? = scra[4224 + 11 * mv.toNat + l]?) ∧
            (∀ l < 2 * nv.toNat,
              if l = flit.toNat ∧ scra[4224 + 45 * mv.toNat + flit.toNat]?.getD 0#32 = cid then
                scrj3[4224 + 45 * mv.toNat + l]?.getD 0xFFFFFFFF#32 =
                  (if 2 * nc.toNat ≤ prev.toNat then 0xFFFFFFFF#32 else prev)
              else scrj3[4224 + 45 * mv.toNat + l]? = scra[4224 + 45 * mv.toNat + l]?) ∧
            (∀ u < 8 * mv.toNat,
              if (scra[4224 + 45 * mv.toNat + repl.toNat]?.getD 0#32).toNat < 8 * mv.toNat ∧
                  u = (scra[4224 + 45 * mv.toNat + repl.toNat]?.getD 0#32).toNat then
                scrj3[4224 + 13 * mv.toNat + u]?.getD 0xFFFFFFFF#32 = cid
              else if u = cid.toNat then
                scrj3[4224 + 13 * mv.toNat + u]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
              else if prev.toNat < 2 * nc.toNat ∧ u = prev.toNat then
                scrj3[4224 + 13 * mv.toNat + u]?.getD 0xFFFFFFFF#32 = next
              else scrj3[4224 + 13 * mv.toNat + u]? = scra[4224 + 13 * mv.toNat + u]?) ∧
            (∀ u < 8 * mv.toNat,
              if u = cid.toNat then scrj3[4224 + 21 * mv.toNat + u]?.getD 0#32 = other
              else scrj3[4224 + 21 * mv.toNat + u]? = scra[4224 + 21 * mv.toNat + u]?)) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrj3 ⋆ R) mj3)
        (fun _ mj3 ⟨scrj3, hkj3, hprj3, har0j3, har1j3, harrij3, hsemj3, hmj3⟩ => by
          rw [Blocks.get_here]; have hl3' : scrj3.length = scr0.length := hkj3.len
          have hi45_r3 := scr_reg_lt 45 2 (x := repl.toNat) (by omega) (hl3' ▸ hbge)
          refine scr_off_store_wp (scr_off_k_add_lt 45 hi45_r3 (hl3' ▸ hcap_lt))
            hi45_r3 hmj3 fun mf hmf => ?_
          refine hJloop (scrj3.set (4224 + 45 * mv.toNat + repl.toNat) cid) prev mf
            (fidPropKeep_set_noncl hmv_eq hkj3 (Or.inr (Or.inr (Or.inr (by omega)))))
            (fun hinv0 => ?_)
            (by
              rw [List.getElem?_set_ne (by omega)]
              exact hprj3 4196 (by omega) (Or.inl (by omega)))
            hmf
          have hsem0 := hsema hinv0
          have hne_rf : repl.toNat ≠ flit.toNat := fun heq =>
            hrepl_nf (heq ▸ propWatchSem_flit_false hsem0)
          have ⟨hwh3, hwt3, hwn3, hwb3⟩ := hsemj3 hne_rf
          refine propWatchSem_d7d_replace hmva hmv_hi hnc_le (hnva ▸ hflit) hcid hnext hoff hsz
            hoth_eq (hnva ▸ hother) hri_ge hri_lt hrepl_eq (hnva ▸ hrepl_lt) hrepl_nf hsem0
            (by rw [List.length_set, hl3', hla])
            (fun idx hi hor => by
              rw [List.getElem?_set_ne (by rcases hor with _ | ⟨_, _⟩ | ⟨_, _, _, _⟩ <;> omega)]
              exact hprj3 idx hi hor)
            (by rw [List.getElem?_set_ne (by omega)]; exact har0j3)
            (by rw [List.getElem?_set_ne (by omega)]; exact har1j3)
            (by rw [List.getElem?_set_ne (by omega)]; exact harrij3)
            (fun l hl => by
              rw [hnva] at hl; have h1 := hwh3 l hl
              by_cases hlr : l = repl.toNat
              · subst hlr; simp only [ite_true] at h1 ⊢
                split at * <;> (rw [List.getElem?_set_ne (by omega)]; exact h1)
              · simp only [hlr, ite_false] at h1 ⊢
                split at * <;> (rw [List.getElem?_set_ne (by omega)]; exact h1))
            (fun l hl => by
              rw [hnva] at hl
              by_cases hlr : l = repl.toNat
              · subst hlr; simp only [ite_true, List.getElem?_set_self hi45_r3, Option.getD_some]
              · simp only [hlr, ite_false]; have h1 := hwt3 l hl
                split at * <;> (rw [List.getElem?_set_ne (by omega)]; exact h1))
            (fun u hu => by
              have h1 := hwn3 u hu
              split at *
              · rw [List.getElem?_set_ne (by omega)]; exact h1
              · split at *
                · rw [List.getElem?_set_ne (by omega)]; exact h1
                · split at * <;> (rw [List.getElem?_set_ne (by omega)]; exact h1))
            (fun u hu => by
              have h1 := hwb3 u hu
              split at * <;> (rw [List.getElem?_set_ne (by omega)]; exact h1)))
        (fun J3 hJ3 => ?_)
      refine head_wp_shl_imm rfl rfl <| scr_jnz_uge (fun htr_ge => ?_) (fun htr_lt => ?_)
      · change (mv4 <<< (1 : Nat)).toNat ≤ tr.toNat at htr_ge; rw [hmc2] at htr_ge
        have hi11_r := scr_reg_lt 11 2 (x := repl.toNat) (by omega) (hl5 ▸ hbge)
        refine scr_off_store_wp (scr_off_k_add_lt 11 hi11_r (hl5 ▸ hcap_lt))
          hi11_r hm5 fun m6 hm6 => ?_
        have hne6 : ∀ idx, idx ≠ 4224 + 11 * mv.toNat + repl.toNat ∧
            idx ≠ 4224 + 13 * mv.toNat + cid.toNat ∧ idx ≠ 4224 + 21 * mv.toNat + cid.toNat →
            (scr5.set (4224 + 11 * mv.toNat + repl.toNat) cid)[idx]? = scrj2[idx]? :=
          fun _ ⟨h1, h2, h3⟩ => by
            rw [List.getElem?_set_ne h1.symm]; dsimp only [scr5]
            rw [List.getElem?_set_ne h2.symm, List.getElem?_set_ne h3.symm]
        refine head_wp_jump rfl rfl (hJ3 m6 ⟨scr5.set (4224 + 11 * mv.toNat + repl.toNat) cid,
          fidPropKeep_set_noncl hmv_eq hk5 (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))),
          fun idx hi hor =>
            (hne6 idx (by rcases hor with _ | ⟨_, _⟩ | ⟨_, _, _, _⟩ <;> omega)).trans
              (hprj2 idx hi hor),
          by rw [hne6 _ (by omega)]; exact har0j2,
          by rw [hne6 _ (by omega)]; exact har1j2,
          by rw [hne6 _ (by omega)]; exact harrij2,
          fun hne_rf => ?_, hm6⟩)
        have htr_s := htr_eq hne_rf
        refine ⟨fun l hl => ?_, fun l hl => ?_, fun u hu => ?_, fun u hu => ?_⟩
        · by_cases hlr : l = repl.toNat
          · subst hlr; rw [← htr_s]
            simp only [ite_true, htr_ge, List.getElem?_set_self hi11_r, Option.getD_some]
          · simp only [hlr, ite_false]; have h1 := hwhj2 l hl
            split at * <;> (rw [hne6 _ (by omega)]; exact h1)
        · have h1 := hwtj2 l hl
          split at * <;> (rw [hne6 _ (by omega)]; exact h1)
        · rw [← htr_s]
          simp only [show ¬ (tr.toNat < 8 * mv.toNat ∧ u = tr.toNat) by omega, ite_false]
          by_cases huc : u = cid.toNat
          · subst huc; simp only [ite_true]
            rw [List.getElem?_set_ne (by omega)]; dsimp only [scr5]
            rw [List.getElem?_set_self hi13, Option.getD_some]
          · simp only [huc, ite_false]; have h1 := hwnj2 u hu
            split at * <;> (rw [hne6 _ (by omega)]; exact h1)
        · by_cases huc : u = cid.toNat
          · subst huc; simp only [ite_true]
            rw [List.getElem?_set_ne (by omega)]; dsimp only [scr5]
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hi21, Option.getD_some]
          · simp only [huc, ite_false]
            rw [hne6 _ (by omega)]; exact hwbj2 u hu
      · change tr.toNat < (mv4 <<< (1 : Nat)).toNat at htr_lt; rw [hmc2] at htr_lt
        have hi13_t := scr_reg_lt 13 8 htr_lt (hl5 ▸ hbge)
        refine scr_off_store_wp (scr_off_k_add_lt 13 hi13_t (hl5 ▸ hcap_lt))
          hi13_t hm5 fun m6 hm6 => ?_
        have hne6 : ∀ idx, idx ≠ 4224 + 13 * mv.toNat + tr.toNat ∧
            idx ≠ 4224 + 13 * mv.toNat + cid.toNat ∧ idx ≠ 4224 + 21 * mv.toNat + cid.toNat →
            (scr5.set (4224 + 13 * mv.toNat + tr.toNat) cid)[idx]? = scrj2[idx]? :=
          fun _ ⟨h1, h2, h3⟩ => by
            rw [List.getElem?_set_ne h1.symm]; dsimp only [scr5]
            rw [List.getElem?_set_ne h2.symm, List.getElem?_set_ne h3.symm]
        refine head_wp_jump rfl rfl (hJ3 m6 ⟨scr5.set (4224 + 13 * mv.toNat + tr.toNat) cid,
          fidPropKeep_set_noncl hmv_eq hk5 (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))),
          fun idx hi hor =>
            (hne6 idx (by rcases hor with _ | ⟨_, _⟩ | ⟨_, _, _, _⟩ <;> omega)).trans
              (hprj2 idx hi hor),
          by rw [hne6 _ (by omega)]; exact har0j2,
          by rw [hne6 _ (by omega)]; exact har1j2,
          by rw [hne6 _ (by omega)]; exact harrij2,
          fun hne_rf => ?_, hm6⟩)
        have htr_s := htr_eq hne_rf
        refine ⟨fun l hl => ?_, fun l hl => ?_, fun u hu => ?_, fun u hu => ?_⟩
        · by_cases hlr : l = repl.toNat
          · subst hlr; rw [← htr_s]
            simp only [ite_true, show ¬ 8 * mv.toNat ≤ tr.toNat by omega, ite_false]
            have h1 := hwhj2 repl.toNat hrepl_lt; simp only [hne_rf, false_and, ite_false] at h1
            rw [hne6 _ (by omega)]; exact h1
          · simp only [hlr, ite_false]; have h1 := hwhj2 l hl
            split at * <;> (rw [hne6 _ (by omega)]; exact h1)
        · have h1 := hwtj2 l hl
          split at * <;> (rw [hne6 _ (by omega)]; exact h1)
        · rw [← htr_s]
          by_cases hut : u = tr.toNat
          · subst hut
            simp only [htr_lt, true_and, ite_true, List.getElem?_set_self hi13_t, Option.getD_some]
          · simp only [hut, and_false, ite_false]
            by_cases huc : u = cid.toNat
            · subst huc; simp only [ite_true]
              rw [List.getElem?_set_ne (by omega)]; dsimp only [scr5]
              rw [List.getElem?_set_self hi13, Option.getD_some]
            · simp only [huc, ite_false]; have h1 := hwnj2 u hu
              split at * <;> (rw [hne6 _ (by omega)]; exact h1)
        · by_cases huc : u = cid.toNat
          · subst huc; simp only [ite_true]
            rw [List.getElem?_set_ne (by omega)]; dsimp only [scr5]
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hi21, Option.getD_some]
          · simp only [huc, ite_false]
            rw [hne6 _ (by omega)]; exact hwbj2 u hu
    · have hl1 : scrj1.length = scr0.length := hkj1.len
      have hi45_f := scr_reg_lt 45 2 (x := flit.toNat) (by omega) (hl1 ▸ hbge)
      refine scr_off_load_wp (scr_off_k_add_lt 45 hi45_f (hl1 ▸ hcap_lt)) hi45_f hmj1 ?_
      have hwt_f_eq : scrj1[4224 + 45 * mv.toNat + flit.toNat]'hi45_f =
          scra[4224 + 45 * mv.toNat + flit.toNat]?.getD 0#32 := by
        rw [← Option.some_inj, ← List.getElem?_eq_getElem hi45_f, hwtj1 flit.toNat hflit,
          List.getElem?_eq_getElem (by rw [hla]; omega), Option.getD_some]
      refine head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun hwt_eq => ?_) (fun hwt_ne => ?_)
      · have hwt_eq' : scra[4224 + 45 * mv.toNat + flit.toNat]?.getD 0#32 = cid := by
          rw [← hwt_f_eq]; exact beq_iff_eq.mp hwt_eq
        refine head_wp_add rfl rfl <| scr_ptr_wp (scr_off_k_add_lt 45 hi45_f (hl1 ▸ hcap_lt)) ?_
        refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun v => (v, ()))
          (fun v => v = if 2 * nc.toNat ≤ prev.toNat then 0xFFFFFFFF#32 else prev)
          (fun _ v hv => by
            rw [Blocks.get_here]
            refine scr_store_at_wp hi45_f hmj1 fun m4 hm4 => ?_
            refine head_wp_jump rfl rfl (hJ2 m4 ⟨scrj1.set (4224 + 45 * mv.toNat + flit.toNat) v,
              fidPropKeep_set_noncl hmv_eq hkj1 (Or.inr (Or.inr (Or.inr (by omega)))),
              fun idx hi hor => by
                rw [List.getElem?_set_ne (by rcases hor with _ | ⟨_, _⟩ | ⟨_, _, _, _⟩ <;> omega)]
                exact hprj1 idx hi hor,
              by rw [List.getElem?_set_ne (by omega)]; exact har0j1,
              by rw [List.getElem?_set_ne (by omega)]; exact har1j1,
              by rw [List.getElem?_set_ne (by omega)]; exact harrij1,
              fun l hl => by
                have h1 := hwhj1 l hl
                by_cases hcond : l = flit.toNat ∧ 2 * nc.toNat ≤ prev.toNat
                · simp only [hcond] at h1 ⊢; rw [List.getElem?_set_ne (by omega)]; exact h1
                · simp only [hcond, ite_false] at h1 ⊢
                  rw [List.getElem?_set_ne (by omega)]; exact h1,
              fun l hl => by
                by_cases hlf : l = flit.toNat
                · subst hlf
                  simp only [true_and, hwt_eq', ite_true, List.getElem?_set_self hi45_f,
                    Option.getD_some, hv]
                · simp only [hlf, false_and, ite_false]
                  rw [List.getElem?_set_ne (by omega)]; exact hwtj1 l hl,
              fun u hu => by
                have h1 := hwnj1 u hu
                by_cases hcond : prev.toNat < 2 * nc.toNat ∧ u = prev.toNat
                · simp only [hcond] at h1 ⊢; rw [List.getElem?_set_ne (by omega)]; exact h1
                · simp only [hcond, ite_false] at h1 ⊢
                  rw [List.getElem?_set_ne (by omega)]; exact h1,
              fun u hu => by rw [List.getElem?_set_ne (by omega)]; exact hwbj1 u hu, hm4⟩))
          (fun Jv hJv => by
            refine head_wp_shl_imm rfl rfl <| scr_jnz_uge (fun hge => ?_) (fun hlt => ?_)
            · change (nc <<< (1 : Nat)).toNat ≤ prev.toNat at hge; rw [hnc2] at hge
              exact head_wp_jump rfl rfl (hJv 0xFFFFFFFF#32 (by simp [hge]))
            · change prev.toNat < (nc <<< (1 : Nat)).toNat at hlt; rw [hnc2] at hlt
              exact head_wp_jump rfl rfl
                (hJv prev (by simp [show ¬ 2 * nc.toNat ≤ prev.toNat by omega])))
      · have hwt_ne' : scra[4224 + 45 * mv.toNat + flit.toNat]?.getD 0#32 ≠ cid := by
          rw [← hwt_f_eq]; exact beq_eq_false_iff_ne.mp hwt_ne
        exact head_wp_jump rfl rfl (hJ2 mj1 ⟨scrj1, hkj1, hprj1, har0j1, har1j1, harrij1, hwhj1,
          fun l hl => by simp only [hwt_ne', and_false, ite_false]; exact hwtj1 l hl,
          hwnj1, hwbj1, hmj1⟩)
  · refine head_wp_shl_imm rfl rfl <| scr_jnz_uge (fun hge => ?_) (fun hlt => ?_)
    · change (nc <<< (1 : Nat)).toNat ≤ prev.toNat at hge; rw [hnc2] at hge
      have hi11_f := scr_reg_lt 11 2 (x := flit.toNat) (by omega) (hl3 ▸ hbge)
      refine scr_off_store_wp (scr_off_k_add_lt 11 hi11_f (hl3 ▸ hcap_lt))
        hi11_f hm3 fun m4 hm4 => ?_
      refine head_wp_jump rfl rfl (hJ1 m4 ⟨_,
        fidPropKeep_set_noncl hmv_eq hk3 (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))),
        fun idx hi hor => by
          rw [List.getElem?_set_ne (by rcases hor with _ | ⟨_, _⟩ | ⟨_, _, _, _⟩ <;> omega)]
          exact hscr3_ne idx (by rcases hor with _ | ⟨_, _⟩ | ⟨_, _, _, _⟩ <;> omega),
        by rw [List.getElem?_set_ne (by omega)]; exact har0_3,
        by rw [List.getElem?_set_ne (by omega)]; exact har1_3,
        by rw [List.getElem?_set_ne (by omega)]; exact harri_3,
        fun l hl => by
          by_cases hlf : l = flit.toNat
          · subst hlf
            simp only [true_and, hge, ite_true, List.getElem?_set_self hi11_f, Option.getD_some]
          · simp only [hlf, false_and, ite_false]
            rw [List.getElem?_set_ne (by omega)]; exact hscr3_ne _ (by omega),
        fun l hl => by rw [List.getElem?_set_ne (by omega)]; exact hscr3_ne _ (by omega),
        fun u hu => by
          simp only [show ¬ prev.toNat < 2 * nc.toNat by omega, false_and, ite_false]
          rw [List.getElem?_set_ne (by omega)]; exact hscr3_ne _ (by omega),
        fun u hu => by rw [List.getElem?_set_ne (by omega)]; exact hscr3_ne _ (by omega), hm4⟩)
    · change prev.toNat < (nc <<< (1 : Nat)).toNat at hlt; rw [hnc2] at hlt
      have hi13_p := scr_reg_lt 13 8 (x := prev.toNat) (by omega) (hl3 ▸ hbge)
      refine scr_off_store_wp (scr_off_k_add_lt 13 hi13_p (hl3 ▸ hcap_lt))
        hi13_p hm3 fun m4 hm4 => ?_
      refine head_wp_jump rfl rfl (hJ1 m4 ⟨_,
        fidPropKeep_set_noncl hmv_eq hk3 (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))),
        fun idx hi hor => by
          rw [List.getElem?_set_ne (by rcases hor with _ | ⟨_, _⟩ | ⟨_, _, _, _⟩ <;> omega)]
          exact hscr3_ne idx (by rcases hor with _ | ⟨_, _⟩ | ⟨_, _, _, _⟩ <;> omega),
        by rw [List.getElem?_set_ne (by omega)]; exact har0_3,
        by rw [List.getElem?_set_ne (by omega)]; exact har1_3,
        by rw [List.getElem?_set_ne (by omega)]; exact harri_3,
        fun l hl => by
          simp only [show ¬ 2 * nc.toNat ≤ prev.toNat by omega, and_false, ite_false]
          rw [List.getElem?_set_ne (by omega)]; exact hscr3_ne _ (by omega),
        fun l hl => by rw [List.getElem?_set_ne (by omega)]; exact hscr3_ne _ (by omega),
        fun u hu => by
          by_cases hup : u = prev.toNat
          · subst hup
            simp only [hlt, true_and, ite_true, List.getElem?_set_self hi13_p, Option.getD_some]
          · simp only [hup, and_false, ite_false]
            rw [List.getElem?_set_ne (by omega)]; exact hscr3_ne _ (by omega),
        fun u hu => by rw [List.getElem?_set_ne (by omega)]; exact hscr3_ne _ (by omega), hm4⟩)

public theorem fidProp_repl_wp (Γ : Env) (Fr : Fa1Frame) (h : FullHdr) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [i32]) (X : XPost) (scr0 scra : List (BitVec 32))
    (mv4 flit cid prev next wsteps' other off sz c_id : BitVec 32)
    (ticks1 props' : BitVec 64) (J_loop : Cont [i64, i64, i32, i32, i32]) (ma : Mem 64)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" (defKittenAddTicksSpecWith Fr))
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0) (h4214 : 4214 < scr0.length) :
    let mv := scr0[4214]'h4214
    let nv := scr0[4192]'(by have := fidK6BufOk_fit hok; omega)
    let nc := scr0[4193]'(by have := fidK6BufOk_fit hok; omega)
    let acap := scr0[4207]'(by have := fidK6BufOk_fit hok; omega)
    256 ≤ mv.toNat → mv.toNat ≤ 8192 → nv.toNat ≤ mv.toNat → nc.toNat ≤ 4 * mv.toNat →
    4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length →
    4224 + 47 * mv.toNat ≤ scr0.length → scr0.length < 2 ^ 30 →
    mv4.toNat = 4 * mv.toNat →
    flit.toNat < 2 * nv.toNat → cid.toNat < 2 * nc.toNat →
    c_id = cid >>> (1 : Nat) →
    next = scra[4224 + 13 * mv.toNat + cid.toNat]?.getD 0#32 →
    off = scra[4224 + 29 * mv.toNat + cid.toNat / 2]?.getD 0#32 →
    sz = scra[4224 + 33 * mv.toNat + cid.toNat / 2]?.getD 0#32 &&& 0xFFFF#32 →
    other =
      BitVec.ofNat 32 (dk6Lit scra (cid.toNat / 2) 0) ^^^
      BitVec.ofNat 32 (dk6Lit scra (cid.toNat / 2) 1) ^^^ flit →
    other.toNat < 2 * nv.toNat →
    2 ≤ sz.toNat → sz.toNat ≤ 65535 → off.toNat + sz.toNat ≤ acap.toNat →
    FidPropKeep scr0 mv.toNat scra →
    (DefK6Inv scr0 → PropWatchSem scr0 scra mv nc flit prev cid) →
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) ma →
    (∀ (scrb : List (BitVec 32)) (prev' : BitVec 32) (mb : Mem 64),
      FidPropKeep scr0 mv.toNat scrb →
      (DefK6Inv scr0 → PropWatchSem scr0 scrb mv nc flit prev' next) → scrb[4196]? = scra[4196]? →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb →
      wp Γ Q X (Expr.jump J_loop (Arg.var ticks1, Arg.var props', Arg.var prev',
        Arg.var next, Arg.var wsteps', ())) mb) →
    (∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidPropKeep scr0 mv.toNat scrb →
      DefK6PropPost scr0 c_id scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb →
      Q (c_id, ()) mb) →
    wp Γ Q X (fidPropReplExpr h.scratch_buf hp mv mv4 nv nc flit cid prev next wsteps' other
      off sz c_id ticks1 props' J_loop) ma := by
  intro mv nv nc acap hmv_lo hmv_hi hnv_le hnc_le hlen_scr hbge hcap_lt hmv4
    hflit hcid hc_id hnext hoff hsz hoth_eq hother hsz_ge hsz_le hos_le hka hsema hma hJloop hQret
  have h4192 : 4192 < scr0.length := by omega
  have h4193 : 4193 < scr0.length := by omega
  have hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv := scr_getElem_getD h4214 |>.symm
  have hnv_eq : scr0[fkhNv]?.getD 0#32 = nv := scr_getElem_getD h4192 |>.symm
  have hnc_eq : scr0[fkhNc]?.getD 0#32 = nc := scr_getElem_getD h4193 |>.symm
  have hmva : scra[fkhMaxV]?.getD 0#32 = mv := fidPropKeep_mv hmv_eq hka
  have hnva : scra[fkhNv]?.getD 0#32 = nv := by rw [hka.lo fkhNv (by decide), hnv_eq]
  have hla : scra.length = scr0.length := hka.len
  have hmin : fidK6MinLen ≤ scr0.length := fidK6BufOk_min_len hok
  have hnc2 : (nc <<< (1 : Nat)).toNat = 2 * nc.toNat := scr_bv32_shl1_nat (by omega)
  have hmc2 : (mv4 <<< (1 : Nat)).toNat = 8 * mv.toNat := by
    rw [scr_bv32_shl1_nat (by omega), hmv4]; omega
  have hflit_2mv : flit.toNat < 2 * mv.toNat := by omega
  have hother_2mv : other.toNat < 2 * mv.toNat := by omega
  dsimp only [fidPropReplExpr]
  refine wp_join_state_pure (ts := [i32, i32, i32])
    (α := BitVec 32 × BitVec 32 × BitVec 32) (fun x => (x.1, x.2.1, x.2.2, ()))
    (fun x =>
      (x.2.1 = 4294967295#32 ∧
        ∀ r, 2 ≤ r → r < sz.toNat →
          (scra[4224 + 47 * mv.toNat + off.toNat + r]?.getD 0#32).toNat < 2 * nv.toNat →
          scra[4224 + 9 * mv.toNat +
            (scra[4224 + 47 * mv.toNat + off.toNat + r]?.getD 0#32).toNat]?.getD 0#32 = 2#32) ∨
      (2 ≤ x.2.1.toNat ∧ x.2.1.toNat < sz.toNat ∧ x.2.2.toNat < 2 * nv.toNat ∧
        x.2.2 = scra[4224 + 47 * mv.toNat + off.toNat + x.2.1.toNat]?.getD 0#32 ∧
        scra[4224 + 9 * mv.toNat + x.2.2.toNat]?.getD 0#32 ≠ 2#32)) ?_ ?_
  · rintro _ ⟨_, ri, repl⟩ hcand
    dsimp only at hcand
    rw [Blocks.get_here]
    refine head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun hri_ne => ?_) (fun hri_eq => ?_)
    · have hri_ne' : ri ≠ 4294967295#32 := bne_iff_ne.mp hri_ne
      rcases hcand with ⟨hbad, _⟩ | ⟨hri_ge, hri_lt, hrepl_lt, hrepl_eq, hrepl_nf⟩
      · exact absurd hbad hri_ne'
      exact fidProp_repl_move_wp Γ h hp R Q X scr0 scra mv mv4 nv nc acap flit cid prev next
        wsteps' other off sz ri repl ticks1 props' J_loop ma hmv_eq hnv_eq hmv_lo hmv_hi hnv_le
        hnc_le hlen_scr hbge hcap_lt hmv4 hflit hcid hnext hoff hsz hoth_eq hother hsz_ge hsz_le
        hos_le hri_ge hri_lt hrepl_lt hrepl_eq hrepl_nf hka hsema hma hJloop
    · have hri_eq' : ri = 4294967295#32 := bne_eq_false_iff_eq.mp hri_eq
      rcases hcand with ⟨_, htail⟩ | ⟨_, hri_lt, _, _, _⟩
      · have hi21 := scr_reg_lt 21 8 (x := cid.toNat) (by omega) (hla ▸ hbge)
        refine scr_off_store_wp (scr_off_k_add_lt 21 hi21 (hla ▸ hcap_lt)) hi21 hma fun m1 hm1 => ?_
        let scr1 := scra.set (4224 + 21 * mv.toNat + cid.toNat) other
        have hl1 : scr1.length = scr0.length := by rw [List.length_set, hla]
        have hk1 : FidPropKeep scr0 mv.toNat scr1 :=
          fidPropKeep_set_noncl hmv_eq hka (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        have hsem1 : DefK6Inv scr0 → PropWatchSem scr0 scr1 mv nc flit prev cid := fun hinv0 =>
          propWatchSem_wblit_ok hmva hmv_hi hnc_le (hnva ▸ hflit) hcid (hnva ▸ hother) (hsema hinv0)
        have h4196_1 : scr1[4196]? = scra[4196]? := List.getElem?_set_ne (by omega)
        have hi9 := scr_reg_lt 9 2 (x := other.toNat) (by omega) (hl1 ▸ hbge)
        refine scr_off_load_wp (scr_off_k_add_lt 9 hi9 (hl1 ▸ hcap_lt)) hi9 hm1 ?_
        let ov := scr1[4224 + 9 * mv.toNat + other.toNat]'hi9
        have hov_eq : ov = scra[4224 + 9 * mv.toNat + other.toNat]?.getD 0#32 := by
          dsimp only [ov, scr1]
          rw [List.getElem_set_ne (by omega), scr_getElem_getD]
        have htail_sem : DefK6Inv scr0 →
            ∀ r, 2 ≤ r → r < dk6Sz scra (cid.toNat / 2) →
              scra[4224 + 9 * mv.toNat + dk6Lit scra (cid.toNat / 2) r]?.getD 0#32 = 2#32 :=
          fun hinv0 r hr1 hr2 => by
            have hsem0 := hsema hinv0
            have hsz_dk : dk6Sz scra (cid.toNat / 2) = sz.toNat := by
              dsimp only [dk6Sz, dk6Meta]; rw [hmva, ← hsz]
            have hoff_dk : dk6Off scra (cid.toNat / 2) = off.toNat := by
              dsimp only [dk6Off]; rw [hmva, ← hoff]
            have hcid_lt : cid.toNat / 2 < (scra[fkhNc]?.getD 0#32).toNat := by
              have := hka.nc_le; rw [hnc_eq] at this; omega
            have hlr_lt := ((propWatchSem_inv hsem0).1.2.1.2.2.1 (cid.toNat / 2) hcid_lt).2.1 r hr2
            rw [hnva] at hlr_lt
            have hlit_d : dk6Lit scra (cid.toNat / 2) r =
                (scra[4224 + 47 * mv.toNat + off.toNat + r]?.getD 0#32).toNat := by
              dsimp only [dk6Lit]; rw [hmva, hoff_dk]
            rw [hlit_d] at hlr_lt ⊢
            exact htail r hr1 (by omega) hlr_lt
        refine scr_jnz_eq_imm (fun hov2 => ?_) (fun _ => ?_)
        · refine head_wp_sext rfl (by decide) <| head_wp_lshr rfl rfl <|
            head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
          refine fidProp_call_add_ticks hTicks hmv_eq hFr hmin hm1 hk1 fun tk' mb hkb _ hmb => ?_
          refine hQret _ mb hkb (fun hinv0 => ?_) hmb
          have hsem0 := hsema hinv0
          have hsem1' := hsem1 hinv0
          have ⟨hinv_tk, horig_tk⟩ :=
            dk6_inv_of_set_ticks (tk := tk') hk1.buf (propWatchSem_inv hsem1').1
          have hconf := propWatchSem_long_conflict hmva hnc_le (hnva ▸ hflit) hcid hoth_eq
            (hnva ▸ hother) (by rw [← hov_eq]; exact hov2) (htail_sem hinv0) hsem0
          refine ⟨hinv_tk, dk6_origPres_trans (propWatchSem_inv hsem1').2 horig_tk, fun _ => ?_⟩
          rw [hc_id]
          have hnc_eq_1 : (scr1.set fkhTicks tk')[fkhNc]? = scra[fkhNc]? := by
            rw [List.getElem?_set_ne (by decide)]; dsimp only [scr1]
            rw [List.getElem?_set_ne (by unfold fkhNc; omega)]
          have hte_eq_1 : (scr1.set fkhTicks tk')[fkhTrlEnd]? = scra[fkhTrlEnd]? := by
            rw [List.getElem?_set_ne (by decide)]; dsimp only [scr1]
            rw [List.getElem?_set_ne (by unfold fkhTrlEnd; omega)]
          have hmv_eq_1 : (scr1.set fkhTicks tk')[fkhMaxV]? = scra[fkhMaxV]? := by
            rw [List.getElem?_set_ne (by decide)]; dsimp only [scr1]
            rw [List.getElem?_set_ne (by unfold fkhMaxV; omega)]
          have hsz_1 : dk6Sz (scr1.set fkhTicks tk') (cid >>> (1 : Nat)).toNat =
              dk6Sz scra (cid >>> (1 : Nat)).toNat := by
            dsimp only [dk6Sz, dk6Meta]
            rw [hmv_eq_1, hmva, List.getElem?_set_ne (by unfold fkhTicks; omega)]
            dsimp only [scr1]; rw [List.getElem?_set_ne (by omega)]
          have hlit_1 : ∀ k, dk6Lit (scr1.set fkhTicks tk') (cid >>> (1 : Nat)).toNat k =
              dk6Lit scra (cid >>> (1 : Nat)).toNat k := fun k => by
            dsimp only [dk6Lit, dk6Off]
            have h29 : (scr1.set fkhTicks tk')[4224 + 29 * mv.toNat + (cid >>> (1 : Nat)).toNat]? =
                scra[4224 + 29 * mv.toNat + (cid >>> (1 : Nat)).toNat]? := by
              rw [List.getElem?_set_ne (by unfold fkhTicks; omega)]
              exact List.getElem?_set_ne (by omega)
            rw [hmv_eq_1, hmva, h29, List.getElem?_set_ne (by unfold fkhTicks; omega)]
            dsimp only [scr1]; rw [List.getElem?_set_ne (by omega)]
          refine ⟨by rw [hnc_eq_1]; exact hconf.1, fun k hk => ?_⟩
          rw [hsz_1] at hk
          obtain ⟨i, hi, heq⟩ := hconf.2 k hk
          refine ⟨i, by rw [hte_eq_1]; exact hi, ?_⟩
          have hte_le := (propWatchSem_inv hsem0).1.2.2.2.2.1.1
          rw [hnva] at hte_le
          rw [hmv_eq, hlit_1 k, List.getElem?_set_ne (by unfold fkhTicks; omega)]
          rw [List.getElem?_set_ne (by omega)]; exact heq
        · refine wp_join0 (fun mj => ∃ scrb, FidPropKeep scr0 mv.toNat scrb ∧
              (DefK6Inv scr0 → PropWatchSem scr0 scrb mv nc flit cid next) ∧
              scrb[4196]? = scra[4196]? ∧
              (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mj)
            (fun _ mj ⟨scrb, hkb, hsemb, h4196b, hmj⟩ => by
              rw [Blocks.get_here]; exact hJloop scrb cid mj hkb hsemb h4196b hmj)
            (fun Js hJs => ?_)
          have hnext_1 : next = scr1[4224 + 13 * mv.toNat + cid.toNat]?.getD 0#32 := by
            dsimp only [scr1]; rw [List.getElem?_set_ne (by omega)]; exact hnext
          refine scr_jnz_eq_imm (fun hov0 => ?_) (fun _ => head_wp_jump rfl rfl (hJs m1 ⟨scr1, hk1,
            fun hinv0 => propWatchSem_step_keep (fidPropKeep_mv hmv_eq hk1) hmv_hi hnc_le
              hcid hnext_1 (hsem1 hinv0),
            h4196_1, hm1⟩))
          refine fidProp_call_assign hAssign hmv_eq hFr hm1 hk1
            fun scrb mb hkb hfr hsem_a h4196_b hmb => ?_
          refine head_wp_jump rfl rfl
            (hJs mb ⟨scrb, hkb, fun hinv0 => ?_, h4196_b.trans h4196_1, hmb⟩)
          have hsem1' := hsem1 hinv0
          have hmv1 := fidPropKeep_mv hmv_eq hk1
          have hnv1 : scr1[fkhNv]?.getD 0#32 = nv := by rw [hk1.lo fkhNv (by decide), hnv_eq]
          have hpre1 : DefK6AssignPre scr1 other c_id := by
            rw [hc_id]
            refine propWatchSem_long_assign_pre hmv1 hnc_le (hnv1 ▸ hflit) hcid ?_ (hnv1 ▸ hother)
              (by rw [List.getElem?_eq_getElem hi9, Option.getD_some]; exact hov0) ?_ hsem1'
            · dsimp only [dk6Lit, dk6Off] at hoth_eq ⊢
              rw [hmva] at hoth_eq; rw [hmv1]
              dsimp only [scr1]
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                List.getElem?_set_ne (by omega)]
              exact hoth_eq
            · intro r hr1 hr2
              have hsz1 : dk6Sz scr1 (cid.toNat / 2) = dk6Sz scra (cid.toNat / 2) := by
                dsimp only [dk6Sz, dk6Meta]; rw [hmv1, hmva]
                dsimp only [scr1]; rw [List.getElem?_set_ne (by omega)]
              have hlit1 : dk6Lit scr1 (cid.toNat / 2) r = dk6Lit scra (cid.toNat / 2) r := by
                dsimp only [dk6Lit, dk6Off]; rw [hmv1, hmva]; dsimp only [scr1]
                rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
              rw [hsz1] at hr2; rw [hlit1]
              have hcid_lt : cid.toNat / 2 < (scra[fkhNc]?.getD 0#32).toNat := by
                have := hka.nc_le; rw [hnc_eq] at this; omega
              have hlr_lt :=
                ((propWatchSem_inv (hsema hinv0)).1.2.1.2.2.1 (cid.toNat / 2) hcid_lt).2.1 r hr2
              rw [hnva] at hlr_lt
              dsimp only [scr1]; rw [List.getElem?_set_ne (by omega)]
              exact htail_sem hinv0 r hr1 hr2
          have ⟨hinvb, hvals_nz⟩ := hsem_a hpre1
          have hsem_b := propWatchSem_assign_step hmv1 (hnv1 ▸ hflit) hsem1' hfr hinvb hvals_nz
          have hnext_b : next = scrb[4224 + 13 * mv.toNat + cid.toNat]?.getD 0#32 := by
            have h1 := hfr.2.2.2.2.2.2.1 (4224 + 13 * mv.toNat + cid.toNat) (by rw [hl1]; omega)
            rw [hmv1] at h1; rw [h1 (by omega) (by omega)]; exact hnext_1
          exact propWatchSem_step_keep (fidPropKeep_mv hmv_eq hkb) hmv_hi hnc_le hcid hnext_b hsem_b
      · rw [hri_eq'] at hri_lt; change 4294967295 < sz.toNat at hri_lt; omega
  · intro Js hJs
    refine wp_loop_group (ts := [i32])
      (fun rem (r_i, ()) mi => mi = ma ∧ 2 ≤ r_i.toNat ∧ r_i.toNat ≤ sz.toNat ∧
        rem = sz.toNat - r_i.toNat ∧
        ∀ r, 2 ≤ r → r < r_i.toNat →
          (scra[4224 + 47 * mv.toNat + off.toNat + r]?.getD 0#32).toNat < 2 * nv.toNat →
          scra[4224 + 9 * mv.toNat +
            (scra[4224 + 47 * mv.toNat + off.toNat + r]?.getD 0#32).toNat]?.getD 0#32 = 2#32)
      ?_ (fun L3 hL3 => head_wp_jump rfl rfl (hL3 (sz.toNat - 2) (2#32, ()) ma
        ⟨rfl, by decide, hsz_ge, rfl, fun _ h1 h2 => by change _ < 2 at h2; omega⟩))
    rintro L3 rem ⟨r_i, ⟨⟩⟩ mi hL3 ⟨hmi_eq, hri_ge, hri_le, hrem, hprev_all⟩
    subst mi; subst hrem; rw [Blocks.get_here]
    refine scr_jnz_ult (fun hri_lt => ?_) (fun hri_ge_sz => ?_)
    · change r_i.toNat < sz.toNat at hri_lt
      have hri1 : (r_i + 1#32).toNat = r_i.toNat + 1 := scr_bv32_add1 (by omega)
      have hari_lt : 4224 + 47 * mv.toNat + off.toNat + r_i.toNat < scra.length := by
        rw [hla]; omega
      refine scr_add2_load_wp (scr_off_k_add2 (mv := mv) (a := off) (b := r_i) 47 (by omega))
        hari_lt hma ?_
      let rl := scra[4224 + 47 * mv.toNat + off.toNat + r_i.toNat]'hari_lt
      refine wp_join0 (fun mi' => mi' = ma ∧
          (rl.toNat < 2 * nv.toNat → scra[4224 + 9 * mv.toNat + rl.toNat]?.getD 0#32 = 2#32))
        (fun _ mi' ⟨hmi', hrl_f⟩ => by
          subst mi'; rw [Blocks.get_here]
          refine head_wp_add rfl rfl <| head_wp_jump rfl rfl (hL3 (sz.toNat - (r_i + 1#32).toNat)
            (r_i + 1#32, ()) ma (by omega) ⟨rfl, by omega, by omega, rfl, fun r hr1 hr2 hlt => ?_⟩)
          by_cases hrr : r < r_i.toNat
          · exact hprev_all r hr1 hrr hlt
          · have hreq : r = r_i.toNat := by omega
            subst hreq; rw [List.getElem?_eq_getElem hari_lt, Option.getD_some] at hlt ⊢
            exact hrl_f hlt)
        (fun J4 hJ4 => ?_)
      refine head_wp_shl_imm rfl rfl <| scr_jnz_ult (fun hrl_sh => ?_) (fun hrl_ge => ?_)
      · change rl.toNat < (nv <<< (1 : Nat)).toNat at hrl_sh
        rw [scr_bv32_shl1_nat (by omega)] at hrl_sh
        have hi9_r := scr_reg_lt 9 2 (x := rl.toNat) (by omega) (hla ▸ hbge)
        refine scr_off_load_wp (scr_off_k_add_lt 9 hi9_r (hla ▸ hcap_lt)) hi9_r hma ?_
        refine head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun hne2 => ?_) (fun heq2 => ?_)
        · have hne2' : scra[4224 + 9 * mv.toNat + rl.toNat]?.getD 0#32 ≠ 2#32 := by
            rw [List.getElem?_eq_getElem hi9_r, Option.getD_some]; exact bne_iff_ne.mp hne2
          exact head_wp_jump rfl rfl (hJs (r_i, r_i, rl) (Or.inr ⟨hri_ge, hri_lt, hrl_sh,
            scr_getElem_getD hari_lt, hne2'⟩))
        · have heq2' : scra[4224 + 9 * mv.toNat + rl.toNat]?.getD 0#32 = 2#32 := by
            rw [List.getElem?_eq_getElem hi9_r, Option.getD_some]; exact bne_eq_false_iff_eq.mp heq2
          exact head_wp_jump rfl rfl (hJ4 ma ⟨rfl, fun _ => heq2'⟩)
      · change (nv <<< (1 : Nat)).toNat ≤ rl.toNat at hrl_ge
        rw [scr_bv32_shl1_nat (by omega)] at hrl_ge
        exact head_wp_jump rfl rfl (hJ4 ma ⟨rfl, fun h => by omega⟩)
    · change sz.toNat ≤ r_i.toNat at hri_ge_sz
      have hri_eq : r_i.toNat = sz.toNat := by omega
      exact head_wp_jump rfl rfl (hJs (r_i, 4294967295#32, 0#32)
        (Or.inl ⟨rfl, fun r hr1 hr2 hlt => hprev_all r hr1 (by omega) hlt⟩))

end LeanQbe.T.Examples.Kissat.Proofs.Definition
