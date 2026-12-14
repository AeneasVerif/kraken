/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModProofsGates
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPGenLemmas

/-!
# Top-Level `check_mod_word_miter` WP Proof, `ModuleOk`, & `wordAigAllUnit`
(`Quartz.Backend.WordAigNative.ModProofs`)

Proves the separation-logic WP specifications for the remaining 8 functions of `modWordFns`
(`mw_check_eq_lits`, `mw_check_call_op`, `mw_check_frame`, `mw_check_root_in`, `mw_check_root_po`,
`mw_check_root_rmap`, `mw_check_root_io`, `check_mod_word_miter`), proves `wordAigAllMod_acyclic`,
`Fn.Wf` for all `24` functions of `wordAigAllMod`, `wordAigAllMod_ok`, and packages the unified
arch-free verified `QbeUnit` **`wordAigAllUnit`** serving `check_mod_word_miter` inside ONE single
x86-64 image (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.ShardCoverNative

public section

/-! ## 1. Frame-Slot Bounds, Bit-Packing, & Pointer Helpers -/

/-- `FrameWitOk` universally quantified over all `Aig`s matching `cecBs`. -/
@[expose] def FramePost (pkgBs cecBs witBs : List UInt8) (fr : Nat) : Prop :=
  ∀ (g : Aig),
    g.A = (rdU32At cecBs 8).toNat →
    ∀ (hSz : g.nodes.size = (rdU32At cecBs 12).toNat),
    (∀ i (hi : i < (rdU32At cecBs 12).toNat),
      g.nodes[i]'(by omega) = (rdU32At cecBs (20 + 8 * i), rdU32At cecBs (20 + 8 * i + 4))) →
    FrameWitOk g pkgBs witBs
      (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat (rdU32At witBs 12).toNat
      (rdU32At witBs 16).toNat (rdU32At witBs 20).toNat fr

/-- Extract pure `witBs`/`pkgBs` slot bounds from `FrameOpsWitOk` on any `g`. -/
private theorem frameOpsWitOk_slot_bounds {g : Aig} {pkgBs witBs : List UInt8}
    {nFns nFr nSl nSL nAux fnIdx fr slotBase : Nat} :
    ∀ (k s0 opOff : Nat),
      FrameOpsWitOk g pkgBs witBs nFns nFr nSl nSL nAux fnIdx fr slotBase k s0 opOff →
      ∀ j < k,
        mwwSlotLitOff witBs nFns nFr (slotBase + 1 + (s0 + j)) +
          mwwSlotWidth witBs nFns nFr (slotBase + 1 + (s0 + j)) ≤ nSL
  | 0, _, _, _, _, hj => nomatch hj
  | k + 1, s0, opOff, ⟨hHead, hTail⟩, j, hj => by
      cases j with
      | zero => simpa only [Nat.add_zero] using hHead.1
      | succ j' =>
          have := frameOpsWitOk_slot_bounds k (s0 + 1) _ hTail j' (by omega)
          simpa only [show s0 + 1 + j' = s0 + (j' + 1) by omega] using this

/-- Every slot `slotBase + u` (`u < 1 + nSt`) in a frame satisfying `FramePost` has valid
slot-literal bounds `mwwSlotLitOff + mwwSlotWidth ≤ nSL` (using the concrete `CEC2` dummy `Aig`
instantiation of `FramePost`). -/
theorem framePost_slot_bounds {pkgBs cecBs witBs : List UInt8} {fr : Nat}
    (hFr : FramePost pkgBs cecBs witBs fr) :
    let nFns := (rdU32At witBs 4).toNat
    let nFr := (rdU32At witBs 8).toNat
    let nSl := (rdU32At witBs 12).toNat
    let nSL := (rdU32At witBs 16).toNat
    let fnIdx := (rdU32At witBs (mwwFrameMetaOff nFns + 8 * fr)).toNat
    let slotBase := (rdU32At witBs (mwwFrameMetaOff nFns + 8 * fr + 4)).toNat
    let fOff := (rdU32At witBs (mwwFnMetaOff + 8 * fnIdx)).toNat
    let nSt := (rdU32At pkgBs (fOff + 12)).toNat
    fnIdx < nFns ∧ slotBase + 1 + nSt ≤ nSl ∧
    mwwSlotWidth witBs nFns nFr slotBase = (rdU32At pkgBs fOff).toNat ∧
    mwwSlotLitOff witBs nFns nFr slotBase + (rdU32At pkgBs fOff).toNat ≤ nSL ∧
    ∀ u < 1 + nSt,
      mwwSlotLitOff witBs nFns nFr (slotBase + u) +
        mwwSlotWidth witBs nFns nFr (slotBase + u) ≤ nSL := by
  let nG := (rdU32At cecBs 12).toNat
  let g0 : Aig :=
    { A := (rdU32At cecBs 8).toNat
    , nodes := Array.ofFn (n := nG) fun i =>
        (rdU32At cecBs (20 + 8 * i.val), rdU32At cecBs (20 + 8 * i.val + 4)) }
  have hF := hFr g0 rfl (by simp [g0, nG]) (fun i hi => by simp [g0])
  rcases hF with ⟨hFnLt, hSlFit, hInW, hInFit, _, hOps⟩
  refine ⟨hFnLt, hSlFit, hInW, hInFit, fun u hu => ?_⟩
  cases u with
  | zero => rw [Nat.add_zero, hInW]; exact hInFit
  | succ j =>
      have := frameOpsWitOk_slot_bounds _ 0 _ hOps j (by omega)
      simpa only [Nat.zero_add,
        show (rdU32At witBs (mwwFrameMetaOff (rdU32At witBs 4).toNat + 8 * fr + 4)).toNat + 1 + j =
        (rdU32At witBs (mwwFrameMetaOff (rdU32At witBs 4).toNat + 8 * fr + 4)).toNat + (j + 1) by
          omega] using this

/-- Unpack `(fnIdx <<< 32) ||| fr` for `fnIdx, fr < 2 ^ 32`. -/
theorem bv64_pack_fnFr {fnIdx fr : Nat} (hfn : fnIdx < 2 ^ 32) (hfr : fr < 2 ^ 32) :
    ((BitVec.ofNat 64 fnIdx <<< 32) ||| BitVec.ofNat 64 fr) =
      BitVec.ofNat 64 (fnIdx * 2 ^ 32 + fr) := by
  have hsh : (BitVec.ofNat 64 fnIdx <<< 32) = BitVec.ofNat 64 (fnIdx * 2 ^ 32) :=
    bv64_shl_nat (n := fnIdx) (s := 32) (by omega)
  rw [hsh]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : fnIdx * 2 ^ 32 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : fr < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : fnIdx * 2 ^ 32 + fr < 2 ^ 64)]
  have hs : fnIdx * 2 ^ 32 = fnIdx <<< 32 := by rw [Nat.shiftLeft_eq]
  rw [hs, Nat.shiftLeft_add_eq_or_of_lt hfr]

theorem bv64_unpack_fnIdx {fnIdx fr : Nat} (hfn : fnIdx < 2 ^ 32) (hfr : fr < 2 ^ 32) :
    (BitVec.ofNat 64 (fnIdx * 2 ^ 32 + fr) >>> (32 : Nat)) = BitVec.ofNat 64 fnIdx := by
  rw [bv64_shr_nat (n := fnIdx * 2 ^ 32 + fr) (s := 32) (by omega)]
  congr 1; omega

theorem bv64_unpack_fr {fnIdx fr : Nat} (hfn : fnIdx < 2 ^ 32) (hfr : fr < 2 ^ 32) :
    (BitVec.ofNat 64 (fnIdx * 2 ^ 32 + fr) &&& (0xFFFFFFFF : BitVec 64)) = BitVec.ofNat 64 fr := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : fnIdx * 2 ^ 32 + fr < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : fr < 2 ^ 64),
    show (0xFFFFFFFF : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- Extend a `FrameOpsWitOk` prefix by one step at the end. -/
private theorem frameOpsWitOk_snoc {g : Aig} {pkgBs witBs : List UInt8}
    {nFns nFr nSl nSL nAux fnIdx fr slotBase : Nat} :
    ∀ (k s0 op0 opCur : Nat),
      W2agOpsSpan pkgBs k op0 opCur →
      FrameOpsWitOk g pkgBs witBs nFns nFr nSl nSL nAux fnIdx fr slotBase k s0 op0 →
      ModOpWitOk g pkgBs witBs nFns nFr nSl nSL nAux fnIdx fr slotBase (s0 + k) opCur →
      FrameOpsWitOk g pkgBs witBs nFns nFr nSl nSL nAux fnIdx fr slotBase (k + 1) s0 op0
  | 0, s0, op0, opCur, hSp, _, hLast => by
      simp only [W2agOpsSpan] at hSp; subst hSp
      exact ⟨by simpa only [Nat.add_zero] using hLast, trivial⟩
  | k + 1, s0, op0, opCur, ⟨_, _, _, _, hSpTail⟩, ⟨hHead, hTail⟩, hLast =>
      ⟨hHead, frameOpsWitOk_snoc k (s0 + 1) _ opCur hSpTail hTail
        (by simpa only [show s0 + 1 + k = s0 + (k + 1) by omega] using hLast)⟩

/-- Extract the remaining `W2agOpsSpan` tail after walking `k` prefix steps from `op0` to `opCur`.
-/
private theorem w2agOpsSpan_drop_prefix {pkgBs : List UInt8} :
    ∀ (k rem op0 opCur endOff : Nat),
      W2agOpsSpan pkgBs (k + rem) op0 endOff →
      W2agOpsSpan pkgBs k op0 opCur →
      W2agOpsSpan pkgBs rem opCur endOff
  | 0, rem, op0, opCur, endOff, hAll, hPref => by
      simp only [W2agOpsSpan] at hPref; subst hPref
      simpa only [Nat.zero_add] using hAll
  | k + 1, rem, op0, opCur, endOff, hAll, hPref => by
      rw [show k + 1 + rem = (k + rem) + 1 by omega] at hAll
      exact w2agOpsSpan_drop_prefix k rem _ opCur endOff hAll.2.2.2.2 hPref.2.2.2.2

private theorem mww_u64_ptr (base : BitVec 64) {baseOff : Nat} {w : UInt32}
    (h : baseOff + 8 * w.toNat < 2 ^ 64) :
    base + BitVec.ofNat 64 baseOff + (w.toBitVec.setWidth 64 <<< 3) =
      base + BitVec.ofNat 64 (baseOff + 8 * w.toNat) := by
  have hw := w.toNat_lt
  rw [extuw_toBitVec, bv64_shl3 (by omega), bv64_add_ofNat base (by omega)]

private theorem mww_frMeta_ptr (wit : BitVec 64) {nFns : UInt32}
    (h : 40 + 8 * nFns.toNat < 2 ^ 64) :
    wit + (40 : BitVec 64) + (nFns.toBitVec.setWidth 64 <<< 3) =
      wit + BitVec.ofNat 64 (mwwFrameMetaOff nFns.toNat) := by
  have ha := nFns.toNat_lt
  rw [extuw_toBitVec, bv64_shl3 (by omega), bv64_lit_add wit 40 _ (by omega)]; rfl

private theorem mww_metaBase_ptr2 (wit : BitVec 64) {nFns nFr : UInt32}
    (h : 40 + 8 * nFns.toNat + 8 * nFr.toNat < 2 ^ 64) :
    wit + (40 : BitVec 64) + (nFns.toBitVec.setWidth 64 <<< 3) +
      (nFr.toBitVec.setWidth 64 <<< 3) =
      wit + BitVec.ofNat 64 (mwwSlotMetaOff nFns.toNat nFr.toNat) := by
  rw [mww_frMeta_ptr wit (by omega), mww_u64_ptr wit (by unfold mwwFrameMetaOff; omega)]; rfl

private theorem u32_lt_lit_of_mod {a : UInt32} {n : Nat} (hn : n < 2 ^ 64)
    (h : a.toBitVec.toNat % 2 ^ 64 < (OfNat.ofNat n : BitVec 64).toNat) : a.toNat < n := by
  rw [UInt32.toNat_toBitVec, u32_toNat_mod64, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn] at h
  exact h

private theorem u32_ge1_of_mod {a : UInt32}
    (h : (1 : BitVec 64).toNat ≤ a.toBitVec.toNat % 2 ^ 64) : 1 ≤ a.toNat := by
  rw [UInt32.toNat_toBitVec, u32_toNat_mod64, show (1 : BitVec 64).toNat = 1 from rfl] at h
  exact h

private theorem bv64_w2agOpBytes_sel {t u : UInt32} (hle : t.toNat ≤ 20) :
    (if (t.toBitVec.setWidth 64 == 0) = true
     then (12 : BitVec 64) + ((u.toBitVec.setWidth 64 + 31) >>> 5 <<< 2)
     else if (t.toBitVec.setWidth 64 == 1) = true then (12 : BitVec 64)
     else if ((t.toBitVec.setWidth 64).ule 7 ||
           BitVec.ule 11 (t.toBitVec.setWidth 64) && (t.toBitVec.setWidth 64).ule 13 ||
         BitVec.ule 16 (t.toBitVec.setWidth 64) && (t.toBitVec.setWidth 64).ule 18) = true
       then 16 else 20) = BitVec.ofNat 64 (w2agOpBytes t.toNat u.toNat) := by
  have htLt := t.toNat_lt; have huLt := u.toNat_lt
  rw [extuw_toBitVec, extuw_toBitVec]
  by_cases h0 : t.toNat = 0
  · rw [h0, w2agOpBytes_0, show (BitVec.ofNat 64 0 == 0) = true from rfl, ite_eq_left rfl,
      bv64_ofNat_add_lit u.toNat 31 (by omega), bv64_ushr_5 (u.toNat + 31) (by omega),
      bv64_shl2 (by omega), bv64_lit_add_ofNat 12 _ (by omega)]
  · have hneq0 : (BitVec.ofNat 64 t.toNat == 0) = false := by
      cases h : (BitVec.ofNat 64 t.toNat == 0)
      · rfl
      · exfalso; exact h0 ((bv64_ofNat_eq_iff (by omega) (by decide)).mp (beq_iff_eq.mp h))
    rw [hneq0, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
    exact bv64_w2agOpBytes_nonzero (by omega) hle

local fc_recipe! split_ret0 := "
  c0_hsplit_nobound
  rotate_left
  · c0_hfast_nogrp_nobound; exact hRet0"

local fc_recipe! split_ret0_l := "
  c0_hsplit_nobound
  · c0_hfast_nogrp_nobound; exact hRet0"

/-! ## 2. `mw_check_eq_lits` & `mw_check_call_op` WP Proofs -/

@[expose] def mwCheckEqLitsSpec : Spec [i64, i64, i64] [i64] :=
  fun (pA, pB, nV, ()) m Q _ =>
    ∃ (witBs : List UInt8) (wit : BitVec 64) (offA offB n : Nat) (R : Mem 64 → Prop),
      witBs.length ≤ 2 ^ 64 ∧
      n < 2 ^ 32 ∧
      offA + 4 * n ≤ witBs.length ∧
      offB + 4 * n ≤ witBs.length ∧
      pA = wit + BitVec.ofNat 64 offA ∧
      pB = wit + BitVec.ofNat 64 offB ∧
      nV = BitVec.ofNat 64 n ∧
      (Eq (witBs.At wit) ⋆ R) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          ∀ j < n, rdU32At witBs (offA + 4 * j) = rdU32At witBs (offB + 4 * j))) →
        Q (rc, ()) m)

theorem mwCheckEqLits_wp (Γ : Env) :
    ∀ xs m Q X, mwCheckEqLitsSpec xs m Q X → Func.wp Γ mwCheckEqLitsBody xs m Q X := by
  rintro ⟨pA, pB, nV, ⟨⟩⟩ m Q X
    ⟨witBs, wit, offA, offB, n, R, hW64, hnLt, hAFit, hBFit, hpA, hpB, hnEq, hm, hQ⟩
  subst hpA hpB hnEq
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  dsimp only [Func.wp, mwCheckEqLitsBody]; c0_hsplit_nobound
  · have hn0 : n = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hc
    c0_hfast_nogrp_nobound; exact hQ 1#64 (Or.inr ⟨rfl, fun j hj => by omega⟩)
  · have hnPos : 0 < n := by have : n ≠ 0 := fun h => hc (by rw [h]; rfl); omega
    let inv (lim : Nat) : Prop :=
      ∀ k < lim, rdU32At witBs (offA + 4 * k) = rdU32At witBs (offB + 4 * k)
    refine wp_loop_break_group (fun () mEnd => m = mEnd ∧ inv n)
      (fun rem (jv, ()) mL =>
        ∃ j : Nat, j < n ∧ rem = n - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ inv j)
      (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
        rcases hmEnd with rfl; exact hQ 1#64 (Or.inr ⟨rfl, hAll⟩))
      ?_ (fun _ L _ hL => hL n (0, ()) m ⟨0, hnPos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
    rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
    subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (by dsimp only; rw [bv64_shl2 (by omega), bv64_add_ofNat wit (by omega)])
      (by omega) hW64 hm ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (by dsimp only; rw [bv64_shl2 (by omega), bv64_add_ofNat wit (by omega)])
      (by omega) hW64 hm ?_
    exact wp_jnz_eq32_u32_inc_bv (P := inv) rfl hjLt (by omega) hRet0 hL hB
      (fun hEq => forall_lt_succ hPrev hEq)

@[expose] def mwCheckCallOpSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pkg, wit, opOffV, fnFrPkV, slotBaseV, sV, ()) m Q _ =>
    ∃ (pkgBs cecBs witBs : List UInt8) (fnIdx fr slotBase s opOff : Nat) (R : Mem 64 → Prop),
      MwwBufWf pkgBs cecBs witBs ∧
      PkgTableOkRaw pkgBs witBs ∧
      let nFns := (rdU32At witBs 4).toNat
      let nFr := (rdU32At witBs 8).toNat
      let nSl := (rdU32At witBs 12).toNat
      let nSL := (rdU32At witBs 16).toNat
      fnIdx < nFns ∧ fr < nFr ∧
      (∀ fr' < fr, FramePost pkgBs cecBs witBs fr') ∧
      slotBase + 1 + s < nSl ∧
      (rdU32At pkgBs opOff).toNat = 20 ∧
      opOff + 20 ≤ pkgBs.length ∧
      mwwSlotLitOff witBs nFns nFr (slotBase + 1 + s) +
        mwwSlotWidth witBs nFns nFr (slotBase + 1 + s) ≤ nSL ∧
      mwwSlotWidth witBs nFns nFr (slotBase + 1 + s) ≤ waMaxWidth ∧
      (∀ u < 1 + s,
        mwwSlotLitOff witBs nFns nFr (slotBase + u) +
          mwwSlotWidth witBs nFns nFr (slotBase + u) ≤ nSL) ∧
      opOffV = BitVec.ofNat 64 opOff ∧
      fnFrPkV = BitVec.ofNat 64 (fnIdx * 2 ^ 32 + fr) ∧
      slotBaseV = BitVec.ofNat 64 slotBase ∧
      sV = BitVec.ofNat 64 s ∧
      (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧ ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)) →
        Q (rc, ()) m)

theorem mwCheckCallOp_wp (Γ : Env)
    (hEqLits : ∀ xs m Q X, mwCheckEqLitsSpec xs m Q X →
      Γ "mw_check_eq_lits" [i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mwCheckCallOpSpec xs m Q X → Func.wp Γ mwCheckCallOpBody xs m Q X := by
  rintro ⟨pkg, wit, opOffV, fnFrPkV, slotBaseV, sV, ⟨⟩⟩ m Q X
    ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hMww, hPkgTab, hFnLt, hFrLt,
      hPrevFr, hSlLt, hTag20, hOp20, hOutFit, hOutBd, hPrior, hOpEq, hPkEq, hSbEq, hSEq, hm, hQ⟩
  subst hOpEq hPkEq hSbEq hSEq
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (witBs.At wit) ⋆ R)) m := by fperm hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ R)) m := by fperm hm
  have hLay := mww_layout_bounds hMww
  rcases hMww with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, _, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let frMeta := mwwFrameMetaOff nFns; let metaBase := mwwSlotMetaOff nFns nFr
  let slBase := mwwSlotLitsOff nFns nFr nSl; let gSlot := slotBase + 1 + s
  let outOff := mwwSlotLitOff witBs nFns nFr gSlot
  let outW := mwwSlotWidth witBs nFns nFr gSlot
  let chFr := mwwSlotAux witBs nFns nFr gSlot
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hFrMetaBd : frMeta + 8 * nFr ≤ witBs.length := by
    dsimp only [frMeta, mwwFrameMetaOff]; omega
  have hMetaBd : metaBase + 12 * nSl ≤ witBs.length := by
    dsimp only [metaBase]; rw [hLay.2.1]; omega
  have hSlBaseLt : slBase + 4 * nSL ≤ witBs.length := by
    dsimp only [slBase]; rw [hLay.2.2.1]; omega
  have hOutFit' : outOff + outW ≤ nSL := hOutFit
  have hGSlotEq : slotBase + (1 + s) = gSlot := by omega
  have hFrMetaPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) =
      wit + BitVec.ofNat 64 frMeta := mww_frMeta_ptr wit (by omega)
  have hMetaPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      ((rdU32At witBs 8).toBitVec.setWidth 64 <<< 3) = wit + BitVec.ofNat 64 metaBase :=
    mww_metaBase_ptr2 wit (by omega)
  have hSlPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      ((rdU32At witBs 8).toBitVec.setWidth 64 <<< 3) +
      (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) =
      wit + BitVec.ofNat 64 slBase := by
    rw [hMetaPtr, mww_slBase_ptr wit (by dsimp only [metaBase]; rw [hLay.2.1]; omega)]; rfl
  have hGSlotPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      ((rdU32At witBs 8).toBitVec.setWidth 64 <<< 3) +
      (BitVec.ofNat 64 slotBase + ((1 : BitVec 64) + BitVec.ofNat 64 s)) * (12 : BitVec 64) =
      wit + BitVec.ofNat 64 (metaBase + 12 * gSlot) := by
    rw [hMetaPtr, bv64_lit_add_ofNat 1 s (by omega), bv64_ofNat_add (by omega), hGSlotEq,
      mww_slotMeta_ptr wit (by omega)]
  dsimp only [Func.wp, mwCheckCallOpBody]; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 4) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 8) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 12) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; exact hGSlotPtr) (by omega) hW64 hmW ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hGSlotPtr, bv64_add_lit wit _ 4 (by omega)])
    (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hGSlotPtr, bv64_add_lit wit _ 8 (by omega)])
    (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (bv64_add_lit pkg opOff 4 (by omega)) (by omega) hP64 hmP ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (bv64_add_lit pkg opOff 8 (by omega)) (by omega) hP64 hmP ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (bv64_add_lit pkg opOff 12 (by omega)) (by omega) hP64 hmP ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (bv64_add_lit pkg opOff 16 (by omega)) (by omega) hP64 hmP ?_
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat; let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let p2 := (rdU32At pkgBs (opOff + 12)).toNat; let p3 := (rdU32At pkgBs (opOff + 16)).toNat
  have hp0Lt := (rdU32At pkgBs (opOff + 4)).toNat_lt
  have hp1Lt := (rdU32At pkgBs (opOff + 8)).toNat_lt
  have hp2Lt := (rdU32At pkgBs (opOff + 12)).toNat_lt
  have hp3Lt := (rdU32At pkgBs (opOff + 16)).toNat_lt
  frecipe split_ret0
  have hCalLt : p0 < fnIdx := by
    rw [bv64_unpack_fnIdx (by omega) (by omega), UInt32.toNat_toBitVec, u32_toNat_mod64,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : fnIdx < 2 ^ 64)] at hc
    exact hc
  clear hc; frecipe split_ret0
  have hChLt : chFr < fr := by
    rw [bv64_unpack_fr (by omega) (by omega), UInt32.toNat_toBitVec, u32_toNat_mod64,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : fr < 2 ^ 64)] at hc
    exact hc
  clear hc; c0_hfast_nogrp_nobound
  have hChMPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      ((rdU32At witBs (metaBase + 12 * gSlot + 8)).toBitVec.setWidth 64 <<< 3) =
      wit + BitVec.ofNat 64 (frMeta + 8 * chFr) := by
    rw [hFrMetaPtr, mww_u64_ptr wit (by
      dsimp only [chFr, mwwSlotAux, nFns, nFr] at hChLt
      dsimp only [frMeta, mwwFrameMetaOff, metaBase, nFns, nFr]; omega)]; rfl
  refine wp_load_u32_eq (by dsimp only; exact hChMPtr) (by omega) hW64 hmW ?_
  frecipe split_ret0
  have hChFnEq : (rdU32At witBs (mwwFrameMetaOff nFns + 8 * chFr)).toNat = p0 :=
    u32_toNat_eq_of_setWidth64 hc
  clear hc
  have hChBds := framePost_slot_bounds (hPrevFr chFr hChLt)
  dsimp only [mwwFrameMetaOff, mwwFnMetaOff] at hChBds
  rw [show (rdU32At witBs (40 + 8 * (rdU32At witBs 4).toNat + 8 * chFr)).toNat =
    p0 from hChFnEq] at hChBds
  rcases hChBds with ⟨_, hCSlFit, hCInWS, hCInFit, hCSlots⟩
  have hCalTab := hPkgTab.2.2 p0 (by omega)
  dsimp only [mwwFnMetaOff] at hCalTab
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hChMPtr, bv64_add_lit wit _ 4 (by omega)])
    (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by
      dsimp only; rw [extuw_toBitVec, bv64_shl3 (by omega), bv64_lit_add wit 40 _ (by omega)])
    (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  let cBase := (rdU32At witBs (frMeta + 8 * chFr + 4)).toNat
  let cFnOff := (rdU32At witBs (40 + 8 * p0)).toNat
  have hcBaseLt := (rdU32At witBs (frMeta + 8 * chFr + 4)).toNat_lt
  have hcFnOffLt := (rdU32At witBs (40 + 8 * p0)).toNat_lt
  have hCSlFit' : cBase + 1 + (rdU32At pkgBs (cFnOff + 12)).toNat ≤ nSl := hCSlFit
  have hCInFit' : mwwSlotLitOff witBs nFns nFr cBase + (rdU32At pkgBs cFnOff).toNat ≤ nSL := hCInFit
  have hCSlots' : ∀ u < 1 + (rdU32At pkgBs (cFnOff + 12)).toNat,
      mwwSlotLitOff witBs nFns nFr (cBase + u) + mwwSlotWidth witBs nFns nFr (cBase + u) ≤ nSL :=
    hCSlots
  have hcFnOff16 : cFnOff + 16 ≤ pkgBs.length := by have := hCalTab.1; have := hCalTab.2.1; omega
  have hCFhPtr : pkg + (rdU32At witBs (40 + 8 * p0)).toBitVec.setWidth 64 =
      pkg + BitVec.ofNat 64 cFnOff := by rw [extuw_toBitVec]
  refine wp_load_u32_eq (by dsimp only; exact hCFhPtr) (by omega) hP64 hmP ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hCFhPtr, bv64_add_lit pkg _ 4 (by omega)])
    (by omega) hP64 hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hCFhPtr, bv64_add_lit pkg _ 8 (by omega)])
    (by omega) hP64 hmP ?_
  let cInW := (rdU32At pkgBs cFnOff).toNat; let cOutW := (rdU32At pkgBs (cFnOff + 4)).toNat
  let cOutS := (rdU32At pkgBs (cFnOff + 8)).toNat
  have hcOutSLt : cOutS < 1 + (rdU32At pkgBs (cFnOff + 12)).toNat := hCalTab.2.2.2.2.2.1
  frecipe split_ret0; have hcInEq : cInW = p1 := u32_toNat_eq_of_setWidth64 hc; clear hc
  frecipe split_ret0; have hcOutEq : cOutW = p2 := u32_toNat_eq_of_setWidth64 hc; clear hc
  frecipe split_ret0; have hOutWEq : outW = p2 := u32_toNat_eq_of_setWidth64 hc; clear hc
  frecipe split_ret0; have hargLt : p3 < 1 + s := u32_lt_1add_of_mod (by omega) hc; clear hc
  c0_hfast_nogrp_nobound
  have hPArgM : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      ((rdU32At witBs 8).toBitVec.setWidth 64 <<< 3) +
      (BitVec.ofNat 64 slotBase + (rdU32At pkgBs (opOff + 16)).toBitVec.setWidth 64) *
        (12 : BitVec 64) = wit + BitVec.ofNat 64 (metaBase + 12 * (slotBase + p3)) := by
    rw [hMetaPtr, extuw_toBitVec, bv64_ofNat_add (by omega), mww_slotMeta_ptr wit (by omega)]
  refine wp_load_u32_eq (by dsimp only; exact hPArgM) (by omega) hW64 hmW ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hPArgM, bv64_add_lit wit _ 4 (by omega)])
    (by omega) hW64 hmW ?_
  let argOff := mwwSlotLitOff witBs nFns nFr (slotBase + p3)
  let argW := mwwSlotWidth witBs nFns nFr (slotBase + p3)
  have hargFit : argOff + argW ≤ nSL := hPrior p3 hargLt
  frecipe split_ret0; have hargW : argW = p1 := u32_toNat_eq_of_setWidth64 hc; clear hc
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by
      dsimp only; rw [hMetaPtr, extuw_toBitVec, mww_slotMeta_ptr wit (by omega)])
    (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  let cInOff := mwwSlotLitOff witBs nFns nFr cBase
  have hcInFit' : cInOff + p1 ≤ nSL := by rw [← hcInEq]; exact hCInFit'
  refine stepCall_nz (P := ∀ j < p1, mwwSlotLit witBs nFns nFr nSl cBase j =
      mwwSlotLit witBs nFns nFr nSl (slotBase + p3) j) hRet0 (by
    dsimp only [vals, Arg.val]
    exact hEqLits _ m _ X ⟨witBs, wit, slBase + 4 * cInOff, slBase + 4 * argOff, p1, _,
      hW64, hp1Lt, by omega, by omega,
      by rw [hSlPtr, mww_u32_ptr wit (by
          dsimp only [cInOff, mwwSlotLitOff, cBase, nFns, nFr] at hcInFit'
          dsimp only [slBase, metaBase, nFns, nFr]; rw [hLay.2.2.1]; omega)]; rfl,
      by rw [hSlPtr, mww_u32_ptr wit (by
          dsimp only [argOff, mwwSlotLitOff, nFns, nFr] at hargFit
          dsimp only [slBase, metaBase, nFns, nFr]; rw [hLay.2.2.1]; omega)]; rfl,
      extuw_toBitVec _, hmW, fun rc h => ⟨rfl, h.imp_right fun ⟨rfl, heq⟩ => ⟨rfl, fun j hj => by
        rw [mwwSlotLit_eq, mwwSlotLit_eq]; exact heq j hj⟩⟩⟩) fun hInCopy => ?_
  c0_hfast_nogrp_nobound
  have hcOutSlotFit := hCSlots' cOutS hcOutSLt
  have hcOutWMatch : mwwSlotWidth witBs nFns nFr (cBase + cOutS) = p2 := by
    have hF0 := hPrevFr chFr hChLt
      { A := (rdU32At cecBs 8).toNat
      , nodes := Array.ofFn (n := (rdU32At cecBs 12).toNat) fun i =>
          (rdU32At cecBs (20 + 8 * i.val), rdU32At cecBs (20 + 8 * i.val + 4)) }
      rfl (by simp) (fun i hi => by simp)
    dsimp only [FrameWitOk] at hF0
    rw [show (rdU32At witBs (mwwFrameMetaOff (rdU32At witBs 4).toNat + 8 * chFr)).toNat =
      p0 from hChFnEq] at hF0
    rw [← hcOutEq]; exact hF0.2.2.2.2.1
  refine wp_load_u32_eq (by
      dsimp only
      rw [hMetaPtr, extuw_toBitVec, extuw_toBitVec, bv64_ofNat_add (by omega),
        mww_slotMeta_ptr wit (by omega)])
    (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  let cOutOff := mwwSlotLitOff witBs nFns nFr (cBase + cOutS)
  exact stepCall_tail (P := ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff) (by
    dsimp only [vals, Arg.val]
    exact hEqLits _ m _ X ⟨witBs, wit, slBase + 4 * outOff, slBase + 4 * cOutOff, p2, _,
      hW64, hp2Lt, by omega, by omega,
      by rw [hSlPtr, mww_u32_ptr wit (by
          dsimp only [outOff, mwwSlotLitOff, nFns, nFr] at hOutFit'
          dsimp only [slBase, metaBase, nFns, nFr]; rw [hLay.2.2.1]; omega)]; rfl,
      by rw [hSlPtr, mww_u32_ptr wit (by
          dsimp only [mwwSlotLitOff, cBase, cOutS, nFns, nFr] at hcOutSlotFit
          dsimp only [slBase, metaBase, nFns, nFr]; rw [hLay.2.2.1]; omega)]; rfl,
      extuw_toBitVec _, hmW, fun rc h => ⟨rfl, h.imp_right fun ⟨rfl, hOutCopy⟩ =>
        ⟨rfl, fun g _ _ _ => by
          dsimp only [ModOpWitOk]; rw [hTag20]
          exact ⟨hOutFit, hOutBd, hCalLt, hChLt, hChFnEq, hcInEq, hcOutEq, hOutWEq,
            hargLt, hargW, hInCopy, fun j hj => by
              dsimp only; rw [hGSlotEq, mwwSlotLit_eq, mwwSlotLit_eq]; exact hOutCopy j hj⟩⟩⟩⟩) hQ

/-! ## 3. `mw_check_frame` WP Proof -/

@[expose] def mwCheckFrameSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pkg, cec, wit, frV, ()) m Q _ =>
    ∃ (pkgBs cecBs witBs : List UInt8) (fr : Nat) (R : Mem 64 → Prop),
      CecBufWf cecBs ∧
      MwwBufWf pkgBs cecBs witBs ∧
      PkgTableOkRaw pkgBs witBs ∧
      fr < (rdU32At witBs 8).toNat ∧
      (∀ fr' < fr, FramePost pkgBs cecBs witBs fr') ∧
      frV = BitVec.ofNat 64 fr ∧
      (Eq (pkgBs.At pkg) ⋆ Eq (cecBs.At cec) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      (∀ rc : BitVec 64, (rc = 0#64 ∨ (rc = 1#64 ∧ FramePost pkgBs cecBs witBs fr)) → Q (rc, ()) m)

theorem mwCheckFrame_wp (Γ : Env)
    (hWLo : ∀ xs m Q X, mwCheckWireSpec xs m Q X →
      Γ "mw_check_wire_lo" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hWHi : ∀ xs m Q X, mwCheckWireHiSpec xs m Q X →
      Γ "mw_check_wire_hi" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hCall : ∀ xs m Q X, mwCheckCallOpSpec xs m Q X →
      Γ "mw_check_call_op" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hGLo : ∀ xs m Q X, mwCheckGateSpec 2 7 xs m Q X →
      Γ "mw_check_gate_lo" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hGHi : ∀ xs m Q X, mwCheckGateSpec 8 19 xs m Q X →
      Γ "mw_check_gate_hi" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mwCheckFrameSpec xs m Q X → Func.wp Γ mwCheckFrameBody xs m Q X := by
  rintro ⟨pkg, cec, wit, frV, ⟨⟩⟩ m Q X
    ⟨pkgBs, cecBs, witBs, fr, R, hCecWf, hMww, hPkgTab, hFrLt, hPrevFr, hFrEq, hm, hQ⟩
  subst hFrEq
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (cecBs.At cec) ⋆ Eq (witBs.At wit) ⋆ R)) m := by fperm hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (cecBs.At cec) ⋆ R)) m := by fperm hm
  have hmPW : (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ (Eq (cecBs.At cec) ⋆ R)) m := by fperm hm
  have hLay := mww_layout_bounds hMww
  have hMww0 := hMww
  rcases hMww0 with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, _, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let frMeta := mwwFrameMetaOff nFns; let metaBase := mwwSlotMetaOff nFns nFr
  let slBase := mwwSlotLitsOff nFns nFr nSl
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hFrMetaBd : frMeta + 8 * nFr ≤ witBs.length := by
    dsimp only [frMeta, mwwFrameMetaOff]; omega
  have hMetaBd : metaBase + 12 * nSl ≤ witBs.length := by
    dsimp only [metaBase]; rw [hLay.2.1]; omega
  have hSlBaseLt : slBase + 4 * nSL ≤ witBs.length := by
    dsimp only [slBase]; rw [hLay.2.2.1]; omega
  have hFrMetaPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) =
      wit + BitVec.ofNat 64 frMeta := mww_frMeta_ptr wit (by omega)
  have hMetaPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      ((rdU32At witBs 8).toBitVec.setWidth 64 <<< 3) = wit + BitVec.ofNat 64 metaBase :=
    mww_metaBase_ptr2 wit (by omega)
  have hSlPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      ((rdU32At witBs 8).toBitVec.setWidth 64 <<< 3) +
      (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) =
      wit + BitVec.ofNat 64 slBase := by
    rw [hMetaPtr, mww_slBase_ptr wit (by dsimp only [metaBase]; rw [hLay.2.1]; omega)]; rfl
  have hFrMPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      (BitVec.ofNat 64 fr <<< 3) = wit + BitVec.ofNat 64 (frMeta + 8 * fr) := by
    rw [hFrMetaPtr, bv64_shl3 (by omega), bv64_add_ofNat wit (by omega)]
  dsimp only [Func.wp, mwCheckFrameBody]; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 4) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 8) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 12) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 16) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; exact hFrMPtr) (by omega) hW64 hmW ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hFrMPtr, bv64_add_lit wit _ 4 (by omega)])
    (by omega) hW64 hmW ?_
  let fnIdx := (rdU32At witBs (frMeta + 8 * fr)).toNat
  let slotBase := (rdU32At witBs (frMeta + 8 * fr + 4)).toNat
  have hfnIdxLt32 := (rdU32At witBs (frMeta + 8 * fr)).toNat_lt
  have hsbLt32 := (rdU32At witBs (frMeta + 8 * fr + 4)).toNat_lt
  frecipe split_ret0
  have hFnLt : fnIdx < nFns := by
    simp only [UInt32.toNat_toBitVec, u32_toNat_mod64] at hc; exact hc
  clear hc
  have hFnTab := hPkgTab.2.2 fnIdx hFnLt
  dsimp only [mwwFnMetaOff] at hFnTab
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by
      dsimp only; rw [extuw_toBitVec, bv64_shl3 (by omega), bv64_lit_add wit 40 _ (by omega)])
    (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  let fOff := (rdU32At witBs (40 + 8 * fnIdx)).toNat
  let fEnd := (rdU32At witBs (40 + 8 * fnIdx + 4)).toNat
  have hfOffLt32 := (rdU32At witBs (40 + 8 * fnIdx)).toNat_lt
  have hf16Le : fOff + 16 ≤ pkgBs.length := by have := hFnTab.1; have := hFnTab.2.1; omega
  have hFhPtr : pkg + (rdU32At witBs (40 + 8 * fnIdx)).toBitVec.setWidth 64 =
      pkg + BitVec.ofNat 64 fOff := by rw [extuw_toBitVec]
  refine wp_load_u32_eq (by dsimp only; exact hFhPtr) (by omega) hP64 hmP ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hFhPtr, bv64_add_lit pkg _ 4 (by omega)])
    (by omega) hP64 hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hFhPtr, bv64_add_lit pkg _ 8 (by omega)])
    (by omega) hP64 hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hFhPtr, bv64_add_lit pkg _ 12 (by omega)])
    (by omega) hP64 hmP ?_
  let inW := (rdU32At pkgBs fOff).toNat; let outW := (rdU32At pkgBs (fOff + 4)).toNat
  let outS := (rdU32At pkgBs (fOff + 8)).toNat; let nSt := (rdU32At pkgBs (fOff + 12)).toNat
  have hinWLt := (rdU32At pkgBs fOff).toNat_lt
  have houtSLt : outS < 1 + nSt := hFnTab.2.2.2.2.2.1
  have hnStLt := (rdU32At pkgBs (fOff + 12)).toNat_lt
  have hFullSpan : W2agOpsSpan pkgBs nSt (fOff + 16) fEnd := hFnTab.2.2.2.2.2.2
  frecipe split_ret0
  have hSlFit : slotBase + 1 + nSt ≤ nSl := by
    simp only [UInt32.toNat_toBitVec, u32_toNat_mod64] at hc
    rw [show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : slotBase + 1 + nSt < 2 ^ 64)] at hc
    exact hc
  clear hc; c0_hfast_nogrp_nobound
  have hS0Ptr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      ((rdU32At witBs 8).toBitVec.setWidth 64 <<< 3) +
      (rdU32At witBs (frMeta + 8 * fr + 4)).toBitVec.setWidth 64 * (12 : BitVec 64) =
      wit + BitVec.ofNat 64 (metaBase + 12 * slotBase) := by
    rw [hMetaPtr, extuw_toBitVec, mww_slotMeta_ptr wit (by omega)]
  refine wp_load_u32_eq (by dsimp only; exact hS0Ptr) (by omega) hW64 hmW ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hS0Ptr, bv64_add_lit wit _ 4 (by omega)])
    (by omega) hW64 hmW ?_
  let s0Off := mwwSlotLitOff witBs nFns nFr slotBase
  let s0W := mwwSlotWidth witBs nFns nFr slotBase
  have hs0OffLt := (rdU32At witBs (metaBase + 12 * slotBase)).toNat_lt
  frecipe split_ret0; have hInW : s0W = inW := u32_toNat_eq_of_setWidth64 hc; clear hc
  frecipe split_ret0
  have hInFit : s0Off + inW ≤ nSL := by
    simp only [UInt32.toNat_toBitVec, u32_toNat_mod64] at hc
    rw [Nat.mod_eq_of_lt (by omega)] at hc
    exact hc
  clear hc; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by
      dsimp only
      rw [hMetaPtr, extuw_toBitVec, extuw_toBitVec, bv64_ofNat_add (by omega),
        mww_slotMeta_ptr wit (by omega), bv64_add_lit wit _ 4 (by omega)])
    (by omega) hW64 hmW ?_
  frecipe split_ret0
  have hOutWEqF : mwwSlotWidth witBs nFns nFr (slotBase + outS) = outW :=
    u32_toNat_eq_of_setWidth64 hc
  clear hc; c0_hsplit_nobound
  · have hnSt0 : nSt = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
    c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
    dsimp only [FrameWitOk]
    exact ⟨hFnLt, hSlFit, hInW, hInFit, hOutWEqF, by rw [show (rdU32At pkgBs ((rdU32At witBs
      (mwwFnMetaOff + 8 * (rdU32At witBs (mwwFrameMetaOff
        (rdU32At witBs 4).toNat + 8 * fr)).toNat)).toNat + 12)).toNat = 0 from hnSt0]; trivial⟩
  · have hnStPos : 0 < nSt := u32_toNat_pos_of_setWidth64_ne0 hc
    clear hc; c0_hfast_nogrp_nobound
    refine wp_loop_break_group
      (fun () mEnd => m = mEnd ∧ FramePost pkgBs cecBs witBs fr)
      (fun rem (sV, opV, ()) mL =>
        ∃ s opOff : Nat, s < nSt ∧ rem = nSt - s ∧
          sV = BitVec.ofNat 64 s ∧ opV = BitVec.ofNat 64 opOff ∧ m = mL ∧
          W2agOpsSpan pkgBs s (fOff + 16) opOff ∧
          (∀ u < 1 + s,
            mwwSlotLitOff witBs nFns nFr (slotBase + u) +
              mwwSlotWidth witBs nFns nFr (slotBase + u) ≤ nSL) ∧
          (∀ (g : Aig), g.A = (rdU32At cecBs 8).toNat →
            ∀ (hSz : g.nodes.size = (rdU32At cecBs 12).toNat),
            (∀ i (hi : i < (rdU32At cecBs 12).toNat),
              g.nodes[i]'(by omega) = (rdU32At cecBs (20 + 8 * i),
                rdU32At cecBs (20 + 8 * i + 4))) →
            FrameOpsWitOk g pkgBs witBs nFns nFr nSl nSL (rdU32At witBs 20).toNat
              fnIdx fr slotBase s 0 (fOff + 16)))
      (fun _ () mEnd ⟨hmEnd, hFPost⟩ => by
        rcases hmEnd with rfl; exact hQ 1#64 (Or.inr ⟨rfl, hFPost⟩))
      ?_
      (fun _ L _ hL => hL nSt _ m
        ⟨0, fOff + 16, hnStPos, by omega, rfl,
          by dsimp only [Arg.val]; rw [extuw_toBitVec, bv64_ofNat_add_lit fOff 16 (by omega)],
          rfl, rfl,
          fun u hu => by
            have hu0 : u = 0 := by omega
            subst hu0; change mwwSlotLitOff witBs nFns nFr slotBase + s0W ≤ nSL
            rw [hInW]; exact hInFit,
          fun _ _ _ _ => trivial⟩)
    rintro B L rem ⟨sV, opV, ⟨⟩⟩ mL hB hL ⟨s, opOff, hsLt, hrem, rfl, rfl, rfl, hSpanPref, hPrior,
      hOpsPrev⟩
    subst hrem; dsimp only [Blocks.get_here]
    have hSpanRem : W2agOpsSpan pkgBs ((nSt - 1 - s) + 1) opOff fEnd :=
      w2agOpsSpan_drop_prefix s ((nSt - 1 - s) + 1) (fOff + 16) opOff fEnd
        (by rw [show s + ((nSt - 1 - s) + 1) = nSt by omega]; exact hFullSpan) hSpanPref
    have hOp12 : opOff + 12 ≤ pkgBs.length := hSpanRem.1
    have hTagLe20 : (rdU32At pkgBs opOff).toNat ≤ 20 := hSpanRem.2.1
    have hOpStepLe : opOff + w2agOpBytes (rdU32At pkgBs opOff).toNat
        (rdU32At pkgBs (opOff + 4)).toNat ≤ pkgBs.length := hSpanRem.2.2.2.1
    have hOpStepLt64 : opOff + w2agOpBytes (rdU32At pkgBs opOff).toNat
        (rdU32At pkgBs (opOff + 4)).toNat < 2 ^ 64 := by
      have hEndL := hPkgTab.2.1
      have hlt := (rdU32At witBs (mwwFnMetaOff + 8 * ((rdU32At witBs 4).toNat - 1) + 4)).toNat_lt
      omega
    have hGSlotPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
        ((rdU32At witBs 8).toBitVec.setWidth 64 <<< 3) +
        ((rdU32At witBs (frMeta + 8 * fr + 4)).toBitVec.setWidth 64 + (1 : BitVec 64) +
          BitVec.ofNat 64 s) * (12 : BitVec 64) =
        wit + BitVec.ofNat 64 (metaBase + 12 * (slotBase + 1 + s)) := by
      rw [hMetaPtr, extuw_toBitVec, bv64_ofNat_add_lit slotBase 1 (by omega),
        bv64_ofNat_add (by omega), mww_slotMeta_ptr wit (by omega)]
    c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (by dsimp only; exact hGSlotPtr) (by omega) hW64 hmW ?_
    c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (by dsimp only; rw [hGSlotPtr, bv64_add_lit wit _ 4 (by omega)])
      (by omega) hW64 hmW ?_
    let outOff := mwwSlotLitOff witBs nFns nFr (slotBase + 1 + s)
    let sOutW := mwwSlotWidth witBs nFns nFr (slotBase + 1 + s)
    have houtOffLt := (rdU32At witBs (metaBase + 12 * (slotBase + 1 + s))).toNat_lt
    have hsOutWLt := (rdU32At witBs (metaBase + 12 * (slotBase + 1 + s) + 4)).toNat_lt
    frecipe split_ret0
    have hOutFit : outOff + sOutW ≤ nSL := by
      simp only [UInt32.toNat_toBitVec, u32_toNat_mod64] at hc
      rw [Nat.mod_eq_of_lt (by omega)] at hc
      exact hc
    clear hc; frecipe split_ret0
    have hOutBd : sOutW ≤ waMaxWidth := u32_le_lit_of_mod (by decide) hc
    clear hc; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq rfl (by omega) hP64 hmP ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (bv64_add_lit pkg opOff 4 (by omega)) (by omega) hP64 hmP ?_
    let tag := (rdU32At pkgBs opOff).toNat; let p0 := (rdU32At pkgBs (opOff + 4)).toNat
    have hOutPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
        ((rdU32At witBs 8).toBitVec.setWidth 64 <<< 3) +
        (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) +
        ((rdU32At witBs (metaBase + 12 * (slotBase + 1 + s))).toBitVec.setWidth 64 <<< 2) =
        wit + BitVec.ofNat 64 (slBase + 4 * outOff) := by
      rw [hSlPtr, mww_u32_ptr wit (by
        dsimp only [outOff, mwwSlotLitOff, nFns, nFr] at hOutFit
        dsimp only [slBase, metaBase, nFns, nFr]; rw [hLay.2.2.1]; omega)]; rfl
    have hStepNext : ∀ (s1V nxOpV : BitVec 64),
        s1V = BitVec.ofNat 64 (s + 1) →
        nxOpV = BitVec.ofNat 64 (opOff + w2agOpBytes tag p0) →
        ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff →
        wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl)
            (.var s1V, .var ((rdU32At pkgBs (fOff + 12)).toBitVec.setWidth 64), ())) fun more =>
          .jnz (.var more.1) (.jump L (.var s1V, .var nxOpV, ())) (.jump B ())) m := by
      intro s1V nxOpV hs1 hNx hOpPost; subst hs1 hNx
      have hSpanNext := w2agOpsSpan_snoc hSpanPref hOp12 hTagLe20 hSpanRem.2.2.1 hOpStepLe rfl
      have hPriorNext : ∀ u < 1 + (s + 1),
          mwwSlotLitOff witBs nFns nFr (slotBase + u) +
            mwwSlotWidth witBs nFns nFr (slotBase + u) ≤ nSL := fun u hu => by
        by_cases hult : u < 1 + s
        · exact hPrior u hult
        · have hueq : u = 1 + s := by omega
          subst hueq; simpa only [show slotBase + (1 + s) = slotBase + 1 + s by omega] using hOutFit
      have hOpsNext : ∀ (g : Aig), g.A = (rdU32At cecBs 8).toNat →
          ∀ (hSz : g.nodes.size = (rdU32At cecBs 12).toNat),
          (∀ i (hi : i < (rdU32At cecBs 12).toNat),
            g.nodes[i]'(by omega) = (rdU32At cecBs (20 + 8 * i),
              rdU32At cecBs (20 + 8 * i + 4))) →
          FrameOpsWitOk g pkgBs witBs nFns nFr nSl nSL (rdU32At witBs 20).toNat
            fnIdx fr slotBase (s + 1) 0 (fOff + 16) := fun g hA hSz hNd =>
        frameOpsWitOk_snoc s 0 (fOff + 16) opOff hSpanPref (hOpsPrev g hA hSz hNd)
          (by simpa only [Nat.zero_add] using hOpPost g hA hSz hNd)
      c0_hsplit_nobound
      · c0_hfast_nogrp_nobound
        rw [UInt32.toNat_toBitVec, u32_toNat_mod64,
          Nat.mod_eq_of_lt (by omega : s + 1 < 2 ^ 64)] at hc
        exact hL (nSt - (s + 1)) _ m (by omega)
          ⟨s + 1, opOff + w2agOpBytes tag p0, hc, rfl, rfl, rfl, rfl,
            hSpanNext, hPriorNext, hOpsNext⟩
      · c0_hfast_nogrp_nobound
        rw [UInt32.toNat_toBitVec, u32_toNat_mod64,
          Nat.mod_eq_of_lt (by omega : s + 1 < 2 ^ 64)] at hc
        have hsEnd : s + 1 = nSt := by omega
        exact hB () m ⟨rfl, fun g hA hSz hNd =>
          ⟨hFnLt, hSlFit, hInW, hInFit, hOutWEqF, by
            have hN := hOpsNext g hA hSz hNd; rw [hsEnd] at hN; exact hN⟩⟩
    have hNx : BitVec.ofNat 64 opOff +
        (if ((rdU32At pkgBs opOff).toBitVec.setWidth 64 == 0) = true
         then (12 : BitVec 64) +
           (((rdU32At pkgBs (opOff + 4)).toBitVec.setWidth 64 + 31) >>> 5 <<< 2)
         else if ((rdU32At pkgBs opOff).toBitVec.setWidth 64 == 1) = true then (12 : BitVec 64)
         else if (((rdU32At pkgBs opOff).toBitVec.setWidth 64).ule 7 ||
               BitVec.ule 11 ((rdU32At pkgBs opOff).toBitVec.setWidth 64) &&
                 ((rdU32At pkgBs opOff).toBitVec.setWidth 64).ule 13 ||
             BitVec.ule 16 ((rdU32At pkgBs opOff).toBitVec.setWidth 64) &&
               ((rdU32At pkgBs opOff).toBitVec.setWidth 64).ule 18) = true
           then 16 else 20) = BitVec.ofNat 64 (opOff + w2agOpBytes tag p0) := by
      rw [bv64_w2agOpBytes_sel hTagLe20, bv64_ofNat_add hOpStepLt64]
    have hs1 : BitVec.ofNat 64 s + (1 : BitVec 64) = BitVec.ofNat 64 (s + 1) :=
      bv64_ofNat_add_lit s 1 (by omega)
    c0_hsplit_nobound
    · clear hc; c0_hfast_nogrp_nobound
      exact stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hWLo _ m _ X ⟨
        pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, _, hMww, by omega, hOp12, hOpStepLe,
        hOutFit, hOutBd, hPrior, rfl, extuw_toBitVec _, rfl, hOutPtr, hmPW,
        fun rc h => ⟨rfl, h⟩⟩) (hStepNext _ _ hs1 hNx)
    · have hTagGe2 : 2 ≤ tag := by
        rw [UInt32.toNat_toBitVec, u32_toNat_mod64, show (1 : BitVec 64).toNat = 1 from rfl] at hc
        omega
      clear hc; c0_hsplit_nobound
      · have hWHiB : 14 ≤ tag ∧ tag ≤ 18 := by
          rcases Bool.and_eq_true_iff.mp hc with ⟨h14, h18⟩
          simp only [BitVec.ule, BitVec.toNat_setWidth, UInt32.toNat_toBitVec, u32_toNat_mod64,
            decide_eq_true_eq] at h14 h18
          exact ⟨h14, h18⟩
        clear hc; c0_hfast_nogrp_nobound
        exact stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hWHi _ m _ X ⟨
          pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, _, hMww, by omega, hWHiB.1, hWHiB.2,
          hOpStepLe, hOutFit, hOutBd, hPrior, rfl, extuw_toBitVec _, rfl, hOutPtr, hmPW,
          fun rc h => ⟨rfl, h⟩⟩) (hStepNext _ _ hs1 hNx)
      · clear hc; c0_hsplit_nobound
        · have hTag20 : tag = 20 := u32_toNat_eq_of_setWidth64_lit 20 (by decide) hc
          have hOp20 : opOff + 20 ≤ pkgBs.length := by
            dsimp only [tag] at hTag20
            rw [hTag20, show w2agOpBytes 20 _ = 20 from rfl] at hOpStepLe; omega
          exact stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hCall _ m _ X ⟨
            pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, _, hMww, hPkgTab, hFnLt, hFrLt,
            hPrevFr, by omega, hTag20, hOp20, hOutFit, hOutBd, hPrior, rfl,
            by rw [extuw_toBitVec, bv64_pack_fnFr (by omega) (by omega)], extuw_toBitVec _, rfl,
            hmPW, fun rc h => ⟨rfl, h⟩⟩) (hStepNext _ _ hs1 hNx)
        · have hTagLe19 : tag ≤ 19 := by
            have : (rdU32At pkgBs opOff).toNat ≠ 20 := fun h => hc (by rw [extuw_toBitVec, h]; rfl)
            dsimp only [tag]; omega
          clear hc; c0_hsplit_nobound
          · have hTagLe7 : tag ≤ 7 := u32_le_lit_of_mod (by decide) hc
            exact stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hGLo _ m _ X ⟨
              pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hCecWf, hMww, by omega,
              hTagGe2, hTagLe7, hOpStepLe, hOutFit, hOutBd, hPrior, rfl, extuw_toBitVec _, rfl,
              hm, fun rc h => ⟨rfl, h⟩⟩) (hStepNext _ _ hs1 hNx)
          · have hTagGe8 : 8 ≤ tag := by
              rw [UInt32.toNat_toBitVec, u32_toNat_mod64,
                show (7 : BitVec 64).toNat = 7 from rfl] at hc
              omega
            exact stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hGHi _ m _ X ⟨
              pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hCecWf, hMww, by omega,
              hTagGe8, hTagLe19, hOpStepLe, hOutFit, hOutBd, hPrior, rfl, extuw_toBitVec _, rfl,
              hm, fun rc h => ⟨rfl, h⟩⟩) (hStepNext _ _ hs1 hNx)

/-! ## 4. `mw_check_root_{in,po,rmap,io}` WP Proofs -/

@[expose] def mwCheckRootInSpec : Spec [i64, i64, i64] [i64] :=
  fun (rInPtr, rInWV, nPiV, ()) m Q _ =>
    ∃ (witBs : List UInt8) (wit : BitVec 64) (off n nPi : Nat) (R : Mem 64 → Prop),
      witBs.length ≤ 2 ^ 64 ∧ n < 2 ^ 32 ∧ nPi < 2 ^ 32 ∧
      off + 4 * n ≤ witBs.length ∧
      rInPtr = wit + BitVec.ofNat 64 off ∧
      rInWV = BitVec.ofNat 64 n ∧ nPiV = BitVec.ofNat 64 nPi ∧
      (Eq (witBs.At wit) ⋆ R) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧ ∀ k < n, (rdU32At witBs (off + 4 * k) >>> 1).toNat ≤ nPi)) →
        Q (rc, ()) m)

theorem mwCheckRootIn_wp (Γ : Env) :
    ∀ xs m Q X, mwCheckRootInSpec xs m Q X → Func.wp Γ mwCheckRootInBody xs m Q X := by
  rintro ⟨rInPtr, rInWV, nPiV, ⟨⟩⟩ m Q X
    ⟨witBs, wit, off, n, nPi, R, hW64, hnLt, hnPiLt, hFit, hpEq, hnEq, hPiEq, hm, hQ⟩
  subst hpEq hnEq hPiEq
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  dsimp only [Func.wp, mwCheckRootInBody]; c0_hsplit_nobound
  · have hn0 : n = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hc
    c0_hfast_nogrp_nobound; exact hQ 1#64 (Or.inr ⟨rfl, fun k hk => by omega⟩)
  · have hnPos : 0 < n := by have : n ≠ 0 := fun h => hc (by rw [h]; rfl); omega
    let inv (lim : Nat) : Prop := ∀ i < lim, (rdU32At witBs (off + 4 * i) >>> 1).toNat ≤ nPi
    refine wp_loop_break_group (fun () mEnd => m = mEnd ∧ inv n)
      (fun rem (kv, ()) mL =>
        ∃ k : Nat, k < n ∧ rem = n - k ∧ kv = BitVec.ofNat 64 k ∧ m = mL ∧ inv k)
      (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
        rcases hmEnd with rfl; exact hQ 1#64 (Or.inr ⟨rfl, hAll⟩))
      ?_ (fun _ L _ hL => hL n (0, ()) m ⟨0, hnPos, by omega, rfl, rfl, fun _ hi => nomatch hi⟩)
    rintro B L rem ⟨kv, ⟨⟩⟩ mL hB hL ⟨k, hkLt, hrem, rfl, rfl, hPrev⟩
    subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (by dsimp only; rw [bv64_shl2 (by omega), bv64_add_ofNat wit (by omega)])
      (by omega) hW64 hm ?_
    frecipe split_ret0
    have hKOk : (rdU32At witBs (off + 4 * k) >>> 1).toNat ≤ nPi := by
      have := (rdU32At witBs (off + 4 * k) >>> 1).toNat_lt
      rw [bv32_ushr1_eq, UInt32.toNat_toBitVec, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : nPi < 2 ^ 64)] at hc
      exact hc
    exact wp_loop_inc1 (P := inv) hkLt (by omega) hL hB (forall_lt_succ hPrev hKOk)

@[expose] def mwCheckRootPoSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cecOutBase, poBase, rOutPtr, rOutV, nPoV, ()) m Q _ =>
    ∃ (cecBs witBs : List UInt8) (cec wit : BitVec 64)
      (cOff poOff rOff rOut nPo : Nat) (R1 R2 : Mem 64 → Prop),
      cecBs.length ≤ 2 ^ 64 ∧ witBs.length ≤ 2 ^ 64 ∧
      rOut < 2 ^ 32 ∧ nPo < 2 ^ 32 ∧
      cOff + 8 * nPo ≤ cecBs.length ∧
      poOff + 4 * nPo ≤ witBs.length ∧
      rOff + 4 * rOut ≤ witBs.length ∧
      cecOutBase = cec + BitVec.ofNat 64 cOff ∧
      poBase = wit + BitVec.ofNat 64 poOff ∧
      rOutPtr = wit + BitVec.ofNat 64 rOff ∧
      rOutV = BitVec.ofNat 64 rOut ∧ nPoV = BitVec.ofNat 64 nPo ∧
      (Eq (cecBs.At cec) ⋆ R1) m ∧ (Eq (witBs.At wit) ⋆ R2) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧ ∀ j < nPo,
          let p := (rdU32At witBs (poOff + 4 * j)).toNat
          p < rOut ∧ rdU32At cecBs (cOff + 8 * j) = rdU32At witBs (rOff + 4 * p))) →
        Q (rc, ()) m)

theorem mwCheckRootPo_wp (Γ : Env) :
    ∀ xs m Q X, mwCheckRootPoSpec xs m Q X → Func.wp Γ mwCheckRootPoBody xs m Q X := by
  rintro ⟨cecOutBase, poBase, rOutPtr, rOutV, nPoV, ⟨⟩⟩ m Q X
    ⟨cecBs, witBs, cec, wit, cOff, poOff, rOff, rOut, nPo, R1, R2, hC64, hW64, hrOutLt, hnPoLt,
      hCFit, hPoFit, hRFit, hcEq, hpoEq, hrEq, hrOEq, hnPEq, hmC, hmW, hQ⟩
  subst hcEq hpoEq hrEq hrOEq hnPEq
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  dsimp only [Func.wp, mwCheckRootPoBody]; c0_hsplit_nobound
  · have hn0 : nPo = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hc
    c0_hfast_nogrp_nobound; exact hQ 1#64 (Or.inr ⟨rfl, fun j hj => by omega⟩)
  · have hnPos : 0 < nPo := by have : nPo ≠ 0 := fun h => hc (by rw [h]; rfl); omega
    let inv (lim : Nat) : Prop := ∀ k < lim,
      let p := (rdU32At witBs (poOff + 4 * k)).toNat
      p < rOut ∧ rdU32At cecBs (cOff + 8 * k) = rdU32At witBs (rOff + 4 * p)
    refine wp_loop_break_group (fun () mEnd => m = mEnd ∧ inv nPo)
      (fun rem (jv, ()) mL =>
        ∃ j : Nat, j < nPo ∧ rem = nPo - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ inv j)
      (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
        rcases hmEnd with rfl; exact hQ 1#64 (Or.inr ⟨rfl, hAll⟩))
      ?_ (fun _ L _ hL => hL nPo (0, ()) m ⟨0, hnPos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
    rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
    subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (by dsimp only; rw [bv64_shl2 (by omega), bv64_add_ofNat wit (by omega)])
      (by omega) hW64 hmW ?_
    let p := (rdU32At witBs (poOff + 4 * j)).toNat
    frecipe split_ret0
    have hpLt : p < rOut := by
      rw [UInt32.toNat_toBitVec, u32_toNat_mod64, Nat.mod_eq_of_lt (by omega : rOut < 2 ^ 64)] at hc
      exact hc
    clear hc; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (by dsimp only; exact mww_u32_ptr wit (by omega))
      (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (by dsimp only; rw [bv64_shl3 (by omega), bv64_add_ofNat cec (by omega)])
      (by omega) hC64 hmC ?_
    exact wp_jnz_eq32_u32_inc_bv (P := inv) rfl hjLt (by omega) hRet0 hL hB
      (fun hEq => forall_lt_succ hPrev ⟨hpLt, hEq⟩)

@[expose] def mwCheckRootRmapSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (cecFlBase, rmBase, rOutPtr, rStV, rOutV, nFlV, ()) m Q _ =>
    ∃ (cecBs witBs : List UInt8) (cec wit : BitVec 64)
      (cOff rmOff rOff rSt rOut nFl : Nat) (R1 R2 : Mem 64 → Prop),
      cecBs.length ≤ 2 ^ 64 ∧ witBs.length ≤ 2 ^ 64 ∧
      rSt < 2 ^ 32 ∧ rOut < 2 ^ 32 ∧ nFl < 2 ^ 32 ∧
      cOff + 8 * nFl ≤ cecBs.length ∧
      rmOff + 4 * nFl ≤ witBs.length ∧
      rOff + 4 * (rOut + rSt) ≤ witBs.length ∧
      cecFlBase = cec + BitVec.ofNat 64 cOff ∧
      rmBase = wit + BitVec.ofNat 64 rmOff ∧
      rOutPtr = wit + BitVec.ofNat 64 rOff ∧
      rStV = BitVec.ofNat 64 rSt ∧ rOutV = BitVec.ofNat 64 rOut ∧ nFlV = BitVec.ofNat 64 nFl ∧
      (Eq (cecBs.At cec) ⋆ R1) m ∧ (Eq (witBs.At wit) ⋆ R2) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧ ∀ u < nFl,
          let w := rdU32At witBs (rmOff + 4 * u)
          let gi := (w >>> 1).toNat
          gi < rSt ∧
            rdU32At cecBs (cOff + 8 * u) = rdU32At witBs (rOff + 4 * (rOut + gi)) ^^^ (w &&& 1))) →
        Q (rc, ()) m)

theorem mwCheckRootRmap_wp (Γ : Env) :
    ∀ xs m Q X, mwCheckRootRmapSpec xs m Q X → Func.wp Γ mwCheckRootRmapBody xs m Q X := by
  rintro ⟨cecFlBase, rmBase, rOutPtr, rStV, rOutV, nFlV, ⟨⟩⟩ m Q X
    ⟨cecBs, witBs, cec, wit, cOff, rmOff, rOff, rSt, rOut, nFl, R1, R2, hC64, hW64, hrStLt,
      hrOutLt, hnFlLt, hCFit, hRmFit, hRFit, hcEq, hrmEq, hrEq, hrSEq, hrOEq, hnFEq, hmC, hmW, hQ⟩
  subst hcEq hrmEq hrEq hrSEq hrOEq hnFEq
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  dsimp only [Func.wp, mwCheckRootRmapBody]; c0_hsplit_nobound
  · have hn0 : nFl = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hc
    c0_hfast_nogrp_nobound; exact hQ 1#64 (Or.inr ⟨rfl, fun u hu => by omega⟩)
  · have hnPos : 0 < nFl := by have : nFl ≠ 0 := fun h => hc (by rw [h]; rfl); omega
    let inv (lim : Nat) : Prop := ∀ k < lim,
      let w := rdU32At witBs (rmOff + 4 * k)
      let gi := (w >>> 1).toNat
      gi < rSt ∧
        rdU32At cecBs (cOff + 8 * k) = rdU32At witBs (rOff + 4 * (rOut + gi)) ^^^ (w &&& 1)
    refine wp_loop_break_group (fun () mEnd => m = mEnd ∧ inv nFl)
      (fun rem (uv, ()) mL =>
        ∃ u : Nat, u < nFl ∧ rem = nFl - u ∧ uv = BitVec.ofNat 64 u ∧ m = mL ∧ inv u)
      (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
        rcases hmEnd with rfl; exact hQ 1#64 (Or.inr ⟨rfl, hAll⟩))
      ?_ (fun _ L _ hL => hL nFl (0, ()) m ⟨0, hnPos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
    rintro B L rem ⟨uv, ⟨⟩⟩ mL hB hL ⟨u, huLt, hrem, rfl, rfl, hPrev⟩
    subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (by dsimp only; rw [bv64_shl2 (by omega), bv64_add_ofNat wit (by omega)])
      (by omega) hW64 hmW ?_
    let w := rdU32At witBs (rmOff + 4 * u); let gi := (w >>> 1).toNat
    have hgiLt32 := (w >>> 1).toNat_lt
    frecipe split_ret0
    have hgiLt : gi < rSt := by
      rw [bv32_ushr1_eq, UInt32.toNat_toBitVec, Nat.mod_eq_of_lt (by omega : gi < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rSt < 2 ^ 64)] at hc
      exact hc
    clear hc; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (by
        dsimp only [gi, w] at hgiLt hgiLt32 ⊢
        rw [bv32_ushr1_eq, extuw_toBitVec, bv64_ofNat_add (by omega), bv64_shl2 (by omega),
          bv64_add_ofNat wit (by omega)])
      (by dsimp only [gi, w] at hgiLt; omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (by dsimp only; rw [bv64_shl3 (by omega), bv64_add_ofNat cec (by omega)])
      (by omega) hC64 hmC ?_
    frecipe split_ret0
    have hBitEq : rdU32At cecBs (cOff + 8 * u) =
        rdU32At witBs (rOff + 4 * (rOut + gi)) ^^^ (w &&& 1) := by
      apply UInt32.toBitVec_inj.mp
      rw [UInt32.toBitVec_xor, UInt32.toBitVec_and]; exact hc
    exact wp_loop_inc1 (P := inv) huLt (by omega) hL hB (forall_lt_succ hPrev ⟨hgiLt, hBitEq⟩)

@[expose] def mwCheckRootIoSpec : Spec [i64, i64, i64] [i64] :=
  fun (pkg, cec, wit, ()) m Q _ =>
    ∃ (pkgBs cecBs witBs : List UInt8) (R : Mem 64 → Prop),
      CecBufWf cecBs ∧ MwwBufWf pkgBs cecBs witBs ∧ PkgTableOkRaw pkgBs witBs ∧
      (∀ fr < (rdU32At witBs 8).toNat, FramePost pkgBs cecBs witBs fr) ∧
      (Eq (pkgBs.At pkg) ⋆ Eq (cecBs.At cec) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      (∀ rc : BitVec 64, (rc = 0#64 ∨ (rc = 1#64 ∧ RootIoOkRaw pkgBs cecBs witBs)) → Q (rc, ()) m)

theorem mwCheckRootIo_wp (Γ : Env)
    (hIn : ∀ xs m Q X, mwCheckRootInSpec xs m Q X →
      Γ "mw_check_root_in" [i64, i64, i64] [i64] xs m Q X)
    (hPo : ∀ xs m Q X, mwCheckRootPoSpec xs m Q X →
      Γ "mw_check_root_po" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hRm : ∀ xs m Q X, mwCheckRootRmapSpec xs m Q X →
      Γ "mw_check_root_rmap" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mwCheckRootIoSpec xs m Q X → Func.wp Γ mwCheckRootIoBody xs m Q X := by
  rintro ⟨pkg, cec, wit, ⟨⟩⟩ m Q X ⟨pkgBs, cecBs, witBs, R, hCecWf, hMww, hPkgTab, hAllFr, hm, hQ⟩
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (cecBs.At cec) ⋆ Eq (witBs.At wit) ⋆ R)) m := by fperm hm
  have hmC : (Eq (cecBs.At cec) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ R)) m := by fperm hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (cecBs.At cec) ⋆ R)) m := by fperm hm
  have hLay := mww_layout_bounds hMww
  rcases hCecWf with ⟨hC20, hC64, _, _, hCTot, hCOPos, hCOBd, hCLen⟩
  rcases hMww with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, hOutSum, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let nAux := (rdU32At witBs 20).toNat; let nPo := (rdU32At witBs 24).toNat
  let nFl := (rdU32At witBs 28).toNat; let rSt := (rdU32At witBs 32).toNat
  let rOut := (rdU32At witBs 36).toNat
  let frMeta := mwwFrameMetaOff nFns; let metaBase := mwwSlotMetaOff nFns nFr
  let slBase := mwwSlotLitsOff nFns nFr nSl; let auxBase := mwwAuxOff nFns nFr nSl nSL
  let poBase := mwwPoIdxOff nFns nFr nSl nSL nAux
  let rmBase := mwwRmapOff nFns nFr nSl nSL nAux nPo
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hMaxN : cecMaxNodes = 0x04000000 := rfl; have hMaxO : cecMaxOut = 1048576 := rfl
  have hrStLt := (rdU32At witBs 32).toNat_lt; have hrOutLt := (rdU32At witBs 36).toNat_lt
  have hFrMetaBd : frMeta + 8 * nFr ≤ witBs.length := by
    dsimp only [frMeta, mwwFrameMetaOff]; omega
  have hMetaBd : metaBase + 12 * nSl ≤ witBs.length := by
    dsimp only [metaBase]; rw [hLay.2.1]; omega
  have hSlBaseLt : slBase + 4 * nSL ≤ witBs.length := by
    dsimp only [slBase]; rw [hLay.2.2.1]; omega
  have hAuxBaseLt : auxBase + 4 * nAux ≤ witBs.length := by
    dsimp only [auxBase]; rw [hLay.2.2.2.1]; omega
  have hPoFit : poBase + 4 * nPo ≤ witBs.length := by
    dsimp only [poBase, mwwPoIdxOff]; rw [hLay.2.2.2.1]; omega
  have hRmFit : rmBase + 4 * nFl ≤ witBs.length := by
    dsimp only [rmBase, mwwRmapOff, mwwPoIdxOff]; rw [hLay.2.2.2.1]; omega
  have hFrMetaPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) =
      wit + BitVec.ofNat 64 frMeta := mww_frMeta_ptr wit (by omega)
  have hMetaPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      ((rdU32At witBs 8).toBitVec.setWidth 64 <<< 3) = wit + BitVec.ofNat 64 metaBase :=
    mww_metaBase_ptr2 wit (by omega)
  have hSlPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      ((rdU32At witBs 8).toBitVec.setWidth 64 <<< 3) +
      (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) =
      wit + BitVec.ofNat 64 slBase := by
    rw [hMetaPtr, mww_slBase_ptr wit (by dsimp only [metaBase]; rw [hLay.2.1]; omega)]; rfl
  have hPoPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      ((rdU32At witBs 8).toBitVec.setWidth 64 <<< 3) +
      (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) +
      ((rdU32At witBs 16).toBitVec.setWidth 64 <<< 2) +
      ((rdU32At witBs 20).toBitVec.setWidth 64 <<< 2) = wit + BitVec.ofNat 64 poBase := by
    rw [hSlPtr, mww_u32_ptr wit (by omega), mww_u32_ptr wit (by
      dsimp only [slBase]; rw [hLay.2.2.1]; omega)]; rfl
  have hRmPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      ((rdU32At witBs 8).toBitVec.setWidth 64 <<< 3) +
      (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) +
      ((rdU32At witBs 16).toBitVec.setWidth 64 <<< 2) +
      ((rdU32At witBs 20).toBitVec.setWidth 64 <<< 2) +
      ((rdU32At witBs 24).toBitVec.setWidth 64 <<< 2) = wit + BitVec.ofNat 64 rmBase := by
    rw [hPoPtr, mww_u32_ptr wit (by omega)]; rfl
  have hRFrMPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      (((rdU32At witBs 8).toBitVec.setWidth 64 - (1 : BitVec 64)) <<< 3) =
      wit + BitVec.ofNat 64 (frMeta + 8 * (nFr - 1)) := by
    rw [hFrMetaPtr, extuw_toBitVec, bv64_sub_lit nFr 1 (by omega) (by omega),
      bv64_shl3 (by omega), bv64_add_ofNat wit (by omega)]
  dsimp only [Func.wp, mwCheckRootIoBody]; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 4) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 8) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 12) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 16) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 20) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 24) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 28) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 32) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 36) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; exact hRFrMPtr) (by omega) hW64 hmW ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hRFrMPtr, bv64_add_lit wit _ 4 (by omega)])
    (by omega) hW64 hmW ?_
  frecipe split_ret0
  have hRootFnIdx : (rdU32At witBs (mwwFrameMetaOff nFns + 8 * (nFr - 1))).toNat = nFns - 1 := by
    have := (rdU32At witBs (mwwFrameMetaOff nFns + 8 * (nFr - 1))).toNat_lt
    rw [extuw_toBitVec, extuw_toBitVec, bv64_sub_lit nFns 1 (by omega) (by omega)] at hc
    exact (bv64_ofNat_eq_iff (by omega) (by omega)).mp hc
  clear hc
  have hRootBds := framePost_slot_bounds (hAllFr (nFr - 1) (by omega))
  dsimp only [mwwFrameMetaOff, mwwFnMetaOff] at hRootBds
  rw [show (rdU32At witBs (40 + 8 * (rdU32At witBs 4).toNat + 8 *
    ((rdU32At witBs 8).toNat - 1))).toNat = nFns - 1 from hRootFnIdx] at hRootBds
  rcases hRootBds with ⟨_, hRSlFit, hRInWS, hRInFit, hRSlots⟩
  have hRootTab := hPkgTab.2.2 (nFns - 1) (by omega)
  dsimp only [mwwFnMetaOff] at hRootTab
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by
      dsimp only
      rw [extuw_toBitVec, bv64_sub_lit nFns 1 (by omega) (by omega), bv64_shl3 (by omega),
        bv64_lit_add wit 40 _ (by omega)])
    (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  let rootBase := (rdU32At witBs (frMeta + 8 * (nFr - 1) + 4)).toNat
  let rootFnOff := (rdU32At witBs (40 + 8 * (nFns - 1))).toNat
  have hrootBaseLt := (rdU32At witBs (frMeta + 8 * (nFr - 1) + 4)).toNat_lt
  have hrootFnOffLt := (rdU32At witBs (40 + 8 * (nFns - 1))).toNat_lt
  have hRSlFit' : rootBase + 1 + (rdU32At pkgBs (rootFnOff + 12)).toNat ≤ nSl := hRSlFit
  have hRInFit' : mwwSlotLitOff witBs nFns nFr rootBase +
      (rdU32At pkgBs rootFnOff).toNat ≤ nSL := hRInFit
  have hRSlots' : ∀ u < 1 + (rdU32At pkgBs (rootFnOff + 12)).toNat,
      mwwSlotLitOff witBs nFns nFr (rootBase + u) +
        mwwSlotWidth witBs nFns nFr (rootBase + u) ≤ nSL := hRSlots
  have hrFnOff16 : rootFnOff + 16 ≤ pkgBs.length := by
    have := hRootTab.1; have := hRootTab.2.1; omega
  have hRFhPtr : pkg + (rdU32At witBs (40 + 8 * (nFns - 1))).toBitVec.setWidth 64 =
      pkg + BitVec.ofNat 64 rootFnOff := by rw [extuw_toBitVec]
  refine wp_load_u32_eq (by dsimp only; exact hRFhPtr) (by omega) hP64 hmP ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hRFhPtr, bv64_add_lit pkg _ 4 (by omega)])
    (by omega) hP64 hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hRFhPtr, bv64_add_lit pkg _ 8 (by omega)])
    (by omega) hP64 hmP ?_
  let rInW := (rdU32At pkgBs rootFnOff).toNat
  let rFnOutW := (rdU32At pkgBs (rootFnOff + 4)).toNat
  let rOutS := (rdU32At pkgBs (rootFnOff + 8)).toNat
  have hrInWLt := (rdU32At pkgBs rootFnOff).toNat_lt
  have hrFnOutWLt := (rdU32At pkgBs (rootFnOff + 4)).toNat_lt
  have hrOutSLt : rOutS < 1 + (rdU32At pkgBs (rootFnOff + 12)).toNat := hRootTab.2.2.2.2.2.1
  frecipe split_ret0
  have hRootOutEq : rFnOutW = rSt + rOut := by
    rw [extuw_toBitVec, extuw_toBitVec, extuw_toBitVec, bv64_ofNat_add (by omega)] at hc
    exact (bv64_ofNat_eq_iff (by omega) (by omega)).mp hc
  clear hc; c0_hfast_nogrp_nobound
  have hPROM : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      ((rdU32At witBs 8).toBitVec.setWidth 64 <<< 3) +
      ((rdU32At witBs (frMeta + 8 * (nFr - 1) + 4)).toBitVec.setWidth 64 +
        (rdU32At pkgBs (rootFnOff + 8)).toBitVec.setWidth 64) * (12 : BitVec 64) =
      wit + BitVec.ofNat 64 (metaBase + 12 * (rootBase + rOutS)) := by
    rw [hMetaPtr, extuw_toBitVec, extuw_toBitVec, bv64_ofNat_add (by omega),
      mww_slotMeta_ptr wit (by omega)]
  refine wp_load_u32_eq (by dsimp only; exact hPROM) (by omega) hW64 hmW ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by dsimp only; rw [hPROM, bv64_add_lit wit _ 4 (by omega)])
    (by omega) hW64 hmW ?_
  let rOutOff := mwwSlotLitOff witBs nFns nFr (rootBase + rOutS)
  let rOutW := mwwSlotWidth witBs nFns nFr (rootBase + rOutS)
  frecipe split_ret0; have hRootOutWEq : rOutW = rFnOutW := u32_toNat_eq_of_setWidth64 hc; clear hc
  have hrOutSlotFit : rOutOff + rOutW ≤ nSL := hRSlots' rOutS hrOutSLt
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 8) rfl (by omega) hC64 hmC ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 12) rfl (by omega) hC64 hmC ?_; c0_hfast_nogrp_nobound
  let nPi := (rdU32At cecBs 8).toNat; let nG := (rdU32At cecBs 12).toNat
  refine wp_load_u32_eq (by
      dsimp only; rw [hMetaPtr, extuw_toBitVec, mww_slotMeta_ptr wit (by omega)])
    (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  let rInOff := mwwSlotLitOff witBs nFns nFr rootBase
  have hrInFit' : rInOff + rInW ≤ nSL := hRInFit'
  have hCecOutPtr : cec + (20 : BitVec 64) + ((rdU32At cecBs 12).toBitVec.setWidth 64 <<< 3) =
      cec + BitVec.ofNat 64 (20 + 8 * nG) := by
    rw [extuw_toBitVec, bv64_shl3 (by omega), bv64_lit_add cec 20 _ (by omega)]
  have hROutPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      ((rdU32At witBs 8).toBitVec.setWidth 64 <<< 3) +
      (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) +
      ((rdU32At witBs (metaBase + 12 * (rootBase + rOutS))).toBitVec.setWidth 64 <<< 2) =
      wit + BitVec.ofNat 64 (slBase + 4 * rOutOff) := by
    rw [hSlPtr, mww_u32_ptr wit (by
      dsimp only [rOutOff, mwwSlotLitOff, nFns, nFr] at hrOutSlotFit
      dsimp only [slBase, metaBase, nFns, nFr]; rw [hLay.2.2.1]; omega)]; rfl
  refine stepCall_nz (P := ∀ k < rInW, (mwwRootInLit witBs k >>> 1).toNat ≤ nPi) hRet0 (by
    dsimp only [vals, Arg.val]
    exact hIn _ m _ X ⟨witBs, wit, slBase + 4 * rInOff, rInW, nPi, _, hW64, hrInWLt, by omega,
      by omega,
      by rw [hSlPtr, mww_u32_ptr wit (by
          dsimp only [rInOff, mwwSlotLitOff, rootBase, nFns, nFr] at hrInFit'
          dsimp only [slBase, metaBase, nFns, nFr]; rw [hLay.2.2.1]; omega)]; rfl,
      extuw_toBitVec _, extuw_toBitVec _, hmW, fun rc h => ⟨rfl, h.imp_right fun ⟨rfl, hInBd⟩ =>
        ⟨rfl, fun k hk => by
          have hk' := hInBd k hk
          change (rdU32At witBs (slBase + 4 * (rInOff + k)) >>> 1).toNat ≤ nPi
          rw [show slBase + 4 * (rInOff + k) = slBase + 4 * rInOff + 4 * k by omega]
          exact hk'⟩⟩⟩) fun hRootInBd => ?_
  c0_hfast_nogrp_nobound
  refine stepCall_nz (P := ∀ j < nPo, let p := mwwPoIdxAt witBs j;
      p < rOut ∧ rdU32At cecBs (20 + 8 * nG + 8 * j) =
        mwwSlotLit witBs nFns nFr nSl (rootBase + rOutS) p) hRet0 (by
    dsimp only [vals, Arg.val]
    exact hPo _ m _ X ⟨cecBs, witBs, cec, wit, 20 + 8 * nG, poBase, slBase + 4 * rOutOff,
      rOut, nPo, _, _, hC64, hW64, hrOutLt, by omega, by omega, hPoFit, by omega,
      hCecOutPtr, hPoPtr, hROutPtr, extuw_toBitVec _, extuw_toBitVec _, hmC, hmW,
      fun rc h => ⟨rfl, h.imp_right fun ⟨rfl, hPoAll⟩ => ⟨rfl, fun j hj => by
        obtain ⟨hpLt, hEq⟩ := hPoAll j hj
        refine ⟨hpLt, ?_⟩
        rw [mwwSlotLit_eq]; exact hEq⟩⟩⟩) fun hPoOk => ?_
  c0_hfast_nogrp_nobound
  exact stepCall_tail (P := RootIoOkRaw pkgBs cecBs witBs) (by
    dsimp only [vals, Arg.val]
    exact hRm _ m _ X ⟨cecBs, witBs, cec, wit, 20 + 8 * nG + 8 * nPo, rmBase,
      slBase + 4 * rOutOff, rSt, rOut, nFl, _, _, hC64, hW64, hrStLt, hrOutLt, by omega,
      by omega, hRmFit, by omega,
      by rw [hCecOutPtr, mww_u64_ptr cec (by omega)],
      hRmPtr, hROutPtr, extuw_toBitVec _, extuw_toBitVec _, extuw_toBitVec _, hmC, hmW,
      fun rc h => ⟨rfl, h.imp_right fun ⟨rfl, hRmAll⟩ =>
        ⟨rfl, hRootFnIdx, hRootOutEq, hRootOutWEq, hRootInBd, hPoOk, fun u hu => by
          obtain ⟨hgiLt, hEq⟩ := hRmAll u hu
          refine ⟨hgiLt, ?_⟩
          let w := mwwRmapWordAt witBs u
          change rdU32At cecBs (20 + 8 * nG + 8 * (nPo + u)) =
            rdU32At witBs (slBase + 4 * (rOutOff + (rOut + (w >>> 1).toNat))) ^^^ (w &&& 1)
          rw [show 20 + 8 * nG + 8 * (nPo + u) = 20 + 8 * nG + 8 * nPo + 8 * u by omega,
            show slBase + 4 * (rOutOff + (rOut + (w >>> 1).toNat)) =
              slBase + 4 * rOutOff + 4 * (rOut + (w >>> 1).toNat) by omega]
          exact hEq⟩⟩⟩) hQ

/-! ## 5. Top-Level `check_mod_word_miter` WP Proof -/

@[expose] def checkModWordMiterSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pkg, pkgLenV, cec, cecLenV, wit, witLenV, ()) m Q _ =>
    ∃ (pkgBs cecBs witBs : List UInt8) (R : Mem 64 → Prop),
      pkgLenV = BitVec.ofNat 64 pkgBs.length ∧
      cecLenV = BitVec.ofNat 64 cecBs.length ∧
      witLenV = BitVec.ofNat 64 witBs.length ∧
      pkgBs.length < 2 ^ 64 ∧ cecBs.length < 2 ^ 64 ∧ witBs.length < 2 ^ 64 ∧
      (Eq (pkgBs.At pkg) ⋆ Eq (cecBs.At cec) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧ ModWordMiterRawOk pkgBs cecBs witBs)) →
        Q (rc, ()) m)

theorem checkModWordMiter_wp (Γ : Env)
    (hCecWfFn : ∀ xs m Q X, mwCheckCecWfSpec xs m Q X →
      Γ "mw_check_cec_wf" [i64] [i64] xs m Q X)
    (hPkgTabFn : ∀ xs m Q X, mwCheckPkgTableSpec xs m Q X →
      Γ "mw_check_pkg_table" [i64, i64, i64] [i64] xs m Q X)
    (hFrameFn : ∀ xs m Q X, mwCheckFrameSpec xs m Q X →
      Γ "mw_check_frame" [i64, i64, i64, i64] [i64] xs m Q X)
    (hRootIoFn : ∀ xs m Q X, mwCheckRootIoSpec xs m Q X →
      Γ "mw_check_root_io" [i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkModWordMiterSpec xs m Q X → Func.wp Γ checkModWordMiterBody xs m Q X := by
  rintro ⟨pkg, pkgLenV, cec, cecLenV, wit, witLenV, ⟨⟩⟩ m Q X
    ⟨pkgBs, cecBs, witBs, R, hpL, hcL, hwL, hpLt64, hcLt64, hwLt64, hm, hQ⟩
  subst hpL hcL hwL
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (cecBs.At cec) ⋆ Eq (witBs.At wit) ⋆ R)) m := by fperm hm
  have hmC : (Eq (cecBs.At cec) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ R)) m := by fperm hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (cecBs.At cec) ⋆ R)) m := by fperm hm
  have hmPW : (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ (Eq (cecBs.At cec) ⋆ R)) m := by fperm hm
  have hP64 : pkgBs.length ≤ 2 ^ 64 := Nat.le_of_lt hpLt64
  have hC64 : cecBs.length ≤ 2 ^ 64 := Nat.le_of_lt hcLt64
  have hW64 : witBs.length ≤ 2 ^ 64 := Nat.le_of_lt hwLt64
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  dsimp only [Func.wp, checkModWordMiterBody]
  frecipe split_ret0_l
  have hP12 : 12 ≤ pkgBs.length := by
    rw [Nat.mod_eq_of_lt hpLt64, show (12 : BitVec 64).toNat = 12 from rfl] at hc; omega
  clear hc; frecipe split_ret0_l
  have hC20 : 20 ≤ cecBs.length := by
    rw [Nat.mod_eq_of_lt hcLt64, show (20 : BitVec 64).toNat = 20 from rfl] at hc; omega
  clear hc; frecipe split_ret0_l
  have hW40 : 40 ≤ witBs.length := by
    rw [Nat.mod_eq_of_lt hwLt64, show (40 : BitVec 64).toNat = 40 from rfl] at hc; omega
  clear hc
  refine wp_load_u32_zero (by omega) hP64 hmP ?_
  frecipe split_ret0; have hPMagEq : rdU32At pkgBs 0 = w2agMagicRaw := UInt32.toBitVec_inj.mp hc
  clear hc; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 4) rfl (by omega) hP64 hmP ?_
  frecipe split_ret0; have hPVerEq : rdU32At pkgBs 4 = w2agVersionRaw := UInt32.toBitVec_inj.mp hc
  clear hc
  refine wp_load_u32_zero (by omega) hC64 hmC ?_
  frecipe split_ret0; have hCMagEq : rdU32At cecBs 0 = cec2Magic := UInt32.toBitVec_inj.mp hc
  clear hc; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 4) rfl (by omega) hC64 hmC ?_
  frecipe split_ret0; have hCVerEq : rdU32At cecBs 4 = cec2Version := UInt32.toBitVec_inj.mp hc
  clear hc
  refine wp_load_u32_zero (by omega) hW64 hmW ?_
  frecipe split_ret0; have hWMagEq : rdU32At witBs 0 = mww1Magic := UInt32.toBitVec_inj.mp hc
  clear hc; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 8) rfl (by omega) hC64 hmC ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 12) rfl (by omega) hC64 hmC ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 16) rfl (by omega) hC64 hmC ?_
  let nPi := (rdU32At cecBs 8).toNat; let nG := (rdU32At cecBs 12).toNat
  let nO := (rdU32At cecBs 16).toNat
  have hnPiLt := (rdU32At cecBs 8).toNat_lt; have hnGLt := (rdU32At cecBs 12).toNat_lt
  have hnOLt := (rdU32At cecBs 16).toNat_lt
  frecipe split_ret0
  have hCTot : nPi + 1 + nG < cecMaxNodes := by
    simp only [UInt32.toNat_toBitVec] at hc
    rw [show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : nPi + 1 + nG < 2 ^ 64)] at hc
    exact hc
  clear hc; frecipe split_ret0; have hCOPos : 1 ≤ nO := u32_ge1_of_mod hc; clear hc
  frecipe split_ret0; have hCOBd : nO ≤ cecMaxOut := u32_le_lit_of_mod (by decide) hc; clear hc
  frecipe split_ret0
  have hCLen : cecBs.length = 20 + 8 * nG + 8 * nO := by
    rw [extuw_toBitVec, extuw_toBitVec, bv64_shl3 (by omega), bv64_shl3 (by omega),
      bv64_lit_add_ofNat 20 (8 * nG) (by omega), bv64_ofNat_add (by omega)] at hc
    exact (bv64_ofNat_eq_iff hcLt64 (by omega)).mp hc
  clear hc
  have hCecWf : CecBufWf cecBs := ⟨hC20, hC64, hCMagEq, hCVerEq, hCTot, hCOPos, hCOBd, hCLen⟩
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 8) rfl (by omega) hP64 hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 4) rfl (by omega) hW64 hmW ?_
  let nFns := (rdU32At witBs 4).toNat
  frecipe split_ret0
  have hNFnsEq : (rdU32At pkgBs 8).toNat = nFns := u32_toNat_eq_of_setWidth64 hc
  clear hc; frecipe split_ret0; have hFnsPos : 1 ≤ nFns := u32_ge1_of_mod hc; clear hc
  frecipe split_ret0; have hFnsBd : nFns < 0x1000000 := u32_lt_lit_of_mod (by decide) hc; clear hc
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 8) rfl (by omega) hW64 hmW ?_
  let nFr := (rdU32At witBs 8).toNat
  frecipe split_ret0; have hFrPos : 1 ≤ nFr := u32_ge1_of_mod hc; clear hc
  frecipe split_ret0; have hFrBd : nFr < 0x1000000 := u32_lt_lit_of_mod (by decide) hc; clear hc
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 12) rfl (by omega) hW64 hmW ?_
  let nSl := (rdU32At witBs 12).toNat
  frecipe split_ret0; have hSlBd : nSl < 0x10000000 := u32_lt_lit_of_mod (by decide) hc; clear hc
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 16) rfl (by omega) hW64 hmW ?_
  let nSL := (rdU32At witBs 16).toNat
  frecipe split_ret0; have hSLBd : nSL < 0x20000000 := u32_lt_lit_of_mod (by decide) hc; clear hc
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 20) rfl (by omega) hW64 hmW ?_
  let nAux := (rdU32At witBs 20).toNat
  frecipe split_ret0; have hAxBd : nAux < 0x20000000 := u32_lt_lit_of_mod (by decide) hc; clear hc
  c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 24) rfl (by omega) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 28) rfl (by omega) hW64 hmW ?_
  let nPo := (rdU32At witBs 24).toNat; let nFl := (rdU32At witBs 28).toNat
  have hnPoLt := (rdU32At witBs 24).toNat_lt; have hnFlLt := (rdU32At witBs 28).toNat_lt
  frecipe split_ret0
  have hOutSum : nPo + nFl = nO := by
    rw [extuw_toBitVec, extuw_toBitVec, extuw_toBitVec, bv64_ofNat_add (by omega)] at hc
    exact (bv64_ofNat_eq_iff (by omega) (by omega)).mp hc
  clear hc; frecipe split_ret0
  have hWLen : witBs.length = mwwTotalBytes nFns nFr nSl nSL nAux nPo nFl := by
    have hMaxO : cecMaxOut = 1048576 := rfl
    rw [extuw_toBitVec, extuw_toBitVec, extuw_toBitVec, extuw_toBitVec, extuw_toBitVec,
      extuw_toBitVec, extuw_toBitVec, bv64_ofNat_add (by omega : nFns + nFr < 2 ^ 64),
      bv64_shl3 (by omega), bv64_lit_add_ofNat 40 (8 * (nFns + nFr)) (by omega),
      bv64_mul_lit nSl 12 (by omega) (by omega) (by decide), show nSl * 12 = 12 * nSl by omega,
      bv64_ofNat_add (by omega : 40 + 8 * (nFns + nFr) + 12 * nSl < 2 ^ 64),
      bv64_ofNat_add (by omega : nSL + nAux < 2 ^ 64),
      bv64_ofNat_add (by omega : nPo + nFl < 2 ^ 64),
      bv64_ofNat_add (by omega : nSL + nAux + (nPo + nFl) < 2 ^ 64),
      bv64_shl2 (by omega),
      bv64_ofNat_add (by omega :
        40 + 8 * (nFns + nFr) + 12 * nSl + 4 * (nSL + nAux + (nPo + nFl)) < 2 ^ 64)] at hc
    have hEq := (bv64_ofNat_eq_iff hwLt64 (by omega)).mp hc
    simp only [mwwTotalBytes, mwwRmapOff, mwwPoIdxOff, mwwAuxOff, mwwSlotLitsOff,
      mwwSlotMetaOff, mwwFrameMetaOff]; omega
  clear hc
  have hMww : MwwBufWf pkgBs cecBs witBs :=
    ⟨hP12, hP64, hPMagEq, hPVerEq, hW40, hW64, hWMagEq, hNFnsEq, hFnsPos, hFnsBd,
      hFrPos, hFrBd, hSlBd, hSLBd, hAxBd, hOutSum, hWLen⟩
  refine stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hCecWfFn _ m _ X ⟨
    cecBs, _, hCecWf, hmC, fun rc h => ⟨rfl, h⟩⟩) fun hCecTopo => ?_
  refine stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hPkgTabFn _ m _ X ⟨
    pkgBs, cecBs, witBs, _, hMww, hpLt64, rfl, hmPW, fun rc h => ⟨rfl, h⟩⟩) fun hPkgTab => ?_
  let invFr (lim : Nat) : Prop := ∀ fr' < lim, FramePost pkgBs cecBs witBs fr'
  refine wp_loop_break_group (fun () mEnd => m = mEnd ∧ invFr nFr)
    (fun rem (frV, ()) mL =>
      ∃ fr : Nat, fr < nFr ∧ rem = nFr - fr ∧ frV = BitVec.ofNat 64 fr ∧ m = mL ∧ invFr fr)
    (fun _ () mEnd ⟨hmEnd, hAllFr⟩ => by
      rcases hmEnd with rfl; dsimp only [Blocks.get_here]
      exact stepCall_tail (P := ModWordMiterRawOk pkgBs cecBs witBs) (by
        dsimp only [vals, Arg.val]
        exact hRootIoFn _ m _ X ⟨pkgBs, cecBs, witBs, R, hCecWf, hMww, hPkgTab, hAllFr, hm,
          fun rc h => ⟨rfl, h.imp_right fun ⟨rfl, hRootIo⟩ =>
            ⟨rfl, hCecWf, hCecTopo, hMww, hPkgTab,
              (fun g hA hSz hNd fr hfr => hAllFr fr hfr g hA hSz hNd), hRootIo⟩⟩⟩) hQ)
    ?_ (fun _ L _ hL => hL nFr (0, ()) m ⟨0, hFrPos, by omega, rfl, rfl, fun _ h => nomatch h⟩)
  rintro B L rem ⟨frV, ⟨⟩⟩ mL hB hL ⟨fr, hfrLt, hrem, rfl, rfl, hPrevFr⟩
  subst hrem; dsimp only [Blocks.get_here]
  refine stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hFrameFn _ m _ X ⟨
    pkgBs, cecBs, witBs, fr, R, hCecWf, hMww, hPkgTab, hfrLt, hPrevFr, rfl, hm,
    fun rc h => ⟨rfl, h⟩⟩) fun hFrOk => ?_
  exact wp_loop_inc_bv (P := invFr) (extuw_toBitVec _) hfrLt (by omega) hL hB
    (forall_lt_succ hPrevFr hFrOk)

/-! ## 6. Unified `wordAigAllEnv`, `ModuleOk`, & Arch-Free `wordAigAllUnit` -/

/-- Unified specification environment covering all 24 functions of `wordAigAllMod`
(9 shared core `wa_check_*` + 15 modular `mw_check_*` / `check_mod_word_miter`). -/
@[expose] def wordAigAllEnv : Env :=
  fun name ps rs =>
    match name, ps, rs with
    | "wa_check_and", [.bits 64, .bits 32, .bits 32, .bits 32], [.bits 64] => waCheckAndSpec
    | "wa_check_xor", [.bits 64, .bits 32, .bits 32, .bits 32, .bits 32, .bits 32], [.bits 64] =>
        waCheckXorSpec
    | "wa_check_ite", [.bits 64, .bits 32, .bits 32, .bits 32, .bits 32, .bits 64], [.bits 64] =>
        waCheckIteSpec
    | "wa_check_fa", [.bits 64, .bits 32, .bits 32, .bits 32, .bits 32, .bits 64], [.bits 64] =>
        waCheckFaSpec
    | "wa_check_addsub", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        waCheckAddSubSpec
    | "wa_check_cmp", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        waCheckCmpSpec
    | "wa_check_eq", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        waCheckEqSpec
    | "wa_check_shift", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        waCheckShiftSpec
    | "wa_check_mul", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        waCheckMulSpec
    | "mw_check_cec_wf", [.bits 64], [.bits 64] => mwCheckCecWfSpec
    | "mw_check_fn_span", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mwCheckFnSpanSpec
    | "mw_check_pkg_table", [.bits 64, .bits 64, .bits 64], [.bits 64] => mwCheckPkgTableSpec
    | "mw_check_wire_lo",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        mwCheckWireSpec
    | "mw_check_wire_hi",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        mwCheckWireHiSpec
    | "mw_check_gate_lo",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        mwCheckGateSpec 2 7
    | "mw_check_gate_hi",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        mwCheckGateSpec 8 19
    | "mw_check_eq_lits", [.bits 64, .bits 64, .bits 64], [.bits 64] => mwCheckEqLitsSpec
    | "mw_check_call_op",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        mwCheckCallOpSpec
    | "mw_check_frame", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mwCheckFrameSpec
    | "mw_check_root_in", [.bits 64, .bits 64, .bits 64], [.bits 64] => mwCheckRootInSpec
    | "mw_check_root_po",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        mwCheckRootPoSpec
    | "mw_check_root_rmap",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        mwCheckRootRmapSpec
    | "mw_check_root_io", [.bits 64, .bits 64, .bits 64], [.bits 64] => mwCheckRootIoSpec
    | "check_mod_word_miter",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        checkModWordMiterSpec
    | _, _, _ => fun _ _ _ _ => False

public theorem wordAigAllMod_acyclic : wordAigAllMod.checkAcyclic = true := by t_kernel_rfl

public theorem waCheckAnd_wf : Fn.Wf waCheckAndFn := by t_wf_reify
public theorem waCheckXor_wf : Fn.Wf waCheckXorFn := by t_wf_reify
public theorem waCheckIte_wf : Fn.Wf waCheckIteFn := by t_wf_reify
public theorem waCheckFa_wf : Fn.Wf waCheckFaFn := by t_wf_reify
public theorem waCheckAddSub_wf : Fn.Wf waCheckAddSubFn := by t_wf_reify
public theorem waCheckCmp_wf : Fn.Wf waCheckCmpFn := by t_wf_reify
public theorem waCheckEq_wf : Fn.Wf waCheckEqFn := by t_wf_reify
public theorem waCheckShift_wf : Fn.Wf waCheckShiftFn := by t_wf_reify
public theorem waCheckMul_wf : Fn.Wf waCheckMulFn := by t_wf_reify
public theorem mwCheckCecWf_wf : Fn.Wf mwCheckCecWfFn := by t_wf_reify
public theorem mwCheckFnSpan_wf : Fn.Wf mwCheckFnSpanFn := by t_wf_reify
public theorem mwCheckPkgTable_wf : Fn.Wf mwCheckPkgTableFn := by t_wf_reify
public theorem mwCheckWireLo_wf : Fn.Wf mwCheckWireLoFn := by t_wf_reify
public theorem mwCheckWireHi_wf : Fn.Wf mwCheckWireHiFn := by t_wf_reify
public theorem mwCheckGateLo_wf : Fn.Wf mwCheckGateLoFn := by t_wf_reify
public theorem mwCheckGateHi_wf : Fn.Wf mwCheckGateHiFn := by t_wf_reify
public theorem mwCheckEqLits_wf : Fn.Wf mwCheckEqLitsFn := by t_wf_reify
public theorem mwCheckCallOp_wf : Fn.Wf mwCheckCallOpFn := by t_wf_reify
public theorem mwCheckFrame_wf : Fn.Wf mwCheckFrameFn := by t_wf_reify
public theorem mwCheckRootIn_wf : Fn.Wf mwCheckRootInFn := by t_wf_reify
public theorem mwCheckRootPo_wf : Fn.Wf mwCheckRootPoFn := by t_wf_reify
public theorem mwCheckRootRmap_wf : Fn.Wf mwCheckRootRmapFn := by t_wf_reify
public theorem mwCheckRootIo_wf : Fn.Wf mwCheckRootIoFn := by t_wf_reify
public theorem checkModWordMiter_wf : Fn.Wf checkModWordMiterFn := by t_wf_reify

public theorem wordAigAllMod_fn_wf : ∀ fn ∈ wordAigAllMod.fns, fn.Wf := by
  intro fn hfn
  simp only [wordAigAllMod, wordAigAllFns, List.mem_append] at hfn
  rcases hfn with hOld | hNew
  · simp only [wordAigFns, List.mem_cons, List.not_mem_nil, or_false] at hOld
    rcases hOld with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact waCheckAnd_wf
    · exact waCheckXor_wf
    · exact waCheckIte_wf
    · exact waCheckFa_wf
    · exact waCheckAddSub_wf
    · exact waCheckCmp_wf
    · exact waCheckEq_wf
    · exact waCheckShift_wf
    · exact waCheckMul_wf
  · simp only [modWordFns, List.mem_cons, List.not_mem_nil, or_false] at hNew
    rcases hNew with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact mwCheckCecWf_wf
    · exact mwCheckFnSpan_wf
    · exact mwCheckPkgTable_wf
    · exact mwCheckWireLo_wf
    · exact mwCheckWireHi_wf
    · exact mwCheckGateLo_wf
    · exact mwCheckGateHi_wf
    · exact mwCheckEqLits_wf
    · exact mwCheckCallOp_wf
    · exact mwCheckFrame_wf
    · exact mwCheckRootIn_wf
    · exact mwCheckRootPo_wf
    · exact mwCheckRootRmap_wf
    · exact mwCheckRootIo_wf
    · exact checkModWordMiter_wf

public theorem wordAigAllMod_ok : ModuleOk wordAigAllEnv wordAigAllMod :=
  Module.moduleOk_of_checkAcyclic wordAigAllMod_acyclic wordAigAllMod_fn_wf
    (fun _ h xs m Q X hc => by
      simp only [wordAigAllMod, wordAigAllFns, List.mem_append] at h
      rcases h with hOld | hNew
      · simp only [wordAigFns, List.mem_cons, List.not_mem_nil, or_false] at hOld
        rcases hOld with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact waCheckAnd_wp wordAigAllEnv xs m Q X hc
        · exact waCheckXor_wp wordAigAllEnv (fun _ _ _ _ h => h) xs m Q X hc
        · exact waCheckIte_wp wordAigAllEnv (fun _ _ _ _ h => h) xs m Q X hc
        · exact waCheckFa_wp wordAigAllEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
        · exact waCheckAddSub_wp wordAigAllEnv (fun _ _ _ _ h => h) xs m Q X hc
        · exact waCheckCmp_wp wordAigAllEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
        · exact waCheckEq_wp wordAigAllEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
        · exact waCheckShift_wp wordAigAllEnv (fun _ _ _ _ h => h) xs m Q X hc
        · exact waCheckMul_wp wordAigAllEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · simp only [modWordFns, List.mem_cons, List.not_mem_nil, or_false] at hNew
        rcases hNew with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl
        · exact mwCheckCecWf_wp wordAigAllEnv xs m Q X hc
        · exact mwCheckFnSpan_wp wordAigAllEnv xs m Q X hc
        · exact mwCheckPkgTable_wp wordAigAllEnv (fun _ _ _ _ h => h) xs m Q X hc
        · exact mwCheckWireLo_wp wordAigAllEnv xs m Q X hc
        · exact mwCheckWireHi_wp wordAigAllEnv xs m Q X hc
        · exact mwCheckGateLo_wp wordAigAllEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
        · exact mwCheckGateHi_wp wordAigAllEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
        · exact mwCheckEqLits_wp wordAigAllEnv xs m Q X hc
        · exact mwCheckCallOp_wp wordAigAllEnv (fun _ _ _ _ h => h) xs m Q X hc
        · exact mwCheckFrame_wp wordAigAllEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
        · exact mwCheckRootIn_wp wordAigAllEnv xs m Q X hc
        · exact mwCheckRootPo_wp wordAigAllEnv xs m Q X hc
        · exact mwCheckRootRmap_wp wordAigAllEnv xs m Q X hc
        · exact mwCheckRootIo_wp wordAigAllEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h) xs m Q X hc
        · exact checkModWordMiter_wp wordAigAllEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc)

/-- Arch-free verified `QbeUnit` serving `check_mod_word_miter` (`W2AG/CEC2/MWW1`) inside ONE
single verified x86-64 image. -/
@[expose] def wordAigAllUnit : QbeUnit :=
  ⟨wordAigAllMod, wordAigAllEnv, wordAigAllMod_ok⟩

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
