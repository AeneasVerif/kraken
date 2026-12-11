/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModProofsGates
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas

/-!
# Top-Level `check_mod_word_miter` WP Proof, `ModuleOk`, & `wordAigAllUnit`
(`Quartz.Backend.WordAigNative.ModProofs`)

Proves the separation-logic WP specifications for the remaining 8 functions of `modWordFns`
(`mw_check_eq_lits`, `mw_check_call_op`, `mw_check_frame`, `mw_check_root_in`, `mw_check_root_po`,
`mw_check_root_rmap`, `mw_check_root_io`, `check_mod_word_miter`), proves `wordAigAllMod_acyclic`,
`Fn.Wf` for all `36` functions of `wordAigAllMod`, `wordAigAllMod_ok`, and packages the unified
arch-free verified `QbeUnit` **`wordAigAllUnit`** serving BOTH `check_word_aig` AND
`check_mod_word_miter` inside ONE single x86-64 image (`<= std3`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.ShardCoverNative

public section

/-! ## 1. Frame-Slot Bounds & Bit-Packing Helpers -/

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

/-- Any `Aig` with `g.A = nPi` and `g.nodes = #[]` exists trivially, or we can extract pure
`witBs`/`pkgBs` slot-bounds from `FrameOpsWitOk` on ANY `g`! -/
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

/-- Extend a `W2agOpsSpan` prefix by one step at the end. -/
private theorem w2agOpsSpan_snoc {pkgBs : List UInt8} :
    ∀ {k op0 opCur opNext : Nat},
      W2agOpsSpan pkgBs k op0 opCur →
      opCur + 12 ≤ pkgBs.length →
      (rdU32At pkgBs opCur).toNat ≤ 20 →
      ((rdU32At pkgBs opCur).toNat = 0 →
        (rdU32At pkgBs (opCur + 8)).toNat = ((rdU32At pkgBs (opCur + 4)).toNat + 31) / 32 ∧
        (rdU32At pkgBs (opCur + 4)).toNat ≤ waMaxWidth) →
      opCur + w2agOpBytes (rdU32At pkgBs opCur).toNat (rdU32At pkgBs (opCur + 4)).toNat ≤
        pkgBs.length →
      opNext = opCur + w2agOpBytes (rdU32At pkgBs opCur).toNat (rdU32At pkgBs (opCur + 4)).toNat →
      W2agOpsSpan pkgBs (k + 1) op0 opNext
  | 0, op0, opCur, opNext, hSp, h12, hTag, hW, hLe, hEq => by
      simp only [W2agOpsSpan] at hSp; subst hSp
      exact ⟨h12, hTag, hW, hLe, hEq.symm⟩
  | k + 1, op0, opCur, opNext, ⟨h1, h2, h3, h4, hTail⟩, h12, hTag, hW, hLe, hEq =>
      ⟨h1, h2, h3, h4, w2agOpsSpan_snoc hTail h12 hTag hW hLe hEq⟩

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
  dsimp only [Func.wp, mwCheckEqLitsBody]; wa_step_straight
  refine wp_jnz_eq_split (fun hN0 => ?_) (fun hNNe => ?_)
  · have hn0 : n = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hN0
    t_wp_unfold; exact hQ 1#64 (Or.inr ⟨rfl, fun j hj => by omega⟩)
  · have hnPos : 0 < n := by have : n ≠ 0 := fun h => hNNe (by rw [h]; rfl); omega
    refine wp_loop_break_group
      (fun () mEnd => m = mEnd ∧ ∀ j < n,
        rdU32At witBs (offA + 4 * j) = rdU32At witBs (offB + 4 * j))
      (fun rem (jv, ()) mL =>
        ∃ j : Nat, j < n ∧ rem = n - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
        ∀ k < j, rdU32At witBs (offA + 4 * k) = rdU32At witBs (offB + 4 * k))
      (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
        rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
        exact hQ 1#64 (Or.inr ⟨rfl, hAll⟩))
      ?_
      (fun _ L _ hL => by
        t_wp_unfold; exact hL n (0, ()) m ⟨0, hnPos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
    rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
    dsimp only [Blocks.get_here]; wa_step_straight
    rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
      bv64_add_ofNat wit (by omega : offA + 4 * j < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := offA + 4 * j) (by omega) hW64 hm, ?_⟩
    rw [bv64_add_ofNat wit (by omega : offB + 4 * j < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := offB + 4 * j) (by omega) hW64 hm, ?_⟩
    refine wp_jnz_split (fun hEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hBitEq : rdU32At witBs (offA + 4 * j) = rdU32At witBs (offB + 4 * j) :=
      UInt32.toBitVec_inj.mp (beq_iff_eq.mp hEq)
    wa_step_straight
    rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
    refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
    · exact hL (n - (j + 1)) _ m (by omega)
        ⟨j + 1, of_decide_eq_true hMore, rfl, rfl, rfl, fun k hk => by
          by_cases hkj : k < j
          · exact hPrev k hkj
          · have hkj' : k = j := by omega
            subst hkj'; exact hBitEq⟩
    · have hjEnd : j + 1 = n := by have := of_decide_eq_false hDone; omega
      exact hB () m ⟨rfl, fun k hk => by
        by_cases hkj : k < j
        · exact hPrev k hkj
        · have hkj' : k = j := by omega
          subst hkj'; exact hBitEq⟩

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
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ R)) m := sep_ac hm
  have hLay := mww_layout_bounds hMww
  have hMww0 := hMww
  rcases hMww0 with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, _, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let frMeta := mwwFrameMetaOff nFns
  let metaBase := mwwSlotMetaOff nFns nFr
  let slBase := mwwSlotLitsOff nFns nFr nSl
  let gSlot := slotBase + 1 + s
  let outOff := mwwSlotLitOff witBs nFns nFr gSlot
  let outW := mwwSlotWidth witBs nFns nFr gSlot
  let chFr := mwwSlotAux witBs nFns nFr gSlot
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hFrMetaEq : 40 + 8 * nFns = frMeta := rfl
  have hMetaEq : frMeta + 8 * nFr = metaBase := by
    dsimp only [frMeta, metaBase, mwwFrameMetaOff]; rw [hLay.2.1]; omega
  have hSlEq : metaBase + 12 * nSl = slBase := by
    dsimp only [metaBase, slBase]; rw [hLay.2.1, hLay.2.2.1]
  have hSlBaseLt : slBase + 4 * nSL ≤ witBs.length := by
    dsimp only [slBase]; rw [hLay.2.2.1]; omega
  have hOutFit' : outOff + outW ≤ nSL := hOutFit
  have hGSlotEq : slotBase + (1 + s) = gSlot := by omega
  have houtOffLt : outOff < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot)).toNat_lt
  have houtWLt : outW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot + 4)).toNat_lt
  have hchFrLt : chFr < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat_lt
  dsimp only [Func.wp, mwCheckCallOpBody]; wa_step_straight
  rw [bv64_unpack_fnIdx (by omega) (by omega), bv64_unpack_fr (by omega) (by omega)]
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  rw [bv64_8mul_toNat (by omega : nFns < 2 ^ 64),
    bv64_lit_add wit 40 (8 * nFns) (by omega), hFrMetaEq,
    bv64_8mul_toNat (by omega : nFr < 2 ^ 64),
    bv64_add_ofNat wit (by omega : frMeta + 8 * nFr < 2 ^ 64), hMetaEq,
    bv64_mul_lit nSl 12 (by omega) (by omega) (by decide), show nSl * 12 = 12 * nSl by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * nSl < 2 ^ 64), hSlEq,
    bv64_lit_add_ofNat 1 s (by omega), bv64_ofNat_add (by omega : slotBase + (1 + s) < 2 ^ 64),
    hGSlotEq, bv64_mul_lit gSlot 12 (by omega) (by omega) (by decide),
    show gSlot * 12 = 12 * gSlot by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * gSlot < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (metaBase + 12 * gSlot) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot + 4) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (metaBase + 12 * gSlot) 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot + 8) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit pkg opOff 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 4) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 8) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 12 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 12) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 16 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 16) (by omega) hP64 hmP, ?_⟩
  simp only [extuw_toBitVec]
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat
  let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let p2 := (rdU32At pkgBs (opOff + 12)).toNat
  let p3 := (rdU32At pkgBs (opOff + 16)).toNat
  have hp0Lt : p0 < 2 ^ 32 := (rdU32At pkgBs (opOff + 4)).toNat_lt
  have hp1Lt : p1 < 2 ^ 32 := (rdU32At pkgBs (opOff + 8)).toNat_lt
  have hp2Lt : p2 < 2 ^ 32 := (rdU32At pkgBs (opOff + 12)).toNat_lt
  have hp3Lt : p3 < 2 ^ 32 := (rdU32At pkgBs (opOff + 16)).toNat_lt
  have hchFrEq : (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat = chFr := rfl
  have houtOffEq : (rdU32At witBs (metaBase + 12 * gSlot)).toNat = outOff := rfl
  rw [bv64_ult_ofNat (by omega) (by omega)]
  refine wp_jnz_split (fun hCalOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hCalLt : p0 < fnIdx := of_decide_eq_true hCalOk
  wa_step_straight; rw [hchFrEq, bv64_ult_ofNat (by omega) (by omega)]
  refine wp_jnz_split (fun hChOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hChLt : chFr < fr := of_decide_eq_true hChOk
  wa_step_straight
  rw [bv64_8mul_toNat (by omega : chFr < 2 ^ 64),
    bv64_add_ofNat wit (by omega : frMeta + 8 * chFr < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := frMeta + 8 * chFr) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  have hchFnLt : (rdU32At witBs (mwwFrameMetaOff nFns + 8 * chFr)).toNat < 2 ^ 32 :=
    (rdU32At witBs (mwwFrameMetaOff nFns + 8 * chFr)).toNat_lt
  refine wp_jnz_eq_split (fun hChFnOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hChFnEq : (rdU32At witBs (mwwFrameMetaOff nFns + 8 * chFr)).toNat = p0 :=
    (bv64_ofNat_eq_iff (by omega) (by omega)).mp hChFnOk
  have hChBds := framePost_slot_bounds (hPrevFr chFr hChLt)
  dsimp only [mwwFrameMetaOff, mwwFnMetaOff] at hChBds
  rw [show (rdU32At witBs (40 + 8 * (rdU32At witBs 4).toNat + 8 * chFr)).toNat =
    p0 from hChFnEq] at hChBds
  rcases hChBds with ⟨_, hCSlFit, hCInWS, hCInFit, hCSlots⟩
  have hCalTab := hPkgTab.2.2 p0 (by omega)
  dsimp only [mwwFnMetaOff] at hCalTab
  wa_step_straight; rw [bv64_add_lit wit (frMeta + 8 * chFr) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := frMeta + 8 * chFr + 4) (by omega) hW64 hmW, ?_⟩
  rw [bv64_8mul_toNat (by omega : p0 < 2 ^ 64),
    bv64_lit_add wit 40 (8 * p0) (by omega)]
  refine ⟨_, loadVal_u32_At (off := 40 + 8 * p0) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let cBase := (rdU32At witBs (frMeta + 8 * chFr + 4)).toNat
  let cFnOff := (rdU32At witBs (40 + 8 * p0)).toNat
  have hcBaseLt : cBase < 2 ^ 32 := (rdU32At witBs (frMeta + 8 * chFr + 4)).toNat_lt
  have hcFnOffLt : cFnOff < 2 ^ 32 := (rdU32At witBs (40 + 8 * p0)).toNat_lt
  have hCSlFit' : cBase + 1 + (rdU32At pkgBs (cFnOff + 12)).toNat ≤ nSl := hCSlFit
  have hCInFit' : mwwSlotLitOff witBs nFns nFr cBase + (rdU32At pkgBs cFnOff).toNat ≤ nSL := hCInFit
  have hCSlots' : ∀ u < 1 + (rdU32At pkgBs (cFnOff + 12)).toNat,
      mwwSlotLitOff witBs nFns nFr (cBase + u) + mwwSlotWidth witBs nFns nFr (cBase + u) ≤ nSL :=
        hCSlots
  have hcFnOff16 : cFnOff + 16 ≤ pkgBs.length := by
    have := hCalTab.1; have := hCalTab.2.1; omega
  refine ⟨_, loadVal_u32_At (off := cFnOff) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg cFnOff 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := cFnOff + 4) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg cFnOff 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := cFnOff + 8) (by omega) hP64 hmP, ?_⟩
  simp only [extuw_toBitVec]
  let cInW := (rdU32At pkgBs cFnOff).toNat
  let cOutW := (rdU32At pkgBs (cFnOff + 4)).toNat
  let cOutS := (rdU32At pkgBs (cFnOff + 8)).toNat
  have hcInWLt : cInW < 2 ^ 32 := (rdU32At pkgBs cFnOff).toNat_lt
  have hcOutWLt : cOutW < 2 ^ 32 := (rdU32At pkgBs (cFnOff + 4)).toNat_lt
  have hcOutSLt : cOutS < 1 + (rdU32At pkgBs (cFnOff + 12)).toNat := hCalTab.2.2.2.2.2.1
  refine wp_jnz_eq_split (fun hInEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hcInEq : cInW = p1 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hInEq
  wa_step_straight
  refine wp_jnz_eq_split (fun hOutEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hcOutEq : cOutW = p2 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hOutEq
  wa_step_straight
  refine wp_jnz_eq_split (fun hSOutEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hOutWEq : outW = p2 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hSOutEq
  wa_step_straight; rw [bv64_ult_ofNat (by omega) (by omega)]
  refine wp_jnz_split (fun hArgLt => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hargLt : p3 < 1 + s := of_decide_eq_true hArgLt
  wa_step_straight
  rw [bv64_ofNat_add (by omega : slotBase + p3 < 2 ^ 64),
    bv64_mul_lit (slotBase + p3) 12 (by omega) (by omega) (by decide),
    show (slotBase + p3) * 12 = 12 * (slotBase + p3) by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + p3) < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p3)) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (metaBase + 12 * (slotBase + p3)) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p3) + 4) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let argOff := mwwSlotLitOff witBs nFns nFr (slotBase + p3)
  let argW := mwwSlotWidth witBs nFns nFr (slotBase + p3)
  have hargFit : argOff + argW ≤ nSL := hPrior p3 hargLt
  have hargWLt : argW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * (slotBase + p3) + 4)).toNat_lt
  refine wp_jnz_eq_split (fun hArgWEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hargW : argW = p1 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hArgWEq
  wa_step_straight
  rw [bv64_mul_lit cBase 12 (by omega) (by omega) (by decide),
    show cBase * 12 = 12 * cBase by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * cBase < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * cBase) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let cInOff := mwwSlotLitOff witBs nFns nFr cBase
  have hcInOffEq : (rdU32At witBs (metaBase + 12 * cBase)).toNat = cInOff := rfl
  have hargOffEq : (rdU32At witBs (metaBase + 12 * (slotBase + p3))).toNat = argOff := rfl
  have hcInFit' : cInOff + p1 ≤ nSL := by rw [← hcInEq]; exact hCInFit'
  rw [hcInOffEq, hargOffEq,
    show (BitVec.ofNat 64 cInOff <<< 2) = BitVec.ofNat 64 (4 * cInOff) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := cInOff) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : slBase + 4 * cInOff < 2 ^ 64),
    show (BitVec.ofNat 64 argOff <<< 2) = BitVec.ofNat 64 (4 * argOff) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := argOff) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : slBase + 4 * argOff < 2 ^ 64)]
  refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
      ∀ j < p1, mwwSlotLit witBs nFns nFr nSl cBase j =
        mwwSlotLit witBs nFns nFr nSl (slotBase + p3) j)))
    (hEqLits (_, _, _, ()) m _ X ⟨witBs, wit, slBase + 4 * cInOff, slBase + 4 * argOff, p1, _,
      hW64, hp1Lt, by omega, by omega, rfl, rfl, rfl, hmW, fun rc h => ⟨rfl, by
        rcases h with rfl | ⟨rfl, heq⟩
        · exact Or.inl rfl
        · right; refine ⟨rfl, fun j hj => ?_⟩
          change rdU32At witBs (slBase + 4 * (cInOff + j)) =
            rdU32At witBs (slBase + 4 * (argOff + j))
          rw [show slBase + 4 * (cInOff + j) = slBase + 4 * cInOff + 4 * j by omega,
            show slBase + 4 * (argOff + j) = slBase + 4 * argOff + 4 * j by omega]
          exact heq j hj⟩⟩)
    fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => ?_
  rcases hm1 with rfl; wa_step_straight
  rcases hrc1 with rfl | ⟨rfl, hInCopy⟩
  · refine wp_jnz_eq_split (fun _ => by t_wp_unfold; exact hRet0) (fun h => absurd rfl h)
  · refine wp_jnz_eq_split (fun h => absurd h (by decide)) (fun _ => ?_)
    wa_step_straight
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
    rw [bv64_ofNat_add (by omega : cBase + cOutS < 2 ^ 64),
      bv64_mul_lit (cBase + cOutS) 12 (by omega) (by omega) (by decide),
      show (cBase + cOutS) * 12 = 12 * (cBase + cOutS) by omega,
      bv64_add_ofNat wit (by omega : metaBase + 12 * (cBase + cOutS) < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (cBase + cOutS)) (by omega) hW64 hmW, ?_⟩
    simp only [extuw_toBitVec]
    let cOutOff := mwwSlotLitOff witBs nFns nFr (cBase + cOutS)
    have hcOutOffEq : (rdU32At witBs (metaBase + 12 * (cBase + cOutS))).toNat = cOutOff := rfl
    rw [hcOutOffEq, houtOffEq,
      show (BitVec.ofNat 64 cOutOff <<< 2) = BitVec.ofNat 64 (4 * cOutOff) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := cOutOff) (s := 2) (by omega),
      bv64_add_ofNat wit (by omega : slBase + 4 * cOutOff < 2 ^ 64),
      show (BitVec.ofNat 64 outOff <<< 2) = BitVec.ofNat 64 (4 * outOff) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := outOff) (s := 2) (by omega),
      bv64_add_ofNat wit (by omega : slBase + 4 * outOff < 2 ^ 64)]
    refine stepCall (fun (rc, ()) m2 => m = m2 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
        ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)))
      (hEqLits (_, _, _, ()) m _ X ⟨witBs, wit, slBase + 4 * outOff, slBase + 4 * cOutOff, p2, _,
        hW64, hp2Lt, by omega, by omega, rfl, rfl, rfl, hmW, fun rc h => ⟨rfl, by
          rcases h with rfl | ⟨rfl, hOutCopy⟩
          · exact Or.inl rfl
          · right; refine ⟨rfl, fun g _ _ _ => ?_⟩
            dsimp only [ModOpWitOk]; rw [hTag20]
            refine ⟨hOutFit, hOutBd, hCalLt, hChLt, hChFnEq, hcInEq, hcOutEq, hOutWEq,
              hargLt, hargW, hInCopy, fun j hj => ?_⟩
            change rdU32At witBs (slBase + 4 * (mwwSlotLitOff witBs nFns nFr (slotBase +
              (1 + s)) + j)) =
              rdU32At witBs (slBase + 4 * (cOutOff + j))
            rw [hGSlotEq, show slBase + 4 * (outOff + j) = slBase + 4 * outOff + 4 * j by omega,
              show slBase + 4 * (cOutOff + j) = slBase + 4 * cOutOff + 4 * j by omega]
            exact hOutCopy j hj⟩⟩)
      fun ⟨rc2, ⟨⟩⟩ m2 ⟨hm2, hrc2⟩ => by rcases hm2 with rfl; t_wp_unfold; exact hQ rc2 hrc2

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
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (cecBs.At cec) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (cecBs.At cec) ⋆ R)) m := sep_ac hm
  have hmPW : (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ (Eq (cecBs.At cec) ⋆ R)) m := sep_ac hm
  have hLay := mww_layout_bounds hMww
  have hMww0 := hMww
  rcases hMww0 with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, _, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let frMeta := mwwFrameMetaOff nFns
  let metaBase := mwwSlotMetaOff nFns nFr
  let slBase := mwwSlotLitsOff nFns nFr nSl
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hFrMetaEq : 40 + 8 * nFns = frMeta := rfl
  have hMetaEq : frMeta + 8 * nFr = metaBase := by
    dsimp only [frMeta, metaBase, mwwFrameMetaOff]; rw [hLay.2.1]; omega
  have hSlEq : metaBase + 12 * nSl = slBase := by
    dsimp only [metaBase, slBase]; rw [hLay.2.1, hLay.2.2.1]
  have hSlBaseLt : slBase + 4 * nSL ≤ witBs.length := by
    dsimp only [slBase]; rw [hLay.2.2.1]; omega
  dsimp only [Func.wp, mwCheckFrameBody]; wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  rw [bv64_8mul_toNat (by omega : nFns < 2 ^ 64),
    bv64_lit_add wit 40 (8 * nFns) (by omega), hFrMetaEq,
    bv64_8mul_toNat (by omega : nFr < 2 ^ 64),
    bv64_add_ofNat wit (by omega : frMeta + 8 * nFr < 2 ^ 64), hMetaEq,
    bv64_mul_lit nSl 12 (by omega) (by omega) (by decide), show nSl * 12 = 12 * nSl by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * nSl < 2 ^ 64), hSlEq,
    bv64_8mul_toNat (by omega : fr < 2 ^ 64),
    bv64_add_ofNat wit (by omega : frMeta + 8 * fr < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := frMeta + 8 * fr) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (frMeta + 8 * fr) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := frMeta + 8 * fr + 4) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let fnIdx := (rdU32At witBs (frMeta + 8 * fr)).toNat
  let slotBase := (rdU32At witBs (frMeta + 8 * fr + 4)).toNat
  have hfnIdxLt32 : fnIdx < 2 ^ 32 := (rdU32At witBs (frMeta + 8 * fr)).toNat_lt
  have hsbLt32 : slotBase < 2 ^ 32 := (rdU32At witBs (frMeta + 8 * fr + 4)).toNat_lt
  rw [bv64_ult_ofNat (by omega) (by omega)]
  refine wp_jnz_split (fun hFnOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hFnLt : fnIdx < nFns := of_decide_eq_true hFnOk
  have hFnTab := hPkgTab.2.2 fnIdx hFnLt
  dsimp only [mwwFnMetaOff] at hFnTab
  wa_step_straight
  rw [bv64_8mul_toNat (by omega : fnIdx < 2 ^ 64), bv64_lit_add wit 40 (8 * fnIdx) (by omega)]
  refine ⟨_, loadVal_u32_At (off := 40 + 8 * fnIdx) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let fOff := (rdU32At witBs (40 + 8 * fnIdx)).toNat
  let fEnd := (rdU32At witBs (40 + 8 * fnIdx + 4)).toNat
  have hfOffLt32 : fOff < 2 ^ 32 := (rdU32At witBs (40 + 8 * fnIdx)).toNat_lt
  have hf16Le : fOff + 16 ≤ pkgBs.length := by have := hFnTab.1; have := hFnTab.2.1; omega
  have hfEndLt32 : fEnd < 2 ^ 32 := (rdU32At witBs (40 + 8 * fnIdx + 4)).toNat_lt
  refine ⟨_, loadVal_u32_At (off := fOff) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg fOff 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := fOff + 4) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg fOff 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := fOff + 8) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg fOff 12 (by omega)]
  refine ⟨_, loadVal_u32_At (off := fOff + 12) (by omega) hP64 hmP, ?_⟩
  simp only [extuw_toBitVec]
  let inW := (rdU32At pkgBs fOff).toNat
  let outW := (rdU32At pkgBs (fOff + 4)).toNat
  let outS := (rdU32At pkgBs (fOff + 8)).toNat
  let nSt := (rdU32At pkgBs (fOff + 12)).toNat
  have hinWLt : inW < 2 ^ 32 := (rdU32At pkgBs fOff).toNat_lt
  have houtWLt : outW < 2 ^ 32 := (rdU32At pkgBs (fOff + 4)).toNat_lt
  have houtSLt : outS < 1 + nSt := hFnTab.2.2.2.2.2.1
  have hnStLt : nSt < 2 ^ 32 := (rdU32At pkgBs (fOff + 12)).toNat_lt
  have hFullSpan : W2agOpsSpan pkgBs nSt (fOff + 16) fEnd := hFnTab.2.2.2.2.2.2
  rw [bv64_ofNat_add_lit slotBase 1 (by omega),
    bv64_ofNat_add (by omega : slotBase + 1 + nSt < 2 ^ 64),
    bv64_ule_ofNat (by omega) (by omega)]
  refine wp_jnz_split (fun hSlFitOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hSlFit : slotBase + 1 + nSt ≤ nSl := of_decide_eq_true hSlFitOk
  wa_step_straight
  rw [bv64_mul_lit slotBase 12 (by omega) (by omega) (by decide),
    show slotBase * 12 = 12 * slotBase by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * slotBase < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * slotBase) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (metaBase + 12 * slotBase) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * slotBase + 4) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let s0Off := mwwSlotLitOff witBs nFns nFr slotBase
  let s0W := mwwSlotWidth witBs nFns nFr slotBase
  have hs0OffLt : s0Off < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * slotBase)).toNat_lt
  have hs0WLt : s0W < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * slotBase + 4)).toNat_lt
  refine wp_jnz_eq_split (fun hInEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hInW : s0W = inW := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hInEq
  wa_step_straight
  have hs0OffEq : (rdU32At witBs (metaBase + 12 * slotBase)).toNat = s0Off := rfl
  rw [hs0OffEq, bv64_ofNat_add (by omega : s0Off + inW < 2 ^ 64),
    bv64_ule_ofNat (by omega) (by omega)]
  refine wp_jnz_split (fun hS0Fit => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hInFit : s0Off + inW ≤ nSL := of_decide_eq_true hS0Fit
  wa_step_straight
  rw [bv64_ofNat_add (by omega : slotBase + outS < 2 ^ 64),
    bv64_mul_lit (slotBase + outS) 12 (by omega) (by omega) (by decide),
    show (slotBase + outS) * 12 = 12 * (slotBase + outS) by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + outS) < 2 ^ 64),
    bv64_add_lit wit (metaBase + 12 * (slotBase + outS)) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + outS) + 4) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  have hosWLt : mwwSlotWidth witBs nFns nFr (slotBase + outS) < 2 ^ 32 :=
    (rdU32At witBs (metaBase + 12 * (slotBase + outS) + 4)).toNat_lt
  refine wp_jnz_eq_split (fun hOsEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hOutWEqF : mwwSlotWidth witBs nFns nFr (slotBase + outS) = outW :=
    (bv64_ofNat_eq_iff (by omega) (by omega)).mp hOsEq
  wa_step_straight
  refine wp_jnz_eq_split (fun hSt0 => ?_) (fun hStNe => ?_)
  · have hnSt0 : nSt = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hSt0
    t_wp_unfold
    refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
    dsimp only [FrameWitOk]
    have hnSt0' : (rdU32At pkgBs ((rdU32At witBs
        (mwwFnMetaOff + 8 * (rdU32At witBs (mwwFrameMetaOff
          (rdU32At witBs 4).toNat + 8 * fr)).toNat)).toNat + 12)).toNat = 0 := hnSt0
    exact ⟨hFnLt, hSlFit, hInW, hInFit, hOutWEqF, by rw [hnSt0']; trivial⟩
  · have hnStPos : 0 < nSt := by
      have : nSt ≠ 0 := fun h => hStNe (by dsimp only [nSt] at h; rw [h]; rfl); omega
    wa_step_straight
    rw [bv64_pack_fnFr (by omega) (by omega), bv64_ofNat_add_lit fOff 16 (by omega)]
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
        rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
        exact hQ 1#64 (Or.inr ⟨rfl, hFPost⟩))
      ?_
      (fun _ L _ hL => by
        t_wp_unfold
        refine hL nSt (0, BitVec.ofNat 64 (fOff + 16), ()) m
          ⟨0, fOff + 16, hnStPos, by omega, rfl, rfl, rfl, rfl, fun u hu => ?_,
            fun _ _ _ _ => trivial⟩
        have hu0 : u = 0 := by omega
        subst hu0
        change mwwSlotLitOff witBs nFns nFr slotBase + s0W ≤ nSL
        rw [hInW]; exact hInFit)
    rintro B L rem ⟨sV, opV, ⟨⟩⟩ mL hB hL ⟨s, opOff, hsLt, hrem, rfl, rfl, rfl, hSpanPref, hPrior,
      hOpsPrev⟩
    dsimp only [Blocks.get_here]; wa_step_straight
    have hSpanRem : W2agOpsSpan pkgBs ((nSt - 1 - s) + 1) opOff fEnd :=
      w2agOpsSpan_drop_prefix s ((nSt - 1 - s) + 1) (fOff + 16) opOff fEnd
        (by rw [show s + ((nSt - 1 - s) + 1) = nSt by omega]; exact hFullSpan) hSpanPref
    have hOp12 : opOff + 12 ≤ pkgBs.length := hSpanRem.1
    have hTagLe20 : (rdU32At pkgBs opOff).toNat ≤ 20 := hSpanRem.2.1
    have hOpStepLe : opOff + w2agOpBytes (rdU32At pkgBs opOff).toNat (rdU32At pkgBs
      (opOff + 4)).toNat ≤
        pkgBs.length := hSpanRem.2.2.2.1
    have hOpStepLt64 : opOff + w2agOpBytes (rdU32At pkgBs opOff).toNat (rdU32At pkgBs
      (opOff + 4)).toNat <
        2 ^ 64 := by
      have : pkgBs.length < 2 ^ 32 := by
        have hEndL := hPkgTab.2.1
        have hlt := (rdU32At witBs (mwwFnMetaOff + 8 * ((rdU32At witBs 4).toNat - 1) + 4)).toNat_lt
        omega
      omega
    rw [bv64_ofNat_add (by omega : slotBase + 1 + s < 2 ^ 64),
      bv64_mul_lit (slotBase + 1 + s) 12 (by omega) (by omega) (by decide),
      show (slotBase + 1 + s) * 12 = 12 * (slotBase + 1 + s) by omega,
      bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + 1 + s) < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + 1 + s)) (by omega) hW64 hmW, ?_⟩
    rw [bv64_add_lit wit (metaBase + 12 * (slotBase + 1 + s)) 4 (by omega)]
    refine ⟨_, loadVal_u32_At (off :=
      metaBase + 12 * (slotBase + 1 + s) + 4) (by omega) hW64 hmW, ?_⟩
    simp only [extuw_toBitVec]
    let outOff := mwwSlotLitOff witBs nFns nFr (slotBase + 1 + s)
    let sOutW := mwwSlotWidth witBs nFns nFr (slotBase + 1 + s)
    have houtOffLt : outOff < 2 ^ 32 :=
      (rdU32At witBs (metaBase + 12 * (slotBase + 1 + s))).toNat_lt
    have hsOutWLt : sOutW < 2 ^ 32 :=
      (rdU32At witBs (metaBase + 12 * (slotBase + 1 + s) + 4)).toNat_lt
    have houtOffEq : (rdU32At witBs (metaBase + 12 * (slotBase + 1 + s))).toNat = outOff := rfl
    have hsOutWEq : (rdU32At witBs (metaBase + 12 * (slotBase + 1 + s) + 4)).toNat = sOutW := rfl
    rw [houtOffEq, hsOutWEq, bv64_ofNat_add (by omega : outOff + sOutW < 2 ^ 64),
      bv64_ule_ofNat (by omega) (by omega)]
    refine wp_jnz_split (fun hOFit => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hOutFit : outOff + sOutW ≤ nSL := of_decide_eq_true hOFit
    wa_step_straight; rw [bv64_ule_lit (by omega) (by decide)]
    refine wp_jnz_split (fun hWBd => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hOutBd : sOutW ≤ waMaxWidth := of_decide_eq_true hWBd
    simp only [wp_let_add_eq, wp_load, wp_let_zext_eq,
      Arg.val_var, Arg.val_imm, lift2]
    refine ⟨_, loadVal_u32_At (off := opOff) (by omega) hP64 hmP, ?_⟩
    rw [bv64_add_lit pkg opOff 4 (by omega)]
    refine ⟨_, loadVal_u32_At (off := opOff + 4) (by omega) hP64 hmP, ?_⟩
    simp only [extuw_toBitVec, wp_let_cmp_eq, wp_let_add_eq, wp_let_lshr_eq, wp_let_shl_eq,
      wp_let_and_eq, wp_let_or_eq, Arg.val_var, Arg.val_imm, lift2, liftCmp, cast_eq,
      evalBits_eq_beq, evalBits_ule_eq, BitVec.reduceToNat, Nat.reduceMod]
    rw [wp_let_select_var]; dsimp only [Arg.val_var, Arg.val_imm]
    rw [wp_let_select_var]; dsimp only [Arg.val_var, Arg.val_imm]
    rw [wp_let_select_var]; dsimp only [Arg.val_var, Arg.val_imm]
    wa_step_straight
    let tag := (rdU32At pkgBs opOff).toNat
    let p0 := (rdU32At pkgBs (opOff + 4)).toNat
    have hp0Lt : p0 < 2 ^ 32 := (rdU32At pkgBs (opOff + 4)).toNat_lt
    have hStepSel :
        (if (BitVec.ofNat 64 (rdU32At pkgBs opOff).toNat == 0) = true
         then (12 : BitVec 64) + (BitVec.ofNat 64 (rdU32At pkgBs
           (opOff + 4)).toNat + 31) >>> 5 <<< 2
         else if (BitVec.ofNat 64 (rdU32At pkgBs opOff).toNat == 1) = true then (12 : BitVec 64)
         else if ((BitVec.ofNat 64 (rdU32At pkgBs opOff).toNat).ule 7 ||
               BitVec.ule 11 (BitVec.ofNat 64 (rdU32At pkgBs opOff).toNat) &&
                 (BitVec.ofNat 64 (rdU32At pkgBs opOff).toNat).ule 13 ||
             BitVec.ule 16 (BitVec.ofNat 64 (rdU32At pkgBs opOff).toNat) &&
               (BitVec.ofNat 64 (rdU32At pkgBs opOff).toNat).ule 18) = true
           then 16 else 20) = BitVec.ofNat 64 (w2agOpBytes tag p0) := by
      have hcases : (rdU32At pkgBs opOff).toNat = 0 ∨ (rdU32At pkgBs opOff).toNat = 1 ∨
          (rdU32At pkgBs opOff).toNat = 2 ∨ (rdU32At pkgBs opOff).toNat = 3 ∨
          (rdU32At pkgBs opOff).toNat = 4 ∨ (rdU32At pkgBs opOff).toNat = 5 ∨
          (rdU32At pkgBs opOff).toNat = 6 ∨ (rdU32At pkgBs opOff).toNat = 7 ∨
          (rdU32At pkgBs opOff).toNat = 8 ∨ (rdU32At pkgBs opOff).toNat = 9 ∨
          (rdU32At pkgBs opOff).toNat = 10 ∨ (rdU32At pkgBs opOff).toNat = 11 ∨
          (rdU32At pkgBs opOff).toNat = 12 ∨ (rdU32At pkgBs opOff).toNat = 13 ∨
          (rdU32At pkgBs opOff).toNat = 14 ∨ (rdU32At pkgBs opOff).toNat = 15 ∨
          (rdU32At pkgBs opOff).toNat = 16 ∨ (rdU32At pkgBs opOff).toNat = 17 ∨
          (rdU32At pkgBs opOff).toNat = 18 ∨ (rdU32At pkgBs opOff).toNat = 19 ∨
          (rdU32At pkgBs opOff).toNat = 20 := by omega
      dsimp only [tag, p0]
      rcases hcases with h | h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h | h | h
      · rw [h, w2agOpBytes_0, show (BitVec.ofNat 64 0 == 0) = true from rfl, ite_eq_left rfl]
        rw [bv64_ofNat_add_lit ((rdU32At pkgBs (opOff + 4)).toNat) 31 (by omega),
          bv64_ushr_5 ((rdU32At pkgBs (opOff + 4)).toNat + 31) (by omega),
          show (BitVec.ofNat 64 (((rdU32At pkgBs (opOff + 4)).toNat + 31) / 32) <<< 2) =
              BitVec.ofNat 64 (4 * (((rdU32At pkgBs (opOff + 4)).toNat + 31) / 32)) by
            simpa [Nat.mul_comm] using bv64_shl_nat
              (n := ((rdU32At pkgBs (opOff + 4)).toNat + 31) / 32) (s := 2) (by omega),
          bv64_lit_add_ofNat 12 (4 * (((rdU32At pkgBs (opOff + 4)).toNat + 31) / 32)) (by omega)]
      all_goals
        rw [h]; rfl
    rw [hStepSel, bv64_ofNat_add hOpStepLt64, bv64_ofNat_add_lit s 1 (by omega),
      bv64_ule_lit (y := 1) (by omega) (by decide)]
    have hStepNext :
        ∀ (hOpPost : ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff),
          wp Γ Q X
            (Expr.let_ (Op.mk (.cmp .ult i64 .bool (by simp)) (.var (BitVec.ofNat 64 (s + 1)),
                .var (BitVec.ofNat 64 nSt), ())) fun p =>
              Expr.jnz (.var p.1)
                (.jump L (.var (BitVec.ofNat 64 (s + 1)),
                  .var (BitVec.ofNat 64 (opOff + w2agOpBytes tag p0)), ()))
                (.jump B ())) m := by
      intro hOpPost; wa_step_straight; rw [bv64_ult_ofNat (by omega) (by omega)]
      have hSpanNext := w2agOpsSpan_snoc hSpanPref hOp12 hTagLe20 hSpanRem.2.2.1 hOpStepLe rfl
      have hPriorNext : ∀ u < 1 + (s + 1),
          mwwSlotLitOff witBs nFns nFr (slotBase + u) +
            mwwSlotWidth witBs nFns nFr (slotBase + u) ≤ nSL := by
        intro u hu
        by_cases hult : u < 1 + s
        · exact hPrior u hult
        · have hueq : u = 1 + s := by omega
          subst hueq; simpa only [show slotBase + (1 + s) = slotBase + 1 + s by omega] using hOutFit
      have hOpsNext : ∀ (g : Aig), g.A = (rdU32At cecBs 8).toNat →
          ∀ (hSz : g.nodes.size = (rdU32At cecBs 12).toNat),
          (∀ i (hi : i < (rdU32At cecBs 12).toNat),
            g.nodes[i]'(by omega) = (rdU32At cecBs (20 + 8 * i), rdU32At cecBs (20 + 8 * i + 4))) →
          FrameOpsWitOk g pkgBs witBs nFns nFr nSl nSL (rdU32At witBs 20).toNat
            fnIdx fr slotBase (s + 1) 0 (fOff + 16) := by
        intro g hA hSz hNd
        exact frameOpsWitOk_snoc s 0 (fOff + 16) opOff hSpanPref (hOpsPrev g hA hSz hNd)
          (by simpa only [Nat.zero_add] using hOpPost g hA hSz hNd)
      refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
      · exact hL (nSt - (s + 1)) _ m (by omega)
          ⟨s + 1, opOff + w2agOpBytes tag p0, of_decide_eq_true hMore, rfl, rfl, rfl, rfl,
            hSpanNext, hPriorNext, hOpsNext⟩
      · have hsEnd : s + 1 = nSt := by have := of_decide_eq_false hDone; omega
        refine hB () m ⟨rfl, fun g hA hSz hNd => ?_⟩
        exact ⟨hFnLt, hSlFit, hInW, hInFit, hOutWEqF,
          by have hN := hOpsNext g hA hSz hNd; rw [hsEnd] at hN; exact hN⟩
    refine wp_jnz_split (fun hWLoC => ?_) (fun hNotWLo => ?_)
    · wa_step_straight
      rw [show (BitVec.ofNat 64 outOff <<< 2) = BitVec.ofNat 64 (4 * outOff) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := outOff) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : slBase + 4 * outOff < 2 ^ 64)]
      refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
          ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)))
        (hWLo (pkg, wit, BitVec.ofNat 64 opOff, BitVec.ofNat 64 slotBase, BitVec.ofNat 64 s,
            wit + BitVec.ofNat 64 (slBase + 4 * outOff), ()) m _ X
          ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, _, hMww, by omega, hOp12,
            hOpStepLe, hOutFit, hOutBd, hPrior, rfl, rfl, rfl, rfl, hmPW, fun rc h => ⟨rfl, h⟩⟩)
        fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => ?_
      rcases hm1 with rfl; wa_step_straight
      rcases hrc1 with rfl | ⟨rfl, hOp⟩
      · refine wp_jnz_eq_split (fun _ => by t_wp_unfold; exact hRet0) (fun h => absurd rfl h)
      · refine wp_jnz_eq_split (fun h => absurd h (by decide)) (fun _ => hStepNext hOp)
    · have hTagGe2 : 2 ≤ (rdU32At pkgBs opOff).toNat := by have := of_decide_eq_false hNotWLo; omega
      wa_step_straight
      rw [bv64_lit_ule (x := 14) (by decide) (by omega),
        bv64_ule_lit (y := 18) (by omega) (by decide)]
      refine wp_jnz_split (fun hWHiC => ?_) (fun hNotWHi => ?_)
      · have hWHiB : 14 ≤ (rdU32At pkgBs opOff).toNat ∧ (rdU32At pkgBs opOff).toNat ≤ 18 := by
          have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hWHiC
          exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
        wa_step_straight
        rw [show (BitVec.ofNat 64 outOff <<< 2) = BitVec.ofNat 64 (4 * outOff) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := outOff) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : slBase + 4 * outOff < 2 ^ 64)]
        refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
            ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)))
          (hWHi (pkg, wit, BitVec.ofNat 64 opOff, BitVec.ofNat 64 slotBase, BitVec.ofNat 64 s,
              wit + BitVec.ofNat 64 (slBase + 4 * outOff), ()) m _ X
            ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, _, hMww, by omega, hWHiB.1,
              hWHiB.2, hOpStepLe, hOutFit, hOutBd, hPrior, rfl, rfl, rfl, rfl, hmPW,
              fun rc h => ⟨rfl, h⟩⟩)
          fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => ?_
        rcases hm1 with rfl; wa_step_straight
        rcases hrc1 with rfl | ⟨rfl, hOp⟩
        · refine wp_jnz_eq_split (fun _ => by t_wp_unfold; exact hRet0) (fun h => absurd rfl h)
        · refine wp_jnz_eq_split (fun h => absurd h (by decide)) (fun _ => hStepNext hOp)
      · wa_step_straight
        refine wp_jnz_eq_split (fun hIsCall => ?_) (fun hNotCall => ?_)
        · have hTag20 : (rdU32At pkgBs opOff).toNat = 20 :=
            (bv64_ofNat_eq_iff (by omega) (by decide)).mp hIsCall
          have hOp20 : opOff + 20 ≤ pkgBs.length := by
            rw [hTag20, show w2agOpBytes 20 _ = 20 from rfl] at hOpStepLe; omega
          refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
              ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)))
            (hCall (pkg, wit, BitVec.ofNat 64 opOff, BitVec.ofNat 64 (fnIdx * 2 ^ 32 + fr),
                BitVec.ofNat 64 slotBase, BitVec.ofNat 64 s, ()) m _ X
              ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, _, hMww, hPkgTab, hFnLt, hFrLt,
                hPrevFr, by omega, hTag20, hOp20, hOutFit, hOutBd, hPrior, rfl, rfl, rfl, rfl,
                hmPW, fun rc h => ⟨rfl, h⟩⟩)
            fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => ?_
          rcases hm1 with rfl; wa_step_straight
          rcases hrc1 with rfl | ⟨rfl, hOp⟩
          · refine wp_jnz_eq_split (fun _ => by t_wp_unfold; exact hRet0) (fun h => absurd rfl h)
          · refine wp_jnz_eq_split (fun h => absurd h (by decide)) (fun _ => hStepNext hOp)
        · have hTagLe19 : (rdU32At pkgBs opOff).toNat ≤ 19 := by
            have : (rdU32At pkgBs opOff).toNat ≠ 20 := fun h => hNotCall (by rw [h]; rfl); omega
          rw [bv64_ule_lit (y := 7) (by omega) (by decide)]
          refine wp_jnz_split (fun hLe7 => ?_) (fun hGt7 => ?_)
          · have hTagLe7 : (rdU32At pkgBs opOff).toNat ≤ 7 := of_decide_eq_true hLe7
            refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
                ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)))
              (hGLo (pkg, cec, wit, BitVec.ofNat 64 opOff, BitVec.ofNat 64 slotBase,
                  BitVec.ofNat 64 s, ()) m _ X
                ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hCecWf, hMww, by omega,
                  hTagGe2, hTagLe7, hOpStepLe, hOutFit, hOutBd, hPrior, rfl, rfl, rfl, hm,
                  fun rc h => ⟨rfl, h⟩⟩)
              fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => ?_
            rcases hm1 with rfl; wa_step_straight
            rcases hrc1 with rfl | ⟨rfl, hOp⟩
            · refine wp_jnz_eq_split (fun _ => by t_wp_unfold; exact hRet0) (fun h => absurd rfl h)
            · refine wp_jnz_eq_split (fun h => absurd h (by decide)) (fun _ => hStepNext hOp)
          · have hTagGe8 : 8 ≤ (rdU32At pkgBs opOff).toNat := by
              have := of_decide_eq_false hGt7; omega
            refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
                ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)))
              (hGHi (pkg, cec, wit, BitVec.ofNat 64 opOff, BitVec.ofNat 64 slotBase,
                  BitVec.ofNat 64 s, ()) m _ X
                ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hCecWf, hMww, by omega,
                  hTagGe8, hTagLe19, hOpStepLe, hOutFit, hOutBd, hPrior, rfl, rfl, rfl, hm,
                  fun rc h => ⟨rfl, h⟩⟩)
              fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => ?_
            rcases hm1 with rfl; wa_step_straight
            rcases hrc1 with rfl | ⟨rfl, hOp⟩
            · refine wp_jnz_eq_split (fun _ => by t_wp_unfold; exact hRet0) (fun h => absurd rfl h)
            · refine wp_jnz_eq_split (fun h => absurd h (by decide)) (fun _ => hStepNext hOp)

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
  dsimp only [Func.wp, mwCheckRootInBody]; wa_step_straight
  refine wp_jnz_eq_split (fun h0 => ?_) (fun hNe => ?_)
  · have hn0 : n = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp h0
    t_wp_unfold; exact hQ 1#64 (Or.inr ⟨rfl, fun k hk => by omega⟩)
  · have hnPos : 0 < n := by have : n ≠ 0 := fun h => hNe (by rw [h]; rfl); omega
    refine wp_loop_break_group
      (fun () mEnd => m = mEnd ∧ ∀ k < n, (rdU32At witBs (off + 4 * k) >>> 1).toNat ≤ nPi)
      (fun rem (kv, ()) mL =>
        ∃ k : Nat, k < n ∧ rem = n - k ∧ kv = BitVec.ofNat 64 k ∧ m = mL ∧
        ∀ i < k, (rdU32At witBs (off + 4 * i) >>> 1).toNat ≤ nPi)
      (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
        rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
        exact hQ 1#64 (Or.inr ⟨rfl, hAll⟩))
      ?_
      (fun _ L _ hL => by
        t_wp_unfold; exact hL n (0, ()) m ⟨0, hnPos, by omega, rfl, rfl, fun _ hi => nomatch hi⟩)
    rintro B L rem ⟨kv, ⟨⟩⟩ mL hB hL ⟨k, hkLt, hrem, rfl, rfl, hPrev⟩
    dsimp only [Blocks.get_here]; wa_step_straight
    rw [show (BitVec.ofNat 64 k <<< 2) = BitVec.ofNat 64 (4 * k) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := k) (s := 2) (by omega),
      bv64_add_ofNat wit (by omega : off + 4 * k < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := off + 4 * k) (by omega) hW64 hm, ?_⟩
    have hvLt := (rdU32At witBs (off + 4 * k) >>> 1).toNat_lt
    rw [bv32_ushr1_eq, extuw_toBitVec, bv64_ule_ofNat (by omega) (by omega)]
    refine wp_jnz_split (fun hOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hKOk : (rdU32At witBs (off + 4 * k) >>> 1).toNat ≤ nPi := of_decide_eq_true hOk
    wa_step_straight
    rw [bv64_ofNat_add_lit k 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
    refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
    · exact hL (n - (k + 1)) _ m (by omega)
        ⟨k + 1, of_decide_eq_true hMore, rfl, rfl, rfl, fun i hi => by
          by_cases hik : i < k
          · exact hPrev i hik
          · have hik' : i = k := by omega
            subst hik'; exact hKOk⟩
    · have hkEnd : k + 1 = n := by have := of_decide_eq_false hDone; omega
      exact hB () m ⟨rfl, fun i hi => by
        by_cases hik : i < k
        · exact hPrev i hik
        · have hik' : i = k := by omega
          subst hik'; exact hKOk⟩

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
  dsimp only [Func.wp, mwCheckRootPoBody]; wa_step_straight
  refine wp_jnz_eq_split (fun h0 => ?_) (fun hNe => ?_)
  · have hn0 : nPo = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp h0
    t_wp_unfold; exact hQ 1#64 (Or.inr ⟨rfl, fun j hj => by omega⟩)
  · have hnPos : 0 < nPo := by have : nPo ≠ 0 := fun h => hNe (by rw [h]; rfl); omega
    refine wp_loop_break_group
      (fun () mEnd => m = mEnd ∧ ∀ j < nPo,
        let p := (rdU32At witBs (poOff + 4 * j)).toNat
        p < rOut ∧ rdU32At cecBs (cOff + 8 * j) = rdU32At witBs (rOff + 4 * p))
      (fun rem (jv, ()) mL =>
        ∃ j : Nat, j < nPo ∧ rem = nPo - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
        ∀ k < j, let p := (rdU32At witBs (poOff + 4 * k)).toNat
          p < rOut ∧ rdU32At cecBs (cOff + 8 * k) = rdU32At witBs (rOff + 4 * p))
      (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
        rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
        exact hQ 1#64 (Or.inr ⟨rfl, hAll⟩))
      ?_
      (fun _ L _ hL => by
        t_wp_unfold; exact hL nPo (0, ()) m ⟨0, hnPos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
    rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
    dsimp only [Blocks.get_here]; wa_step_straight
    rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
      bv64_add_ofNat wit (by omega : poOff + 4 * j < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := poOff + 4 * j) (by omega) hW64 hmW, ?_⟩
    simp only [extuw_toBitVec]
    let p := (rdU32At witBs (poOff + 4 * j)).toNat
    have hpLt32 : p < 2 ^ 32 := (rdU32At witBs (poOff + 4 * j)).toNat_lt
    rw [bv64_ult_ofNat (by omega) (by omega)]
    refine wp_jnz_split (fun hPOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hpLt : p < rOut := of_decide_eq_true hPOk
    wa_step_straight
    rw [show (BitVec.ofNat 64 p <<< 2) = BitVec.ofNat 64 (4 * p) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := p) (s := 2) (by omega),
      bv64_add_ofNat wit (by omega : rOff + 4 * p < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := rOff + 4 * p) (by omega) hW64 hmW, ?_⟩
    rw [bv64_8mul_toNat (by omega : j < 2 ^ 64),
      bv64_add_ofNat cec (by omega : cOff + 8 * j < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := cOff + 8 * j) (by omega) hC64 hmC, ?_⟩
    refine wp_jnz_split (fun hEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hBitEq : rdU32At cecBs (cOff + 8 * j) = rdU32At witBs (rOff + 4 * p) :=
      UInt32.toBitVec_inj.mp (beq_iff_eq.mp hEq)
    wa_step_straight
    rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
    refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
    · exact hL (nPo - (j + 1)) _ m (by omega)
        ⟨j + 1, of_decide_eq_true hMore, rfl, rfl, rfl, fun k hk => by
          by_cases hkj : k < j
          · exact hPrev k hkj
          · have hkj' : k = j := by omega
            subst hkj'; exact ⟨hpLt, hBitEq⟩⟩
    · have hjEnd : j + 1 = nPo := by have := of_decide_eq_false hDone; omega
      exact hB () m ⟨rfl, fun k hk => by
        by_cases hkj : k < j
        · exact hPrev k hkj
        · have hkj' : k = j := by omega
          subst hkj'; exact ⟨hpLt, hBitEq⟩⟩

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
  dsimp only [Func.wp, mwCheckRootRmapBody]; wa_step_straight
  refine wp_jnz_eq_split (fun h0 => ?_) (fun hNe => ?_)
  · have hn0 : nFl = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp h0
    t_wp_unfold; exact hQ 1#64 (Or.inr ⟨rfl, fun u hu => by omega⟩)
  · have hnPos : 0 < nFl := by have : nFl ≠ 0 := fun h => hNe (by rw [h]; rfl); omega
    refine wp_loop_break_group
      (fun () mEnd => m = mEnd ∧ ∀ u < nFl,
        let w := rdU32At witBs (rmOff + 4 * u)
        let gi := (w >>> 1).toNat
        gi < rSt ∧
          rdU32At cecBs (cOff + 8 * u) = rdU32At witBs (rOff + 4 * (rOut + gi)) ^^^ (w &&& 1))
      (fun rem (uv, ()) mL =>
        ∃ u : Nat, u < nFl ∧ rem = nFl - u ∧ uv = BitVec.ofNat 64 u ∧ m = mL ∧
        ∀ k < u, let w := rdU32At witBs (rmOff + 4 * k)
          let gi := (w >>> 1).toNat
          gi < rSt ∧
            rdU32At cecBs (cOff + 8 * k) = rdU32At witBs (rOff + 4 * (rOut + gi)) ^^^ (w &&& 1))
      (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
        rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
        exact hQ 1#64 (Or.inr ⟨rfl, hAll⟩))
      ?_
      (fun _ L _ hL => by
        t_wp_unfold; exact hL nFl (0, ()) m ⟨0, hnPos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
    rintro B L rem ⟨uv, ⟨⟩⟩ mL hB hL ⟨u, huLt, hrem, rfl, rfl, hPrev⟩
    dsimp only [Blocks.get_here]; wa_step_straight
    rw [show (BitVec.ofNat 64 u <<< 2) = BitVec.ofNat 64 (4 * u) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := u) (s := 2) (by omega),
      bv64_add_ofNat wit (by omega : rmOff + 4 * u < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := rmOff + 4 * u) (by omega) hW64 hmW, ?_⟩
    let w := rdU32At witBs (rmOff + 4 * u)
    let gi := (w >>> 1).toNat
    have hgiLt32 : (rdU32At witBs (rmOff + 4 * u) >>> 1).toNat < 2 ^ 32 :=
      (rdU32At witBs (rmOff + 4 * u) >>> 1).toNat_lt
    rw [bv32_ushr1_eq, extuw_toBitVec, bv64_ult_ofNat (by omega) (by omega)]
    refine wp_jnz_split (fun hGiOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hgiLt : gi < rSt := of_decide_eq_true hGiOk
    wa_step_straight
    rw [bv64_ofNat_add (by omega : rOut + gi < 2 ^ 64),
      show (BitVec.ofNat 64 (rOut + gi) <<< 2) = BitVec.ofNat 64 (4 * (rOut + gi)) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := rOut + gi) (s := 2) (by omega),
      bv64_add_ofNat wit (by omega : rOff + 4 * (rOut + gi) < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := rOff + 4 * (rOut + gi)) (by omega) hW64 hmW, ?_⟩
    rw [bv64_8mul_toNat (by omega : u < 2 ^ 64),
      bv64_add_ofNat cec (by omega : cOff + 8 * u < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := cOff + 8 * u) (by omega) hC64 hmC, ?_⟩
    refine wp_jnz_split (fun hEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hBitEq : rdU32At cecBs (cOff + 8 * u) =
      rdU32At witBs (rOff + 4 * (rOut + gi)) ^^^ (w &&& 1) := by
      have hb : (rdU32At cecBs (cOff + 8 * u)).toBitVec =
          (rdU32At witBs (rOff + 4 * (rOut + gi)) ^^^ (w &&& 1)).toBitVec := by
        rw [UInt32.toBitVec_xor, UInt32.toBitVec_and]; exact beq_iff_eq.mp hEq
      exact UInt32.toBitVec_inj.mp hb
    wa_step_straight
    rw [bv64_ofNat_add_lit u 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
    refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
    · exact hL (nFl - (u + 1)) _ m (by omega)
        ⟨u + 1, of_decide_eq_true hMore, rfl, rfl, rfl, fun k hk => by
          by_cases hku : k < u
          · exact hPrev k hku
          · have hku' : k = u := by omega
            subst hku'; exact ⟨hgiLt, hBitEq⟩⟩
    · have huEnd : u + 1 = nFl := by have := of_decide_eq_false hDone; omega
      exact hB () m ⟨rfl, fun k hk => by
        by_cases hku : k < u
        · exact hPrev k hku
        · have hku' : k = u := by omega
          subst hku'; exact ⟨hgiLt, hBitEq⟩⟩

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
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (cecBs.At cec) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmC : (Eq (cecBs.At cec) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (cecBs.At cec) ⋆ R)) m := sep_ac hm
  have hLay := mww_layout_bounds hMww
  rcases hCecWf with ⟨hC20, hC64, _, _, hCTot, hCOPos, hCOBd, hCLen⟩
  rcases hMww with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, hOutSum, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let nAux := (rdU32At witBs 20).toNat; let nPo := (rdU32At witBs 24).toNat
  let nFl := (rdU32At witBs 28).toNat; let rSt := (rdU32At witBs 32).toNat
  let rOut := (rdU32At witBs 36).toNat
  let frMeta := mwwFrameMetaOff nFns
  let metaBase := mwwSlotMetaOff nFns nFr
  let slBase := mwwSlotLitsOff nFns nFr nSl
  let auxBase := mwwAuxOff nFns nFr nSl nSL
  let poBase := mwwPoIdxOff nFns nFr nSl nSL nAux
  let rmBase := mwwRmapOff nFns nFr nSl nSL nAux nPo
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hMaxN : cecMaxNodes = 0x04000000 := rfl
  have hMaxO : cecMaxOut = 1048576 := rfl
  have hFrMetaEq : 40 + 8 * nFns = frMeta := rfl
  have hMetaEq : frMeta + 8 * nFr = metaBase := by
    dsimp only [frMeta, metaBase, mwwFrameMetaOff]; rw [hLay.2.1]; omega
  have hSlEq : metaBase + 12 * nSl = slBase := by
    dsimp only [metaBase, slBase]; rw [hLay.2.1, hLay.2.2.1]
  have hAuxEq : slBase + 4 * nSL = auxBase := by
    dsimp only [slBase, auxBase]; rw [hLay.2.2.1, hLay.2.2.2.1]
  have hPoEq : auxBase + 4 * nAux = poBase := rfl
  have hRmEq : poBase + 4 * nPo = rmBase := rfl
  have hSlBaseLt : slBase + 4 * nSL ≤ witBs.length := by
    dsimp only [slBase]; rw [hLay.2.2.1]; omega
  have hPoFit : poBase + 4 * nPo ≤ witBs.length := by
    dsimp only [poBase, mwwPoIdxOff]; rw [hLay.2.2.2.1]; omega
  have hRmFit : rmBase + 4 * nFl ≤ witBs.length := by
    dsimp only [rmBase, mwwRmapOff, mwwPoIdxOff]; rw [hLay.2.2.2.1]; omega
  dsimp only [Func.wp, mwCheckRootIoBody]; wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 20) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 24) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 28) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 32) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 36) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  have hrStLt : rSt < 2 ^ 32 := (rdU32At witBs 32).toNat_lt
  have hrOutLt : rOut < 2 ^ 32 := (rdU32At witBs 36).toNat_lt
  rw [bv64_8mul_toNat (by omega : nFns < 2 ^ 64), bv64_lit_add wit 40 (8 * nFns) (by omega),
    hFrMetaEq, bv64_8mul_toNat (by omega : nFr < 2 ^ 64),
    bv64_add_ofNat wit (by omega : frMeta + 8 * nFr < 2 ^ 64), hMetaEq,
    bv64_mul_lit nSl 12 (by omega) (by omega) (by decide), show nSl * 12 = 12 * nSl by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * nSl < 2 ^ 64), hSlEq,
    show (BitVec.ofNat 64 nSL <<< 2) = BitVec.ofNat 64 (4 * nSL) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := nSL) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : slBase + 4 * nSL < 2 ^ 64), hAuxEq,
    show (BitVec.ofNat 64 nAux <<< 2) = BitVec.ofNat 64 (4 * nAux) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := nAux) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : auxBase + 4 * nAux < 2 ^ 64), hPoEq,
    show (BitVec.ofNat 64 nPo <<< 2) = BitVec.ofNat 64 (4 * nPo) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := nPo) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : poBase + 4 * nPo < 2 ^ 64), hRmEq,
    bv64_sub_lit nFr 1 (by omega) (by omega),
    bv64_8mul_toNat (by omega : nFr - 1 < 2 ^ 64),
    bv64_add_ofNat wit (by omega : frMeta + 8 * (nFr - 1) < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := frMeta + 8 * (nFr - 1)) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (frMeta + 8 * (nFr - 1)) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := frMeta + 8 * (nFr - 1) + 4) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  rw [bv64_sub_lit nFns 1 (by omega) (by omega)]
  have hrFnLt32 : (rdU32At witBs (mwwFrameMetaOff nFns + 8 * (nFr - 1))).toNat < 2 ^ 32 :=
    (rdU32At witBs (mwwFrameMetaOff nFns + 8 * (nFr - 1))).toNat_lt
  refine wp_jnz_eq_split (fun hRFnOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hRootFnIdx : (rdU32At witBs (mwwFrameMetaOff nFns + 8 * (nFr - 1))).toNat = nFns - 1 :=
    (bv64_ofNat_eq_iff (by omega) (by omega)).mp hRFnOk
  have hRootBds := framePost_slot_bounds (hAllFr (nFr - 1) (by omega))
  dsimp only [mwwFrameMetaOff, mwwFnMetaOff] at hRootBds
  rw [show (rdU32At witBs (40 + 8 * (rdU32At witBs 4).toNat + 8 *
    ((rdU32At witBs 8).toNat - 1))).toNat =
      nFns - 1 from hRootFnIdx] at hRootBds
  rcases hRootBds with ⟨_, hRSlFit, hRInWS, hRInFit, hRSlots⟩
  have hRootTab := hPkgTab.2.2 (nFns - 1) (by omega)
  dsimp only [mwwFnMetaOff] at hRootTab
  wa_step_straight
  rw [bv64_8mul_toNat (by omega : nFns - 1 < 2 ^ 64),
    bv64_lit_add wit 40 (8 * (nFns - 1)) (by omega)]
  refine ⟨_, loadVal_u32_At (off := 40 + 8 * (nFns - 1)) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let rootBase := (rdU32At witBs (frMeta + 8 * (nFr - 1) + 4)).toNat
  let rootFnOff := (rdU32At witBs (40 + 8 * (nFns - 1))).toNat
  have hrootBaseLt : rootBase < 2 ^ 32 := (rdU32At witBs (frMeta + 8 * (nFr - 1) + 4)).toNat_lt
  have hrootFnOffLt : rootFnOff < 2 ^ 32 := (rdU32At witBs (40 + 8 * (nFns - 1))).toNat_lt
  have hRSlFit' : rootBase + 1 + (rdU32At pkgBs (rootFnOff + 12)).toNat ≤ nSl := hRSlFit
  have hRInFit' : mwwSlotLitOff witBs nFns nFr rootBase +
    (rdU32At pkgBs rootFnOff).toNat ≤ nSL := hRInFit
  have hRSlots' : ∀ u < 1 + (rdU32At pkgBs (rootFnOff + 12)).toNat,
      mwwSlotLitOff witBs nFns nFr (rootBase + u) + mwwSlotWidth witBs nFns nFr
        (rootBase + u) ≤ nSL := hRSlots
  have hrFnOff16 : rootFnOff + 16 ≤ pkgBs.length := by
    have := hRootTab.1; have := hRootTab.2.1; omega
  refine ⟨_, loadVal_u32_At (off := rootFnOff) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg rootFnOff 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := rootFnOff + 4) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg rootFnOff 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := rootFnOff + 8) (by omega) hP64 hmP, ?_⟩
  simp only [extuw_toBitVec]
  let rInW := (rdU32At pkgBs rootFnOff).toNat
  let rFnOutW := (rdU32At pkgBs (rootFnOff + 4)).toNat
  let rOutS := (rdU32At pkgBs (rootFnOff + 8)).toNat
  have hrInWLt : rInW < 2 ^ 32 := (rdU32At pkgBs rootFnOff).toNat_lt
  have hrFnOutWLt : rFnOutW < 2 ^ 32 := (rdU32At pkgBs (rootFnOff + 4)).toNat_lt
  have hrOutSLt : rOutS < 1 + (rdU32At pkgBs (rootFnOff + 12)).toNat := hRootTab.2.2.2.2.2.1
  rw [bv64_ofNat_add (by omega : rSt + rOut < 2 ^ 64)]
  refine wp_jnz_eq_split (fun hSumOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hRootOutEq : rFnOutW = rSt + rOut := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hSumOk
  wa_step_straight
  rw [bv64_ofNat_add (by omega : rootBase + rOutS < 2 ^ 64),
    bv64_mul_lit (rootBase + rOutS) 12 (by omega) (by omega) (by decide),
    show (rootBase + rOutS) * 12 = 12 * (rootBase + rOutS) by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * (rootBase + rOutS) < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (rootBase + rOutS)) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (metaBase + 12 * (rootBase + rOutS)) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (rootBase + rOutS) + 4) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let rOutOff := mwwSlotLitOff witBs nFns nFr (rootBase + rOutS)
  let rOutW := mwwSlotWidth witBs nFns nFr (rootBase + rOutS)
  have hrOutWLt32 : rOutW < 2 ^ 32 :=
    (rdU32At witBs (metaBase + 12 * (rootBase + rOutS) + 4)).toNat_lt
  refine wp_jnz_eq_split (fun hRwOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hRootOutWEq : rOutW = rFnOutW := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hRwOk
  have hrOutSlotFit : rOutOff + rOutW ≤ nSL := hRSlots' rOutS hrOutSLt
  wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hC64 hmC, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hC64 hmC, ?_⟩
  simp only [extuw_toBitVec]
  let nPi := (rdU32At cecBs 8).toNat; let nG := (rdU32At cecBs 12).toNat
  rw [bv64_8mul_toNat (by omega : nG < 2 ^ 64), bv64_lit_add cec 20 (8 * nG) (by omega),
    bv64_mul_lit rootBase 12 (by omega) (by omega) (by decide),
    show rootBase * 12 = 12 * rootBase by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * rootBase < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * rootBase) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let rInOff := mwwSlotLitOff witBs nFns nFr rootBase
  have hrInOffEq : (rdU32At witBs (metaBase + 12 * rootBase)).toNat = rInOff := rfl
  have hrOutOffEq : (rdU32At witBs (metaBase + 12 * (rootBase + rOutS))).toNat = rOutOff := rfl
  have hrInFit' : rInOff + rInW ≤ nSL := hRInFit'
  rw [hrInOffEq,
    show (BitVec.ofNat 64 rInOff <<< 2) = BitVec.ofNat 64 (4 * rInOff) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := rInOff) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : slBase + 4 * rInOff < 2 ^ 64)]
  refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
      ∀ k < rInW, (mwwRootInLit witBs k >>> 1).toNat ≤ nPi)))
    (hIn (_, _, _, ()) m _ X ⟨witBs, wit, slBase + 4 * rInOff, rInW, nPi, _,
      hW64, hrInWLt, by omega, by omega, rfl, rfl, rfl, hmW, fun rc h => ⟨rfl, by
        rcases h with rfl | ⟨rfl, hInBd⟩
        · exact Or.inl rfl
        · right; refine ⟨rfl, fun k hk => ?_⟩
          have hk' := hInBd k hk
          change (rdU32At witBs (slBase + 4 * (rInOff + k)) >>> 1).toNat ≤ nPi
          rw [show slBase + 4 * (rInOff + k) = slBase + 4 * rInOff + 4 * k by omega]; exact hk'⟩⟩)
    fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => ?_
  rcases hm1 with rfl; wa_step_straight
  rcases hrc1 with rfl | ⟨rfl, hRootInBd⟩
  · refine wp_jnz_eq_split (fun _ => by t_wp_unfold; exact hRet0) (fun h => absurd rfl h)
  · refine wp_jnz_eq_split (fun h => absurd h (by decide)) (fun _ => ?_)
    wa_step_straight
    rw [hrOutOffEq,
      show (BitVec.ofNat 64 rOutOff <<< 2) = BitVec.ofNat 64 (4 * rOutOff) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := rOutOff) (s := 2) (by omega),
      bv64_add_ofNat wit (by omega : slBase + 4 * rOutOff < 2 ^ 64)]
    refine stepCall (fun (rc, ()) m2 => m = m2 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
        ∀ j < nPo, let p := mwwPoIdxAt witBs j
          p < rOut ∧ rdU32At cecBs (20 + 8 * nG + 8 * j) =
            mwwSlotLit witBs nFns nFr nSl (rootBase + rOutS) p)))
      (hPo (_, _, _, _, _, ()) m _ X ⟨cecBs, witBs, cec, wit, 20 + 8 * nG, poBase,
        slBase + 4 * rOutOff, rOut, nPo, _, _, hC64, hW64, hrOutLt, by omega,
        by omega, hPoFit, by omega, rfl, rfl, rfl, rfl, rfl, hmC, hmW, fun rc h => ⟨rfl, by
          rcases h with rfl | ⟨rfl, hPoAll⟩
          · exact Or.inl rfl
          · right; refine ⟨rfl, fun j hj => ?_⟩
            obtain ⟨hpLt, hEq⟩ := hPoAll j hj
            refine ⟨hpLt, ?_⟩
            change rdU32At cecBs (20 + 8 * nG + 8 * j) =
              rdU32At witBs (slBase + 4 * (rOutOff + (rdU32At witBs (poBase + 4 * j)).toNat))
            rw [show slBase + 4 * (rOutOff + (rdU32At witBs (poBase + 4 * j)).toNat) =
              slBase + 4 * rOutOff + 4 * (rdU32At witBs (poBase + 4 * j)).toNat by omega]
            exact hEq⟩⟩)
      fun ⟨rc2, ⟨⟩⟩ m2 ⟨hm2, hrc2⟩ => ?_
    rcases hm2 with rfl; wa_step_straight
    rcases hrc2 with rfl | ⟨rfl, hPoOk⟩
    · refine wp_jnz_eq_split (fun _ => by t_wp_unfold; exact hRet0) (fun h => absurd rfl h)
    · refine wp_jnz_eq_split (fun h => absurd h (by decide)) (fun _ => ?_)
      wa_step_straight
      rw [bv64_8mul_toNat (by omega : nPo < 2 ^ 64),
        bv64_add_ofNat cec (by omega : 20 + 8 * nG + 8 * nPo < 2 ^ 64)]
      refine stepCall (fun (rc, ()) m3 => m = m3 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
          RootIoOkRaw pkgBs cecBs witBs)))
        (hRm (_, _, _, _, _, _, ()) m _ X ⟨cecBs, witBs, cec, wit, 20 + 8 * nG + 8 * nPo,
          rmBase, slBase + 4 * rOutOff, rSt, rOut, nFl, _, _, hC64, hW64, hrStLt, hrOutLt,
          by omega, by omega, hRmFit, by omega, rfl, rfl, rfl, rfl, rfl, rfl, hmC, hmW,
          fun rc h => ⟨rfl, by
            rcases h with rfl | ⟨rfl, hRmAll⟩
            · exact Or.inl rfl
            · right;
              refine ⟨rfl, hRootFnIdx, hRootOutEq, hRootOutWEq, hRootInBd, hPoOk, fun u hu => ?_⟩
              obtain ⟨hgiLt, hEq⟩ := hRmAll u hu
              refine ⟨hgiLt, ?_⟩
              let w := mwwRmapWordAt witBs u
              change rdU32At cecBs (20 + 8 * nG + 8 * (nPo + u)) =
                rdU32At witBs (slBase + 4 * (rOutOff + (rOut + (w >>> 1).toNat))) ^^^ (w &&& 1)
              rw [show 20 + 8 * nG + 8 * (nPo + u) = 20 + 8 * nG + 8 * nPo + 8 * u by omega,
                show slBase + 4 * (rOutOff + (rOut + (w >>> 1).toNat)) =
                  slBase + 4 * rOutOff + 4 * (rOut + (w >>> 1).toNat) by omega]
              exact hEq⟩⟩)
        fun ⟨rc3, ⟨⟩⟩ m3 ⟨hm3, hrc3⟩ => by rcases hm3 with rfl; t_wp_unfold; exact hQ rc3 hrc3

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
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (cecBs.At cec) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmC : (Eq (cecBs.At cec) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (cecBs.At cec) ⋆ R)) m := sep_ac hm
  have hmPW : (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ (Eq (cecBs.At cec) ⋆ R)) m := sep_ac hm
  have hP64 : pkgBs.length ≤ 2 ^ 64 := Nat.le_of_lt hpLt64
  have hC64 : cecBs.length ≤ 2 ^ 64 := Nat.le_of_lt hcLt64
  have hW64 : witBs.length ≤ 2 ^ 64 := Nat.le_of_lt hwLt64
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  dsimp only [Func.wp, checkModWordMiterBody]; wa_step_straight
  rw [bv64_ult_lit (y := 12) hpLt64 (by decide)]
  refine wp_jnz_split (fun _ => by t_wp_unfold; exact hRet0) (fun hPGe => ?_)
  have hP12 : 12 ≤ pkgBs.length := by have h := of_decide_eq_false hPGe; omega
  wa_step_straight; rw [bv64_ult_lit (y := 20) hcLt64 (by decide)]
  refine wp_jnz_split (fun _ => by t_wp_unfold; exact hRet0) (fun hCGe => ?_)
  have hC20 : 20 ≤ cecBs.length := by have h := of_decide_eq_false hCGe; omega
  wa_step_straight; rw [bv64_ult_lit (y := 40) hwLt64 (by decide)]
  refine wp_jnz_split (fun _ => by t_wp_unfold; exact hRet0) (fun hWGe => ?_)
  have hW40 : 40 ≤ witBs.length := by have h := of_decide_eq_false hWGe; omega
  wa_step_straight
  refine ⟨_, loadVal_u32_At_zero (by omega) hP64 hmP, ?_⟩
  refine wp_jnz_split (fun hPMag => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hPMagEq : rdU32At pkgBs 0 = w2agMagicRaw := UInt32.toBitVec_inj.mp (beq_iff_eq.mp hPMag)
  wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hP64 hmP, ?_⟩
  refine wp_jnz_split (fun hPVer => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hPVerEq : rdU32At pkgBs 4 = w2agVersionRaw := UInt32.toBitVec_inj.mp (beq_iff_eq.mp hPVer)
  wa_step_straight
  refine ⟨_, loadVal_u32_At_zero (by omega) hC64 hmC, ?_⟩
  refine wp_jnz_split (fun hCMag => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hCMagEq : rdU32At cecBs 0 = cec2Magic := UInt32.toBitVec_inj.mp (beq_iff_eq.mp hCMag)
  wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hC64 hmC, ?_⟩
  refine wp_jnz_split (fun hCVer => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hCVerEq : rdU32At cecBs 4 = cec2Version := UInt32.toBitVec_inj.mp (beq_iff_eq.mp hCVer)
  wa_step_straight
  refine ⟨_, loadVal_u32_At_zero (by omega) hW64 hmW, ?_⟩
  refine wp_jnz_split (fun hWMag => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hWMagEq : rdU32At witBs 0 = mww1Magic := UInt32.toBitVec_inj.mp (beq_iff_eq.mp hWMag)
  wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hC64 hmC, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hC64 hmC, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) hC64 hmC, ?_⟩
  simp only [extuw_toBitVec]
  let nPi := (rdU32At cecBs 8).toNat; let nG := (rdU32At cecBs 12).toNat
  let nO := (rdU32At cecBs 16).toNat
  have hnPiLt : nPi < 2 ^ 32 := (rdU32At cecBs 8).toNat_lt
  have hnGLt : nG < 2 ^ 32 := (rdU32At cecBs 12).toNat_lt
  have hnOLt : nO < 2 ^ 32 := (rdU32At cecBs 16).toNat_lt
  rw [bv64_ofNat_add_lit nPi 1 (by omega), bv64_ofNat_add (by omega : nPi + 1 + nG < 2 ^ 64),
    bv64_ult_lit (by omega) (by decide)]
  refine wp_jnz_split (fun hNOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hCTot : nPi + 1 + nG < cecMaxNodes := of_decide_eq_true hNOk
  wa_step_straight; rw [bv64_lit_ule (by decide) (by omega)]
  refine wp_jnz_split (fun hOPos => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hCOPos : 1 ≤ nO := of_decide_eq_true hOPos
  wa_step_straight; rw [bv64_ule_lit (by omega) (by decide)]
  refine wp_jnz_split (fun hOBd => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hCOBd : nO ≤ cecMaxOut := of_decide_eq_true hOBd
  wa_step_straight
  rw [bv64_8mul_toNat (by omega : nG < 2 ^ 64), bv64_8mul_toNat (by omega : nO < 2 ^ 64),
    bv64_lit_add_ofNat 20 (8 * nG) (by omega),
    bv64_ofNat_add (by omega : 20 + 8 * nG + 8 * nO < 2 ^ 64)]
  refine wp_jnz_eq_split (fun hCLenOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hCLen : cecBs.length = 20 + 8 * nG + 8 * nO :=
    (bv64_ofNat_eq_iff hcLt64 (by omega)).mp hCLenOk
  have hCecWf : CecBufWf cecBs :=
    ⟨hC20, hC64, hCMagEq, hCVerEq, hCTot, hCOPos, hCOBd, hCLen⟩
  wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hP64 hmP, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let nFns := (rdU32At witBs 4).toNat
  have hpFnsLt : (rdU32At pkgBs 8).toNat < 2 ^ 32 := (rdU32At pkgBs 8).toNat_lt
  have hnFnsLt : nFns < 2 ^ 32 := (rdU32At witBs 4).toNat_lt
  refine wp_jnz_eq_split (fun hFnEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hNFnsEq : (rdU32At pkgBs 8).toNat = nFns :=
    (bv64_ofNat_eq_iff (by omega) (by omega)).mp hFnEq
  wa_step_straight; rw [bv64_lit_ule (by decide) (by omega)]
  refine wp_jnz_split (fun hFnPos => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hFnsPos : 1 ≤ nFns := of_decide_eq_true hFnPos
  wa_step_straight; rw [bv64_ult_lit (by omega) (by decide)]
  refine wp_jnz_split (fun hFnBd => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hFnsBd : nFns < 0x1000000 := of_decide_eq_true hFnBd
  wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let nFr := (rdU32At witBs 8).toNat
  have hnFrLt : nFr < 2 ^ 32 := (rdU32At witBs 8).toNat_lt
  rw [bv64_lit_ule (by decide) (by omega)]
  refine wp_jnz_split (fun hFrP => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hFrPos : 1 ≤ nFr := of_decide_eq_true hFrP
  wa_step_straight; rw [bv64_ult_lit (by omega) (by decide)]
  refine wp_jnz_split (fun hFrB => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hFrBd : nFr < 0x1000000 := of_decide_eq_true hFrB
  wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let nSl := (rdU32At witBs 12).toNat
  have hnSlLt : nSl < 2 ^ 32 := (rdU32At witBs 12).toNat_lt
  rw [bv64_ult_lit (by omega) (by decide)]
  refine wp_jnz_split (fun hSlB => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hSlBd : nSl < 0x10000000 := of_decide_eq_true hSlB
  wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let nSL := (rdU32At witBs 16).toNat
  have hnSLLt : nSL < 2 ^ 32 := (rdU32At witBs 16).toNat_lt
  rw [bv64_ult_lit (by omega) (by decide)]
  refine wp_jnz_split (fun hSLB => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hSLBd : nSL < 0x20000000 := of_decide_eq_true hSLB
  wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 20) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let nAux := (rdU32At witBs 20).toNat
  have hnAuxLt : nAux < 2 ^ 32 := (rdU32At witBs 20).toNat_lt
  rw [bv64_ult_lit (by omega) (by decide)]
  refine wp_jnz_split (fun hAxB => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hAxBd : nAux < 0x20000000 := of_decide_eq_true hAxB
  wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 24) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 28) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let nPo := (rdU32At witBs 24).toNat; let nFl := (rdU32At witBs 28).toNat
  have hnPoLt : nPo < 2 ^ 32 := (rdU32At witBs 24).toNat_lt
  have hnFlLt : nFl < 2 ^ 32 := (rdU32At witBs 28).toNat_lt
  rw [bv64_ofNat_add (by omega : nPo + nFl < 2 ^ 64)]
  refine wp_jnz_eq_split (fun hOEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hOutSum : nPo + nFl = nO := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hOEq
  wa_step_straight
  have hMaxO : cecMaxOut = 1048576 := rfl
  rw [bv64_ofNat_add (by omega : nFns + nFr < 2 ^ 64),
    bv64_8mul_toNat (by omega : nFns + nFr < 2 ^ 64),
    bv64_lit_add_ofNat 40 (8 * (nFns + nFr)) (by omega),
    bv64_mul_lit nSl 12 (by omega) (by omega) (by decide), show nSl * 12 = 12 * nSl by omega,
    bv64_ofNat_add (by omega : 40 + 8 * (nFns + nFr) + 12 * nSl < 2 ^ 64),
    bv64_ofNat_add (by omega : nSL + nAux < 2 ^ 64),
    bv64_ofNat_add (by omega : nSL + nAux + (nPo + nFl) < 2 ^ 64),
    show (BitVec.ofNat 64 (nSL + nAux + (nPo + nFl)) <<< 2) =
        BitVec.ofNat 64 (4 * (nSL + nAux + (nPo + nFl))) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := nSL + nAux + (nPo + nFl)) (s := 2) (by omega),
    bv64_ofNat_add (by omega :
      40 + 8 * (nFns + nFr) + 12 * nSl + 4 * (nSL + nAux + (nPo + nFl)) < 2 ^ 64)]
  refine wp_jnz_eq_split (fun hWLenOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hWLen : witBs.length = mwwTotalBytes nFns nFr nSl nSL nAux nPo nFl := by
    have := (bv64_ofNat_eq_iff hwLt64 (by omega)).mp hWLenOk
    simp only [mwwTotalBytes, mwwRmapOff, mwwPoIdxOff, mwwAuxOff, mwwSlotLitsOff,
      mwwSlotMetaOff, mwwFrameMetaOff]; omega
  have hMww : MwwBufWf pkgBs cecBs witBs :=
    ⟨hP12, hP64, hPMagEq, hPVerEq, hW40, hW64, hWMagEq, hNFnsEq, hFnsPos, hFnsBd,
      hFrPos, hFrBd, hSlBd, hSLBd, hAxBd, hOutSum, hWLen⟩
  refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ CecTopoWfRaw cecBs)))
    (hCecWfFn (cec, ()) m _ X ⟨cecBs, _, hCecWf, hmC, fun rc h => ⟨rfl, h⟩⟩)
    fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => ?_
  rcases hm1 with rfl; wa_step_straight
  rcases hrc1 with rfl | ⟨rfl, hCecTopo⟩
  · refine wp_jnz_eq_split (fun _ => by t_wp_unfold; exact hRet0) (fun h => absurd rfl h)
  · refine wp_jnz_eq_split (fun h => absurd h (by decide)) (fun _ => ?_)
    refine stepCall (fun (rc,
      ()) m2 => m = m2 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ PkgTableOkRaw pkgBs witBs)))
      (hPkgTabFn (pkg, BitVec.ofNat 64 pkgBs.length, wit, ()) m _ X
        ⟨pkgBs, cecBs, witBs, _, hMww, hpLt64, rfl, hmPW, fun rc h => ⟨rfl, h⟩⟩)
      fun ⟨rc2, ⟨⟩⟩ m2 ⟨hm2, hrc2⟩ => ?_
    rcases hm2 with rfl; wa_step_straight
    rcases hrc2 with rfl | ⟨rfl, hPkgTab⟩
    · refine wp_jnz_eq_split (fun _ => by t_wp_unfold; exact hRet0) (fun h => absurd rfl h)
    · refine wp_jnz_eq_split (fun h => absurd h (by decide)) (fun _ => ?_)
      refine wp_loop_break_group
        (fun () mEnd => m = mEnd ∧ ∀ fr < nFr, FramePost pkgBs cecBs witBs fr)
        (fun rem (frV, ()) mL =>
          ∃ fr : Nat, fr < nFr ∧ rem = nFr - fr ∧ frV = BitVec.ofNat 64 fr ∧ m = mL ∧
          ∀ fr' < fr, FramePost pkgBs cecBs witBs fr')
        (fun _ () mEnd ⟨hmEnd, hAllFr⟩ => by
          rcases hmEnd with rfl; dsimp only [Blocks.get_here]
          refine stepCall (fun (rc, ()) m3 => m = m3 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
              ModWordMiterRawOk pkgBs cecBs witBs)))
            (hRootIoFn (pkg, cec, wit, ()) m _ X ⟨pkgBs, cecBs, witBs, R, hCecWf, hMww, hPkgTab,
              hAllFr, hm, fun rc h => ⟨rfl, by
                rcases h with rfl | ⟨rfl, hRootIo⟩
                · exact Or.inl rfl
                · right; exact ⟨rfl, hCecWf, hCecTopo, hMww, hPkgTab,
                    (fun g hA hSz hNd fr hfr => hAllFr fr hfr g hA hSz hNd), hRootIo⟩⟩⟩)
            fun ⟨rc3, ⟨⟩⟩ m3 ⟨hm3, hrc3⟩ => by rcases hm3 with rfl; t_wp_unfold; exact hQ rc3 hrc3)
        ?_
        (fun _ L _ hL => by
          t_wp_unfold; exact hL nFr (0, ()) m ⟨0, hFrPos, by omega, rfl, rfl, fun _ h => nomatch h⟩)
      rintro B L rem ⟨frV, ⟨⟩⟩ mL hB hL ⟨fr, hfrLt, hrem, rfl, rfl, hPrevFr⟩
      dsimp only [Blocks.get_here]
      refine stepCall (fun (rc,
        ()) m3 => m = m3 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ FramePost pkgBs cecBs witBs fr)))
        (hFrameFn (pkg, cec, wit, BitVec.ofNat 64 fr, ()) m _ X
          ⟨pkgBs, cecBs, witBs, fr, R, hCecWf, hMww, hPkgTab, hfrLt, hPrevFr, rfl, hm,
            fun rc h => ⟨rfl, h⟩⟩)
        fun ⟨rc3, ⟨⟩⟩ m3 ⟨hm3, hrc3⟩ => ?_
      rcases hm3 with rfl; wa_step_straight
      rcases hrc3 with rfl | ⟨rfl, hFrOk⟩
      · refine wp_jnz_eq_split (fun _ => by t_wp_unfold; exact hRet0) (fun h => absurd rfl h)
      · refine wp_jnz_eq_split (fun h => absurd h (by decide)) (fun _ => ?_)
        wa_step_straight
        rw [bv64_ofNat_add_lit fr 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
        refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
        · exact hL (nFr - (fr + 1)) _ m (by omega)
            ⟨fr + 1, of_decide_eq_true hMore, rfl, rfl, rfl, fun fr' hlt => by
              by_cases h' : fr' < fr
              · exact hPrevFr fr' h'
              · have heq : fr' = fr := by omega
                subst heq; exact hFrOk⟩
        · have hfrEnd : fr + 1 = nFr := by have := of_decide_eq_false hDone; omega
          exact hB () m ⟨rfl, fun fr' hlt => by
            by_cases h' : fr' < fr
            · exact hPrevFr fr' h'
            · have heq : fr' = fr := by omega
              subst heq; exact hFrOk⟩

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
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mwCheckRootPoSpec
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
