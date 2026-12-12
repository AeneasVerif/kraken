/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_check_base_recs
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd8
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd32
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# WP Soundness Proof for `vg_check_base_recs` (`Vibesat.Proofs.XorGaussWasm.vg_check_base_recs`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

/-! ## 1. Carved `SearchPrepMem` & Spec Call Adapters -/

private abbrev BaseRecsCarvedMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array64 (hp - 2304#64) ext ⋆
    ArrSet h (preprocessArrs.erase .values) vs ⋆ swpSchedRegion h

fc_unfold BaseRecsCarvedMem

private def BaseRecsMemInv (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (memBase : BitVec 64) (R : Mem 64 → Prop)
    (w : List UInt8) (m : Mem 64) : Prop :=
  (BaseRecsCarvedMem hp h ext vs ⋆ bytes memBase w ⋆ R) m

private theorem baseRecsCarvedMem_eq (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    SearchPrepMem hp h ext vs = BaseRecsCarvedMem hp h ext vs := by
  unfold SearchPrepMem
  rw [ArrSet.extract (a := .values) preprocessArrs_has_values]
  simp only [arrset_simp]
  funext m; apply propext
  dsimp only [BaseRecsCarvedMem]
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem base_load_vals {hp memBase : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {w : List UInt8} {m : Mem 64} {idx : BitVec 64}
    (hi : idx.toNat < vs.values.length) (hm : BaseRecsMemInv hp h ext vs memBase R w m) :
    loadVal m i8 (h.values + idx) = some (vs.values[idx.toNat]'hi) := by
  have hm1 : (array (t := i8) h.values vs.values ⋆
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.erase .values) vs ⋆ swpSchedRegion h ⋆
        bytes memBase w ⋆ R)) m := by
    dsimp only [BaseRecsMemInv, BaseRecsCarvedMem] at hm; exact sep_cast hm (by ac_rfl)
  obtain ⟨v, hld, heq⟩ := load_array_step (t := i8)
    (Q := fun v => v = vs.values[idx.toNat]'hi) h.values idx.toNat (by decide) hi hm1
    (by rw [show i8.bytes * idx.toNat = idx.toNat from Nat.one_mul _, BitVec.ofNat_toNat])
    rfl
  rwa [heq] at hld

private theorem base_store_rowOk {hp memBase : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {w : List UInt8} {m : Mem 64} {rowOkOff : Nat}
    {b : BitVec 64} (v : BitVec 8)
    (hoff : rowOkOff + b.toNat < w.length) (hro64 : rowOkOff + b.toNat < 2 ^ 64)
    (hlen : w.length ≤ 2 ^ 64) (hm : BaseRecsMemInv hp h ext vs memBase R w m) :
    let addr := (memBase + BitVec.ofNat 64 rowOkOff) + b
    storeOk m i8 addr ∧
      BaseRecsMemInv hp h ext vs memBase R (w.set (rowOkOff + b.toNat) (UInt8.ofBitVec v))
        (storeMem m i8 addr v) := by
  have hm1 : (bytes memBase w ⋆ (BaseRecsCarvedMem hp h ext vs ⋆ R)) m := by
    dsimp only [BaseRecsMemInv] at hm; exact sep_cast hm (by ac_rfl)
  have haddr : (memBase + BitVec.ofNat 64 rowOkOff) + b =
      memBase + BitVec.ofNat 64 (rowOkOff + b.toNat) := by
    rw [BitVec.add_assoc, bv64_add_nat_eq]
  have hoff_nat : (BitVec.ofNat 64 (rowOkOff + b.toNat)).toNat = rowOkOff + b.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hro64]
  obtain ⟨hsok, hmSt⟩ := store_bytes_u8_bv (base := memBase)
    (off := BitVec.ofNat 64 (rowOkOff + b.toNat)) (bs := w) v
    (by rw [hoff_nat]; omega) hlen hm1
  rw [hoff_nat, list_splice1_eq_set w (rowOkOff + b.toNat) (UInt8.ofBitVec v) hoff] at hmSt
  rw [haddr]
  refine ⟨hsok, ?_⟩
  dsimp only [BaseRecsMemInv]
  exact sep_cast hmSt (by ac_rfl)

private theorem base_lt_of_ult_true {w : Nat} {a b : BitVec w} (h : BitVec.ult a b = true) :
    a.toNat < b.toNat := by
  simpa only [BitVec.ult, decide_eq_true_eq] using h

private theorem base_lt_of_ule_false {w : Nat} {a b : BitVec w} (h : BitVec.ule b a = false) :
    a.toNat < b.toNat := by
  simpa only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le] using h

private theorem base_le_of_ult_false {w : Nat} {a b : BitVec w} (h : BitVec.ult a b = false) :
    b.toNat ≤ a.toNat := by
  simpa only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] using h

private theorem baseRecsMemInv_restore {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {memBase : BitVec 64} {R : Mem 64 → Prop} {w : List UInt8} {m : Mem 64}
    (hm : BaseRecsMemInv hp h ext vs memBase R w m) :
    (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase w ⋆ R) m := by
  rw [baseRecsCarvedMem_eq]
  unfold wasmMemBytes; exact hm

private theorem base_vg_rd8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase off : BitVec 64} {R : Mem 64 → Prop} {w : List UInt8} {m' : Mem 64}
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec) (hoff : off.toNat + 1 ≤ w.length)
    (hw64 : w.length < 2 ^ 64)
    (hm : BaseRecsMemInv hp h ext vs memBase R w m')
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (rdU8 w off.toNat).toNat, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) "vg_rd8" (Arg.var memBase, Arg.var off, ()) k) m' :=
  wasm_vg_rd8 hRd8 hoff hw64 (P := BaseRecsCarvedMem hp h ext vs) hm hk

private theorem base_vg_rd32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase off : BitVec 64} {R : Mem 64 → Prop} {w : List UInt8} {m' : Mem 64}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec) (hoff : off.toNat + 4 ≤ w.length)
    (hw64 : w.length < 2 ^ 64)
    (hm : BaseRecsMemInv hp h ext vs memBase R w m')
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (rdU32At w off.toNat, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) "vg_rd32" (Arg.var memBase, Arg.var off, ()) k) m' :=
  wasm_vg_rd32 hRd32 hoff hw64 (P := BaseRecsCarvedMem hp h ext vs) hm hk

/-! ## 2. Pure Byte-List, BitVec & F2 Soundness Helpers -/

private theorem base_recs_unit_sound {F0 F_cur hp h ext vs}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    {v0 : Nat} (hv0 : v0 < h.cur_vars.toNat)
    {rhs : BitVec 8} (hrhs : rhs.toNat ≤ 1)
    (hslt : (vs.values[2 * v0 + (rhs.toNat ^^^ 1)]?.getD 0#8).slt 0#8 = false)
    (hne : vs.values[2 * v0 + (rhs.toNat ^^^ 1)]?.getD 0#8 ≠ 0#8) :
    XorVarsSound (cnfOfClauses F_cur) [v0] (rhs == 1#8) := by
  have hWi := hx.inv.witness
  have hcl0 : h.cur_level.toNat = 0 := by rw [hx.level0]; rfl
  rcases (by omega : rhs.toNat = 0 ∨ rhs.toNat = 1) with hr0 | hr1
  · have hl : 2 * v0 + 1 < 2 * h.cur_vars.toNat := by omega
    have hval1 : vs.values[2 * v0 + 1]?.getD 0#8 = 1#8 := by
      rcases hWi.vals_domain _ hl with h0 | h1 | h255
      · simp [hr0] at hne; exact absurd h0 hne
      · exact h1
      · simp [hr0] at hslt; rw [h255] at hslt; simp at hslt
    have hlvl0 : (vs.level[(2 * v0 + 1) / 2]?.getD 0#32).toNat = 0 := by
      have := hWi.vals_lvl_le _ hl hval1; omega
    have hent := hWi.vals_level0_sound _ hl hval1 hlvl0
    have hrb : (rhs == 1#8) = false :=
      beq_eq_false_iff_ne.mpr fun heq => by subst heq; cases hr0
    rw [hrb]
    intro α hα
    have hc := (CNF.entails_clause_def.mp hent) α hα
    rw [← clauseEvalVal_iff] at hc
    simp [clauseEvalVal, evalLitVal, litVar, litSign] at hc ⊢
    simpa [show (2 * v0 + 1) / 2 = v0 by omega] using hc
  · have hl : 2 * v0 < 2 * h.cur_vars.toNat := by omega
    have hval1 : vs.values[2 * v0]?.getD 0#8 = 1#8 := by
      rcases hWi.vals_domain _ hl with h0 | h1 | h255
      · simp [hr1] at hne; exact absurd h0 hne
      · exact h1
      · simp [hr1] at hslt; rw [h255] at hslt; simp at hslt
    have hlvl0 : (vs.level[(2 * v0) / 2]?.getD 0#32).toNat = 0 := by
      have := hWi.vals_lvl_le _ hl hval1; omega
    have hent := hWi.vals_level0_sound _ hl hval1 hlvl0
    have hrb : rhs = 1#8 := BitVec.eq_of_toNat_eq (by simpa using hr1)
    rw [hrb]; simp only [beq_self_eq_true]
    intro α hα
    have hc := (CNF.entails_clause_def.mp hent) α hα
    rw [← clauseEvalVal_iff] at hc
    simp [clauseEvalVal, evalLitVal, litVar, litSign] at hc ⊢
    exact hc

private theorem base_rec_wf_congr {w1 w2 : List UInt8} {baseOff bound curVars b : Nat}
    {vals : List (BitVec 8)}
    (h : ∀ i < bound, w1[i]? = w2[i]?) (hbound : baseOff + 32 * b + 32 ≤ bound)
    (hwf : BaseRecWf w2 baseOff curVars vals b) :
    BaseRecWf w1 baseOff curVars vals b ∧
      baseRecKind w1 baseOff b = baseRecKind w2 baseOff b ∧
      baseRecK w1 baseOff b = baseRecK w2 baseOff b ∧
      baseRecRhs w1 baseOff b = baseRecRhs w2 baseOff b ∧
      baseRecVars w1 baseOff b = baseRecVars w2 baseOff b := by
  have hknd : baseRecKind w1 baseOff b = baseRecKind w2 baseOff b := by
    simp [baseRecKind, rdU8_eq_of_lt h (by omega : baseOff + 32 * b < bound)]
  have hk : baseRecK w1 baseOff b = baseRecK w2 baseOff b := by
    simp [baseRecK, rdU8_eq_of_lt h (by omega : baseOff + 32 * b + 1 < bound)]
  have hrhs : baseRecRhs w1 baseOff b = baseRecRhs w2 baseOff b := by
    simp [baseRecRhs, rdU8_eq_of_lt h (by omega : baseOff + 32 * b + 2 < bound)]
  have hk5 : baseRecK w2 baseOff b ≤ 5 := by
    rcases hwf with ⟨_, hw⟩
    split at hw
    · omega
    · rcases hw.1 with ⟨_, h2⟩ | ⟨_, _, h5⟩ <;> omega
  have hvars : baseRecVars w1 baseOff b = baseRecVars w2 baseOff b := by
    simp only [baseRecVars, show (rdU8 w1 (baseOff + 32 * b + 1)).toNat = baseRecK w1 baseOff b
      from rfl, hk]
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    have hkt : baseRecK w2 baseOff b ≤ 5 := hk5
    rw [rdU32At_eq_of_lt h (by omega)]
  have hwf1 : BaseRecWf w1 baseOff curVars vals b := by
    unfold BaseRecWf at hwf ⊢
    dsimp only at hwf ⊢
    rw [hknd, hk, hrhs, hvars]
    by_cases hk1 : baseRecKind w2 baseOff b = 1
    · rw [ite_eq_left hk1] at hwf ⊢
      simpa [rdU32At_eq_of_lt h (by omega : baseOff + 32 * b + 12 + 4 ≤ bound)] using hwf
    · rw [ite_eq_right hk1] at hwf ⊢
      exact hwf
  exact ⟨hwf1, hknd, hk, hrhs, hvars⟩

private theorem base_recs_set_checked {wmem : List UInt8} {baseOff rowOkOff nBase b : Nat}
    {F_cur : List (List Nat)} {curVars : Nat} {vals : List (BitVec 8)} {v : BitVec 8}
    (hbn : b < nBase) (hbnd1 : baseOff + 32 * nBase ≤ rowOkOff)
    (hlen : rowOkOff + b < wmem.length)
    (hchk : BaseRecsChecked wmem baseOff rowOkOff b F_cur curVars vals)
    (hwf : BaseRecWf wmem baseOff curVars vals b)
    (hunit : baseRecKind wmem baseOff b = 1 →
      v = 1#8 ∧ XorVarsSound (cnfOfClauses F_cur) (baseRecVars wmem baseOff b)
        (baseRecRhs wmem baseOff b == 1#8))
    (hother : baseRecKind wmem baseOff b ≠ 1 → v = 0#8) :
    BaseRecsChecked (wmem.set (rowOkOff + b) (UInt8.ofBitVec v))
      baseOff rowOkOff (b + 1) F_cur curVars vals := by
  let w' := wmem.set (rowOkOff + b) (UInt8.ofBitVec v)
  have hlt : ∀ i < rowOkOff, w'[i]? = wmem[i]? := by
    intro i hi; simp [w', List.getElem?_set_ne (by omega : rowOkOff + b ≠ i)]
  intro j hj
  have hjb : baseOff + 32 * j + 32 ≤ rowOkOff := by omega
  by_cases hjeq : j < b
  · obtain ⟨hwf0, hok1, hok2⟩ := hchk j hjeq
    obtain ⟨hwf1, hknd, _, hrhs, hvars⟩ := base_rec_wf_congr hlt hjb hwf0
    have hrd : rdU8 w' (rowOkOff + j) = rdU8 wmem (rowOkOff + j) := by
      simp [rdU8, w', List.getElem?_set_ne (by omega : rowOkOff + b ≠ rowOkOff + j)]
    refine ⟨hwf1, fun h1 => ?_, fun hne => ?_⟩
    · rw [hknd] at h1; rw [hrd, hvars, hrhs]; exact hok1 h1
    · rw [hknd] at hne; rw [hrd]; exact hok2 hne
  · have hjb' : j = b := by omega
    subst hjb'
    obtain ⟨hwf1, hknd, _, hrhs, hvars⟩ := base_rec_wf_congr hlt hjb hwf
    have hrd : (rdU8 w' (rowOkOff + j)).toNat = v.toNat := by
      simp [rdU8, w', hlen]
    refine ⟨hwf1, fun h1 => ?_, fun hne => ?_⟩
    · rw [hknd] at h1
      obtain ⟨hv, hxs⟩ := hunit h1
      dsimp only [w'] at hvars hrhs
      rw [hv] at hvars hrhs
      rw [hrd, hv, hvars, hrhs]
      exact ⟨rfl, hxs⟩
    · rw [hknd] at hne
      have hv := hother hne
      rw [hrd, hv]; rfl

private theorem bitvec_shl1_or_xor1 (v0 : BitVec 32) (rhs : UInt8)
    (hv0 : v0.toNat < 2 ^ 31) (hrhs : rhs.toNat ≤ 1) :
    (BitVec.setWidth 64 ((v0 <<< 1) ||| (BitVec.ofNat 32 rhs.toNat ^^^ 1))).toNat =
      2 * v0.toNat + (rhs.toNat ^^^ 1) := by wnf_omega

private theorem pairwise_range_snoc {f : Nat → Nat} {k : Nat}
    (hp : List.Pairwise (· < ·) (List.map f (List.range k)))
    (hlt : ∀ t < k, f t < f k) :
    List.Pairwise (· < ·) (List.map f (List.range (k + 1))) := by
  rw [List.range_succ, List.map_append, List.pairwise_append]
  refine ⟨hp, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
  simp only [List.mem_map, List.mem_range, List.mem_singleton] at hx hy
  rcases hx with ⟨t, ht, rfl⟩
  rcases hy with ⟨_, rfl, rfl⟩
  exact hlt t ht

/-! ## 3. Inner Variables-Loop Helper (`baseRecsVarsExpr` & `vg_check_base_recs_vars_wp`) -/

c0_subexpr! baseRecsVarsSub from Part1.vg_check_base_recs_body at [
  letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, body 0, letSkip 1, jnzT,
  letSkip 2, callSkip 1, letSkip 1, callSkip 1, letSkip 1, callSkip 1,
  letSkip 1, jnzF, entry, letSkip 1, jnzF, body 0, body 0, body 0]

private noncomputable abbrev baseRecsVarsExpr (memBase recAddr rowOkAddr : Val i64) (h : FullHdr)
    (b : Val i64) (kVal : Val i32) (jDone : Cont []) : Expr Val Cont [.bool] :=
  baseRecsVarsSub memBase rowOkAddr h.cur_vars h.values b recAddr kVal (jDone, ())

private theorem vg_check_base_recs_vars_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp memBase baseOff b : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {nBase rowOkOff memCap : Nat} {wmem wmem0 : List UInt8}
    {R : Mem 64 → Prop} {ml : Mem 64} {Q : Post [.bool]} {X : XPost} {jDone : Cont []}
    {kVal : BitVec 32}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hbn : b.toNat < nBase) (hn64 : nBase < 2 ^ 64)
    (hwlen : wmem0.length = memCap) (hwlen' : wmem.length = wmem0.length) (hwcap : memCap < 2 ^ 32)
    (hbnd1 : baseOff.toNat + 32 * nBase ≤ rowOkOff) (hbnd2 : rowOkOff + nBase ≤ memCap)
    (hpre : ∀ i < rowOkOff, wmem[i]? = wmem0[i]?)
    (hpostR : ∀ i, rowOkOff + nBase ≤ i → i < memCap → wmem[i]? = wmem0[i]?)
    (hchk : BaseRecsChecked wmem baseOff.toNat rowOkOff b.toNat F_cur h.cur_vars.toNat vs.values)
    (hrhsLe : (rdU8 wmem (baseOff.toNat + 32 * b.toNat + 2)).toNat ≤ 1)
    (hkVal : kVal.toNat = baseRecK wmem baseOff.toNat b.toNat)
    (hknd23 : (baseRecKind wmem baseOff.toNat b.toNat = 2 ∧
        baseRecK wmem baseOff.toNat b.toNat = 2) ∨
      (baseRecKind wmem baseOff.toNat b.toNat = 3 ∧
        2 ≤ baseRecK wmem baseOff.toNat b.toNat ∧ baseRecK wmem baseOff.toNat b.toNat ≤ 5))
    (hm1 : BaseRecsMemInv hp h ext vs memBase R wmem ml)
    (hFail : Q (false, ()) ml)
    (hjDone : ∀ wmem' ml', wmem'.length = wmem.length →
      (∀ i < rowOkOff, wmem'[i]? = wmem0[i]?) →
      (∀ i, rowOkOff + nBase ≤ i → i < memCap → wmem'[i]? = wmem0[i]?) →
      BaseRecsChecked wmem' baseOff.toNat rowOkOff (b.toNat + 1) F_cur h.cur_vars.toNat vs.values →
      BaseRecsMemInv hp h ext vs memBase R wmem' ml' → jDone () ml') :
    wp Γ Q X (baseRecsVarsExpr memBase (baseOff + b * 32) (memBase + BitVec.ofNat 64 rowOkOff)
      h b kVal jDone) ml := by
  have _hn64 := hn64
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hx.bounds.dense.cur_vars_le
  have hmv_lt : h.max_vars.toNat < 2 * dimacsBound := hx.bounds.dense.max_vars_lt
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hx.lens .values (by decide)
  let kNat := baseRecK wmem baseOff.toNat b.toNat
  have hk5 : kNat ≤ 5 := by rcases hknd23 with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
  have hw64 : wmem.length < 2 ^ 64 := by omega
  have hrec_eq : (baseOff + b * 32).toNat = baseOff.toNat + 32 * b.toNat :=
    bv64_rec_eq baseOff b (by omega)
  let fVar : Nat → Nat := fun t => (rdU32At wmem (baseOff.toNat + 32 * b.toNat + 12 + 4 * t)).toNat
  let VInv : Tup Val [i32, i32] → Mem 64 → Prop := fun (prev, t, ()) mlv =>
    mlv = ml ∧ t.toNat ≤ kNat ∧
    (0 < t.toNat → prev = rdU32At wmem (baseOff.toNat + 32 * b.toNat + 12 + 4 * (t.toNat - 1))) ∧
    List.Pairwise (· < ·) (List.map fVar (List.range t.toNat)) ∧
    ∀ s < t.toNat, fVar s < h.cur_vars.toNat ∧ vs.values[2 * fVar s]?.getD 0#8 = 0#8
  dsimp only [baseRecsVarsExpr]
  refine wp_loop_inv VInv (fun (_, t, ()) _ => kNat - t.toNat) ?_ ?_
  · intro _ hLoopV
    t_wp_unfold
    exact hLoopV (0#32, 0#32, ()) ml
      ⟨rfl, Nat.zero_le _, fun h => absurd h (by simp), by simp, fun _ hs => by cases hs⟩
  · rintro _ ⟨prev, t, ⟨⟩⟩ mlv ⟨rfl, ht_le, hprev_eq, hpw, hv_ok⟩ hLoopV
    peel_blocks
    t_wp_unfold
    refine ⟨fun ht_lt => ?_, fun ht_ge => ?_⟩
    · have htn : t.toNat < kNat := by
        have hlt := base_lt_of_ult_true ht_lt
        omega
      have hoff : (baseOff + b * 32 + 12 + BitVec.setWidth 64 t * 4).toNat =
          baseOff.toNat + 32 * b.toNat + 12 + 4 * t.toNat := by wnf_omega
      refine base_vg_rd32 hRd32 (by rw [hoff]; omega) hw64 hm1 ?_
      rw [hoff]
      let vj := rdU32At wmem (baseOff.toNat + 32 * b.toNat + 12 + 4 * t.toNat)
      t_wp_unfold
      refine ⟨fun _ => hFail, fun hvj_ult => ?_⟩
      have hvj_lt : vj.toNat < h.cur_vars.toNat := by
        have hlt := base_lt_of_ule_false hvj_ult
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans vj.isLt (by decide))] at hlt
        exact hlt
      refine wp_join_group (fun (_ : Tup Val []) ml_j =>
        ml_j = mlv ∧ List.Pairwise (· < ·) (List.map fVar (List.range (t.toNat + 1))) ∧
        ∀ s < t.toNat + 1, fVar s < h.cur_vars.toNat ∧
          (s < t.toNat → vs.values[2 * fVar s]?.getD 0#8 = 0#8)) ?_ ?_
      · rintro _ _ ml_j ⟨hml_j, hpw1, hv_ok1⟩
        subst ml_j
        have hvj64 : (BitVec.setWidth 64 vj <<< (1 : Nat)).toNat = 2 * vj.toNat := by
          have hdim : dimacsBound = 2 ^ 28 := rfl
          dsimp only [vj] at *; wnf_omega
        have hvals_in : (BitVec.setWidth 64 vj <<< (1 : Nat)).toNat < vs.values.length := by
          rw [hvj64, hvals_len]; omega
        have hld_v := base_load_vals hvals_in hm1
        have ht_inc : (t + 1).toNat = t.toNat + 1 := by wnf_omega
        t_wp_unfold
        refine ⟨_, hld_v, fun _ => hFail, fun hse_eq => ?_⟩
        have hv2_eq : vs.values[2 * vj.toNat]?.getD 0#8 = 0#8 := by
          have hse : BitVec.signExtend 32 (vs.values[2 * vj.toNat]'(by omega)) = 0#32 := by
            have hidx : (BitVec.setWidth 64 vj <<< 1).toNat = 2 * vj.toNat := hvj64
            simp only [hidx] at hse_eq
            exact hse_eq.trans (by decide)
          have h8 : vs.values[2 * vj.toNat]'(by omega) = 0#8 := by
            have hdom := hx.inv.witness.vals_domain (2 * vj.toNat) (by omega)
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hdom
            rcases hdom with h0v | h1v | h255v
            · exact h0v
            · rw [h1v] at hse; cases hse
            · rw [h255v] at hse; cases hse
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some, h8]
        refine hLoopV (vj, t + 1, ()) mlv (by dsimp only; rw [ht_inc]; omega) ⟨rfl, ?_, ?_, ?_, ?_⟩
        · rw [ht_inc]; omega
        · intro _; rw [ht_inc]; rfl
        · rw [ht_inc]; exact hpw1
        · intro s hs; rw [ht_inc] at hs
          rcases hv_ok1 s hs with ⟨hs_lt, hs_old⟩
          refine ⟨hs_lt, ?_⟩
          by_cases hst : s = t.toNat
          · subst hst; exact hv2_eq
          · exact hs_old (by omega)
      · intro JsV hJoinV
        t_wp_unfold
        refine ⟨fun hpos => ?_, fun hz => ?_⟩
        · refine ⟨fun _ => hFail, fun hprev_lt => ?_⟩
          have ht_pos : 0 < t.toNat := base_lt_of_ult_true hpos
          have hlt_all : ∀ s < t.toNat, fVar s < fVar t.toNat := by
            intro s hs
            have hpeq := hprev_eq ht_pos
            have hpv : prev.toNat < vj.toNat := base_lt_of_ule_false hprev_lt
            rw [hpeq] at hpv
            by_cases hsl : s = t.toNat - 1
            · subst hsl; exact hpv
            · have hpwg := List.pairwise_iff_getElem.mp hpw
              have hmem := hpwg s (t.toNat - 1) (by simp; omega) (by simp; omega) (by omega)
              simp only [List.getElem_map, List.getElem_range] at hmem
              exact Nat.lt_trans hmem hpv
          exact hJoinV () mlv
            ⟨rfl, pairwise_range_snoc hpw hlt_all, fun s hs => by
              by_cases hst : s = t.toNat
              · subst hst; exact ⟨hvj_lt, fun h => by omega⟩
              · have := hv_ok s (by omega)
                exact ⟨this.1, fun _ => this.2⟩⟩
        · have ht0 : t.toNat = 0 := by
            have hn : ¬ (0 : BitVec 32).toNat < t.toNat := by
              simpa only [BitVec.ult, decide_eq_false_iff_not] using hz
            rw [show (0 : BitVec 32).toNat = 0 from rfl] at hn
            omega
          have hvj0 : fVar 0 < h.cur_vars.toNat := by simpa [fVar, ht0, vj] using hvj_lt
          refine hJoinV () mlv (by
            rw [ht0]
            refine ⟨rfl, by simp [fVar], fun s hs => ?_⟩
            have hs0 : s = 0 := by omega
            subst hs0; exact ⟨hvj0, fun h => by omega⟩)
    · have hteq : t.toNat = kNat := by
        have hn : ¬ t.toNat < kVal.toNat := by
          simpa only [BitVec.ult, decide_eq_false_iff_not] using ht_ge
        omega
      have hro_in : rowOkOff + b.toNat < wmem.length := by omega
      have hro64 : rowOkOff + b.toNat < 2 ^ 64 := by omega
      obtain ⟨hsok, hmSt⟩ := base_store_rowOk 0#8 hro_in hro64 (by omega) hm1
      refine ⟨hsok, ?_⟩
      have hkndne1 : baseRecKind wmem baseOff.toNat b.toNat ≠ 1 := by
        rcases hknd23 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hwf : BaseRecWf wmem baseOff.toNat h.cur_vars.toNat vs.values b.toNat := by
        unfold BaseRecWf; dsimp only
        rw [ite_eq_right hkndne1]
        refine ⟨?_, ?_, ?_, fun v hv => ?_⟩
        · simpa [baseRecRhs] using hrhsLe
        · rcases hknd23 with ⟨h2, hk2⟩ | ⟨h3, hk2, hk5'⟩
          · exact Or.inl ⟨h2, hk2⟩
          · exact Or.inr ⟨h3, hk2, hk5'⟩
        · simpa [baseRecVars, baseRecK, kNat, fVar, hteq] using hpw
        · simp only [baseRecVars, List.mem_map, List.mem_range] at hv
          rcases hv with ⟨s, hs, rfl⟩
          exact hv_ok s (by rw [hteq]; exact hs)
      have hchk' := base_recs_set_checked hbn hbnd1 hro_in hchk hwf
        (fun hk1 => absurd hk1 hkndne1) (fun _ => rfl)
      exact hjDone _ _ (by simp [List.length_set])
        (fun i hi => by
          rw [List.getElem?_set_ne (by omega : rowOkOff + b.toNat ≠ i)]; exact hpre i hi)
        (fun i hi1 hi2 => by
          rw [List.getElem?_set_ne (by omega : rowOkOff + b.toNat ≠ i)]; exact hpostR i hi1 hi2)
        hchk' hmSt

/-! ## 4. WP Soundness Proof (`vg_check_base_recs_wp`) -/

/-- WP soundness proof for `vg_check_base_recs` against `vgCheckBaseRecsSpec`. -/
public theorem vg_check_base_recs_wp (Γ : Env)
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec) :
    ∀ a m Q X, vgCheckBaseRecsSpec a m Q X →
      Func.wp Γ Part1.vg_check_base_recs_body a m Q X := by
  rintro ⟨hp, memBase, baseOff, nBase, rowOkAddr, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, wmem0, memCap, rowOkOff, R,
      hx, hwlen0, hcap, hrc, hbnd1, hbnd2, hm, hPost⟩
  subst hrc
  rw [baseRecsCarvedMem_eq] at hm
  have hm0 : BaseRecsMemInv hp h ext vs memBase R wmem0 m := by
    unfold wasmMemBytes at hm; exact hm
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hx.bounds.dense.cur_vars_le
  have hmv_lt : h.max_vars.toNat < 2 * dimacsBound := hx.bounds.dense.max_vars_lt
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hx.lens .values (by decide)
  unfold Func.wp Part1.vg_check_base_recs_body
  let LoopInv : Tup Val [i64] → Mem 64 → Prop := fun (b, ()) ml =>
    ∃ wmem : List UInt8,
      b.toNat ≤ nBase.toNat ∧
      wmem.length = wmem0.length ∧
      (∀ i < rowOkOff, wmem[i]? = wmem0[i]?) ∧
      (∀ i, rowOkOff + nBase.toNat ≤ i → i < memCap → wmem[i]? = wmem0[i]?) ∧
      BaseRecsChecked wmem baseOff.toNat rowOkOff b.toNat F_cur h.cur_vars.toNat vs.values ∧
      BaseRecsMemInv hp h ext vs memBase R wmem ml
  have hl_cv : loadVal (h.At hp) i64 (hp + 776#64) = some h.cur_vars := by
    have hwp : wp (rs := [i64]) Γ (fun (v, ()) _ => v = h.cur_vars) (fun _ _ _ _ => False)
        (.load i64 (.imm (hp + 776#64)) (fun v => .ret (.var v, ()))) (h.At hp) := by
      have hm' : (Eq (h.At hp) ⋆ emp) (h.At hp) := by rw [sep_emp]
      sym => fsteps; ftactic => rfl
    rw [wp_load, Arg.val_imm] at hwp
    obtain ⟨v, hv, hret⟩ := hwp; rw [wp_ret] at hret
    dsimp only [vals, Arg.val] at hret; exact hret ▸ hv
  have hl_vals : loadVal (h.At hp) i64 (hp + 64#64) = some h.values := by
    have hwp : wp (rs := [i64]) Γ (fun (v, ()) _ => v = h.values) (fun _ _ _ _ => False)
        (.load i64 (.imm (hp + 64#64)) (fun v => .ret (.var v, ()))) (h.At hp) := by
      have hm' : (Eq (h.At hp) ⋆ emp) (h.At hp) := by rw [sep_emp]
      sym => fsteps; ftactic => rfl
    rw [wp_load, Arg.val_imm] at hwp
    obtain ⟨v, hv, hret⟩ := hwp; rw [wp_ret] at hret
    dsimp only [vals, Arg.val] at hret; exact hret ▸ hv
  have hm0_c : (Eq (h.At hp) ⋆ (array (t := i8) h.values vs.values ⋆
      array64 (hp - 2304#64) ext ⋆ ArrSet h (preprocessArrs.erase .values) vs ⋆
      swpSchedRegion h ⋆ bytes memBase wmem0 ⋆ R)) m := by
    dsimp only [BaseRecsMemInv, BaseRecsCarvedMem] at hm0; exact sep_cast hm0 (by ac_rfl)
  t_wp_unfold
  refine ⟨h.cur_vars, loadVal_frame hm0_c hl_cv, h.values, loadVal_frame hm0_c hl_vals, ?_⟩
  refine wp_loop_inv LoopInv (fun (b, ()) _ => nBase.toNat - b.toNat) ?_ ?_
  · intro _ hLoop
    t_wp_unfold
    exact hLoop (0#64, ()) m ⟨wmem0, Nat.zero_le _, rfl, (fun _ _ => rfl), (fun _ _ _ => rfl),
      (fun _ h0 => by cases h0), hm0⟩
  · rintro _ ⟨b, ⟨⟩⟩ ml ⟨wmem, hb_le, hwlen', hpre, hpostR, hchk, hm1⟩ hLoop
    peel_blocks
    t_wp_unfold
    refine ⟨fun hb_lt => ?_, fun hb_ge => ?_⟩
    · have hbn : b.toNat < nBase.toNat := base_lt_of_ult_true hb_lt
      have hw64 : wmem.length < 2 ^ 64 := by omega
      have hrec_eq := bv64_rec_eq baseOff b (by omega)
      refine base_vg_rd8 hRd8 (by rw [hrec_eq]; omega) hw64 hm1 ?_
      rw [hrec_eq]
      t_wp_unfold
      have hrec1 : (baseOff + b * 32 + 1).toNat = baseOff.toNat + 32 * b.toNat + 1 := by
        rw [bv64_add_c _ 1 1 (h := by omega), hrec_eq]
      refine base_vg_rd8 hRd8 (by rw [hrec1]; omega) hw64 hm1 ?_
      rw [hrec1]
      t_wp_unfold
      have hrec2 : (baseOff + b * 32 + 2).toNat = baseOff.toNat + 32 * b.toNat + 2 := by
        rw [bv64_add_c _ 2 2 (h := by omega), hrec_eq]
      refine base_vg_rd8 hRd8 (by rw [hrec2]; omega) hw64 hm1 ?_
      rw [hrec2]
      t_wp_unfold
      refine ⟨fun _ => hPost false wmem ml hwlen' hpre hpostR (fun hf => Bool.noConfusion hf)
          (baseRecsMemInv_restore hm1), fun hrhs_le => ?_⟩
      have hrhsLe : (rdU8 wmem (baseOff.toNat + 32 * b.toNat + 2)).toNat ≤ 1 := by
        have hlt := base_le_of_ult_false hrhs_le
        wnf_omega
      let rhs8 := rdU8 wmem (baseOff.toNat + 32 * b.toNat + 2)
      refine wp_join_group (fun (_ : Tup Val []) ml' =>
        ∃ wmem', wmem'.length = wmem.length ∧
          (∀ i < rowOkOff, wmem'[i]? = wmem0[i]?) ∧
          (∀ i, rowOkOff + nBase.toNat ≤ i → i < memCap → wmem'[i]? = wmem0[i]?) ∧
          BaseRecsChecked wmem' baseOff.toNat rowOkOff (b.toNat + 1) F_cur h.cur_vars.toNat
            vs.values ∧
          BaseRecsMemInv hp h ext vs memBase R wmem' ml') ?_ ?_
      · rintro _ _ ml' ⟨wmem', hw', hpre', hpostR', hchk', hm'⟩
        have hb_inc : (b + 1).toNat = b.toNat + 1 := bv64_add_c b 1 1 (h := by omega)
        t_wp_unfold
        refine hLoop (b + 1, ()) ml' (by dsimp only; rw [hb_inc]; omega)
          ⟨wmem', by rw [hb_inc]; omega, hw'.trans hwlen', hpre', hpostR',
            by rw [hb_inc]; exact hchk', hm'⟩
      · intro _ hJoinB
        t_wp_unfold
        refine ⟨fun hkind1 => ?_, fun hkind_ne1 => ?_⟩
        · refine ⟨fun _ => hPost false wmem ml hwlen' hpre hpostR
              (fun hf => Bool.noConfusion hf) (baseRecsMemInv_restore hm1), fun hk_eq1 => ?_⟩
          have hrec12 : (baseOff + b * 32 + 12).toNat = baseOff.toNat + 32 * b.toNat + 12 := by
            rw [bv64_add_c (baseOff + b * 32) 12 12 (h := by omega), hrec_eq]
          refine base_vg_rd32 hRd32 (by rw [hrec12]; omega) hw64 hm1 ?_
          rw [hrec12]
          let v0 := rdU32At wmem (baseOff.toNat + 32 * b.toNat + 12)
          t_wp_unfold
          refine ⟨fun _ => hPost false wmem ml hwlen' hpre hpostR
              (fun hf => Bool.noConfusion hf) (baseRecsMemInv_restore hm1), fun hv0_lt => ?_⟩
          have hv0 : v0.toNat < h.cur_vars.toNat := by
            have hlt := base_lt_of_ule_false hv0_lt
            dsimp only [v0] at *; wnf_omega
          have hv0_31 : v0.toNat < 2 ^ 31 := by
            have hdb : dimacsBound = 2 ^ 28 := rfl
            omega
          have hidx_eq := bitvec_shl1_or_xor1 v0 rhs8 hv0_31 hrhsLe
          have hxor_le : rhs8.toNat ^^^ 1 ≤ 1 := by dsimp only [rhs8]; wnf_omega
          have hlidx : 2 * v0.toNat + (rhs8.toNat ^^^ 1) < vs.values.length := by
            rw [hvals_len]; omega
          have hload_eq : BitVec.setWidth 64 (v0 <<< 1 ||| BitVec.ofNat 32 rhs8.toNat ^^^ 1) =
              BitVec.ofNat 64 (2 * v0.toNat + (rhs8.toNat ^^^ 1)) := by
            apply BitVec.eq_of_toNat_eq; rw [hidx_eq]; wnf_omega
          have hlidx_bv :
              (BitVec.ofNat 64 (2 * v0.toNat + (rhs8.toNat ^^^ 1))).toNat < vs.values.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlidx
          dsimp only [v0, rhs8] at hload_eq
          rw [show (1 : Nat) = 1 from rfl, hload_eq]
          have hld_v := base_load_vals hlidx_bv hm1
          have hro_in : rowOkOff + b.toNat < wmem.length := by omega
          obtain ⟨hsok, hmSt⟩ := base_store_rowOk 1#8 hro_in (by omega) (by omega) hm1
          refine ⟨_, hld_v, fun _ => hPost false wmem ml hwlen' hpre hpostR
              (fun hf => Bool.noConfusion hf) (baseRecsMemInv_restore hm1), fun hsle => ⟨hsok, ?_⟩⟩
          have hknd1 : baseRecKind wmem baseOff.toNat b.toNat = 1 := by
            have htn := congrArg BitVec.toNat hkind1
            rw [bv32_ofNat_u8_toNat] at htn; exact htn
          have hk1 : baseRecK wmem baseOff.toNat b.toNat = 1 := by
            have htn := congrArg BitVec.toNat hk_eq1
            rw [bv32_ofNat_u8_toNat] at htn; exact htn
          have hsle' :
              (BitVec.signExtend 32 vs.values[2 * v0.toNat + (rhs8.toNat ^^^ 1)]).sle 0#32 =
                false := by
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
              (by have := hxor_le; omega : 2 * v0.toNat + (rhs8.toNat ^^^ 1) < 2 ^ 64)] at hsle
            exact hsle
          have hval_eq : vs.values[2 * v0.toNat + (rhs8.toNat ^^^ 1)] = 1#8 := by
            have hdom := hx.inv.witness.vals_domain (2 * v0.toNat + (rhs8.toNat ^^^ 1)) (by
              rcases (by dsimp only [rhs8]; omega : rhs8.toNat = 0 ∨ rhs8.toNat = 1) with hr | hr
              · rw [hr, show (0 ^^^ 1 : Nat) = 1 from rfl]; omega
              · rw [hr, show (1 ^^^ 1 : Nat) = 0 from rfl]; omega)
            rw [List.getElem?_eq_getElem hlidx, Option.getD_some] at hdom
            rcases hdom with h0v | h1v | h255v
            · rw [h0v] at hsle'; simp at hsle'
            · exact h1v
            · rw [h255v] at hsle'; simp at hsle'
          have hslt : (vs.values[2 * v0.toNat + (rhs8.toNat ^^^ 1)]?.getD 0#8).slt 0#8 = false := by
            rw [List.getElem?_eq_getElem hlidx, Option.getD_some, hval_eq]; decide
          have hne : vs.values[2 * v0.toNat + (rhs8.toNat ^^^ 1)]?.getD 0#8 ≠ 0#8 := by
            rw [List.getElem?_eq_getElem hlidx, Option.getD_some, hval_eq]; decide
          have hxs := base_recs_unit_sound hx hv0 hrhsLe hslt hne
          have hrhsEq : baseRecRhs wmem baseOff.toNat b.toNat = rhs8.toBitVec :=
            BitVec.eq_of_toNat_eq (by simp [baseRecRhs, rhs8])
          have hwf : BaseRecWf wmem baseOff.toNat h.cur_vars.toNat vs.values b.toNat := by
            unfold BaseRecWf; dsimp only
            rw [ite_eq_left hknd1, hrhsEq]
            exact ⟨by simpa [rhs8] using hrhsLe, hk1, hv0, by simpa [rhs8] using hslt,
              by simpa [rhs8] using hne⟩
          have hvars1 : baseRecVars wmem baseOff.toNat b.toNat = [v0.toNat] := by
            simp [baseRecVars,
              show (rdU8 wmem (baseOff.toNat + 32 * b.toNat + 1)).toNat = 1 from hk1, v0]
          have hchk' := base_recs_set_checked hbn hbnd1 hro_in hchk hwf
            (fun _ => ⟨rfl, by rw [hvars1, hrhsEq]; exact hxs⟩) (fun hnk => absurd hknd1 hnk)
          exact hJoinB () _ ⟨wmem.set (rowOkOff + b.toNat) (UInt8.ofBitVec 1#8),
            by simp [List.length_set],
            (fun i hi => by
              rw [List.getElem?_set_ne (by omega : rowOkOff + b.toNat ≠ i)]; exact hpre i hi),
            (fun i hi1 hi2 => by
              rw [List.getElem?_set_ne (by omega : rowOkOff + b.toNat ≠ i)]
              exact hpostR i hi1 hi2),
            hchk', hmSt⟩
        · refine wp_join_group (fun (_ : Tup Val []) ml_a => ml_a = ml ∧
            (baseRecKind wmem baseOff.toNat b.toNat = 2 ∨
             baseRecKind wmem baseOff.toNat b.toNat = 3)) ?_ ?_
          · rintro _ _ ml_a ⟨hml_a, hk23_or⟩
            subst ml_a
            refine wp_join_group (fun (_ : Tup Val []) ml_b => ml_b = ml ∧
              (baseRecKind wmem baseOff.toNat b.toNat = 2 →
                baseRecK wmem baseOff.toNat b.toNat = 2)) ?_ ?_
            · rintro _ _ ml_b ⟨hml_b, hk2_imp⟩
              subst ml_b
              refine wp_join_group (fun (_ : Tup Val []) ml_c => ml_c = ml ∧
                (baseRecKind wmem baseOff.toNat b.toNat = 3 →
                  2 ≤ baseRecK wmem baseOff.toNat b.toNat ∧
                  baseRecK wmem baseOff.toNat b.toNat ≤ 5)) ?_ ?_
              · rintro _ _ ml_c ⟨hml_c, hk3_imp⟩
                subst ml_c
                have hknd23 : (baseRecKind wmem baseOff.toNat b.toNat = 2 ∧
                      baseRecK wmem baseOff.toNat b.toNat = 2) ∨
                    (baseRecKind wmem baseOff.toNat b.toNat = 3 ∧
                      2 ≤ baseRecK wmem baseOff.toNat b.toNat ∧
                      baseRecK wmem baseOff.toNat b.toNat ≤ 5) := by
                  rcases hk23_or with h2 | h3
                  · exact Or.inl ⟨h2, hk2_imp h2⟩
                  · have := hk3_imp h3; exact Or.inr ⟨h3, this.1, this.2⟩
                refine vg_check_base_recs_vars_wp hRd32 hx hbn nBase.isLt
                  hwlen0 hwlen' hcap hbnd1 hbnd2 hpre hpostR hchk hrhsLe ?_ hknd23 hm1
                  (hPost false wmem ml hwlen' hpre hpostR (fun hf => Bool.noConfusion hf)
                    (baseRecsMemInv_restore hm1))
                  (fun wmem' ml' hw' hpr' hpo' hck' hm' =>
                    hJoinB () ml' ⟨wmem', hw', hpr', hpo', hck', hm'⟩)
                change
                  (BitVec.ofNat 32 (rdU8 wmem (baseOff.toNat + 32 * b.toNat + 1)).toNat).toNat = _
                dsimp only [baseRecK]; wnf_omega
              · intro _ hJoinK3
                t_wp_unfold
                refine ⟨fun hk3 => ?_, fun hne3 => hJoinK3 () ml ⟨rfl, fun h3 => by
                  exfalso; apply hne3; rw [baseRecKind] at h3; simp [h3]⟩⟩
                refine ⟨fun _ => hPost false wmem ml hwlen' hpre hpostR
                    (fun hf => Bool.noConfusion hf) (baseRecsMemInv_restore hm1), fun hge2 => ?_⟩
                refine ⟨fun _ => hPost false wmem ml hwlen' hpre hpostR
                    (fun hf => Bool.noConfusion hf) (baseRecsMemInv_restore hm1), fun hle5 => ?_⟩
                refine hJoinK3 () ml ⟨rfl, fun _ => ?_⟩
                have hlt32 : (rdU8 wmem (baseOff.toNat + 32 * b.toNat + 1)).toNat < 2 ^ 32 :=
                  Nat.lt_trans
                    (rdU8 wmem (baseOff.toNat + 32 * b.toNat + 1)).toBitVec.isLt (by decide)
                have h2 : 2 ≤ (rdU8 wmem (baseOff.toNat + 32 * b.toNat + 1)).toNat := by
                  have hlt := base_le_of_ult_false hge2
                  rw [show (2 : BitVec 32).toNat = 2 from rfl, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt hlt32] at hlt
                  exact hlt
                have h5 : (rdU8 wmem (baseOff.toNat + 32 * b.toNat + 1)).toNat ≤ 5 := by
                  have hle := base_le_of_ult_false hle5
                  rw [show (5 : BitVec 32).toNat = 5 from rfl, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt hlt32] at hle
                  exact hle
                exact ⟨h2, h5⟩
            · intro _ hJoinK2
              t_wp_unfold
              refine ⟨fun hk2 => ?_, fun hne2 => hJoinK2 () ml ⟨rfl, fun h2 => by
                exfalso; apply hne2; rw [baseRecKind] at h2; simp [h2]⟩⟩
              refine ⟨fun _ => hPost false wmem ml hwlen' hpre hpostR
                  (fun hf => Bool.noConfusion hf) (baseRecsMemInv_restore hm1), fun hk2eq => ?_⟩
              refine hJoinK2 () ml ⟨rfl, fun _ => ?_⟩
              have htn := congrArg BitVec.toNat hk2eq
              rw [bv32_ofNat_u8_toNat] at htn; exact htn
          · intro _ hJoinK23
            t_wp_unfold
            refine ⟨fun hk2 => hJoinK23 () ml ⟨rfl, Or.inl (by
              have htn := congrArg BitVec.toNat hk2; rw [bv32_ofNat_u8_toNat] at htn; exact htn)⟩,
              fun _ => ?_⟩
            refine ⟨fun hk3 => hJoinK23 () ml ⟨rfl, Or.inr (by
              have htn := congrArg BitVec.toNat hk3; rw [bv32_ofNat_u8_toNat] at htn; exact htn)⟩,
              fun _ => hPost false wmem ml hwlen' hpre hpostR
                (fun hf => Bool.noConfusion hf) (baseRecsMemInv_restore hm1)⟩
    · have hbeq : b.toNat = nBase.toNat := by
        have hnlt : ¬ b.toNat < nBase.toNat := by
          simpa only [BitVec.ult, decide_eq_false_iff_not] using hb_ge
        omega
      exact hPost true wmem ml hwlen' hpre hpostR (by simpa [hbeq] using hchk)
        (baseRecsMemInv_restore hm1)

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm