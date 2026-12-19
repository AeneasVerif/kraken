/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# WP Soundness Proof for `vg_check_base_recs` (`Vibesat.Proofs.XorGaussWasm.vg_check_base_recs`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

/-! ## 1. Carved `SearchPrepMem` & Spec Call Adapters -/

private def BaseRecsHdrRestMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.toBytes.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
    ArrSet h (preprocessArrs.erase .values) vs ⋆ swpSchedRegion h

private def BaseRecsCarvedMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  array (t := i8) h.values vs.values ⋆ BaseRecsHdrRestMem hp h ext vs

fc_unfold BaseRecsCarvedMem

private def BaseRecsMemInv (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (memBase : BitVec 64) (R : Mem 64 → Prop)
    (w : List UInt8) (m : Mem 64) : Prop :=
  (BaseRecsCarvedMem hp h ext vs ⋆ bytes memBase w ⋆ R) m

fc_unfold BaseRecsMemInv

private theorem baseRecsCarvedMem_eq (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    SearchPrepMem hp h ext vs = BaseRecsCarvedMem hp h ext vs := by
  unfold SearchPrepMem BaseRecsCarvedMem BaseRecsHdrRestMem
  rw [ArrSet.extract (a := .values) preprocessArrs_has_values]
  simp only [arrset_simp]
  funext m; exact propext ⟨fun hm => by fperm hm, fun hm => by fperm hm⟩

private theorem baseRecsMemInv_restore {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {memBase : BitVec 64} {R : Mem 64 → Prop} {w : List UInt8} {m : Mem 64}
    (hm : BaseRecsMemInv hp h ext vs memBase R w m) :
    (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase w ⋆ R) m := by
  rw [baseRecsCarvedMem_eq]
  unfold wasmMemBytes; exact hm

/-! ## 2. Pure Byte-List, BitVec & F2 Soundness Helpers -/

private theorem mul_add_le {c a b : Nat} (h : a < b) : c * a + c ≤ c * b :=
  Nat.mul_succ c a ▸ Nat.mul_le_mul_left c h

private theorem base_rec32_le {baseOff b nBase rowOkOff : Nat}
    (hb : b < nBase) (hBnd : baseOff + 32 * nBase ≤ rowOkOff) :
    baseOff + 32 * b + 32 ≤ rowOkOff :=
  Nat.le_trans (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (mul_add_le hb) baseOff) hBnd

private theorem off32_le {off k sz wlen : Nat} (h32 : off + 32 ≤ wlen) (hks : k + sz ≤ 32) :
    off + k + sz ≤ wlen :=
  Nat.le_trans (Nat.add_assoc off k sz ▸ Nat.add_le_add_left hks off) h32

private theorem xor1_le_one {x : Nat} (hx : x ≤ 1) : x ^^^ 1 ≤ 1 :=
  match x, hx with
  | 0, _ | 1, _ => by decide
  | _ + 2, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)

private theorem lit_lt_two_mul {v n b : Nat} (hv : v < n) (hb : b ≤ 1) : 2 * v + b < 2 * n :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left hb (2 * v))
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (mul_add_le (c := 2) hv))

private theorem bitvec_shl1_or_xor1 (v0 : BitVec 32) (rhs : UInt8)
    (hv0 : v0.toNat < 2 ^ 31) (hrhs : rhs.toNat ≤ 1) :
    (BitVec.setWidth 64 ((v0 <<< (1 : Nat)) ||| (BitVec.ofNat 32 rhs.toNat ^^^ 1))).toNat =
      2 * v0.toNat + (rhs.toNat ^^^ 1) := by
  rw [bv_sw64_nat]
  match h : rhs.toNat, hrhs with
  | 0, _ =>
    have hv63 : (v0.setWidth 64).toNat < 2 ^ 63 := by
      rw [bv_sw64_nat]; exact Nat.lt_trans hv0 (by decide)
    have h64 := Common.bv64_shl1_or1_toNat hv63
    rw [BitVec.toNat_or, Common.bv64_shl1_nat_toNat
      (Nat.mul_lt_mul_of_pos_left hv63 (by decide)), bv_sw64_nat] at h64
    rw [show (BitVec.ofNat 32 0 ^^^ 1 : BitVec 32) = 1#32 from rfl, BitVec.toNat_or,
      Common.bv32_shl1_nat_toNat (Nat.mul_lt_mul_of_pos_left hv0 (by decide))]
    exact h64
  | 1, _ =>
    rw [show (BitVec.ofNat 32 1 ^^^ 1 : BitVec 32) = 0#32 from rfl, BitVec.or_zero]
    exact Common.bv32_shl1_nat_toNat (Nat.mul_lt_mul_of_pos_left hv0 (by decide))
  | _ + 2, h2 => exact absurd (Nat.le_of_succ_le_succ h2) (Nat.not_succ_le_zero _)

private theorem u8_eq_of_bv32 {x : UInt8} (k : BitVec 32)
    (h : BitVec.ofNat 32 x.toNat = k) : x.toNat = k.toNat := by
  have htn := congrArg BitVec.toNat h; rwa [bv32_ofNat_u8_toNat] at htn

private theorem u8_ne_of_bv32 {x : UInt8} (k : BitVec 32)
    (h : ¬ BitVec.ofNat 32 x.toNat = k) (heq : x.toNat = k.toNat) : False :=
  h (BitVec.eq_of_toNat_eq (by rw [bv32_ofNat_u8_toNat]; exact heq))

private theorem bv64_rec_add_c {baseOff b : BitVec 64} (kBv : BitVec 64) {k sz wlen : Nat}
    (hrec32 : baseOff.toNat + 32 * b.toNat + 32 ≤ wlen) (hw64 : wlen < 2 ^ 64)
    (hks : k + sz ≤ 32) (hk : kBv.toNat = k) :
    (baseOff + b * 32 + kBv).toNat = baseOff.toNat + 32 * b.toNat + k ∧
    baseOff.toNat + 32 * b.toNat + k + sz ≤ wlen := by
  have hrec := bv64_rec_eq baseOff b
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 32) hrec32) hw64)
  have hle := off32_le hrec32 hks
  refine ⟨?_, hle⟩
  rw [bv64_add_c _ kBv k hk (by
    rw [hrec]; exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ sz) hle) hw64), hrec]

private theorem bv64_rec_var_off {baseOff b : BitVec 64} {t : BitVec 32} {wlen : Nat}
    (hrec32 : baseOff.toNat + 32 * b.toNat + 32 ≤ wlen) (hw64 : wlen < 2 ^ 64)
    (ht : t.toNat < 5) :
    (baseOff + b * 32 + 12 + BitVec.setWidth 64 t * 4).toNat =
      baseOff.toNat + 32 * b.toNat + 12 + 4 * t.toNat ∧
    baseOff.toNat + 32 * b.toNat + 12 + 4 * t.toNat + 4 ≤ wlen := by
  have ⟨h12, _⟩ := bv64_rec_add_c 12 (k := 12) (sz := 0) hrec32 hw64 (by decide) rfl
  have ht4 : 4 * t.toNat + 4 ≤ 20 := mul_add_le (c := 4) ht
  have hle : baseOff.toNat + 32 * b.toNat + 12 + 4 * t.toNat + 4 ≤ wlen :=
    Nat.le_trans (by
      rw [Nat.add_assoc (baseOff.toNat + 32 * b.toNat) 12,
        Nat.add_assoc (baseOff.toNat + 32 * b.toNat) _ 4, Nat.add_assoc 12 (4 * t.toNat) 4]
      exact Nat.add_le_add_left (Nat.add_le_add_left ht4 12) _) hrec32
  have ht4m : (BitVec.setWidth 64 t * 4).toNat = 4 * t.toNat := by
    change (BitVec.setWidth 64 t * 4#64).toNat = _
    rw [Common.bv64_mul4_toNat (by
      rw [bv_sw64_nat]; exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 4) ht4)
        (by decide)), bv_sw64_nat]
  refine ⟨?_, hle⟩
  rw [bv64_add_nat _ _ (by
    rw [h12, ht4m]; exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 4) hle) hw64),
    h12, ht4m]

private theorem set_pres_pre {wmem wmem0 : List UInt8} {rowOkOff b : Nat} {v : UInt8}
    (hpre : ∀ i < rowOkOff, wmem[i]? = wmem0[i]?) :
    ∀ i < rowOkOff, (wmem.set (rowOkOff + b) v)[i]? = wmem0[i]? := fun i hi => by
  rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_add_right rowOkOff b)))]
  exact hpre i hi

private theorem set_pres_post {wmem wmem0 : List UInt8} {rowOkOff nBase memCap b : Nat}
    {v : UInt8} (hbn : b < nBase)
    (hpost : ∀ i, rowOkOff + nBase ≤ i → i < memCap → wmem[i]? = wmem0[i]?) :
    ∀ i, rowOkOff + nBase ≤ i → i < memCap → (wmem.set (rowOkOff + b) v)[i]? = wmem0[i]? :=
  fun i hi1 hi2 => by
    rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hbn _) hi1))]
    exact hpost i hi1 hi2

private theorem baseRecRhs_toNat (wmem : List UInt8) (baseOff b : Nat) :
    (baseRecRhs wmem baseOff b).toNat = (rdU8 wmem (baseOff + 32 * b + 2)).toNat := by
  dsimp only [baseRecRhs]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rdU8 _ _).toNat_lt]

private theorem base_recs_unit_sound {F0 F_cur hp h ext vs}
    (hx : XgHdrInv F0 F_cur hp h ext vs) {v0 : Nat} (hv0 : v0 < h.cur_vars.toNat)
    {rhs : BitVec 8} (hrhs : rhs.toNat ≤ 1)
    (hval1 : vs.values[2 * v0 + (rhs.toNat ^^^ 1)]?.getD 0#8 = 1#8) :
    XorVarsSound (cnfOfClauses F_cur) [v0] (rhs == 1#8) := by
  have hWi := hx.inv.witness
  have hcl0 : h.cur_level.toNat = 0 := by rw [hx.level0]; rfl
  let l := 2 * v0 + (rhs.toNat ^^^ 1)
  have hl : l < 2 * h.cur_vars.toNat := lit_lt_two_mul hv0 (xor1_le_one hrhs)
  have hlvl0 : (vs.level[l / 2]?.getD 0#32).toNat = 0 :=
    Nat.eq_zero_of_le_zero (hcl0 ▸ hWi.vals_lvl_le l hl hval1)
  intro α hα
  have hc := (CNF.entails_clause_def.mp (hWi.vals_level0_sound l hl hval1 hlvl0)) α hα
  rw [← clauseEvalVal_iff] at hc
  dsimp only [l, clauseEvalVal] at hc
  rw [List.any_cons, List.any_nil, Bool.or_false] at hc
  rw [xorEvalVars_cons, xorEvalVars_nil]
  have h01 : rhs = 0#8 ∨ rhs = 1#8 :=
    match hr : rhs.toNat, hrhs with
    | 0, _ => Or.inl (BitVec.eq_of_toNat_eq hr)
    | 1, _ => Or.inr (BitVec.eq_of_toNat_eq hr)
    | _ + 2, h2 => absurd (Nat.le_of_succ_le_succ h2) (Nat.not_succ_le_zero _)
  rcases h01 with rfl | rfl
  · change evalLitVal α (2 * v0 + 1) = true at hc; dsimp only [evalLitVal, litVar, litSign] at hc
    rw [Nat.mul_add_div (by decide) v0 1, Nat.add_zero, Nat.mul_add_mod] at hc
    cases hαv : α v0 <;> rw [hαv] at hc <;> first | exact absurd hc (by decide) | rfl
  · change evalLitVal α (2 * v0 + 0) = true at hc; dsimp only [evalLitVal, litVar, litSign] at hc
    rw [Nat.add_zero, Nat.mul_div_cancel_left v0 (by decide), Nat.mul_mod_right] at hc
    cases hαv : α v0 <;> rw [hαv] at hc <;> first | exact absurd hc (by decide) | rfl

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
  have hlt : ∀ i < rowOkOff, w'[i]? = wmem[i]? := set_pres_pre fun _ _ => rfl
  intro j hj
  have hRec : ∀ k < 32, w'[baseOff + 32 * j + k]? = wmem[baseOff + 32 * j + k]? := fun _ hk =>
    hlt _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _)
      (base_rec32_le (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hj) hbn) hbnd1))
  by_cases hjeq : j < b
  · obtain ⟨hwf0, hok1, hok2⟩ := hchk j hjeq
    obtain ⟨hknd, _, hrhs, hvars⟩ := baseRec_congr hRec (baseRecWf_k_le5 hwf0)
    have hrd : rdU8 w' (rowOkOff + j) = rdU8 wmem (rowOkOff + j) := by
      dsimp only [rdU8, w']
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left hjeq rowOkOff))]
    exact ⟨baseRecWf_congr hRec hwf0,
      fun h1 => by rw [hknd] at h1; rw [hrd, hvars, hrhs]; exact hok1 h1,
      fun hne => by rw [hknd] at hne; rw [hrd]; exact hok2 hne⟩
  · have hjb' : j = b := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.ge_of_not_lt hjeq)
    subst hjb'
    obtain ⟨hknd, _, hrhs, hvars⟩ := baseRec_congr hRec (baseRecWf_k_le5 hwf)
    have hrd : (rdU8 w' (rowOkOff + j)).toNat = v.toNat := by
      dsimp only [rdU8, w']
      rw [List.getElem?_set_self hlen, Option.getD_some, UInt8.toNat_ofBitVec]
    refine ⟨baseRecWf_congr hRec hwf, fun h1 => ?_,
      fun hne => by rw [hknd] at hne; rw [hrd, hother hne]; rfl⟩
    rw [hknd] at h1; obtain ⟨hv, hxs⟩ := hunit h1
    dsimp only [w'] at hvars hrhs; rw [hv] at hvars hrhs
    rw [hrd, hv, hvars, hrhs]; exact ⟨rfl, hxs⟩

private theorem base_recs_unit_checked {F0 F_cur hp h ext vs}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    {wmem : List UInt8} {baseOff rowOkOff nBase b : Nat}
    (hbn : b < nBase) (hbnd1 : baseOff + 32 * nBase ≤ rowOkOff)
    (hro : rowOkOff + b < wmem.length)
    (hchk : BaseRecsChecked wmem baseOff rowOkOff b F_cur h.cur_vars.toNat vs.values)
    (hknd1 : baseRecKind wmem baseOff b = 1) (hk1 : baseRecK wmem baseOff b = 1)
    (hrhsLe : (rdU8 wmem (baseOff + 32 * b + 2)).toNat ≤ 1)
    (hv0 : (rdU32At wmem (baseOff + 32 * b + 12)).toNat < h.cur_vars.toNat)
    (hlidx : 2 * (rdU32At wmem (baseOff + 32 * b + 12)).toNat +
      ((rdU8 wmem (baseOff + 32 * b + 2)).toNat ^^^ 1) < vs.values.length)
    (hsle : (BitVec.signExtend 32 (vs.values[2 * (rdU32At wmem (baseOff + 32 * b + 12)).toNat +
      ((rdU8 wmem (baseOff + 32 * b + 2)).toNat ^^^ 1)]'hlidx)).sle 0#32 = false) :
    BaseRecsChecked (wmem.set (rowOkOff + b) (UInt8.ofBitVec 1#8))
      baseOff rowOkOff (b + 1) F_cur h.cur_vars.toNat vs.values := by
  let v0 := rdU32At wmem (baseOff + 32 * b + 12)
  let rhs8 := rdU8 wmem (baseOff + 32 * b + 2)
  have hval_eq : vs.values[2 * v0.toNat + (rhs8.toNat ^^^ 1)]'hlidx = 1#8 := by
    have hdom := hx.inv.witness.vals_domain (2 * v0.toNat + (rhs8.toNat ^^^ 1))
      (lit_lt_two_mul hv0 (xor1_le_one hrhsLe))
    rw [List.getElem?_eq_getElem hlidx, Option.getD_some] at hdom
    rcases hdom with h0v | h1v | h255v
    · rw [h0v] at hsle; exact absurd hsle (by decide)
    · exact h1v
    · rw [h255v] at hsle; exact absurd hsle (by decide)
  have hget : vs.values[2 * v0.toNat + (rhs8.toBitVec.toNat ^^^ 1)]?.getD 0#8 = 1#8 := by
    change vs.values[2 * v0.toNat + (rhs8.toNat ^^^ 1)]?.getD 0#8 = 1#8
    rw [List.getElem?_eq_getElem hlidx, Option.getD_some, hval_eq]
  have hrhsEq : baseRecRhs wmem baseOff b = rhs8.toBitVec :=
    BitVec.eq_of_toNat_eq (baseRecRhs_toNat wmem baseOff b)
  have hwf : BaseRecWf wmem baseOff h.cur_vars.toNat vs.values b := by
    unfold BaseRecWf; dsimp only; rw [ite_eq_left hknd1, hrhsEq]
    exact ⟨hrhsLe, hk1, hv0, by rw [hget]; decide, by rw [hget]; decide⟩
  have hvars1 : baseRecVars wmem baseOff b = [v0.toNat] := by
    dsimp only [baseRecVars]
    change List.map _ (List.range (baseRecK wmem baseOff b)) = _
    rw [hk1]; rfl
  exact base_recs_set_checked hbn hbnd1 hro hchk hwf
    (fun _ => ⟨rfl, by rw [hvars1, hrhsEq]; exact base_recs_unit_sound hx hv0 hrhsLe hget⟩)
    (fun hnk => absurd hknd1 hnk)

private theorem pairwise_range_snoc_prev {f : Nat → Nat} {k : Nat}
    (hp : List.Pairwise (· < ·) (List.map f (List.range k)))
    (hk : 0 < k) (hlt : f (k - 1) < f k) :
    List.Pairwise (· < ·) (List.map f (List.range (k + 1))) := by
  rw [List.range_succ, List.map_append, List.pairwise_append]
  refine ⟨hp, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
  rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
  rcases List.mem_map.mp hy with ⟨_, hy', rfl⟩
  rw [List.mem_singleton.mp hy']
  have htk := List.mem_range.mp ht
  by_cases htl : t = k - 1
  · exact htl ▸ hlt
  · have hlenm : (List.map f (List.range k)).length = k := by
      rw [List.length_map, List.length_range]
    have hmem := List.pairwise_iff_getElem.mp hp t (k - 1) (hlenm.symm ▸ htk)
      (hlenm.symm ▸ Nat.sub_lt hk Nat.zero_lt_one)
      (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt htk) htl)
    rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range] at hmem
    exact Nat.lt_trans hmem hlt

/-! ## 3. Inner Variables-Loop Helper (`vg_check_base_recs_vars_wp`) -/

private c0_subexpr! baseRecsVarsSub from Part1.vg_check_base_recs_body at [
  letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, body 0, letSkip 1, jnzT,
  letSkip 2, callSkip 1, letSkip 1, callSkip 1, letSkip 1, callSkip 1,
  letSkip 1, jnzF, entry, letSkip 1, jnzF, body 0, body 0, body 0]

private noncomputable def baseRecsVarsK := baseRecsVarsSub

private c0_subexpr_slice! baseRecsEntrySlice from Part1.vg_check_base_recs_body at []
  cut [kVars at [letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, body 0, letSkip 1, jnzT,
         letSkip 2, callSkip 1, letSkip 1, callSkip 1, letSkip 1, callSkip 1,
         letSkip 1, jnzF, entry, letSkip 1, jnzF, body 0, body 0, body 0]]

private theorem vg_check_base_recs_vars_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp memBase baseOff b : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {nBase rowOkOff memCap : Nat} {wmem wmem0 : List UInt8}
    {R : Mem 64 → Prop} {ml : Mem 64} {Q : Post [.bool]} {X : XPost} {jDone : Cont []}
    {kVal : BitVec 32}
    (hx : XgHdrInv F0 F_cur hp h ext vs) (hbn : b.toNat < nBase)
    (hw64 : wmem.length < 2 ^ 64) (hbnd1 : baseOff.toNat + 32 * nBase ≤ rowOkOff)
    (hrec32 : baseOff.toNat + 32 * b.toNat + 32 ≤ wmem.length)
    (hro_in : rowOkOff + b.toNat < wmem.length)
    (hpre : ∀ i < rowOkOff, wmem[i]? = wmem0[i]?)
    (hpostR : ∀ i, rowOkOff + nBase ≤ i → i < memCap → wmem[i]? = wmem0[i]?)
    (hchk : BaseRecsChecked wmem baseOff.toNat rowOkOff b.toNat F_cur h.cur_vars.toNat vs.values)
    (hrhsLe : (rdU8 wmem (baseOff.toNat + 32 * b.toNat + 2)).toNat ≤ 1)
    (hkVal : kVal.toNat = baseRecK wmem baseOff.toNat b.toNat)
    (hknd23 : (baseRecKind wmem baseOff.toNat b.toNat = 2 ∧
        baseRecK wmem baseOff.toNat b.toNat = 2) ∨
      (baseRecKind wmem baseOff.toNat b.toNat = 3 ∧
        2 ≤ baseRecK wmem baseOff.toNat b.toNat ∧ baseRecK wmem baseOff.toNat b.toNat ≤ 5))
    (hm1 : BaseRecsMemInv hp h ext vs memBase R wmem ml) (hFail : Q (false, ()) ml)
    (hjDone : ∀ wmem' ml', wmem'.length = wmem.length →
      (∀ i < rowOkOff, wmem'[i]? = wmem0[i]?) →
      (∀ i, rowOkOff + nBase ≤ i → i < memCap → wmem'[i]? = wmem0[i]?) →
      BaseRecsChecked wmem' baseOff.toNat rowOkOff (b.toNat + 1) F_cur h.cur_vars.toNat vs.values →
      BaseRecsMemInv hp h ext vs memBase R wmem' ml' → jDone () ml') :
    wp Γ Q X (baseRecsVarsSub memBase (memBase + BitVec.ofNat 64 rowOkOff)
      h.cur_vars h.values b (baseOff + b * 32) kVal (jDone, ())) ml := by
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hx.bounds.dense.cur_vars_le
  have hmv_lt : h.max_vars.toNat < 2 * dimacsBound := hx.bounds.dense.max_vars_lt
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hx.lens .values (by decide)
  let kNat := baseRecK wmem baseOff.toNat b.toNat
  have hk5 : kNat ≤ 5 := hknd23.elim (fun h => by dsimp only [kNat]; rw [h.2]; decide) (·.2.2)
  let fVar : Nat → Nat := fun t => (rdU32At wmem (baseOff.toNat + 32 * b.toNat + 12 + 4 * t)).toNat
  let VInv : Tup Val [i32, i32] → Mem 64 → Prop := fun (prev, t, ()) mlv =>
    mlv = ml ∧ t.toNat ≤ kNat ∧
    (0 < t.toNat → prev = rdU32At wmem (baseOff.toNat + 32 * b.toNat + 12 + 4 * (t.toNat - 1))) ∧
    List.Pairwise (· < ·) (List.map fVar (List.range t.toNat)) ∧
    ∀ s < t.toNat, fVar s < h.cur_vars.toNat ∧ vs.values[2 * fVar s]?.getD 0#8 = 0#8
  refine wp_loop_inv VInv (fun (_, t, ()) _ => kNat - t.toNat) ?_ ?_
  · intro _ hLoopV
    sym => fsteps_nogrp; ftactic =>
      exact ⟨rfl, Nat.zero_le _, fun h => absurd h (Nat.lt_irrefl 0), List.Pairwise.nil,
        fun _ hs => nomatch hs⟩
  · rintro _ ⟨prev, t, ⟨⟩⟩ mlv ⟨rfl, ht_le, hprev_eq, hpw, hv_ok⟩ hLoopV
    peel_blocks
    sym =>
      fsteps_nogrp
      · ftactic =>
          have htn : t.toNat < kNat := by
            dsimp only [kNat]; rw [← hkVal]; exact ‹t.toNat < kVal.toNat›
          have ⟨hoff, hoff_le⟩ := bv64_rec_var_off hrec32 hw64 (Nat.lt_of_lt_of_le htn hk5)
          refine wasm_vg_rd32 hRd32 (P := BaseRecsCarvedMem hp h ext vs)
            (hoff.symm ▸ hoff_le) hw64 hm1 ?_
          rw [hoff]
          let vj := rdU32At wmem (baseOff.toNat + 32 * b.toNat + 12 + 4 * t.toNat)
          sym =>
            fsteps_nogrp
            ftactic =>
              have hvj_lt : vj.toNat < h.cur_vars.toNat := ‹_›
              refine wp_join0 (fun ml_j =>
                ml_j = mlv ∧ List.Pairwise (· < ·) (List.map fVar (List.range (t.toNat + 1))) ∧
                ∀ s < t.toNat + 1, fVar s < h.cur_vars.toNat ∧
                  (s < t.toNat → vs.values[2 * fVar s]?.getD 0#8 = 0#8)) ?_ ?_
              · rintro _ _ ⟨rfl, hpw1, hv_ok1⟩; peel_blocks
                have hvj2_lt : 2 * vj.toNat < vs.values.length :=
                  hvals_len ▸ Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hvj_lt hcv_le)
                    (by decide)
                have hvj64 :
                    (BitVec.setWidth 64 vj <<< (BitVec.signExtend 64 1#32)).toNat =
                      2 * vj.toNat :=
                  (Common.bv64_shl1_toNat (by
                    rw [bv_sw64_nat]
                    exact Nat.lt_trans hvj2_lt (hvals_len ▸ Nat.lt_trans
                      (Nat.mul_lt_mul_of_pos_left hmv_lt (by decide)) (by decide)))).trans
                    (congrArg (2 * ·) (bv_sw64_nat vj))
                have hvals_in :
                    (BitVec.setWidth 64 vj <<< (BitVec.signExtend 64 1#32)).toNat <
                      vs.values.length := hvj64.symm ▸ hvj2_lt
                have ht_inc : (t + 1).toNat = t.toNat + 1 :=
                  Common.bv32_add1_toNat
                    (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_lt_of_le htn hk5) 1) (by decide))
                sym =>
                  fsteps_nogrp
                  · ftactic => rw [ht_inc]; exact Nat.sub_succ_lt_self _ _ htn
                  · ftactic =>
                      have hv2_eq : vs.values[2 * vj.toNat]?.getD 0#8 = 0#8 := by
                        rw [List.getElem?_eq_getElem hvj2_lt, Option.getD_some,
                          Common.bv8_sext32_eq0_of_eq0 hc]
                      refine ⟨rfl, ht_inc.symm ▸ htn, fun _ => by rw [ht_inc]; rfl,
                        ht_inc.symm ▸ hpw1, fun s hs => ?_⟩
                      rw [ht_inc] at hs; rcases hv_ok1 s hs with ⟨hs_lt, hs_old⟩
                      refine ⟨hs_lt, ?_⟩
                      by_cases hst : s = t.toNat
                      · exact hst ▸ hv2_eq
                      · exact hs_old (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hs) hst)
              · intro JsV hJoinV
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have ht_pos : 0 < t.toNat := ‹_›
                      have hpv : prev.toNat < vj.toNat := ‹_›
                      rw [hprev_eq ht_pos] at hpv
                      exact ⟨rfl, pairwise_range_snoc_prev hpw ht_pos hpv, fun s hs => by
                        by_cases hst : s = t.toNat
                        · subst hst; exact ⟨hvj_lt, fun h => absurd h (Nat.lt_irrefl _)⟩
                        · have h0 := hv_ok s (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hs) hst)
                          exact ⟨h0.1, fun _ => h0.2⟩⟩
                  · ftactic =>
                      have ht0 : t.toNat = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt ‹_›)
                      have hvj0 : fVar 0 < h.cur_vars.toNat := by
                        dsimp only [fVar]; rw [← ht0]; exact hvj_lt
                      rw [ht0]
                      exact ⟨rfl, List.pairwise_singleton _ _, fun s hs => by
                        have hs0 := Nat.lt_one_iff.mp hs
                        subst hs0; exact ⟨hvj0, fun h => nomatch h⟩⟩
      · ftactic =>
          have hteq : t.toNat = kNat := Nat.le_antisymm ht_le
            (by dsimp only [kNat]; rw [← hkVal]; exact Nat.ge_of_not_lt ‹¬ t.toNat < kVal.toNat›)
          rename_i ml' pk hpk _ hmSt
          rw [show pk = wmem.set (rowOkOff + b.toNat) (UInt8.ofBitVec 0#8) by
            rw [hpk, Nat.add_comm b.toNat rowOkOff, take_toBytes1_drop_eq_set hro_in]] at hmSt
          have hkndne1 : baseRecKind wmem baseOff.toNat b.toNat ≠ 1 :=
            hknd23.elim (fun h => h.1 ▸ (by decide)) (fun h => h.1 ▸ (by decide))
          have hwf : BaseRecWf wmem baseOff.toNat h.cur_vars.toNat vs.values b.toNat := by
            unfold BaseRecWf; dsimp only; rw [ite_eq_right hkndne1]
            refine ⟨(baseRecRhs_toNat wmem baseOff.toNat b.toNat).symm ▸ hrhsLe, hknd23, ?_,
              fun v hv => ?_⟩
            · dsimp only [baseRecVars]
              change List.Pairwise (· < ·) (List.map fVar (List.range kNat))
              exact hteq ▸ hpw
            · rcases List.mem_map.mp hv with ⟨s, hs, rfl⟩
              exact hv_ok s (hteq ▸ List.mem_range.mp hs)
          exact hjDone _ ml' List.length_set (set_pres_pre hpre) (set_pres_post hbn hpostR)
            (base_recs_set_checked hbn hbnd1 hro_in hchk hwf
              (fun hk1 => absurd hk1 hkndne1) (fun _ => rfl)) hmSt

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
  clear hm
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hx.bounds.dense.cur_vars_le
  have hmv_lt : h.max_vars.toNat < 2 * dimacsBound := hx.bounds.dense.max_vars_lt
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hx.lens .values (by decide)
  refine FC.Ext.func_wp_eq
    (baseRecsEntrySlice_eq hp memBase baseOff nBase (memBase + BitVec.ofNat 64 rowOkOff)) ?_
  refine wp_slice_opaque
    (k0 := baseRecsVarsK memBase (memBase + BitVec.ofNat 64 rowOkOff)) rfl
    fun kVars hkVars => ?_
  unfold baseRecsEntrySlice
  let LoopInv : Tup Val [i64] → Mem 64 → Prop := fun (b, ()) ml =>
    ∃ wmem : List UInt8,
      b.toNat ≤ nBase.toNat ∧
      wmem.length = wmem0.length ∧
      (∀ i < rowOkOff, wmem[i]? = wmem0[i]?) ∧
      (∀ i, rowOkOff + nBase.toNat ≤ i → i < memCap → wmem[i]? = wmem0[i]?) ∧
      BaseRecsChecked wmem baseOff.toNat rowOkOff b.toNat F_cur h.cur_vars.toNat vs.values ∧
      BaseRecsMemInv hp h ext vs memBase R wmem ml
  unfold BaseRecsMemInv BaseRecsCarvedMem BaseRecsHdrRestMem at hm0
  sym =>
    fsteps_nogrp
    ftactic =>
      change BaseRecsMemInv hp h ext vs memBase R wmem0 m at hm0
      refine wp_loop_inv (ts := [i64]) LoopInv (fun (b, ()) _ => nBase.toNat - b.toNat) ?_ ?_
      · intro _ hLoop
        sym =>
          fsteps_nogrp
          ftactic =>
            exact ⟨wmem0, Nat.zero_le _, rfl, (fun _ _ => rfl), (fun _ _ _ => rfl),
              (fun _ h0 => nomatch h0), hm0⟩
      · rintro _ ⟨b, ⟨⟩⟩ ml ⟨wmem, hb_le, hwlen', hpre, hpostR, hchk, hm1⟩ hLoop
        let hFail := hPost false wmem ml hwlen' hpre hpostR Bool.noConfusion
          (baseRecsMemInv_restore hm1)
        peel_blocks
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hbn : b.toNat < nBase.toNat := ‹_›
              have hw64 : wmem.length < 2 ^ 64 := hwlen' ▸ hwlen0 ▸ Nat.lt_trans hcap (by decide)
              have hrec32 : baseOff.toNat + 32 * b.toNat + 32 ≤ wmem.length :=
                Nat.le_trans (base_rec32_le hbn hbnd1)
                  (hwlen'.symm ▸ hwlen0.symm ▸ Nat.le_trans (Nat.le_add_right _ _) hbnd2)
              have hro_in : rowOkOff + b.toNat < wmem.length :=
                hwlen'.symm ▸ hwlen0.symm ▸
                  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hbn rowOkOff) hbnd2
              have hrec_eq := bv64_rec_eq baseOff b
                (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 32) hrec32) hw64)
              refine wasm_vg_rd8 hRd8 (P := BaseRecsCarvedMem hp h ext vs)
                (hrec_eq.symm ▸ off32_le hrec32 (k := 0) (by decide)) hw64 hm1 ?_
              rw [hrec_eq]
              sym => fsteps_nogrp; ftactic =>
                have ⟨hrec1, hrec1_le⟩ :=
                  bv64_rec_add_c 1 (k := 1) (sz := 1) hrec32 hw64 (by decide) rfl
                refine wasm_vg_rd8 hRd8 (P := BaseRecsCarvedMem hp h ext vs)
                  (hrec1.symm ▸ hrec1_le) hw64 hm1 ?_
                rw [hrec1]
                sym => fsteps_nogrp; ftactic =>
                  have ⟨hrec2, hrec2_le⟩ :=
                    bv64_rec_add_c 2 (k := 2) (sz := 1) hrec32 hw64 (by decide) rfl
                  refine wasm_vg_rd8 hRd8 (P := BaseRecsCarvedMem hp h ext vs)
                    (hrec2.symm ▸ hrec2_le) hw64 hm1 ?_
                  rw [hrec2]
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hFail
                    · ftactic =>
                        have hrhsLe : (rdU8 wmem (baseOff.toNat + 32 * b.toNat + 2)).toNat ≤ 1 :=
                          ‹_›
                        let rhs8 := rdU8 wmem (baseOff.toNat + 32 * b.toNat + 2)
                        refine wp_join0 (fun ml' =>
                          ∃ wmem', wmem'.length = wmem.length ∧
                            (∀ i < rowOkOff, wmem'[i]? = wmem0[i]?) ∧
                            (∀ i, rowOkOff + nBase.toNat ≤ i → i < memCap → wmem'[i]? = wmem0[i]?) ∧
                            BaseRecsChecked wmem' baseOff.toNat rowOkOff (b.toNat + 1) F_cur
                              h.cur_vars.toNat vs.values ∧
                            BaseRecsMemInv hp h ext vs memBase R wmem' ml') ?_ ?_
                        · intro _ ml' ⟨wmem', hw', hpre', hpostR', hchk', hm'⟩
                          peel_blocks
                          have hb_inc : (b + 1).toNat = b.toNat + 1 :=
                            Common.bv64_add1_toNat_lt hbn
                          sym =>
                            fsteps_nogrp
                            · ftactic => rw [hb_inc]; exact Nat.sub_succ_lt_self _ _ hbn
                            · ftactic =>
                                exact ⟨wmem', hb_inc.symm ▸ hbn, hw'.trans hwlen', hpre',
                                  hpostR', hb_inc.symm ▸ hchk', hm'⟩
                        · intro _ hJoinB
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact hFail
                            · ftactic =>
                                have hknd1 : baseRecKind wmem baseOff.toNat b.toNat = 1 :=
                                  u8_eq_of_bv32 1#32 ‹_›
                                have hk1 : baseRecK wmem baseOff.toNat b.toNat = 1 :=
                                  u8_eq_of_bv32 1#32 ‹_›
                                have ⟨hrec12, hrec12_le⟩ :=
                                  bv64_rec_add_c 12 (k := 12) (sz := 4) hrec32 hw64 (by decide) rfl
                                refine wasm_vg_rd32 hRd32 (P := BaseRecsCarvedMem hp h ext vs)
                                  (hrec12.symm ▸ hrec12_le) hw64 hm1 ?_
                                rw [hrec12]
                                let v0 := rdU32At wmem (baseOff.toNat + 32 * b.toNat + 12)
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact hFail
                                  · ftactic =>
                                      have hv0 : v0.toNat < h.cur_vars.toNat := ‹_›
                                      have hv0_31 : v0.toNat < 2 ^ 31 :=
                                        Nat.lt_of_lt_of_le hv0 (Nat.le_trans hcv_le
                                          (Nat.le_of_lt (Nat.lt_trans hmv_lt (by decide))))
                                      have hlidx_cv :
                                          2 * v0.toNat + (rhs8.toNat ^^^ 1) <
                                            2 * h.cur_vars.toNat :=
                                        lit_lt_two_mul hv0 (xor1_le_one hrhsLe)
                                      have hlidx :
                                          2 * v0.toNat + (rhs8.toNat ^^^ 1) < vs.values.length :=
                                        hvals_len ▸ Nat.lt_of_lt_of_le hlidx_cv
                                          (Nat.mul_le_mul_left 2 hcv_le)
                                      have hload_idx : BitVec.setWidth 64
                                          (rdU32At wmem (baseOff.toNat + 32 * b.toNat + 12) <<<
                                            (1 : Nat) |||
                                            BitVec.ofNat 32 (rdU8 wmem
                                              (baseOff.toNat + 32 * b.toNat + 2)).toNat ^^^
                                              1) =
                                          BitVec.ofNat 64 (2 * v0.toNat + (rhs8.toNat ^^^ 1)) :=
                                        BitVec.eq_of_toNat_eq
                                          ((bitvec_shl1_or_xor1 v0 rhs8 hv0_31 hrhsLe).trans
                                            (Common.bv64_ofNat_toNat (Nat.lt_trans hlidx
                                              (hvals_len ▸ Nat.lt_trans
                                                (Nat.mul_lt_mul_of_pos_left hmv_lt (by decide))
                                                (by decide)))).symm)
                                      dsimp only; rw [hload_idx]
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact hFail
                                        · ftactic =>
                                            rename_i ml' pk hpk _ hmSt
                                            rw [show pk = wmem.set (rowOkOff + b.toNat)
                                                (UInt8.ofBitVec 1#8) by
                                              rw [hpk, Nat.add_comm b.toNat rowOkOff,
                                                take_toBytes1_drop_eq_set hro_in]] at hmSt
                                            exact ⟨wmem.set (rowOkOff + b.toNat)
                                                (UInt8.ofBitVec 1#8),
                                              List.length_set, set_pres_pre hpre,
                                              set_pres_post hbn hpostR,
                                              base_recs_unit_checked hx hbn hbnd1 hro_in hchk
                                                hknd1 hk1 hrhsLe hv0 hlidx hc, hmSt⟩
                            · ftactic =>
                                refine wp_join0 (fun ml_a => ml = ml_a ∧
                                    (baseRecKind wmem baseOff.toNat b.toNat = 2 ∨
                                     baseRecKind wmem baseOff.toNat b.toNat = 3)) ?_ ?_
                                · rintro _ _ ⟨rfl, hk23_or⟩; peel_blocks
                                  refine wp_join0 (fun ml_b => ml = ml_b ∧
                                    (baseRecKind wmem baseOff.toNat b.toNat = 2 →
                                      baseRecK wmem baseOff.toNat b.toNat = 2)) ?_ ?_
                                  · rintro _ _ ⟨rfl, hk2_imp⟩; peel_blocks
                                    refine wp_join0 (fun ml_c => ml = ml_c ∧
                                      (baseRecKind wmem baseOff.toNat b.toNat = 3 →
                                        2 ≤ baseRecK wmem baseOff.toNat b.toNat ∧
                                        baseRecK wmem baseOff.toNat b.toNat ≤ 5)) ?_ ?_
                                    · rintro _ _ ⟨rfl, hk3_imp⟩; peel_blocks
                                      rw [hkVars.eq]; unfold baseRecsVarsK
                                      refine vg_check_base_recs_vars_wp hRd32 hx hbn hw64 hbnd1
                                        hrec32 hro_in hpre hpostR hchk hrhsLe
                                        (bv32_ofNat_u8_toNat _)
                                        (hk23_or.elim (fun h2 => Or.inl ⟨h2, hk2_imp h2⟩)
                                          (fun h3 => let k := hk3_imp h3; Or.inr ⟨h3, k.1, k.2⟩))
                                        hm1 hFail (fun wmem' ml' hw' hpr' hpo' hck' hm' =>
                                          hJoinB ml' ⟨wmem', hw', hpr', hpo', hck', hm'⟩)
                                    · intro _ hJoinK3
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact hFail
                                        · ftactic => exact hFail
                                        · ftactic => exact ⟨rfl, fun _ => ⟨‹_›, ‹_›⟩⟩
                                        · ftactic =>
                                            exact ⟨rfl, fun h3 =>
                                              absurd h3 (u8_ne_of_bv32 3#32 ‹_›)⟩
                                  · intro _ hJoinK2
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact hFail
                                      · ftactic => exact ⟨rfl, fun _ => u8_eq_of_bv32 2#32 ‹_›⟩
                                      · ftactic =>
                                          exact ⟨rfl, fun h2 => absurd h2 (u8_ne_of_bv32 2#32 ‹_›)⟩
                                · intro _ hJoinK23
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact ⟨rfl, Or.inl (u8_eq_of_bv32 2#32 ‹_›)⟩
                                    · ftactic => exact ⟨rfl, Or.inr (u8_eq_of_bv32 3#32 ‹_›)⟩
                                    · ftactic => exact hFail
          · ftactic =>
              have hbeq : b.toNat = nBase.toNat :=
                Nat.le_antisymm hb_le (Nat.ge_of_not_lt ‹¬ b.toNat < nBase.toNat›)
              exact hPost true wmem ml hwlen' hpre hpostR (fun _ => hbeq ▸ hchk)
                (baseRecsMemInv_restore hm1)

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
