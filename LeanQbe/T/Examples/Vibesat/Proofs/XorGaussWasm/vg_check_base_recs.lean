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
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `vg_check_base_recs` (`Vibesat.Proofs.XorGaussWasm.vg_check_base_recs`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

/-! ## 1. Carved `SearchPrepMem` & Spec Call Adapters -/

private abbrev BaseRecsCarvedMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array64 (hp - 2304#64) ext ⋆
    ArrSet h (preprocessArrs.erase .values) vs

private theorem preprocessArrs_has_values : ArrayFieldTag.values ∈ preprocessArrs := by decide

private theorem baseRecsCarvedMem_eq (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    SearchPrepMem hp h ext vs = BaseRecsCarvedMem hp h ext vs := by
  unfold SearchPrepMem
  rw [ArrSet.extract (a := .values) preprocessArrs_has_values]
  simp only [arrAtom]
  funext m; apply propext
  exact ⟨fun hm => by unfold BaseRecsCarvedMem; exact sep_cast hm (by ac_rfl),
    fun hm => by unfold BaseRecsCarvedMem at hm; exact sep_cast hm (by ac_rfl)⟩

private def BaseRecsMemInv (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (memBase : BitVec 64) (R : Mem 64 → Prop)
    (w : List UInt8) (m : Mem 64) : Prop :=
  (BaseRecsCarvedMem hp h ext vs ⋆ bytes memBase w ⋆ R) m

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
    wp Γ Q X (.call (as := [i64, i64]) "vg_rd8" (Arg.var memBase, Arg.var off, ()) k) m' := by
  refine wp_call_of_spec _ _ (hRd8 (memBase, off, ()) m' _ X ?_)
  refine ⟨w, BaseRecsCarvedMem hp h ext vs ⋆ R, hoff, hw64, ?_, hk⟩
  unfold wasmMemBytes; unfold BaseRecsMemInv at hm; exact sep_cast hm (by ac_rfl)

private theorem base_vg_rd32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase off : BitVec 64} {R : Mem 64 → Prop} {w : List UInt8} {m' : Mem 64}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec) (hoff : off.toNat + 4 ≤ w.length)
    (hw64 : w.length < 2 ^ 64)
    (hm : BaseRecsMemInv hp h ext vs memBase R w m')
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (rdU32At w off.toNat, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) "vg_rd32" (Arg.var memBase, Arg.var off, ()) k) m' := by
  refine wp_call_of_spec _ _ (hRd32 (memBase, off, ()) m' _ X ?_)
  refine ⟨w, BaseRecsCarvedMem hp h ext vs ⋆ R, hoff, hw64, ?_, hk⟩
  unfold wasmMemBytes; unfold BaseRecsMemInv at hm; exact sep_cast hm (by ac_rfl)

/-! ## 2. Pure Byte-List, BitVec & F2 Soundness Helpers -/

private theorem rdU8_eq_of_lt {w1 w2 : List UInt8} {bound off : Nat}
    (h : ∀ i < bound, w1[i]? = w2[i]?) (hoff : off < bound) :
    rdU8 w1 off = rdU8 w2 off := by
  simp [rdU8, h off hoff]

private theorem rdU32At_eq_of_lt {w1 w2 : List UInt8} {bound off : Nat}
    (h : ∀ i < bound, w1[i]? = w2[i]?) (hoff : off + 4 ≤ bound) :
    rdU32At w1 off = rdU32At w2 off := by
  simp [rdU32At, rdU8, h off (by omega), h (off + 1) (by omega),
    h (off + 2) (by omega), h (off + 3) (by omega)]

private theorem take_singleton_drop_eq_set {w : List UInt8} {off : Nat} (hoff : off < w.length)
    (u : UInt8) :
    w.take off ++ [u] ++ w.drop (off + 1) = w.set off u := by
  apply List.ext_getElem?
  intro i
  change (w.take off ++ [u] ++ w.drop (off + [u].length))[i]? = (w.set off u)[i]?
  have hsl : ([u] : List UInt8).length = 1 := rfl
  by_cases hlt : i < off
  · rw [list_splice_getElem?_outside (by rw [hsl]; omega) (by omega) (Or.inl hlt),
      List.getElem?_set_ne (by omega)]
  · by_cases heq : i = off
    · subst heq
      have h1 := list_splice_getElem? (bs := w) (ys := [u]) (off := i) (j := 0)
        (by rw [hsl]; omega) (by rw [hsl]; decide)
      simp only [Nat.add_zero, List.getElem?_cons_zero] at h1
      rw [h1, List.getElem?_set_self hoff]
    · by_cases hlen : i < w.length
      · rw [list_splice_getElem?_outside (by rw [hsl]; omega) hlen (Or.inr (by rw [hsl]; omega)),
          List.getElem?_set_ne (by omega)]
      · rw [List.getElem?_eq_none (by rw [list_splice_length (by rw [hsl]; omega)]; omega),
          List.getElem?_eq_none (by rw [List.length_set]; omega)]

private theorem base_rec_addr_toNat {baseOff : BitVec 64} {b nBase rowOkOff memCap : Nat}
    (offK : BitVec 64)
    (hbn : b < nBase) (hn64 : nBase < 2 ^ 64)
    (hbnd1 : baseOff.toNat + 32 * nBase ≤ rowOkOff)
    (hbnd2 : rowOkOff + nBase ≤ memCap) (hcap : memCap < 2 ^ 32) (hk : offK.toNat ≤ 32) :
    ((baseOff + BitVec.ofNat 64 b * 32#64) + offK).toNat =
      baseOff.toNat + 32 * b + offK.toNat ∧
      baseOff.toNat + 32 * b + offK.toNat ≤ rowOkOff := by
  have hb64 : (BitVec.ofNat 64 b).toNat = b := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h32 : (32#64 : BitVec 64).toNat = 32 := rfl
  have hmul : (BitVec.ofNat 64 b * 32#64).toNat = 32 * b := by
    rw [BitVec.toNat_mul, hb64, h32, Nat.mod_eq_of_lt (by omega)]; omega
  have hrec : (baseOff + BitVec.ofNat 64 b * 32#64).toNat = baseOff.toNat + 32 * b := by
    rw [BitVec.toNat_add, hmul, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hrec, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_add_sub_left (a x : BitVec 64) : (a + x) - a = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add]
  have ha := a.isLt; have hx := x.isLt
  rcases Nat.lt_or_ge (a.toNat + x.toNat) (2 ^ 64) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
    have h2 : (2 ^ 64 - a.toNat + (a.toNat + x.toNat)) = 2 ^ 64 + x.toNat := by omega
    rw [h2, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hx]
  · have hmod : (a.toNat + x.toNat) % 2 ^ 64 = a.toNat + x.toNat - 2 ^ 64 := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have h2 : 2 ^ 64 - a.toNat + (a.toNat + x.toNat - 2 ^ 64) = x.toNat := by omega
    rw [h2, Nat.mod_eq_of_lt hx]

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
    obtain ⟨idx, hidx, htrl⟩ := (hWi.vals_true_iff _ hl).mp hval1
    have hlvl0 : (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
      have := hWi.lvl_le idx hidx; omega
    have hent := hWi.level0_sound idx hidx hlvl0
    rw [htrl] at hent
    have hrb : (rhs == 1#8) = false := by
      simp only [beq_eq_false_iff_ne]; intro heq; subst heq; simp at hr0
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
    obtain ⟨idx, hidx, htrl⟩ := (hWi.vals_true_iff _ hl).mp hval1
    have hlvl0 : (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
      have := hWi.lvl_le idx hidx; omega
    have hent := hWi.level0_sound idx hidx hlvl0
    rw [htrl] at hent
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

private theorem nat_lor_mul_pow2 (a b : Nat) :
    ∀ n : Nat, a < 2 ^ n → a ||| (b * 2 ^ n) = a + b * 2 ^ n
  | 0, ha => by
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | n + 1, ha => by
    apply Nat.eq_of_testBit_eq; intro k
    have hpow : b * 2 ^ (n + 1) = (b * 2 ^ n) * 2 := by rw [Nat.pow_succ, Nat.mul_assoc]
    cases k with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, hpow]
      simp [Nat.mul_mod_left, Nat.add_mod]
    | succ k =>
      have ha' : a / 2 < 2 ^ n := by rw [Nat.pow_succ] at ha; omega
      have ih := nat_lor_mul_pow2 (a / 2) b n ha'
      have hm1 : b * 2 ^ (n + 1) / 2 = b * 2 ^ n := by rw [hpow]; omega
      have hae : (a + b * 2 ^ (n + 1)) / 2 = a / 2 + b * 2 ^ n := by rw [hpow]; omega
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hm1, hae,
        ← Nat.testBit_or, ih]

private theorem bitvec_shl1_or_xor1 (v0 : BitVec 32) (rhs : UInt8)
    (hv0 : v0.toNat < 2 ^ 31) (hrhs : rhs.toNat ≤ 1) :
    (BitVec.setWidth 64 ((v0 <<< 1) ||| (BitVec.ofNat 32 rhs.toNat ^^^ 1))).toNat =
      2 * v0.toNat + (rhs.toNat ^^^ 1) := by
  have hbit : ((v0 <<< 1) ||| (BitVec.ofNat 32 rhs.toNat ^^^ 1)).toNat =
      2 * v0.toNat + (rhs.toNat ^^^ 1) := by
    rcases (by omega : rhs.toNat = 0 ∨ rhs.toNat = 1) with hr0 | hr1
    · simp only [hr0, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_xor,
        BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.pow_one]
      rw [Nat.mod_eq_of_lt (by omega : v0.toNat * 2 < 2 ^ 32)]
      apply Nat.eq_of_testBit_eq; intro k
      cases k with
      | zero => simp
      | succ k =>
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        simp [show (v0.toNat * 2) / 2 = v0.toNat by omega,
          show (2 * v0.toNat + 1) / 2 = v0.toNat by omega]
    · simp [hr1, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]; omega
  rw [BitVec.toNat_setWidth, hbit, Nat.mod_eq_of_lt (by omega)]

private theorem bv_ofNat_toNat_32_lt {x : Nat} (hx : x < 2 ^ 32) :
    (BitVec.ofNat 32 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

private theorem bv32_ofNat_u8_toNat (x : UInt8) :
    (BitVec.ofNat 32 x.toNat).toNat = x.toNat := by
  have hx : x.toNat < 2 ^ 32 := by have := x.toBitVec.isLt; change x.toNat < 2 ^ 8 at this; omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

private theorem bitvec32_shl_bv1 (v : BitVec 32) : (v <<< (1 : BitVec 32)) = v <<< (1 : Nat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft]

private theorem bitvec_shl1_toNat_le (v : BitVec 32) (hv : v.toNat < 2 ^ 31) :
    (BitVec.setWidth 64 (v <<< 1)).toNat = 2 * v.toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one,
    Nat.mod_eq_of_lt (by omega : v.toNat * 2 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : v.toNat * 2 < 2 ^ 64)]
  omega

private theorem bitvec_shl1_or_xor1_exact (v0 : BitVec 32) (rhs : UInt8)
    (hv0 : v0.toNat < 2 ^ 31) (hrhs : rhs.toNat ≤ 1) :
    (BitVec.setWidth 64 ((v0 <<< 1) ||| (BitVec.ofNat 32 rhs.toNat ^^^ 1))).toNat =
      2 * v0.toNat + (rhs.toNat ^^^ 1) := by
  exact bitvec_shl1_or_xor1 v0 rhs hv0 hrhs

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

private def baseRecsVarsExpr (memBase recAddr rowOkAddr : Val i64) (h : FullHdr)
    (b : Val i64) (kVal : Val i32) (jDone : Cont []) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32, i32]]) (fun Js =>
    Blocks.cons (fun p =>
      Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 Ty.bool, (Arg.var p.snd.fst, Arg.var kVal, ())⟩
        fun p_1 =>
      Expr.jnz (Arg.var p_1.fst)
        (Expr.let_ ⟨OpCode.add i64, (Arg.var recAddr, Arg.imm 12, ())⟩ fun p_2 =>
        Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.snd.fst, ())⟩ fun p_3 =>
        Expr.let_ ⟨OpCode.mul i64, (Arg.var p_3.fst, Arg.imm 4, ())⟩ fun p_4 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var p_2.fst, Arg.var p_4.fst, ())⟩ fun p_5 =>
        Expr.call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
          (Arg.var memBase, Arg.var p_5.fst, ()) fun p_6 =>
        Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_6.fst, ())⟩ fun p_7 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool, (Arg.var p_7.fst, Arg.var h.cur_vars, ())⟩
          fun p_8 =>
        Expr.jnz (Arg.var p_8.fst) (Expr.ret (Arg.imm false, ()))
          (Expr.group (sig := [[]]) (fun Js_1 =>
            Blocks.cons (fun _ =>
              Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_6.fst, ())⟩ fun p_10 =>
              Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p_11 =>
              Expr.let_ ⟨OpCode.shl i64, (Arg.var p_10.fst, Arg.var p_11.fst, ())⟩ fun p_12 =>
              Expr.let_ ⟨OpCode.add i64, (Arg.var h.values, Arg.var p_12.fst, ())⟩ fun p_13 =>
              Expr.load i8 (Arg.var p_13.fst) fun ld =>
              Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_14 =>
              Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld, ())⟩ fun p_15 =>
              Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_14.fst, ())⟩ fun p_16 =>
              Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool, (Arg.var p_15.fst, Arg.var p_16.fst, ())⟩
                fun p_17 =>
              Expr.jnz (Arg.var p_17.fst) (Expr.ret (Arg.imm false, ()))
                (Expr.let_ ⟨OpCode.add i32, (Arg.var p.snd.fst, Arg.imm 1, ())⟩ fun p =>
                Expr.jump Js.fst (Arg.var p_6.fst, Arg.var p.fst, ())))
            Blocks.nil) fun Js =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ugt i32 Ty.bool, (Arg.var p.snd.fst, Arg.imm 0, ())⟩
            fun p_9 =>
          Expr.jnz (Arg.var p_9.fst)
            (Expr.let_ ⟨OpCode.cmp CmpOp.ule i32 Ty.bool, (Arg.var p_6.fst, Arg.var p.fst, ())⟩
              fun p =>
            Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm false, ())) (Expr.jump Js.fst ()))
            (Expr.jump Js.fst ())))
        (Expr.let_ ⟨OpCode.add i64, (Arg.var rowOkAddr, Arg.var b, ())⟩ fun p =>
        Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_2 =>
        Expr.store (Arg.var p_2.fst) (Arg.var p.fst) (Expr.jump jDone ())))
    Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, ())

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
  have hb32 : (b * 32).toNat = 32 * b.toNat := by
    rw [BitVec.toNat_mul, show (32 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hrec_eq : (baseOff + b * 32).toNat = baseOff.toNat + 32 * b.toNat := by
    rw [BitVec.toNat_add, hb32, Nat.mod_eq_of_lt (by omega)]
  let fVar : Nat → Nat := fun t => (rdU32At wmem (baseOff.toNat + 32 * b.toNat + 12 + 4 * t)).toNat
  let VInv : Tup Val [i32, i32] → Mem 64 → Prop := fun (prev, t, ()) mlv =>
    mlv = ml ∧ t.toNat ≤ kNat ∧
    (0 < t.toNat → prev = rdU32At wmem (baseOff.toNat + 32 * b.toNat + 12 + 4 * (t.toNat - 1))) ∧
    List.Pairwise (· < ·) (List.map fVar (List.range t.toNat)) ∧
    ∀ s < t.toNat, fVar s < h.cur_vars.toNat ∧ vs.values[2 * fVar s]?.getD 0#8 = 0#8
  dsimp only [baseRecsVarsExpr]
  refine wp_loop_inv VInv (fun (_, t, ()) _ => kNat - t.toNat) ?_ ?_
  · intro _ hLoopV
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨rfl, Nat.zero_le _, fun h => absurd h (by simp), by simp,
        fun _ hs => by cases hs⟩
  · rintro _ ⟨prev, t, ⟨⟩⟩ mlv ⟨rfl, ht_le, hprev_eq, hpw, hv_ok⟩ hLoopV
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have htn : t.toNat < kNat := by
            have hlt : t.toNat < kVal.toNat := by assumption
            omega
          have hto64 : (BitVec.setWidth 64 t).toNat = t.toNat := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
          have ht4 : (BitVec.setWidth 64 t * 4).toNat = 4 * t.toNat := by
            rw [BitVec.toNat_mul, hto64, show (4 : BitVec 64).toNat = 4 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
          have hoff : (baseOff + b * 32 + 12 + BitVec.setWidth 64 t * 4).toNat =
              baseOff.toNat + 32 * b.toNat + 12 + 4 * t.toNat := by
            rw [BitVec.toNat_add, BitVec.toNat_add, hrec_eq, ht4,
              show (12 : BitVec 64).toNat = 12 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          refine base_vg_rd32 hRd32 (by rw [hoff]; omega) hw64 hm1 ?_
          rw [hoff]
          let vj := rdU32At wmem (baseOff.toNat + 32 * b.toNat + 12 + 4 * t.toNat)
          sym =>
            fsteps_nogrp
            ftactic =>
                have hvj_lt : vj.toNat < h.cur_vars.toNat := by
                  have hnle : ¬ h.cur_vars.toNat ≤ vj.toNat % 2 ^ 64 := by assumption
                  rw [Nat.mod_eq_of_lt (by have := vj.isLt; omega)] at hnle
                  omega
                refine wp_join_group (ts := []) (fun () ml_j =>
                  ml_j = mlv ∧ List.Pairwise (· < ·) (List.map fVar (List.range (t.toNat + 1))) ∧
                  ∀ s < t.toNat + 1, fVar s < h.cur_vars.toNat ∧
                    (s < t.toNat → vs.values[2 * fVar s]?.getD 0#8 = 0#8)) ?_ ?_
                · rintro _ ⟨⟩ ml_j ⟨hml_j, hpw1, hv_ok1⟩
                  subst ml_j
                  rw [Blocks.get_here]
                  have hvj64 :
                      (BitVec.setWidth 64 vj <<< (1 : Nat)).toNat = 2 * vj.toNat := by
                    have hdim : dimacsBound = 2 ^ 28 := rfl
                    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
                      Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega),
                      Nat.mod_eq_of_lt (by omega)]
                    omega
                  have hm_carved := hm1
                  unfold BaseRecsMemInv BaseRecsCarvedMem at hm_carved
                  have ht_inc : (t + 1).toNat = t.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  sym =>
                    fsteps_nogrp
                    · ftactic => rw [ht_inc]; omega
                    · ftactic =>
                        have hv2_eq : vs.values[2 * vj.toNat]?.getD 0#8 = 0#8 := by
                          have hse : BitVec.signExtend 32 vs.values[2 * vj.toNat] = 0#32 := by
                            have h1 : BitVec.signExtend 32 vs.values[2 * vj.toNat / 1] =
                                BitVec.ofNat 32 0 := by assumption
                            simpa [Nat.div_one] using h1
                          have h8 : vs.values[2 * vj.toNat]'(by omega) = 0#8 := by
                            have hdom := hx.inv.witness.vals_domain (2 * vj.toNat) (by omega)
                            rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hdom
                            rcases hdom with h0v | h1v | h255v
                            · exact h0v
                            · rw [h1v] at hse; cases hse
                            · rw [h255v] at hse; cases hse
                          rw [List.getElem?_eq_getElem (by omega), Option.getD_some, h8]
                        refine ⟨rfl, ?_, ?_, ?_, ?_⟩
                        · rw [ht_inc]; omega
                        · intro _; rw [ht_inc]; simp
                        · rw [ht_inc]; exact hpw1
                        · intro s hs; rw [ht_inc] at hs
                          rcases hv_ok1 s hs with ⟨hs_lt, hs_old⟩
                          refine ⟨hs_lt, ?_⟩
                          by_cases hst : s = t.toNat
                          · subst hst; exact hv2_eq
                          · exact hs_old (by omega)
                · intro _ hJoinV
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have ht_pos : 0 < t.toNat := by
                          have hpos : (0 : BitVec 32).toNat < t.toNat := by assumption
                          simpa using hpos
                        have hlt_all : ∀ s < t.toNat, fVar s < fVar t.toNat := by
                          intro s hs
                          have hpeq := hprev_eq ht_pos
                          have hpv : prev.toNat < vj.toNat := by
                            dsimp only [vj]
                            have hle : ¬ (rdU32At wmem
                                (baseOff.toNat + 32 * b.toNat + 12 + 4 * t.toNat)).toNat ≤
                                prev.toNat := by assumption
                            omega
                          rw [hpeq] at hpv
                          by_cases hsl : s = t.toNat - 1
                          · subst hsl; exact hpv
                          · have hpwg := List.pairwise_iff_getElem.mp hpw
                            have hmem := hpwg s (t.toNat - 1) (by simp; omega) (by simp; omega)
                              (by omega)
                            simp only [List.getElem_map, List.getElem_range] at hmem
                            exact Nat.lt_trans hmem hpv
                        refine ⟨rfl, pairwise_range_snoc hpw hlt_all, fun s hs => ?_⟩
                        by_cases hst : s = t.toNat
                        · subst hst; exact ⟨hvj_lt, fun h => by omega⟩
                        · have := hv_ok s (by omega)
                          exact ⟨this.1, fun _ => this.2⟩
                    · ftactic =>
                        have ht0 : t.toNat = 0 := by
                          have hn : ¬ (0 : BitVec 32).toNat < t.toNat := by assumption
                          rw [show (0 : BitVec 32).toNat = 0 from rfl] at hn
                          omega
                        have hvj0 : fVar 0 < h.cur_vars.toNat := by
                          simpa [fVar, ht0, vj] using hvj_lt
                        rw [ht0]
                        refine ⟨rfl, by simp [fVar], fun s hs => ?_⟩
                        have hs0 : s = 0 := by omega
                        subst hs0; exact ⟨hvj0, fun h => by omega⟩
      · ftactic =>
          have hteq : t.toNat = kNat := by
            have hn : ¬ t.toNat < kVal.toNat := by assumption
            omega
          have haddr : (memBase + BitVec.ofNat 64 rowOkOff + b) - memBase =
              BitVec.ofNat 64 (rowOkOff + b.toNat) := by
            rw [BitVec.add_assoc, bv64_add_sub_left]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : rowOkOff < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : rowOkOff + b.toNat < 2 ^ 64)]
          have haddr_off : (memBase + BitVec.ofNat 64 rowOkOff + b - memBase).toNat =
              rowOkOff + b.toNat := by
            rw [haddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hm_carved := hm1
          unfold BaseRecsMemInv BaseRecsCarvedMem at hm_carved
          sym =>
            fsteps_nogrp
            ftactic =>
                rename_i m' pk hpk_eq hpk_len hm'
                have hzero : Int.toBytes 1 (0 : Int) = [0] := rfl
                have hpk_set : pk = wmem.set (rowOkOff + b.toNat) (UInt8.ofBitVec 0#8) := by
                  rw [hpk_eq, show (0#8 : BitVec 8).toInt = 0 by decide, hzero]
                  exact take_singleton_drop_eq_set (by omega) 0
                subst hpk_set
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
                have hchk' := base_recs_set_checked hbn hbnd1
                  (by omega : rowOkOff + b.toNat < wmem.length)
                  hchk hwf (fun hk1 => absurd hk1 hkndne1) (fun _ => rfl)
                refine hjDone _ m' (by simp [List.length_set])
                  (fun i hi => by
                    rw [List.getElem?_set_ne (by omega : rowOkOff + b.toNat ≠ i)]; exact hpre i hi)
                  (fun i hi1 hi2 => by
                    rw [List.getElem?_set_ne (by omega : rowOkOff + b.toNat ≠ i)]
                    exact hpostR i hi1 hi2)
                  hchk' ?_
                unfold BaseRecsMemInv BaseRecsCarvedMem; exact sep_cast hm' (by ac_rfl)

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
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv LoopInv (fun (b, ()) _ => nBase.toNat - b.toNat) ?_ ?_
      · intro _ hLoop
        sym =>
          fsteps_nogrp
          ftactic =>
            exact ⟨wmem0, Nat.zero_le _, rfl, (fun _ _ => rfl), (fun _ _ _ => rfl),
              (fun _ h0 => by cases h0), hm0⟩
      · rintro _ ⟨b, ⟨⟩⟩ ml ⟨wmem, hb_le, hwlen', hpre, hpostR, hchk, hm1⟩ hLoop
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hbn : b.toNat < nBase.toNat := by assumption
              have hw64 : wmem.length < 2 ^ 64 := by omega
              have hb32 : (b * 32).toNat = 32 * b.toNat := by
                rw [BitVec.toNat_mul, show (32 : BitVec 64).toNat = 32 from rfl,
                  Nat.mod_eq_of_lt (by omega)]; omega
              have hrec_eq : (baseOff + b * 32).toNat = baseOff.toNat + 32 * b.toNat := by
                rw [BitVec.toNat_add, hb32, Nat.mod_eq_of_lt (by omega)]
              refine base_vg_rd8 hRd8 (by rw [hrec_eq]; omega) hw64 hm1 ?_
              rw [hrec_eq]
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hrec1 : (baseOff + b * 32 + 1).toNat =
                      baseOff.toNat + 32 * b.toNat + 1 := by
                    rw [BitVec.toNat_add, hrec_eq, show (1 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  refine base_vg_rd8 hRd8 (by rw [hrec1]; omega) hw64 hm1 ?_
                  rw [hrec1]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hrec2 : (baseOff + b * 32 + 2).toNat =
                          baseOff.toNat + 32 * b.toNat + 2 := by
                        rw [BitVec.toNat_add, hrec_eq, show (2 : BitVec 64).toNat = 2 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      refine base_vg_rd8 hRd8 (by rw [hrec2]; omega) hw64 hm1 ?_
                      rw [hrec2]
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact hPost false wmem ml hwlen' hpre hpostR
                              (fun hf => Bool.noConfusion hf) (baseRecsMemInv_restore hm1)
                        · ftactic =>
                            refine wp_join_group (ts := []) (fun () ml' =>
                              ∃ wmem', wmem'.length = wmem.length ∧
                                (∀ i < rowOkOff, wmem'[i]? = wmem0[i]?) ∧
                                (∀ i, rowOkOff + nBase.toNat ≤ i → i < memCap →
                                  wmem'[i]? = wmem0[i]?) ∧
                                BaseRecsChecked wmem' baseOff.toNat rowOkOff (b.toNat + 1)
                                  F_cur h.cur_vars.toNat vs.values ∧
                                BaseRecsMemInv hp h ext vs memBase R wmem' ml') ?_ ?_
                            · rintro _ ⟨⟩ ml' ⟨wmem', hw', hpre', hpostR', hchk', hm'⟩
                              rw [Blocks.get_here]
                              have hb_inc : (b + 1).toNat = b.toNat + 1 := by
                                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              sym =>
                                fsteps_nogrp
                                · ftactic => rw [hb_inc]; omega
                                · ftactic =>
                                    refine ⟨wmem', by rw [hb_inc]; omega, hw'.trans hwlen',
                                      hpre', hpostR', by rw [hb_inc]; exact hchk', hm'⟩
                            · intro _ hJoinB
                              have hrhsLe : (rdU8 wmem (baseOff.toNat + 32 * b.toNat + 2)).toNat ≤
                                  1 := by
                                have hnot : ¬ (1 : BitVec 32).toNat <
                                    (rdU8 wmem (baseOff.toNat + 32 * b.toNat + 2)).toNat % 2 ^ 32 :=
                                  by assumption
                                have hlt32 :
                                    (rdU8 wmem (baseOff.toNat + 32 * b.toNat + 2)).toNat <
                                      2 ^ 32 :=
                                  Nat.lt_trans (rdU8 wmem _).toBitVec.isLt (by decide)
                                rw [Nat.mod_eq_of_lt hlt32] at hnot
                                exact Nat.not_lt.mp hnot
                              let rhs8 := rdU8 wmem (baseOff.toNat + 32 * b.toNat + 2)
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    exact hPost false wmem ml hwlen' hpre hpostR
                                      (fun hf => Bool.noConfusion hf) (baseRecsMemInv_restore hm1)
                                · ftactic =>
                                    have hrec12 : (baseOff + b * 32 + 12).toNat =
                                        baseOff.toNat + 32 * b.toNat + 12 := by
                                      rw [BitVec.toNat_add, hrec_eq,
                                        show (12 : BitVec 64).toNat = 12 from rfl,
                                        Nat.mod_eq_of_lt (by omega)]
                                    refine base_vg_rd32 hRd32 (by rw [hrec12]; omega) hw64 hm1 ?_
                                    rw [hrec12]
                                    let v0 := rdU32At wmem (baseOff.toNat + 32 * b.toNat + 12)
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact hPost false wmem ml hwlen' hpre hpostR
                                            (fun hf => Bool.noConfusion hf)
                                            (baseRecsMemInv_restore hm1)
                                      · ftactic =>
                                          have hv0 : v0.toNat < h.cur_vars.toNat := by
                                            have hn : ¬ h.cur_vars.toNat ≤ v0.toNat % 2 ^ 64 := by
                                              assumption
                                            rw [Nat.mod_eq_of_lt (by have := v0.isLt; omega)] at hn
                                            omega
                                          have hv0_31 : v0.toNat < 2 ^ 31 := by
                                            have hdb : dimacsBound = 2 ^ 28 := rfl
                                            omega
                                          have hidx_eq := bitvec_shl1_or_xor1_exact v0 rhs8 hv0_31
                                            hrhsLe
                                          have hxor_le : rhs8.toNat ^^^ 1 ≤ 1 := by
                                            rcases (by dsimp only [rhs8]; omega :
                                                rhs8.toNat = 0 ∨ rhs8.toNat = 1) with hr | hr
                                            · rw [hr, show (0 ^^^ 1 : Nat) = 1 from rfl]; omega
                                            · rw [hr, show (1 ^^^ 1 : Nat) = 0 from rfl]; omega
                                          have hlidx : 2 * v0.toNat + (rhs8.toNat ^^^ 1) <
                                              vs.values.length := by
                                            rw [hvals_len]
                                            rcases (by dsimp only [rhs8]; omega :
                                                rhs8.toNat = 0 ∨ rhs8.toNat = 1) with hr | hr
                                            · rw [hr, show (0 ^^^ 1 : Nat) = 1 from rfl]; omega
                                            · rw [hr, show (1 ^^^ 1 : Nat) = 0 from rfl]; omega
                                          have hload_eq : BitVec.setWidth 64
                                              (v0 <<< 1 ||| BitVec.ofNat 32 rhs8.toNat ^^^ 1) =
                                              BitVec.ofNat 64
                                                (2 * v0.toNat + (rhs8.toNat ^^^ 1)) := by
                                            apply BitVec.eq_of_toNat_eq
                                            rw [hidx_eq, BitVec.toNat_ofNat,
                                              Nat.mod_eq_of_lt (by omega)]
                                          have hOneWrap : (@OfNat.ofNat Nat
                                              (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                                              (instOfNatNat
                                                (@OfNat.ofNat Nat 1 (instOfNatNat 1)))) =
                                              (1 : Nat) := rfl
                                          have haddr : (memBase + BitVec.ofNat 64 rowOkOff + b) -
                                              memBase = BitVec.ofNat 64 (rowOkOff + b.toNat) := by
                                            rw [BitVec.add_assoc, bv64_add_sub_left]
                                            apply BitVec.eq_of_toNat_eq
                                            simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                                              Nat.mod_eq_of_lt (by omega : rowOkOff < 2 ^ 64),
                                              Nat.mod_eq_of_lt
                                                (by omega : rowOkOff + b.toNat < 2 ^ 64)]
                                          have haddr_off :
                                              (memBase + BitVec.ofNat 64 rowOkOff + b -
                                                memBase).toNat = rowOkOff + b.toNat := by
                                            rw [haddr, BitVec.toNat_ofNat,
                                              Nat.mod_eq_of_lt (by omega)]
                                          have hm_carved := hm1
                                          unfold BaseRecsMemInv BaseRecsCarvedMem at hm_carved
                                          dsimp only [v0, rhs8] at hload_eq
                                          rw [hOneWrap, hload_eq]
                                          have hlidx_bv :
                                              (BitVec.ofNat 64
                                                (2 * v0.toNat + (rhs8.toNat ^^^ 1))).toNat <
                                                vs.values.length := by
                                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                            exact hlidx
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                exact hPost false wmem ml hwlen' hpre hpostR
                                                  (fun hf => Bool.noConfusion hf)
                                                  (baseRecsMemInv_restore hm1)
                                            · ftactic =>
                                                rename_i m' pk hpk_eq hpk_len hm'
                                                have hone : Int.toBytes 1 (1 : Int) = [1] := rfl
                                                have hpk_set : pk = wmem.set (rowOkOff + b.toNat)
                                                    (UInt8.ofBitVec 1#8) := by
                                                  rw [hpk_eq,
                                                    show (1#8 : BitVec 8).toInt = 1 by decide,
                                                    hone]
                                                  exact take_singleton_drop_eq_set (by omega) 1
                                                subst hpk_set
                                                have hknd1 :
                                                    baseRecKind wmem baseOff.toNat b.toNat = 1 := by
                                                  have heq : BitVec.ofNat 32
                                                      (rdU8 wmem
                                                        (baseOff.toNat + 32 * b.toNat)).toNat =
                                                      1 := by assumption
                                                  have htn := congrArg BitVec.toNat heq
                                                  rw [bv32_ofNat_u8_toNat] at htn
                                                  exact htn
                                                have hk1 :
                                                    baseRecK wmem baseOff.toNat b.toNat = 1 := by
                                                  have heq : BitVec.ofNat 32
                                                      (rdU8 wmem
                                                        (baseOff.toNat + 32 * b.toNat + 1)).toNat =
                                                      1 := by assumption
                                                  have htn := congrArg BitVec.toNat heq
                                                  rw [bv32_ofNat_u8_toNat] at htn
                                                  exact htn
                                                have hsle : (BitVec.signExtend 32
                                                    vs.values[2 * v0.toNat +
                                                      (rhs8.toNat ^^^ 1)]).sle 0#32 = false := by
                                                  simp only [BitVec.toNat_ofNat,
                                                    Nat.mod_eq_of_lt
                                                      (by have := hxor_le; omega :
                                                        2 * v0.toNat + (rhs8.toNat ^^^ 1) <
                                                          2 ^ 64)] at *
                                                  grind
                                                have hval_eq :
                                                    vs.values[2 * v0.toNat +
                                                      (rhs8.toNat ^^^ 1)] = 1#8 := by
                                                  have hdom := hx.inv.witness.vals_domain
                                                    (2 * v0.toNat + (rhs8.toNat ^^^ 1))
                                                    (by
                                                      rcases (by dsimp only [rhs8]; omega :
                                                          rhs8.toNat = 0 ∨ rhs8.toNat = 1)
                                                        with hr | hr
                                                      · rw [hr, show (0 ^^^ 1 : Nat) = 1 from rfl]
                                                        omega
                                                      · rw [hr, show (1 ^^^ 1 : Nat) = 0 from rfl]
                                                        omega)
                                                  rw [List.getElem?_eq_getElem hlidx,
                                                    Option.getD_some] at hdom
                                                  rcases hdom with h0v | h1v | h255v
                                                  · rw [h0v] at hsle; simp at hsle
                                                  · exact h1v
                                                  · rw [h255v] at hsle; simp at hsle
                                                have hslt : (vs.values[2 * v0.toNat +
                                                    (rhs8.toNat ^^^ 1)]?.getD 0#8).slt 0#8 =
                                                    false := by
                                                  rw [List.getElem?_eq_getElem hlidx,
                                                    Option.getD_some, hval_eq]; decide
                                                have hne : vs.values[2 * v0.toNat +
                                                    (rhs8.toNat ^^^ 1)]?.getD 0#8 ≠ 0#8 := by
                                                  rw [List.getElem?_eq_getElem hlidx,
                                                    Option.getD_some, hval_eq]; decide
                                                have hxs := base_recs_unit_sound hx hv0 hrhsLe hslt
                                                  hne
                                                have hrhsEq :
                                                    baseRecRhs wmem baseOff.toNat b.toNat =
                                                      rhs8.toBitVec :=
                                                  BitVec.eq_of_toNat_eq
                                                    (by simp [baseRecRhs, rhs8])
                                                have hwf : BaseRecWf wmem baseOff.toNat
                                                    h.cur_vars.toNat vs.values b.toNat := by
                                                  unfold BaseRecWf; dsimp only
                                                  rw [ite_eq_left hknd1, hrhsEq]
                                                  exact ⟨by simpa [rhs8] using hrhsLe, hk1, hv0,
                                                    by simpa [rhs8] using hslt,
                                                    by simpa [rhs8] using hne⟩
                                                have hvars1 :
                                                    baseRecVars wmem baseOff.toNat b.toNat =
                                                      [v0.toNat] := by
                                                  simp [baseRecVars,
                                                    show (rdU8 wmem (baseOff.toNat + 32 * b.toNat +
                                                      1)).toNat = 1 from hk1, v0]
                                                have hchk' := base_recs_set_checked hbn hbnd1
                                                  (by omega : rowOkOff + b.toNat < wmem.length)
                                                  hchk hwf
                                                  (fun _ => ⟨rfl, by
                                                    rw [hvars1, hrhsEq]; exact hxs⟩)
                                                  (fun hnk => absurd hknd1 hnk)
                                                refine
                                                  ⟨wmem.set (rowOkOff + b.toNat)
                                                    (UInt8.ofBitVec 1#8),
                                                  by simp [List.length_set],
                                                  (fun i hi => by
                                                    rw [List.getElem?_set_ne
                                                      (by omega : rowOkOff + b.toNat ≠ i)]
                                                    exact hpre i hi),
                                                  (fun i hi1 hi2 => by
                                                    rw [List.getElem?_set_ne
                                                      (by omega : rowOkOff + b.toNat ≠ i)]
                                                    exact hpostR i hi1 hi2),
                                                  hchk', ?_⟩
                                                unfold BaseRecsMemInv BaseRecsCarvedMem
                                                exact sep_cast hm' (by ac_rfl)
                                · ftactic =>
                                    refine wp_join_group (ts := []) (fun () ml_a => ml_a = ml ∧
                                      (baseRecKind wmem baseOff.toNat b.toNat = 2 ∨
                                       baseRecKind wmem baseOff.toNat b.toNat = 3)) ?_ ?_
                                    · rintro _ ⟨⟩ ml_a ⟨hml_a, hk23_or⟩
                                      subst ml_a
                                      rw [Blocks.get_here]
                                      refine wp_join_group (ts := []) (fun () ml_b => ml_b = ml ∧
                                        (baseRecKind wmem baseOff.toNat b.toNat = 2 →
                                          baseRecK wmem baseOff.toNat b.toNat = 2)) ?_ ?_
                                      · rintro _ ⟨⟩ ml_b ⟨hml_b, hk2_imp⟩
                                        subst ml_b
                                        rw [Blocks.get_here]
                                        refine wp_join_group (ts := []) (fun () ml_c =>
                                          ml_c = ml ∧
                                          (baseRecKind wmem baseOff.toNat b.toNat = 3 →
                                            2 ≤ baseRecK wmem baseOff.toNat b.toNat ∧
                                            baseRecK wmem baseOff.toNat b.toNat ≤ 5)) ?_ ?_
                                        · rintro _ ⟨⟩ ml_c ⟨hml_c, hk3_imp⟩
                                          subst ml_c
                                          rw [Blocks.get_here]
                                          have hknd23 :
                                              (baseRecKind wmem baseOff.toNat b.toNat = 2 ∧
                                                baseRecK wmem baseOff.toNat b.toNat = 2) ∨
                                              (baseRecKind wmem baseOff.toNat b.toNat = 3 ∧
                                                2 ≤ baseRecK wmem baseOff.toNat b.toNat ∧
                                                baseRecK wmem baseOff.toNat b.toNat ≤ 5) := by
                                            rcases hk23_or with h2 | h3
                                            · exact Or.inl ⟨h2, hk2_imp h2⟩
                                            · have := hk3_imp h3
                                              exact Or.inr ⟨h3, this.1, this.2⟩
                                          refine vg_check_base_recs_vars_wp hRd32 hx hbn nBase.isLt
                                            hwlen0 hwlen' hcap hbnd1 hbnd2 hpre hpostR hchk hrhsLe
                                            ?_ hknd23 hm1
                                            (hPost false wmem ml hwlen' hpre hpostR
                                              (fun hf => Bool.noConfusion hf)
                                              (baseRecsMemInv_restore hm1))
                                            (fun wmem' ml' hw' hpr' hpo' hck' hm' =>
                                              hJoinB () ml' ⟨wmem', hw', hpr', hpo', hck', hm'⟩)
                                          rw [bv32_ofNat_u8_toNat]
                                          rfl
                                        · intro _ hJoinK3
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                exact hPost false wmem ml hwlen' hpre hpostR
                                                  (fun hf => Bool.noConfusion hf)
                                                  (baseRecsMemInv_restore hm1)
                                            · ftactic =>
                                                exact hPost false wmem ml hwlen' hpre hpostR
                                                  (fun hf => Bool.noConfusion hf)
                                                  (baseRecsMemInv_restore hm1)
                                            · ftactic =>
                                                refine ⟨rfl, fun _ => ?_⟩
                                                have hge : ¬ (rdU8 wmem
                                                    (baseOff.toNat + 32 * b.toNat + 1)).toNat %
                                                    2 ^ 32 < 2 := by assumption
                                                have hle : ¬ 5 < (rdU8 wmem
                                                    (baseOff.toNat + 32 * b.toNat + 1)).toNat %
                                                    2 ^ 32 := by assumption
                                                have hlt32 : (rdU8 wmem
                                                    (baseOff.toNat + 32 * b.toNat + 1)).toNat <
                                                    2 ^ 32 :=
                                                  Nat.lt_trans (rdU8 wmem
                                                    (baseOff.toNat + 32 * b.toNat + 1)
                                                    ).toBitVec.isLt (by decide)
                                                rw [Nat.mod_eq_of_lt hlt32] at hge hle
                                                exact ⟨Nat.not_lt.mp hge, Nat.not_lt.mp hle⟩
                                            · ftactic =>
                                                refine ⟨rfl, fun h3 => by
                                                  have hne : BitVec.ofNat 32 (rdU8 wmem
                                                      (baseOff.toNat + 32 * b.toNat)).toNat ≠
                                                      3 := by assumption
                                                  exfalso; apply hne
                                                  rw [baseRecKind] at h3; simp [h3]⟩
                                      · intro _ hJoinK2
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              exact hPost false wmem ml hwlen' hpre hpostR
                                                (fun hf => Bool.noConfusion hf)
                                                (baseRecsMemInv_restore hm1)
                                          · ftactic =>
                                              refine ⟨rfl, fun _ => ?_⟩
                                              have heq : BitVec.ofNat 32 (rdU8 wmem
                                                  (baseOff.toNat + 32 * b.toNat + 1)).toNat =
                                                  2 := by
                                                assumption
                                              have htn := congrArg BitVec.toNat heq
                                              rw [bv32_ofNat_u8_toNat] at htn
                                              exact htn
                                          · ftactic =>
                                              refine ⟨rfl, fun h2 => by
                                                have hne : BitVec.ofNat 32 (rdU8 wmem
                                                    (baseOff.toNat + 32 * b.toNat)).toNat ≠ 2 := by
                                                  assumption
                                                exfalso; apply hne
                                                rw [baseRecKind] at h2; simp [h2]⟩
                                    · intro _ hJoinK23
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            refine ⟨rfl, Or.inl ?_⟩
                                            have heq : BitVec.ofNat 32 (rdU8 wmem
                                                (baseOff.toNat + 32 * b.toNat)).toNat = 2 := by
                                              assumption
                                            have htn := congrArg BitVec.toNat heq
                                            rw [bv32_ofNat_u8_toNat] at htn
                                            exact htn
                                        · ftactic =>
                                            refine ⟨rfl, Or.inr ?_⟩
                                            have heq : BitVec.ofNat 32 (rdU8 wmem
                                                (baseOff.toNat + 32 * b.toNat)).toNat = 3 := by
                                              assumption
                                            have htn := congrArg BitVec.toNat heq
                                            rw [bv32_ofNat_u8_toNat] at htn
                                            exact htn
                                        · ftactic =>
                                            exact hPost false wmem ml hwlen' hpre hpostR
                                              (fun hf => Bool.noConfusion hf)
                                              (baseRecsMemInv_restore hm1)
          · ftactic =>
              have hbeq : b.toNat = nBase.toNat := by
                have hnlt : ¬ b.toNat < nBase.toNat := by assumption
                omega
              exact hPost true wmem ml hwlen' hpre hpostR
                (by simpa [hbeq] using hchk) (baseRecsMemInv_restore hm1)

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm