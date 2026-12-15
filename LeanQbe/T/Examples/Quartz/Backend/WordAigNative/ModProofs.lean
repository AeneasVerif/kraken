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

private theorem add1_comm (a b : Nat) : a + 1 + b = a + (b + 1) :=
  (Nat.add_assoc a 1 b).trans (congrArg (a + ·) (Nat.add_comm 1 b))
private theorem lt_of_succ_lt_one_add {j n : Nat} (h : j + 1 < 1 + n) : j < n := by
  rw [Nat.add_comm 1 n] at h; exact Nat.lt_of_succ_lt_succ h
private theorem lt32_lt64 {a : Nat} (ha : a < 2 ^ 32) : a < 2 ^ 64 := Nat.lt_trans ha (by decide)
private theorem lt32_mul_lt64 {a : Nat} (ha : a < 2 ^ 32) : a * 2 ^ 32 < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha (by decide : 0 < 2 ^ 32)) (by decide)
private theorem lt32_pack_lt64 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    a * 2 ^ 32 + b < 2 ^ 64 := by
  have h1 : a * 2 ^ 32 + 2 ^ 32 ≤ 2 ^ 32 * 2 ^ 32 := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ha
  have h2 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) (h2 ▸ h1)
private theorem lt_of_add_l {a b c : Nat} (h : a + b < c) : b < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_left b a) h
private theorem lt_of_add_r {a b c : Nat} (h : a + b < c) : a < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_right a b) h
private theorem base_lt_of_fit {b n s : Nat} (h : b + 1 + n ≤ s) : b < s :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right Nat.zero_lt_one)
    (Nat.le_trans (Nat.le_add_right _ n) h)
private theorem base_add_lt_of_fit {b n s u : Nat} (h : b + 1 + n ≤ s) (hu : u < 1 + n) :
    b + u < s := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hu b) (Nat.add_assoc b 1 n ▸ h)
private theorem u32_add1_add_lt64 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    a + 1 + b < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add ha (by decide : 1 < 2 ^ 32)) hb) (by decide)
private theorem cec_off2_lt64 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    20 + 8 * a + 8 * b < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left ha (by decide)) 20)
    (Nat.mul_lt_mul_of_pos_left hb (by decide))) (by decide)
private theorem add_sub1_sub_add1 {s n : Nat} (h : s < n) : s + ((n - 1 - s) + 1) = n := by
  rw [Nat.sub_right_comm, Nat.sub_add_cancel (Nat.sub_pos_of_lt h),
    Nat.add_sub_of_le (Nat.le_of_lt h)]
private theorem frameOpsWitOk_slot_bounds {g : Aig} {pkgBs witBs : List UInt8}
    {nFns nFr nSl nSL nAux fnIdx fr slotBase : Nat} :
    ∀ (k s0 opOff : Nat),
      FrameOpsWitOk g pkgBs witBs nFns nFr nSl nSL nAux fnIdx fr slotBase k s0 opOff →
      ∀ j < k,
        mwwSlotLitOff witBs nFns nFr (slotBase + 1 + (s0 + j)) +
          mwwSlotWidth witBs nFns nFr (slotBase + 1 + (s0 + j)) ≤ nSL
  | 0, _, _, _, _, hj => nomatch hj
  | k + 1, s0, opOff, h, j, hj => by
      cases j with
      | zero => simpa only [Nat.add_zero] using h.1.1
      | succ j' =>
          have hSub := frameOpsWitOk_slot_bounds k (s0 + 1) _ h.2 j' (Nat.lt_of_succ_lt_succ hj)
          simpa only [add1_comm s0 j'] using hSub

/-- Every slot `slotBase + u` (`u < 1 + nSt`) in a frame satisfying `FramePost` has valid
slot-literal bounds `mwwSlotLitOff + mwwSlotWidth ≤ nSL` (using the concrete `CEC2` dummy `Aig`
instantiation of `FramePost`). -/
theorem framePost_slot_bounds {pkgBs cecBs witBs : List UInt8} {fr : Nat}
    (hFr : FramePost pkgBs cecBs witBs fr) :
    let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
    let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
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
  let g0 : Aig := Aig.mk (rdU32At cecBs 8).toNat
    (Array.ofFn (n := (rdU32At cecBs 12).toNat) fun i =>
      (rdU32At cecBs (20 + 8 * i.val), rdU32At cecBs (20 + 8 * i.val + 4)))
  rcases hFr g0 rfl Array.size_ofFn (fun _ _ => Array.getElem_ofFn _) with
    ⟨hFnLt, hSlFit, hInW, hInFit, _, hOps⟩
  refine ⟨hFnLt, hSlFit, hInW, hInFit, fun u hu => ?_⟩
  cases u with
  | zero => rw [Nat.add_zero, hInW]; exact hInFit
  | succ j =>
      have hSub := frameOpsWitOk_slot_bounds _ 0 _ hOps j (lt_of_succ_lt_one_add hu)
      simpa only [Nat.zero_add, add1_comm _ j] using hSub

/-- Unpack `(fnIdx <<< 32) ||| fr` for `fnIdx, fr < 2 ^ 32`. -/
theorem bv64_pack_fnFr {fnIdx fr : Nat} (hfn : fnIdx < 2 ^ 32) (hfr : fr < 2 ^ 32) :
    ((BitVec.ofNat 64 fnIdx <<< 32) ||| BitVec.ofNat 64 fr) =
      BitVec.ofNat 64 (fnIdx * 2 ^ 32 + fr) := by
  rw [bv64_shl_nat (n := fnIdx) (s := 32) (lt32_mul_lt64 hfn)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt32_mul_lt64 hfn), Nat.mod_eq_of_lt (lt32_lt64 hfr),
    Nat.mod_eq_of_lt (lt32_pack_lt64 hfn hfr), ← Nat.shiftLeft_eq,
    Nat.shiftLeft_add_eq_or_of_lt hfr]

theorem bv64_unpack_fnIdx {fnIdx fr : Nat} (hfn : fnIdx < 2 ^ 32) (hfr : fr < 2 ^ 32) :
    (BitVec.ofNat 64 (fnIdx * 2 ^ 32 + fr) >>> (32 : Nat)) = BitVec.ofNat 64 fnIdx := by
  rw [bv64_shr_nat (n := fnIdx * 2 ^ 32 + fr) (s := 32) (lt32_pack_lt64 hfn hfr),
    Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hfr, Nat.zero_add]

theorem bv64_unpack_fr {fnIdx fr : Nat} (hfn : fnIdx < 2 ^ 32) (hfr : fr < 2 ^ 32) :
    (BitVec.ofNat 64 (fnIdx * 2 ^ 32 + fr) &&& (0xFFFFFFFF : BitVec 64)) = BitVec.ofNat 64 fr := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt32_pack_lt64 hfn hfr), Nat.mod_eq_of_lt (lt32_lt64 hfr),
    show (0xFFFFFFFF : BitVec 64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hfr]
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
  | k + 1, s0, op0, opCur, hSp, hF, hLast =>
      ⟨hF.1, frameOpsWitOk_snoc k (s0 + 1) _ opCur hSp.2.2.2.2 hF.2
        (by simpa only [add1_comm s0 k] using hLast)⟩
private theorem w2agOpsSpan_drop_prefix {pkgBs : List UInt8} :
    ∀ (k rem op0 opCur endOff : Nat),
      W2agOpsSpan pkgBs (k + rem) op0 endOff →
      W2agOpsSpan pkgBs k op0 opCur →
      W2agOpsSpan pkgBs rem opCur endOff
  | 0, rem, op0, opCur, endOff, hAll, hPref => by
      simp only [W2agOpsSpan] at hPref; subst hPref
      simpa only [Nat.zero_add] using hAll
  | k + 1, rem, op0, opCur, endOff, hAll, hPref => by
      rw [Nat.add_right_comm k 1 rem] at hAll
      exact w2agOpsSpan_drop_prefix k rem _ opCur endOff hAll.2.2.2.2 hPref.2.2.2.2
private theorem mww_u64_ptr (base : BitVec 64) {baseOff : Nat} {w : UInt32}
    (h : baseOff + 8 * w.toNat < 2 ^ 64) :
    base + BitVec.ofNat 64 baseOff + (w.toBitVec.setWidth 64 <<< 3) =
      base + BitVec.ofNat 64 (baseOff + 8 * w.toNat) := by
  rw [extuw_toBitVec, bv64_shl3 (lt_of_add_l h), bv64_add_ofNat base h]
private theorem mww_frMeta_ptr (wit : BitVec 64) {nFns : UInt32}
    (h : 40 + 8 * nFns.toNat < 2 ^ 64) :
    wit + (40 : BitVec 64) + (nFns.toBitVec.setWidth 64 <<< 3) =
      wit + BitVec.ofNat 64 (mwwFrameMetaOff nFns.toNat) := by
  rw [extuw_toBitVec, bv64_shl3 (lt_of_add_l h), bv64_lit_add wit 40 _ h]; rfl
private theorem mww_metaBase_ptr2 (wit : BitVec 64) {nFns nFr : UInt32}
    (h : 40 + 8 * nFns.toNat + 8 * nFr.toNat < 2 ^ 64) :
    wit + (40 : BitVec 64) + (nFns.toBitVec.setWidth 64 <<< 3) +
      (nFr.toBitVec.setWidth 64 <<< 3) =
      wit + BitVec.ofNat 64 (mwwSlotMetaOff nFns.toNat nFr.toNat) := by
  rw [mww_frMeta_ptr wit (lt_of_add_r h), mww_u64_ptr wit (baseOff := mwwFrameMetaOff nFns.toNat) h]
  rfl
private theorem u32_lt_lit_of_mod {a : UInt32} {n : Nat} (hn : n < 2 ^ 64)
    (h : a.toBitVec.toNat % 2 ^ 64 < (OfNat.ofNat n : BitVec 64).toNat) : a.toNat < n := by
  rwa [UInt32.toNat_toBitVec, u32_toNat_mod64, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn] at h
private theorem u32_ge1_of_mod {a : UInt32}
    (h : (1 : BitVec 64).toNat ≤ a.toBitVec.toNat % 2 ^ 64) : 1 ≤ a.toNat := by
  rwa [UInt32.toNat_toBitVec, u32_toNat_mod64, show (1 : BitVec 64).toNat = 1 from rfl] at h
private theorem bv64_w2agOpBytes_sel {t u : UInt32} (hle : t.toNat ≤ 20) :
    (if (t.toBitVec.setWidth 64 == 0) = true
     then (12 : BitVec 64) + ((u.toBitVec.setWidth 64 + 31) >>> 5 <<< 2)
     else if (t.toBitVec.setWidth 64 == 1) = true then (12 : BitVec 64)
     else if ((t.toBitVec.setWidth 64).ule 7 ||
           BitVec.ule 11 (t.toBitVec.setWidth 64) && (t.toBitVec.setWidth 64).ule 13 ||
         BitVec.ule 16 (t.toBitVec.setWidth 64) && (t.toBitVec.setWidth 64).ule 18) = true
       then 16 else 20) = BitVec.ofNat 64 (w2agOpBytes t.toNat u.toNat) := by
  have htLt := t.toNat_lt; have huLt := u.toNat_lt; rw [extuw_toBitVec, extuw_toBitVec]
  by_cases h0 : t.toNat = 0
  · have hu31 : u.toNat + 31 < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_right huLt 31) (by decide)
    have h12 : 12 + 4 * ((u.toNat + 31) / 32) < 2 ^ 64 :=
      Nat.lt_trans (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
        (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.add_lt_add_right huLt 31))
        (by decide)) 12) (by decide)
    rw [h0, w2agOpBytes_0, show (BitVec.ofNat 64 0 == 0) = true from rfl, ite_eq_left rfl,
      bv64_ofNat_add_lit u.toNat 31 hu31, bv64_ushr_5 (u.toNat + 31) hu31,
      bv64_shl2 (lt_of_add_l h12), bv64_lit_add_ofNat 12 _ h12]
  · have hneq0 : (BitVec.ofNat 64 t.toNat == 0) = false := by
      cases h : (BitVec.ofNat 64 t.toNat == 0)
      · rfl
      · exact absurd ((bv64_ofNat_eq_iff (lt32_lt64 htLt) (by decide)).mp (beq_iff_eq.mp h)) h0
    rw [hneq0, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
    exact bv64_w2agOpBytes_nonzero (Nat.pos_of_ne_zero h0) hle
private theorem hdr_fit {o m l : Nat} (h : o + 4 ≤ m) (hl : m ≤ l) : o + 4 ≤ l := Nat.le_trans h hl
private theorem off_fit {o k m len : Nat} (h : o + m ≤ len) (hk : k + 4 ≤ m) :
    o + k + 4 ≤ len := Nat.le_trans (Nat.add_assoc o k 4 ▸ Nat.add_le_add_left hk o) h
private theorem idx_fit {s b n i k len : Nat} (h : b + s * n ≤ len) (hi : i < n)
    (hk : k + 4 ≤ s) : b + s * i + k + 4 ≤ len :=
  Nat.le_trans (Nat.add_assoc (b + s * i) k 4 ▸ Nat.add_le_add_left hk _)
    (Nat.le_trans (Nat.add_assoc b (s * i) s ▸
      Nat.add_le_add_left (Nat.mul_succ s i ▸ Nat.mul_le_mul_left s hi) b) h)
private theorem idx_fit0 {s b n i len : Nat} (h : b + s * n ≤ len) (hi : i < n)
    (hs : 4 ≤ s) : b + s * i + 4 ≤ len := idx_fit (k := 0) h hi (Nat.zero_add 4 ▸ hs)
private theorem idx4_span {b n o w len : Nat} (h : b + 4 * n ≤ len) (hw : o + w ≤ n) :
    b + 4 * o + 4 * w ≤ len :=
  Nat.le_trans (Nat.add_assoc b (4 * o) (4 * w) ▸ Nat.mul_add 4 o w ▸
    Nat.add_le_add_left (Nat.mul_le_mul_left 4 hw) b) h
private theorem lt64_of_le {a l : Nat} (h : a ≤ l) (hl : l < 2 ^ 64) : a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h hl
private theorem idx_lt64 {a len : Nat} (h : a + 4 ≤ len) (h64 : len ≤ 2 ^ 64) : a < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) (Nat.le_trans h h64)
private theorem lt64_of_u32_add {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    a + b < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add ha hb) (by decide)
private theorem wp_load_hdr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bs : List UInt8} {base : BitVec 64} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    {o lim : Nat} (ho : o + 4 ≤ lim) (hlim : lim ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) (hk : wp Γ Q X (k (rdU32At bs o).toBitVec) m) :
    wp Γ Q X (.load i32 (.var (base + OfNat.ofNat o)) k) m :=
  wp_load_u32_eq (off := o) rfl (Nat.le_trans ho hlim) h64 hm hk
private theorem wp_load_u32_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bs : List UInt8} {base a : BitVec 64} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    {o d : Nat} (hp : a = base + BitVec.ofNat 64 o) (hfit : o + d + 4 ≤ bs.length)
    (hlt64 : bs.length < 2 ^ 64) (hm : (Eq (bs.At base) ⋆ R) m)
    (hk : wp Γ Q X (k (rdU32At bs (o + d)).toBitVec) m) :
    wp Γ Q X (.load i32 (.var (a + OfNat.ofNat d)) k) m :=
  wp_load_u32_eq (by rw [hp, bv64_add_lit base o d (idx_lt64 hfit (Nat.le_of_lt hlt64))])
    hfit (Nat.le_of_lt hlt64) hm hk
private theorem bv64_eq0_nat {n : Nat} (hn : n < 2 ^ 64) (h : BitVec.ofNat 64 n = 0#64) :
    n = 0 := (bv64_ofNat_eq_iff hn (by decide)).mp h
private theorem bv64_ne0_pos {n : Nat} (h : BitVec.ofNat 64 n ≠ 0#64) : 0 < n :=
  Nat.pos_of_ne_zero fun h0 => h (h0 ▸ rfl)
private theorem u32_lt_nat_of_mod {a : UInt32} {n : Nat} (hn : n < 2 ^ 64)
    (h : a.toBitVec.toNat % 2 ^ 64 < n % 2 ^ 64) : a.toNat < n := by
  rwa [UInt32.toNat_toBitVec, u32_toNat_mod64, Nat.mod_eq_of_lt hn] at h
private theorem u32_lt_u32_of_mod {a b : UInt32}
    (h : a.toBitVec.toNat % 2 ^ 64 < b.toBitVec.toNat % 2 ^ 64) : a.toNat < b.toNat := by
  rwa [UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, u32_toNat_mod64, u32_toNat_mod64] at h
private theorem u32_add_le_u32_of_mod {a b c : UInt32}
    (h : (a.toBitVec.toNat + b.toBitVec.toNat) % 2 ^ 64 ≤
      c.toBitVec.toNat % 2 ^ 64) : a.toNat + b.toNat ≤ c.toNat := by
  rwa [UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec,
    u32_toNat_mod64, Nat.mod_eq_of_lt (lt64_of_u32_add a.toNat_lt b.toNat_lt)] at h
private theorem u32_add1_add_le_u32_of_mod {a b c : UInt32}
    (h : (a.toBitVec.toNat + (1 : BitVec 64).toNat + b.toBitVec.toNat) % 2 ^ 64 ≤
      c.toBitVec.toNat % 2 ^ 64) : a.toNat + 1 + b.toNat ≤ c.toNat := by
  rwa [UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec,
    u32_toNat_mod64, show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (u32_add1_add_lt64 a.toNat_lt b.toNat_lt)] at h
private theorem u32_ushr1_le_of_mod {w : UInt32} {n : Nat} (hn : n < 2 ^ 64)
    (h : (w.toBitVec >>> 1).toNat % 2 ^ 64 ≤ n % 2 ^ 64) : (w >>> 1).toNat ≤ n := by
  rwa [bv32_ushr1_eq, UInt32.toNat_toBitVec, Nat.mod_eq_of_lt (lt32_lt64 (w >>> 1).toNat_lt),
    Nat.mod_eq_of_lt hn] at h
private theorem u32_ushr1_lt_of_mod {w : UInt32} {n : Nat} (hn : n < 2 ^ 64)
    (h : (w.toBitVec >>> 1).toNat % 2 ^ 64 < n % 2 ^ 64) : (w >>> 1).toNat < n := by
  rwa [bv32_ushr1_eq, UInt32.toNat_toBitVec, Nat.mod_eq_of_lt (lt32_lt64 (w >>> 1).toNat_lt),
    Nat.mod_eq_of_lt hn] at h
private theorem bv64_add_shl2_nat (base : BitVec 64) {o j : Nat} (h : o + 4 * j < 2 ^ 64) :
    base + BitVec.ofNat 64 o + (BitVec.ofNat 64 j <<< 2) = base + BitVec.ofNat 64 (o + 4 * j) := by
  rw [bv64_shl2 (lt_of_add_l h), bv64_add_ofNat base h]
private theorem bv64_add_shl3_nat (base : BitVec 64) {o j : Nat} (h : o + 8 * j < 2 ^ 64) :
    base + BitVec.ofNat 64 o + (BitVec.ofNat 64 j <<< 3) = base + BitVec.ofNat 64 (o + 8 * j) := by
  rw [bv64_shl3 (lt_of_add_l h), bv64_add_ofNat base h]
private theorem mww_fnMeta_ptr (wit : BitVec 64) {w : UInt32} (h : 40 + 8 * w.toNat < 2 ^ 64) :
    wit + (40 : BitVec 64) + (w.toBitVec.setWidth 64 <<< 3) =
      wit + BitVec.ofNat 64 (40 + 8 * w.toNat) := by
  rw [extuw_toBitVec, bv64_shl3 (lt_of_add_l h), bv64_lit_add wit 40 _ h]
private theorem pkg_len_lt64 {pkgBs witBs : List UInt8} (h : PkgTableOkRaw pkgBs witBs) :
    pkgBs.length < 2 ^ 64 :=
  h.2.1 ▸ lt32_lt64 (rdU32At witBs (mwwFnMetaOff + 8 * ((rdU32At witBs 4).toNat - 1) + 4)).toNat_lt
private theorem mww_tot_lt64 {a b c d e f g : Nat}
    (ha : a < 0x1000000) (hb : b < 0x1000000) (hc : c < 0x10000000)
    (hd : d < 0x20000000) (he : e < 0x20000000) (hf : f < 2 ^ 32) (hg : g < 2 ^ 32) :
    40 + 8 * (a + b) + 12 * c + 4 * (d + e + (f + g)) < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add ha hb) (by decide : 0 < 8)) 40)
    (Nat.mul_lt_mul_of_pos_left hc (by decide : 0 < 12)))
    (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add (Nat.add_lt_add hd he) (Nat.add_lt_add hf hg))
      (by decide : 0 < 4))) (by decide)
private theorem mww_tot_eq (a b c d e f g : Nat) :
    40 + 8 * (a + b) + 12 * c + 4 * (d + e + (f + g)) = mwwTotalBytes a b c d e f g := by
  dsimp only [mwwTotalBytes, mwwRmapOff, mwwPoIdxOff, mwwAuxOff, mwwSlotLitsOff,
    mwwSlotMetaOff, mwwFrameMetaOff]; simp only [Nat.mul_add, ← Nat.add_assoc]
private theorem mww_nat_bds {a b c d e f g len : Nat}
    (ha : a < 0x1000000) (hb : b < 0x1000000) (hc : c < 0x10000000)
    (hd : d < 0x20000000) (he : e < 0x20000000) (hf : f < 2 ^ 32) (hg : g < 2 ^ 32)
    (hlen : 40 + 8 * (a + b) + 12 * c + 4 * d + 4 * e + 4 * (f + g) = len) :
    len < 2 ^ 64 ∧ 40 + 8 * a ≤ len ∧ 40 + 8 * a + 8 * b ≤ len ∧
      40 + 8 * (a + b) + 12 * c ≤ len ∧ 40 + 8 * (a + b) + 12 * c + 4 * d ≤ len ∧
      40 + 8 * (a + b) + 12 * c + 4 * d + 4 * e + 4 * f ≤ len ∧
      40 + 8 * (a + b) + 12 * c + 4 * d + 4 * e + 4 * f + 4 * g ≤ len := by
  subst hlen
  have hlt : 40 + 8 * (a + b) + 12 * c + 4 * d + 4 * e + 4 * (f + g) < 2 ^ 64 := by
    have h := mww_tot_lt64 ha hb hc hd he hf hg
    rwa [Nat.mul_add 4 (d + e) (f + g), Nat.mul_add 4 d e, ← Nat.add_assoc, ← Nat.add_assoc] at h
  have h7 : 40 + 8 * (a + b) + 12 * c + 4 * d + 4 * e + 4 * f + 4 * g ≤
      40 + 8 * (a + b) + 12 * c + 4 * d + 4 * e + 4 * (f + g) := by
    rw [Nat.mul_add 4 f g, Nat.add_assoc]; exact Nat.le_refl _
  have h6 := Nat.le_trans (Nat.le_add_right _ (4 * g)) h7
  have h5 := Nat.le_trans (Nat.le_add_right _ (4 * e))
    (Nat.le_trans (Nat.le_add_right _ (4 * f)) h6)
  have h4 := Nat.le_trans (Nat.le_add_right _ (4 * d)) h5
  have h3 := Nat.le_trans (Nat.le_of_eq (by rw [Nat.mul_add, Nat.add_assoc] :
    40 + 8 * a + 8 * b = 40 + 8 * (a + b))) (Nat.le_trans (Nat.le_add_right _ (12 * c)) h4)
  exact ⟨hlt, Nat.le_trans (Nat.le_add_right _ (8 * b)) h3, h3, h4, h5, h6, h7⟩
private theorem mww_core_ctx {pkgBs cecBs witBs : List UInt8} (wit : BitVec 64)
    (hMww : MwwBufWf pkgBs cecBs witBs) :
    let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
    let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
    witBs.length < 2 ^ 64 ∧ 40 + 8 * nFns ≤ witBs.length ∧
      mwwFrameMetaOff nFns + 8 * nFr ≤ witBs.length ∧
      mwwSlotMetaOff nFns nFr + 12 * nSl ≤ witBs.length ∧
      mwwSlotLitsOff nFns nFr nSl + 4 * nSL ≤ witBs.length ∧
      wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) =
        wit + BitVec.ofNat 64 (mwwFrameMetaOff nFns) ∧
      wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
        ((rdU32At witBs 8).toBitVec.setWidth 64 <<< 3) =
        wit + BitVec.ofNat 64 (mwwSlotMetaOff nFns nFr) ∧
      wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
        ((rdU32At witBs 8).toBitVec.setWidth 64 <<< 3) +
        (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) =
        wit + BitVec.ofNat 64 (mwwSlotLitsOff nFns nFr nSl) := by
  obtain ⟨_, hSM, hSL, _, hTot⟩ := mww_layout_bounds hMww
  rcases hMww with ⟨_, _, _, _, _, _, _, _, _, hFnsBd, _, hFrBd, hSlBd, hSLBd, hAxBd, _, _⟩
  obtain ⟨hW64, hFn, hFr, hM, hS, _, _⟩ := mww_nat_bds hFnsBd hFrBd hSlBd hSLBd hAxBd
    (rdU32At witBs 24).toNat_lt (rdU32At witBs 28).toNat_lt hTot
  have hFrP := mww_frMeta_ptr wit (nFns := rdU32At witBs 4) (lt64_of_le hFn hW64)
  have hMP := mww_metaBase_ptr2 wit (nFns := rdU32At witBs 4) (nFr := rdU32At witBs 8)
    (lt64_of_le hFr hW64)
  exact ⟨hW64, hFn, hFr, by rwa [hSM], by rwa [hSL], hFrP, hMP,
    by rw [hMP, mww_slBase_ptr wit (by rw [hSM]; exact lt64_of_le hM hW64)]; rfl⟩
private theorem mww_io_ctx {pkgBs cecBs witBs : List UInt8} {wit p : BitVec 64}
    (hMww : MwwBufWf pkgBs cecBs witBs)
    (hSlP : p = wit + BitVec.ofNat 64 (mwwSlotLitsOff (rdU32At witBs 4).toNat
      (rdU32At witBs 8).toNat (rdU32At witBs 12).toNat)) :
    let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
    let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
    let nAux := (rdU32At witBs 20).toNat; let nPo := (rdU32At witBs 24).toNat
    let nFl := (rdU32At witBs 28).toNat
    mwwPoIdxOff nFns nFr nSl nSL nAux + 4 * nPo ≤ witBs.length ∧
      mwwRmapOff nFns nFr nSl nSL nAux nPo + 4 * nFl ≤ witBs.length ∧
      p + ((rdU32At witBs 16).toBitVec.setWidth 64 <<< 2) +
        ((rdU32At witBs 20).toBitVec.setWidth 64 <<< 2) =
        wit + BitVec.ofNat 64 (mwwPoIdxOff nFns nFr nSl nSL nAux) ∧
      p + ((rdU32At witBs 16).toBitVec.setWidth 64 <<< 2) +
        ((rdU32At witBs 20).toBitVec.setWidth 64 <<< 2) +
        ((rdU32At witBs 24).toBitVec.setWidth 64 <<< 2) =
        wit + BitVec.ofNat 64 (mwwRmapOff nFns nFr nSl nSL nAux nPo) := by
  obtain ⟨_, _, hSL, hAx, hTot⟩ := mww_layout_bounds hMww
  rcases hMww with ⟨_, _, _, _, _, _, _, _, _, hFnsBd, _, hFrBd, hSlBd, hSLBd, hAxBd, _, _⟩
  obtain ⟨hW64, _, _, _, hS, hP, hR⟩ := mww_nat_bds hFnsBd hFrBd hSlBd hSLBd hAxBd
    (rdU32At witBs 24).toNat_lt (rdU32At witBs 28).toNat_lt hTot
  have hAxLe : mwwSlotLitsOff (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat
      (rdU32At witBs 12).toNat + 4 * (rdU32At witBs 16).toNat +
      4 * (rdU32At witBs 20).toNat ≤ witBs.length := by
    rw [hSL]; exact Nat.le_trans (Nat.le_add_right _ _) hP
  have hPoP : p + ((rdU32At witBs 16).toBitVec.setWidth 64 <<< 2) +
      ((rdU32At witBs 20).toBitVec.setWidth 64 <<< 2) =
      wit + BitVec.ofNat 64 (mwwPoIdxOff (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat
        (rdU32At witBs 12).toNat (rdU32At witBs 16).toNat (rdU32At witBs 20).toNat) := by
    rw [hSlP, mww_u32_ptr wit (by rw [hSL]; exact lt64_of_le hS hW64),
      mww_u32_ptr wit (lt64_of_le hAxLe hW64)]; rfl
  refine ⟨by dsimp only [mwwPoIdxOff]; rwa [hAx],
    by dsimp only [mwwRmapOff, mwwPoIdxOff]; rwa [hAx], hPoP,
    by rw [hPoP, mww_u32_ptr wit (by dsimp only [mwwPoIdxOff]; rw [hAx]; exact lt64_of_le hP hW64)]
       rfl⟩
private theorem mww_sl_lit_ptr {witBs : List UInt8} {wit p : BitVec 64} {slot w : Nat}
    (hSlP : p = wit + BitVec.ofNat 64 (mwwSlotLitsOff (rdU32At witBs 4).toNat
      (rdU32At witBs 8).toNat (rdU32At witBs 12).toNat))
    (hSlBd : mwwSlotLitsOff (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat
      (rdU32At witBs 12).toNat + 4 * (rdU32At witBs 16).toNat ≤ witBs.length)
    (hW64 : witBs.length < 2 ^ 64)
    (hfit : mwwSlotLitOff witBs (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat slot + w ≤
      (rdU32At witBs 16).toNat) :
    p + ((rdU32At witBs (mwwSlotMetaOff (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat +
        12 * slot)).toBitVec.setWidth 64 <<< 2) =
      wit + BitVec.ofNat 64 (mwwSlotLitsOff (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat
        (rdU32At witBs 12).toNat + 4 * mwwSlotLitOff witBs (rdU32At witBs 4).toNat
          (rdU32At witBs 8).toNat slot) := by
  dsimp only [mwwSlotLitOff] at hfit
  rw [hSlP, mww_u32_ptr wit (lt64_of_le (Nat.le_trans (Nat.le_add_right _ (4 * w))
    (idx4_span hSlBd hfit)) hW64)]; rfl
private theorem mww_slot_u32_ptr {witBs : List UInt8} {wit p : BitVec 64} {a : UInt32}
    (hMP : p = wit + BitVec.ofNat 64
      (mwwSlotMetaOff (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat))
    (hMBd : mwwSlotMetaOff (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat +
      12 * (rdU32At witBs 12).toNat ≤ witBs.length)
    (hW64 : witBs.length < 2 ^ 64) (hlt : a.toNat < (rdU32At witBs 12).toNat) :
    p + a.toBitVec.setWidth 64 * (12 : BitVec 64) =
      wit + BitVec.ofNat 64
        (mwwSlotMetaOff (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat + 12 * a.toNat) := by
  rw [hMP, extuw_toBitVec, mww_slotMeta_ptr wit
    (idx_lt64 (idx_fit0 hMBd hlt (by decide)) (Nat.le_of_lt hW64))]
private theorem mww_slot_u32_add_ptr {witBs : List UInt8} {wit p : BitVec 64} {a b : UInt32}
    (hMP : p = wit + BitVec.ofNat 64
      (mwwSlotMetaOff (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat))
    (hMBd : mwwSlotMetaOff (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat +
      12 * (rdU32At witBs 12).toNat ≤ witBs.length)
    (hW64 : witBs.length < 2 ^ 64) (hlt : a.toNat + b.toNat < (rdU32At witBs 12).toNat) :
    p + (a.toBitVec.setWidth 64 + b.toBitVec.setWidth 64) * (12 : BitVec 64) =
      wit + BitVec.ofNat 64 (mwwSlotMetaOff (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat +
        12 * (a.toNat + b.toNat)) := by
  rw [hMP, extuw_toBitVec, extuw_toBitVec, bv64_ofNat_add (lt64_of_u32_add a.toNat_lt b.toNat_lt),
    mww_slotMeta_ptr wit (idx_lt64 (idx_fit0 hMBd hlt (by decide)) (Nat.le_of_lt hW64))]

local fc_recipe! split_ret0 :=
  "c0_hsplit_nobound; rotate_left; · c0_hfast_nogrp_nobound; exact hRet0"
local fc_recipe! split_ret0_l := "c0_hsplit_nobound; · c0_hfast_nogrp_nobound; exact hRet0"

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
  subst hpA hpB hnEq; have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  dsimp only [Func.wp, mwCheckEqLitsBody]; c0_hsplit_nobound
  · have hn0 := bv64_eq0_nat (Nat.lt_trans hnLt (by decide)) hc
    c0_hfast_nogrp_nobound; exact hQ 1#64 (Or.inr ⟨rfl, fun j hj => nomatch hn0 ▸ hj⟩)
  · have hnPos := bv64_ne0_pos hc
    let inv (lim : Nat) : Prop :=
      ∀ k < lim, rdU32At witBs (offA + 4 * k) = rdU32At witBs (offB + 4 * k)
    refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ inv n)
      (fun rem xs mL =>
        ∃ j : Nat, j < n ∧ rem = n - j ∧ xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧ inv j)
      (fun _ _ mEnd h => h.1 ▸ hQ 1#64 (Or.inr ⟨rfl, h.2⟩))
      ?_ (fun _ L _ hL => hL n (0, ()) m ⟨0, hnPos, (Nat.sub_zero n).symm, rfl, rfl,
        fun _ hk => nomatch hk⟩)
    rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
    subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
    have hA4 := idx_fit0 hAFit hjLt (by decide); have hB4 := idx_fit0 hBFit hjLt (by decide)
    refine wp_load_u32_eq (bv64_add_shl2_nat wit (idx_lt64 hA4 hW64)) hA4 hW64 hm ?_
    c0_hfast_nogrp_nobound
    refine wp_load_u32_eq (bv64_add_shl2_nat wit (idx_lt64 hB4 hW64)) hB4 hW64 hm ?_
    exact wp_jnz_eq32_u32_inc_bv (P := inv) rfl hjLt (Nat.lt_trans hnLt (by decide)) hRet0 hL hB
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
  obtain ⟨hWLt64, hFnBd, hFrBd', hMetaBd, hSlBd', hFrP, hMetaP, hSlP⟩ := mww_core_ctx wit hMww
  have hPLt64 := pkg_len_lt64 hPkgTab
  rcases hMww with ⟨_, hP64, _, _, hW40, hW64, _, _, _, hFnsBd, _, hFrBd, hSlBd, _, _, _, _⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let frMeta := mwwFrameMetaOff nFns; let metaBase := mwwSlotMetaOff nFns nFr
  let slBase := mwwSlotLitsOff nFns nFr nSl; let gSlot := slotBase + 1 + s
  let outOff := mwwSlotLitOff witBs nFns nFr gSlot
  let outW := mwwSlotWidth witBs nFns nFr gSlot; let chFr := mwwSlotAux witBs nFns nFr gSlot
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hGSlotEq : slotBase + (1 + s) = gSlot := (Nat.add_assoc _ _ _).symm
  have hGSlotLt64 : slotBase + (1 + s) < 2 ^ 64 :=
    hGSlotEq.symm ▸ Nat.lt_trans (Nat.lt_trans hSlLt hSlBd) (by decide)
  have hGSlotFit0 := idx_fit0 hMetaBd hSlLt (by decide)
  have hGSlotFit4 := idx_fit hMetaBd hSlLt (k := 4) (by decide)
  have hGSlotFit8 := idx_fit hMetaBd hSlLt (k := 8) (by decide)
  have hGSlotPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      ((rdU32At witBs 8).toBitVec.setWidth 64 <<< 3) +
      (BitVec.ofNat 64 slotBase + ((1 : BitVec 64) + BitVec.ofNat 64 s)) * (12 : BitVec 64) =
      wit + BitVec.ofNat 64 (metaBase + 12 * gSlot) := by
    rw [hMetaP, bv64_lit_add_ofNat 1 s (lt_of_add_l hGSlotLt64), bv64_ofNat_add hGSlotLt64,
      hGSlotEq, mww_slotMeta_ptr wit (idx_lt64 hGSlotFit0 hW64)]
  dsimp only [Func.wp, mwCheckCallOpBody]; c0_hfast_nogrp_nobound
  repeat (refine wp_load_hdr (by decide) hW40 hW64 hmW ?_; c0_hfast_nogrp_nobound)
  refine wp_load_u32_eq hGSlotPtr hGSlotFit0 hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_add hGSlotPtr hGSlotFit4 hWLt64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_add hGSlotPtr hGSlotFit8 hWLt64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_add rfl (off_fit hOp20 (by decide)) hPLt64 hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_add rfl (off_fit hOp20 (by decide)) hPLt64 hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_add rfl (off_fit hOp20 (by decide)) hPLt64 hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_add rfl (off_fit hOp20 (by decide)) hPLt64 hmP ?_
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat; let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let p2 := (rdU32At pkgBs (opOff + 12)).toNat; let p3 := (rdU32At pkgBs (opOff + 16)).toNat
  have hp1Lt := (rdU32At pkgBs (opOff + 8)).toNat_lt
  have hp2Lt := (rdU32At pkgBs (opOff + 12)).toNat_lt
  have hFn32 : fnIdx < 2 ^ 32 := Nat.lt_trans (Nat.lt_trans hFnLt hFnsBd) (by decide)
  have hFr32 : fr < 2 ^ 32 := Nat.lt_trans (Nat.lt_trans hFrLt hFrBd) (by decide)
  frecipe split_ret0
  have hCalLt : p0 < fnIdx := by
    rw [bv64_unpack_fnIdx hFn32 hFr32, BitVec.toNat_ofNat] at hc
    exact u32_lt_nat_of_mod (lt32_lt64 hFn32) hc
  clear hc; frecipe split_ret0
  have hChLt : chFr < fr := by
    rw [bv64_unpack_fr hFn32 hFr32, BitVec.toNat_ofNat] at hc
    exact u32_lt_nat_of_mod (lt32_lt64 hFr32) hc
  clear hc; c0_hfast_nogrp_nobound; have hChFrLt : chFr < nFr := Nat.lt_trans hChLt hFrLt
  have hChFit0 := idx_fit0 hFrBd' hChFrLt (by decide)
  have hChFit4 := idx_fit hFrBd' hChFrLt (k := 4) (by decide)
  have hChMPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      ((rdU32At witBs (metaBase + 12 * gSlot + 8)).toBitVec.setWidth 64 <<< 3) =
      wit + BitVec.ofNat 64 (frMeta + 8 * chFr) := by
    rw [hFrP, mww_u64_ptr wit (idx_lt64 hChFit0 hW64)]; rfl
  refine wp_load_u32_eq hChMPtr hChFit0 hW64 hmW ?_; frecipe split_ret0
  have hChFnEq : (rdU32At witBs (mwwFrameMetaOff nFns + 8 * chFr)).toNat = p0 :=
    u32_toNat_eq_of_setWidth64 hc
  clear hc; have hChBds := framePost_slot_bounds (hPrevFr chFr hChLt)
  dsimp only [mwwFrameMetaOff, mwwFnMetaOff] at hChBds
  rw [show (rdU32At witBs (40 + 8 * (rdU32At witBs 4).toNat + 8 * chFr)).toNat =
    p0 from hChFnEq] at hChBds
  rcases hChBds with ⟨_, hCSlFit, hCInWS, hCInFit, hCSlots⟩
  have hCalLtFns : p0 < nFns := Nat.lt_trans hCalLt hFnLt; have hCalTab := hPkgTab.2.2 p0 hCalLtFns
  dsimp only [mwwFnMetaOff] at hCalTab
  have hCalFit0 := idx_fit0 hFnBd hCalLtFns (by decide); c0_hfast_nogrp_nobound
  refine wp_load_u32_add hChMPtr hChFit4 hWLt64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (mww_fnMeta_ptr wit (idx_lt64 hCalFit0 hW64)) hCalFit0 hW64 hmW ?_
  c0_hfast_nogrp_nobound
  let cBase := (rdU32At witBs (frMeta + 8 * chFr + 4)).toNat
  let cFnOff := (rdU32At witBs (40 + 8 * p0)).toNat
  have hCSlFit' : cBase + 1 + (rdU32At pkgBs (cFnOff + 12)).toNat ≤ nSl := hCSlFit
  have hCInFit' : mwwSlotLitOff witBs nFns nFr cBase + (rdU32At pkgBs cFnOff).toNat ≤ nSL := hCInFit
  have hCSlots' : ∀ u < 1 + (rdU32At pkgBs (cFnOff + 12)).toNat,
      mwwSlotLitOff witBs nFns nFr (cBase + u) + mwwSlotWidth witBs nFns nFr (cBase + u) ≤ nSL :=
    hCSlots
  have hcFnOff16 : cFnOff + 16 ≤ pkgBs.length := Nat.le_trans hCalTab.1 hCalTab.2.1
  have hCFhPtr : pkg + (rdU32At witBs (40 + 8 * p0)).toBitVec.setWidth 64 =
      pkg + BitVec.ofNat 64 cFnOff := extuw_toBitVec _ ▸ rfl
  refine wp_load_u32_eq hCFhPtr (off_fit hcFnOff16 (k := 0) (by decide)) hP64 hmP ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_add hCFhPtr (off_fit hcFnOff16 (by decide)) hPLt64 hmP ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_add hCFhPtr (off_fit hcFnOff16 (by decide)) hPLt64 hmP ?_
  let cInW := (rdU32At pkgBs cFnOff).toNat; let cOutW := (rdU32At pkgBs (cFnOff + 4)).toNat
  let cOutS := (rdU32At pkgBs (cFnOff + 8)).toNat
  have hcOutSLt : cOutS < 1 + (rdU32At pkgBs (cFnOff + 12)).toNat := hCalTab.2.2.2.2.2.1
  frecipe split_ret0; have hcInEq : cInW = p1 := u32_toNat_eq_of_setWidth64 hc; clear hc
  frecipe split_ret0; have hcOutEq : cOutW = p2 := u32_toNat_eq_of_setWidth64 hc; clear hc
  frecipe split_ret0; have hOutWEq : outW = p2 := u32_toNat_eq_of_setWidth64 hc; clear hc
  frecipe split_ret0; have hargLt : p3 < 1 + s := u32_lt_1add_of_mod (lt_of_add_l hGSlotLt64) hc
  clear hc; c0_hfast_nogrp_nobound
  have hArgSlLt : slotBase + p3 < nSl :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hargLt slotBase) (hGSlotEq.symm ▸ Nat.le_of_lt hSlLt)
  have hArgFit0 := idx_fit0 hMetaBd hArgSlLt (by decide)
  have hArgFit4 := idx_fit hMetaBd hArgSlLt (k := 4) (by decide)
  have hPArgM : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      ((rdU32At witBs 8).toBitVec.setWidth 64 <<< 3) +
      (BitVec.ofNat 64 slotBase + (rdU32At pkgBs (opOff + 16)).toBitVec.setWidth 64) *
        (12 : BitVec 64) = wit + BitVec.ofNat 64 (metaBase + 12 * (slotBase + p3)) := by
    rw [hMetaP, extuw_toBitVec,
      bv64_ofNat_add (Nat.lt_trans (Nat.lt_trans hArgSlLt hSlBd) (by decide)),
      mww_slotMeta_ptr wit (idx_lt64 hArgFit0 hW64)]
  refine wp_load_u32_eq hPArgM hArgFit0 hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_add hPArgM hArgFit4 hWLt64 hmW ?_
  let argOff := mwwSlotLitOff witBs nFns nFr (slotBase + p3)
  let argW := mwwSlotWidth witBs nFns nFr (slotBase + p3)
  have hargFit : argOff + argW ≤ nSL := hPrior p3 hargLt
  frecipe split_ret0; have hargW : argW = p1 := u32_toNat_eq_of_setWidth64 hc
  clear hc; c0_hfast_nogrp_nobound; have hcBaseLtSl : cBase < nSl := base_lt_of_fit hCSlFit'
  refine wp_load_u32_eq (mww_slot_u32_ptr hMetaP hMetaBd hWLt64 hcBaseLtSl)
    (idx_fit0 hMetaBd hcBaseLtSl (by decide)) hW64 hmW ?_; c0_hfast_nogrp_nobound
  let cInOff := mwwSlotLitOff witBs nFns nFr cBase
  have hcInFit' : cInOff + p1 ≤ nSL := hcInEq ▸ hCInFit'
  have hargFit' : argOff + p1 ≤ nSL := hargW ▸ hargFit
  refine stepCall_nz (P := ∀ j < p1, mwwSlotLit witBs nFns nFr nSl cBase j =
      mwwSlotLit witBs nFns nFr nSl (slotBase + p3) j) hRet0 (by
    dsimp only [vals, Arg.val]; exact hEqLits _ m _ X ⟨witBs, wit, slBase + 4 * cInOff,
      slBase + 4 * argOff, p1, _, hW64, hp1Lt, idx4_span hSlBd' hcInFit', idx4_span hSlBd' hargFit',
      mww_sl_lit_ptr hSlP hSlBd' hWLt64 hcInFit', mww_sl_lit_ptr hSlP hSlBd' hWLt64 hargFit',
      extuw_toBitVec _, hmW, fun rc h => ⟨rfl, h.imp_right fun hr => ⟨hr.1, fun j hj => by
        rw [mwwSlotLit_eq, mwwSlotLit_eq]; exact hr.2 j hj⟩⟩⟩) fun hInCopy => ?_
  c0_hfast_nogrp_nobound; have hcOutSlotFit := hCSlots' cOutS hcOutSLt
  have hcOutWMatch : mwwSlotWidth witBs nFns nFr (cBase + cOutS) = p2 := by
    let g0 : Aig := Aig.mk (rdU32At cecBs 8).toNat
      (Array.ofFn (n := (rdU32At cecBs 12).toNat) fun i =>
        (rdU32At cecBs (20 + 8 * i.val), rdU32At cecBs (20 + 8 * i.val + 4)))
    have hF0 := hPrevFr chFr hChLt g0 rfl Array.size_ofFn (fun _ _ => Array.getElem_ofFn _)
    dsimp only [FrameWitOk] at hF0
    rw [show (rdU32At witBs (mwwFrameMetaOff (rdU32At witBs 4).toNat + 8 * chFr)).toNat =
      p0 from hChFnEq] at hF0; rw [← hcOutEq]; exact hF0.2.2.2.2.1
  have hcOutSlLt : cBase + cOutS < nSl := base_add_lt_of_fit hCSlFit' hcOutSLt
  refine wp_load_u32_eq (mww_slot_u32_add_ptr hMetaP hMetaBd hWLt64 hcOutSlLt)
    (idx_fit0 hMetaBd hcOutSlLt (by decide)) hW64 hmW ?_; c0_hfast_nogrp_nobound
  let cOutOff := mwwSlotLitOff witBs nFns nFr (cBase + cOutS)
  have hOutFit2 : outOff + p2 ≤ nSL := hOutWEq ▸ hOutFit
  have hcOutFit2 : cOutOff + p2 ≤ nSL := hcOutWMatch ▸ hcOutSlotFit
  exact stepCall_tail (P := ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff) (by
    dsimp only [vals, Arg.val]; exact hEqLits _ m _ X ⟨witBs, wit, slBase + 4 * outOff,
      slBase + 4 * cOutOff, p2, _, hW64, hp2Lt, idx4_span hSlBd' hOutFit2,
      idx4_span hSlBd' hcOutFit2, mww_sl_lit_ptr hSlP hSlBd' hWLt64 hOutFit2,
      mww_sl_lit_ptr hSlP hSlBd' hWLt64 hcOutFit2, extuw_toBitVec _, hmW,
      fun rc h => ⟨rfl, h.imp_right fun hr => ⟨hr.1, fun g _ _ _ => by
        dsimp only [ModOpWitOk]; rw [hTag20]
        exact ⟨hOutFit, hOutBd, hCalLt, hChLt, hChFnEq, hcInEq, hcOutEq, hOutWEq, hargLt, hargW,
          hInCopy, fun j hj => by
            dsimp only; rw [hGSlotEq, mwwSlotLit_eq, mwwSlotLit_eq]; exact hr.2 j hj⟩⟩⟩⟩) hQ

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
  obtain ⟨hWLt64, hFnBd, hFrBd', hMetaBd, hSlBd', hFrP, hMetaP, hSlP⟩ := mww_core_ctx wit hMww
  have hPLt64 := pkg_len_lt64 hPkgTab; have hMww0 := hMww
  rcases hMww0 with ⟨_, hP64, _, _, hW40, hW64, _, _, _, hFnsBd, _, hFrBd, hSlBd, _, _, _, _⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let frMeta := mwwFrameMetaOff nFns; let metaBase := mwwSlotMetaOff nFns nFr
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hFrFit0 := idx_fit0 hFrBd' hFrLt (by decide)
  have hFrFit4 := idx_fit hFrBd' hFrLt (k := 4) (by decide)
  have hFrMPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      (BitVec.ofNat 64 fr <<< 3) = wit + BitVec.ofNat 64 (frMeta + 8 * fr) := by
    rw [hFrP, bv64_add_shl3_nat wit (idx_lt64 hFrFit0 hW64)]
  dsimp only [Func.wp, mwCheckFrameBody]; c0_hfast_nogrp_nobound
  repeat (refine wp_load_hdr (by decide) hW40 hW64 hmW ?_; c0_hfast_nogrp_nobound)
  refine wp_load_u32_eq hFrMPtr hFrFit0 hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_add hFrMPtr hFrFit4 hWLt64 hmW ?_
  let fnIdx := (rdU32At witBs (frMeta + 8 * fr)).toNat
  let slotBase := (rdU32At witBs (frMeta + 8 * fr + 4)).toNat
  frecipe split_ret0; have hFnLt : fnIdx < nFns := u32_lt_u32_of_mod hc; clear hc
  have hFnTab := hPkgTab.2.2 fnIdx hFnLt; dsimp only [mwwFnMetaOff] at hFnTab
  have hFnFit0 := idx_fit0 hFnBd hFnLt (by decide); c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (mww_fnMeta_ptr wit (idx_lt64 hFnFit0 hW64)) hFnFit0 hW64 hmW ?_
  c0_hfast_nogrp_nobound
  let fOff := (rdU32At witBs (40 + 8 * fnIdx)).toNat
  let fEnd := (rdU32At witBs (40 + 8 * fnIdx + 4)).toNat
  have hf16Le : fOff + 16 ≤ pkgBs.length := Nat.le_trans hFnTab.1 hFnTab.2.1
  have hFhPtr : pkg + (rdU32At witBs (40 + 8 * fnIdx)).toBitVec.setWidth 64 =
      pkg + BitVec.ofNat 64 fOff := extuw_toBitVec _ ▸ rfl
  refine wp_load_u32_eq hFhPtr (off_fit hf16Le (k := 0) (by decide)) hP64 hmP ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_add hFhPtr (off_fit hf16Le (by decide)) hPLt64 hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_add hFhPtr (off_fit hf16Le (by decide)) hPLt64 hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_add hFhPtr (off_fit hf16Le (by decide)) hPLt64 hmP ?_
  let inW := (rdU32At pkgBs fOff).toNat; let outW := (rdU32At pkgBs (fOff + 4)).toNat
  let outS := (rdU32At pkgBs (fOff + 8)).toNat; let nSt := (rdU32At pkgBs (fOff + 12)).toNat
  have houtSLt : outS < 1 + nSt := hFnTab.2.2.2.2.2.1
  have hFullSpan : W2agOpsSpan pkgBs nSt (fOff + 16) fEnd := hFnTab.2.2.2.2.2.2
  frecipe split_ret0; have hSlFit : slotBase + 1 + nSt ≤ nSl := u32_add1_add_le_u32_of_mod hc
  clear hc; c0_hfast_nogrp_nobound; have hSbLtSl : slotBase < nSl := base_lt_of_fit hSlFit
  have hS0Fit0 := idx_fit0 hMetaBd hSbLtSl (by decide)
  have hS0Fit4 := idx_fit hMetaBd hSbLtSl (k := 4) (by decide)
  have hS0Ptr := mww_slot_u32_ptr hMetaP hMetaBd hWLt64 hSbLtSl
  refine wp_load_u32_eq hS0Ptr hS0Fit0 hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_add hS0Ptr hS0Fit4 hWLt64 hmW ?_
  let s0Off := mwwSlotLitOff witBs nFns nFr slotBase
  let s0W := mwwSlotWidth witBs nFns nFr slotBase
  frecipe split_ret0; have hInW : s0W = inW := u32_toNat_eq_of_setWidth64 hc; clear hc
  frecipe split_ret0; have hInFit : s0Off + inW ≤ nSL := u32_add_le_u32_of_mod hc
  clear hc; c0_hfast_nogrp_nobound
  have hOutSLtSl : slotBase + outS < nSl := base_add_lt_of_fit hSlFit houtSLt
  refine wp_load_u32_add (mww_slot_u32_add_ptr hMetaP hMetaBd hWLt64 hOutSLtSl)
    (idx_fit hMetaBd hOutSLtSl (k := 4) (by decide)) hWLt64 hmW ?_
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
    have hFn32 : fnIdx < 2 ^ 32 := Nat.lt_trans (Nat.lt_trans hFnLt hFnsBd) (by decide)
    have hFr32 : fr < 2 ^ 32 := Nat.lt_trans (Nat.lt_trans hFrLt hFrBd) (by decide)
    have hnStLt64 : nSt < 2 ^ 64 := Nat.lt_trans (rdU32At pkgBs (fOff + 12)).toNat_lt (by decide)
    clear hc; c0_hfast_nogrp_nobound
    refine wp_loop_break_group
      (fun _ mEnd => m = mEnd ∧ FramePost pkgBs cecBs witBs fr)
      (fun rem xs mL =>
        ∃ s opOff : Nat, s < nSt ∧ rem = nSt - s ∧
          xs.1 = BitVec.ofNat 64 s ∧ xs.2.1 = BitVec.ofNat 64 opOff ∧ m = mL ∧
          W2agOpsSpan pkgBs s (fOff + 16) opOff ∧
          (∀ u < 1 + s,
            mwwSlotLitOff witBs nFns nFr (slotBase + u) +
              mwwSlotWidth witBs nFns nFr (slotBase + u) ≤ nSL) ∧
          (∀ (g : Aig), g.A = (rdU32At cecBs 8).toNat →
            ∀ (hSz : g.nodes.size = (rdU32At cecBs 12).toNat),
            (∀ i (hi : i < (rdU32At cecBs 12).toNat),
              g.nodes[i]'(hSz.symm ▸ hi) = (rdU32At cecBs (20 + 8 * i),
                rdU32At cecBs (20 + 8 * i + 4))) →
            FrameOpsWitOk g pkgBs witBs nFns nFr nSl nSL (rdU32At witBs 20).toNat
              fnIdx fr slotBase s 0 (fOff + 16)))
      (fun _ _ mEnd h => h.1 ▸ hQ 1#64 (Or.inr ⟨rfl, h.2⟩))
      ?_
      (fun _ L _ hL => hL nSt _ m
        ⟨0, fOff + 16, hnStPos, (Nat.sub_zero nSt).symm, rfl,
          by dsimp only [vals, Arg.val]; rw [extuw_toBitVec,
            bv64_ofNat_add_lit fOff 16 (lt64_of_le hf16Le hPLt64)],
          rfl, rfl,
          fun u hu => by
            have hu0 : u = 0 := Nat.lt_one_iff.mp hu
            subst hu0; change mwwSlotLitOff witBs nFns nFr slotBase + s0W ≤ nSL
            rw [hInW]; exact hInFit,
          fun _ _ _ _ => trivial⟩)
    rintro B L rem ⟨sV, opV, ⟨⟩⟩ mL hB hL ⟨s, opOff, hsLt, hrem, rfl, rfl, rfl, hSpanPref, hPrior,
      hOpsPrev⟩
    subst hrem; dsimp only [Blocks.get_here]
    have hSpanRem : W2agOpsSpan pkgBs ((nSt - 1 - s) + 1) opOff fEnd :=
      w2agOpsSpan_drop_prefix s ((nSt - 1 - s) + 1) (fOff + 16) opOff fEnd
        (by rw [add_sub1_sub_add1 hsLt]; exact hFullSpan) hSpanPref
    have hOp12 : opOff + 12 ≤ pkgBs.length := hSpanRem.1
    have hTagLe20 : (rdU32At pkgBs opOff).toNat ≤ 20 := hSpanRem.2.1
    have hOpStepLe : opOff + w2agOpBytes (rdU32At pkgBs opOff).toNat
        (rdU32At pkgBs (opOff + 4)).toNat ≤ pkgBs.length := hSpanRem.2.2.2.1
    have hOpStepLt64 := lt64_of_le hOpStepLe hPLt64
    have hGSlotLtSl : slotBase + 1 + s < nSl :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsLt _) hSlFit
    have hGSFit0 := idx_fit0 hMetaBd hGSlotLtSl (by decide)
    have hGSFit4 := idx_fit hMetaBd hGSlotLtSl (k := 4) (by decide)
    have hGSlotPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
        ((rdU32At witBs 8).toBitVec.setWidth 64 <<< 3) +
        ((rdU32At witBs (frMeta + 8 * fr + 4)).toBitVec.setWidth 64 + (1 : BitVec 64) +
          BitVec.ofNat 64 s) * (12 : BitVec 64) =
        wit + BitVec.ofNat 64 (metaBase + 12 * (slotBase + 1 + s)) := by
      rw [hMetaP, extuw_toBitVec,
        bv64_ofNat_add_lit slotBase 1 (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ s)
          (Nat.lt_trans hGSlotLtSl hSlBd)) (by decide)),
        bv64_ofNat_add (Nat.lt_trans (Nat.lt_trans hGSlotLtSl hSlBd) (by decide)),
        mww_slotMeta_ptr wit (idx_lt64 hGSFit0 hW64)]
    c0_hfast_nogrp_nobound
    refine wp_load_u32_eq hGSlotPtr hGSFit0 hW64 hmW ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_add hGSlotPtr hGSFit4 hWLt64 hmW ?_
    let outOff := mwwSlotLitOff witBs nFns nFr (slotBase + 1 + s)
    let sOutW := mwwSlotWidth witBs nFns nFr (slotBase + 1 + s)
    frecipe split_ret0; have hOutFit : outOff + sOutW ≤ nSL := u32_add_le_u32_of_mod hc; clear hc
    frecipe split_ret0; have hOutBd : sOutW ≤ waMaxWidth := u32_le_lit_of_mod (by decide) hc
    clear hc; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq rfl (off_fit hOp12 (k := 0) (by decide)) hP64 hmP ?_
    c0_hfast_nogrp_nobound; refine wp_load_u32_add rfl (off_fit hOp12 (by decide)) hPLt64 hmP ?_
    let tag := (rdU32At pkgBs opOff).toNat; let p0 := (rdU32At pkgBs (opOff + 4)).toNat
    have hOutPtr := mww_sl_lit_ptr hSlP hSlBd' hWLt64 hOutFit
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
        · have hueq : u = 1 + s :=
            Nat.le_antisymm (Nat.le_of_lt_succ (by rwa [← Nat.add_assoc] at hu))
              (Nat.not_lt.mp hult)
          subst hueq; simpa only [← Nat.add_assoc] using hOutFit
      have hOpsNext : ∀ (g : Aig), g.A = (rdU32At cecBs 8).toNat →
          ∀ (hSz : g.nodes.size = (rdU32At cecBs 12).toNat),
          (∀ i (hi : i < (rdU32At cecBs 12).toNat),
            g.nodes[i]'(hSz.symm ▸ hi) =
              (rdU32At cecBs (20 + 8 * i), rdU32At cecBs (20 + 8 * i + 4))) →
          FrameOpsWitOk g pkgBs witBs nFns nFr nSl nSL (rdU32At witBs 20).toNat
            fnIdx fr slotBase (s + 1) 0 (fOff + 16) := fun g hA hSz hNd =>
        frameOpsWitOk_snoc s 0 (fOff + 16) opOff hSpanPref (hOpsPrev g hA hSz hNd)
          (by simpa only [Nat.zero_add] using hOpPost g hA hSz hNd)
      have hs1Lt64 : s + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hsLt hnStLt64; c0_hsplit_nobound
      · c0_hfast_nogrp_nobound
        rw [UInt32.toNat_toBitVec, u32_toNat_mod64, Nat.mod_eq_of_lt hs1Lt64] at hc
        exact hL (nSt - (s + 1)) _ m (Nat.sub_succ_lt_self nSt s hsLt)
          ⟨s + 1, opOff + w2agOpBytes tag p0, hc, rfl, rfl, rfl, rfl,
            hSpanNext, hPriorNext, hOpsNext⟩
      · c0_hfast_nogrp_nobound
        rw [UInt32.toNat_toBitVec, u32_toNat_mod64, Nat.mod_eq_of_lt hs1Lt64] at hc
        have hsEnd : s + 1 = nSt := Nat.le_antisymm hsLt (Nat.not_lt.mp hc)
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
      bv64_ofNat_add_lit s 1 (Nat.lt_of_le_of_lt hsLt hnStLt64)
    c0_hsplit_nobound
    · clear hc; c0_hfast_nogrp_nobound
      exact stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hWLo _ m _ X ⟨
        pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, _, hMww, hGSlotLtSl, hOp12, hOpStepLe,
        hOutFit, hOutBd, hPrior, rfl, extuw_toBitVec _, rfl, hOutPtr, hmPW,
        fun rc h => ⟨rfl, h⟩⟩) (hStepNext _ _ hs1 hNx)
    · have hTagGe2 : 2 ≤ tag := by
        rw [UInt32.toNat_toBitVec, u32_toNat_mod64, show (1 : BitVec 64).toNat = 1 from rfl] at hc
        exact Nat.succ_le_of_lt (Nat.lt_of_not_ge hc)
      clear hc; c0_hsplit_nobound
      · have hWHiB : 14 ≤ tag ∧ tag ≤ 18 := by
          rcases Bool.and_eq_true_iff.mp hc with ⟨h14, h18⟩
          simp only [BitVec.ule, BitVec.toNat_setWidth, UInt32.toNat_toBitVec, u32_toNat_mod64,
            decide_eq_true_eq] at h14 h18
          exact ⟨h14, h18⟩
        clear hc; c0_hfast_nogrp_nobound
        exact stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hWHi _ m _ X ⟨
          pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, _, hMww, hGSlotLtSl, hWHiB.1, hWHiB.2,
          hOpStepLe, hOutFit, hOutBd, hPrior, rfl, extuw_toBitVec _, rfl, hOutPtr, hmPW,
          fun rc h => ⟨rfl, h⟩⟩) (hStepNext _ _ hs1 hNx)
      · clear hc; c0_hsplit_nobound
        · have hTag20 : tag = 20 := u32_toNat_eq_of_setWidth64_lit 20 (by decide) hc
          have hOp20 : opOff + 20 ≤ pkgBs.length := by
            dsimp only [tag] at hTag20
            rwa [hTag20, show w2agOpBytes 20 _ = 20 from rfl] at hOpStepLe
          exact stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hCall _ m _ X ⟨
            pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, _, hMww, hPkgTab, hFnLt, hFrLt,
            hPrevFr, hGSlotLtSl, hTag20, hOp20, hOutFit, hOutBd, hPrior, rfl,
            by rw [extuw_toBitVec, bv64_pack_fnFr hFn32 hFr32], extuw_toBitVec _, rfl,
            hmPW, fun rc h => ⟨rfl, h⟩⟩) (hStepNext _ _ hs1 hNx)
        · have hTagLe19 : tag ≤ 19 := by
            have : (rdU32At pkgBs opOff).toNat ≠ 20 := fun h => hc (by rw [extuw_toBitVec, h]; rfl)
            exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hTagLe20 this)
          clear hc; c0_hsplit_nobound
          · have hTagLe7 : tag ≤ 7 := u32_le_lit_of_mod (by decide) hc
            exact stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hGLo _ m _ X ⟨
              pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hCecWf, hMww, hGSlotLtSl,
              hTagGe2, hTagLe7, hOpStepLe, hOutFit, hOutBd, hPrior, rfl, extuw_toBitVec _, rfl,
              hm, fun rc h => ⟨rfl, h⟩⟩) (hStepNext _ _ hs1 hNx)
          · have hTagGe8 : 8 ≤ tag := by
              rw [UInt32.toNat_toBitVec, u32_toNat_mod64,
                show (7 : BitVec 64).toNat = 7 from rfl] at hc
              exact Nat.succ_le_of_lt (Nat.lt_of_not_ge hc)
            exact stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hGHi _ m _ X ⟨
              pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hCecWf, hMww, hGSlotLtSl,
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
  subst hpEq hnEq hPiEq; have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  dsimp only [Func.wp, mwCheckRootInBody]; c0_hsplit_nobound
  · have hn0 := bv64_eq0_nat (lt32_lt64 hnLt) hc; c0_hfast_nogrp_nobound
    exact hQ 1#64 (Or.inr ⟨rfl, fun k hk => nomatch hn0 ▸ hk⟩)
  · have hnPos := bv64_ne0_pos hc
    let inv (lim : Nat) : Prop := ∀ i < lim, (rdU32At witBs (off + 4 * i) >>> 1).toNat ≤ nPi
    refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ inv n)
      (fun rem xs mL => ∃ k < n, rem = n - k ∧ xs.1 = BitVec.ofNat 64 k ∧ m = mL ∧ inv k)
      (fun _ _ mEnd h => h.1 ▸ hQ 1#64 (Or.inr ⟨rfl, h.2⟩)) ?_
      (fun _ L _ hL => hL n (0, ()) m ⟨0, hnPos, (Nat.sub_zero n).symm, rfl, rfl,
        fun _ hi => nomatch hi⟩)
    rintro B L rem ⟨kv, ⟨⟩⟩ mL hB hL ⟨k, hkLt, hrem, rfl, rfl, hPrev⟩
    subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
    have hK4 := idx_fit0 hFit hkLt (by decide)
    refine wp_load_u32_eq (bv64_add_shl2_nat wit (idx_lt64 hK4 hW64)) hK4 hW64 hm ?_
    frecipe split_ret0; have hKOk := u32_ushr1_le_of_mod (lt32_lt64 hnPiLt) hc
    exact wp_loop_inc1 (P := inv) hkLt (lt32_lt64 hnLt) hL hB (forall_lt_succ hPrev hKOk)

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
  subst hcEq hpoEq hrEq hrOEq hnPEq; have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  dsimp only [Func.wp, mwCheckRootPoBody]; c0_hsplit_nobound
  · have hn0 := bv64_eq0_nat (lt32_lt64 hnPoLt) hc; c0_hfast_nogrp_nobound
    exact hQ 1#64 (Or.inr ⟨rfl, fun j hj => nomatch hn0 ▸ hj⟩)
  · have hnPos := bv64_ne0_pos hc
    let inv (lim : Nat) : Prop := ∀ k < lim,
      let p := (rdU32At witBs (poOff + 4 * k)).toNat
      p < rOut ∧ rdU32At cecBs (cOff + 8 * k) = rdU32At witBs (rOff + 4 * p)
    refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ inv nPo)
      (fun rem xs mL => ∃ j < nPo, rem = nPo - j ∧ xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧ inv j)
      (fun _ _ mEnd h => h.1 ▸ hQ 1#64 (Or.inr ⟨rfl, h.2⟩)) ?_
      (fun _ L _ hL => hL nPo (0, ()) m ⟨0, hnPos, (Nat.sub_zero nPo).symm, rfl, rfl,
        fun _ hk => nomatch hk⟩)
    rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
    subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
    have hPo4 := idx_fit0 hPoFit hjLt (by decide)
    refine wp_load_u32_eq (bv64_add_shl2_nat wit (idx_lt64 hPo4 hW64)) hPo4 hW64 hmW ?_
    let p := (rdU32At witBs (poOff + 4 * j)).toNat; frecipe split_ret0
    have hpLt : p < rOut := u32_lt_nat_of_mod (lt32_lt64 hrOutLt) hc
    clear hc; c0_hfast_nogrp_nobound; have hR4 := idx_fit0 hRFit hpLt (by decide)
    refine wp_load_u32_eq (mww_u32_ptr wit (idx_lt64 hR4 hW64)) hR4 hW64 hmW ?_
    c0_hfast_nogrp_nobound; have hC4 := idx_fit0 hCFit hjLt (by decide)
    refine wp_load_u32_eq (bv64_add_shl3_nat cec (idx_lt64 hC4 hC64)) hC4 hC64 hmC ?_
    exact wp_jnz_eq32_u32_inc_bv (P := inv) rfl hjLt (lt32_lt64 hnPoLt) hRet0 hL hB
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
          let w := rdU32At witBs (rmOff + 4 * u); let gi := (w >>> 1).toNat
          gi < rSt ∧
            rdU32At cecBs (cOff + 8 * u) = rdU32At witBs (rOff + 4 * (rOut + gi)) ^^^ (w &&& 1))) →
        Q (rc, ()) m)

theorem mwCheckRootRmap_wp (Γ : Env) :
    ∀ xs m Q X, mwCheckRootRmapSpec xs m Q X → Func.wp Γ mwCheckRootRmapBody xs m Q X := by
  rintro ⟨cecFlBase, rmBase, rOutPtr, rStV, rOutV, nFlV, ⟨⟩⟩ m Q X
    ⟨cecBs, witBs, cec, wit, cOff, rmOff, rOff, rSt, rOut, nFl, R1, R2, hC64, hW64, hrStLt,
      hrOutLt, hnFlLt, hCFit, hRmFit, hRFit, hcEq, hrmEq, hrEq, hrSEq, hrOEq, hnFEq, hmC, hmW, hQ⟩
  subst hcEq hrmEq hrEq hrSEq hrOEq hnFEq; have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  dsimp only [Func.wp, mwCheckRootRmapBody]; c0_hsplit_nobound
  · have hn0 := bv64_eq0_nat (lt32_lt64 hnFlLt) hc; c0_hfast_nogrp_nobound
    exact hQ 1#64 (Or.inr ⟨rfl, fun u hu => nomatch hn0 ▸ hu⟩)
  · have hnPos := bv64_ne0_pos hc
    let inv (lim : Nat) : Prop := ∀ k < lim,
      let w := rdU32At witBs (rmOff + 4 * k); let gi := (w >>> 1).toNat
      gi < rSt ∧ rdU32At cecBs (cOff + 8 * k) = rdU32At witBs (rOff + 4 * (rOut + gi)) ^^^ (w &&& 1)
    refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ inv nFl)
      (fun rem xs mL => ∃ u < nFl, rem = nFl - u ∧ xs.1 = BitVec.ofNat 64 u ∧ m = mL ∧ inv u)
      (fun _ _ mEnd h => h.1 ▸ hQ 1#64 (Or.inr ⟨rfl, h.2⟩)) ?_
      (fun _ L _ hL => hL nFl (0, ()) m ⟨0, hnPos, (Nat.sub_zero nFl).symm, rfl, rfl,
        fun _ hk => nomatch hk⟩)
    rintro B L rem ⟨uv, ⟨⟩⟩ mL hB hL ⟨u, huLt, hrem, rfl, rfl, hPrev⟩
    subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
    have hRm4 := idx_fit0 hRmFit huLt (by decide)
    refine wp_load_u32_eq (bv64_add_shl2_nat wit (idx_lt64 hRm4 hW64)) hRm4 hW64 hmW ?_
    let w := rdU32At witBs (rmOff + 4 * u); let gi := (w >>> 1).toNat; frecipe split_ret0
    have hgiLt : gi < rSt := u32_ushr1_lt_of_mod (lt32_lt64 hrStLt) hc
    clear hc; c0_hfast_nogrp_nobound
    have hRGi4 := idx_fit0 hRFit (Nat.add_lt_add_left hgiLt rOut) (by decide)
    refine wp_load_u32_eq (by
        dsimp only [gi, w] at hgiLt hRGi4 ⊢
        rw [bv32_ushr1_eq, extuw_toBitVec, bv64_ofNat_add (lt64_of_u32_add hrOutLt
          (Nat.lt_trans hgiLt hrStLt)), bv64_add_shl2_nat wit (idx_lt64 hRGi4 hW64)])
      hRGi4 hW64 hmW ?_; c0_hfast_nogrp_nobound; have hC4 := idx_fit0 hCFit huLt (by decide)
    refine wp_load_u32_eq (bv64_add_shl3_nat cec (idx_lt64 hC4 hC64)) hC4 hC64 hmC ?_
    frecipe split_ret0
    have hBitEq : rdU32At cecBs (cOff + 8 * u) =
        rdU32At witBs (rOff + 4 * (rOut + gi)) ^^^ (w &&& 1) := by
      apply UInt32.toBitVec_inj.mp; rw [UInt32.toBitVec_xor, UInt32.toBitVec_and]; exact hc
    exact wp_loop_inc1 (P := inv) huLt (lt32_lt64 hnFlLt) hL hB
      (forall_lt_succ hPrev ⟨hgiLt, hBitEq⟩)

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
  obtain ⟨hWLt64, hFnBd, hFrBd', hMetaBd, hSlBd', hFrP, hMetaP, hSlP⟩ := mww_core_ctx wit hMww
  obtain ⟨hPoFit, hRmFit, hPoP, hRmP⟩ := mww_io_ctx hMww hSlP; have hPLt64 := pkg_len_lt64 hPkgTab
  rcases hCecWf with ⟨hC20, hC64, _, _, hCTot, _, hCOBd, hCLen⟩
  rcases hMww with ⟨_, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    _, _, _, hOutSum, _⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let nAux := (rdU32At witBs 20).toNat; let nPo := (rdU32At witBs 24).toNat
  let nFl := (rdU32At witBs 28).toNat; let rSt := (rdU32At witBs 32).toNat
  let rOut := (rdU32At witBs 36).toNat
  let frMeta := mwwFrameMetaOff nFns; let slBase := mwwSlotLitsOff nFns nFr nSl
  let poBase := mwwPoIdxOff nFns nFr nSl nSL nAux
  let rmBase := mwwRmapOff nFns nFr nSl nSL nAux nPo
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hrStLt := (rdU32At witBs 32).toNat_lt; have hrOutLt := (rdU32At witBs 36).toNat_lt
  have hFrSub1 : nFr - 1 < nFr := Nat.sub_lt hFrPos (by decide)
  have hRFrFit0 := idx_fit0 hFrBd' hFrSub1 (by decide)
  have hRFrFit4 := idx_fit hFrBd' hFrSub1 (k := 4) (by decide)
  have hFrLt64 : nFr < 2 ^ 64 := Nat.lt_trans hFrBd (by decide)
  have hRFrMPtr : wit + (40 : BitVec 64) + ((rdU32At witBs 4).toBitVec.setWidth 64 <<< 3) +
      (((rdU32At witBs 8).toBitVec.setWidth 64 - (1 : BitVec 64)) <<< 3) =
      wit + BitVec.ofNat 64 (frMeta + 8 * (nFr - 1)) := by
    rw [hFrP, extuw_toBitVec, bv64_sub_lit nFr 1 hFrPos hFrLt64,
      bv64_add_shl3_nat wit (idx_lt64 hRFrFit0 hW64)]
  dsimp only [Func.wp, mwCheckRootIoBody]; c0_hfast_nogrp_nobound
  repeat (refine wp_load_hdr (by decide) hW40 hW64 hmW ?_; c0_hfast_nogrp_nobound)
  refine wp_load_u32_eq hRFrMPtr hRFrFit0 hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_add hRFrMPtr hRFrFit4 hWLt64 hmW ?_
  have hFnsSub1 : nFns - 1 < nFns := Nat.sub_lt hFnsPos (by decide)
  have hFnsLt64 : nFns < 2 ^ 64 := Nat.lt_trans hFnsBd (by decide); frecipe split_ret0
  have hRootFnIdx : (rdU32At witBs (mwwFrameMetaOff nFns + 8 * (nFr - 1))).toNat = nFns - 1 := by
    have hlt := (rdU32At witBs (mwwFrameMetaOff nFns + 8 * (nFr - 1))).toNat_lt
    rw [extuw_toBitVec, extuw_toBitVec, bv64_sub_lit nFns 1 hFnsPos hFnsLt64] at hc
    exact (bv64_ofNat_eq_iff (lt32_lt64 hlt) (Nat.lt_trans hFnsSub1 hFnsLt64)).mp hc
  clear hc; have hRootBds := framePost_slot_bounds (hAllFr (nFr - 1) hFrSub1)
  dsimp only [mwwFrameMetaOff, mwwFnMetaOff] at hRootBds
  rw [show (rdU32At witBs (40 + 8 * (rdU32At witBs 4).toNat + 8 *
    ((rdU32At witBs 8).toNat - 1))).toNat = nFns - 1 from hRootFnIdx] at hRootBds
  rcases hRootBds with ⟨_, hRSlFit, hRInWS, hRInFit, hRSlots⟩
  have hRootTab := hPkgTab.2.2 (nFns - 1) hFnsSub1; dsimp only [mwwFnMetaOff] at hRootTab
  have hRFnFit0 := idx_fit0 hFnBd hFnsSub1 (by decide); c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (by
      dsimp only; rw [extuw_toBitVec, bv64_sub_lit nFns 1 hFnsPos hFnsLt64,
        bv64_shl3 (lt_of_add_l (idx_lt64 hRFnFit0 hW64)),
        bv64_lit_add wit 40 _ (idx_lt64 hRFnFit0 hW64)]) hRFnFit0 hW64 hmW ?_
  c0_hfast_nogrp_nobound
  let rootBase := (rdU32At witBs (frMeta + 8 * (nFr - 1) + 4)).toNat
  let rootFnOff := (rdU32At witBs (40 + 8 * (nFns - 1))).toNat
  have hRSlFit' : rootBase + 1 + (rdU32At pkgBs (rootFnOff + 12)).toNat ≤ nSl := hRSlFit
  have hRInFit' : mwwSlotLitOff witBs nFns nFr rootBase +
      (rdU32At pkgBs rootFnOff).toNat ≤ nSL := hRInFit
  have hRSlots' : ∀ u < 1 + (rdU32At pkgBs (rootFnOff + 12)).toNat,
      mwwSlotLitOff witBs nFns nFr (rootBase + u) +
        mwwSlotWidth witBs nFns nFr (rootBase + u) ≤ nSL := hRSlots
  have hrFnOff16 : rootFnOff + 16 ≤ pkgBs.length := Nat.le_trans hRootTab.1 hRootTab.2.1
  have hRFhPtr : pkg + (rdU32At witBs (40 + 8 * (nFns - 1))).toBitVec.setWidth 64 =
      pkg + BitVec.ofNat 64 rootFnOff := extuw_toBitVec _ ▸ rfl
  refine wp_load_u32_eq hRFhPtr (off_fit hrFnOff16 (k := 0) (by decide)) hP64 hmP ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_add hRFhPtr (off_fit hrFnOff16 (by decide)) hPLt64 hmP ?_
  c0_hfast_nogrp_nobound
  refine wp_load_u32_add hRFhPtr (off_fit hrFnOff16 (by decide)) hPLt64 hmP ?_
  let rInW := (rdU32At pkgBs rootFnOff).toNat; let rFnOutW := (rdU32At pkgBs (rootFnOff + 4)).toNat
  let rOutS := (rdU32At pkgBs (rootFnOff + 8)).toNat
  have hrInWLt := (rdU32At pkgBs rootFnOff).toNat_lt
  have hrFnOutWLt := (rdU32At pkgBs (rootFnOff + 4)).toNat_lt
  have hrOutSLt : rOutS < 1 + (rdU32At pkgBs (rootFnOff + 12)).toNat := hRootTab.2.2.2.2.2.1
  frecipe split_ret0
  have hRootOutEq : rFnOutW = rSt + rOut := by
    rw [extuw_toBitVec, extuw_toBitVec, extuw_toBitVec,
      bv64_ofNat_add (lt64_of_u32_add hrStLt hrOutLt)] at hc
    exact (bv64_ofNat_eq_iff (lt32_lt64 hrFnOutWLt) (lt64_of_u32_add hrStLt hrOutLt)).mp hc
  clear hc; c0_hfast_nogrp_nobound
  have hROutSlLt : rootBase + rOutS < nSl := base_add_lt_of_fit hRSlFit' hrOutSLt
  have hPROMFit0 := idx_fit0 hMetaBd hROutSlLt (by decide)
  have hPROMFit4 := idx_fit hMetaBd hROutSlLt (k := 4) (by decide)
  have hPROM := mww_slot_u32_add_ptr hMetaP hMetaBd hWLt64 hROutSlLt
  refine wp_load_u32_eq hPROM hPROMFit0 hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_add hPROM hPROMFit4 hWLt64 hmW ?_
  let rOutOff := mwwSlotLitOff witBs nFns nFr (rootBase + rOutS)
  let rOutW := mwwSlotWidth witBs nFns nFr (rootBase + rOutS)
  frecipe split_ret0; have hRootOutWEq : rOutW = rFnOutW := u32_toNat_eq_of_setWidth64 hc; clear hc
  have hrOutSlotFit : rOutOff + rOutW ≤ nSL := hRSlots' rOutS hrOutSLt; c0_hfast_nogrp_nobound
  repeat (refine wp_load_hdr (by decide) hC20 hC64 hmC ?_; c0_hfast_nogrp_nobound)
  let nPi := (rdU32At cecBs 8).toNat; let nG := (rdU32At cecBs 12).toNat
  have hRBaseLtSl : rootBase < nSl := base_lt_of_fit hRSlFit'
  refine wp_load_u32_eq (mww_slot_u32_ptr hMetaP hMetaBd hWLt64 hRBaseLtSl)
    (idx_fit0 hMetaBd hRBaseLtSl (by decide)) hW64 hmW ?_; c0_hfast_nogrp_nobound
  let rInOff := mwwSlotLitOff witBs nFns nFr rootBase
  have hrInFit' : rInOff + rInW ≤ nSL := hRInFit'
  have hCecFl64 : 20 + 8 * nG + 8 * nPo < 2 ^ 64 :=
    cec_off2_lt64 (rdU32At cecBs 12).toNat_lt (rdU32At witBs 24).toNat_lt
  have hCecNG : 20 + 8 * nG < 2 ^ 64 := lt_of_add_r hCecFl64
  have hCecOutPtr : cec + (20 : BitVec 64) + ((rdU32At cecBs 12).toBitVec.setWidth 64 <<< 3) =
      cec + BitVec.ofNat 64 (20 + 8 * nG) := by
    rw [extuw_toBitVec, bv64_shl3 (lt_of_add_l hCecNG), bv64_lit_add cec 20 _ hCecNG]
  have hROutPtr := mww_sl_lit_ptr hSlP hSlBd' hWLt64 hrOutSlotFit
  have hROutFit2 : rOutOff + (rOut + rSt) ≤ nSL :=
    Nat.add_comm rOut rSt ▸ hRootOutEq ▸ hRootOutWEq ▸ hrOutSlotFit
  have hROutFit1 : rOutOff + rOut ≤ nSL :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right rOut rSt) rOutOff) hROutFit2
  have hCecFlFit : 20 + 8 * nG + 8 * nPo + 8 * nFl ≤ cecBs.length := by
    rw [hCLen, ← hOutSum, Nat.mul_add, ← Nat.add_assoc]; exact Nat.le_refl _
  have hCecPoFit : 20 + 8 * nG + 8 * nPo ≤ cecBs.length :=
    Nat.le_trans (Nat.le_add_right _ (8 * nFl)) hCecFlFit
  refine stepCall_nz (P := ∀ k < rInW, (mwwRootInLit witBs k >>> 1).toNat ≤ nPi) hRet0 (by
    dsimp only [vals, Arg.val]; exact hIn _ m _ X ⟨witBs, wit, slBase + 4 * rInOff, rInW, nPi, _,
      hW64, hrInWLt, (rdU32At cecBs 8).toNat_lt, idx4_span hSlBd' hrInFit',
      mww_sl_lit_ptr hSlP hSlBd' hWLt64 hrInFit', extuw_toBitVec _, extuw_toBitVec _, hmW,
      fun rc h => ⟨rfl, h.imp_right fun hr => ⟨hr.1, fun k hk => by
        have hk' := hr.2 k hk
        change (rdU32At witBs (slBase + 4 * (rInOff + k)) >>> 1).toNat ≤ nPi
        rwa [Nat.mul_add, ← Nat.add_assoc]⟩⟩⟩) fun hRootInBd => ?_; c0_hfast_nogrp_nobound
  refine stepCall_nz (P := ∀ j < nPo, let p := mwwPoIdxAt witBs j;
      p < rOut ∧ rdU32At cecBs (20 + 8 * nG + 8 * j) =
        mwwSlotLit witBs nFns nFr nSl (rootBase + rOutS) p) hRet0 (by
    dsimp only [vals, Arg.val]; exact hPo _ m _ X ⟨cecBs, witBs, cec, wit, 20 + 8 * nG, poBase,
      slBase + 4 * rOutOff, rOut, nPo, _, _, hC64, hW64, hrOutLt, (rdU32At witBs 24).toNat_lt,
      hCecPoFit, hPoFit, idx4_span hSlBd' hROutFit1, hCecOutPtr, hPoP, hROutPtr, extuw_toBitVec _,
      extuw_toBitVec _, hmC, hmW, fun rc h => ⟨rfl, h.imp_right fun hr => ⟨hr.1, fun j hj => by
        obtain ⟨hpLt, hEq⟩ := hr.2 j hj; exact ⟨hpLt, by rw [mwwSlotLit_eq]; exact hEq⟩⟩⟩⟩)
    fun hPoOk => ?_; c0_hfast_nogrp_nobound
  exact stepCall_tail (P := RootIoOkRaw pkgBs cecBs witBs) (by
    dsimp only [vals, Arg.val]; exact hRm _ m _ X ⟨cecBs, witBs, cec, wit, 20 + 8 * nG + 8 * nPo,
      rmBase, slBase + 4 * rOutOff, rSt, rOut, nFl, _, _, hC64, hW64, hrStLt, hrOutLt,
      (rdU32At witBs 28).toNat_lt, hCecFlFit, hRmFit, idx4_span hSlBd' hROutFit2,
      by rw [hCecOutPtr, mww_u64_ptr cec hCecFl64], hRmP, hROutPtr, extuw_toBitVec _,
      extuw_toBitVec _, extuw_toBitVec _, hmC, hmW,
      fun rc h => ⟨rfl, h.imp_right fun hr =>
        ⟨hr.1, hRootFnIdx, hRootOutEq, hRootOutWEq, hRootInBd, hPoOk, fun u hu => by
          obtain ⟨hgiLt, hEq⟩ := hr.2 u hu; refine ⟨hgiLt, ?_⟩; let w := mwwRmapWordAt witBs u
          change rdU32At cecBs (20 + 8 * nG + 8 * (nPo + u)) =
            rdU32At witBs (slBase + 4 * (rOutOff + (rOut + (w >>> 1).toNat))) ^^^ (w &&& 1)
          rw [Nat.mul_add 8 nPo u, ← Nat.add_assoc (20 + 8 * nG),
            Nat.mul_add 4 rOutOff, ← Nat.add_assoc slBase]; exact hEq⟩⟩⟩) hQ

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
private theorem ge_lit_of_not_lt {len k : Nat} (hl : len < 2 ^ 64) (hk : k < 2 ^ 64)
    (h : ¬ len % 2 ^ 64 < (OfNat.ofNat k : BitVec 64).toNat) : k ≤ len := by
  rw [Nat.mod_eq_of_lt hl, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at h
  exact Nat.not_lt.mp h
private theorem cec_len_eq {len : Nat} {a b : UInt32} (hl : len < 2 ^ 64)
    (heq : BitVec.ofNat 64 len =
      (20 : BitVec 64) + (a.toBitVec.setWidth 64 <<< 3) + (b.toBitVec.setWidth 64 <<< 3)) :
    len = 20 + 8 * a.toNat + 8 * b.toNat := by
  have h2 := cec_off2_lt64 a.toNat_lt b.toNat_lt; have h1 := lt_of_add_r h2
  rw [extuw_toBitVec, extuw_toBitVec, bv64_shl3 (lt_of_add_l h1), bv64_shl3 (lt_of_add_l h2),
    bv64_lit_add_ofNat 20 (8 * a.toNat) h1, bv64_ofNat_add h2] at heq
  exact (bv64_ofNat_eq_iff hl h2).mp heq
private theorem mww_total_bytes_eq {len : Nat} {a b c d e f g : UInt32}
    (hl : len < 2 ^ 64) (ha : a.toNat < 0x1000000) (hb : b.toNat < 0x1000000)
    (hc : c.toNat < 0x10000000) (hd : d.toNat < 0x20000000) (he : e.toNat < 0x20000000)
    (heq : BitVec.ofNat 64 len =
      (40 : BitVec 64) + ((a.toBitVec.setWidth 64 + b.toBitVec.setWidth 64) <<< 3) +
        c.toBitVec.setWidth 64 * (12 : BitVec 64) +
        ((d.toBitVec.setWidth 64 + e.toBitVec.setWidth 64 +
          (f.toBitVec.setWidth 64 + g.toBitVec.setWidth 64)) <<< 2)) :
    len = mwwTotalBytes a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat := by
  have htot := mww_tot_lt64 ha hb hc hd he f.toNat_lt g.toNat_lt
  have h3 := lt_of_add_r htot; have h2 := lt_of_add_r h3
  have h4 := lt_of_add_l htot; have h12lt := lt_of_add_l h3
  have hdefg : d.toNat + e.toNat + (f.toNat + g.toNat) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) h4
  have h12 : BitVec.ofNat 64 c.toNat * (12 : BitVec 64) = BitVec.ofNat 64 (12 * c.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (12 : BitVec 64).toNat = 12 from rfl, Nat.mod_eq_of_lt (Nat.lt_trans hc (by decide)),
      Nat.mod_eq_of_lt h12lt, Nat.mul_comm, Nat.mod_eq_of_lt h12lt]
  rw [extuw_toBitVec, extuw_toBitVec, extuw_toBitVec, extuw_toBitVec, extuw_toBitVec,
    extuw_toBitVec, extuw_toBitVec, bv64_ofNat_add (Nat.lt_trans (Nat.add_lt_add ha hb)
      (by decide)), bv64_shl3 (lt_of_add_l h2), h12, bv64_ofNat_add (lt_of_add_r hdefg),
    bv64_ofNat_add (lt_of_add_l hdefg), bv64_ofNat_add hdefg, bv64_shl2 h4,
    bv64_lit_add_ofNat 40 _ h2, bv64_ofNat_add h3, bv64_ofNat_add htot] at heq
  exact ((bv64_ofNat_eq_iff hl htot).mp heq).trans (mww_tot_eq _ _ _ _ _ _ _)

theorem checkModWordMiter_wp (Γ : Env)
    (hCecWfFn : ∀ xs m Q X, mwCheckCecWfSpec xs m Q X → Γ "mw_check_cec_wf" [i64] [i64] xs m Q X)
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
  have hP64 := Nat.le_of_lt hpLt64; have hC64 := Nat.le_of_lt hcLt64
  have hW64 := Nat.le_of_lt hwLt64
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl); dsimp only [Func.wp, checkModWordMiterBody]
  frecipe split_ret0_l; have hP12 := ge_lit_of_not_lt hpLt64 (k := 12) (by decide) hc; clear hc
  frecipe split_ret0_l; have hC20 := ge_lit_of_not_lt hcLt64 (k := 20) (by decide) hc; clear hc
  frecipe split_ret0_l; have hW40 := ge_lit_of_not_lt hwLt64 (k := 40) (by decide) hc; clear hc
  refine wp_load_u32_zero (hdr_fit (o := 0) (by decide) hP12) hP64 hmP ?_
  frecipe split_ret0; have hPMagEq : rdU32At pkgBs 0 = w2agMagicRaw := UInt32.toBitVec_inj.mp hc
  clear hc; c0_hfast_nogrp_nobound; refine wp_load_hdr (by decide) hP12 hP64 hmP ?_
  frecipe split_ret0; have hPVerEq : rdU32At pkgBs 4 = w2agVersionRaw := UInt32.toBitVec_inj.mp hc
  clear hc; refine wp_load_u32_zero (hdr_fit (o := 0) (by decide) hC20) hC64 hmC ?_
  frecipe split_ret0; have hCMagEq : rdU32At cecBs 0 = cec2Magic := UInt32.toBitVec_inj.mp hc
  clear hc; c0_hfast_nogrp_nobound; refine wp_load_hdr (by decide) hC20 hC64 hmC ?_
  frecipe split_ret0; have hCVerEq : rdU32At cecBs 4 = cec2Version := UInt32.toBitVec_inj.mp hc
  clear hc; refine wp_load_u32_zero (hdr_fit (o := 0) (by decide) hW40) hW64 hmW ?_
  frecipe split_ret0; have hWMagEq : rdU32At witBs 0 = mww1Magic := UInt32.toBitVec_inj.mp hc
  clear hc; c0_hfast_nogrp_nobound
  refine wp_load_hdr (by decide) hC20 hC64 hmC ?_; c0_hfast_nogrp_nobound
  refine wp_load_hdr (by decide) hC20 hC64 hmC ?_; c0_hfast_nogrp_nobound
  refine wp_load_hdr (by decide) hC20 hC64 hmC ?_
  let nPi := (rdU32At cecBs 8).toNat; let nG := (rdU32At cecBs 12).toNat
  let nO := (rdU32At cecBs 16).toNat
  have hnPiLt := (rdU32At cecBs 8).toNat_lt; have hnGLt := (rdU32At cecBs 12).toNat_lt
  have hnOLt := (rdU32At cecBs 16).toNat_lt; frecipe split_ret0
  have hCTot : nPi + 1 + nG < cecMaxNodes := by
    simp only [UInt32.toNat_toBitVec] at hc
    rwa [show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (u32_add1_add_lt64 hnPiLt hnGLt)] at hc
  clear hc; frecipe split_ret0; have hCOPos : 1 ≤ nO := u32_ge1_of_mod hc; clear hc
  frecipe split_ret0; have hCOBd : nO ≤ cecMaxOut := u32_le_lit_of_mod (by decide) hc; clear hc
  frecipe split_ret0; have hCLen : cecBs.length = 20 + 8 * nG + 8 * nO := cec_len_eq hcLt64 hc
  clear hc; c0_hfast_nogrp_nobound
  have hCecWf : CecBufWf cecBs := ⟨hC20, hC64, hCMagEq, hCVerEq, hCTot, hCOPos, hCOBd, hCLen⟩
  refine wp_load_hdr (by decide) hP12 hP64 hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_hdr (by decide) hW40 hW64 hmW ?_; let nFns := (rdU32At witBs 4).toNat
  frecipe split_ret0; have hNFnsEq : (rdU32At pkgBs 8).toNat = nFns := u32_toNat_eq_of_setWidth64 hc
  clear hc; frecipe split_ret0; have hFnsPos : 1 ≤ nFns := u32_ge1_of_mod hc; clear hc
  frecipe split_ret0; have hFnsBd : nFns < 0x1000000 := u32_lt_lit_of_mod (by decide) hc
  clear hc; c0_hfast_nogrp_nobound; refine wp_load_hdr (by decide) hW40 hW64 hmW ?_
  let nFr := (rdU32At witBs 8).toNat
  frecipe split_ret0; have hFrPos : 1 ≤ nFr := u32_ge1_of_mod hc; clear hc
  frecipe split_ret0; have hFrBd : nFr < 0x1000000 := u32_lt_lit_of_mod (by decide) hc
  clear hc; c0_hfast_nogrp_nobound; refine wp_load_hdr (by decide) hW40 hW64 hmW ?_
  let nSl := (rdU32At witBs 12).toNat
  frecipe split_ret0; have hSlBd : nSl < 0x10000000 := u32_lt_lit_of_mod (by decide) hc
  clear hc; c0_hfast_nogrp_nobound; refine wp_load_hdr (by decide) hW40 hW64 hmW ?_
  let nSL := (rdU32At witBs 16).toNat
  frecipe split_ret0; have hSLBd : nSL < 0x20000000 := u32_lt_lit_of_mod (by decide) hc
  clear hc; c0_hfast_nogrp_nobound; refine wp_load_hdr (by decide) hW40 hW64 hmW ?_
  let nAux := (rdU32At witBs 20).toNat
  frecipe split_ret0; have hAxBd : nAux < 0x20000000 := u32_lt_lit_of_mod (by decide) hc
  clear hc; c0_hfast_nogrp_nobound; refine wp_load_hdr (by decide) hW40 hW64 hmW ?_
  c0_hfast_nogrp_nobound; refine wp_load_hdr (by decide) hW40 hW64 hmW ?_
  let nPo := (rdU32At witBs 24).toNat; let nFl := (rdU32At witBs 28).toNat
  have hnPoLt := (rdU32At witBs 24).toNat_lt; have hnFlLt := (rdU32At witBs 28).toNat_lt
  frecipe split_ret0
  have hOutSum : nPo + nFl = nO := by
    rw [extuw_toBitVec, extuw_toBitVec, extuw_toBitVec,
      bv64_ofNat_add (lt64_of_u32_add hnPoLt hnFlLt)] at hc
    exact (bv64_ofNat_eq_iff (lt64_of_u32_add hnPoLt hnFlLt) (lt32_lt64 hnOLt)).mp hc
  clear hc; frecipe split_ret0
  have hWLen := mww_total_bytes_eq hwLt64 hFnsBd hFrBd hSlBd hSLBd hAxBd hc; clear hc
  have hMww : MwwBufWf pkgBs cecBs witBs :=
    ⟨hP12, hP64, hPMagEq, hPVerEq, hW40, hW64, hWMagEq, hNFnsEq, hFnsPos, hFnsBd,
      hFrPos, hFrBd, hSlBd, hSLBd, hAxBd, hOutSum, hWLen⟩
  refine stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hCecWfFn _ m _ X ⟨
    cecBs, _, hCecWf, hmC, fun rc h => ⟨rfl, h⟩⟩) fun hCecTopo => ?_
  refine stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hPkgTabFn _ m _ X ⟨
    pkgBs, cecBs, witBs, _, hMww, hpLt64, rfl, hmPW, fun rc h => ⟨rfl, h⟩⟩) fun hPkgTab => ?_
  let invFr (lim : Nat) : Prop := ∀ fr' < lim, FramePost pkgBs cecBs witBs fr'
  refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ invFr nFr)
    (fun rem xs mL =>
      ∃ fr : Nat, fr < nFr ∧ rem = nFr - fr ∧ xs.1 = BitVec.ofNat 64 fr ∧ m = mL ∧ invFr fr)
    (fun _ _ mEnd h => by
      rcases h with ⟨rfl, hAllFr⟩; dsimp only [Blocks.get_here]
      exact stepCall_tail (P := ModWordMiterRawOk pkgBs cecBs witBs) (by
        dsimp only [vals, Arg.val]; exact hRootIoFn _ m _ X ⟨pkgBs, cecBs, witBs, R, hCecWf, hMww,
          hPkgTab, hAllFr, hm, fun rc h => ⟨rfl, h.imp_right fun hr =>
            ⟨hr.1, hCecWf, hCecTopo, hMww, hPkgTab,
              (fun g hA hSz hNd fr hfr => hAllFr fr hfr g hA hSz hNd), hr.2⟩⟩⟩) hQ)
    ?_ (fun _ L _ hL => hL nFr (0, ()) m ⟨0, hFrPos, (Nat.sub_zero nFr).symm, rfl, rfl,
      fun _ h => nomatch h⟩)
  rintro B L rem ⟨frV, ⟨⟩⟩ mL hB hL ⟨fr, hfrLt, hrem, rfl, rfl, hPrevFr⟩
  subst hrem; dsimp only [Blocks.get_here]
  refine stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hFrameFn _ m _ X ⟨
    pkgBs, cecBs, witBs, fr, R, hCecWf, hMww, hPkgTab, hfrLt, hPrevFr, rfl, hm,
    fun rc h => ⟨rfl, h⟩⟩) fun hFrOk => ?_
  exact wp_loop_inc_bv (P := invFr) (extuw_toBitVec _) hfrLt (Nat.lt_trans hFrBd (by decide))
    hL hB (forall_lt_succ hPrevFr hFrOk)

/-! ## 6. Unified `wordAigAllEnv`, `ModuleOk`, & Arch-Free `wordAigAllUnit` -/

/-- Unified specification environment covering all 24 functions of `wordAigAllMod`
(9 shared core `wa_check_*` + 15 modular `mw_check_*` / `check_mod_word_miter`). -/
@[expose] def wordAigAllEnv : Env := fun name ps rs =>
  match ps, rs with
  | [.bits 64], [.bits 64] =>
    if name == "mw_check_cec_wf" then mwCheckCecWfSpec else fun _ _ _ _ => False
  | [.bits 64, .bits 64, .bits 64], [.bits 64] =>
    if name == "mw_check_pkg_table" then mwCheckPkgTableSpec
    else if name == "mw_check_eq_lits" then mwCheckEqLitsSpec
    else if name == "mw_check_root_in" then mwCheckRootInSpec
    else if name == "mw_check_root_io" then mwCheckRootIoSpec
    else fun _ _ _ _ => False
  | [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    if name == "mw_check_fn_span" then mwCheckFnSpanSpec
    else if name == "mw_check_frame" then mwCheckFrameSpec
    else fun _ _ _ _ => False
  | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    if name == "mw_check_root_po" then mwCheckRootPoSpec else fun _ _ _ _ => False
  | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    if name == "wa_check_addsub" then waCheckAddSubSpec
    else if name == "wa_check_cmp" then waCheckCmpSpec
    else if name == "wa_check_eq" then waCheckEqSpec
    else if name == "wa_check_shift" then waCheckShiftSpec
    else if name == "wa_check_mul" then waCheckMulSpec
    else if name == "mw_check_wire_lo" then mwCheckWireSpec
    else if name == "mw_check_wire_hi" then mwCheckWireHiSpec
    else if name == "mw_check_gate_lo" then mwCheckGateSpec 2 7
    else if name == "mw_check_gate_hi" then mwCheckGateSpec 8 19
    else if name == "mw_check_call_op" then mwCheckCallOpSpec
    else if name == "mw_check_root_rmap" then mwCheckRootRmapSpec
    else if name == "check_mod_word_miter" then checkModWordMiterSpec
    else fun _ _ _ _ => False
  | [.bits 64, .bits 32, .bits 32, .bits 32], [.bits 64] =>
    if name == "wa_check_and" then waCheckAndSpec else fun _ _ _ _ => False
  | [.bits 64, .bits 32, .bits 32, .bits 32, .bits 32, .bits 32], [.bits 64] =>
    if name == "wa_check_xor" then waCheckXorSpec else fun _ _ _ _ => False
  | [.bits 64, .bits 32, .bits 32, .bits 32, .bits 32, .bits 64], [.bits 64] =>
    if name == "wa_check_ite" then waCheckIteSpec
    else if name == "wa_check_fa" then waCheckFaSpec
    else fun _ _ _ _ => False
  | _, _ => fun _ _ _ _ => False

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
  intro fn hfn; dsimp only [wordAigAllMod, wordAigAllFns] at hfn
  rcases List.mem_append.mp hfn with h | h
  · dsimp only [wordAigFns] at h
    rcases List.mem_cons.mp h with rfl | h; exact waCheckAnd_wf
    rcases List.mem_cons.mp h with rfl | h; exact waCheckXor_wf
    rcases List.mem_cons.mp h with rfl | h; exact waCheckIte_wf
    rcases List.mem_cons.mp h with rfl | h; exact waCheckFa_wf
    rcases List.mem_cons.mp h with rfl | h; exact waCheckAddSub_wf
    rcases List.mem_cons.mp h with rfl | h; exact waCheckCmp_wf
    rcases List.mem_cons.mp h with rfl | h; exact waCheckEq_wf
    rcases List.mem_cons.mp h with rfl | h; exact waCheckShift_wf
    rcases List.mem_cons.mp h with rfl | h; exact waCheckMul_wf; nomatch h
  · dsimp only [modWordFns] at h
    rcases List.mem_cons.mp h with rfl | h; exact mwCheckCecWf_wf
    rcases List.mem_cons.mp h with rfl | h; exact mwCheckFnSpan_wf
    rcases List.mem_cons.mp h with rfl | h; exact mwCheckPkgTable_wf
    rcases List.mem_cons.mp h with rfl | h; exact mwCheckWireLo_wf
    rcases List.mem_cons.mp h with rfl | h; exact mwCheckWireHi_wf
    rcases List.mem_cons.mp h with rfl | h; exact mwCheckGateLo_wf
    rcases List.mem_cons.mp h with rfl | h; exact mwCheckGateHi_wf
    rcases List.mem_cons.mp h with rfl | h; exact mwCheckEqLits_wf
    rcases List.mem_cons.mp h with rfl | h; exact mwCheckCallOp_wf
    rcases List.mem_cons.mp h with rfl | h; exact mwCheckFrame_wf
    rcases List.mem_cons.mp h with rfl | h; exact mwCheckRootIn_wf
    rcases List.mem_cons.mp h with rfl | h; exact mwCheckRootPo_wf
    rcases List.mem_cons.mp h with rfl | h; exact mwCheckRootRmap_wf
    rcases List.mem_cons.mp h with rfl | h; exact mwCheckRootIo_wf
    rcases List.mem_cons.mp h with rfl | h; exact checkModWordMiter_wf; nomatch h

public theorem wordAigAllMod_ok : ModuleOk wordAigAllEnv wordAigAllMod :=
  Module.moduleOk_of_checkAcyclic wordAigAllMod_acyclic wordAigAllMod_fn_wf
    (fun _ h xs m Q X hc => by
      let E := wordAigAllEnv
      let f {α β γ δ : Sort _} {P : α → β → γ → δ → Prop} (a : α) (b : β) (c : γ) (d : δ)
          (x : P a b c d) := x
      dsimp only [wordAigAllMod, wordAigAllFns] at h
      rcases List.mem_append.mp h with h | h
      · dsimp only [wordAigFns] at h
        rcases List.mem_cons.mp h with rfl | h; exact waCheckAnd_wp E xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact waCheckXor_wp E f xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact waCheckIte_wp E f xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact waCheckFa_wp E f f xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact waCheckAddSub_wp E f xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact waCheckCmp_wp E f f xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact waCheckEq_wp E f f xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact waCheckShift_wp E f xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact waCheckMul_wp E f f xs m Q X hc; nomatch h
      · dsimp only [modWordFns] at h
        rcases List.mem_cons.mp h with rfl | h; exact mwCheckCecWf_wp E xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact mwCheckFnSpan_wp E xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact mwCheckPkgTable_wp E f xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact mwCheckWireLo_wp E xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact mwCheckWireHi_wp E xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact mwCheckGateLo_wp E f f f f xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact mwCheckGateHi_wp E f f f f xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact mwCheckEqLits_wp E xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact mwCheckCallOp_wp E f xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact mwCheckFrame_wp E f f f f f xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact mwCheckRootIn_wp E xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact mwCheckRootPo_wp E xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact mwCheckRootRmap_wp E xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact mwCheckRootIo_wp E f f f xs m Q X hc
        rcases List.mem_cons.mp h with rfl | h; exact checkModWordMiter_wp E f f f f xs m Q X hc
        nomatch h)

/-- Arch-free verified `QbeUnit` serving `check_mod_word_miter` (`W2AG/CEC2/MWW1`) inside ONE
single verified x86-64 image. -/
@[expose] def wordAigAllUnit : QbeUnit := ⟨wordAigAllMod, wordAigAllEnv, wordAigAllMod_ok⟩

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
