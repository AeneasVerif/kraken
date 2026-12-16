/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Bytestring
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbb
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared FrameCalc V2.9 Helpers for `Proofs.Crypto.Bytestring.Cbb`

Shared `encodeBE` lemmas, `cbb_buffer_st`/`cbb_child_st` bitfield & 48-byte zeroing lemmas,
`CbbHeadMem` decomposition, arbitrary-depth `CbbChainSeg` zipper algebra, `bsslCbbFlushSpec`
monotonicity/framing, and `nullReserved` stack-pointer non-nullability lemmas for all `14` `CBB`
proofs (`<= std3`, zero `public section`, `framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbb
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open scoped LeanQbe.T.FC

/-! ## 1. Pure `encodeBE` & Buffer / BitVec Arithmetic -/

public theorem encodeBE_length : ∀ (k v : Nat), (encodeBE k v).length = k
  | 0, _ => rfl
  | k + 1, v => by simp [encodeBE, encodeBE_length k (v / 256)]

public theorem encodeBE_cons_step : ∀ (k v : Nat),
    UInt8.ofNat ((v / 256 ^ k) % 256) :: encodeBE k v = encodeBE (k + 1) v
  | 0, v => by simp [encodeBE]
  | k + 1, v => by
    conv => lhs; unfold encodeBE
    conv => rhs; rw [encodeBE]
    rw [← List.cons_append]
    have hpow : v / 256 ^ (k + 1) = (v / 256) / 256 ^ k := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]
    rw [hpow, encodeBE_cons_step k (v / 256)]

public theorem sep_eq_target_r {A : Mem 64 → Prop} {p : BitVec 64} {bs₁ bs₂ : List UInt8}
    {m : Mem 64} (hm : (A ⋆ Eq (bs₁.At p)) m) (heq : bs₁ = bs₂) :
    (A ⋆ Eq (bs₂.At p)) m := heq ▸ hm

public theorem sep_eq_target1 {A : Mem 64 → Prop} {p : BitVec 64} {bs₁ bs₂ : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (A ⋆ Eq (bs₁.At p) ⋆ R) m) (heq : bs₁ = bs₂) :
    (A ⋆ Eq (bs₂.At p) ⋆ R) m := heq ▸ hm

public theorem buf_split_3 (base : BitVec 64) (bs : List UInt8) (off len : BitVec 64)
    (hle : off.toNat + len.toNat ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    Eq (bs.At base) =
      (Eq ((bs.take off.toNat).At base) ⋆
       Eq (((bs.drop off.toNat).take len.toNat).At (base + off)) ⋆
       Eq ((bs.drop (off.toNat + len.toNat)).At (base + off + len))) := by
  have h1 : bs = bs.take off.toNat ++
      ((bs.drop off.toNat).take len.toNat ++ bs.drop (off.toNat + len.toNat)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hl1 : (bs.take off.toNat).length = off.toNat := List.length_take_of_le (by omega)
  have hl2 : ((bs.drop off.toNat).take len.toNat).length = len.toNat :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hf1 : (bs.take off.toNat).length +
      ((bs.drop off.toNat).take len.toNat ++ bs.drop (off.toNat + len.toNat)).length ≤ 2 ^ 64 := by
    simp [hl1, hl2, List.length_drop]; omega
  have hf2 : ((bs.drop off.toNat).take len.toNat).length +
      (bs.drop (off.toNat + len.toNat)).length ≤ 2 ^ 64 := by
    simp [hl2, List.length_drop]; omega
  funext mx; apply propext; conv => lhs; rw [h1]
  rw [Mem.At_append_sep _ _ base hf1, hl1, BitVec.ofNat_toNat,
    Mem.At_append_sep _ _ _ hf2, hl2, BitVec.ofNat_toNat]
  exact ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem buf_merge_3 (base : BitVec 64) (bs mid : List UInt8) (off len : BitVec 64)
    (hmid : mid.length = len.toNat) (hle : off.toNat + len.toNat ≤ bs.length)
    (hfit : bs.length ≤ 2 ^ 64) :
    (Eq ((bs.take off.toNat).At base) ⋆ Eq (mid.At (base + off)) ⋆
      Eq ((bs.drop (off.toNat + len.toNat)).At (base + off + len))) =
    Eq ((bs.take off.toNat ++ mid ++ bs.drop (off.toNat + len.toNat)).At base) := by
  have hl1 : (bs.take off.toNat).length = off.toNat := List.length_take_of_le (by omega)
  have hf2 : mid.length + (bs.drop (off.toNat + len.toNat)).length ≤ 2 ^ 64 := by
    simp [hmid, List.length_drop]; omega
  have hf1 : (bs.take off.toNat).length +
      (mid ++ bs.drop (off.toNat + len.toNat)).length ≤ 2 ^ 64 := by
    simp [hl1, hmid, List.length_drop]; omega
  funext mx; apply propext
  rw [List.append_assoc, Mem.At_append_sep _ _ base hf1, hl1, BitVec.ofNat_toNat,
    Mem.At_append_sep _ _ _ hf2, hmid, BitVec.ofNat_toNat]
  exact ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem cbb_add_bv_ok {len cap d : BitVec 64} (hok : len.toNat + d.toNat ≤ cap.toNat) :
    ¬ (len + d < len) ∧ ¬ (cap < len + d) ∧ (len + d).toNat = len.toNat + d.toNat := by
  have hcap := cap.isLt
  have hadd : (len + d).toNat = len.toNat + d.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by rw [BitVec.lt_def, hadd]; omega, by rw [BitVec.lt_def, hadd]; omega, hadd⟩

public theorem cbb_add_bv_err {len cap d : BitVec 64}
    (hnok : ¬ (len.toNat + d.toNat ≤ cap.toNat)) (hnw : ¬ (len + d < len)) :
    cap < len + d := by
  have hcap := cap.isLt; have hlen := len.isLt; have hd := d.isLt
  rw [BitVec.lt_def] at hnw ⊢
  by_cases hov : len.toNat + d.toNat < 2 ^ 64
  · rw [BitVec.toNat_add, Nat.mod_eq_of_lt hov]; omega
  · exfalso; apply hnw
    rw [BitVec.toNat_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

public theorem bv64_dec_pos {rem : BitVec 64} (h : 0#64 < rem) :
    0 < rem.toNat ∧ (rem - 1).toNat = rem.toNat - 1 ∧ (rem - 1#64).toNat = rem.toNat - 1 := by
  rw [BitVec.lt_def, show (0#64 : BitVec 64).toNat = 0 from rfl] at h
  have hle1 : (1#64 : BitVec 64) ≤ rem := by
    rw [BitVec.le_def, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  have h1 : (rem - 1#64).toNat = rem.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le hle1, show (1#64 : BitVec 64).toNat = 1 from rfl]
  exact ⟨h, h1, h1⟩

/-! ## 2. `cbb_buffer_st` / `cbb_child_st` Bitfields & 48B Zero-Init Layouts -/

public theorem cbb_error_zero_iff (b : cbb_buffer_st) :
    ((b._bf_24 >>> 1#32) &&& 1#32 = 0#32) ↔ b.error = 0#1 := by
  have h := c0Bf_extract_shr (uBits := 32) (bitOff := 1) (w := 1) (by decide) (by decide) b._bf_24
  change ((b._bf_24 >>> BitVec.ofNat 32 1) &&& BitVec.ofNat 32 ((1 <<< 1) - 1) = 0#32) ↔ _
  rw [h]; change ((b.error).setWidth 32 = 0#32) ↔ b.error = 0#1
  constructor
  · intro hz; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat hz; have hlt := b.error.isLt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
  · intro h0; rw [h0]; rfl

public theorem bv32_set_bit1_one (u : BitVec 32) :
    (u &&& 4294967293#32) ||| 2#32 = c0BfSet 1 1 u 1#1 := by
  have h1 : (4294967293#32 : BitVec 32) = ~~~((BitVec.allOnes 1).setWidth 32 <<< 1) := by decide
  have h2 : (2#32 : BitVec 32) = (1#1).setWidth 32 <<< 1 := by decide
  rw [h1, h2]; rfl

public theorem zero48_to_root (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Eq ((List.replicate 48 (0 : UInt8)).At p) ⋆ R) m) :
    (bsslCbbRootHdr p 0#64 ⋆
      Eq (({ buf := 0#64, len := 0#64, cap := 0#64, _bf_24 := 0#32, _pad0 := 0#32 } :
        cbb_buffer_st).At (p + 16#64)) ⋆ R) m := by
  have hz : List.replicate 48 (0 : UInt8) =
      Int.toBytes 8 (0#64).toInt ++ (Int.toBytes 1 (0#8).toInt ++ (List.replicate 7 (0 : UInt8) ++
      ({ buf := 0#64, len := 0#64, cap := 0#64, _bf_24 := 0#32, _pad0 := 0#32 } :
        cbb_buffer_st).toBytes)) := by decide
  rw [hz, eq_append_At p _ _ (by decide), Int.toBytes_length,
    eq_append_At (p + 8#64) _ _ (by decide), Int.toBytes_length,
    eq_append_At (p + 8#64 + 1#64) _ _ (by decide), List.length_replicate] at h
  simp only [ptr_add_ofNat_assoc] at h
  have hreg : ∀ m0, Eq ((List.replicate 7 0).At (p + 9#64)) m0 → region (p + 9#64) 7 m0 :=
    fun _ h0 => h0 ▸ ⟨_, rfl, rfl⟩
  have h' := sep_mono hreg (by framecalc using h : (Eq ((List.replicate 7 0).At (p + 9#64)) ⋆
    (cell64 p 0#64 ⋆ cell (t := i8) (p + 8#64) 0#8 ⋆
      Eq (({ buf := 0#64, len := 0#64, cap := 0#64, _bf_24 := 0#32, _pad0 := 0#32 } :
        cbb_buffer_st).At (p + 16#64)) ⋆ R)) m)
  unfold bsslCbbRootHdr; framecalc using h'

public theorem zero48_to_child_init (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Eq ((List.replicate 48 (0 : UInt8)).At p) ⋆ R) m) :
    (cell64 p 0#64 ⋆ cell (t := i8) (p + 8#64) 0#8 ⋆ region (p + 9#64) 7 ⋆
      Eq (({ base := 0#64, offset := 0#64, pending_len_len := 0#8, _bf_17 := 0#8, _pad0 := 0#48 } :
        cbb_child_st).At (p + 16#64)) ⋆ region (p + 40#64) 8 ⋆ R) m := by
  have hz : List.replicate 48 (0 : UInt8) =
      Int.toBytes 8 (0#64).toInt ++ (Int.toBytes 1 (0#8).toInt ++ (List.replicate 7 (0 : UInt8) ++
      (({ base := 0#64, offset := 0#64, pending_len_len := 0#8, _bf_17 := 0#8, _pad0 := 0#48 } :
        cbb_child_st).toBytes ++ List.replicate 8 (0 : UInt8)))) := by decide
  rw [hz, eq_append_At p _ _ (by decide), Int.toBytes_length,
    eq_append_At (p + 8#64) _ _ (by decide), Int.toBytes_length,
    eq_append_At (p + 8#64 + 1#64) _ _ (by decide), List.length_replicate,
    eq_append_At (p + 8#64 + 1#64 + 7#64) _ _ (by decide), cbb_child_st.toBytes_length] at h
  simp only [ptr_add_ofNat_assoc] at h
  have hr7 : ∀ m0, Eq ((List.replicate 7 0).At (p + 9#64)) m0 → region (p + 9#64) 7 m0 :=
    fun _ h0 => h0 ▸ ⟨_, rfl, rfl⟩
  have hr8 : ∀ m0, Eq ((List.replicate 8 0).At (p + 40#64)) m0 → region (p + 40#64) 8 m0 :=
    fun _ h0 => h0 ▸ ⟨_, rfl, rfl⟩
  have h1 : (Eq ((List.replicate 7 0).At (p + 9#64)) ⋆ (Eq ((List.replicate 8 0).At (p + 40#64)) ⋆
      (cell64 p 0#64 ⋆ cell (t := i8) (p + 8#64) 0#8 ⋆
      Eq (({ base := 0#64, offset := 0#64, pending_len_len := 0#8, _bf_17 := 0#8, _pad0 := 0#48 } :
        cbb_child_st).At (p + 16#64)) ⋆ R))) m := by framecalc using h
  have h2 : (region (p + 9#64) 7 ⋆ (region (p + 40#64) 8 ⋆
      (cell64 p 0#64 ⋆ cell (t := i8) (p + 8#64) 0#8 ⋆
      Eq (({ base := 0#64, offset := 0#64, pending_len_len := 0#8, _bf_17 := 0#8, _pad0 := 0#48 } :
        cbb_child_st).At (p + 16#64)) ⋆ R))) m :=
    sep_mono hr7 (sep_mono_r (fun _ x => sep_mono hr8 x) h1)
  fperm h2

public theorem cbbChild_slice16_eq (b o : BitVec 64) (p : BitVec 8) (a : BitVec 1) :
    let s : cbb_child_st := cbb_child_st.mk b o p (a.setWidth 8) 0#48
    (s.toBytes.drop 16).take 4 =
      [UInt8.ofNat p.toNat, UInt8.ofNat (a.setWidth 8).toNat, 0, 0] := by
  intro s; dsimp only [s, cbb_child_st.toBytes]
  have h16 : (Int.toBytes 8 b.toInt ++ Int.toBytes 8 o.toInt).length = 16 := by
    simp [Int.toBytes_length]
  rw [List.drop_left' h16, show Int.toBytes 6 (0#48).toInt = [0, 0, 0, 0, 0, 0] by decide,
    toBytes_1_bv8, toBytes_1_bv8]; rfl

public theorem cbbChild_word16_toNat (b o : BitVec 64) (p : BitVec 8) (a : BitVec 1) :
    let s : cbb_child_st := cbb_child_st.mk b o p (a.setWidth 8) 0#48
    (BitVec.ofInt 32 (Int.ofBytes ((s.toBytes.drop 16).take 4))).toNat =
      p.toNat + 256 * a.toNat := by
  intro s; rw [cbbChild_slice16_eq b o p a]
  have hp := p.isLt; have ha := a.isLt
  have ha8 : (a.setWidth 8).toNat = a.toNat := bv_zext_toNat (by decide) a
  simp only [Int.ofBytes, List.foldr, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hp,
    ha8, UInt8.toNat_zero, Int.ofNat_zero, Int.zero_mul, Int.zero_add, BitVec.toNat_ofInt]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

public theorem cbbChild_asn1_bit (b o : BitVec 64) (p : BitVec 8) (a : BitVec 1) :
    let s : cbb_child_st := cbb_child_st.mk b o p (a.setWidth 8) 0#48
    (BitVec.ofInt 32 (Int.ofBytes ((s.toBytes.drop 16).take 4)) >>> 8) &&& 1#32 =
      a.setWidth 32 := by
  intro s; apply BitVec.eq_of_toNat_eq
  have hw := cbbChild_word16_toNat b o p a
  have hp := p.isLt; have ha := a.isLt
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hw,
    bv_zext_toNat (by decide) a, show (1#32 : BitVec 32).toNat = 1 from rfl,
    show (2 ^ 8 : Nat) = 256 from rfl, show (p.toNat + 256 * a.toNat) / 256 = a.toNat by omega]
  rcases (by omega : a.toNat = 0 ∨ a.toNat = 1) with h0 | h1
  · simp [h0]
  · simp [h1]

public theorem cbbChild_asn1_zero_iff (a : BitVec 1) : (a.setWidth 32 = 0#32) ↔ a = 0#1 := by
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat h; rw [bv_zext_toNat (by decide) a] at ht; exact ht
  · rintro rfl; rfl

public theorem cbbChild_clear_asn1 (b o : BitVec 64) (p : BitVec 8) :
    let s : cbb_child_st := cbb_child_st.mk b o p 0#8 0#48
    let ld : BitVec 32 := BitVec.ofInt 32 (Int.ofBytes ((s.toBytes.drop 16).take 4))
    s.toBytes.take 16 ++ Int.toBytes 4 ((ld &&& 4294967039#32) ||| 0#32).toInt ++
      s.toBytes.drop (16 + 4) = s.toBytes := by
  intro s ld
  have hld : ld = p.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    have hw := cbbChild_word16_toNat b o p 0#1
    rw [show (0#1 : BitVec 1).setWidth 8 = 0#8 from rfl] at hw
    rw [show (0#1 : BitVec 1).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at hw
    rw [bv_zext_toNat (by decide) p]; exact hw
  have hmask : (p.setWidth 32 &&& 4294967039#32) ||| 0#32 = p.setWidth 32 := by
    rw [BitVec.or_zero]; apply BitVec.eq_of_getLsbD_eq; intro k hk
    by_cases hk8 : k < 8
    · have hb : (4294967039#32 : BitVec 32).getLsbD k = true := by revert k; decide
      simp [hk8, hb]
    · simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
        BitVec.getLsbD_of_ge p k (by omega), Bool.false_and]
  have htb : Int.toBytes 4 ((ld &&& 4294967039#32) ||| 0#32).toInt =
      (s.toBytes.drop 16).take 4 := by
    rw [hld, hmask, ← hld]
    exact FC.toBytes_ofInt_ofBytes_eq 4 _ (by
      rw [List.length_take_of_le (by rw [List.length_drop, cbb_child_st.toBytes_length]; decide)])
  rw [htb, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-! ## 3. `CbbHeadMem` Decomposition & Arbitrary-Depth `CbbChainSeg` Zipper -/

/-- Tail of `CbbHeadMem cbbPtr nextChild kind` after the leading 8-byte `child` pointer. -/
@[expose] public def CbbHeadTail (cbbPtr : BitVec 64) : CbbKind → Mem 64 → Prop
  | .root => cell (t := i8) (cbbPtr + 8#64) 0#8 ⋆ region (cbbPtr + 9#64) 7
  | .child st =>
    cell (t := i8) (cbbPtr + 8#64) 1#8 ⋆ region (cbbPtr + 9#64) 7 ⋆
    Eq (st.At (cbbPtr + 16#64)) ⋆ region (cbbPtr + 40#64) 8

public theorem CbbHeadMem_eq (cbbPtr nextChild : BitVec 64) (kind : CbbKind) :
    CbbHeadMem cbbPtr nextChild kind = (cell64 cbbPtr nextChild ⋆ CbbHeadTail cbbPtr kind) := by
  cases kind <;> funext m <;> apply propext <;>
    simp only [CbbHeadMem, CbbHeadTail, bsslCbbRootHdr] <;>
    exact ⟨fun h => by fperm h, fun h => by fperm h⟩

/-- Next pointer targeting the head of `ys` if non-empty, or `nextPtr` if `ys = []`. -/
@[expose] public def cbbSegHead (ys : List BsslCbbChildLink) (nextPtr : BitVec 64) : BitVec 64 :=
  match ys with
  | [] => nextPtr
  | y :: _ => y.ptr

/-- Arbitrary-depth child chain segment ending with `child = nextPtr` on its last node. -/
@[expose] public def CbbChainSeg (basePtr : BitVec 64) :
    List BsslCbbChildLink → BitVec 64 → Mem 64 → Prop
  | [], _ => emp
  | [c], nextPtr => fun m => c.ptr ≠ 0#64 ∧
      bsslCbbChildSlotRaw c.ptr nextPtr c.isChild (c.effBase basePtr) c.offset c.pendLen c.asn1 m
  | c :: d :: rest, nextPtr => fun m => c.ptr ≠ 0#64 ∧
      (bsslCbbChildSlotRaw c.ptr d.ptr c.isChild (c.effBase basePtr) c.offset c.pendLen c.asn1 ⋆
        CbbChainSeg basePtr (d :: rest) nextPtr) m

public theorem CbbChainSeg_zero (basePtr : BitVec 64) :
    ∀ (xs : List BsslCbbChildLink), CbbChainSeg basePtr xs 0#64 = CbbChildChainMem basePtr xs
  | [] => rfl
  | [c] => by
    funext m; apply propext
    simp only [CbbChainSeg, CbbChildChainMem, cbbChainNext, sep_emp]
  | c :: d :: rest => by
    funext m; apply propext
    simp only [CbbChainSeg, CbbChildChainMem, cbbChainNext, CbbChainSeg_zero basePtr (d :: rest)]

public theorem CbbChainSeg_append (basePtr : BitVec 64) :
    ∀ (xs ys : List BsslCbbChildLink) (nextPtr : BitVec 64),
      CbbChainSeg basePtr (xs ++ ys) nextPtr =
        (CbbChainSeg basePtr xs (cbbSegHead ys nextPtr) ⋆ CbbChainSeg basePtr ys nextPtr)
  | [], ys, nextPtr => by
    funext m; apply propext; simp only [List.nil_append, CbbChainSeg, emp_sep]
  | [c], [], nextPtr => by
    funext m; apply propext; simp only [List.append_nil, CbbChainSeg, cbbSegHead, sep_emp]
  | [c], y :: ys, nextPtr => by
    funext m; apply propext
    simp only [List.singleton_append, CbbChainSeg, cbbSegHead]
    exact ⟨fun ⟨h1, h2⟩ => sep_pure_l.mpr ⟨h1, h2⟩, fun h => sep_pure_l.mp h⟩
  | c :: d :: xs, ys, nextPtr => by
    funext m; apply propext
    simp only [List.cons_append, CbbChainSeg]
    have ih := CbbChainSeg_append basePtr (d :: xs) ys nextPtr
    rw [← List.cons_append, ih]
    constructor
    · rintro ⟨hc, hm⟩; exact sep_pure_l.mpr ⟨hc, by fperm hm⟩
    · intro hm; obtain ⟨hc, hm'⟩ := sep_pure_l.mp hm; exact ⟨hc, by fperm hm'⟩

public theorem cbbChainNext_append_singleton (xs : List BsslCbbChildLink) (c : BsslCbbChildLink) :
    cbbChainNext (xs ++ [c]) = cbbSegHead xs c.ptr := by
  cases xs <;> rfl

/-- Parent pointer for popping the innermost leaf after traversing `walked` links. -/
@[expose] public def cbbWalkParentPtr (cbbPtr : BitVec 64)
    (walked : List BsslCbbChildLink) : BitVec 64 :=
  match walked.getLast? with
  | none => cbbPtr
  | some parL => parL.ptr

/-- Context remaining after extracting `cell64 (cbbWalkParentPtr cbbPtr walked) nextPtr` from
`CbbHeadMem cbbPtr (cbbSegHead walked nextPtr) kind ⋆ CbbChainSeg basePtr walked nextPtr`. -/
@[expose] public def CbbPopCtx (cbbPtr basePtr : BitVec 64) (kind : CbbKind)
    (walked : List BsslCbbChildLink) : Mem 64 → Prop :=
  match walked.reverse with
  | [] => CbbHeadTail cbbPtr kind
  | parL :: pfxRev =>
    CbbHeadMem cbbPtr (cbbChainNext walked) kind ⋆
    CbbChainSeg basePtr pfxRev.reverse parL.ptr ⋆
    fun m => parL.ptr ≠ 0#64 ∧
      (cell (t := i8) (parL.ptr + 8#64) parL.isChild ⋆ region (parL.ptr + 9#64) 7 ⋆
        Eq (({ base := parL.effBase basePtr, offset := parL.offset, pending_len_len := parL.pendLen,
               _bf_17 := parL.asn1.setWidth 8, _pad0 := 0#48 } : cbb_child_st).At
          (parL.ptr + 16#64)) ⋆
        region (parL.ptr + 40#64) 8) m

public theorem CbbPopCtx_eq (cbbPtr basePtr : BitVec 64) (kind : CbbKind)
    (walked : List BsslCbbChildLink) (nextPtr : BitVec 64) :
    (cell64 (cbbWalkParentPtr cbbPtr walked) nextPtr ⋆ CbbPopCtx cbbPtr basePtr kind walked) =
      (CbbHeadMem cbbPtr (cbbSegHead walked nextPtr) kind ⋆
        CbbChainSeg basePtr walked nextPtr) := by
  cases hrev : walked.reverse with
  | nil =>
    have hw : walked = [] := List.reverse_eq_nil_iff.mp hrev
    subst hw; funext m; apply propext
    simp only [cbbWalkParentPtr, CbbPopCtx, List.getLast?_nil, List.reverse_nil, cbbSegHead,
      CbbChainSeg, sep_emp, CbbHeadMem_eq]
  | cons parL pfxRev =>
    have hw : walked = pfxRev.reverse ++ [parL] := by
      have := congrArg List.reverse hrev
      simpa using this
    have hlast : walked.getLast? = some parL := by rw [hw]; simp
    have hhead : cbbSegHead walked nextPtr = cbbChainNext walked := by
      rw [hw]; cases pfxRev.reverse <;> rfl
    funext m; apply propext
    rw [cbbWalkParentPtr, hlast, hhead, CbbPopCtx, hrev]
    have hseg : CbbChainSeg basePtr walked nextPtr =
        (CbbChainSeg basePtr pfxRev.reverse parL.ptr ⋆ CbbChainSeg basePtr [parL] nextPtr) := by
      conv => lhs; rw [hw, CbbChainSeg_append]
      rfl
    rw [hseg]
    simp only [CbbChainSeg, bsslCbbChildSlotRaw]
    constructor
    · intro h
      have h1 : ((fun m => parL.ptr ≠ 0#64 ∧ (cell (t := i8) (parL.ptr + 8#64) parL.isChild ⋆
          region (parL.ptr + 9#64) 7 ⋆
          Eq (({ base := parL.effBase basePtr, offset := parL.offset,
                 pending_len_len := parL.pendLen, _bf_17 := parL.asn1.setWidth 8,
                 _pad0 := 0#48 } : cbb_child_st).At (parL.ptr + 16#64)) ⋆
          region (parL.ptr + 40#64) 8) m) ⋆
          (cell64 parL.ptr nextPtr ⋆ CbbHeadMem cbbPtr (cbbChainNext walked) kind ⋆
            CbbChainSeg basePtr pfxRev.reverse parL.ptr)) m := by fperm h
      obtain ⟨hparNz, h2⟩ := sep_pure_l.mp h1
      have h3 : ((fun m => parL.ptr ≠ 0#64 ∧
          (cell64 parL.ptr nextPtr ⋆ cell (t := i8) (parL.ptr + 8#64) parL.isChild ⋆
            region (parL.ptr + 9#64) 7 ⋆
            Eq (({ base := parL.effBase basePtr, offset := parL.offset,
                   pending_len_len := parL.pendLen, _bf_17 := parL.asn1.setWidth 8,
                   _pad0 := 0#48 } : cbb_child_st).At (parL.ptr + 16#64)) ⋆
            region (parL.ptr + 40#64) 8) m) ⋆
          (CbbHeadMem cbbPtr (cbbChainNext walked) kind ⋆
            CbbChainSeg basePtr pfxRev.reverse parL.ptr)) m :=
        sep_pure_l.mpr ⟨hparNz, by fperm h2⟩
      fperm h3
    · intro h
      have h1 : ((fun m => parL.ptr ≠ 0#64 ∧
          (cell64 parL.ptr nextPtr ⋆ cell (t := i8) (parL.ptr + 8#64) parL.isChild ⋆
            region (parL.ptr + 9#64) 7 ⋆
            Eq (({ base := parL.effBase basePtr, offset := parL.offset,
                   pending_len_len := parL.pendLen, _bf_17 := parL.asn1.setWidth 8,
                   _pad0 := 0#48 } : cbb_child_st).At (parL.ptr + 16#64)) ⋆
            region (parL.ptr + 40#64) 8) m) ⋆
          (CbbHeadMem cbbPtr (cbbChainNext walked) kind ⋆
            CbbChainSeg basePtr pfxRev.reverse parL.ptr)) m := by fperm h
      obtain ⟨hparNz, h2⟩ := sep_pure_l.mp h1
      have h3 : ((fun m => parL.ptr ≠ 0#64 ∧ (cell (t := i8) (parL.ptr + 8#64) parL.isChild ⋆
          region (parL.ptr + 9#64) 7 ⋆
          Eq (({ base := parL.effBase basePtr, offset := parL.offset,
                 pending_len_len := parL.pendLen, _bf_17 := parL.asn1.setWidth 8,
                 _pad0 := 0#48 } : cbb_child_st).At (parL.ptr + 16#64)) ⋆
          region (parL.ptr + 40#64) 8) m) ⋆
          (cell64 parL.ptr nextPtr ⋆ CbbHeadMem cbbPtr (cbbChainNext walked) kind ⋆
            CbbChainSeg basePtr pfxRev.reverse parL.ptr)) m :=
        sep_pure_l.mpr ⟨hparNz, by fperm h2⟩
      fperm h3

public theorem CbbChildChainDetached_to_fail (basePtr : BitVec 64) :
    ∀ (xs : List BsslCbbChildLink) (m : Mem 64),
      CbbChildChainDetached xs m → CbbChildChainFailMem basePtr xs m
  | [], _, hm => hm
  | c :: rest, m, hm => by
    simp only [CbbChildChainDetached, CbbChildChainFailMem] at hm ⊢
    exact sep_mono (fun _ h => ⟨0#64, 0#64, Or.inl rfl, Or.inl rfl, h⟩)
      (sep_mono_r (CbbChildChainDetached_to_fail basePtr rest) hm)

public theorem CbbChildChainMem_detached_to_fail (basePtr : BitVec 64) :
    ∀ (active detached : List BsslCbbChildLink) (m : Mem 64),
      (CbbChildChainMem basePtr active ⋆ CbbChildChainDetached detached) m →
      CbbChildChainFailMem basePtr (active ++ detached) m
  | [], detached, m, hm => by
    simp only [CbbChildChainMem, emp_sep, List.nil_append] at hm ⊢
    exact CbbChildChainDetached_to_fail basePtr detached m hm
  | [c], detached, m, hm => by
    simp only [CbbChildChainMem, cbbChainNext, sep_emp, List.singleton_append,
      CbbChildChainFailMem] at hm ⊢
    obtain ⟨_, hm'⟩ := sep_pure_l.mp hm
    exact sep_mono (fun _ h => ⟨0#64, c.effBase basePtr, Or.inl rfl, Or.inr rfl, h⟩)
      (sep_mono_r (CbbChildChainDetached_to_fail basePtr detached) hm')
  | c :: d :: rest, detached, m, hm => by
    have h1 : (fun m => c.ptr ≠ 0#64 ∧
        (bsslCbbChildSlotRaw c.ptr d.ptr c.isChild (c.effBase basePtr) c.offset c.pendLen c.asn1 ⋆
          CbbChildChainMem basePtr (d :: rest)) m) =
        CbbChildChainMem basePtr (c :: d :: rest) := rfl
    rw [← h1] at hm
    obtain ⟨_, hm'⟩ := sep_pure_l.mp hm
    have h2 : (bsslCbbChildSlotRaw c.ptr d.ptr c.isChild (c.effBase basePtr) c.offset c.pendLen
        c.asn1 ⋆ (CbbChildChainMem basePtr (d :: rest) ⋆ CbbChildChainDetached detached)) m := by
      fperm hm'
    simp only [List.cons_append, CbbChildChainFailMem, cbbChainNext]
    exact sep_mono (fun _ h => ⟨d.ptr, c.effBase basePtr, Or.inr rfl, Or.inr rfl, h⟩)
      (sep_mono_r (CbbChildChainMem_detached_to_fail basePtr (d :: rest) detached) h2)

public theorem cbbSegHead_zero (xs : List BsslCbbChildLink) :
    cbbSegHead xs 0#64 = cbbChainNext xs := by
  cases xs <;> rfl

/-- Load `curL->child` from arbitrary-depth `CbbChildChainMem` split
`active = walked ++ curL :: rem`. -/
public theorem cbb_walk_to_leaf_load (ro : RoState) {cbbPtr basePtr : BitVec 64} {kind : CbbKind}
    {active walked rem : List BsslCbbChildLink} {curL : BsslCbbChildLink}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hsplit : active = walked ++ curL :: rem)
    (hm : (CbbHeadMem cbbPtr (cbbChainNext active) kind ⋆
      CbbChildChainMem basePtr active ⋆ F) m) :
    loadVal (roLoadMem ro.mem m) i64 curL.ptr = some (cbbChainNext rem) ∧
      (∀ nextL rem', rem = nextL :: rem' → nextL.ptr ≠ 0#64) := by
  rw [← CbbChainSeg_zero basePtr active, hsplit, CbbChainSeg_append, CbbChainSeg_zero] at hm
  have hm1 : (CbbChildChainMem basePtr (curL :: rem) ⋆
      (CbbHeadMem cbbPtr (cbbChainNext (walked ++ curL :: rem)) kind ⋆
        CbbChainSeg basePtr walked (cbbSegHead (curL :: rem) 0#64) ⋆ F)) m := by fperm hm
  have hunf : CbbChildChainMem basePtr (curL :: rem) =
      fun m => curL.ptr ≠ 0#64 ∧
        (bsslCbbChildSlotRaw curL.ptr (cbbChainNext rem) curL.isChild (curL.effBase basePtr)
          curL.offset curL.pendLen curL.asn1 ⋆ CbbChildChainMem basePtr rem) m := rfl
  rw [hunf] at hm1
  obtain ⟨_, hm2⟩ := sep_pure_l.mp hm1
  refine ⟨?_, ?_⟩
  · refine loadVal_roLoadMem_of_mem ?_
    unfold bsslCbbChildSlotRaw at hm2
    exact loadVal_cell (by decide) (by fperm hm2 : (cell64 curL.ptr (cbbChainNext rem) ⋆ _) m)
  · intro nextL rem' hrem; subst hrem
    have hm3 : (CbbChildChainMem basePtr (nextL :: rem') ⋆
        (bsslCbbChildSlotRaw curL.ptr (cbbChainNext (nextL :: rem')) curL.isChild
          (curL.effBase basePtr) curL.offset curL.pendLen curL.asn1 ⋆
          (CbbHeadMem cbbPtr (cbbChainNext (walked ++ curL :: nextL :: rem')) kind ⋆
            CbbChainSeg basePtr walked (cbbSegHead (curL :: nextL :: rem') 0#64) ⋆ F))) m := by
      fperm hm2
    have hunf2 : CbbChildChainMem basePtr (nextL :: rem') =
        fun m => nextL.ptr ≠ 0#64 ∧
          (bsslCbbChildSlotRaw nextL.ptr (cbbChainNext rem') nextL.isChild
            (nextL.effBase basePtr) nextL.offset nextL.pendLen nextL.asn1 ⋆
            CbbChildChainMem basePtr rem') m := rfl
    rw [hunf2] at hm3
    exact (sep_pure_l.mp hm3).1

/-- Focus on the innermost leaf `curL` and its parent's `child` cell in `walked ++ [curL]`. -/
public theorem cbb_leaf_focus {cbbPtr basePtr : BitVec 64} {kind : CbbKind}
    {walked : List BsslCbbChildLink} {curL : BsslCbbChildLink}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CbbHeadMem cbbPtr (cbbChainNext (walked ++ [curL])) kind ⋆
      CbbChildChainMem basePtr (walked ++ [curL]) ⋆ F) m) :
    curL.ptr ≠ 0#64 ∧
      (cell64 (cbbWalkParentPtr cbbPtr walked) curL.ptr ⋆
        bsslCbbChildSlotRaw curL.ptr 0#64 curL.isChild (curL.effBase basePtr)
          curL.offset curL.pendLen curL.asn1 ⋆
        CbbPopCtx cbbPtr basePtr kind walked ⋆ F) m := by
  rw [cbbChainNext_append_singleton, ← CbbChainSeg_zero basePtr (walked ++ [curL]),
    CbbChainSeg_append] at hm
  simp only [cbbSegHead] at hm
  have hctx : ((CbbHeadMem cbbPtr (cbbSegHead walked curL.ptr) kind ⋆
      CbbChainSeg basePtr walked curL.ptr) ⋆
      (CbbChainSeg basePtr [curL] 0#64 ⋆ F)) m := by fperm hm
  rw [← CbbPopCtx_eq cbbPtr basePtr kind walked curL.ptr] at hctx
  have hcur : (CbbChainSeg basePtr [curL] 0#64 ⋆
      (cell64 (cbbWalkParentPtr cbbPtr walked) curL.ptr ⋆
        CbbPopCtx cbbPtr basePtr kind walked ⋆ F)) m := by fperm hctx
  simp only [CbbChainSeg] at hcur
  obtain ⟨hcNz, hm'⟩ := sep_pure_l.mp hcur
  exact ⟨hcNz, by fperm hm'⟩

/-- Repack after detaching the leaf (`parent->child := 0#64`), yielding `CbbChildChainMem walked`.
-/
public theorem cbb_leaf_detach {cbbPtr basePtr : BitVec 64} {kind : CbbKind}
    {walked : List BsslCbbChildLink} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 (cbbWalkParentPtr cbbPtr walked) 0#64 ⋆
      CbbPopCtx cbbPtr basePtr kind walked ⋆ F) m) :
    (CbbHeadMem cbbPtr (cbbChainNext walked) kind ⋆ CbbChildChainMem basePtr walked ⋆ F) m := by
  have h1 : ((cell64 (cbbWalkParentPtr cbbPtr walked) 0#64 ⋆
      CbbPopCtx cbbPtr basePtr kind walked) ⋆ F) m := by fperm hm
  rw [CbbPopCtx_eq cbbPtr basePtr kind walked 0#64, cbbSegHead_zero, CbbChainSeg_zero] at h1
  fperm h1

/-- Repack unchanged `walked ++ [curL]` (for the `cbb_on_error` path in `bssl_cbb_flush`). -/
public theorem cbb_leaf_restore {cbbPtr basePtr : BitVec 64} {kind : CbbKind}
    {walked : List BsslCbbChildLink} {curL : BsslCbbChildLink}
    {F : Mem 64 → Prop} {m : Mem 64} (hcNz : curL.ptr ≠ 0#64)
    (hm : (cell64 (cbbWalkParentPtr cbbPtr walked) curL.ptr ⋆
      bsslCbbChildSlotRaw curL.ptr 0#64 curL.isChild (curL.effBase basePtr)
        curL.offset curL.pendLen curL.asn1 ⋆
      CbbPopCtx cbbPtr basePtr kind walked ⋆ F) m) :
    (CbbHeadMem cbbPtr (cbbChainNext (walked ++ [curL])) kind ⋆
      CbbChildChainMem basePtr (walked ++ [curL]) ⋆ F) m := by
  have h1 : ((cell64 (cbbWalkParentPtr cbbPtr walked) curL.ptr ⋆
      CbbPopCtx cbbPtr basePtr kind walked) ⋆
      (bsslCbbChildSlotRaw curL.ptr 0#64 curL.isChild (curL.effBase basePtr)
        curL.offset curL.pendLen curL.asn1 ⋆ F)) m := by fperm hm
  rw [CbbPopCtx_eq cbbPtr basePtr kind walked curL.ptr] at h1
  have hcur : (CbbChainSeg basePtr [curL] 0#64 ⋆
      (CbbHeadMem cbbPtr (cbbSegHead walked curL.ptr) kind ⋆
        CbbChainSeg basePtr walked curL.ptr ⋆ F)) m :=
    sep_pure_l.mpr ⟨hcNz, by fperm h1⟩
  have hseg : ((CbbChainSeg basePtr walked curL.ptr ⋆ CbbChainSeg basePtr [curL] 0#64) ⋆
      (CbbHeadMem cbbPtr (cbbSegHead walked curL.ptr) kind ⋆ F)) m := by fperm hcur
  have happ := CbbChainSeg_append basePtr walked [curL] 0#64
  simp only [cbbSegHead] at happ
  rw [← happ, CbbChainSeg_zero] at hseg
  rw [cbbChainNext_append_singleton]; fperm hseg

public theorem bsslCbbFlushRevPure_append (basePtr baseLen baseCap : BitVec 64) :
    ∀ (xs ys : List BsslCbbChildLink) (bufBs : List UInt8),
      bsslCbbFlushRevPure bufBs basePtr baseLen baseCap (xs ++ ys) =
        (bsslCbbFlushRevPure bufBs basePtr baseLen baseCap xs).bind fun b =>
          bsslCbbFlushRevPure b basePtr baseLen baseCap ys
  | [], _, _ => rfl
  | c :: xs, ys, bufBs => by
    simp only [List.cons_append, bsslCbbFlushRevPure]
    cases bsslCbbFlushOnePure bufBs basePtr baseLen baseCap c with
    | none => rfl
    | some b' => exact bsslCbbFlushRevPure_append basePtr baseLen baseCap xs ys b'

public theorem bsslCbbFlushOnePure_length {bufBs bufBs' : List UInt8}
    {basePtr baseLen baseCap : BitVec 64} {c : BsslCbbChildLink}
    (hlen : bufBs.length = baseCap.toNat)
    (hf : bsslCbbFlushOnePure bufBs basePtr baseLen baseCap c = some bufBs') :
    bufBs'.length = baseCap.toNat := by
  unfold bsslCbbFlushOnePure at hf; dsimp only at hf
  split at hf
  · split at hf
    · rename_i hc2; split at hf
      · cases hf
        rw [List.length_append, List.length_append, List.length_take_of_le (by omega),
          encodeBE_length, List.length_drop]; omega
      · cases hf
    · cases hf
  · cases hf

public theorem bsslCbbFlushRevPure_length {basePtr baseLen baseCap : BitVec 64} :
    ∀ {xs : List BsslCbbChildLink} {bufBs bufBs' : List UInt8},
      bufBs.length = baseCap.toNat →
      bsslCbbFlushRevPure bufBs basePtr baseLen baseCap xs = some bufBs' →
      bufBs'.length = baseCap.toNat
  | [], _, _, hlen, hf => by cases hf; exact hlen
  | c :: xs, bufBs, bufBs', hlen, hf => by
    simp only [bsslCbbFlushRevPure] at hf
    cases h1 : bsslCbbFlushOnePure bufBs basePtr baseLen baseCap c with
    | none => rw [h1] at hf; cases hf
    | some b1 =>
      rw [h1] at hf
      exact bsslCbbFlushRevPure_length (bsslCbbFlushOnePure_length hlen h1) hf

/-! ## 4. `bsslCbbFlushSpec` Monotonicity, Framing, & `nullReserved` -/

/-- Strong monotonicity of `bsslCbbFlushSpec`: on `r = 1#32`, exposes post-flush `cbbPtr ≠ 0`,
`basePtr ≠ 0`, `base.error = 0#1`, and head/base ownership in `m'`. -/
public theorem bsslCbbFlushSpec_mono_strong {cbbPtr : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : bsslCbbFlushSpec (cbbPtr, ()) m Q1 X1)
    (h0 : ∀ m', Q1 (0#32, ()) m' → Q2 (0#32, ()) m')
    (h1 : ∀ m', cbbPtr ≠ 0#64 →
      (∃ (kind : CbbKind) (base : cbb_buffer_st) (R : Mem 64 → Prop),
        kind.basePtr cbbPtr ≠ 0#64 ∧ base.error = 0#1 ∧
        (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq (base.At (kind.basePtr cbbPtr)) ⋆ R) m') →
      Q1 (1#32, ()) m' → Q2 (1#32, ()) m') :
    bsslCbbFlushSpec (cbbPtr, ()) m Q2 X2 := by
  dsimp only [bsslCbbFlushSpec] at h ⊢
  by_cases hcZ : cbbPtr = 0#64
  · rw [ite_eq_left hcZ] at h ⊢; exact h0 m h
  · rw [ite_eq_right hcZ] at h ⊢
    rcases h with ⟨kind, children, R, hbody⟩
    refine ⟨kind, children, R, ?_⟩
    by_cases hbZ : kind.basePtr cbbPtr = 0#64
    · rw [ite_eq_left hbZ] at hbody ⊢; exact ⟨hbody.1, h0 m hbody.2⟩
    · rw [ite_eq_right hbZ] at hbody ⊢
      rcases hbody with ⟨base, hbody⟩
      refine ⟨base, ?_⟩
      by_cases herr : base.error ≠ 0#1
      · rw [ite_eq_left herr] at hbody ⊢; exact ⟨hbody.1, h0 m hbody.2⟩
      · have herr0 : base.error = 0#1 := by
          cases hb : base.error == 0#1
          · exfalso; exact herr (by intro h0; simp [h0] at hb)
          · exact eq_of_beq hb
        rw [ite_eq_right herr] at hbody ⊢
        cases children with
        | nil =>
          exact ⟨hbody.1, h1 m hcZ ⟨kind, base, R, hbZ, herr0, hbody.1⟩ hbody.2⟩
        | cons c rest =>
          rcases hbody with ⟨bufBs, hbufL, hm, hmatch⟩
          refine ⟨bufBs, hbufL, hm, ?_⟩
          cases hfl : bsslCbbFlushChainPure bufBs (kind.basePtr cbbPtr) base.len base.cap
              (c :: rest) with
          | none =>
            rw [hfl] at hmatch; intro bufBs' m' hL' hm'
            exact h0 m' (hmatch bufBs' m' hL' hm')
          | some bufBs' =>
            rw [hfl] at hmatch; intro m' hm'
            exact h1 m' hcZ ⟨kind, base,
              CbbChildChainDetached (c :: rest) ⋆ Eq (bufBs'.At base.buf) ⋆ R,
              hbZ, herr0, by fperm hm'⟩ (hmatch m' hm')

/-- Frame `bsslCbbFlushSpec` with an arbitrary disjoint heap predicate `F`. -/
public theorem bsslCbbFlushSpec_frame {cbbPtr : BitVec 64} {m m_all : Mem 64}
    {F : Mem 64 → Prop} {Q1 : Post [i32]} {X1 X2 : XPost}
    (h : bsslCbbFlushSpec (cbbPtr, ()) m Q1 X1) (hmAll : (Eq m ⋆ F) m_all) :
    bsslCbbFlushSpec (cbbPtr, ()) m_all
      (fun r m1_all => ∃ m1, (Eq m1 ⋆ F) m1_all ∧ Q1 r m1) X2 := by
  dsimp only [bsslCbbFlushSpec] at h ⊢
  by_cases hcZ : cbbPtr = 0#64
  · rw [ite_eq_left hcZ] at h ⊢; exact ⟨m, hmAll, h⟩
  · rw [ite_eq_right hcZ] at h ⊢
    rcases h with ⟨kind, children, R, hbody⟩
    refine ⟨kind, children, R ⋆ F, ?_⟩
    by_cases hbZ : kind.basePtr cbbPtr = 0#64
    · rw [ite_eq_left hbZ] at hbody ⊢
      have hm1 := sep_mono (fun _ h => h ▸ hbody.1) hmAll
      exact ⟨by fperm hm1, ⟨m, hmAll, hbody.2⟩⟩
    · rw [ite_eq_right hbZ] at hbody ⊢
      rcases hbody with ⟨base, hbody⟩; refine ⟨base, ?_⟩
      by_cases herr : base.error ≠ 0#1
      · rw [ite_eq_left herr] at hbody ⊢
        have hm1 := sep_mono (fun _ h => h ▸ hbody.1) hmAll
        exact ⟨by fperm hm1, ⟨m, hmAll, hbody.2⟩⟩
      · rw [ite_eq_right herr] at hbody ⊢
        cases children with
        | nil =>
          have hm1 := sep_mono (fun _ h => h ▸ hbody.1) hmAll
          exact ⟨by fperm hm1, ⟨m, hmAll, hbody.2⟩⟩
        | cons c rest =>
          rcases hbody with ⟨bufBs, hbufL, hm, hmatch⟩
          have hm1 := sep_mono (fun _ h => h ▸ hm) hmAll
          refine ⟨bufBs, hbufL, by fperm hm1, ?_⟩
          cases hfl : bsslCbbFlushChainPure bufBs (kind.basePtr cbbPtr) base.len base.cap
              (c :: rest) with
          | none =>
            rw [hfl] at hmatch; intro bufBs' m_out hL' hmOut
            have hsp : ((CbbHeadMem cbbPtr 0#64 kind ⋆ CbbChildChainFailMem (kind.basePtr cbbPtr)
                (c :: rest) ⋆ Eq ((base.set_error 1#1).At (kind.basePtr cbbPtr)) ⋆
                Eq (bufBs'.At base.buf) ⋆ R) ⋆ F) m_out := by fperm hmOut
            obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hsp
            exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, h2⟩, hmatch bufBs' m1 hL' h1⟩
          | some bufBs' =>
            rw [hfl] at hmatch; intro m_out hmOut
            have hsp : ((CbbHeadMem cbbPtr 0#64 kind ⋆ CbbChildChainDetached (c :: rest) ⋆
                Eq (base.At (kind.basePtr cbbPtr)) ⋆ Eq (bufBs'.At base.buf) ⋆ R) ⋆ F) m_out := by
              fperm hmOut
            obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hsp
            exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, h2⟩, hmatch m1 h1⟩

/-- Step `if (!bssl_cbb_flush(cbb)) return 0; k` directly from `bsslCbbFlushThen`. -/
public theorem wpRoInd_cbb_flush_then {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hFlush : Γ.Has "bssl_cbb_flush" bsslCbbFlushSpec)
    {cbbPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    {k : Expr Val Cont [i32]} {cont : Mem 64 → Prop}
    (hpre : bsslCbbFlushThen cbbPtr m Q cont)
    (hk : ∀ m1, cbbPtr ≠ 0#64 →
      (∃ (kind : CbbKind) (base : cbb_buffer_st) (R : Mem 64 → Prop),
        kind.basePtr cbbPtr ≠ 0#64 ∧ base.error = 0#1 ∧
        (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq (base.At (kind.basePtr cbbPtr)) ⋆ R) m1) →
      cont m1 → wpRoInd ro Γ Ψ Q X k m1) :
    wpRoInd ro Γ Ψ Q X
      (Expr.call "bssl_cbb_flush" (as := [i64]) (bs := [i32]) (Arg.var cbbPtr, ()) fun p =>
        Expr.let_ (op2 (.ne i32) (Arg.var p.fst) (Arg.imm 0#32)) fun p1 =>
        Expr.jnz (Arg.var p1.fst) k (Expr.ret (Arg.imm 0#32, ()))) m := by
  refine FC.Head.head_wpRoInd_call rfl (hFlush _ m _ X ?_)
  dsimp only [vals, Arg.val]
  refine bsslCbbFlushSpec_mono_strong hpre ?_ ?_
  · intro m' hq; simp only [↓reduceIte] at hq
    sym => fsteps
  · intro m' hcNz hwit hcont
    simp only [show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte] at hcont
    sym => fsteps; ftactic => exact hk m' hcNz hwit hcont

/-- Two `CbbHeadMem` + `cbb_buffer_st` witnesses on the same heap `m` agree on `base.error`. -/
public theorem cbb_base_error_eq_of_mem {cbbPtr : BitVec 64} {kind1 kind2 : CbbKind}
    {base1 base2 : cbb_buffer_st} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (CbbHeadMem cbbPtr 0#64 kind1 ⋆ Eq (base1.At (kind1.basePtr cbbPtr)) ⋆ R1) m)
    (h2 : (CbbHeadMem cbbPtr 0#64 kind2 ⋆ Eq (base2.At (kind2.basePtr cbbPtr)) ⋆ R2) m) :
    base1.error = base2.error := by
  have hbp : kind1.basePtr cbbPtr = kind2.basePtr cbbPtr := by
    cases kind1 with
    | root =>
      cases kind2 with
      | root => rfl
      | child st2 =>
        have hl1 : loadVal m i8 (cbbPtr + 8#64) = some 0#8 := by
          unfold CbbHeadMem bsslCbbRootHdr at h1
          exact loadVal_cell (by decide) (by fperm h1 : (cell (t := i8) (cbbPtr + 8#64) 0#8 ⋆ _) m)
        have hl2 : loadVal m i8 (cbbPtr + 8#64) = some 1#8 := by
          unfold CbbHeadMem at h2
          exact loadVal_cell (by decide) (by fperm h2 : (cell (t := i8) (cbbPtr + 8#64) 1#8 ⋆ _) m)
        rw [hl1] at hl2; cases hl2
    | child st1 =>
      cases kind2 with
      | root =>
        have hl1 : loadVal m i8 (cbbPtr + 8#64) = some 1#8 := by
          unfold CbbHeadMem at h1
          exact loadVal_cell (by decide) (by fperm h1 : (cell (t := i8) (cbbPtr + 8#64) 1#8 ⋆ _) m)
        have hl2 : loadVal m i8 (cbbPtr + 8#64) = some 0#8 := by
          unfold CbbHeadMem bsslCbbRootHdr at h2
          exact loadVal_cell (by decide) (by fperm h2 : (cell (t := i8) (cbbPtr + 8#64) 0#8 ⋆ _) m)
        rw [hl1] at hl2; cases hl2
      | child st2 =>
        have hl1 : loadVal (roLoadMem RoState.empty.mem m) i64 (cbbPtr + 16#64) =
            some st1.base := by
          unfold CbbHeadMem at h1
          have h1' : (Eq (st1.At (cbbPtr + 16#64)) ⋆
              (cell64 cbbPtr 0#64 ⋆ cell (t := i8) (cbbPtr + 8#64) 1#8 ⋆ region (cbbPtr + 9#64) 7 ⋆
                region (cbbPtr + 40#64) 8 ⋆ Eq (base1.At st1.base) ⋆ R1)) m := by fperm h1
          have hld := loadVal_bits_mem_off RoState.empty (cbbPtr + 16#64) st1.toBytes 24 0 64
            st1.base _ m (cbb_child_st.toBytes_length st1) (by decide) (by decide)
            (cbb_child_st.slice_base st1) h1'
          simpa using hld
        have hl2 : loadVal (roLoadMem RoState.empty.mem m) i64 (cbbPtr + 16#64) =
            some st2.base := by
          unfold CbbHeadMem at h2
          have h2' : (Eq (st2.At (cbbPtr + 16#64)) ⋆
              (cell64 cbbPtr 0#64 ⋆ cell (t := i8) (cbbPtr + 8#64) 1#8 ⋆ region (cbbPtr + 9#64) 7 ⋆
                region (cbbPtr + 40#64) 8 ⋆ Eq (base2.At st2.base) ⋆ R2)) m := by fperm h2
          have hld := loadVal_bits_mem_off RoState.empty (cbbPtr + 16#64) st2.toBytes 24 0 64
            st2.base _ m (cbb_child_st.toBytes_length st2) (by decide) (by decide)
            (cbb_child_st.slice_base st2) h2'
          simpa using hld
        rw [hl1] at hl2; exact Option.some.inj hl2
  rw [← hbp] at h2
  have hl1 : loadVal (roLoadMem RoState.empty.mem m) i32 (kind1.basePtr cbbPtr + 24#64) =
      some base1._bf_24 := by
    have h1' : (Eq (base1.At (kind1.basePtr cbbPtr)) ⋆
        (CbbHeadMem cbbPtr 0#64 kind1 ⋆ R1)) m := by fperm h1
    have hld := loadVal_bits_mem_off RoState.empty (kind1.basePtr cbbPtr) base1.toBytes 32 24 32
      base1._bf_24 _ m (cbb_buffer_st.toBytes_length base1) (by decide) (by decide)
      (cbb_buffer_st.slice__bf_24 base1) h1'
    simpa [bv64_ofInt_eq_ofNat (by decide : 24 < 2 ^ 64)] using hld
  have hl2 : loadVal (roLoadMem RoState.empty.mem m) i32 (kind1.basePtr cbbPtr + 24#64) =
      some base2._bf_24 := by
    have h2' : (Eq (base2.At (kind1.basePtr cbbPtr)) ⋆
        (CbbHeadMem cbbPtr 0#64 kind2 ⋆ R2)) m := by fperm h2
    have hld := loadVal_bits_mem_off RoState.empty (kind1.basePtr cbbPtr) base2.toBytes 32 24 32
      base2._bf_24 _ m (cbb_buffer_st.toBytes_length base2) (by decide) (by decide)
      (cbb_buffer_st.slice__bf_24 base2) h2'
    simpa [bv64_ofInt_eq_ofNat (by decide : 24 < 2 ^ 64)] using hld
  rw [hl1] at hl2
  have hbf : base1._bf_24 = base2._bf_24 := Option.some.inj hl2
  simp only [cbb_buffer_st.error, hbf]

/-- Pure `nullReserved ro m1` guarantees any non-empty disjoint stack allocation `p` is non-null. -/
public theorem stackalloc_ne_null_of_nullReserved {ro : RoState} {p : BitVec 64}
    {bs : List UInt8} {m1 m1_all : Mem 64}
    (hnull : nullReserved ro m1) (hpos : 0 < bs.length)
    (hroDisj : (bs.At p).inter ro.mem = ∅) (hm : (Eq m1 ⋆ Eq (bs.At p)) m1_all) :
    p ≠ 0#64 := by
  intro hp; subst hp
  obtain ⟨_, _, _, hd, rfl, rfl⟩ := sep_iff.mp hm
  have h0in : (0#64 : BitVec 64) ∈ bs.At 0#64 := (mem_At_iff bs 0#64 0#64).mpr ⟨0, hpos, by simp⟩
  rcases hnull with hm0 | hro0
  · have hinter := eq_empty_iff_forall_not_mem.mp hd 0#64
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hinter
    exact hinter ⟨hm0, h0in⟩
  · have hinter := eq_empty_iff_forall_not_mem.mp hroDisj 0#64
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hinter
    exact hinter ⟨h0in, hro0⟩

/-- Equal-length byte arrays at the same base address preserve disjointness from `ro.mem`. -/
public theorem cbb_bytesAt_inter_ro_eq_empty {ro : RoState} {p : BitVec 64} {bs1 bs2 : List UInt8}
    (hdisj : (bs1.At p).inter ro.mem = ∅) (hlen : bs2.length = bs1.length) :
    (bs2.At p).inter ro.mem = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro a ha
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at ha
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs2 p a).mp ha.1
  have hmem1 : p + BitVec.ofNat 64 i ∈ bs1.At p :=
    (mem_At_iff bs1 p _).mpr ⟨i, hlen ▸ hi, rfl⟩
  have hnot := eq_empty_iff_forall_not_mem.mp hdisj (p + BitVec.ofNat 64 i)
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hnot
  exact hnot ⟨hmem1, ha.2⟩

/-- Shared `bssl_cbb_add_bytes(cbb, p, dataBs.length)` stack-call adapter for `add_u{8,16,24}`,
requiring pure `nullReserved ro m1` only on the success branch (zero `region 0#64 1`). -/
public theorem cbb_add_fixed_bytes_stack {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hAdd : Γ.Has "bssl_cbb_add_bytes" (bsslCbbAddBytesSpec ro))
    {cbbPtr p : BitVec 64} {dataBs : List UInt8} {m m_all : Mem 64}
    {Q : Post [i32]} {X : XPost} {done : Cont [i32]}
    (hpos : 0 < dataBs.length) (hdataL : dataBs.length < 2 ^ 64)
    (hroDisj : (dataBs.At p).inter ro.mem = ∅)
    (hmAll : (Eq m ⋆ Eq (dataBs.At p)) m_all)
    (hdone : ∀ res m_out, (∃ m', (Eq m' ⋆ region p dataBs.length) m_out ∧ Q res m') →
      done res m_out)
    (hpre : bsslCbbAddFixedBytes ro True dataBs cbbPtr m Q) :
    wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p dataBs.length) m_out ∧ Q r m')
      (fun g cs xs => X g cs xs ⋆ region p dataBs.length)
      (Expr.call "bssl_cbb_add_bytes" (as := [i64, i64, i64]) (bs := [i32])
        (Arg.var cbbPtr, Arg.var p, Arg.imm (BitVec.ofNat 64 dataBs.length), ())
        fun r => Expr.jump done (Arg.var r.1, ())) m_all := by
  have hlenEq : (BitVec.ofNat 64 dataBs.length).toNat = dataBs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdataL]
  have hlenNe0 : BitVec.ofNat 64 dataBs.length ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; simp only [hlenEq, BitVec.toNat_ofNat] at this; omega
  have hpop : ∀ (P : Mem 64 → Prop) m_out, (P ⋆ Eq (dataBs.At p)) m_out →
      ∃ m', (Eq m' ⋆ region p dataBs.length) m_out ∧ P m' := by
    intro P m_out hm; obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, h2 ▸ ⟨dataBs, rfl, rfl⟩⟩, h1⟩
  refine FC.Head.head_wpRoInd_call rfl (hAdd _ m_all _ _ ?_)
  dsimp only [bsslCbbAddBytesSpec, bsslCbbFlushThen, vals, Arg.val]
  unfold bsslCbbAddFixedBytes bsslCbbFlushThen at hpre
  have hfr := bsslCbbFlushSpec_frame (F := Eq (dataBs.At p)) (X2 := fun _ _ _ _ => False) hpre hmAll
  refine bsslCbbFlushSpec_mono_strong hfr ?_ ?_
  · intro m_out ⟨m1, hm1, hq0⟩
    simp only [↓reduceIte] at hq0 ⊢
    obtain ⟨m', hm', hEq⟩ := hpop (Eq m1) m_out hm1
    exact hdone (0#32, ()) m_out ⟨m', hm', hEq ▸ hq0⟩
  · intro m1_all _ _ ⟨m1, hm1, hcont⟩
    simp only [show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte] at hcont ⊢
    rcases hcont with ⟨kind, base, hbaseNz, hbody⟩
    refine ⟨kind, base, hbaseNz, ?_⟩
    by_cases hok : base.buf ≠ 0#64 ∧ base.len.toNat + dataBs.length ≤ base.cap.toNat
    · rw [ite_eq_left ⟨trivial, hok⟩] at hbody
      rcases hbody with ⟨hnull, bufBs, R, hbufL, hm1B, hQ1⟩
      have hpNz := stackalloc_ne_null_of_nullReserved hnull hpos hroDisj hm1
      have hnotErr : ¬ ((0 < (BitVec.ofNat 64 dataBs.length).toNat ∧
          (p = 0#64 ∨ base.buf = 0#64)) ∨
          ¬ (base.len.toNat + (BitVec.ofNat 64 dataBs.length).toNat ≤ base.cap.toNat)) := by
        rw [hlenEq]; rintro (⟨_, hp | hb⟩ | hfit)
        · exact hpNz hp
        · exact hok.1 hb
        · exact hfit hok.2
      rw [ite_eq_right hnotErr, ite_eq_right hlenNe0]
      refine ⟨bufBs, dataBs, Eq (dataBs.At p) ⋆ R, hbufL, hlenEq.symm, ?_,
        Or.inl (fun _ hmr => ⟨R, hmr⟩), ?_⟩
      · have h1 := sep_mono (fun _ h => h ▸ hm1B) hm1; fperm h1
      · intro m2_all hm2_all
        simp only [hlenEq] at hm2_all
        obtain ⟨m2, hm2, hP⟩ := hpop _ m2_all (by fperm hm2_all)
        exact hdone (1#32, ()) m2_all ⟨m2, hm2, hQ1 m2 (by fperm hP)⟩
    · rw [ite_eq_right (fun h : True ∧ _ => hok h.2)] at hbody
      rcases hbody with ⟨R, hm1B, hQ0⟩
      have herr : (0 < (BitVec.ofNat 64 dataBs.length).toNat ∧ (p = 0#64 ∨ base.buf = 0#64)) ∨
          ¬ (base.len.toNat + (BitVec.ofNat 64 dataBs.length).toNat ≤ base.cap.toNat) := by
        rw [hlenEq]
        by_cases hb : base.buf = 0#64
        · exact Or.inl ⟨hpos, Or.inr hb⟩
        · exact Or.inr (fun hle => hok ⟨hb, hle⟩)
      rw [ite_eq_left herr]
      refine ⟨Eq (dataBs.At p) ⋆ R, ?_, ?_⟩
      · have h1 := sep_mono (fun _ h => h ▸ hm1B) hm1; fperm h1
      · intro m2_all hm2_all
        obtain ⟨m2, hm2, hP⟩ := hpop _ m2_all (by fperm hm2_all)
        exact hdone (0#32, ()) m2_all ⟨m2, hm2, hQ0 m2 (by fperm hP)⟩

#assert_std3 encodeBE_length
#assert_std3 encodeBE_cons_step
#assert_std3 sep_eq_target_r
#assert_std3 sep_eq_target1
#assert_std3 buf_split_3
#assert_std3 buf_merge_3
#assert_std3 cbb_add_bv_ok
#assert_std3 cbb_add_bv_err
#assert_std3 bv64_dec_pos
#assert_std3 cbb_error_zero_iff
#assert_std3 bv32_set_bit1_one
#assert_std3 zero48_to_root
#assert_std3 zero48_to_child_init
#assert_std3 cbbChild_slice16_eq
#assert_std3 cbbChild_word16_toNat
#assert_std3 cbbChild_asn1_bit
#assert_std3 cbbChild_asn1_zero_iff
#assert_std3 cbbChild_clear_asn1
#assert_std3 CbbHeadMem_eq
#assert_std3 CbbChainSeg_zero
#assert_std3 CbbChainSeg_append
#assert_std3 cbbChainNext_append_singleton
#assert_std3 CbbPopCtx_eq
#assert_std3 CbbChildChainDetached_to_fail
#assert_std3 CbbChildChainMem_detached_to_fail
#assert_std3 cbbSegHead_zero
#assert_std3 cbb_walk_to_leaf_load
#assert_std3 cbb_leaf_focus
#assert_std3 cbb_leaf_detach
#assert_std3 cbb_leaf_restore
#assert_std3 bsslCbbFlushRevPure_append
#assert_std3 bsslCbbFlushOnePure_length
#assert_std3 bsslCbbFlushRevPure_length
#assert_std3 bsslCbbFlushSpec_mono_strong
#assert_std3 bsslCbbFlushSpec_frame
#assert_std3 wpRoInd_cbb_flush_then
#assert_std3 cbb_base_error_eq_of_mem
#assert_std3 stackalloc_ne_null_of_nullReserved
#assert_std3 cbb_bytesAt_inter_ro_eq_empty
#assert_std3 cbb_add_fixed_bytes_stack

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb
