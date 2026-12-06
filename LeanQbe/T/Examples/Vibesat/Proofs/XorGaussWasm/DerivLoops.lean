/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd32
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_clear_marks
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.BytesUnaligned

/-!
# Derivation Loop Helpers (`Vibesat.Proofs.XorGaussWasm.DerivLoops`)

Pure BitVec/bytes helpers, `SearchPrepMem` mark/values adapters, congruence lemmas for
`DerivStepSound`/`XorRowPoolInv`, and WP lemmas for the inner mark-toggling and
mark-zero-checking loops of `vg_check_deriv_steps`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
open Kraken.Bedrock2.Test

/-! ## 1. Pure BitVec, Bytes, & Decoder Helpers -/

public theorem bv64_align_up_pow2 {n k : Nat} (_hk : 1 ≤ k)
    (_hfit : n + (2 ^ k - 1) < 2 ^ 64) :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 (2 ^ k - 1)) &&&
        ~~~BitVec.ofNat 64 (2 ^ k - 1) =
      BitVec.ofNat 64 ((n + (2 ^ k - 1)) / 2 ^ k * 2 ^ k) := by
  have hm : BitVec.ofNat 64 n + BitVec.ofNat 64 (2 ^ k - 1) =
      BitVec.ofNat 64 (n + (2 ^ k - 1)) := by
    rw [← BitVec.ofNat_add]
  rw [hm]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi,
    decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
  rw [show ((n + (2 ^ k - 1)) / 2 ^ k * 2 ^ k) = ((n + (2 ^ k - 1)) / 2 ^ k) <<< k by
    rw [Nat.shiftLeft_eq], Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · simp [hik, show ¬ k ≤ i by omega]
  · have hle : k ≤ i := by omega
    simp only [hik, decide_false, hle, decide_true, Bool.true_and]
    rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hle]
    simp

public theorem bv64_sub_shr2_eq {memBase memBytes : BitVec 64} {off : Nat}
    (hoff : off ≤ memBytes.toNat) :
    ((memBase + memBytes) - (memBase + BitVec.ofNat 64 off)) >>>
        ((2#32).signExtend 64) =
      BitVec.ofNat 64 ((memBytes.toNat - off) / 4) := by
  have hsub : (memBase + memBytes) - (memBase + BitVec.ofNat 64 off) =
      BitVec.ofNat 64 (memBytes.toNat - off) := by
    rw [← BitVec.sub_sub, BitVec.add_comm memBase memBytes, BitVec.add_sub_cancel]
    apply BitVec.eq_of_toNat_eq
    have hle : BitVec.ofNat 64 off ≤ memBytes := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := memBytes.isLt; omega)]
      exact hoff
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := memBytes.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsub, show ((2#32 : BitVec 32).signExtend 64) = 2#64 from rfl]
  apply BitVec.eq_of_toNat_eq
  have := memBytes.isLt
  simp [Nat.shiftRight_eq_div_pow]
  omega

private theorem list_set_eq_splice {α : Type _} (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) :
    xs.set i v = xs.take i ++ [v] ++ xs.drop (i + 1) := by
  have hl : (xs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  apply List.ext_getElem
  · simp [hl]; omega
  · intro j hj1 hj2
    by_cases hji : j < i
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by simp [hl]; omega),
        List.getElem_append_left (by omega), List.getElem_take]
    · by_cases hje : j = i
      · subst hje
        rw [List.getElem_set_self, List.getElem_append_left (by simp [hl]),
          List.getElem_append_right (by omega)]
        simp [hl]
      · have hle1 : (xs.take i ++ [v]).length ≤ j := by simp [hl]; omega
        rw [List.getElem_set_ne (by omega), List.getElem_append_right hle1, List.getElem_drop]
        congr 1; simp [hl]; omega

public theorem rdU32At_congr {w1 w2 : List UInt8} {off : Nat}
    (h : ∀ k < 4, w1[off + k]? = w2[off + k]?) :
    rdU32At w1 off = rdU32At w2 off := by
  have h0 := h 0 (by decide); simp only [Nat.add_zero] at h0
  unfold rdU32At rdU8
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

public theorem rdU16At_congr {w1 w2 : List UInt8} {off : Nat}
    (h : ∀ k < 2, w1[off + k]? = w2[off + k]?) :
    rdU16At w1 off = rdU16At w2 off := by
  have h0 := h 0 (by decide); simp only [Nat.add_zero] at h0
  unfold rdU16At rdU8
  rw [h0, h 1 (by decide)]

public theorem bv64_ofNat_toNat_id (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

private theorem rdU32At_four_eq_ofInt (b0 b1 b2 b3 : UInt8) :
    rdU32At [b0, b1, b2, b3] 0 = BitVec.ofInt 32 (Int.ofBytes [b0, b1, b2, b3]) := by
  apply BitVec.eq_of_toNat_eq
  unfold rdU32At rdU8
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have hof : Int.ofBytes [b0, b1, b2, b3] =
      ((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat : Nat) : Int) := by
    simp [Int.ofBytes]; omega
  rw [hof]
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  omega

private theorem u32_cell_eq_bytes (a : BitVec 64) (bs : List UInt8) (off : Nat)
    (hoff : off + 4 ≤ bs.length) :
    cell (t := i32) a (rdU32At bs off) = bytes a ((bs.drop off).take 4) := by
  have htk : (bs.drop off).take 4 =
      [bs[off]'(by omega), bs[off + 1]'(by omega),
       bs[off + 2]'(by omega), bs[off + 3]'(by omega)] := by
    have hd0 : bs.drop off = bs[off]'(by omega) :: bs.drop (off + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have hd1 : bs.drop (off + 1) = bs[off + 1]'(by omega) :: bs.drop (off + 2) :=
      List.drop_eq_getElem_cons (by omega)
    have hd2 : bs.drop (off + 2) = bs[off + 2]'(by omega) :: bs.drop (off + 3) :=
      List.drop_eq_getElem_cons (by omega)
    have hd3 : bs.drop (off + 3) = bs[off + 3]'(by omega) :: bs.drop (off + 4) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hd0, hd1, hd2, hd3]; rfl
  have hrd : rdU32At bs off = rdU32At
      [bs[off]'(by omega), bs[off + 1]'(by omega),
       bs[off + 2]'(by omega), bs[off + 3]'(by omega)] 0 := by
    unfold rdU32At rdU8
    simp [(by omega : off < bs.length), (by omega : off + 1 < bs.length),
      (by omega : off + 2 < bs.length), (by omega : off + 3 < bs.length)]
  rw [htk, hrd, rdU32At_four_eq_ofInt, cell_i32_eq_bytes,
    toBytes_ofInt_ofBytes 32 4 rfl (by simp)]

private def u32Slice (wmem : List UInt8) (off : Nat) : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 => rdU32At wmem off :: u32Slice wmem (off + 4) n

private theorem u32Slice_length (wmem : List UInt8) (off n : Nat) :
    (u32Slice wmem off n).length = n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih => simp [u32Slice, ih]

private theorem u32Slice_getElem? (wmem : List UInt8) (off n j : Nat) (hj : j < n) :
    (u32Slice wmem off n)[j]? = some (rdU32At wmem (off + 4 * j)) := by
  induction n generalizing off j with
  | zero => cases hj
  | succ n ih =>
    cases j with
    | zero => simp [u32Slice]
    | succ j =>
      rw [u32Slice, List.getElem?_cons_succ, ih (off + 4) j (by omega),
        show off + 4 * (j + 1) = (off + 4) + 4 * j by omega]

private theorem bytes_eq_array_i32_slice (a : BitVec 64) (wmem : List UInt8)
    (off cnt : Nat) (hoff : off + 4 * cnt ≤ wmem.length) (hlen : wmem.length ≤ 2 ^ 64) :
    bytes a ((wmem.drop off).take (4 * cnt)) = array (t := i32) a (u32Slice wmem off cnt) := by
  induction cnt generalizing a off with
  | zero =>
    rw [Nat.mul_zero, List.take_zero, u32Slice, array_nil]
    exact (eq_nil_At a).symm
  | succ n ih =>
    have h4 : 4 + 4 * n = 4 * (n + 1) := by omega
    have hsp : ((wmem.drop off).take (4 * (n + 1))) =
        ((wmem.drop off).take 4) ++ ((wmem.drop (off + 4)).take (4 * n)) := by
      have hd : wmem.drop (off + 4) = (wmem.drop off).drop 4 := by
        rw [List.drop_drop]
      rw [hd, ← h4, List.take_add]
    have hl1 : ((wmem.drop off).take 4).length = 4 :=
      List.length_take_of_le (by simp [List.length_drop]; omega)
    have hl2 : ((wmem.drop (off + 4)).take (4 * n)).length = 4 * n :=
      List.length_take_of_le (by simp [List.length_drop]; omega)
    have hcat : bytes a (((wmem.drop off).take 4) ++ ((wmem.drop (off + 4)).take (4 * n))) =
        bytes a ((wmem.drop off).take 4) ⋆
          bytes (a + BitVec.ofNat 64 4) ((wmem.drop (off + 4)).take (4 * n)) := by
      change Eq ((((wmem.drop off).take 4) ++ ((wmem.drop (off + 4)).take (4 * n))).At a) = _
      rw [eq_append_At a _ _ (by rw [hl1, hl2]; omega), hl1]
      rfl
    rw [hsp, hcat, ← u32_cell_eq_bytes a wmem off (by omega),
      ih (a + BitVec.ofNat 64 4) (off + 4) (by omega)]
    rfl

public theorem bytes_split3_deriv {base : BitVec 64} {bs : List UInt8} {off len : Nat}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + len ≤ bs.length) :
    bytes base bs =
      (bytes base (bs.take off) ⋆
        bytes (base + BitVec.ofNat 64 off) ((bs.drop off).take len) ⋆
        bytes (base + BitVec.ofNat 64 (off + len)) (bs.drop (off + len))) := by
  have hlen1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hlen2 : ((bs.drop off).take len).length = len :=
    List.length_take_of_le (by simp [List.length_drop]; omega)
  have hsplit : bs = bs.take off ++ (bs.drop off).take len ++ bs.drop (off + len) := by
    have hd : bs.drop (off + len) = (bs.drop off).drop len := by
      rw [List.drop_drop]
    rw [List.append_assoc, hd, List.take_append_drop, List.take_append_drop]
  conv => lhs; rw [hsplit]
  have h12 : (bs.take off ++ (bs.drop off).take len).length + (bs.drop (off + len)).length ≤
      2 ^ 64 := by
    simp [hlen1, hlen2, List.length_drop]; omega
  have h1 : (bs.take off).length + ((bs.drop off).take len).length ≤ 2 ^ 64 := by
    rw [hlen1, hlen2]; omega
  change Eq (((bs.take off ++ (bs.drop off).take len) ++ bs.drop (off + len)).At base) =
    (Eq ((bs.take off).At base) ⋆
      Eq (((bs.drop off).take len).At (base + BitVec.ofNat 64 off)) ⋆
      Eq ((bs.drop (off + len)).At (base + BitVec.ofNat 64 (off + len))))
  rw [eq_append_At base _ _ h12, eq_append_At base _ _ h1, hlen1, List.length_append, hlen1, hlen2]

public theorem bytes_merge3_deriv {base : BitVec 64} {b1 b2 b3 : List UInt8}
    (hlen : b1.length + b2.length + b3.length ≤ 2 ^ 64) :
    (bytes base b1 ⋆
      bytes (base + BitVec.ofNat 64 b1.length) b2 ⋆
      bytes (base + BitVec.ofNat 64 (b1.length + b2.length)) b3) =
      bytes base (b1 ++ b2 ++ b3) := by
  have h12 : (b1 ++ b2).length + b3.length ≤ 2 ^ 64 := by simp; omega
  have h1 : b1.length + b2.length ≤ 2 ^ 64 := by omega
  change _ = Eq (((b1 ++ b2) ++ b3).At base)
  rw [eq_append_At base (b1 ++ b2) b3 h12, eq_append_At base b1 b2 h1, List.length_append]
  funext m; apply propext
  exact ⟨fun h => sep_cast h (by ac_rfl), fun h => sep_cast h (by ac_rfl)⟩

public theorem store_bytes_u32_deriv {base : BitVec 64} {bs : List UInt8} {off : Nat}
    (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : off + 4 ≤ bs.length) (hcap : bs.length ≤ 2 ^ 64)
    (hm : (wasmMemBytes base bs ⋆ R) m) :
    let addr := base + BitVec.ofNat 64 off
    let bsNew : List UInt8 :=
      [UInt8.ofNat (v.toNat % 256), UInt8.ofNat ((v.toNat >>> 8) % 256),
       UInt8.ofNat ((v.toNat >>> 16) % 256), UInt8.ofNat ((v.toNat >>> 24) % 256)]
    let bs' := bs.take off ++ bsNew ++ bs.drop (off + 4)
    storeOk m i32 addr ∧ (wasmMemBytes base bs' ⋆ R) (storeMem m i32 addr v) ∧
      bs'.length = bs.length ∧
      (∀ i, i < off → bs'[i]? = bs[i]?) ∧
      (∀ i, off + 4 ≤ i → i < bs.length → bs'[i]? = bs[i]?) ∧
      rdU32At bs' off = v := by
  intro addr bsNew bs'
  have hbsNew : bsNew =
      [UInt8.ofBitVec (v.setWidth 8), UInt8.ofBitVec ((v >>> 8).setWidth 8),
       UInt8.ofBitVec ((v >>> 16).setWidth 8), UInt8.ofBitVec ((v >>> 24).setWidth 8)] := by
    have hbyte (k : Nat) :
        UInt8.ofNat ((v.toNat >>> k) % 256) = UInt8.ofBitVec ((v >>> k).setWidth 8) := by
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, UInt8.ofNat]
    simp only [bsNew, hbyte 8, hbyte 16, hbyte 24]
    congr 1
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, UInt8.ofNat]
  obtain ⟨hok, hmFinal⟩ := store_bytes_u32 (base := base) (bs := bs) (off := off) v
    hlen hcap (by unfold wasmMemBytes at hm; exact hm)
  rw [← hbsNew] at hmFinal
  have hlen' : bs'.length = bs.length := by
    dsimp only [bs', bsNew]
    simp [List.length_take, List.length_drop]; omega
  refine ⟨hok, by unfold wasmMemBytes; exact hmFinal, hlen', ?_, ?_, ?_⟩
  · intro i hi
    have h1 : i < (bs.take off).length := by rw [List.length_take_of_le (by omega)]; exact hi
    rw [show bs' = bs.take off ++ (bsNew ++ bs.drop (off + 4)) by simp [bs', List.append_assoc]]
    rw [List.getElem?_append_left h1, List.getElem?_take_of_lt hi]
  · intro i hi1 hi2
    have htk : (bs.take off).length = off := List.length_take_of_le (by omega)
    have hge1 : (bs.take off ++ bsNew).length ≤ i := by
      dsimp only [bsNew]; simp [htk]; omega
    rw [show bs' = (bs.take off ++ bsNew) ++ bs.drop (off + 4) by simp [bs', List.append_assoc]]
    rw [List.getElem?_append_right hge1, List.getElem?_drop]
    have hidx : off + 4 + (i - (bs.take off ++ bsNew).length) = i := by
      dsimp only [bsNew]; simp [htk]; omega
    rw [hidx]
  · have htk : (bs.take off).length = off := List.length_take_of_le (by omega)
    have hb (k : Nat) (hk : k < 4) :
        bs'[off + k]? = some (bsNew[k]'(by dsimp [bsNew]; omega)) := by
      rw [show bs' = bs.take off ++ (bsNew ++ bs.drop (off + 4)) by simp [bs', List.append_assoc]]
      rw [List.getElem?_append_right (by omega), htk, show off + k - off = k by omega,
        List.getElem?_append_left (by dsimp [bsNew]; omega), List.getElem?_eq_getElem]
    have hb0 := hb 0 (by omega); simp only [Nat.add_zero] at hb0
    have hb1 := hb 1 (by omega)
    have hb2 := hb 2 (by omega)
    have hb3 := hb 3 (by omega)
    unfold rdU32At rdU8
    rw [hb0, hb1, hb2, hb3]
    apply BitVec.eq_of_toNat_eq
    dsimp only [bsNew]
    simp only [Option.getD_some, List.getElem_cons_zero, List.getElem_cons_succ,
      UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
    have hv_lt : v.toNat < 2 ^ 32 := v.isLt
    have hm0 : (v.toNat % 256) % 256 = v.toNat % 256 := Nat.mod_mod _ _
    have hm1 : ((v.toNat >>> 8) % 256) % 256 = (v.toNat / 256) % 256 := by
      rw [Nat.shiftRight_eq_div_pow]; simp
    have hm2 : ((v.toNat >>> 16) % 256) % 256 = (v.toNat / 65536) % 256 := by
      rw [Nat.shiftRight_eq_div_pow]; simp
    have hm3 : ((v.toNat >>> 24) % 256) % 256 = v.toNat / 16777216 := by
      rw [Nat.shiftRight_eq_div_pow]; simp only [Nat.reducePow, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm0, hm1, hm2, hm3]
    omega

/-! ## 2. `SearchPrepMem` Array Adapters & Congruence Lemmas -/

public theorem preprocessArrs_has_values : ArrayFieldTag.values ∈ preprocessArrs := by decide

public theorem searchPrepMem_load_mrk {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {mrkCur : List (BitVec 8)} {v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hv : v.toNat < mrkCur.length)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ R) m) :
    loadVal m i8 (h.mark + v) = some mrkCur[v.toNat] := by
  have hmk_eq : (vs.set .mark mrkCur).mark = mrkCur := rfl
  rw [searchPrepMem_carve_mark, hmk_eq] at hm
  have hm1 : (array (t := i8) h.mark mrkCur ⋆
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.erase .mark) (vs.set .mark mrkCur) ⋆
        swpSchedRegion h ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  exact c0_load_array8 (xs := mrkCur) hm1 hv

public theorem searchPrepMem_store_mrk {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {mrkCur : List (BitVec 8)} {v : BitVec 64} (val : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64} (hv : v.toNat < mrkCur.length)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ R) m) :
    storeOk m i8 (h.mark + v) ∧
      (SearchPrepMem hp h ext (vs.set .mark (mrkCur.set v.toNat val)) ⋆ R)
        (storeMem m i8 (h.mark + v) val) := by
  have hmk_eq : (vs.set .mark mrkCur).mark = mrkCur := rfl
  rw [searchPrepMem_carve_mark, hmk_eq] at hm
  have hm1 : (array (t := i8) h.mark mrkCur ⋆
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.erase .mark) (vs.set .mark mrkCur) ⋆
        swpSchedRegion h ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨hok, hst⟩ := c0_store_array8 (xs := mrkCur) val hm1 hv
  refine ⟨hok, ?_⟩
  have hnot : ArrayFieldTag.mark ∉ preprocessArrs.erase .mark := by decide
  have hrest : ArrSet h (preprocessArrs.erase .mark) (vs.set .mark mrkCur) =
      ArrSet h (preprocessArrs.erase .mark) vs := by
    refine ArrSet.congr_vals fun a ha => ?_
    have hne : a ≠ .mark := fun he => hnot (he ▸ ha)
    exact ArrVals.get_set_ne vs hne mrkCur
  rw [hrest] at hst
  exact searchPrepMem_set_mark (sep_cast hst (by ac_rfl))

public theorem searchPrepMem_load_vals {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {mrkCur : List (BitVec 8)} {i : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i.toNat < vs.values.length)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ R) m) :
    loadVal m i8 (h.values + i) = some vs.values[i.toNat] := by
  unfold SearchPrepMem at hm
  rw [ArrSet.extract (a := .values) preprocessArrs_has_values] at hm
  have hval : (vs.set .mark mrkCur).values = vs.values := rfl
  simp only [arrAtom, hval] at hm
  have hm1 : (array (t := i8) h.values vs.values ⋆
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.erase .values) (vs.set .mark mrkCur) ⋆
        swpSchedRegion h ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  exact c0_load_array8 (xs := vs.values) hm1 hi

public theorem vg_clear_marks_deriv_step {Γ : Env}
    (hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 wmem : List UInt8}
    {memBase : BitVec 64} {roOff nb tqOff tcnt : Nat}
    {mrkCur : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwlen : wmem.length = wmem0.length)
    (hpres0 : ∀ i < roOff + nb, wmem[i]? = wmem0[i]?)
    (hwlt : wmem.length < 2 ^ 32)
    (htq : tqOff + 4 * tcnt ≤ wmem.length)
    (hmrkLen : mrkCur.length = h.max_vars.toNat)
    (hmrkZeroOut : ∀ v < h.cur_vars.toNat,
      (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) → mrkCur[v]?.getD 0#8 = 0#8)
    (hmrkTail : ∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkCur[v]? = vs.mark[v]?)
    (htqLt : ∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat < h.cur_vars.toNat)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hPost : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Q (0#32, ()) m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
        (.var h.mark, .var (memBase + BitVec.ofNat 64 tqOff),
          .var (BitVec.ofNat 64 tcnt), ())
        fun (_ : Tup Val []) => .ret (.imm 0#32, ())) m := by
  have hcm := hx.bounds.dense.cur_vars_le
  have hmv_lt := hx.bounds.dense.max_vars_lt
  have hmv_lt62 : h.max_vars.toNat < 2 ^ 62 := by unfold dimacsBound at hmv_lt; omega
  have hmrk0 := hx.inv.marks_clear.1
  have hmrk_len0 := hx.lens .mark preprocessArrs_has_mark
  change vs.mark.length = h.max_vars.toNat at hmrk_len0
  have hnot : ArrayFieldTag.mark ∉ preprocessArrs.erase .mark := by decide
  have hrest : ArrSet h (preprocessArrs.erase .mark) (vs.set .mark mrkCur) =
      ArrSet h (preprocessArrs.erase .mark) vs := by
    refine ArrSet.congr_vals fun a ha => ?_
    have hne : a ≠ .mark := fun he => hnot (he ▸ ha)
    exact ArrVals.get_set_ne vs hne mrkCur
  have hw1 : wasmMemBytes memBase wmem =
      (bytes memBase (wmem.take tqOff) ⋆
        array (t := i32) (memBase + BitVec.ofNat 64 tqOff) (u32Slice wmem tqOff tcnt) ⋆
        bytes (memBase + BitVec.ofNat 64 (tqOff + 4 * tcnt)) (wmem.drop (tqOff + 4 * tcnt))) := by
    unfold wasmMemBytes
    rw [bytes_split3_deriv (by omega) htq,
      bytes_eq_array_i32_slice _ wmem tqOff tcnt htq (by omega)]
  have hmFocus : (array (t := i8) h.mark mrkCur ⋆
      array (t := i32) (memBase + BitVec.ofNat 64 tqOff) (u32Slice wmem tqOff tcnt) ⋆
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.erase .mark) vs ⋆ swpSchedRegion h ⋆
        bytes memBase (wmem.take tqOff) ⋆
        bytes (memBase + BitVec.ofNat 64 (tqOff + 4 * tcnt)) (wmem.drop (tqOff + 4 * tcnt)) ⋆
        R)) m := by
    rw [searchPrepMem_carve_mark, hrest, hw1] at hm
    exact sep_cast hm (by ac_rfl)
  have htcnt64 : (BitVec.ofNat 64 tcnt).toNat = tcnt := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  c0_hcall hClr
  refine ⟨mrkCur, u32Slice wmem tqOff tcnt, _, ?_, ?_, ?_, ?_, hmFocus, ?_⟩
  · rw [htcnt64, u32Slice_length]; exact Nat.le_refl _
  · rw [u32Slice_length]; omega
  · rw [hmrkLen]; exact hmv_lt62
  · intro j hj
    rw [htcnt64] at hj
    rw [u32Slice_getElem? wmem tqOff tcnt j hj, Option.getD_some, hmrkLen]
    exact Nat.lt_of_lt_of_le (htqLt j hj) hcm
  · intro mrk' m' hlen' hclr hpres hm'
    have hmrkEq : mrk' = vs.mark := by
      apply List.ext_getElem (by rw [hlen', hmrkLen, hmrk_len0])
      intro v hv1 hv2
      have hv1' : v < h.max_vars.toNat := by rw [← hmrkLen, ← hlen']; exact hv1
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hv1, ← List.getElem?_eq_getElem hv2]
      by_cases hcv : v < h.cur_vars.toNat
      · have hc2 : vs.mark[v]? = some 0#8 := by
          have h0 := hmrk0 v (Nat.lt_of_lt_of_le hcv hcm)
          rw [List.getElem?_eq_getElem hv2, Option.getD_some] at h0
          rw [List.getElem?_eq_getElem hv2, h0]
        rw [hc2]
        by_cases hin : ∃ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat = v
        · obtain ⟨j, hj, hjv⟩ := hin
          have hc1 := hclr j (by omega)
          rw [u32Slice_getElem? wmem tqOff tcnt j hj, Option.getD_some, hjv] at hc1
          exact hc1
        · have hp1 := hpres v (by omega) (fun j hj => by
            rw [u32Slice_getElem? wmem tqOff tcnt j (by omega), Option.getD_some]
            intro heq; exact hin ⟨j, by omega, heq⟩)
          have hz1 := hmrkZeroOut v hcv (fun j hj heq => hin ⟨j, hj, heq⟩)
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hz1
          rw [hp1, List.getElem?_eq_getElem (by omega), hz1]
      · have hp1 := hpres v (by omega) (fun j hj => by
          rw [u32Slice_getElem? wmem tqOff tcnt j (by omega), Option.getD_some]
          have := htqLt j (by omega)
          omega)
        exact hp1.trans (hmrkTail v (by omega) hv1')
    subst hmrkEq
    have hmBack : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m' := by
      rw [searchPrepMem_carve_mark, hw1]
      exact sep_cast hm' (by ac_rfl)
    sym =>
      fsteps_nogrp
      ftactic => exact hPost wmem m' hwlen hpres0 hmBack

public theorem derivStepSound_congr {w1 w2 : List UInt8}
    {outEnd mv nb st sc : Nat} {F_cur : List (List Nat)}
    (hs : DerivStepSound w1 outEnd mv nb st sc F_cur)
    (heq : ∀ i < outEnd, w2[i]? = w1[i]?) :
    DerivStepSound w2 outEnd mv nb st sc F_cur := by
  obtain ⟨hrid, hns, hok, hrhs, hbd, hpw, hlt, hsnd⟩ := hs
  have hrd8 : ∀ off, off < outEnd → rdU8 w2 off = rdU8 w1 off := fun off hoff => by
    unfold rdU8; rw [heq _ hoff]
  have hrd16 : ∀ off, off + 2 ≤ outEnd → rdU16At w2 off = rdU16At w1 off :=
    fun off hoff => rdU16At_congr fun k hk => heq (off + k) (by omega)
  have hrd32 : ∀ off, off + 4 ≤ outEnd → rdU32At w2 off = rdU32At w1 off :=
    fun off hoff => rdU32At_congr fun k hk => heq (off + k) (by omega)
  have hsc_bd : sc + 12 + 4 * ((rdU16At w1 (sc + 4)).toNat + derivStepOutK w1 sc) ≤ outEnd := hbd
  have hns_eq : rdU16At w2 (sc + 4) = rdU16At w1 (sc + 4) := hrd16 _ (by omega)
  have hok_eq : derivStepOutK w2 sc = derivStepOutK w1 sc := by
    unfold derivStepOutK; rw [hrd8 _ (by omega)]
  have hrhs_eq : derivStepRhs w2 sc = derivStepRhs w1 sc := by
    unfold derivStepRhs; rw [hrd8 _ (by omega)]
  have hovs_eq : derivStepOutVars w2 sc = derivStepOutVars w1 sc := by
    unfold derivStepOutVars
    rw [hns_eq, hrd8 _ (by omega)]
    refine List.map_congr_left fun t ht => ?_
    rw [List.mem_range] at ht
    have hok1 : (rdU8 w1 (sc + 6)).toNat = derivStepOutK w1 sc := rfl
    rw [hrd32 _ (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrd32 _ (by omega)]; exact hrid
  · rwa [hns_eq]
  · rwa [hok_eq]
  · rwa [hrhs_eq]
  · rw [hns_eq, hok_eq]; exact hbd
  · rwa [hovs_eq]
  · rwa [hovs_eq]
  · rw [hovs_eq, hrhs_eq]; exact hsnd

public theorem xorRowPoolInv_congr {w1 w2 : List UInt8}
    {baseOff roOff soOff outEnd mv nb lim : Nat} {F_cur : List (List Nat)}
    (hInv : XorRowPoolInv w1 baseOff roOff soOff outEnd mv nb lim F_cur)
    (hBase : baseOff + 32 * nb ≤ outEnd) (hout : outEnd ≤ roOff)
    (hro : ∀ i < roOff + nb + lim, w2[i]? = w1[i]?)
    (hso : ∀ st < lim, ∀ k < 4, w2[soOff + 4 * st + k]? = w1[soOff + 4 * st + k]?) :
    XorRowPoolInv w2 baseOff roOff soOff outEnd mv nb lim F_cur := by
  have hltOut : ∀ i < outEnd, w2[i]? = w1[i]? := fun i hi => hro i (by omega)
  have hrd8 : ∀ off, off < roOff + nb + lim → rdU8 w2 off = rdU8 w1 off :=
    fun off h => by unfold rdU8; rw [hro _ h]
  refine ⟨?_, ?_⟩
  · intro b hb hok2
    have hok1 : (rdU8 w1 (roOff + b)).toNat = 1 := by rwa [← hrd8 _ (by omega)]
    obtain ⟨hk1, hk5, hrhs1, hlt, hsnd⟩ := hInv.1 b hb hok1
    have hb32 : 32 * (b + 1) ≤ 32 * nb := Nat.mul_le_mul_left 32 hb
    have hbOff : baseOff + 32 * b + 32 ≤ outEnd := by omega
    have hk_eq : baseRecK w2 baseOff b = baseRecK w1 baseOff b := by
      unfold baseRecK; rw [hrd8 _ (by omega)]
    have hrhs_eq : baseRecRhs w2 baseOff b = baseRecRhs w1 baseOff b := by
      unfold baseRecRhs; rw [hrd8 _ (by omega)]
    have hvs_eq : baseRecVars w2 baseOff b = baseRecVars w1 baseOff b := by
      dsimp only [baseRecVars]
      have hk_bd : baseOff + 32 * b + 1 < roOff + nb + lim := by have := hb32; omega
      rw [hrd8 _ hk_bd]
      refine List.map_congr_left fun t ht => ?_
      rw [List.mem_range] at ht
      have hk5' : (rdU8 w1 (baseOff + 32 * b + 1)).toNat ≤ 5 := hk5
      change (rdU32At w2 (baseOff + 32 * b + 12 + 4 * t)).toNat = _
      rw [rdU32At_congr fun k hk => hltOut _ (by have := hb32; omega)]
    exact ⟨hk_eq ▸ hk1, hk_eq ▸ hk5, hrhs_eq ▸ hrhs1, hvs_eq ▸ hlt,
      by rw [hvs_eq, hrhs_eq]; exact hsnd⟩
  · intro st hst
    obtain ⟨hok1, hds1⟩ := hInv.2 st hst
    have hsc_eq : rdU32At w2 (soOff + 4 * st) = rdU32At w1 (soOff + 4 * st) :=
      rdU32At_congr (hso st hst)
    refine ⟨?_, ?_⟩
    · rw [hrd8 _ (by omega)]; exact hok1
    · rw [hsc_eq]; exact derivStepSound_congr hds1 hltOut

private theorem xorMrkSum_fold_shift (mrk : List (BitVec 8)) (α : Nat → Bool)
    (xs : List Nat) (b : Bool) :
    xs.foldl (fun acc v => if mrk[v]?.getD 0#8 = 1#8 then acc != α v else acc) b =
      (b != xs.foldl (fun acc v => if mrk[v]?.getD 0#8 = 1#8 then acc != α v else acc) false) := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases h1 : mrk[x]?.getD 0#8 = 1#8
    · simp only [h1, ↓reduceIte, Bool.false_bne]
      rw [ih (b != α x), ih (α x), Bool.bne_assoc]
    · simp only [h1, ↓reduceIte]
      exact ih b

private theorem xorMrkSum_fold_congr {mrk1 mrk2 : List (BitVec 8)} {α : Nat → Bool}
    {xs : List Nat} {b : Bool} (heq : ∀ u ∈ xs, mrk1[u]? = mrk2[u]?) :
    xs.foldl (fun acc u => if mrk1[u]?.getD 0#8 = 1#8 then acc != α u else acc) b =
      xs.foldl (fun acc u => if mrk2[u]?.getD 0#8 = 1#8 then acc != α u else acc) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, heq x (by simp)]
    exact ih fun u hu => heq u (by simp [hu])

public theorem xorMrkSum_clear1 (mrk : List (BitVec 8)) (α : Nat → Bool) {mv v : Nat}
    (hv : v < mv) (h1 : mrk[v]?.getD 0#8 = 1#8) :
    xorMrkSum (mrk.set v 0#8) α mv = (xorMrkSum mrk α mv != α v) := by
  have hvlen : v < mrk.length := Classical.byContradiction fun hge => by
    rw [List.getElem?_eq_none_iff.mpr (by omega)] at h1
    cases h1
  have aux : ∀ (xs : List Nat) (b : Bool), xs.Nodup → v ∈ xs →
      xs.foldl (fun acc u => if (mrk.set v 0#8)[u]?.getD 0#8 = 1#8 then acc != α u else acc) b =
        (xs.foldl (fun acc u => if mrk[u]?.getD 0#8 = 1#8 then acc != α u else acc) b != α v) := by
    intro xs b hnd hmem
    induction xs generalizing b with
    | nil => simp at hmem
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · simp only [List.foldl_cons, List.getElem?_set_self hvlen, Option.getD_some,
          h1, ↓reduceIte]
        have hcon : ∀ u ∈ xs, (mrk.set v 0#8)[u]? = mrk[u]? := fun u hu =>
          List.getElem?_set_ne fun he => by subst he; exact hnd.1 hu
        have hz_ne1 : ((0#8 : BitVec 8) = 1#8) ↔ False := by decide
        simp only [hz_ne1, ↓reduceIte]
        rw [xorMrkSum_fold_congr hcon, xorMrkSum_fold_shift mrk α xs (b != α v),
          xorMrkSum_fold_shift mrk α xs b]
        cases b <;> cases α v <;>
          cases xs.foldl (fun acc u => if mrk[u]?.getD 0#8 = 1#8 then acc != α u else acc) false <;>
          rfl
      · have hne : x ≠ v := fun he => hnd.1 (he ▸ hmem')
        simp only [List.foldl_cons, List.getElem?_set_ne hne.symm]
        exact ih _ hnd.2 hmem'
  exact aux (List.range mv) false List.nodup_range (List.mem_range.mpr hv)

/-! ## 3. Inner Mark-Toggling & Mark-Zero-Checking Loops -/

local macro "mkOp" c:term:arg args:term:arg : term =>
  `({ sig := _, code := $c, args := $args })

@[expose] public def vgDerivToggleLoopExpr (use64Inc : Bool)
    (memBase touchedAddr mrkPtr touchedCap srcVarsOff : Val i64)
    (srcK : Val i32) (afterLoop : Val i64 → Expr Val Cont [i32])
    (tcntInit : Val i64) : Expr Val Cont [i32] :=
  .group (fun Js_3 =>
    .cons (fun (p_97 : Tup Val [i64, i32]) =>
      .let_ (mkOp (.cmp .ult i32 .bool rfl) (.var p_97.snd.fst, .var srcK, ())) fun p_98 =>
      .jnz (.var p_98.fst)
        (.let_ (mkOp (.zext 32 64) (.var p_97.snd.fst, ())) fun p_100 =>
         .let_ (mkOp (.mul i64) (.var p_100.fst, .imm 4#64, ())) fun p_101 =>
         .let_ (mkOp (.add i64) (.var srcVarsOff, .var p_101.fst, ())) fun p_102 =>
         .call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
             (.var memBase, .var p_102.fst, ()) fun p =>
         .group (fun _Js =>
           .cons (fun (_ : Tup Val []) =>
             .call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
               (.var mrkPtr, .var touchedAddr, .var p_97.fst, ())
               fun (_ : Tup Val []) => .ret (.imm 0#32, ())) .nil) fun Js =>
         .let_ (mkOp (.cmp .uge i64 .bool rfl)
             (.var p_97.fst, .var touchedCap, ())) fun p_103 =>
         .jnz (.var p_103.fst) (.jump Js.fst ())
           (.let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_104 =>
            .let_ (mkOp (.add i64) (.var mrkPtr, .var p_104.fst, ())) fun p_105 =>
            .load i8 (.var p_105.fst) fun ld =>
            .let_ (mkOp (.trunc 32 8) (.imm 1#32, ())) fun p_106 =>
            .let_ (mkOp (.zext 8 32) (.var ld, ())) fun p_107 =>
            .let_ (mkOp (.zext 8 32) (.var p_106.fst, ())) fun p_108 =>
            .let_ (mkOp (.cmp .sgt i32 .bool rfl)
                (.var p_107.fst, .var p_108.fst, ())) fun p_109 =>
            .jnz (.var p_109.fst) (.jump Js.fst ())
              (.let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_110 =>
               .let_ (mkOp (.add i64) (.var mrkPtr, .var p_110.fst, ())) fun p_111 =>
               .let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_112 =>
               .let_ (mkOp (.add i64) (.var mrkPtr, .var p_112.fst, ())) fun p_113 =>
               .load i8 (.var p_113.fst) fun ld2 =>
               .let_ (mkOp (.zext 8 32) (.var ld2, ())) fun p_114 =>
               .let_ (mkOp (.xor i32) (.var p_114.fst, .imm 1#32, ())) fun p_115 =>
               .let_ (mkOp (.trunc 32 8) (.var p_115.fst, ())) fun p_116 =>
               .store (t := i8) (.var p_116.fst) (.var p_111.fst)
                 (.let_ (mkOp (.mul i64) (.var p_97.fst, .imm 4#64, ())) fun p_117 =>
                  .let_ (mkOp (.add i64) (.var touchedAddr, .var p_117.fst, ())) fun p_118 =>
                  .store (t := i32) (.var p.fst) (.var p_118.fst)
                    (.let_ (mkOp (.add i64) (.var p_97.fst, .imm 1#64, ())) fun p_tcnt' =>
                     if use64Inc then
                       .let_ (mkOp (.zext 32 64) (.var p_97.snd.fst, ())) fun p_119 =>
                       .let_ (mkOp (.add i64) (.var p_119.fst, .imm 1#64, ())) fun p_120 =>
                       .let_ (mkOp (.trunc 64 32) (.var p_120.fst, ())) fun p_121 =>
                       .jump Js_3.fst (.var p_tcnt'.fst, .var p_121.fst, ())
                     else
                       .let_ (mkOp (.add i32) (.var p_97.snd.fst, .imm 1#32, ())) fun p_121 =>
                       .jump Js_3.fst (.var p_tcnt'.fst, .var p_121.fst, ()))))))
        (afterLoop p_97.fst)) .nil)
    fun Js_3 => .jump Js_3.fst (.var tcntInit, .imm 0#32, ())

public theorem vg_deriv_toggle_loop_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec)
    (use64Inc : Bool)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 wmemInit : List UInt8}
    {memBase : BitVec 64} {roOff nb tqOff tqCap srcVarsOff : Nat}
    {srcK : BitVec 32} {tcntInit : Nat}
    {mrkInit : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    {afterLoop : Val i64 → Expr Val Cont [i32]} {Q : Post [i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwlen0 : wmemInit.length = wmem0.length)
    (hwlt0 : wmem0.length < 2 ^ 32)
    (hpres0 : ∀ i < roOff + nb, wmemInit[i]? = wmem0[i]?)
    (hroDisj : roOff + nb ≤ tqOff)
    (htqFit : tqOff + 4 * tqCap ≤ wmem0.length)
    (htcnt0 : tcntInit ≤ tqCap)
    (hsrcOff : srcVarsOff + 4 * srcK.toNat ≤ wmem0.length)
    (hsrcDisj : srcVarsOff + 4 * srcK.toNat ≤ tqOff)
    (hsrcVarsLt : ∀ t < srcK.toNat,
      (rdU32At wmemInit (srcVarsOff + 4 * t)).toNat < h.cur_vars.toNat)
    (hmrkLen : mrkInit.length = h.max_vars.toNat)
    (hmrkDom : ∀ v < h.cur_vars.toNat,
      mrkInit[v]?.getD 0#8 = 0#8 ∨ mrkInit[v]?.getD 0#8 = 1#8)
    (hmrkZeroOut : ∀ v < h.cur_vars.toNat,
      (∀ j < tcntInit, (rdU32At wmemInit (tqOff + 4 * j)).toNat ≠ v) → mrkInit[v]?.getD 0#8 = 0#8)
    (hmrkTail : ∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkInit[v]? = vs.mark[v]?)
    (htqLt0 : ∀ j < tcntInit, (rdU32At wmemInit (tqOff + 4 * j)).toNat < h.cur_vars.toNat)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkInit) ⋆ wasmMemBytes memBase wmemInit ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Q (0#32, ()) m')
    (hAfter : ∀ (wmemEnd : List UInt8) (mEnd : Mem 64),
      let srcVars := (List.range srcK.toNat).map fun t =>
        (rdU32At wmemInit (srcVarsOff + 4 * t)).toNat
      let mrkEnd := List.foldl
        (fun mrk v => if h : v < mrk.length then mrk.set v (mrk[v] ^^^ 1#8) else mrk)
        mrkInit srcVars
      let tcntEnd := tcntInit + srcK.toNat
      wmemEnd.length = wmem0.length →
      tcntEnd ≤ tqCap →
      (∀ i < tqOff + 4 * tcntInit, wmemEnd[i]? = wmemInit[i]?) →
      (∀ i < roOff + nb, wmemEnd[i]? = wmem0[i]?) →
      (∀ j < tcntEnd, (rdU32At wmemEnd (tqOff + 4 * j)).toNat < h.cur_vars.toNat) →
      mrkEnd.length = h.max_vars.toNat →
      (∀ v < h.cur_vars.toNat,
        (∀ j < tcntEnd, (rdU32At wmemEnd (tqOff + 4 * j)).toNat ≠ v) → mrkEnd[v]?.getD 0#8 = 0#8) →
      (∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkEnd[v]? = vs.mark[v]?) →
      (SearchPrepMem hp h ext (vs.set .mark mrkEnd) ⋆ wasmMemBytes memBase wmemEnd ⋆ R) mEnd →
      wp Γ Q X (afterLoop (BitVec.ofNat 64 tcntEnd)) mEnd) :
    wp Γ Q X
      (vgDerivToggleLoopExpr use64Inc memBase (memBase + BitVec.ofNat 64 tqOff)
        h.mark (BitVec.ofNat 64 tqCap) (BitVec.ofNat 64 srcVarsOff)
        srcK afterLoop (BitVec.ofNat 64 tcntInit)) m := by
  have hcm := hx.bounds.dense.cur_vars_le
  let srcVars : List Nat :=
    (List.range srcK.toNat).map fun t => (rdU32At wmemInit (srcVarsOff + 4 * t)).toNat
  let togFn : List (BitVec 8) → Nat → List (BitVec 8) :=
    fun mrk v => if h : v < mrk.length then mrk.set v (mrk[v] ^^^ 1#8) else mrk
  let St : Type := { p : Nat × List UInt8 × List (BitVec 8) //
    p.1 ≤ srcK.toNat ∧
    tcntInit + p.1 ≤ tqCap ∧
    p.2.1.length = wmem0.length ∧
    (∀ i < tqOff + 4 * tcntInit, p.2.1[i]? = wmemInit[i]?) ∧
    (∀ i < roOff + nb, p.2.1[i]? = wmem0[i]?) ∧
    (∀ j < tcntInit + p.1, (rdU32At p.2.1 (tqOff + 4 * j)).toNat < h.cur_vars.toNat) ∧
    p.2.2 = List.foldl togFn mrkInit (srcVars.take p.1) ∧
    p.2.2.length = h.max_vars.toNat ∧
    (∀ v < h.cur_vars.toNat, p.2.2[v]?.getD 0#8 = 0#8 ∨ p.2.2[v]?.getD 0#8 = 1#8) ∧
    (∀ v < h.cur_vars.toNat,
      (∀ j < tcntInit + p.1, (rdU32At p.2.1 (tqOff + 4 * j)).toNat ≠ v) →
        p.2.2[v]?.getD 0#8 = 0#8) ∧
    (∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → p.2.2[v]? = vs.mark[v]?) }
  unfold vgDerivToggleLoopExpr
  refine wp_while_state (α := St)
    (fun st => (BitVec.ofNat 64 (tcntInit + st.1.1), BitVec.ofNat 32 st.1.1, ()))
    (fun st => srcK.toNat - st.1.1)
    (fun st m' => (SearchPrepMem hp h ext (vs.set .mark st.1.2.2) ⋆
      wasmMemBytes memBase st.1.2.1 ⋆ R) m')
    ?_ ?_
  · intro J hJ
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJ ⟨(0, wmemInit, mrkInit),
          Nat.zero_le _, by omega, hwlen0, fun _ _ => rfl, hpres0, htqLt0,
          by simp, hmrkLen, hmrkDom, hmrkZeroOut, hmrkTail⟩ m hm
  · rintro J ⟨⟨t, wmemCur, mrkCur⟩, htLe, htqBd, hwlenC, hpresTq0, hpresC, htqLtC,
      hmrkFold, hmrkLenC, hmrkDomC, hmrkZeroC, hmrkTailC⟩ m' hm' ih
    rw [Blocks.get_here]; dsimp only
    dsimp only at htLe htqBd hwlenC hpresTq0 hpresC htqLtC hmrkFold hmrkLenC hmrkDomC
    dsimp only at hmrkZeroC hmrkTailC hm'
    have ht_lt32 : t < 2 ^ 32 := Nat.lt_of_le_of_lt htLe srcK.isLt
    have ht_lt64 : t < 2 ^ 64 := Nat.lt_trans ht_lt32 (by decide)
    have htcnt_lt64 : tcntInit + t < 2 ^ 64 := by omega
    have hbv_t : (BitVec.ofNat 32 t).toNat = t := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht_lt32]
    have hbv_tcnt : (BitVec.ofNat 64 (tcntInit + t)).toNat = tcntInit + t := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htcnt_lt64]
    have htqCap_nat : (BitVec.ofNat 64 tqCap).toNat = tqCap := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have ht_lt : t < srcK.toNat := by
            rw [Nat.mod_eq_of_lt ht_lt32] at hc
            exact hc
          have haddr_src : BitVec.ofNat 64 srcVarsOff + (BitVec.ofNat 32 t).setWidth 64 * 4#64 =
              BitVec.ofNat 64 (srcVarsOff + 4 * t) := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
            omega
          have hm'_fold : (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆
              wasmMemBytes memBase wmemCur ⋆ R) m' := by
            unfold SearchPrepMem FullHdr.At; exact hm'
          c0_hcall hRd32
          refine ⟨wmemCur, SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ R,
            by rw [haddr_src, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
            by omega, sep_cast hm'_fold (by ac_rfl), ?_⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              let v32 := rdU32At wmemCur ((BitVec.ofNat 64 srcVarsOff +
                (BitVec.ofNat 32 t).setWidth 64 * 4#64).toNat)
              have hv32_eq : v32 = rdU32At wmemInit (srcVarsOff + 4 * t) := by
                dsimp only [v32]
                rw [haddr_src, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                exact rdU32At_congr fun k hk => hpresTq0 _ (by omega)
              have hv_lt_cv : v32.toNat < h.cur_vars.toNat := by
                rw [hv32_eq]; exact hsrcVarsLt t ht_lt
              have hv_lt_mv : v32.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hv_lt_cv hcm
              refine wp_join_group
                (fun _ mFail => (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆
                  wasmMemBytes memBase wmemCur ⋆ R) mFail)
                (fun _ _ mFail hmFail => vg_clear_marks_deriv_step hClr hx hwlenC hpresC
                  (by omega) (by omega) hmrkLenC hmrkZeroC hmrkTailC htqLtC hmFail hFail)
                (fun Js hJs => ?_)
              sym =>
                fsteps_nogrp
                · ftactic => exact hm'_fold
                · ftactic =>
                    have htcnt_lt_cap : tcntInit + t < tqCap := by
                      have hc_mod := hc
                      rw [Nat.mod_eq_of_lt htcnt_lt64, Nat.mod_eq_of_lt (by omega : tqCap < 2 ^ 64)]
                        at hc_mod
                      omega
                    have hv64_lt : (v32.setWidth 64).toNat < mrkCur.length := by
                      rw [BitVec.toNat_setWidth,
                        Nat.mod_eq_of_lt (Nat.lt_trans v32.isLt (by decide)), hmrkLenC]
                      exact hv_lt_mv
                    have hmMrk : loadVal m' i8 (h.mark + v32.setWidth 64) =
                        some (mrkCur[v32.toNat]'(by omega)) :=
                      searchPrepMem_load_mrk (hp := hp) (h := h) (ext := ext) (vs := vs)
                        (mrkCur := mrkCur) (R := wasmMemBytes memBase wmemCur ⋆ R)
                        hv64_lt (by unfold SearchPrepMem FullHdr.At; exact sep_cast hm' (by ac_rfl))
                    have hmDomV : mrkCur[v32.toNat]'(by omega) = 0#8 ∨
                        mrkCur[v32.toNat]'(by omega) = 1#8 := by
                      have hd := hmrkDomC v32.toNat hv_lt_cv
                      rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at hd
                    have hsgt_false : (BitVec.slt ((BitVec.truncate 8 1#32).setWidth 32)
                        ((mrkCur[v32.toNat]'(by omega)).setWidth 32)) = false := by
                      rcases hmDomV with h | h <;> simp [h]
                    rw [wp_load]
                    refine ⟨mrkCur[v32.toNat]'(by omega), by simpa [v32] using hmMrk, ?_⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rw [wp_load]
                          refine ⟨mrkCur[v32.toNat]'(by omega), by simpa [v32] using hmMrk, ?_⟩
                          let oldB := mrkCur[v32.toNat]'(by omega)
                          let newB : BitVec 8 := BitVec.truncate 8 ((oldB.setWidth 32) ^^^ 1#32)
                          have hnewB_eq : newB = oldB ^^^ 1#8 := by
                            rcases hmDomV with h | h <;> simp [newB, oldB, h]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              obtain ⟨hst8_ok, hm1⟩ := searchPrepMem_store_mrk
                                (hp := hp) (h := h) (ext := ext) (vs := vs) (mrkCur := mrkCur)
                                (v := v32.setWidth 64) (R := wasmMemBytes memBase wmemCur ⋆ R)
                                newB hv64_lt
                                (by unfold SearchPrepMem FullHdr.At; exact sep_cast hm' (by ac_rfl))
                              rw [wp_store]
                              refine ⟨by simpa [v32, oldB, newB] using hst8_ok, ?_⟩
                              let m1 := storeMem m' i8 (h.mark + v32.setWidth 64) newB
                              let mrkNext := mrkCur.set v32.toNat newB
                              have hm1' : (SearchPrepMem hp h ext (vs.set .mark mrkNext) ⋆
                                  wasmMemBytes memBase wmemCur ⋆ R) m1 := by
                                rw [BitVec.toNat_setWidth,
                                  Nat.mod_eq_of_lt (Nat.lt_trans v32.isLt (by decide))] at hm1
                                unfold SearchPrepMem FullHdr.At at hm1 ⊢
                                exact sep_cast hm1 (by ac_rfl)
                              let tqEntryOff := tqOff + 4 * (tcntInit + t)
                              have haddr_tq : (memBase + BitVec.ofNat 64 tqOff) +
                                  BitVec.ofNat 64 (tcntInit + t) * 4#64 =
                                  memBase + BitVec.ofNat 64 tqEntryOff := by
                                apply BitVec.eq_of_toNat_eq
                                simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
                                  tqEntryOff]
                                omega
                              obtain ⟨hst32_ok, hm2, hwlenN, hpresN1, hpresN2, hrdN⟩ :=
                                store_bytes_u32_deriv (base := memBase) (bs := wmemCur)
                                  (off := tqEntryOff) v32
                                  (R := SearchPrepMem hp h ext (vs.set .mark mrkNext) ⋆ R)
                                  (by omega) (by omega) (sep_cast hm1' (by ac_rfl))
                              rw [← haddr_tq] at hst32_ok hm2
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rw [wp_store]
                                  refine ⟨by simpa [m1, v32, tqEntryOff, newB, oldB] using
                                    hst32_ok, ?_⟩
                                  let m2 := storeMem m1 i32
                                    ((memBase + BitVec.ofNat 64 tqOff) +
                                      BitVec.ofNat 64 (tcntInit + t) * 4#64) v32
                                  let wmemNext := wmemCur.take tqEntryOff ++
                                    [UInt8.ofNat (v32.toNat % 256),
                                     UInt8.ofNat ((v32.toNat >>> 8) % 256),
                                     UInt8.ofNat ((v32.toNat >>> 16) % 256),
                                     UInt8.ofNat ((v32.toNat >>> 24) % 256)] ++
                                    wmemCur.drop (tqEntryOff + 4)
                                  have hm2' : (SearchPrepMem hp h ext (vs.set .mark mrkNext) ⋆
                                      wasmMemBytes memBase wmemNext ⋆ R) m2 := by
                                    dsimp only [wmemNext]
                                    unfold SearchPrepMem FullHdr.At
                                    exact sep_cast hm2 (by ac_rfl)
                                  have hrd_wmemNext : rdU32At wmemNext tqEntryOff = v32 := hrdN
                                  have hwmemPres_lt : ∀ i < tqEntryOff,
                                      wmemNext[i]? = wmemCur[i]? := hpresN1
                                  have hpresTq0' : ∀ i < tqOff + 4 * tcntInit,
                                      wmemNext[i]? = wmemInit[i]? := fun i hi =>
                                    (hwmemPres_lt i (by omega)).trans (hpresTq0 i hi)
                                  have hpresC' : ∀ i < roOff + nb, wmemNext[i]? = wmem0[i]? :=
                                    fun i hi => (hwmemPres_lt i (by omega)).trans (hpresC i hi)
                                  have htqLt' : ∀ j < tcntInit + (t + 1),
                                      (rdU32At wmemNext (tqOff + 4 * j)).toNat <
                                        h.cur_vars.toNat := by
                                    intro j hj
                                    by_cases hjeq : j = tcntInit + t
                                    · subst hjeq
                                      rw [show tqOff + 4 * (tcntInit + t) = tqEntryOff from rfl,
                                        hrd_wmemNext]
                                      exact hv_lt_cv
                                    · have hjlt : j < tcntInit + t := by omega
                                      have hrdSame : rdU32At wmemNext (tqOff + 4 * j) =
                                          rdU32At wmemCur (tqOff + 4 * j) :=
                                        rdU32At_congr fun k hk => hwmemPres_lt _ (by omega)
                                      rw [hrdSame]; exact htqLtC j hjlt
                                  have hsrc_t : srcVars[t]'(by simp [srcVars]; omega) =
                                      v32.toNat := by
                                    simp [srcVars, hv32_eq]
                                  have hmrkFold' : mrkNext =
                                      List.foldl togFn mrkInit (srcVars.take (t + 1)) := by
                                    rw [List.take_add_one,
                                      List.getElem?_eq_getElem (by simp [srcVars]; omega),
                                      Option.toList_some, List.foldl_append, ← hmrkFold]
                                    simp [togFn, hsrc_t, mrkNext, newB, hnewB_eq, oldB,
                                      hmrkLenC, hv_lt_mv]
                                  have hmrkLen' : mrkNext.length = h.max_vars.toNat := by
                                    simp [mrkNext, hmrkLenC]
                                  have hmrkDom' : ∀ v < h.cur_vars.toNat,
                                      mrkNext[v]?.getD 0#8 = 0#8 ∨
                                        mrkNext[v]?.getD 0#8 = 1#8 := by
                                    intro v hv
                                    by_cases hveq : v = v32.toNat
                                    · subst hveq
                                      have hget : mrkNext[v32.toNat]? = some newB := by
                                        simp [mrkNext,
                                          List.getElem?_set_self
                                            (by omega : v32.toNat < mrkCur.length)]
                                      rw [hget, Option.getD_some, hnewB_eq]
                                      rcases hmDomV with h0 | h1
                                      · right; simp [oldB, h0]
                                      · left; simp [oldB, h1]
                                    · have hget : mrkNext[v]? = mrkCur[v]? := by
                                        simp only [mrkNext, List.getElem?_set_ne (Ne.symm hveq)]
                                      rw [hget]; exact hmrkDomC v hv
                                  have hmrkZero' : ∀ v < h.cur_vars.toNat,
                                      (∀ j < tcntInit + (t + 1),
                                        (rdU32At wmemNext (tqOff + 4 * j)).toNat ≠ v) →
                                      mrkNext[v]?.getD 0#8 = 0#8 := by
                                    intro v hv hnot
                                    have hne : v ≠ v32.toNat := by
                                      have h := hnot (tcntInit + t) (by omega)
                                      rw [show tqOff + 4 * (tcntInit + t) = tqEntryOff from rfl,
                                        hrd_wmemNext] at h
                                      exact Ne.symm h
                                    have hget : mrkNext[v]? = mrkCur[v]? := by
                                      simp only [mrkNext, List.getElem?_set_ne (Ne.symm hne)]
                                    rw [hget]
                                    apply hmrkZeroC v hv
                                    intro j hj
                                    have hrdSame : rdU32At wmemCur (tqOff + 4 * j) =
                                        rdU32At wmemNext (tqOff + 4 * j) :=
                                      (rdU32At_congr fun k hk => hwmemPres_lt _ (by omega)).symm
                                    rw [hrdSame]
                                    exact hnot j (by omega)
                                  have hmrkTail' : ∀ v, h.cur_vars.toNat ≤ v →
                                      v < h.max_vars.toNat → mrkNext[v]? = vs.mark[v]? := by
                                    intro v hv1 hv2
                                    have hne : v ≠ v32.toNat := by omega
                                    have hget : mrkNext[v]? = mrkCur[v]? := by
                                      simp only [mrkNext, List.getElem?_set_ne (Ne.symm hne)]
                                    rw [hget]; exact hmrkTailC v hv1 hv2
                                  let st' : St := ⟨(t + 1, wmemNext, mrkNext), by omega, by omega,
                                    hwlenN.trans hwlenC, hpresTq0', hpresC', htqLt', hmrkFold',
                                    hmrkLen', hmrkDom', hmrkZero', hmrkTail'⟩
                                  have hlt_meas : srcK.toNat - st'.1.1 < srcK.toNat - t := by
                                    dsimp [st']; omega
                                  have htcnt_succ : BitVec.ofNat 64 (tcntInit + t) + 1#64 =
                                      BitVec.ofNat 64 (tcntInit + (t + 1)) := by
                                    apply BitVec.eq_of_toNat_eq
                                    simp [BitVec.toNat_add, BitVec.toNat_ofNat]; try omega
                                  cases use64Inc
                                  · simp only [Bool.false_eq_true, ↓reduceIte]
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        have ht_succ : BitVec.ofNat 32 t + 1#32 =
                                            BitVec.ofNat 32 (t + 1) := by
                                          apply BitVec.eq_of_toNat_eq
                                          simp [BitVec.toNat_add, BitVec.toNat_ofNat]; try omega
                                        simpa [htcnt_succ, ht_succ, m2, m1, v32, oldB, newB, hbv_t]
                                          using ih st' m2 hlt_meas hm2'
                                  · simp only [↓reduceIte]
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        have ht_succ : BitVec.setWidth 32
                                            ((BitVec.ofNat 32 t).setWidth 64 + 1#64) =
                                            BitVec.ofNat 32 (t + 1) := by
                                          apply BitVec.eq_of_toNat_eq
                                          simp [BitVec.toNat_add, BitVec.toNat_setWidth,
                                            BitVec.toNat_ofNat]; try omega
                                        simpa [htcnt_succ, ht_succ, m2, m1, v32, oldB, newB, hbv_t]
                                          using ih st' m2 hlt_meas hm2'
      · ftactic =>
          have hge : srcK.toNat ≤ t := by
            rw [Nat.mod_eq_of_lt ht_lt32] at hc
            exact Nat.le_of_not_lt hc
          have ht_eq : t = srcK.toNat := Nat.le_antisymm htLe hge
          subst ht_eq
          have htake : srcVars.take srcK.toNat = srcVars :=
            List.take_of_length_le (by simp [srcVars])
          rw [htake] at hmrkFold
          rw [hmrkFold] at hmrkLenC hmrkZeroC hmrkTailC hm'
          exact hAfter wmemCur m' hwlenC htqBd hpresTq0 hpresC htqLtC hmrkLenC hmrkZeroC
            hmrkTailC hm'

@[expose] public def vgDerivBaseToggleLoopExpr
    (memBase touchedAddr mrkPtr touchedCap rowOff : Val i64)
    (srcK : Val i32) (afterLoop : Val i64 → Expr Val Cont [i32])
    (tcntInit : Val i64) : Expr Val Cont [i32] :=
  .group (fun Js_3 =>
    .cons (fun (p_97 : Tup Val [i64, i32]) =>
      .let_ (mkOp (.cmp .ult i32 .bool rfl) (.var p_97.snd.fst, .var srcK, ())) fun p_98 =>
      .jnz (.var p_98.fst)
        (.let_ (mkOp (.add i64) (.var rowOff, .imm 12#64, ())) fun p_99 =>
         .let_ (mkOp (.zext 32 64) (.var p_97.snd.fst, ())) fun p_100 =>
         .let_ (mkOp (.mul i64) (.var p_100.fst, .imm 4#64, ())) fun p_101 =>
         .let_ (mkOp (.add i64) (.var p_99.fst, .var p_101.fst, ())) fun p_102 =>
         .call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
             (.var memBase, .var p_102.fst, ()) fun p =>
         .group (fun _Js =>
           .cons (fun (_ : Tup Val []) =>
             .call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
               (.var mrkPtr, .var touchedAddr, .var p_97.fst, ())
               fun (_ : Tup Val []) => .ret (.imm 0#32, ())) .nil) fun Js =>
         .let_ (mkOp (.cmp .uge i64 .bool rfl)
             (.var p_97.fst, .var touchedCap, ())) fun p_103 =>
         .jnz (.var p_103.fst) (.jump Js.fst ())
           (.let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_104 =>
            .let_ (mkOp (.add i64) (.var mrkPtr, .var p_104.fst, ())) fun p_105 =>
            .load i8 (.var p_105.fst) fun ld =>
            .let_ (mkOp (.trunc 32 8) (.imm 1#32, ())) fun p_106 =>
            .let_ (mkOp (.zext 8 32) (.var ld, ())) fun p_107 =>
            .let_ (mkOp (.zext 8 32) (.var p_106.fst, ())) fun p_108 =>
            .let_ (mkOp (.cmp .sgt i32 .bool rfl)
                (.var p_107.fst, .var p_108.fst, ())) fun p_109 =>
            .jnz (.var p_109.fst) (.jump Js.fst ())
              (.let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_110 =>
               .let_ (mkOp (.add i64) (.var mrkPtr, .var p_110.fst, ())) fun p_111 =>
               .let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_112 =>
               .let_ (mkOp (.add i64) (.var mrkPtr, .var p_112.fst, ())) fun p_113 =>
               .load i8 (.var p_113.fst) fun ld2 =>
               .let_ (mkOp (.zext 8 32) (.var ld2, ())) fun p_114 =>
               .let_ (mkOp (.xor i32) (.var p_114.fst, .imm 1#32, ())) fun p_115 =>
               .let_ (mkOp (.trunc 32 8) (.var p_115.fst, ())) fun p_116 =>
               .store (t := i8) (.var p_116.fst) (.var p_111.fst)
                 (.let_ (mkOp (.mul i64) (.var p_97.fst, .imm 4#64, ())) fun p_117 =>
                  .let_ (mkOp (.add i64) (.var touchedAddr, .var p_117.fst, ())) fun p_118 =>
                  .store (t := i32) (.var p.fst) (.var p_118.fst)
                    (.let_ (mkOp (.add i64) (.var p_97.fst, .imm 1#64, ())) fun p_tcnt' =>
                     .let_ (mkOp (.zext 32 64) (.var p_97.snd.fst, ())) fun p_119 =>
                     .let_ (mkOp (.add i64) (.var p_119.fst, .imm 1#64, ())) fun p_120 =>
                     .let_ (mkOp (.trunc 64 32) (.var p_120.fst, ())) fun p_121 =>
                     .jump Js_3.fst (.var p_tcnt'.fst, .var p_121.fst, ()))))))
        (afterLoop p_97.fst)) .nil)
    fun Js_3 => .jump Js_3.fst (.var tcntInit, .imm 0#32, ())

public theorem vg_deriv_base_toggle_loop_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 wmemInit : List UInt8}
    {memBase : BitVec 64} {roOff nb tqOff tqCap rowOff : Nat}
    {srcK : BitVec 32} {tcntInit : Nat}
    {mrkInit : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    {afterLoop : Val i64 → Expr Val Cont [i32]} {Q : Post [i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwlen0 : wmemInit.length = wmem0.length)
    (hwlt0 : wmem0.length < 2 ^ 32)
    (hpres0 : ∀ i < roOff + nb, wmemInit[i]? = wmem0[i]?)
    (hroDisj : roOff + nb ≤ tqOff)
    (htqFit : tqOff + 4 * tqCap ≤ wmem0.length)
    (htcnt0 : tcntInit ≤ tqCap)
    (hsrcOff : rowOff + 12 + 4 * srcK.toNat ≤ wmem0.length)
    (hsrcDisj : rowOff + 12 + 4 * srcK.toNat ≤ tqOff)
    (hsrcVarsLt : ∀ t < srcK.toNat,
      (rdU32At wmemInit (rowOff + 12 + 4 * t)).toNat < h.cur_vars.toNat)
    (hmrkLen : mrkInit.length = h.max_vars.toNat)
    (hmrkDom : ∀ v < h.cur_vars.toNat,
      mrkInit[v]?.getD 0#8 = 0#8 ∨ mrkInit[v]?.getD 0#8 = 1#8)
    (hmrkZeroOut : ∀ v < h.cur_vars.toNat,
      (∀ j < tcntInit, (rdU32At wmemInit (tqOff + 4 * j)).toNat ≠ v) → mrkInit[v]?.getD 0#8 = 0#8)
    (hmrkTail : ∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkInit[v]? = vs.mark[v]?)
    (htqLt0 : ∀ j < tcntInit, (rdU32At wmemInit (tqOff + 4 * j)).toNat < h.cur_vars.toNat)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkInit) ⋆ wasmMemBytes memBase wmemInit ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Q (0#32, ()) m')
    (hAfter : ∀ (wmemEnd : List UInt8) (mEnd : Mem 64),
      let srcVars := (List.range srcK.toNat).map fun t =>
        (rdU32At wmemInit (rowOff + 12 + 4 * t)).toNat
      let mrkEnd := List.foldl
        (fun mrk v => if h : v < mrk.length then mrk.set v (mrk[v] ^^^ 1#8) else mrk)
        mrkInit srcVars
      let tcntEnd := tcntInit + srcK.toNat
      wmemEnd.length = wmem0.length →
      tcntEnd ≤ tqCap →
      (∀ i < tqOff + 4 * tcntInit, wmemEnd[i]? = wmemInit[i]?) →
      (∀ i < roOff + nb, wmemEnd[i]? = wmem0[i]?) →
      (∀ j < tcntEnd, (rdU32At wmemEnd (tqOff + 4 * j)).toNat < h.cur_vars.toNat) →
      mrkEnd.length = h.max_vars.toNat →
      (∀ v < h.cur_vars.toNat,
        (∀ j < tcntEnd, (rdU32At wmemEnd (tqOff + 4 * j)).toNat ≠ v) → mrkEnd[v]?.getD 0#8 = 0#8) →
      (∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkEnd[v]? = vs.mark[v]?) →
      (SearchPrepMem hp h ext (vs.set .mark mrkEnd) ⋆ wasmMemBytes memBase wmemEnd ⋆ R) mEnd →
      wp Γ Q X (afterLoop (BitVec.ofNat 64 tcntEnd)) mEnd) :
    wp Γ Q X
      (vgDerivBaseToggleLoopExpr memBase (memBase + BitVec.ofNat 64 tqOff) h.mark
        (BitVec.ofNat 64 tqCap) (BitVec.ofNat 64 rowOff)
        srcK afterLoop (BitVec.ofNat 64 tcntInit)) m := by
  have h12 : BitVec.ofNat 64 rowOff + 12#64 = BitVec.ofNat 64 (rowOff + 12) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hbase := vg_deriv_toggle_loop_wp hRd32 hClr true (srcVarsOff := rowOff + 12)
    hx hwlen0 hwlt0 hpres0 hroDisj htqFit htcnt0 hsrcOff hsrcDisj hsrcVarsLt
    hmrkLen hmrkDom hmrkZeroOut hmrkTail htqLt0 hm hFail hAfter
  unfold vgDerivBaseToggleLoopExpr
  unfold vgDerivToggleLoopExpr at hbase
  simp only [wp] at hbase ⊢
  intro Js hClosed
  refine hbase Js ?_
  refine ⟨fun xs m' hwp => hClosed.1 xs m' ?_, trivial⟩
  dsimp only [Blocks.get] at hwp ⊢
  simp only [wp, Op.wp, OpCode.wp, vals, Arg.val, lift2, Ty.hasFloat,
    Bool.false_eq_true, ite_false, ite_true, h12] at hwp ⊢
  exact hwp

@[expose] public def vgDerivCheckZeroLoopExpr (tqAddr mrkPtr tcnt : Val i64)
    (afterLoop : Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  .group (fun Js_3 =>
    .cons (fun (p : Tup Val [i64]) =>
      .let_ (mkOp (.cmp .ult i64 .bool rfl) (.var p.fst, .var tcnt, ())) fun p_81 =>
      .jnz (.var p_81.fst)
        (.let_ (mkOp (.mul i64) (.var p.fst, .imm 4#64, ())) fun p_82 =>
         .let_ (mkOp (.add i64) (.var tqAddr, .var p_82.fst, ())) fun p_83 =>
         .load i32 (.var p_83.fst) fun ld =>
         .let_ (mkOp (.zext 32 64) (.var ld, ())) fun p_84 =>
         .let_ (mkOp (.add i64) (.var mrkPtr, .var p_84.fst, ())) fun p_85 =>
         .load i8 (.var p_85.fst) fun ld =>
         .let_ (mkOp (.trunc 32 8) (.imm 0#32, ())) fun p_86 =>
         .let_ (mkOp (.zext 8 32) (.var ld, ())) fun p_87 =>
         .let_ (mkOp (.zext 8 32) (.var p_86.fst, ())) fun p_88 =>
         .let_ (mkOp (.cmp .ne i32 .bool rfl) (.var p_87.fst, .var p_88.fst, ())) fun p_89 =>
         .jnz (.var p_89.fst)
           (.call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
             (.var mrkPtr, .var tqAddr, .var tcnt, ()) fun (_ : Tup Val []) =>
             .ret (.imm 0#32, ()))
           (.let_ (mkOp (.add i64) (.var p.fst, .imm 1#64, ())) fun p =>
            .jump Js_3.fst (.var p.fst, ())))
        afterLoop) .nil) fun Js => .jump Js.fst (.imm 0#64, ())

public theorem vg_deriv_check_zero_loop_wp {Γ : Env}
    (hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 wmem : List UInt8}
    {memBase : BitVec 64} {roOff nb tqOff tcnt : Nat}
    {mrkCur : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    {afterLoop : Expr Val Cont [i32]} {Q : Post [i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwlen : wmem.length = wmem0.length)
    (hwlt : wmem0.length < 2 ^ 32)
    (hpres : ∀ i < roOff + nb, wmem[i]? = wmem0[i]?)
    (htqEnd : tqOff + 4 * tcnt ≤ wmem0.length)
    (htqLt : ∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat < h.cur_vars.toNat)
    (hmrkLen : mrkCur.length = h.max_vars.toNat)
    (hmrkZeroOut : ∀ v < h.cur_vars.toNat,
      (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) → mrkCur[v]?.getD 0#8 = 0#8)
    (hmrkTail : ∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkCur[v]? = vs.mark[v]?)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Q (0#32, ()) m')
    (hAfter : ∀ (mAfter : Mem 64),
      mrkCur = vs.mark →
      (∀ v < h.cur_vars.toNat, mrkCur[v]?.getD 0#8 = 0#8) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) mAfter →
      wp Γ Q X afterLoop mAfter) :
    wp Γ Q X
      (vgDerivCheckZeroLoopExpr (memBase + BitVec.ofNat 64 tqOff) h.mark
        (BitVec.ofNat 64 tcnt) afterLoop) m := by
  have hcm := hx.bounds.dense.cur_vars_le
  have hmrk_len0 := hx.lens .mark preprocessArrs_has_mark
  change vs.mark.length = h.max_vars.toNat at hmrk_len0
  have hmrk0 := hx.inv.marks_clear.1
  let St : Type := { ti : Nat // ti ≤ tcnt ∧
    ∀ j < ti, mrkCur[(rdU32At wmem (tqOff + 4 * j)).toNat]?.getD 0#8 = 0#8 }
  unfold vgDerivCheckZeroLoopExpr
  refine wp_while_state1 (α := St) (fun st => BitVec.ofNat 64 st.1)
    (fun st => tcnt - st.1) (fun _ m' => m' = m) ?_ ?_
  · intro J hJ
    sym =>
      fsteps_nogrp
      ftactic => exact hJ ⟨0, Nat.zero_le _, fun _ hj => by omega⟩ m rfl
  · rintro J ⟨ti, htiLe, htiZero⟩ m' hmEq ih
    subst m'
    rw [Blocks.get_here]; dsimp only
    have htcnt_lt64 : tcnt < 2 ^ 64 := by omega
    have hti_lt64 : ti < 2 ^ 64 := by omega
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlt : ti < tcnt := by
            rw [Nat.mod_eq_of_lt hti_lt64, Nat.mod_eq_of_lt htcnt_lt64] at hc
            exact hc
          have haddr : (memBase + BitVec.ofNat 64 tqOff) + BitVec.ofNat 64 ti * 4#64 =
              memBase + BitVec.ofNat 64 (tqOff + 4 * ti) := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
            omega
          have hm_fold : (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆
              wasmMemBytes memBase wmem ⋆ R) m := by
            unfold SearchPrepMem FullHdr.At; exact hm
          have hld32 : loadVal m i32 ((memBase + BitVec.ofNat 64 tqOff) +
                BitVec.ofNat 64 ti * 4#64) =
              some (rdU32At wmem (tqOff + 4 * ti)) :=
            load_wmem_u32_at (R := SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ R)
              (by omega) (by omega) haddr (sep_cast hm_fold (by ac_rfl))
          let v32 := rdU32At wmem (tqOff + 4 * ti)
          have hv_lt_cv : v32.toNat < h.cur_vars.toNat := htqLt ti hlt
          have hv_lt_mv : v32.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hv_lt_cv hcm
          have hv64_lt : (v32.setWidth 64).toNat < mrkCur.length := by
            rw [BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (Nat.lt_trans v32.isLt (by decide)), hmrkLen]
            exact hv_lt_mv
          have hld8 : loadVal m i8 (h.mark + v32.setWidth 64) =
              some (mrkCur[v32.toNat]'(by omega)) :=
            searchPrepMem_load_mrk (hp := hp) (h := h) (ext := ext) (vs := vs)
              (mrkCur := mrkCur) (R := wasmMemBytes memBase wmem ⋆ R)
              hv64_lt (sep_cast hm_fold (by ac_rfl))
          rw [wp_load]
          refine ⟨v32, hld32, ?_⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [wp_load]
              refine ⟨mrkCur[v32.toNat]'(by omega), by simpa [v32] using hld8, ?_⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact vg_clear_marks_deriv_step hClr hx hwlen hpres (by omega) (by omega)
                      hmrkLen hmrkZeroOut hmrkTail htqLt hm_fold hFail
                · ftactic =>
                    have hz_bv : (mrkCur[v32.toNat]'(by omega)).setWidth 32 = 0#32 := by
                      simpa [v32] using hc
                    have hz8 : mrkCur[v32.toNat]'(by omega) = 0#8 := by
                      apply BitVec.eq_of_toNat_eq
                      have h := congrArg BitVec.toNat hz_bv
                      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
                      have h8lt : (mrkCur[v32.toNat]'(by omega)).toNat < 2 ^ 32 :=
                        Nat.lt_trans (BitVec.isLt _) (by decide)
                      simpa [Nat.mod_eq_of_lt h8lt] using h
                    have htiZero' : ∀ j < ti + 1,
                        mrkCur[(rdU32At wmem (tqOff + 4 * j)).toNat]?.getD 0#8 = 0#8 := by
                      intro j hj
                      by_cases hjeq : j = ti
                      · subst j
                        rw [List.getElem?_eq_getElem (by simpa [v32, hmrkLen] using hv_lt_mv),
                          Option.getD_some]
                        exact hz8
                      · exact htiZero j (by omega)
                    have hti_succ : BitVec.ofNat 64 ti + 1#64 = BitVec.ofNat 64 (ti + 1) := by
                      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
                    rw [hti_succ]
                    exact ih ⟨ti + 1, hlt, htiZero'⟩ m (by dsimp; omega) rfl
      · ftactic =>
          have hge : tcnt ≤ ti := by
            rw [Nat.mod_eq_of_lt hti_lt64, Nat.mod_eq_of_lt htcnt_lt64] at hc
            exact Nat.le_of_not_lt hc
          have hti_eq : ti = tcnt := Nat.le_antisymm htiLe hge
          subst ti
          have hzero_all : ∀ v < h.cur_vars.toNat, mrkCur[v]?.getD 0#8 = 0#8 := by
            intro v hv
            by_cases hex : ∃ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat = v
            · obtain ⟨j, hj, rfl⟩ := hex
              exact htiZero j hj
            · exact hmrkZeroOut v hv fun j hj heq => hex ⟨j, hj, heq⟩
          have hmrk_eq : mrkCur = vs.mark := by
            apply List.ext_getElem (by omega)
            intro v hv _
            have hlt_mv : v < h.max_vars.toNat := by omega
            have hs0 : vs.mark[v]?.getD 0#8 = 0#8 := hmrk0 v hlt_mv
            by_cases hcv : v < h.cur_vars.toNat
            · have hc0 := hzero_all v hcv
              rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hc0
              rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hs0
              exact hc0.trans hs0.symm
            · have htl := hmrkTail v (by omega) hlt_mv
              rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at htl
              exact Option.some.inj htl
          have hm_eq : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m := by
            have hset : vs.set .mark vs.mark = vs := by cases vs; rfl
            simpa [hmrk_eq, hset] using hm
          exact hAfter m hmrk_eq hzero_all hm_eq

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
