/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Containers.Src.RingBuf
public import LeanQbe.T.Std.Containers.Spec.RingBuf
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Std.Containers.Proofs.ExecKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# `C0RingBuf` WP Proofs, `ModuleOk`, `NativeProc`, `Spec6At` (`Std/Containers/Proofs/RingBuf.lean`)

Kernel-checked (`set_option framecalc.check true`, `<= std3`) weakest-precondition proofs for all
14 functions of `c0RingBufMod`, plus `c0RingBufMod_moduleOk`, `c0RingBufUnit`,
`c0RingBufExecProc` (`NativeProc`), and `c0RingFi6Spec6` (`Spec6At`).
Also exports shared byte/array/ops/`Spec6At` layout helpers reused by `Proofs.BinaryHeap`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.Containers.Proofs.RingBuf

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.Native
open LeanQbe.T.Std.Containers.Src.RingBuf
open LeanQbe.T.Std.Containers.Spec.ExecCommon
open LeanQbe.T.Std.Containers.Spec.RingBuf

/-! ## 1. Re-Exported Shared Byte, Opcode-Array, `loadBytes`, & `Spec6At` Layout Helpers -/

public theorem u64_ofNat_mul8_div8 {k : Nat} (hk : k < 2 ^ 61) :
    (BitVec.ofNat 64 k * 8#64).toNat / 8 = k :=
  ExecKit.u64_ofNat_mul8_div8 hk

public theorem list_getElem_eq_getElem! {α : Type _} [Inhabited α] (xs : List α)
    {i j : Nat} (hi : i < xs.length) (heq : i = j) :
    xs[i]'hi = xs[j]! :=
  ExecKit.list_getElem_eq_getElem! xs hi heq

public theorem bv64_mul8_ofNat_eq {k : Nat} (hk : 8 * k < 2 ^ 64) :
    BitVec.ofNat 64 k * 8#64 = BitVec.ofNat 64 (8 * k) :=
  ExecKit.bv64_mul8_ofNat_eq hk

public theorem bv64_add_ofNat_eq {a b : Nat} (hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  ExecKit.bv64_add_ofNat_eq hab

public theorem bv64_sub_ofNat_eq {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) :=
  ExecKit.bv64_sub_ofNat_eq hle ha

public theorem region_to_bytes_frame {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = n ∧ (bytes a bs ⋆ R) m :=
  ExecKit.region_to_bytes_frame hm

public theorem region_to_array64_frame {a : BitVec 64} (k : Nat) (hk : 8 * k < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region a (8 * k) ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ (array (t := i64) a xs ⋆ R) m :=
  ExecKit.region_to_array64_frame k hk hm

public theorem region8_to_cell64_frame {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 8 ⋆ R) m) :
    ∃ v : BitVec 64, (cell64 a v ⋆ R) m :=
  ExecKit.region8_to_cell64_frame hm

public theorem array64_split_idx (a : BitVec 64) (xs : List (BitVec 64))
    (k : Nat) (hk : k < xs.length) :
    array64 a xs =
      (cell64 (a + BitVec.ofNat 64 (8 * k)) xs[k] ⋆
        (array64 a (xs.take k) ⋆ array64 (a + BitVec.ofNat 64 (8 * k + 8)) (xs.drop (k + 1)))) :=
  ExecKit.array64_split_idx a xs k hk

public theorem array64_set_idx (a : BitVec 64) (xs : List (BitVec 64)) (v : BitVec 64)
    (k : Nat) (hk : k < xs.length) :
    array64 a (xs.set k v) =
      (cell64 (a + BitVec.ofNat 64 (8 * k)) v ⋆
        (array64 a (xs.take k) ⋆ array64 (a + BitVec.ofNat 64 (8 * k + 8)) (xs.drop (k + 1)))) :=
  ExecKit.array64_set_idx a xs v k hk

public theorem region8_to_cell64 {a : BitVec 64} {m : Mem 64} (hm : region a 8 m) :
    ∃ v : BitVec 64, cell64 a v m :=
  ExecKit.region8_to_cell64 hm

public theorem bytes_ext_eq {a : BitVec 64} {xs ys : List UInt8} {m : Mem 64}
    (hlen : xs.length = ys.length) (hfit : xs.length ≤ 2 ^ 64)
    (hx : bytes a xs m) (hy : bytes a ys m) : xs = ys :=
  ExecKit.bytes_ext_eq hlen hfit hx hy

public theorem loadBytes_of_byteArr_sep {a : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : bs.length < 2 ^ 64)
    (hm : (byteArr a bs ⋆ R) m) : m.loadBytes a bs.length = some bs :=
  ExecKit.loadBytes_of_byteArr_sep hfit hm

public theorem u64Le_eq_bytesOf1 (x : BitVec 64) :
    (List.range 8).map (fun i => UInt8.ofNat ((x >>> BitVec.ofNat 64 (8 * i)).toNat % 256)) =
      bytesOf (t := i64) [x] :=
  ExecKit.u64Le_eq_bytesOf1 x

public theorem array64_two_eq_byteArr_gen {enc : BitVec 64 → List UInt8}
    (henc : ∀ x, enc x =
      (List.range 8).map (fun i => UInt8.ofNat ((x >>> BitVec.ofNat 64 (8 * i)).toNat % 256)))
    (p a b : BitVec 64) :
    array (t := i64) p [a, b] = byteArr p (enc a ++ enc b) :=
  ExecKit.array64_two_eq_byteArr_gen henc p a b

public theorem opsBytes_as_array64_gen
    {enc : BitVec 64 → List UInt8}
    {dec : List UInt8 → Nat → BitVec 64}
    (henc : ∀ x, enc x =
      (List.range 8).map (fun i => UInt8.ofNat ((x >>> BitVec.ofNat 64 (8 * i)).toNat % 256)))
    (hdec : ∀ xs off, dec xs off =
      (List.range 8).foldl
        (fun acc i => acc |||
          (BitVec.ofNat 64 (xs.getD (off + i) 0).toNat <<< BitVec.ofNat 64 (8 * i)))
        0#64)
    (opsPtr : BitVec 64) (opsBytes : List UInt8)
    (hfit : opsBytes.length < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (byteArr opsPtr opsBytes ⋆ R) m) :
    ∃ opWords : List (BitVec 64),
      opWords.length = 2 * (opsBytes.length / 16) ∧
      (∀ oi, oi < opsBytes.length / 16 →
        opWords[2 * oi]! = dec opsBytes (16 * oi) ∧
        opWords[2 * oi + 1]! = dec opsBytes (16 * oi + 8)) ∧
      byteArr opsPtr opsBytes =
        (array (t := i64) opsPtr opWords ⋆
          byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
            (opsBytes.drop (16 * (opsBytes.length / 16)))) ∧
      (array (t := i64) opsPtr opWords ⋆
        byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
          (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R) m :=
  ExecKit.opsBytes_as_array64_gen henc hdec opsPtr opsBytes hfit hm

public theorem fi6_spec6_mem_split (bs1 bs2 : List UInt8) (n : Nat)
    (h16_2 : 16 ≤ bs2.length) (h16_n : 16 ≤ n)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    (byteArr FastInterp.p1 bs1 ⋆ region (FastInterp.p2 bs1.length) 16 ⋆
      region (FastInterp.p2 bs1.length + 16#64) (bs2.length - 16) ⋆
      region (FastInterp.po bs1.length bs2.length) 16 ⋆
      region (FastInterp.po bs1.length bs2.length + 16#64) (n - 16) ⋆ emp)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) :=
  ExecKit.fi6_spec6_mem_split bs1 bs2 n h16_2 h16_n hfit

/-! ## 2. `RingBuf.At` Frame Helpers & Primitives (`c0_ring_init` .. `c0_ring_pop_back`) -/

open ExecKit (bv64_toNat_of_lt61)

private theorem ringBuf_at_elim {pR pData : BitVec 64} {q : List (BitVec 64)} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (RingBuf.At pR pData q cap ⋆ R) m) :
    ∃ (head : Nat) (slots : List (BitVec 64)),
      RingBuf.Wf cap head q.length slots ∧
      q = ringView slots head q.length ∧
      (bytes pR ({ data := pData
                 , cap := BitVec.ofNat 64 cap
                 , head := BitVec.ofNat 64 head
                 , len := BitVec.ofNat 64 q.length } : C0RingBuf).toBytes ⋆
        array (t := i64) pData slots ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hun, hd, ⟨head, slots, hwf, hq, hm1⟩, hm2⟩
  exact ⟨head, slots, hwf, hq, sep_cast (sep_iff.mpr ⟨m1, m2, hun, hd, hm1, hm2⟩) (by ac_rfl)⟩

private theorem ringBuf_at_cell_elim {pR pData pOut oldOut : BitVec 64}
    {q : List (BitVec 64)} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (RingBuf.At pR pData q cap ⋆ cell64 pOut oldOut ⋆ R) m) :
    ∃ (head : Nat) (slots : List (BitVec 64)),
      RingBuf.Wf cap head q.length slots ∧
      q = ringView slots head q.length ∧
      (bytes pR ({ data := pData
                 , cap := BitVec.ofNat 64 cap
                 , head := BitVec.ofNat 64 head
                 , len := BitVec.ofNat 64 q.length } : C0RingBuf).toBytes ⋆
        array (t := i64) pData slots ⋆ cell64 pOut oldOut ⋆ R) m := by
  obtain ⟨head, slots, hwf, hq, hm1⟩ :=
    ringBuf_at_elim (R := cell64 pOut oldOut ⋆ R) (sep_cast hm (by ac_rfl))
  exact ⟨head, slots, hwf, hq, sep_cast hm1 (by ac_rfl)⟩

private theorem ringBuf_at_intro {pR pData : BitVec 64} {q : List (BitVec 64)} {cap head : Nat}
    {slots : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : RingBuf.Wf cap head q.length slots) (hq : q = ringView slots head q.length)
    (hm : (bytes pR ({ data := pData
                      , cap := BitVec.ofNat 64 cap
                      , head := BitVec.ofNat 64 head
                      , len := BitVec.ofNat 64 q.length } : C0RingBuf).toBytes ⋆
      array (t := i64) pData slots ⋆ R) m) :
    (RingBuf.At pR pData q cap ⋆ R) m := by
  have hm' :
      ((bytes pR ({ data := pData
                   , cap := BitVec.ofNat 64 cap
                   , head := BitVec.ofNat 64 head
                   , len := BitVec.ofNat 64 q.length } : C0RingBuf).toBytes ⋆
        array (t := i64) pData slots) ⋆ R) m :=
    sep_cast hm (by ac_rfl)
  rcases sep_iff.mp hm' with ⟨m1, m2, hun, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hun, hd, ⟨head, slots, hwf, hq, hm1⟩, hm2⟩

private theorem wf_head_lt {cap head len : Nat} {slots : List (BitVec 64)}
    (hwf : RingBuf.Wf cap head len slots) (hpos : 0 < cap) : head < cap := by
  have h := hwf.2.2.2
  rw [ite_eq_right (by omega)] at h
  exact h

theorem c0_ring_init_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_init.as) (m : Mem 64)
      (Q : Post c0_ring_init.rs) (X : XPost),
    c0RingInitSpec xs m Q X → Func.wp Γ c0_ring_init.body xs m Q X := by
  dsimp only [c0_ring_init]
  rintro ⟨pR, pData, cap, ⟨⟩⟩ m Q X hSpec
  dsimp only [c0RingInitSpec] at hSpec
  rcases hSpec with ⟨hlt61, hdr0, initSlots, R, hLen0, hInitLen, hm0, hQ⟩
  have hm_reg : (region pR C0RingBuf.sizeof ⋆ (array (t := i64) pData initSlots ⋆ R)) m := by
    have hm1 : (bytes pR hdr0 ⋆ (array (t := i64) pData initSlots ⋆ R)) m :=
      sep_cast hm0 (by ac_rfl)
    have h2 := sep_mono (fun _ h => bytes_to_region h) hm1
    rwa [hLen0] at h2
  obtain ⟨s0, hm_s0⟩ := C0RingBuf.of_region_frame hm_reg
  clear hm0 hm_reg
  have hcap_eq : BitVec.ofNat 64 cap.toNat = cap := by simp
  unfold Func.wp c0_ring_init_body
  sym =>
    fsteps
    ftactic =>
      refine ringBuf_at_intro (head := 0) (slots := initSlots)
        ⟨hlt61, hInitLen, Nat.zero_le _, by split <;> omega⟩ (by unfold ringView; simp) ?_
      rw [hcap_eq]; simp only [List.length_nil]; framecalc

theorem c0_ring_clear_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_clear.as) (m : Mem 64)
      (Q : Post c0_ring_clear.rs) (X : XPost),
    c0RingClearSpec xs m Q X → Func.wp Γ c0_ring_clear.body xs m Q X := by
  dsimp only [c0_ring_clear]
  rintro ⟨pR, ⟨⟩⟩ m Q X ⟨pData, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_elim hm_at
  unfold Func.wp c0_ring_clear_body
  sym =>
    fsteps
    ftactic =>
      refine ringBuf_at_intro (head := 0) (slots := slots)
        ⟨hwf.1, hwf.2.1, Nat.zero_le _, by split <;> omega⟩ (by unfold ringView; simp) ?_
      simp only [List.length_nil]; framecalc

theorem c0_ring_len_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_len.as) (m : Mem 64)
      (Q : Post c0_ring_len.rs) (X : XPost),
    c0RingLenSpec xs m Q X → Func.wp Γ c0_ring_len.body xs m Q X := by
  dsimp only [c0_ring_len]
  rintro ⟨pR, ⟨⟩⟩ m Q X ⟨pData, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_elim hm_at
  unfold Func.wp c0_ring_len_body
  sym =>
    fsteps
    ftactic => exact hm_at

theorem c0_ring_cap_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_cap.as) (m : Mem 64)
      (Q : Post c0_ring_cap.rs) (X : XPost),
    c0RingCapSpec xs m Q X → Func.wp Γ c0_ring_cap.body xs m Q X := by
  dsimp only [c0_ring_cap]
  rintro ⟨pR, ⟨⟩⟩ m Q X ⟨pData, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_elim hm_at
  unfold Func.wp c0_ring_cap_body
  sym =>
    fsteps
    ftactic => exact hm_at

theorem c0_ring_empty_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_empty.as) (m : Mem 64)
      (Q : Post c0_ring_empty.rs) (X : XPost),
    c0RingEmptySpec xs m Q X → Func.wp Γ c0_ring_empty.body xs m Q X := by
  dsimp only [c0_ring_empty]
  rintro ⟨pR, ⟨⟩⟩ m Q X ⟨pData, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_elim hm_at
  have hlen61 : q.length < 2 ^ 61 := by have := hwf.1; have := hwf.2.2.1; omega
  unfold Func.wp c0_ring_empty_body
  by_cases hemp : q.length = 0
  · simp only [hemp, beq_self_eq_true, ↓reduceIte] at hQ ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; have := hemp; rw [this] at *; omega)
        | exact hm_at
  · have hnz : BitVec.ofNat 64 q.length ≠ 0#64 := by
      intro h; apply hemp
      have ht := congrArg BitVec.toNat h
      rw [bv64_toNat_of_lt61 hlen61] at ht; exact ht
    simp only [mt beq_iff_eq.mp hemp, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; exact hnz ‹_›)
        | exact hm_at

theorem c0_ring_full_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_full.as) (m : Mem 64)
      (Q : Post c0_ring_full.rs) (X : XPost),
    c0RingFullSpec xs m Q X → Func.wp Γ c0_ring_full.body xs m Q X := by
  dsimp only [c0_ring_full]
  rintro ⟨pR, ⟨⟩⟩ m Q X ⟨pData, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_elim hm_at
  have hcap61 : cap < 2 ^ 61 := hwf.1
  have hlen61 : q.length < 2 ^ 61 := by have := hwf.2.2.1; omega
  unfold Func.wp c0_ring_full_body
  by_cases hfull : cap ≤ q.length
  · simp only [hfull, ↓reduceIte] at hQ ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; rw [bv64_toNat_of_lt61 hlen61, bv64_toNat_of_lt61 hcap61] at *; omega)
        | exact hm_at
  · simp only [hfull, ↓reduceIte] at hQ ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; rw [bv64_toNat_of_lt61 hlen61, bv64_toNat_of_lt61 hcap61] at *; omega)
        | exact hm_at

theorem c0_ring_push_back_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_push_back.as) (m : Mem 64)
      (Q : Post c0_ring_push_back.rs) (X : XPost),
    c0RingPushBackSpec xs m Q X → Func.wp Γ c0_ring_push_back.body xs m Q X := by
  dsimp only [c0_ring_push_back]
  rintro ⟨pR, val, ⟨⟩⟩ m Q X ⟨pData, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_elim hm_at
  have hcap61 : cap < 2 ^ 61 := hwf.1
  have hlen61 : q.length < 2 ^ 61 := by have := hwf.2.2.1; omega
  unfold Func.wp c0_ring_push_back_body
  by_cases hok : q.length < cap
  · dsimp only at hQ
    simp only [hok, ↓reduceIte] at hQ ⊢
    have hpos : 0 < cap := by omega
    have hhead : head < cap := wf_head_lt hwf hpos
    have hhead_s : head < slots.length := by rw [hwf.2.1]; exact hhead
    have hlen_s : q.length < slots.length := by rw [hwf.2.1]; exact hok
    have hphys_s : ringPhysIdx cap head q.length < slots.length := by
      rw [hwf.2.1]; exact ringPhysIdx_lt hhead hok
    have hrem_lt : cap - head < 2 ^ 61 := by omega
    have hrem_eq : BitVec.ofNat 64 cap - BitVec.ofNat 64 head = BitVec.ofNat 64 (cap - head) :=
      bv64_sub_ofNat_eq (by omega) (by omega)
    have hlen1_eq : BitVec.ofNat 64 q.length + 1#64 = BitVec.ofNat 64 (q.length + 1) :=
      bv64_add_ofNat_eq (by omega)
    rw [← array64_eq_array, array64_split_idx pData slots (ringPhysIdx cap head q.length) hphys_s]
      at hm
    have hpost : ∀ (off : BitVec 64) (m' : Mem 64),
        off = BitVec.ofNat 64 (8 * ringPhysIdx cap head q.length) →
        (bytes pR ({ data := pData, cap := BitVec.ofNat 64 cap, head := BitVec.ofNat 64 head,
                     len := BitVec.ofNat 64 q.length + 1#64 } : C0RingBuf).toBytes ⋆
          cell64 (pData + off) val ⋆
          array64 pData (slots.take (ringPhysIdx cap head q.length)) ⋆
          array64 (pData + BitVec.ofNat 64 (8 * ringPhysIdx cap head q.length + 8))
            (slots.drop (ringPhysIdx cap head q.length + 1)) ⋆ R) m' →
        (RingBuf.At pR pData (q ++ [val]) cap ⋆ R) m' := by
      intro off m' hoff hm'
      refine ringBuf_at_intro (head := head)
        (slots := slots.set (ringPhysIdx cap head q.length) val)
        ⟨hwf.1, by simp [hwf.2.1], by simp; omega, hwf.2.2.2⟩ ?_ ?_
      · rw [List.length_append, List.length_singleton]
        conv => lhs; rw [hq]
        have hpb := (ringView_push_back val hhead_s hlen_s).symm
        rwa [hwf.2.1] at hpb
      · simp only [List.length_append, List.length_singleton]
        rw [hlen1_eq, hoff] at hm'
        rw [← array64_eq_array,
          array64_set_idx pData slots val (ringPhysIdx cap head q.length) hphys_s]
        exact sep_cast hm' (by ac_rfl)
    have hmul_if :
        (if q.length < cap - head
          then BitVec.ofNat 64 head + BitVec.ofNat 64 q.length
          else BitVec.ofNat 64 q.length - BitVec.ofNat 64 (cap - head)) * 8#64 =
          BitVec.ofNat 64 (8 * ringPhysIdx cap head q.length) := by
      unfold ringPhysIdx
      split
      · rw [bv64_add_ofNat_eq (by omega), bv64_mul8_ofNat_eq (by omega)]
      · rw [bv64_sub_ofNat_eq (by omega) (by omega), bv64_mul8_ofNat_eq (by omega)]
    by_cases hrem : q.length < cap - head <;>
      simp only [hrem, ↓reduceIte] at hmul_if <;>
      rw [← hmul_if] at hm <;>
      (sym =>
        fsteps
        all_goals ftactic =>
          first
          | (exfalso; rw [bv64_toNat_of_lt61 hlen61, bv64_toNat_of_lt61 hcap61] at *; omega)
          | (exfalso; rw [hrem_eq, bv64_toNat_of_lt61 hlen61, bv64_toNat_of_lt61 hrem_lt] at *;
             omega)
          | (try simp only [hrem_eq] at *
             exact hpost _ _ hmul_if (by framecalc)))
  · dsimp only at hQ
    simp only [hok, ↓reduceIte] at hQ ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; rw [bv64_toNat_of_lt61 hlen61, bv64_toNat_of_lt61 hcap61] at *; omega)
        | exact hm_at

theorem c0_ring_pop_front_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_pop_front.as) (m : Mem 64)
      (Q : Post c0_ring_pop_front.rs) (X : XPost),
    c0RingPopFrontSpec xs m Q X → Func.wp Γ c0_ring_pop_front.body xs m Q X := by
  dsimp only [c0_ring_pop_front]
  rintro ⟨pR, pOut, ⟨⟩⟩ m Q X ⟨pData, oldOut, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_cell_elim hm_at
  have hcap61 : cap < 2 ^ 61 := hwf.1
  have hlen61 : q.length < 2 ^ 61 := by have := hwf.2.2.1; omega
  unfold Func.wp c0_ring_pop_front_body
  cases q with
  | nil =>
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; simp only [List.length_nil] at *; omega)
        | exact hm_at
  | cons v rest =>
    have hpos_len : 0 < (v :: rest).length := by simp
    have hpos_cap : 0 < cap := by have := hwf.2.2.1; simp only [List.length_cons] at *; omega
    have hhead : head < cap := wf_head_lt hwf hpos_cap
    have hhead_s : head < slots.length := by rw [hwf.2.1]; exact hhead
    have hlen_s : (v :: rest).length ≤ slots.length := by rw [hwf.2.1]; exact hwf.2.2.1
    have hpop := ringView_pop_front hhead_s hpos_len hlen_s
    have hv_eq : slots[head]'hhead_s = v := by
      have hp := hpop.2
      rw [list_getElem_eq_getElem! (ringView slots head (v :: rest).length) _ rfl, ← hq] at hp
      exact hp
    have hrest_eq : rest = ringView slots (ringNextHead cap head) rest.length := by
      have hr : (v :: rest).drop 1 = rest := rfl
      have hl : (v :: rest).length - 1 = rest.length := rfl
      rw [← hwf.2.1, ← hl, hpop.1, ← hq, hr]
    have hlen_sub : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by
      simpa using bv64_sub_ofNat_eq (a := rest.length + 1) (b := 1) (by omega) (by
        simp only [List.length_cons] at hlen61; omega)
    have hnh_eq : BitVec.ofNat 64 head + 1#64 = BitVec.ofNat 64 (head + 1) :=
      bv64_add_ofNat_eq (by omega)
    have hmul_eq : BitVec.ofNat 64 head * 8#64 = BitVec.ofNat 64 (8 * head) :=
      bv64_mul8_ofNat_eq (by omega)
    rw [← array64_eq_array, array64_split_idx pData slots head hhead_s, ← hmul_eq, hv_eq] at hm
    have hback := array64_split_idx pData slots head hhead_s
    rw [← hmul_eq, hv_eq] at hback
    have hlen_le : rest.length ≤ cap := by
      have h0 := hwf.2.2.1; simp only [List.length_cons] at h0; omega
    have hnh_lt : ringNextHead cap head < cap := by unfold ringNextHead; split <;> omega
    have hpost : ∀ (nhBv : BitVec 64) (m' : Mem 64),
        nhBv = BitVec.ofNat 64 (ringNextHead cap head) →
        (bytes pR ({ data := pData, cap := BitVec.ofNat 64 cap, head := nhBv,
                     len := BitVec.ofNat 64 (v :: rest).length - 1#64 } : C0RingBuf).toBytes ⋆
          cell64 pOut v ⋆ cell64 (pData + BitVec.ofNat 64 head * 8#64) v ⋆
          array64 pData (slots.take head) ⋆
          array64 (pData + BitVec.ofNat 64 (8 * head + 8)) (slots.drop (head + 1)) ⋆ R) m' →
        (RingBuf.At pR pData rest cap ⋆ cell64 pOut v ⋆ R) m' := by
      intro nhBv m' hnhBv hm'
      refine sep_cast (ringBuf_at_intro (head := ringNextHead cap head) (slots := slots)
        ⟨hwf.1, hwf.2.1, hlen_le, by rw [ite_eq_right (by omega)]; exact hnh_lt⟩
        hrest_eq (R := cell64 pOut v ⋆ R) ?_) (by ac_rfl)
      simp only [List.length_cons] at hm'
      rw [hnhBv, hlen_sub] at hm'
      rw [← array64_eq_array, hback]
      exact sep_cast hm' (by ac_rfl)
    have hnh_if :
        (if head + 1 < cap then BitVec.ofNat 64 head + 1#64 else 0#64) =
          BitVec.ofNat 64 (ringNextHead cap head) := by
      unfold ringNextHead
      split
      · exact hnh_eq
      · rfl
    by_cases hwrap : head + 1 < cap <;>
      simp only [hwrap, ↓reduceIte] at hnh_if <;>
      (sym =>
        fsteps
        all_goals ftactic =>
          first
          | (exfalso
             have ht := congrArg BitVec.toNat (‹_› : BitVec.ofNat 64 (v :: rest).length = 0#64)
             simp only [List.length_cons] at ht hlen61; rw [bv64_toNat_of_lt61 hlen61] at ht; omega)
          | (exfalso; rename_i hc
             rw [hnh_eq, bv64_toNat_of_lt61 (by omega), bv64_toNat_of_lt61 hcap61] at hc; omega)
          | exact hpost _ _ hnh_if (by framecalc))

theorem c0_ring_peek_front_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_peek_front.as) (m : Mem 64)
      (Q : Post c0_ring_peek_front.rs) (X : XPost),
    c0RingPeekFrontSpec xs m Q X → Func.wp Γ c0_ring_peek_front.body xs m Q X := by
  dsimp only [c0_ring_peek_front]
  rintro ⟨pR, pOut, ⟨⟩⟩ m Q X ⟨pData, oldOut, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_cell_elim hm_at
  have hcap61 : cap < 2 ^ 61 := hwf.1
  have hlen61 : q.length < 2 ^ 61 := by have := hwf.2.2.1; omega
  unfold Func.wp c0_ring_peek_front_body
  cases q with
  | nil =>
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; simp only [List.length_nil] at *; omega)
        | exact hm_at
  | cons v rest =>
    have hpos_cap : 0 < cap := by have := hwf.2.2.1; simp only [List.length_cons] at *; omega
    have hhead : head < cap := wf_head_lt hwf hpos_cap
    have hhead_s : head < slots.length := by rw [hwf.2.1]; exact hhead
    have hv_eq : slots[head]'hhead_s = v := by
      have hp := (ringView_pop_front hhead_s (Nat.zero_lt_succ _)
        (by rw [hwf.2.1]; exact hwf.2.2.1)).2
      rw [list_getElem_eq_getElem! (ringView slots head rest.length.succ) _ rfl] at hp
      have hq' : v :: rest = ringView slots head rest.length.succ := hq
      rw [← hq'] at hp
      exact hp
    have hmul_eq : BitVec.ofNat 64 head * 8#64 = BitVec.ofNat 64 (8 * head) :=
      bv64_mul8_ofNat_eq (by omega)
    rw [← array64_eq_array, array64_split_idx pData slots head hhead_s, ← hmul_eq, hv_eq] at hm
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso
           have ht := congrArg BitVec.toNat hc
           rw [bv64_toNat_of_lt61 hlen61, show (0 : BitVec 64).toNat = 0 from rfl] at ht
           simp only [List.length_cons] at ht
           omega)
        | (have hback := array64_split_idx pData slots head hhead_s
           rw [← hmul_eq, hv_eq] at hback
           refine sep_cast (ringBuf_at_intro (head := head) (slots := slots) hwf hq
             (R := cell64 pOut v ⋆ R) ?_) (by ac_rfl)
           rw [← array64_eq_array, hback]; framecalc)

theorem c0_ring_peek_at_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_peek_at.as) (m : Mem 64)
      (Q : Post c0_ring_peek_at.rs) (X : XPost),
    c0RingPeekAtSpec xs m Q X → Func.wp Γ c0_ring_peek_at.body xs m Q X := by
  dsimp only [c0_ring_peek_at]
  rintro ⟨pR, idx, pOut, ⟨⟩⟩ m Q X ⟨pData, oldOut, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_cell_elim hm_at
  have hcap61 : cap < 2 ^ 61 := hwf.1
  have hlen61 : q.length < 2 ^ 61 := by have := hwf.2.2.1; omega
  unfold Func.wp c0_ring_peek_at_body
  by_cases hidx : idx.toNat < q.length
  · simp only [hidx, ↓reduceDIte] at hQ ⊢
    have hpos_cap : 0 < cap := by have := hwf.2.2.1; omega
    have hhead : head < cap := wf_head_lt hwf hpos_cap
    have hhead_s : head < slots.length := by rw [hwf.2.1]; exact hhead
    have hlen_s : q.length ≤ slots.length := by rw [hwf.2.1]; exact hwf.2.2.1
    have hphys_s : ringPhysIdx cap head idx.toNat < slots.length := by
      rw [hwf.2.1]; exact ringPhysIdx_lt hhead (by have := hwf.2.2.1; omega)
    have hrem_lt : cap - head < 2 ^ 61 := by omega
    have hrem_eq : BitVec.ofNat 64 cap - BitVec.ofNat 64 head = BitVec.ofNat 64 (cap - head) :=
      bv64_sub_ofNat_eq (by omega) (by omega)
    have hv_eq : slots[ringPhysIdx cap head idx.toNat]'hphys_s = q[idx.toNat]'hidx := by
      have hp := ringView_peek_at hhead_s hidx hlen_s
      rw [list_getElem_eq_getElem! slots _ (by rw [hwf.2.1]),
        list_getElem_eq_getElem! (ringView slots head q.length) _ rfl, ← hq,
        ← list_getElem_eq_getElem! q hidx rfl,
        ← list_getElem_eq_getElem! slots hphys_s rfl] at hp
      exact hp
    have hidx_eq : BitVec.ofNat 64 idx.toNat = idx := by simp
    rw [← array64_eq_array, array64_split_idx pData slots (ringPhysIdx cap head idx.toNat) hphys_s,
      hv_eq] at hm
    have hpost : ∀ (off : BitVec 64) (m' : Mem 64),
        off = BitVec.ofNat 64 (8 * ringPhysIdx cap head idx.toNat) →
        (bytes pR ({ data := pData, cap := BitVec.ofNat 64 cap, head := BitVec.ofNat 64 head,
                     len := BitVec.ofNat 64 q.length } : C0RingBuf).toBytes ⋆
          cell64 pOut (q[idx.toNat]'hidx) ⋆
          cell64 (pData + off) (q[idx.toNat]'hidx) ⋆
          array64 pData (slots.take (ringPhysIdx cap head idx.toNat)) ⋆
          array64 (pData + BitVec.ofNat 64 (8 * ringPhysIdx cap head idx.toNat + 8))
            (slots.drop (ringPhysIdx cap head idx.toNat + 1)) ⋆ R) m' →
        (RingBuf.At pR pData q cap ⋆ cell64 pOut (q[idx.toNat]'hidx) ⋆ R) m' := by
      intro off m' hoff hm'
      have hback := array64_split_idx pData slots (ringPhysIdx cap head idx.toNat) hphys_s
      rw [hv_eq] at hback
      rw [hoff] at hm'
      refine sep_cast (ringBuf_at_intro hwf hq
        (R := cell64 pOut (q[idx.toNat]'hidx) ⋆ R) ?_) (by ac_rfl)
      rw [← array64_eq_array, hback]
      exact sep_cast hm' (by ac_rfl)
    have hmul_if :
        (if idx.toNat < cap - head
          then BitVec.ofNat 64 head + idx
          else idx - BitVec.ofNat 64 (cap - head)) * 8#64 =
          BitVec.ofNat 64 (8 * ringPhysIdx cap head idx.toNat) := by
      unfold ringPhysIdx
      split
      · conv => lhs; rw [← hidx_eq, bv64_add_ofNat_eq (by omega), bv64_mul8_ofNat_eq (by omega)]
      · conv => lhs; rw [← hidx_eq, bv64_sub_ofNat_eq (by omega) (by omega),
          bv64_mul8_ofNat_eq (by omega)]
    by_cases hrem : idx.toNat < cap - head <;>
      simp only [hrem, ↓reduceIte] at hmul_if <;>
      rw [← hmul_if] at hm <;>
      (sym =>
        fsteps
        all_goals ftactic =>
          first
          | (exfalso; rw [bv64_toNat_of_lt61 hlen61] at *; omega)
          | (exfalso; rw [hrem_eq, bv64_toNat_of_lt61 hrem_lt] at *; omega)
          | (try simp only [hrem_eq] at *
             exact hpost _ _ hmul_if (by framecalc)))
  · simp only [hidx, ↓reduceDIte] at hQ ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; rw [bv64_toNat_of_lt61 hlen61] at *; omega)
        | exact hm_at

theorem c0_ring_push_front_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_push_front.as) (m : Mem 64)
      (Q : Post c0_ring_push_front.rs) (X : XPost),
    c0RingPushFrontSpec xs m Q X → Func.wp Γ c0_ring_push_front.body xs m Q X := by
  dsimp only [c0_ring_push_front]
  rintro ⟨pR, val, ⟨⟩⟩ m Q X ⟨pData, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_elim hm_at
  have hcap61 : cap < 2 ^ 61 := hwf.1
  have hlen61 : q.length < 2 ^ 61 := by have := hwf.2.2.1; omega
  unfold Func.wp c0_ring_push_front_body
  by_cases hok : q.length < cap
  · dsimp only at hQ
    simp only [hok, ↓reduceIte] at hQ ⊢
    have hpos : 0 < cap := by omega
    have hhead : head < cap := wf_head_lt hwf hpos
    have hhead_s : head < slots.length := by rw [hwf.2.1]; exact hhead
    have hlen_s : q.length < slots.length := by rw [hwf.2.1]; exact hok
    have hprev_lt : ringPrevHead cap head < cap := by unfold ringPrevHead; split <;> omega
    have hprev_s : ringPrevHead cap head < slots.length := by rw [hwf.2.1]; exact hprev_lt
    have hlen1_eq : BitVec.ofNat 64 q.length + 1#64 = BitVec.ofNat 64 (q.length + 1) :=
      bv64_add_ofNat_eq (by omega)
    rw [← array64_eq_array, array64_split_idx pData slots (ringPrevHead cap head) hprev_s] at hm
    have hpost : ∀ (nhBv off : BitVec 64) (m' : Mem 64),
        nhBv = BitVec.ofNat 64 (ringPrevHead cap head) →
        off = BitVec.ofNat 64 (8 * ringPrevHead cap head) →
        (bytes pR ({ data := pData, cap := BitVec.ofNat 64 cap, head := nhBv,
                     len := BitVec.ofNat 64 q.length + 1#64 } : C0RingBuf).toBytes ⋆
          cell64 (pData + off) val ⋆
          array64 pData (slots.take (ringPrevHead cap head)) ⋆
          array64 (pData + BitVec.ofNat 64 (8 * ringPrevHead cap head + 8))
            (slots.drop (ringPrevHead cap head + 1)) ⋆ R) m' →
        (RingBuf.At pR pData (val :: q) cap ⋆ R) m' := by
      intro nhBv off m' hnhBv hoff hm'
      refine ringBuf_at_intro (head := ringPrevHead cap head)
        (slots := slots.set (ringPrevHead cap head) val)
        ⟨hwf.1, by simp [hwf.2.1], by simp; omega,
          by rw [ite_eq_right (by omega)]; exact hprev_lt⟩ ?_ ?_
      · rw [List.length_cons]
        conv => lhs; rw [hq]
        have hpf := (ringView_push_front val hhead_s hlen_s).symm
        rwa [hwf.2.1] at hpf
      · simp only [List.length_cons]
        rw [hlen1_eq, hnhBv, hoff] at hm'
        rw [← array64_eq_array,
          array64_set_idx pData slots val (ringPrevHead cap head) hprev_s]
        exact sep_cast hm' (by ac_rfl)
    have hprev_if :
        (if head = 0 then BitVec.ofNat 64 cap - 1#64 else BitVec.ofNat 64 head - 1#64) =
          BitVec.ofNat 64 (ringPrevHead cap head) := by
      unfold ringPrevHead
      split <;> exact bv64_sub_ofNat_eq (by omega) (by omega)
    have hmul_if :
        (if head = 0 then BitVec.ofNat 64 cap - 1#64 else BitVec.ofNat 64 head - 1#64) * 8#64 =
          BitVec.ofNat 64 (8 * ringPrevHead cap head) := by
      rw [hprev_if, bv64_mul8_ofNat_eq (by omega)]
    by_cases h0 : head = 0
    · rw [ite_eq_left h0] at hprev_if hmul_if
      rw [← hmul_if] at hm
      sym =>
        fsteps
        all_goals ftactic =>
          first
          | (exfalso; rw [bv64_toNat_of_lt61 hlen61, bv64_toNat_of_lt61 hcap61] at *; omega)
          | (exfalso; simp only [h0, BitVec.ofNat_zero] at *; exact absurd rfl ‹_›)
          | exact hpost _ _ _ hprev_if hmul_if (by framecalc)
    · rw [ite_eq_right h0] at hprev_if hmul_if
      rw [← hmul_if] at hm
      sym =>
        fsteps
        all_goals ftactic =>
          first
          | (exfalso; rw [bv64_toNat_of_lt61 hlen61, bv64_toNat_of_lt61 hcap61] at *; omega)
          | (exfalso; have ht := congrArg BitVec.toNat ‹_›
             rw [bv64_toNat_of_lt61 (by omega)] at ht; exact h0 ht)
          | exact hpost _ _ _ hprev_if hmul_if (by framecalc)
  · simp only [hok, ↓reduceIte] at hQ ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; rw [bv64_toNat_of_lt61 hlen61, bv64_toNat_of_lt61 hcap61] at *; omega)
        | exact hm_at

theorem c0_ring_pop_back_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_ring_pop_back.as) (m : Mem 64)
      (Q : Post c0_ring_pop_back.rs) (X : XPost),
    c0RingPopBackSpec xs m Q X → Func.wp Γ c0_ring_pop_back.body xs m Q X := by
  dsimp only [c0_ring_pop_back]
  rintro ⟨pR, pOut, ⟨⟩⟩ m Q X ⟨pData, oldOut, q, cap, R, hm_at, hQ⟩
  obtain ⟨head, slots, hwf, hq, hm⟩ := ringBuf_at_cell_elim hm_at
  have hcap61 : cap < 2 ^ 61 := hwf.1
  have hlen61 : q.length < 2 ^ 61 := by have := hwf.2.2.1; omega
  unfold Func.wp c0_ring_pop_back_body
  by_cases hpos : 0 < q.length
  · simp only [hpos, ↓reduceDIte] at hQ ⊢
    have hpos_cap : 0 < cap := by have := hwf.2.2.1; omega
    have hhead : head < cap := wf_head_lt hwf hpos_cap
    have hhead_s : head < slots.length := by rw [hwf.2.1]; exact hhead
    have hlen_s : q.length ≤ slots.length := by rw [hwf.2.1]; exact hwf.2.2.1
    have hphys_s : ringPhysIdx cap head (q.length - 1) < slots.length := by
      rw [hwf.2.1]; exact ringPhysIdx_lt hhead (by have := hwf.2.2.1; omega)
    have hpb := ringView_pop_back hhead_s hpos hlen_s
    have hv_eq : slots[ringPhysIdx cap head (q.length - 1)]'hphys_s =
        q[q.length - 1]'(by omega) := by
      have hp := hpb.2
      rw [list_getElem_eq_getElem! slots _ (by rw [hwf.2.1]),
        list_getElem_eq_getElem! (ringView slots head q.length) _ rfl, ← hq,
        ← list_getElem_eq_getElem! q (by omega) rfl,
        ← list_getElem_eq_getElem! slots hphys_s rfl] at hp
      exact hp
    have hdrop_len : q.dropLast.length = q.length - 1 := by simp [List.length_dropLast]
    have hdrop_eq : q.dropLast = ringView slots head q.dropLast.length := by
      rw [hdrop_len]; conv => lhs; rw [hq]
      exact hpb.1.symm
    have hrem_lt : cap - head < 2 ^ 61 := by omega
    have hrem_eq : BitVec.ofNat 64 cap - BitVec.ofNat 64 head = BitVec.ofNat 64 (cap - head) :=
      bv64_sub_ofNat_eq (by omega) (by omega)
    have hlast_eq : BitVec.ofNat 64 q.length - 1#64 = BitVec.ofNat 64 (q.length - 1) :=
      bv64_sub_ofNat_eq (a := q.length) (b := 1) (by omega) (by omega)
    rw [← array64_eq_array, array64_split_idx pData slots (ringPhysIdx cap head (q.length - 1))
        hphys_s, hv_eq] at hm
    have hq_le_cap : q.length ≤ cap := hwf.2.2.1
    have hpost : ∀ (off : BitVec 64) (m' : Mem 64),
        off = BitVec.ofNat 64 (8 * ringPhysIdx cap head (q.length - 1)) →
        (bytes pR ({ data := pData, cap := BitVec.ofNat 64 cap, head := BitVec.ofNat 64 head,
                     len := BitVec.ofNat 64 q.length - 1#64 } : C0RingBuf).toBytes ⋆
          cell64 pOut (q[q.length - 1]'(by omega)) ⋆
          cell64 (pData + off) (q[q.length - 1]'(by omega)) ⋆
          array64 pData (slots.take (ringPhysIdx cap head (q.length - 1))) ⋆
          array64 (pData + BitVec.ofNat 64 (8 * ringPhysIdx cap head (q.length - 1) + 8))
            (slots.drop (ringPhysIdx cap head (q.length - 1) + 1)) ⋆ R) m' →
        (RingBuf.At pR pData q.dropLast cap ⋆
          cell64 pOut (q[q.length - 1]'(by omega)) ⋆ R) m' := by
      intro off m' hoff hm'
      have hback := array64_split_idx pData slots (ringPhysIdx cap head (q.length - 1)) hphys_s
      rw [hv_eq] at hback
      rw [hlast_eq, hoff] at hm'
      refine sep_cast (ringBuf_at_intro (head := head) (slots := slots)
        ⟨hwf.1, hwf.2.1, by rw [hdrop_len]; omega, hwf.2.2.2⟩ hdrop_eq
        (R := cell64 pOut (q[q.length - 1]'(by omega)) ⋆ R) ?_) (by ac_rfl)
      simp only [hdrop_len]
      rw [← array64_eq_array, hback]
      exact sep_cast hm' (by ac_rfl)
    have hmul_if :
        (if q.length - 1 < cap - head
          then BitVec.ofNat 64 head + BitVec.ofNat 64 (q.length - 1)
          else BitVec.ofNat 64 (q.length - 1) - BitVec.ofNat 64 (cap - head)) * 8#64 =
          BitVec.ofNat 64 (8 * ringPhysIdx cap head (q.length - 1)) := by
      unfold ringPhysIdx
      by_cases hrem' : q.length - 1 < cap - head
      · simp only [hrem', ↓reduceIte]
        rw [bv64_add_ofNat_eq (by omega), bv64_mul8_ofNat_eq (by omega)]
      · simp only [hrem', ↓reduceIte]
        rw [bv64_sub_ofNat_eq (by omega) (by omega), bv64_mul8_ofNat_eq (by omega)]
    by_cases hrem : q.length - 1 < cap - head <;>
      simp only [hrem, ↓reduceIte] at hmul_if <;>
      rw [← hmul_if] at hm <;>
      (sym =>
        fsteps
        all_goals ftactic =>
          first
          | (exfalso; have ht := congrArg BitVec.toNat ‹_›
             rw [bv64_toNat_of_lt61 hlen61] at ht; omega)
          | (exfalso; rw [hlast_eq, hrem_eq, bv64_toNat_of_lt61 (by omega),
               bv64_toNat_of_lt61 hrem_lt] at *; omega)
          | (try simp only [hlast_eq, hrem_eq] at *
             exact hpost _ _ hmul_if (by framecalc)))
  · have hnil : q = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp only [List.length_nil, show ¬ (0 < 0) by omega, ↓reduceDIte] at hQ ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; simp only [List.length_nil] at *; omega)
        | exact hm_at

/-! ## 3. Driver Step, Loop, `fi6`, Certificate, `NativeProc`, & `Spec6At` -/

private abbrev execPrefix (ops : List (BitVec 64 × BitVec 64)) (k : Nat) :
    BitVec 64 × List (BitVec 64) :=
  ExecKit.execPrefixGen [] (fun q c a => ringExecStep q 64 c a) ops k

private theorem execRingLoop_eq_prefix (ops : List (BitVec 64 × BitVec 64)) :
    execRingLoop ops 0 0#64 [] = execPrefix ops ops.length :=
  ExecKit.execLoopGen_eq_prefix [] (fun q c a => ringExecStep q 64 c a) execRingLoop
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) ops

private theorem ringExecStep_len {q : List (BitVec 64)} (hq : q.length ≤ 64)
    (code arg : BitVec 64) :
    (ringExecStep q 64 code arg).1.length ≤ 64 := by
  unfold ringExecStep
  by_cases c0 : code == 0#64
  · rw [ite_eq_left c0]; split <;> simp <;> omega
  · rw [ite_eq_right c0]
    by_cases c1 : code == 1#64
    · rw [ite_eq_left c1]; cases q <;> simp at hq ⊢ <;> omega
    · rw [ite_eq_right c1]
      by_cases c2 : code == 2#64
      · rw [ite_eq_left c2]; split <;> simp <;> omega
      · rw [ite_eq_right c2]
        by_cases c3 : code == 3#64
        · rw [ite_eq_left c3]
          have hlen : q.reverse.length = q.length := List.length_reverse
          cases hrev : q.reverse with
          | nil => simp
          | cons v rest =>
            simp only [List.length_reverse]
            rw [hrev, List.length_cons] at hlen
            omega
        · rw [ite_eq_right c3]
          by_cases c4 : code == 4#64
          · rw [ite_eq_left c4]; cases q <;> simp at hq ⊢ <;> omega
          · rw [ite_eq_right c4]
            by_cases c5 : code == 5#64
            · rw [ite_eq_left c5]; split <;> simp <;> omega
            · rw [ite_eq_right c5]
              by_cases c6 : code == 6#64
              · rw [ite_eq_left c6]; simp
              · rw [ite_eq_right c6]; exact hq

private theorem execPrefix_len (ops : List (BitVec 64 × BitVec 64)) (k : Nat) :
    (execPrefix ops k).2.length ≤ 64 :=
  ExecKit.execPrefixGen_inv (fun q => q.length ≤ 64) [] (fun q c a => ringExecStep q 64 c a)
    (Nat.zero_le _) (fun _ c a h => ringExecStep_len h c a) ops k

private theorem c0_ring_exec_step_wp (Γ : Env)
    (hPushB : Γ.Has "c0_ring_push_back" c0RingPushBackSpec)
    (hPopF : Γ.Has "c0_ring_pop_front" c0RingPopFrontSpec)
    (hPushF : Γ.Has "c0_ring_push_front" c0RingPushFrontSpec)
    (hPopB : Γ.Has "c0_ring_pop_back" c0RingPopBackSpec)
    (hPeekF : Γ.Has "c0_ring_peek_front" c0RingPeekFrontSpec)
    (hPeekA : Γ.Has "c0_ring_peek_at" c0RingPeekAtSpec)
    (hClear : Γ.Has "c0_ring_clear" c0RingClearSpec)
    (hEmpty : Γ.Has "c0_ring_empty" c0RingEmptySpec)
    (hFull : Γ.Has "c0_ring_full" c0RingFullSpec)
    (hLen : Γ.Has "c0_ring_len" c0RingLenSpec)
    (pR pData pTmp code arg tmpVal : BitVec 64) (q : List (BitVec 64)) (_hq64 : q.length ≤ 64)
    (R : Mem 64 → Prop) (m : Mem 64) {rs : List Ty} (Q : Post rs) (X : XPost) (J : Cont [i64])
    (hm : (RingBuf.At pR pData q 64 ⋆ cell64 pTmp tmpVal ⋆ R) m)
    (hQ : ∀ (m' : Mem 64) (t' : BitVec 64),
      let st := ringExecStep q 64 code arg
      (RingBuf.At pR pData st.1 64 ⋆ cell64 pTmp t' ⋆ R) m' → J (st.2, ()) m') :
    wp Γ Q X
      (.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp), (Arg.var code, Arg.imm 0, ())⟩ fun p =>
        .jnz (Arg.var p.fst)
          (.call "c0_ring_push_back" (as := [i64, i64]) (bs := [i64])
            (Arg.var pR, Arg.var arg, ()) fun r => .jump J (Arg.var r.fst, ()))
          (.group (fun _ =>
              Blocks.cons (fun (p : Tup Val [i64]) => .jump J (Arg.var p.fst, ())) Blocks.nil)
            fun Js =>
            .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp), (Arg.var code, Arg.imm 1, ())⟩
              fun p =>
              .jnz (Arg.var p.fst)
                (.store (Arg.imm (t := i64) 0) (Arg.var pTmp)
                  (.call "c0_ring_pop_front" (as := [i64, i64]) (bs := [i64])
                    (Arg.var pR, Arg.var pTmp, ()) fun ok =>
                    .load i64 (Arg.var pTmp) fun tv =>
                      .let_ ⟨OpCode.mul i64, (Arg.var tv, Arg.imm 3, ())⟩ fun pm =>
                        .let_ ⟨OpCode.xor i64, (Arg.var ok.fst, Arg.var pm.fst, ())⟩ fun px =>
                          .jump Js.fst (Arg.var px.fst, ())))
                (.group (fun _ =>
                    Blocks.cons (fun (p : Tup Val [i64]) => .jump Js.fst (Arg.var p.fst, ()))
                      Blocks.nil) fun Js =>
                  .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                      (Arg.var code, Arg.imm 2, ())⟩ fun p =>
                    .jnz (Arg.var p.fst)
                      (.call "c0_ring_push_front" (as := [i64, i64]) (bs := [i64])
                        (Arg.var pR, Arg.var arg, ()) fun r => .jump Js.fst (Arg.var r.fst, ()))
                      (.group (fun _ =>
                          Blocks.cons (fun (p : Tup Val [i64]) =>
                            .jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                        .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                            (Arg.var code, Arg.imm 3, ())⟩ fun p =>
                          .jnz (Arg.var p.fst)
                            (.store (Arg.imm (t := i64) 0) (Arg.var pTmp)
                              (.call "c0_ring_pop_back" (as := [i64, i64]) (bs := [i64])
                                (Arg.var pR, Arg.var pTmp, ()) fun ok =>
                                .load i64 (Arg.var pTmp) fun tv =>
                                  .let_ ⟨OpCode.mul i64, (Arg.var tv, Arg.imm 5, ())⟩ fun pm =>
                                    .let_ ⟨OpCode.xor i64, (Arg.var ok.fst, Arg.var pm.fst, ())⟩
                                      fun px => .jump Js.fst (Arg.var px.fst, ())))
                            (.group (fun _ =>
                                Blocks.cons (fun (p : Tup Val [i64]) =>
                                  .jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                              .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                                  (Arg.var code, Arg.imm 4, ())⟩ fun p =>
                                .jnz (Arg.var p.fst)
                                  (.store (Arg.imm (t := i64) 0) (Arg.var pTmp)
                                    (.call "c0_ring_peek_front" (as := [i64, i64]) (bs := [i64])
                                      (Arg.var pR, Arg.var pTmp, ()) fun ok =>
                                      .load i64 (Arg.var pTmp) fun tv =>
                                        .let_ ⟨OpCode.mul i64, (Arg.var tv, Arg.imm 7, ())⟩
                                          fun pm =>
                                          .let_ ⟨OpCode.xor i64,
                                              (Arg.var ok.fst, Arg.var pm.fst, ())⟩ fun px =>
                                            .jump Js.fst (Arg.var px.fst, ())))
                                  (.group (fun _ =>
                                      Blocks.cons (fun (p : Tup Val [i64]) =>
                                        .jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                                    .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                                        (Arg.var code, Arg.imm 5, ())⟩ fun p =>
                                      .jnz (Arg.var p.fst)
                                        (.store (Arg.imm (t := i64) 0) (Arg.var pTmp)
                                          (.call "c0_ring_peek_at" (as := [i64, i64, i64])
                                            (bs := [i64])
                                            (Arg.var pR, Arg.var arg, Arg.var pTmp, ()) fun ok =>
                                            .load i64 (Arg.var pTmp) fun tv =>
                                              .let_ ⟨OpCode.mul i64,
                                                  (Arg.var tv, Arg.imm 11, ())⟩ fun pm =>
                                                .let_ ⟨OpCode.xor i64,
                                                    (Arg.var ok.fst, Arg.var pm.fst, ())⟩ fun px =>
                                                  .jump Js.fst (Arg.var px.fst, ())))
                                        (.group (fun _ =>
                                            Blocks.cons (fun (p : Tup Val [i64]) =>
                                              .jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
                                            fun Js =>
                                          .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                                              (Arg.var code, Arg.imm 6, ())⟩ fun p =>
                                            .jnz (Arg.var p.fst)
                                              (.call "c0_ring_clear" (as := [i64]) (bs := [])
                                                (Arg.var pR, ()) fun _ =>
                                                .jump Js.fst (Arg.imm 1, ()))
                                              (.call "c0_ring_empty" (as := [i64]) (bs := [i64])
                                                (Arg.var pR, ()) fun e =>
                                                .call "c0_ring_full" (as := [i64]) (bs := [i64])
                                                  (Arg.var pR, ()) fun fl =>
                                                  .call "c0_ring_len" (as := [i64]) (bs := [i64])
                                                    (Arg.var pR, ()) fun ln =>
                                                    .let_ ⟨OpCode.shl i64,
                                                        (Arg.var e.fst, Arg.imm 32, ())⟩ fun s1 =>
                                                      .let_ ⟨OpCode.xor i64,
                                                          (Arg.var ln.fst, Arg.var s1.fst, ())⟩
                                                          fun x1 =>
                                                        .let_ ⟨OpCode.shl i64,
                                                            (Arg.var fl.fst, Arg.imm 33, ())⟩
                                                            fun s2 =>
                                                          .let_ ⟨OpCode.xor i64,
                                                              (Arg.var x1.fst, Arg.var s2.fst, ())⟩
                                                              fun x2 =>
                                                            .jump Js.fst
                                                              (Arg.var x2.fst, ())))))))))
      m := by
  let R1 := cell64 pTmp tmpVal ⋆ R
  have hm1_top : (RingBuf.At pR pData q 64 ⋆ R1) m := sep_cast hm (by dsimp only [R1]; ac_rfl)
  by_cases h0 : code = 0#64
  · subst h0; simp only [ringExecStep, beq_self_eq_true, ↓reduceIte] at hQ ⊢
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hPushB; dsimp only [vals, Arg.val, c0RingPushBackSpec]
      refine ⟨pData, q, 64, R1, hm1_top, fun m' hm' => ?_⟩
      by_cases hcap : q.length < 64 <;> simp only [hcap, ↓reduceIte] at hm' hQ ⊢ <;>
        (rw [wp_jump]; exact hQ m' tmpVal (sep_cast hm' (by dsimp [R1]; ac_rfl)))
  · by_cases h1 : code = 1#64
    · subst h1
      simp only [ringExecStep, show (1#64 == 0#64) = false by decide, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte] at hQ ⊢
      sym =>
        fsteps
        ftactic =>
          apply wp_call_of_spec; apply hPopF; dsimp only [vals, Arg.val, c0RingPopFrontSpec]
          rename_i m1 hm1
          refine ⟨pData, 0#64, q, 64, R, sep_cast hm1 (by ac_rfl), fun m2 => ?_⟩
          cases q with
          | nil =>
            intro hm2
            sym => fsteps; ftactic => exact hQ m2 0#64 (sep_cast hm2 (by ac_rfl))
          | cons v rest =>
            intro hm2
            sym => fsteps; ftactic => exact hQ m2 v (sep_cast hm2 (by ac_rfl))
    · by_cases h2 : code = 2#64
      · subst h2
        simp only [ringExecStep, show (2#64 == 0#64) = false by decide,
          show (2#64 == 1#64) = false by decide, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte] at hQ ⊢
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hPushF; dsimp only [vals, Arg.val, c0RingPushFrontSpec]
          refine ⟨pData, q, 64, R1, hm1_top, fun m' hm' => ?_⟩
          by_cases hcap : q.length < 64 <;> simp only [hcap, ↓reduceIte] at hm' hQ ⊢ <;>
            (sym => fsteps; ftactic => exact hQ m' tmpVal (sep_cast hm' (by dsimp [R1]; ac_rfl)))
      · by_cases h3 : code = 3#64
        · subst h3
          simp only [ringExecStep, show (3#64 == 0#64) = false by decide,
            show (3#64 == 1#64) = false by decide, show (3#64 == 2#64) = false by decide,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
          sym =>
            fsteps
            ftactic =>
              apply wp_call_of_spec; apply hPopB; dsimp only [vals, Arg.val, c0RingPopBackSpec]
              rename_i m1 hm1
              refine ⟨pData, 0#64, q, 64, R, sep_cast hm1 (by ac_rfl), fun m2 => ?_⟩
              rcases hrev : q.reverse with _ | ⟨v, rest⟩
              · have hq0 : q = [] := List.reverse_eq_nil_iff.mp hrev
                subst hq0
                simp only [List.length_nil, Nat.lt_irrefl, ↓reduceDIte, List.reverse_nil] at hQ ⊢
                intro hm2
                sym => fsteps; ftactic => exact hQ m2 0#64 (sep_cast hm2 (by ac_rfl))
              · have hq_eq : q = rest.reverse ++ [v] := by
                  simpa [List.reverse_cons] using congrArg List.reverse hrev
                have hpos : 0 < q.length := by rw [hq_eq]; simp
                have hdrop : q.dropLast = rest.reverse := by
                  rw [hq_eq, List.dropLast_append_of_ne_nil (by simp),
                    List.dropLast_singleton, List.append_nil]
                have hlast : q[q.length - 1] = v := by
                  simp only [hq_eq, List.length_append, List.length_singleton, Nat.add_sub_cancel,
                    List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                    List.getElem_singleton]
                simp only [hpos, ↓reduceDIte, hdrop, hlast, hrev] at hQ ⊢
                intro hm2
                sym => fsteps; ftactic => exact hQ m2 v (sep_cast hm2 (by ac_rfl))
        · by_cases h4 : code = 4#64
          · subst h4
            simp only [ringExecStep, show (4#64 == 0#64) = false by decide,
              show (4#64 == 1#64) = false by decide, show (4#64 == 2#64) = false by decide,
              show (4#64 == 3#64) = false by decide, beq_self_eq_true, Bool.false_eq_true,
              ↓reduceIte] at hQ ⊢
            sym =>
              fsteps
              ftactic =>
                apply wp_call_of_spec; apply hPeekF; dsimp only [vals, Arg.val, c0RingPeekFrontSpec]
                rename_i m1 hm1
                refine ⟨pData, 0#64, q, 64, R, sep_cast hm1 (by ac_rfl), fun m2 => ?_⟩
                cases q with
                | nil =>
                  intro hm2; sym => fsteps; ftactic => exact hQ m2 0#64 (sep_cast hm2 (by ac_rfl))
                | cons v rest =>
                  intro hm2; sym => fsteps; ftactic => exact hQ m2 v (sep_cast hm2 (by ac_rfl))
          · by_cases h5 : code = 5#64
            · subst h5
              simp only [ringExecStep, show (5#64 == 0#64) = false by decide,
                show (5#64 == 1#64) = false by decide, show (5#64 == 2#64) = false by decide,
                show (5#64 == 3#64) = false by decide, show (5#64 == 4#64) = false by decide,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
              sym =>
                fsteps
                ftactic =>
                  apply wp_call_of_spec; apply hPeekA; dsimp only [vals, Arg.val, c0RingPeekAtSpec]
                  rename_i m1 hm1
                  refine ⟨pData, 0#64, q, 64, R, sep_cast hm1 (by ac_rfl), fun m2 => ?_⟩
                  by_cases hidx : arg.toNat < q.length
                  · simp only [hidx, ↓reduceDIte] at hQ ⊢
                    intro hm2
                    sym => fsteps; ftactic => exact hQ m2 q[arg.toNat] (sep_cast hm2 (by ac_rfl))
                  · simp only [hidx, ↓reduceDIte] at hQ ⊢
                    intro hm2
                    sym => fsteps; ftactic => exact hQ m2 0#64 (sep_cast hm2 (by ac_rfl))
            · by_cases h6 : code = 6#64
              · subst h6
                simp only [ringExecStep, show (6#64 == 0#64) = false by decide,
                  show (6#64 == 1#64) = false by decide, show (6#64 == 2#64) = false by decide,
                  show (6#64 == 3#64) = false by decide, show (6#64 == 4#64) = false by decide,
                  show (6#64 == 5#64) = false by decide, beq_self_eq_true, Bool.false_eq_true,
                  ↓reduceIte] at hQ ⊢
                have hm1 : (RingBuf.At pR pData q 64 ⋆ R1) m :=
                  sep_cast hm (by dsimp only [R1]; ac_rfl)
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hClear; dsimp only [vals, Arg.val, c0RingClearSpec]
                  refine ⟨pData, q, 64, R1, hm1, fun m' hm' => ?_⟩
                  sym => fsteps; ftactic =>
                    exact hQ m' tmpVal (sep_cast hm' (by dsimp [R1]; ac_rfl))
              · have hm1 : (RingBuf.At pR pData q 64 ⋆ R1) m :=
                  sep_cast hm (by dsimp only [R1]; ac_rfl)
                simp only [ringExecStep, mt beq_iff_eq.mp h0, mt beq_iff_eq.mp h1,
                  mt beq_iff_eq.mp h2, mt beq_iff_eq.mp h3, mt beq_iff_eq.mp h4,
                  mt beq_iff_eq.mp h5, mt beq_iff_eq.mp h6, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hEmpty; dsimp only [vals, Arg.val, c0RingEmptySpec]
                  refine ⟨pData, q, 64, R1, hm1, fun m1 hm1 => ?_⟩
                  apply wp_call_of_spec; apply hFull; dsimp only [vals, Arg.val, c0RingFullSpec]
                  refine ⟨pData, q, 64, R1, hm1, fun m2 hm2 => ?_⟩
                  apply wp_call_of_spec; apply hLen; dsimp only [vals, Arg.val, c0RingLenSpec]
                  refine ⟨pData, q, 64, R1, hm2, fun m3 hm3 => ?_⟩
                  sym => fsteps; ftactic =>
                    exact hQ m3 tmpVal (sep_cast hm3 (by dsimp [R1]; ac_rfl))

theorem c0_ring_exec_wp (Γ : Env)
    (hInit : Γ.Has "c0_ring_init" c0RingInitSpec)
    (hPushB : Γ.Has "c0_ring_push_back" c0RingPushBackSpec)
    (hPopF : Γ.Has "c0_ring_pop_front" c0RingPopFrontSpec)
    (hPushF : Γ.Has "c0_ring_push_front" c0RingPushFrontSpec)
    (hPopB : Γ.Has "c0_ring_pop_back" c0RingPopBackSpec)
    (hPeekF : Γ.Has "c0_ring_peek_front" c0RingPeekFrontSpec)
    (hPeekA : Γ.Has "c0_ring_peek_at" c0RingPeekAtSpec)
    (hClear : Γ.Has "c0_ring_clear" c0RingClearSpec)
    (hEmpty : Γ.Has "c0_ring_empty" c0RingEmptySpec)
    (hFull : Γ.Has "c0_ring_full" c0RingFullSpec)
    (hLen : Γ.Has "c0_ring_len" c0RingLenSpec) :
    ∀ (xs : Tup Val c0_ring_exec.as) (m : Mem 64)
      (Q : Post c0_ring_exec.rs) (X : XPost),
    c0RingExecSpec xs m Q X → Func.wp Γ c0_ring_exec.body xs m Q X := by
  dsimp only [c0_ring_exec]
  rintro ⟨opsPtr, opsLen, workPtr, workLen, ⟨⟩⟩ m Q X hSpec
  obtain ⟨h568, opsBytes, opWords, ow0, ow1, Rframe, hnops_bv, hopsLt60, _, hopPair,
    hm_pre, hFinish⟩ := ExecKit.exec_preamble_carve (by decide) (by decide) hSpec
  let ops := decodeOpPairs opsBytes
  let Rbase : Mem 64 → Prop := array (t := i64) opsPtr opWords ⋆ Rframe
  let Rtail : Mem 64 → Prop := array (t := i64) workPtr [ow0, ow1] ⋆ Rbase
  obtain ⟨hdr0, tv0, initSlots, hhdr0, hInitLen, hm_init⟩ :=
    ExecKit.exec_slot64_carve (hdrSz := 32) (workPtr := workPtr)
      (offTmp := 48#64) (offData := 56#64) (by decide) rfl rfl (Rrest := Rtail)
      (sep_cast hm_pre (by dsimp only [Rtail, Rbase]; ac_rfl))
  clear hm_pre
  unfold Func.wp c0_ring_exec_body
  sym =>
    fsteps_nogrp
    all_goals tactic =>
      first
      | (exfalso
         rw [bv64_toNat_of_lt61 (by decide : 568 < 2 ^ 61)] at *
         omega)
      | (apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val, c0RingInitSpec]
         refine ⟨by decide, hdr0, initSlots, cell64 (workPtr + 48#64) 0#64 ⋆ Rtail,
           by simpa [C0RingBuf.sizeof] using hhdr0, hInitLen,
           by dsimp only [Rtail, Rbase] at *; framecalc, fun m1 hm1 => ?_⟩
         clear hm_init
         refine wp_while_record_mem (ts := [i64, i64]) (α := Nat)
           (fun oi => ((execPrefix ops oi).1, BitVec.ofNat 64 oi, ()))
           (fun oi => ops.length - oi)
           (fun oi ml => oi ≤ ops.length ∧ ∃ tv : BitVec 64,
             (RingBuf.At (workPtr + 16#64) (workPtr + 56#64) (execPrefix ops oi).2 64 ⋆
               cell64 (workPtr + 48#64) tv ⋆ array (t := i64) workPtr [ow0, ow1] ⋆ Rbase) ml)
           ?_ ?_
         · intro J hJ
           sym =>
             fsteps_nogrp
             · tactic =>
                 dsimp only [Rtail] at hm1
                 have hj := hJ 0 m1 ⟨Nat.zero_le _, 0#64, by
                   dsimp only [execPrefix, ExecKit.execPrefixGen]
                   exact sep_cast hm1 (by ac_rfl)⟩
                 dsimp only [execPrefix, ExecKit.execPrefixGen] at hj
                 exact hj
         · intro J oi ml ⟨hoi, tv, hml⟩ ih
           by_cases hdone : ops.length ≤ oi
           · have heq : oi = ops.length := by omega
             subst heq
             let stFinal := execPrefix ops ops.length
             sym =>
               fsteps_nogrp
               · tactic =>
                   rename_i hc
                   exact False.elim (ExecKit.exec_loop_done_contra hnops_bv hopsLt60 hc)
               · ftactic =>
                   apply wp_call_of_spec; apply hLen; dsimp only [vals, Arg.val, c0RingLenSpec]
                   refine ⟨workPtr + 56#64, stFinal.2, 64,
                     cell64 (workPtr + 48#64) tv ⋆
                       array (t := i64) workPtr [stFinal.1, ow1] ⋆ Rbase,
                     by framecalc, fun m2 hm2 => ?_⟩
                   clear hml
                   have hm2' : (array (t := i64) workPtr [stFinal.1, ow1] ⋆
                       (RingBuf.At (workPtr + 16#64) (workPtr + 56#64) stFinal.2 64 ⋆
                         cell64 (workPtr + 48#64) tv ⋆ Rbase)) m2 :=
                     sep_cast hm2 (by ac_rfl)
                   clear hm2
                   sym =>
                     fsteps_nogrp
                     ftactic =>
                       rename_i ms hm_stored
                       clear hm2'
                       obtain ⟨head, slots, hwf, _, hm_raw⟩ :=
                         ringBuf_at_elim (pR := workPtr + 16#64) (pData := workPtr + 56#64)
                           (q := stFinal.2) (cap := 64)
                           (R := array (t := i64) workPtr
                             [stFinal.1, BitVec.ofNat 64 stFinal.2.length] ⋆
                             cell64 (workPtr + 48#64) tv ⋆ Rbase)
                           (sep_cast hm_stored (by ac_rfl))
                       clear hm_stored
                       have hm_reg := ExecKit.exec_slot64_epilogue
                         (hdrSz := 32) (workPtr := workPtr) (offTmp := 48#64) (offData := 56#64)
                         (by decide) rfl rfl (C0RingBuf.toBytes_length _) hwf.2.1
                         (tv := tv)
                         (Rrest := array (t := i64) workPtr
                           [stFinal.1, BitVec.ofNat 64 stFinal.2.length] ⋆ Rbase)
                         (sep_cast hm_raw (by ac_rfl))
                       have hmod_eq : execRingModel opsBytes =
                           (stFinal.1, BitVec.ofNat 64 stFinal.2.length) := by
                         dsimp only [execRingModel]
                         rw [show execRingLoop (decodeOpPairs opsBytes) 0 0#64 [] = stFinal from
                           execRingLoop_eq_prefix ops]
                       have hfin := hFinish ms
                       rw [hmod_eq] at hfin
                       apply hfin
                       exact sep_cast hm_reg (by dsimp only [Rbase]; ac_rfl)
           · have hoi_lt : oi < ops.length := by omega
             have hinv_len : (execPrefix ops oi).2.length ≤ 64 := execPrefix_len ops oi
             obtain ⟨h0, h1, hc_eq, ha_eq⟩ := hopPair oi hoi_lt
             dsimp only [Rbase] at hml
             sym =>
               fsteps_nogrp
               · ftactic =>
                   first
                   | (exfalso; rename_i hc _
                      exact ExecKit.exec_loop_active_contra hnops_bv hoi_lt hopsLt60 hc)
                   | (rw [wp]; intro Js hJs
                      apply @c0_ring_exec_step_wp Γ hPushB hPopF hPushF hPopB hPeekF hPeekA
                        hClear hEmpty hFull hLen (workPtr + 16#64) (workPtr + 56#64)
                        (workPtr + 48#64)
                        (opWords[(BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8]'h0)
                        (opWords[((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8]'h1)
                        tv (execPrefix ops oi).2 hinv_len
                        (array (t := i64) workPtr [ow0, ow1] ⋆ Rbase)
                        ml [i64] Q X Js.fst (sep_cast hml (by dsimp only [Rbase]; ac_rfl))
                      dsimp only; intro m' t' hm'
                      apply hJs.1 ((ringExecStep (execPrefix ops oi).2 64
                        (opWords[(BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8]'h0)
                        (opWords[((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8]'h1)).2, ())
                        m'
                      rw [hc_eq, ha_eq] at hm' ⊢
                      have hsucc := ExecKit.execPrefixGen_succ_of_lt []
                        (fun q c a => ringExecStep q 64 c a) ops hoi_lt
                      t_wp_unfold
                      dsimp only [vals, Arg.val]
                      rw [ExecKit.bv64_succ_of_lt60 hoi_lt hopsLt60]
                      have hacc : (execPrefix ops (oi + 1)).1 =
                          (execPrefix ops oi).1 * 1315423911 ^^^
                            ((ringExecStep (execPrefix ops oi).2 64 (ops[oi]'hoi_lt).1
                              (ops[oi]'hoi_lt).2).2 + BitVec.ofNat 64 oi * 17 + 1) := by
                        dsimp only [execPrefix, execAccStep] at hsucc ⊢
                        rw [hsucc]; rfl
                      rw [← hacc]
                      refine ih (oi + 1) m' (by omega) ⟨by omega, t', ?_⟩
                      rw [hsucc]
                      exact sep_cast hm' (by dsimp only [Rbase]; ac_rfl))
               · tactic =>
                   rename_i hc _ _
                   exact False.elim (ExecKit.exec_loop_active_contra hnops_bv hoi_lt hopsLt60 hc))

theorem c0_ring_fi6_wp (Γ : Env) (hExec : Γ.Has "c0_ring_exec" c0RingExecSpec) :
    ∀ (xs : Tup Val c0_ring_fi6.as) (m : Mem 64)
      (Q : Post c0_ring_fi6.rs) (X : XPost),
    c0RingFi6Spec xs m Q X → Func.wp Γ c0_ring_fi6.body xs m Q X := by
  dsimp only [c0_ring_fi6]
  rintro ⟨p1, l1, p2, l2, po, outlen, ⟨⟩⟩ m Q X
    ⟨h568, hl2, h16, _, opsBytes, workRem, outTail, R, hl1, hopsLt, hwRem, _, hm, hQ⟩
  unfold Func.wp c0_ring_fi6_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hExec; dsimp only [vals, Arg.val, c0RingExecSpec,
        c0ContainerExecSpec]
      refine ⟨h568, hl2, opsBytes, workRem, region po 16 ⋆ region (po + 16#64) outTail ⋆ R,
        hl1, hopsLt, hwRem, sep_cast hm (by ac_rfl), fun m1 hm1 => ?_⟩
      clear hm
      obtain ⟨ow0, ow1, Rf, hm_go, hOut⟩ :=
        ExecKit.fi6_copy_carve (res := execRingModel opsBytes) hm1
      clear hm1
      sym =>
        fsteps
        all_goals ftactic =>
          first
          | (exfalso; omega)
          | (rename_i m' hm_fin; clear hm_go; exact hOut m' (sep_cast hm_fin (by ac_rfl)))

/-- Segment certificate for `c0RingBuf_fns` (`14` functions). -/
public theorem c0RingBufSegCert : SegCert [] c0RingBuf_fns Spec.RingBuf.specs := by
  intro Γ _ hSat
  dsimp only [TableImpl, c0RingBuf_fns, Spec.RingBuf.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_init_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_clear_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_len_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_cap_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_empty_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_full_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_push_back_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_pop_front_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_peek_front_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_peek_at_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_push_front_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_pop_back_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_exec_wp Γ
      (has_c0_ring_init hSat) (has_c0_ring_push_back hSat) (has_c0_ring_pop_front hSat)
      (has_c0_ring_push_front hSat) (has_c0_ring_pop_back hSat) (has_c0_ring_peek_front hSat)
      (has_c0_ring_peek_at hSat) (has_c0_ring_clear hSat) (has_c0_ring_empty hSat)
      (has_c0_ring_full hSat) (has_c0_ring_len hSat)⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_ring_fi6_wp Γ (has_c0_ring_exec hSat)⟩

/-- Canonical `ModuleOk` for `c0RingBufMod`. -/
public theorem c0RingBufMod_moduleOk : ModuleOk (Env.ofTable Spec.RingBuf.specs) c0RingBufMod :=
  ModuleOk.ofCanonical c0RingBufMod_checkAcyclic (ExecKit.allFns_wf_of_forall c0RingBufMod_fns_wf)
    rfl (fun Γ hSat => c0RingBufSegCert Γ (fun _ h => nomatch h) hSat)

/-- Verified `QbeUnit` for `C0RingBuf`. -/
@[expose] public def c0RingBufUnit : Native.QbeUnit where
  mod := c0RingBufMod
  env := Env.ofTable Spec.RingBuf.specs
  modOk := c0RingBufMod_moduleOk

/-- Canonical native ABI for `c0_ring_exec` (`1` read-only ops input, `568` B scratch). -/
@[expose] public def c0RingExecAbi : Native.NativeAbi :=
  Native.NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0] #[568] #[(0, 16)]

/-- Decidable native domain guard for `c0_ring_exec`. -/
@[expose] public def c0RingExecDom : Native.NativeDom :=
  fun ins => decide (ins.size = 1) &&
    Native.nativeArenaDom c0RingExecAbi Native.maxNativeArenaBytes ins

/-- Native postcondition for `c0_ring_exec`. -/
@[expose] public def c0RingExecPost : Native.NativePost :=
  fun ins obs =>
    let res := execRingModel (ins.getD 0 [])
    obs.rc = res.1 ∧ obs.outs = #[u64ToLeBytes res.1 ++ u64ToLeBytes res.2]

public theorem ringExecCallSpec :
    Native.QbeCallSpec c0RingBufUnit "c0_ring_exec"
      c0RingExecAbi c0RingExecDom c0RingExecPost :=
  ExecKit.containerExecCallSpec 568 (by decide) (by decide) execRingModel
    c0RingBufUnit c0_ring_exec
    (by simp [c0RingBufUnit, c0RingBufMod, c0RingBuf_fns]) rfl rfl rfl (fun _ => rfl)
    (fun _ _ => Iff.rfl)
    (has_c0_ring_exec (Env.Sat.ofTable (tbl := Spec.RingBuf.specs)
      (Module.fns_namesNodup_of_checkAcyclic c0RingBufMod_checkAcyclic) (fun _ h => h)))

/-- Verified `NativeProc` for `c0_ring_exec`. -/
@[expose] public def c0RingExecProc : Native.NativeProc where
  unit := c0RingBufUnit
  fn := "c0_ring_exec"
  abi := c0RingExecAbi
  dom := c0RingExecDom
  post := c0RingExecPost
  spec := ringExecCallSpec

/-- Precondition for `base = 0` FastInterp entrypoint `c0_ring_fi6`. -/
@[expose] public def c0RingFi6Pre (_opsBytes workBytes : List UInt8) (outCap : Nat) : Prop :=
  568 ≤ workBytes.length ∧ 16 ≤ outCap

/-- Postcondition for `base = 0` FastInterp entrypoint `c0_ring_fi6`. -/
@[expose] public def c0RingFi6Post (opsBytes workBytes : List UInt8) (_outCap : Nat)
    (rc : BitVec 64) (m' : Mem 64) : Prop :=
  let res := execRingModel opsBytes
  rc = res.1 ∧
    m'.loadBytes (FastInterp.po opsBytes.length workBytes.length) 16 =
      some (u64ToLeBytes res.1 ++ u64ToLeBytes res.2)

/-- Verified fuel-free `Spec6At` contract for `c0_ring_fi6`. -/
public theorem c0RingFi6Spec6 :
    FastInterp.Spec6At (Env.ofTable Spec.RingBuf.specs) c0RingBufMod c0_ring_fi6
      c0RingFi6Pre c0RingFi6Post := by
  have hNodup : (Spec.RingBuf.specs.map SpecEntry.name).Nodup :=
    Module.fns_namesNodup_of_checkAcyclic c0RingBufMod_checkAcyclic
  have hSat : Env.Sat (Env.ofTable Spec.RingBuf.specs) Spec.RingBuf.specs :=
    Env.Sat.ofTable hNodup (fun _ h => h)
  have hExecMod :
      (Env.ofModule c0RingBufMod (Env.ofTable Spec.RingBuf.specs)).Has
        "c0_ring_exec" c0RingExecSpec :=
    fun xs mx Qx Xx hsp => ⟨by decide, has_c0_ring_exec hSat xs mx Qx Xx hsp⟩
  exact ExecKit.containerFi6Spec6_of 568 (by decide) execRingModel c0_ring_fi6 rfl rfl
    c0RingFi6Pre (fun _ _ _ h => h) c0RingFi6Post (fun _ _ _ _ _ h => h)
    (c0_ring_fi6_wp _ hExecMod)

end LeanQbe.T.Std.Containers.Proofs.RingBuf
