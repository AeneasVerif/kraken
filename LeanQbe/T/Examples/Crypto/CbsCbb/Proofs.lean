/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.CbsCbb.ProofsCbs
public import LeanQbe.T.Examples.Crypto.CbsCbb.ProofsCbb
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed `Env`, `cbs_cbb_roundtrip_entry_wp`, & `ModuleOk` for BoringSSL `CBS` / `CBB`
Architecture-free (`0` ISA imports, `<= std3`, `framecalc.check true`) top-level composition of
`CbsCbb.ProofsCbs` (`15` `CBS` functions) and `CbsCbb.ProofsCbb` (`23` exact-48B `CBB` functions)
with the end-to-end RFC 8446 §7.1 `HkdfLabel` round-trip entrypoint `cbs_cbb_roundtrip_entry`,
yielding closed `cbsCbbTable`, `cbsCbbEnv`, `cbsCbbEnv_sat`, `cbsCbbMod_acyclic`, and
`cbsCbbMod_ok : ModuleOk cbsCbbEnv cbsCbb_module` for all `39` functions of `cbsCbb_module`.
-/
set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Crypto.CbsCbb
open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.RegionBytes
open scoped LeanQbe.T.FC

/-! ## 1. Entry Specification, 39-Function `cbsCbbTable`, & `cbsCbbEnv` -/
@[expose] public def cbsRoundtripEntrySpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (scrPtr, labelPtr, labelLen, ctxPtr, ctxLen, ()) m Q _ =>
    ∃ (scrBs labelBs ctxBs : List UInt8) (R : Mem 64 → Prop), scrBs.length = 688 ∧
      scrPtr.toNat + 688 < 2 ^ 64 ∧
      labelBs.length = labelLen.toNat ∧
      ctxBs.length = ctxLen.toNat ∧
      (Eq (scrBs.At scrPtr) ⋆ Eq (labelBs.At labelPtr) ⋆ Eq (ctxBs.At ctxPtr) ⋆ R) m ∧
      if labelBs.length ≤ 249 ∧ ctxBs.length ≤ 255 then
        let hkdf := encodeHkdfLabel 32 labelBs ctxBs
        let expected := encodeU16BE (hkdf.length + 4) ++ hkdf ++ [0x01, 0x02, 0x03, 0x04]
        ∀ (outTail : List UInt8) m', outTail.length = 688 - expected.length →
          (Eq ((expected ++ outTail).At scrPtr) ⋆ Eq (labelBs.At labelPtr) ⋆
            Eq (ctxBs.At ctxPtr) ⋆ R) m' → Q (1#64, ()) m'
      else
        Q (0#64, ()) m
@[expose] public def cbsCbbTable : List SpecEntry :=
  [ ⟨"CBS_init", [i64, i64, i64], [], cbsInitSpec, true⟩,
    ⟨"CBS_data", [i64], [i64], cbsDataSpec, true⟩,
    ⟨"CBS_len", [i64], [i64], cbsLenSpec, true⟩,
    ⟨"CBS_skip", [i64, i64], [i32], cbsSkipSpec, true⟩,
    ⟨"CBS_get_u8", [i64, i64], [i32], cbsGetU8Spec, true⟩,
    ⟨"CBS_get_u16", [i64, i64], [i32], cbsGetU16Spec, true⟩,
    ⟨"CBS_get_u24", [i64, i64], [i32], cbsGetU24Spec, true⟩,
    ⟨"CBS_get_u32", [i64, i64], [i32], cbsGetU32Spec, true⟩,
    ⟨"CBS_get_u64", [i64, i64], [i32], cbsGetU64Spec, true⟩,
    ⟨"CBS_get_bytes", [i64, i64, i64], [i32], cbsGetBytesSpec, true⟩,
    ⟨"CBS_copy_bytes", [i64, i64, i64], [i32], cbsCopyBytesSpec, true⟩,
    ⟨"CBS_get_u8_length_prefixed", [i64, i64], [i32], cbsGetU8LenPrefixedSpec, true⟩,
    ⟨"CBS_get_u16_length_prefixed", [i64, i64], [i32], cbsGetU16LenPrefixedSpec, true⟩,
    ⟨"CBS_get_u24_length_prefixed", [i64, i64], [i32], cbsGetU24LenPrefixedSpec, true⟩,
    ⟨"CBS_mem_equal", [i64, i64, i64], [i32], cbsMemEqualSpec, true⟩,
    ⟨"cbb_get_base", [i64], [i64], cbbGetBaseSpec, true⟩,
    ⟨"cbb_on_error", [i64], [], cbbOnErrorSpec, true⟩,
    ⟨"CBB_zero", [i64], [], cbbZeroSpec, true⟩,
    ⟨"CBB_init_fixed", [i64, i64, i64], [i32], cbbInitFixedSpec, true⟩,
    ⟨"CBB_cleanup", [i64], [], cbbCleanupSpec, true⟩,
    ⟨"CBB_flush", [i64], [i32], cbbFlushSpec, true⟩,
    ⟨"CBB_discard_child", [i64], [], cbbDiscardChildSpec, true⟩,
    ⟨"CBB_finish", [i64, i64, i64], [i32], cbbFinishSpec, true⟩,
    ⟨"CBB_data", [i64], [i64], cbbDataSpec, true⟩,
    ⟨"CBB_len", [i64], [i64], cbbLenSpec, true⟩,
    ⟨"CBB_reserve", [i64, i64, i64], [i32], cbbReserveSpec, true⟩,
    ⟨"CBB_did_write", [i64, i64], [i32], cbbDidWriteSpec, true⟩,
    ⟨"CBB_add_space", [i64, i64, i64], [i32], cbbAddSpaceSpec, true⟩,
    ⟨"CBB_add_bytes", [i64, i64, i64], [i32], cbbAddBytesSpec, true⟩,
    ⟨"CBB_add_u8", [i64, i8], [i32], cbbAddU8Spec, true⟩,
    ⟨"CBB_add_u16", [i64, i16], [i32], cbbAddU16Spec, true⟩,
    ⟨"CBB_add_u24", [i64, i32], [i32], cbbAddU24Spec, true⟩,
    ⟨"CBB_add_u32", [i64, i32], [i32], cbbAddU32Spec, true⟩,
    ⟨"CBB_add_u64", [i64, i64], [i32], cbbAddU64Spec, true⟩,
    ⟨"cbb_add_length_prefixed", [i64, i64, i8], [i32], cbbAddLenPrefixedSpec, true⟩,
    ⟨"CBB_add_u8_length_prefixed", [i64, i64], [i32], cbbAddU8LenPrefixedSpec, true⟩,
    ⟨"CBB_add_u16_length_prefixed", [i64, i64], [i32], cbbAddU16LenPrefixedSpec, true⟩,
    ⟨"CBB_add_u24_length_prefixed", [i64, i64], [i32], cbbAddU24LenPrefixedSpec, true⟩,
    ⟨"cbs_cbb_roundtrip_entry", [i64, i64, i64, i64, i64], [i64], cbsRoundtripEntrySpec, true⟩ ]
@[expose] public def cbsCbbEnv : Env := Env.ofTable cbsCbbTable

public theorem cbsCbbEnv_sat : cbsCbbEnv.Sat cbsCbbTable :=
  Env.Sat.ofTable (by decide) fun _ h => h

/-! ## 2. Direct `Γ.Has` Extractors from `cbsCbbTable` -/
private theorem has_cbbGetBase {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "cbb_get_base" cbbGetBaseSpec :=
  h.has (e := ⟨"cbb_get_base", [i64], [i64], cbbGetBaseSpec, true⟩)
    (List.mem_of_getElem? (i := 15) rfl) (by xfree)
private theorem has_cbbOnError {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "cbb_on_error" cbbOnErrorSpec :=
  h.has (e := ⟨"cbb_on_error", [i64], [], cbbOnErrorSpec, true⟩)
    (List.mem_of_getElem? (i := 16) rfl) (by xfree)
private theorem has_cbbZero {Γ : Env} (h : Γ.Sat cbsCbbTable) : Γ.Has "CBB_zero" cbbZeroSpec :=
  h.has (e := ⟨"CBB_zero", [i64], [], cbbZeroSpec, true⟩)
    (List.mem_of_getElem? (i := 17) rfl) (by xfree)
private theorem has_cbbInitFixed {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_init_fixed" cbbInitFixedSpec :=
  h.has (e := ⟨"CBB_init_fixed", [i64, i64, i64], [i32], cbbInitFixedSpec, true⟩)
    (List.mem_of_getElem? (i := 18) rfl) (by xfree)
private theorem has_cbbCleanup {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_cleanup" cbbCleanupSpec :=
  h.has (e := ⟨"CBB_cleanup", [i64], [], cbbCleanupSpec, true⟩)
    (List.mem_of_getElem? (i := 19) rfl) (by xfree)
private theorem has_cbbFlush {Γ : Env} (h : Γ.Sat cbsCbbTable) : Γ.Has "CBB_flush" cbbFlushSpec :=
  h.has (e := ⟨"CBB_flush", [i64], [i32], cbbFlushSpec, true⟩)
    (List.mem_of_getElem? (i := 20) rfl) (by xfree)
private theorem has_cbbReserve {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_reserve" cbbReserveSpec :=
  h.has (e := ⟨"CBB_reserve", [i64, i64, i64], [i32], cbbReserveSpec, true⟩)
    (List.mem_of_getElem? (i := 25) rfl) (by xfree)
private theorem has_cbbAddLenPrefixed {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "cbb_add_length_prefixed" cbbAddLenPrefixedSpec :=
  h.has (e := ⟨"cbb_add_length_prefixed", [i64, i64, i8], [i32], cbbAddLenPrefixedSpec, true⟩)
    (List.mem_of_getElem? (i := 34) rfl) (by xfree)
private theorem has_cbsInit {Γ : Env} (h : Γ.Sat cbsCbbTable) : Γ.Has "CBS_init" cbsInitSpec :=
  h.has (e := ⟨"CBS_init", [i64, i64, i64], [], cbsInitSpec, true⟩)
    (List.mem_of_getElem? (i := 0) rfl) (by xfree)
private theorem has_cbsData {Γ : Env} (h : Γ.Sat cbsCbbTable) : Γ.Has "CBS_data" cbsDataSpec :=
  h.has (e := ⟨"CBS_data", [i64], [i64], cbsDataSpec, true⟩)
    (List.mem_of_getElem? (i := 1) rfl) (by xfree)
private theorem has_cbsLen {Γ : Env} (h : Γ.Sat cbsCbbTable) : Γ.Has "CBS_len" cbsLenSpec :=
  h.has (e := ⟨"CBS_len", [i64], [i64], cbsLenSpec, true⟩)
    (List.mem_of_getElem? (i := 2) rfl) (by xfree)

/-! ## 3. Scratch-Arena Split / Repack / Merge Helpers (`688` B) -/
private theorem nat_lt_u64_of_le {a b : Nat} (h : a ≤ b) (hb : b < 2 ^ 64) : a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h hb
private theorem len_splice {bs pfx : List UInt8} {k cap : Nat} (hb : bs.length = cap) (h : k +
    pfx.length ≤ cap) : (bs.take k ++ pfx ++ bs.drop (k + pfx.length)).length = cap :=
  hb ▸ length_splice_eq bs pfx k (hb.symm ▸ h)
private theorem hkdf_len (labelBs ctxBs : List UInt8) :
    (encodeHkdfLabel 32 labelBs ctxBs).length = 10 + labelBs.length + ctxBs.length := by
  have h6 : (asciiBytes "tls13 ").length = 6 := by decide
  have h2 : (encodeU16BE 32).length = 2 := rfl
  simp only [encodeHkdfLabel, List.length_append, List.length_cons, List.length_nil, h6, h2]
  rw [Nat.add_right_comm 9 labelBs.length 1]
private theorem body_len (labelBs ctxBs : List UInt8) : (encodeHkdfLabel 32 labelBs ctxBs ++ [0x01,
    0x02, 0x03, 0x04]).length = 14 + labelBs.length + ctxBs.length := by
  simp only [List.length_append, List.length_cons, List.length_nil, hkdf_len]
  rw [Nat.add_right_comm (10 + labelBs.length) ctxBs.length 4, Nat.add_right_comm 10 labelBs.length
    4]
private theorem expected_len (labelBs ctxBs : List UInt8) : (encodeU16BE ((encodeHkdfLabel 32
    labelBs ctxBs).length + 4) ++ encodeHkdfLabel 32 labelBs ctxBs ++ [0x01, 0x02, 0x03,
    0x04]).length = 16 + labelBs.length + ctxBs.length := by
  have h2 : ∀ n, (encodeU16BE n).length = 2 := fun _ => rfl
  simp only [List.length_append, List.length_cons, List.length_nil, hkdf_len, h2]
  rw [← Nat.add_assoc 2, ← Nat.add_assoc 2 10, Nat.add_right_comm (12 + labelBs.length)
    ctxBs.length 4,
    Nat.add_right_comm 12 labelBs.length 4]
private theorem nat_sub_eq_of_add {a b c : Nat} (h : a + b = c) : c - a = b :=
  h ▸ Nat.add_sub_cancel_left a b
private theorem rt_le_u64 {a : Nat} (h : a ≤ 688) : a < 2 ^ 64 := Nat.lt_of_le_of_lt h (by decide)
private theorem rt_le_u64_le {a : Nat} (h : a ≤ 688) : a ≤ 2 ^ 64 := Nat.le_of_lt (rt_le_u64 h)
private theorem if_pos_intro {P A B : Prop} [Decidable P] (h : P) (ha : A) :
    if P then A else B := by rw [ite_eq_left h]; exact ha
private theorem if_neg_intro {P A B : Prop} [Decidable P] (h : ¬ P) (hb : B) :
    if P then A else B := by rw [ite_eq_right h]; exact hb
private theorem dif_pos_intro {P : Prop} [Decidable P] {A : P → Prop} {B : ¬ P → Prop}
    (h : P) (ha : A h) : if h' : P then A h' else B h' := by rw [dite_eq_left h]; exact ha
private theorem sep_mono_l {P P' Q : Mem 64 → Prop} (h : ∀ m, P m → P' m) (m : Mem 64)
    (hm : (P ⋆ Q) m) : (P' ⋆ Q) m := sep_mono h hm
private theorem sep_mono_r' {P Q Q' : Mem 64 → Prop} (h : ∀ m, Q m → Q' m) (m : Mem 64)
    (hm : (P ⋆ Q) m) : (P ⋆ Q') m := sep_mono_r h hm
private theorem sep_emp_2 {A B C D : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ emp ⋆ B ⋆ C ⋆ D) m ↔ (A ⋆ B ⋆ C ⋆ D) m := by
  rw [sep_emp]
private theorem sep_emp_3 {A B C D E : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ emp ⋆ C ⋆ D ⋆ E) m ↔ (A ⋆ B ⋆ C ⋆ D ⋆ E) m := by
  rw [sep_emp]
private theorem sep_emp_2_5 {A B C D E : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ emp ⋆ B ⋆ C ⋆ D ⋆ E) m ↔ (A ⋆ B ⋆ C ⋆ D ⋆ E) m := by
  rw [sep_emp]
private theorem sep_emp_4_5 {A B C D : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ emp ⋆ D) m ↔ (A ⋆ B ⋆ C ⋆ D) m := by
  rw [sep_emp]
private theorem sep_split_2nd {A B1 B2 C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B1 ⋆ B2) ⋆ C ⋆ R) m) : (A ⋆ B1 ⋆ B2 ⋆ C ⋆ R) m := by
  rw [sep_assoc A B1 B2]; exact h
private theorem sep_split_3rd {A B C1 C2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (C1 ⋆ C2) ⋆ R) m) : (A ⋆ B ⋆ C1 ⋆ C2 ⋆ R) m := by
  rw [sep_assoc (A ⋆ B) C1 C2]; exact h
private theorem sep_split3_3rd {A B C1 C2 C3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (C1 ⋆ C2 ⋆ C3) ⋆ R) m) : (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ R) m := by
  rw [← sep_assoc (A ⋆ B) (C1 ⋆ C2) C3, ← sep_assoc (A ⋆ B) C1 C2] at h; exact h
private theorem eq_append_At_l {p p' : BitVec 64} {xs ys : List UInt8} {P : Mem 64 → Prop}
    (hp : p + BitVec.ofNat 64 xs.length = p') (hfit : xs.length + ys.length ≤ 2 ^ 64)
    (hxs : Eq (xs.At p) = P) : Eq ((xs ++ ys).At p) = (P ⋆ Eq (ys.At p')) := by
  rw [eq_append_At p xs ys hfit, hp, hxs]
private theorem sep_swap12 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ R)) m) : (B ⋆ (A ⋆ R)) m := by
  rw [← sep_assoc, sep_comm B A, sep_assoc]; exact h
private theorem carve_r_reg {a a' : BitVec 64} {n1 n2 n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (ha : a + BitVec.ofNat 64 n1 = a') (hn : n1 + n2 = n) (hfit : n ≤ 2 ^ 64)
    (hm : (region a n ⋆ R) m) : (region a n1 ⋆ (region a' n2 ⋆ R)) m := by
  rw [region_split_eq (a := a) (n1 := n1) (n2 := n2) hn hfit, ha, sep_assoc] at hm; exact hm
private theorem carve_r_cbs {a a' : BitVec 64} {n1 n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (ha : a + BitVec.ofNat 64 n1 = a') (hn : n1 + 16 = n) (hfit : n ≤ 2 ^ 64)
    (hm : (region a n ⋆ R) m) : ∃ c : CBS, (region a n1 ⋆ (Eq (c.At a') ⋆ R)) m := by
  obtain ⟨c, hc⟩ := CBS.of_region_frame (m := m) (sep_swap12 (carve_r_reg ha hn hfit hm))
  exact ⟨c, sep_swap12 hc⟩
private theorem carve_r_cell64 {a a' : BitVec 64} {n1 n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (ha : a + BitVec.ofNat 64 n1 = a') (hn : n1 + 8 = n) (hfit : n ≤ 2 ^ 64)
    (hm : (region a n ⋆ R) m) : ∃ v : BitVec 64, (region a n1 ⋆ (cell64 a' v ⋆ R)) m := by
  obtain ⟨bs, hbsL, h2⟩ := region_sep_elim (a := a') (n := 8) (M := m)
    (sep_swap12 (carve_r_reg ha hn hfit hm))
  exact ⟨BitVec.ofInt 64 (Int.ofBytes bs),
    sep_swap12 (sep_mono (fun m0 h0 => FC.cell64_of_bytes a' bs hbsL m0 h0) h2)⟩
private theorem carve_r_cell32 {a a' : BitVec 64} {n1 n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (ha : a + BitVec.ofNat 64 n1 = a') (hn : n1 + 4 = n) (hfit : n ≤ 2 ^ 64)
    (hm : (region a n ⋆ R) m) : ∃ v : BitVec 32, (region a n1 ⋆ (cell (t := i32) a' v ⋆ R)) m := by
  obtain ⟨bs, hbsL, h2⟩ := region_sep_elim (a := a') (n := 4) (M := m)
    (sep_swap12 (carve_r_reg ha hn hfit hm))
  exact ⟨BitVec.ofInt 32 (Int.ofBytes bs),
    sep_swap12 (sep_mono (fun m0 h0 => FC.cell_i32_of_bytes a' bs hbsL m0 h0) h2)⟩
private theorem carve_r_cell16 {a a' : BitVec 64} {n1 n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (ha : a + BitVec.ofNat 64 n1 = a') (hn : n1 + 2 = n) (hfit : n ≤ 2 ^ 64)
    (hm : (region a n ⋆ R) m) : ∃ v : BitVec 16, (region a n1 ⋆ (cell (t := i16) a' v ⋆ R)) m := by
  obtain ⟨bs, hbsL, h2⟩ := region_sep_elim (a := a') (n := 2) (M := m)
    (sep_swap12 (carve_r_reg ha hn hfit hm))
  exact ⟨BitVec.ofInt 16 (Int.ofBytes bs),
    sep_swap12 (sep_mono (fun m0 h0 => FC.cell_i16_of_bytes a' bs hbsL m0 h0) h2)⟩
private theorem carve_r_cell8 {a a' : BitVec 64} {n1 n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (ha : a + BitVec.ofNat 64 n1 = a') (hn : n1 + 1 = n) (hfit : n ≤ 2 ^ 64)
    (hm : (region a n ⋆ R) m) : ∃ v : BitVec 8, (region a n1 ⋆ (cell (t := i8) a' v ⋆ R)) m := by
  obtain ⟨bs, hbsL, h2⟩ := region_sep_elim (a := a') (n := 1) (M := m)
    (sep_swap12 (carve_r_reg ha hn hfit hm))
  exact ⟨BitVec.ofInt 8 (Int.ofBytes bs),
    sep_swap12 (sep_mono (fun m0 h0 => FC.cell_i8_of_bytes a' bs hbsL m0 h0) h2)⟩
private theorem split_scr_cbb_688 (scrPtr : BitVec 64) (scrBs : List UInt8) (hlen : scrBs.length =
    688) (R : Mem 64 → Prop) {m : Mem 64} (hm : (Eq (scrBs.At scrPtr) ⋆ R) m) : ∃ (buf0 : List
    UInt8) (d0 l0 : BitVec 64), buf0.length = 520 ∧ (Eq (buf0.At scrPtr) ⋆ region (scrPtr + 520#64)
    48 ⋆ region (scrPtr + 568#64) 48 ⋆ region (scrPtr + 616#64) 48 ⋆ cell64 (scrPtr + 664#64) d0 ⋆
    cell64 (scrPtr + 672#64) l0 ⋆ region (scrPtr + 680#64) 8 ⋆ R) m := by
  have h520 : 520 ≤ scrBs.length := hlen.symm ▸ (by decide)
  have h520p : ∀ k : Nat, scrPtr + 520#64 + BitVec.ofNat 64 k =
      scrPtr + BitVec.ofNat 64 (520 + k) := fun k => ptr_add_ofNat_assoc scrPtr 520 k
  have hm1 : (region (scrPtr + 520#64) 168 ⋆ (Eq ((scrBs.take 520).At scrPtr) ⋆ R)) m := by
    have hsp : scrBs = scrBs.take 520 ++ scrBs.drop 520 := (List.take_append_drop 520 scrBs).symm
    rw [hsp, eq_append_At scrPtr _ _ (by simp [hlen]), List.length_take_of_le h520] at hm
    have hreg : ∀ m0, Eq ((scrBs.drop 520).At (scrPtr + 520#64)) m0 →
        region (scrPtr + 520#64) 168 m0 := fun _ h => h ▸ ⟨scrBs.drop 520, by simp [hlen], rfl⟩
    rw [sep_comm (Eq ((scrBs.take 520).At scrPtr)), sep_assoc] at hm
    exact sep_mono hreg hm
  have hm1 := carve_r_reg (n2 := 8) (h520p 160) rfl (by decide) hm1
  obtain ⟨l0, hm1⟩ := carve_r_cell64 (h520p 152) rfl (by decide) hm1
  obtain ⟨d0, hm1⟩ := carve_r_cell64 (h520p 144) rfl (by decide) hm1
  have hm1 := carve_r_reg (n2 := 48) (h520p 96) rfl (by decide) hm1
  have hm1 := carve_r_reg (n2 := 48) (h520p 48) rfl (by decide) hm1
  exact ⟨scrBs.take 520, d0, l0, List.length_take_of_le h520, fperm% hm1⟩
private theorem cell64_to_reg_p {a v : BitVec 64} (m : Mem 64) (h : cell64 a v m) :
    region a 8 m := ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 _, h.symm⟩
private theorem cell8_to_reg_p {a : BitVec 64} {v : BitVec 8} (m : Mem 64)
    (h : cell (t := i8) a v m) : region a 1 m := by
  rw [FC.cell_i8_eq_bytes] at h; exact ⟨Int.toBytes 1 v.toInt, Int.toBytes_length 1 _, h.symm⟩
private theorem cell16_to_reg_p {a : BitVec 64} {v : BitVec 16} (m : Mem 64)
    (h : cell (t := i16) a v m) : region a 2 m := by
  rw [FC.cell_i16_eq_bytes] at h; exact ⟨Int.toBytes 2 v.toInt, Int.toBytes_length 2 _, h.symm⟩
private theorem cell32_to_reg_p {a : BitVec 64} {v : BitVec 32} (m : Mem 64)
    (h : cell (t := i32) a v m) : region a 4 m := by
  rw [FC.cell_i32_eq_bytes] at h; exact ⟨Int.toBytes 4 v.toInt, Int.toBytes_length 4 _, h.symm⟩
private theorem cbs_to_reg_p {a : BitVec 64} {c : CBS} (m : Mem 64) (h : Eq (c.At a) m) :
    region a 16 m := ⟨c.toBytes, rfl, h.symm⟩
private theorem mrg_atom_step {a1 a2 : BitVec 64} {n1 n2 n : Nat} {P : Mem 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hP : ∀ m0, P m0 → region a2 n2 m0)
    (ha : a2 = a1 + BitVec.ofNat 64 n1) (hn : n1 + n2 = n) (hfit : n ≤ 2 ^ 64)
    (hm : (region a1 n1 ⋆ (P ⋆ R)) m) : (region a1 n ⋆ R) m :=
  mrg_reg_step n1 n2 n ha hn hfit (sep_mono_r (sep_mono_l hP) hm)

private theorem repack_cbb_to_cbs_168 (scrPtr : BitVec 64) (base : cbb_buffer_st)
    (d1 l1 : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64} (hm : (cbbRootHdr (scrPtr + 520#64) 0#64 ⋆
      Eq (base.At (scrPtr + 520#64 + 16#64)) ⋆ region (scrPtr + 568#64) 48 ⋆
      region (scrPtr + 616#64) 48 ⋆ cell64 (scrPtr + 664#64) d1 ⋆
      cell64 (scrPtr + 672#64) l1 ⋆ region (scrPtr + 680#64) 8 ⋆ R) m) :
    ∃ (cbs0 frame0 fl0 pfx0 gctx0 u32c0 : CBS)
      (gol0 : BitVec 16) (tu80 : BitVec 8) (tu320 : BitVec 32),
      (Eq (cbs0.At (scrPtr + 520#64)) ⋆ (Eq (frame0.At (scrPtr + 536#64)) ⋆
        (Eq (fl0.At (scrPtr + 552#64)) ⋆ (Eq (pfx0.At (scrPtr + 568#64)) ⋆
        (Eq (gctx0.At (scrPtr + 584#64)) ⋆ (Eq (u32c0.At (scrPtr + 600#64)) ⋆
        (cell (t := i16) (scrPtr + 616#64) gol0 ⋆ (region (scrPtr + 618#64) 6 ⋆
        (cell (t := i8) (scrPtr + 624#64) tu80 ⋆ (region (scrPtr + 625#64) 7 ⋆
        (cell (t := i32) (scrPtr + 632#64) tu320 ⋆
          (region (scrPtr + 636#64) 52 ⋆ R)))))))))))) m := by
  have h520p : ∀ k : Nat, scrPtr + 520#64 + BitVec.ofNat 64 k =
      scrPtr + BitVec.ofNat 64 (520 + k) := fun k => ptr_add_ofNat_assoc scrPtr 520 k
  have hroot := cbbRoot_to_region (scrPtr + 520#64) 0#64 base (m := m) (fperm% hm)
  have hmReg : (region (scrPtr + 520#64) 48 ⋆ (region (scrPtr + 568#64) 48 ⋆
      (region (scrPtr + 616#64) 48 ⋆ (cell64 (scrPtr + 664#64) d1 ⋆
      (cell64 (scrPtr + 672#64) l1 ⋆ (region (scrPtr + 680#64) 8 ⋆ R)))))) m := fperm% hroot
  have hmReg := mrg_reg_step 48 48 96 (h520p 48).symm rfl (by decide) hmReg
  have hmReg := mrg_reg_step 96 48 144 (h520p 96).symm rfl (by decide) hmReg
  have hmReg := mrg_atom_step cell64_to_reg_p (h520p 144).symm rfl (by decide) hmReg
  have hmReg := mrg_atom_step cell64_to_reg_p (h520p 152).symm rfl (by decide) hmReg
  have hm1 : (region (scrPtr + 520#64) 168 ⋆ R) m :=
    mrg_reg_step 160 8 168 (h520p 160).symm rfl (by decide) hmReg
  have hm1 := carve_r_reg (n2 := 52) (h520p 116) rfl (by decide) hm1
  obtain ⟨tu320, hm1⟩ := carve_r_cell32 (h520p 112) rfl (by decide) hm1
  have hm1 := carve_r_reg (n2 := 7) (h520p 105) rfl (by decide) hm1
  obtain ⟨tu80, hm1⟩ := carve_r_cell8 (h520p 104) rfl (by decide) hm1
  have hm1 := carve_r_reg (n2 := 6) (h520p 98) rfl (by decide) hm1
  obtain ⟨gol0, hm1⟩ := carve_r_cell16 (h520p 96) rfl (by decide) hm1
  obtain ⟨u32c0, hm1⟩ := carve_r_cbs (h520p 80) rfl (by decide) hm1
  obtain ⟨gctx0, hm1⟩ := carve_r_cbs (h520p 64) rfl (by decide) hm1
  obtain ⟨pfx0, hm1⟩ := carve_r_cbs (h520p 48) rfl (by decide) hm1
  obtain ⟨fl0, hm1⟩ := carve_r_cbs (h520p 32) rfl (by decide) hm1
  obtain ⟨frame0, hm1⟩ := carve_r_cbs (h520p 16) rfl (by decide) hm1
  obtain ⟨cbs0, hm1⟩ := CBS.of_region_frame (m := m) hm1
  exact ⟨cbs0, frame0, fl0, pfx0, gctx0, u32c0, gol0, tu80, tu320, hm1⟩
private theorem merge_cbs_scr_688 (scrPtr : BitVec 64) (expected slack520 : List UInt8)
    (hsl : expected.length + slack520.length = 520)
    (cbs frame fl pfx gctx u32c : CBS) (gol : BitVec 16) (tu8 : BitVec 8) (tu32 : BitVec 32)
    (R : Mem 64 → Prop) {m : Mem 64}
    (hm : (Eq (cbs.At (scrPtr + 520#64)) ⋆ (Eq (frame.At (scrPtr + 536#64)) ⋆
      (Eq (fl.At (scrPtr + 552#64)) ⋆ (Eq (pfx.At (scrPtr + 568#64)) ⋆
      (Eq (gctx.At (scrPtr + 584#64)) ⋆ (Eq (u32c.At (scrPtr + 600#64)) ⋆
      (cell (t := i16) (scrPtr + 616#64) gol ⋆ (region (scrPtr + 618#64) 6 ⋆
      (cell (t := i8) (scrPtr + 624#64) tu8 ⋆ (region (scrPtr + 625#64) 7 ⋆
      (cell (t := i32) (scrPtr + 632#64) tu32 ⋆ (region (scrPtr + 636#64) 52 ⋆
      (Eq (expected.At scrPtr) ⋆
        (Eq (slack520.At (scrPtr + BitVec.ofNat 64 expected.length)) ⋆ R)))))))))))))) m) :
    ∃ (outTail : List UInt8), outTail.length = 688 - expected.length ∧
      (Eq ((expected ++ outTail).At scrPtr) ⋆ R) m := by
  have h520p : ∀ k : Nat, scrPtr + 520#64 + BitVec.ofNat 64 k =
      scrPtr + BitVec.ofNat 64 (520 + k) := fun k => ptr_add_ofNat_assoc scrPtr 520 k
  have hmReg := sep_mono_l cbs_to_reg_p m hm
  have hmReg := mrg_atom_step cbs_to_reg_p (h520p 16).symm rfl (by decide) hmReg
  have hmReg := mrg_atom_step cbs_to_reg_p (h520p 32).symm rfl (by decide) hmReg
  have hmReg := mrg_atom_step cbs_to_reg_p (h520p 48).symm rfl (by decide) hmReg
  have hmReg := mrg_atom_step cbs_to_reg_p (h520p 64).symm rfl (by decide) hmReg
  have hmReg := mrg_atom_step cbs_to_reg_p (h520p 80).symm rfl (by decide) hmReg
  have hmReg := mrg_atom_step cell16_to_reg_p (h520p 96).symm rfl (by decide) hmReg
  have hmReg := mrg_reg_step 98 6 104 (h520p 98).symm rfl (by decide) hmReg
  have hmReg := mrg_atom_step cell8_to_reg_p (h520p 104).symm rfl (by decide) hmReg
  have hmReg := mrg_reg_step 105 7 112 (h520p 105).symm rfl (by decide) hmReg
  have hmReg := mrg_atom_step cell32_to_reg_p (h520p 112).symm rfl (by decide) hmReg
  have hmReg := mrg_reg_step 116 52 168 (h520p 116).symm rfl (by decide) hmReg
  obtain ⟨tail168, htail168L, hm2⟩ := region_sep_elim hmReg
  have htot688 : expected.length + (slack520.length + tail168.length) = 688 := by
    rw [← Nat.add_assoc, hsl, htail168L]
  refine ⟨slack520 ++ tail168, by
    rw [List.length_append]; exact (nat_sub_eq_of_add htot688).symm, ?_⟩
  have hp520 : scrPtr + 520#64 =
      scrPtr + BitVec.ofNat 64 expected.length + BitVec.ofNat 64 slack520.length := by
    rw [ptr_add_ofNat_assoc, hsl]
  rw [hp520] at hm2
  have hm3 : ((Eq (expected.At scrPtr) ⋆
    (Eq (slack520.At (scrPtr + BitVec.ofNat 64 expected.length)) ⋆
      Eq (tail168.At (scrPtr + BitVec.ofNat 64 expected.length +
        BitVec.ofNat 64 slack520.length)))) ⋆ R) m := fperm% hm2
  rwa [← eq_append_At (scrPtr + BitVec.ofNat 64 expected.length) slack520 tail168
      (rt_le_u64_le (htot688 ▸ Nat.le_add_left _ _)),
    ← eq_append_At scrPtr expected (slack520 ++ tail168)
      (by rw [List.length_append, htot688]; decide)] at hm3

/-! ## 4. Branchless Success & Cursor-Advancing Helpers for `cbs_cbb_roundtrip_entry` -/
private def IsWrite (buf' buf pfx : List UInt8) (pos : Nat) : Prop :=
  buf' = buf.take pos ++ pfx ++ buf.drop (pos + pfx.length)
private theorem cbbNode_false_intro (p next : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cbbRootHdr p next ⋆ R) m) : (cbbNode false p next (p + 16#64) 0#64 0#8 ⋆ R) m :=
  sep_pure_l.mpr ⟨rfl, h⟩
private theorem cbbNode_false_elim (p next : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cbbNode false p next (p + 16#64) 0#64 0#8 ⋆ R) m) : (cbbRootHdr p next ⋆ R) m :=
  (sep_pure_l.mp h).2
private abbrev cbbBufSt (buf len cap : BitVec 64) : cbb_buffer_st := ⟨buf, len, cap, 0#32, 0#32⟩
private theorem cbbBufSt_error (buf len cap : BitVec 64) : (cbbBufSt buf len cap).error = 0#1 := by
  dsimp only [cbbBufSt, cbb_buffer_st.error]; decide
private theorem cbbBufSt_not_error (buf len cap : BitVec 64) :
    ¬ ((cbbBufSt buf len cap).error ≠ 0#1) := by
  simp [cbbBufSt_error]
private theorem cbbFlushChainPure_u8_one {bufBs : List UInt8} {baseLen baseCap chPtr chOff : BitVec
    64} (hc1 : chOff.toNat + 1 < 2 ^ 64 ∧ chOff.toNat + 1 ≤ baseLen.toNat ∧ baseLen.toNat ≤
    baseCap.toNat) (hc2 : baseLen.toNat - (chOff.toNat + 1) < 256) : cbbFlushChainPure bufBs baseLen
    baseCap [⟨chPtr, chOff, 1#8⟩] = some (bufBs.take chOff.toNat ++ [UInt8.ofNat (baseLen.toNat -
    (chOff.toNat + 1))] ++ bufBs.drop (chOff.toNat + 1)) := by
  simp only [cbbFlushChainPure, cbbFlushChildPure, show (1#8 : BitVec 8).toNat = 1 from rfl,
    Nat.pow_one]
  rw [ite_eq_left hc1, ite_eq_left hc2, encodeBE_1, Nat.mod_eq_of_lt hc2]
private theorem cbbFlushChainPure_u16_one {bufBs : List UInt8} {baseLen baseCap chPtr chOff : BitVec
    64} (hc1 : chOff.toNat + 2 < 2 ^ 64 ∧ chOff.toNat + 2 ≤ baseLen.toNat ∧ baseLen.toNat ≤
    baseCap.toNat) (hc2 : baseLen.toNat - (chOff.toNat + 2) < 65536) : cbbFlushChainPure bufBs
    baseLen baseCap [⟨chPtr, chOff, 2#8⟩] = some (bufBs.take chOff.toNat ++ encodeU16BE
    (baseLen.toNat - (chOff.toNat + 2)) ++ bufBs.drop (chOff.toNat + 2)) := by
  simp only [cbbFlushChainPure, cbbFlushChildPure, show (2#8 : BitVec 8).toNat = 2 from rfl,
    show (256 : Nat) ^ 2 = 65536 by decide]
  rw [ite_eq_left hc1, ite_eq_left hc2, encodeBE_2]
private theorem cbbNode_false_elim_one {p next : BitVec 64} (m : Mem 64)
    (h : cbbNode false p next (p + 16#64) 0#64 0#8 m) : cbbRootHdr p next m := h.2
private theorem cbbNode_false_intro_one {p next : BitVec 64} (m : Mem 64)
    (h : cbbRootHdr p next m) : cbbNode false p next (p + 16#64) 0#64 0#8 m := ⟨rfl, h⟩
private theorem cbbRoot_post_elim {p next : BitVec 64} {B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (cbbNode false p next (p + 16#64) 0#64 0#8 ⋆ B ⋆ emp ⋆ C ⋆ D ⋆ E) m) :
    (cbbRootHdr p next ⋆ B ⋆ C ⋆ D ⋆ E) m :=
  sep_mono_l (sep_mono_l (sep_mono_l (sep_mono_l cbbNode_false_elim_one))) m (sep_emp_3.mp h)
private theorem cbbWithFlush_child_empty {cbbPtr basePtr offset : BitVec 64} {pendLen : BitVec 8}
    {cbbBuf cbbLen cbbCap : BitVec 64} {bufBs : List UInt8} {extraPre R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {cont}
    (hne : basePtr ≠ 0#64) (hbufL : bufBs.length = cbbCap.toNat)
    (hm : (cbbChildSlot cbbPtr 0#64 basePtr offset pendLen ⋆
      Eq ((cbbBufSt cbbBuf cbbLen cbbCap).At basePtr) ⋆ Eq (bufBs.At cbbBuf) ⋆
      extraPre ⋆ R) m)
    (hcont : cont true basePtr offset pendLen [] (cbbBufSt cbbBuf cbbLen cbbCap) bufBs R) :
    cbbWithFlush cbbPtr m Q extraPre cont :=
  ⟨true, basePtr, offset, pendLen, [], R, if_neg_intro hne ⟨cbbBufSt cbbBuf cbbLen cbbCap,
    if_neg_intro (cbbBufSt_not_error cbbBuf cbbLen cbbCap) ⟨bufBs, hbufL,
      sep_emp_2_5.mpr hm, hcont⟩⟩⟩
private theorem cbbWithFlush_child_empty_noExtra {cbbPtr basePtr offset : BitVec 64}
    {pendLen : BitVec 8} {cbbBuf cbbLen cbbCap : BitVec 64} {bufBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {cont}
    (hne : basePtr ≠ 0#64) (hbufL : bufBs.length = cbbCap.toNat)
    (hm : (cbbChildSlot cbbPtr 0#64 basePtr offset pendLen ⋆
      Eq ((cbbBufSt cbbBuf cbbLen cbbCap).At basePtr) ⋆ Eq (bufBs.At cbbBuf) ⋆ R) m)
    (hcont : cont true basePtr offset pendLen [] (cbbBufSt cbbBuf cbbLen cbbCap) bufBs R) :
    cbbWithFlush cbbPtr m Q emp cont :=
  cbbWithFlush_child_empty hne hbufL (sep_emp_4_5.mpr hm) hcont
private theorem cbbWithFlush_root_empty {cbbPtr cbbBuf cbbLen cbbCap : BitVec 64}
    {bufBs : List UInt8} {extraPre R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {cont}
    (hne : cbbPtr + 16#64 ≠ 0#64) (hbufL : bufBs.length = cbbCap.toNat)
    (hm : (cbbRootHdr cbbPtr 0#64 ⋆ Eq ((cbbBufSt cbbBuf cbbLen cbbCap).At (cbbPtr + 16#64)) ⋆
      Eq (bufBs.At cbbBuf) ⋆ extraPre ⋆ R) m)
    (hcont : cont false (cbbPtr + 16#64) 0#64 0#8 [] (cbbBufSt cbbBuf cbbLen cbbCap) bufBs R) :
    cbbWithFlush cbbPtr m Q extraPre cont :=
  ⟨false, cbbPtr + 16#64, 0#64, 0#8, [], R, if_neg_intro hne ⟨cbbBufSt cbbBuf cbbLen cbbCap,
    if_neg_intro (cbbBufSt_not_error cbbBuf cbbLen cbbCap) ⟨bufBs, hbufL,
      sep_mono_l (sep_mono_l (sep_mono_l (sep_mono_l (sep_mono_l cbbNode_false_intro_one)))) m
        (sep_emp_2_5.mpr hm), hcont⟩⟩⟩
private theorem cbbChain_one_intro {A : Mem 64 → Prop} {chPtr basePtr chOff : BitVec 64}
    {pendLen : BitVec 8} (hchNe : chPtr ≠ 0#64) (m : Mem 64)
    (hm : (A ⋆ cbbChildSlot chPtr 0#64 basePtr chOff pendLen) m) :
    (A ⋆ cbbChain basePtr [⟨chPtr, chOff, pendLen⟩]) m :=
  sep_mono_r (fun _ h => ⟨hchNe, by change (cbbChildSlot chPtr 0#64 basePtr chOff pendLen ⋆ emp) _
                                    rw [sep_emp]; exact h⟩) hm
private theorem cbbWithFlush_child_u8 {cbbPtr chPtr basePtr offset chOff : BitVec 64}
    {pendLen : BitVec 8} {cbbBuf cbbLen cbbCap : BitVec 64} {bufBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {cont}
    (hne : basePtr ≠ 0#64) (hchNe : chPtr ≠ 0#64) (hbufL : bufBs.length = cbbCap.toNat)
    (hc1 : chOff.toNat + 1 < 2 ^ 64 ∧ chOff.toNat + 1 ≤ cbbLen.toNat ∧
      cbbLen.toNat ≤ cbbCap.toNat)
    (hlt : cbbLen.toNat - (chOff.toNat + 1) < 256)
    (hm : (cbbChildSlot cbbPtr chPtr basePtr offset pendLen ⋆
      cbbChildSlot chPtr 0#64 basePtr chOff 1#8 ⋆
      Eq ((cbbBufSt cbbBuf cbbLen cbbCap).At basePtr) ⋆ Eq (bufBs.At cbbBuf) ⋆ R) m)
    (hcont : cont true basePtr offset pendLen [⟨chPtr, chOff, 1#8⟩] (cbbBufSt cbbBuf cbbLen cbbCap)
      (bufBs.take chOff.toNat ++ [UInt8.ofNat (cbbLen.toNat - (chOff.toNat + 1))] ++
        bufBs.drop (chOff.toNat + 1)) R) :
    cbbWithFlush cbbPtr m Q emp cont :=
  ⟨true, basePtr, offset, pendLen, [⟨chPtr, chOff, 1#8⟩], R,
    if_neg_intro hne ⟨cbbBufSt cbbBuf cbbLen cbbCap,
      if_neg_intro (cbbBufSt_not_error cbbBuf cbbLen cbbCap) ⟨bufBs, hbufL,
        sep_mono_l (sep_mono_l (sep_mono_l (sep_mono_l (cbbChain_one_intro hchNe)))) m
          (sep_emp_4_5.mpr hm),
        by rw [cbbFlushChainPure_u8_one hc1 hlt]; exact hcont⟩⟩⟩
private theorem cbbFlushRegions_one_elim {A B C D : Mem 64 → Prop} {chPtr chOff : BitVec 64}
    {pl : BitVec 8} (m : Mem 64)
    (h : (A ⋆ cbbFlushedRegions [⟨chPtr, chOff, pl⟩] ⋆ B ⋆ C ⋆ D) m) :
    (A ⋆ region chPtr 48 ⋆ B ⋆ C ⋆ D) m :=
  sep_mono_l (sep_mono_l (sep_mono_l (sep_mono_r' fun _ h0 => by
    change (region chPtr 48 ⋆ emp) _ at h0; rw [sep_emp] at h0; exact h0))) m h
private noncomputable def cbbAddU16LPRootOkSpec : Spec [i64, i64] [i32] :=
  fun (cbbPtr, outPtr, ()) m Q _ =>
    ∃ (cbbBuf cbbLen cbbCap : BitVec 64) (bufBs : List UInt8) (R : Mem 64 → Prop),
      cbbPtr + 16#64 ≠ 0#64 ∧ bufBs.length = cbbCap.toNat ∧
      cbbLen.toNat + 2 ≤ cbbCap.toNat ∧
      (cbbRootHdr cbbPtr 0#64 ⋆
        Eq ((cbbBufSt cbbBuf cbbLen cbbCap).At (cbbPtr + 16#64)) ⋆ Eq (bufBs.At cbbBuf) ⋆
        region outPtr 48 ⋆ R) m ∧
      ∀ (bufBs' : List UInt8), bufBs'.length = cbbCap.toNat →
        IsWrite bufBs' bufBs [0, 0] cbbLen.toNat →
        ∀ m', (cbbRootHdr cbbPtr outPtr ⋆ cbbChildSlot outPtr 0#64 (cbbPtr + 16#64) cbbLen 2#8 ⋆
          Eq ((cbbBufSt cbbBuf (cbbLen + 2#64) cbbCap).At (cbbPtr + 16#64)) ⋆
          Eq (bufBs'.At cbbBuf) ⋆ R) m' → Q (1#32, ()) m'
private theorem has_cbbAddU16LPRootOk {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_add_u16_length_prefixed" cbbAddU16LPRootOkSpec := by
  have hbase := h.has
    (e := ⟨"CBB_add_u16_length_prefixed", [i64, i64], [i32], cbbAddU16LenPrefixedSpec, true⟩)
    (List.mem_of_getElem? (i := 36) rfl) (by xfree)
  rintro ⟨cbbPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbbBuf, cbbLen, cbbCap, bufBs, R, hne, hbufL, hok, hm, hQ⟩
  exact hbase _ m Q X <| cbbWithFlush_root_empty hne hbufL hm <|
    if_pos_intro hok fun m' hm' => hQ _ (len_splice hbufL hok) rfl m' (cbbRoot_post_elim hm')
private noncomputable def cbbAddU8LPChildOkSpec : Spec [i64, i64] [i32] :=
  fun (cbbPtr, outPtr, ()) m Q _ =>
    ∃ (basePtr offset : BitVec 64) (pendLen : BitVec 8) (cbbBuf cbbLen cbbCap : BitVec 64)
      (bufBs : List UInt8) (R : Mem 64 → Prop),
      basePtr ≠ 0#64 ∧ bufBs.length = cbbCap.toNat ∧ cbbLen.toNat + 1 ≤ cbbCap.toNat ∧
      (cbbChildSlot cbbPtr 0#64 basePtr offset pendLen ⋆
        Eq ((cbbBufSt cbbBuf cbbLen cbbCap).At basePtr) ⋆
        Eq (bufBs.At cbbBuf) ⋆ region outPtr 48 ⋆ R) m ∧
      ∀ (bufBs' : List UInt8), bufBs'.length = cbbCap.toNat →
        IsWrite bufBs' bufBs [0] cbbLen.toNat →
        ∀ m', (cbbChildSlot cbbPtr outPtr basePtr offset pendLen ⋆
          cbbChildSlot outPtr 0#64 basePtr cbbLen 1#8 ⋆
          Eq ((cbbBufSt cbbBuf (cbbLen + 1#64) cbbCap).At basePtr) ⋆
          Eq (bufBs'.At cbbBuf) ⋆ R) m' → Q (1#32, ()) m'
private theorem has_cbbAddU8LPChildOk {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_add_u8_length_prefixed" cbbAddU8LPChildOkSpec := by
  have hbase := h.has
    (e := ⟨"CBB_add_u8_length_prefixed", [i64, i64], [i32], cbbAddU8LenPrefixedSpec, true⟩)
    (List.mem_of_getElem? (i := 35) rfl) (by xfree)
  rintro ⟨cbbPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨basePtr, offset, pendLen, cbbBuf, cbbLen, cbbCap, bufBs, R, hne, hbufL, hok, hm, hQ⟩
  exact hbase _ m Q X <| cbbWithFlush_child_empty hne hbufL hm <|
    if_pos_intro hok fun m' hm' => hQ _ (len_splice hbufL hok) rfl m' (sep_emp_3.mp hm')
private noncomputable def cbbAddU8ChildOkSpec : Spec [i64, i8] [i32] :=
  fun (cbbPtr, v, ()) m Q _ =>
    ∃ (basePtr offset : BitVec 64) (pendLen : BitVec 8) (cbbBuf cbbLen cbbCap : BitVec 64)
      (bufBs : List UInt8) (R : Mem 64 → Prop),
      basePtr ≠ 0#64 ∧ bufBs.length = cbbCap.toNat ∧ cbbLen.toNat + 1 ≤ cbbCap.toNat ∧
      (cbbChildSlot cbbPtr 0#64 basePtr offset pendLen ⋆
        Eq ((cbbBufSt cbbBuf cbbLen cbbCap).At basePtr) ⋆ Eq (bufBs.At cbbBuf) ⋆ R) m ∧
      ∀ (bufBs' : List UInt8), bufBs'.length = cbbCap.toNat →
        IsWrite bufBs' bufBs [UInt8.ofNat v.toNat] cbbLen.toNat →
        ∀ m', (cbbChildSlot cbbPtr 0#64 basePtr offset pendLen ⋆
          Eq ((cbbBufSt cbbBuf (cbbLen + 1#64) cbbCap).At basePtr) ⋆
          Eq (bufBs'.At cbbBuf) ⋆ R) m' → Q (1#32, ()) m'
private theorem has_cbbAddU8ChildOk {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_add_u8" cbbAddU8ChildOkSpec := by
  have hbase := h.has (e := ⟨"CBB_add_u8", [i64, i8], [i32], cbbAddU8Spec, true⟩)
    (List.mem_of_getElem? (i := 29) rfl) (by xfree)
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X
    ⟨basePtr, offset, pendLen, cbbBuf, cbbLen, cbbCap, bufBs, R, hne, hbufL, hok, hm, hQ⟩
  exact hbase _ m Q X <| cbbWithFlush_child_empty_noExtra hne hbufL hm <|
    if_pos_intro hok fun m' hm' => hQ _ (len_splice hbufL hok) rfl m' (sep_emp_2.mp hm')
private noncomputable def cbbAddU16ChildOkSpec : Spec [i64, i16] [i32] :=
  fun (cbbPtr, v, ()) m Q _ =>
    ∃ (basePtr offset : BitVec 64) (pendLen : BitVec 8) (cbbBuf cbbLen cbbCap : BitVec 64)
      (bufBs : List UInt8) (R : Mem 64 → Prop),
      basePtr ≠ 0#64 ∧ bufBs.length = cbbCap.toNat ∧ cbbLen.toNat + 2 ≤ cbbCap.toNat ∧
      (cbbChildSlot cbbPtr 0#64 basePtr offset pendLen ⋆
        Eq ((cbbBufSt cbbBuf cbbLen cbbCap).At basePtr) ⋆ Eq (bufBs.At cbbBuf) ⋆ R) m ∧
      ∀ (bufBs' : List UInt8), bufBs'.length = cbbCap.toNat →
        IsWrite bufBs' bufBs (encodeU16BE v.toNat) cbbLen.toNat →
        ∀ m', (cbbChildSlot cbbPtr 0#64 basePtr offset pendLen ⋆
          Eq ((cbbBufSt cbbBuf (cbbLen + 2#64) cbbCap).At basePtr) ⋆
          Eq (bufBs'.At cbbBuf) ⋆ R) m' → Q (1#32, ()) m'
private theorem has_cbbAddU16ChildOk {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_add_u16" cbbAddU16ChildOkSpec := by
  have hbase := h.has (e := ⟨"CBB_add_u16", [i64, i16], [i32], cbbAddU16Spec, true⟩)
    (List.mem_of_getElem? (i := 30) rfl) (by xfree)
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X
    ⟨basePtr, offset, pendLen, cbbBuf, cbbLen, cbbCap, bufBs, R, hne, hbufL, hok, hm, hQ⟩
  exact hbase _ m Q X <| cbbWithFlush_child_empty_noExtra hne hbufL hm <|
    if_pos_intro hok fun m' hm' => hQ _ (len_splice hbufL hok) rfl m' (sep_emp_2.mp hm')
private noncomputable def cbbAddBytesChildOkSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbbPtr, dataPtr, len, ()) m Q _ =>
    ∃ (basePtr offset : BitVec 64) (pendLen : BitVec 8) (cbbBuf cbbLen cbbCap : BitVec 64)
      (bufBs dataBs : List UInt8) (R : Mem 64 → Prop),
      basePtr ≠ 0#64 ∧ bufBs.length = cbbCap.toNat ∧
      dataBs.length = len.toNat ∧ cbbLen.toNat + len.toNat ≤ cbbCap.toNat ∧
      (cbbChildSlot cbbPtr 0#64 basePtr offset pendLen ⋆
        Eq ((cbbBufSt cbbBuf cbbLen cbbCap).At basePtr) ⋆
        Eq (bufBs.At cbbBuf) ⋆ Eq (dataBs.At dataPtr) ⋆ R) m ∧
      ∀ (bufBs' : List UInt8), bufBs'.length = cbbCap.toNat →
        IsWrite bufBs' bufBs dataBs cbbLen.toNat →
        ∀ m', (cbbChildSlot cbbPtr 0#64 basePtr offset pendLen ⋆
          Eq ((cbbBufSt cbbBuf (cbbLen + len) cbbCap).At basePtr) ⋆
          Eq (bufBs'.At cbbBuf) ⋆ Eq (dataBs.At dataPtr) ⋆ R) m' → Q (1#32, ()) m'
private theorem has_cbbAddBytesChildOk {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_add_bytes" cbbAddBytesChildOkSpec := by
  have hbase := h.has (e := ⟨"CBB_add_bytes", [i64, i64, i64], [i32], cbbAddBytesSpec, true⟩)
    (List.mem_of_getElem? (i := 28) rfl) (by xfree)
  rintro ⟨cbbPtr, dataPtr, len, ⟨⟩⟩ m Q X
    ⟨basePtr, offset, pendLen, cbbBuf, cbbLen, cbbCap, bufBs, dataBs, R,
      hne, hbufL, hdataL, hok, hm, hQ⟩
  exact hbase _ m Q X ⟨dataBs, hdataL, cbbWithFlush_child_empty hne hbufL hm <|
    if_pos_intro hok fun m' hm' => by
      have h1 := sep_emp_2_5.mp hm'; rw [← hdataL] at h1
      exact hQ _ (len_splice hbufL (hdataL.symm ▸ hok)) rfl m' h1⟩
private noncomputable def cbbFlushU8ChildOkSpec : Spec [i64] [i32] :=
  fun (cbbPtr, ()) m Q _ =>
    ∃ (chPtr basePtr offset chOff : BitVec 64) (pendLen : BitVec 8)
      (cbbBuf cbbLen cbbCap : BitVec 64) (bufBs : List UInt8) (R : Mem 64 → Prop),
      basePtr ≠ 0#64 ∧ chPtr ≠ 0#64 ∧ bufBs.length = cbbCap.toNat ∧
      chOff.toNat + 1 < 2 ^ 64 ∧ chOff.toNat + 1 ≤ cbbLen.toNat ∧
      cbbLen.toNat ≤ cbbCap.toNat ∧ cbbLen.toNat - (chOff.toNat + 1) < 256 ∧
      (cbbChildSlot cbbPtr chPtr basePtr offset pendLen ⋆
        cbbChildSlot chPtr 0#64 basePtr chOff 1#8 ⋆
        Eq ((cbbBufSt cbbBuf cbbLen cbbCap).At basePtr) ⋆ Eq (bufBs.At cbbBuf) ⋆ R) m ∧
      ∀ (bufBs' : List UInt8), bufBs'.length = cbbCap.toNat →
        IsWrite bufBs' bufBs [UInt8.ofNat (cbbLen.toNat - (chOff.toNat + 1))] chOff.toNat →
        ∀ m', (cbbChildSlot cbbPtr 0#64 basePtr offset pendLen ⋆ region chPtr 48 ⋆
          Eq ((cbbBufSt cbbBuf cbbLen cbbCap).At basePtr) ⋆ Eq (bufBs'.At cbbBuf) ⋆ R) m' →
          Q (1#32, ()) m'
private theorem has_cbbFlushU8ChildOk {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_flush" cbbFlushU8ChildOkSpec := by
  have hbase := has_cbbFlush h
  rintro ⟨cbbPtr, ⟨⟩⟩ m Q X
    ⟨chPtr, basePtr, offset, chOff, pendLen, cbbBuf, cbbLen, cbbCap, bufBs, R,
      hne, hchNe, hbufL, hc1, hc2, hc3, hlt, hm, hQ⟩
  refine hbase _ m Q X ⟨true, basePtr, offset, pendLen, [⟨chPtr, chOff, 1#8⟩], R,
    if_neg_intro hne ⟨cbbBufSt cbbBuf cbbLen cbbCap,
      if_neg_intro (cbbBufSt_not_error cbbBuf cbbLen cbbCap) ⟨bufBs, hbufL,
        sep_mono_l (sep_mono_l (sep_mono_l (cbbChain_one_intro hchNe))) m hm, ?_⟩⟩⟩
  rw [cbbFlushChainPure_u8_one ⟨hc1, hc2, hc3⟩ hlt]
  exact fun m' hm' => hQ _ (len_splice hbufL (Nat.le_trans hc2 hc3)) rfl m'
    (cbbFlushRegions_one_elim m' hm')
private noncomputable def cbbAddU24ChildFlushU8OkSpec : Spec [i64, i32] [i32] :=
  fun (cbbPtr, v, ()) m Q _ =>
    ∃ (chPtr basePtr offset chOff : BitVec 64) (pendLen : BitVec 8)
      (cbbBuf cbbLen cbbCap : BitVec 64) (bufBs : List UInt8) (R : Mem 64 → Prop),
      basePtr ≠ 0#64 ∧ chPtr ≠ 0#64 ∧ bufBs.length = cbbCap.toNat ∧
      chOff.toNat + 1 < 2 ^ 64 ∧ chOff.toNat + 1 ≤ cbbLen.toNat ∧
      cbbLen.toNat ≤ cbbCap.toNat ∧ cbbLen.toNat - (chOff.toNat + 1) < 256 ∧
      v.toNat < 2 ^ 24 ∧ cbbLen.toNat + 3 ≤ cbbCap.toNat ∧
      (cbbChildSlot cbbPtr chPtr basePtr offset pendLen ⋆
        cbbChildSlot chPtr 0#64 basePtr chOff 1#8 ⋆
        Eq ((cbbBufSt cbbBuf cbbLen cbbCap).At basePtr) ⋆ Eq (bufBs.At cbbBuf) ⋆ R) m ∧
      ∀ (bufBs1 bufBs2 : List UInt8), bufBs1.length = cbbCap.toNat →
        IsWrite bufBs1 bufBs [UInt8.ofNat (cbbLen.toNat - (chOff.toNat + 1))] chOff.toNat →
        bufBs2.length = cbbCap.toNat →
        IsWrite bufBs2 bufBs1 (encodeU24BE v.toNat) cbbLen.toNat →
        ∀ m', (cbbChildSlot cbbPtr 0#64 basePtr offset pendLen ⋆ region chPtr 48 ⋆
          Eq ((cbbBufSt cbbBuf (cbbLen + 3#64) cbbCap).At basePtr) ⋆
          Eq (bufBs2.At cbbBuf) ⋆ R) m' → Q (1#32, ()) m'
private theorem has_cbbAddU24ChildFlushU8Ok {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_add_u24" cbbAddU24ChildFlushU8OkSpec := by
  have hbase := h.has (e := ⟨"CBB_add_u24", [i64, i32], [i32], cbbAddU24Spec, true⟩)
    (List.mem_of_getElem? (i := 31) rfl) (by xfree)
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X
    ⟨chPtr, basePtr, offset, chOff, pendLen, cbbBuf, cbbLen, cbbCap, bufBs, R,
      hne, hchNe, hbufL, hc1, hc2, hc3, hlt, hv, hok, hm, hQ⟩
  exact hbase _ m Q X <| cbbWithFlush_child_u8 hne hchNe hbufL ⟨hc1, hc2, hc3⟩ hlt hm <|
    if_pos_intro ⟨hv, hok⟩ fun m' hm' => by
      have h1L := len_splice (pfx := [UInt8.ofNat (cbbLen.toNat - (chOff.toNat + 1))]) hbufL
        (Nat.le_trans hc2 hc3)
      exact hQ _ _ h1L rfl (len_splice (pfx := encodeU24BE v.toNat) h1L hok) rfl m'
        (cbbFlushRegions_one_elim m' hm')
private noncomputable def cbbFinishU16RootOkSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbbPtr, outDataPtr, outLenPtr, ()) m Q _ =>
    ∃ (chPtr chOff d0 l0 cbbBuf cbbLen cbbCap : BitVec 64) (bufBs : List UInt8)
      (R : Mem 64 → Prop),
      cbbPtr + 16#64 ≠ 0#64 ∧ chPtr ≠ 0#64 ∧ outDataPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
      bufBs.length = cbbCap.toNat ∧
      chOff.toNat + 2 < 2 ^ 64 ∧ chOff.toNat + 2 ≤ cbbLen.toNat ∧
      cbbLen.toNat ≤ cbbCap.toNat ∧ cbbLen.toNat - (chOff.toNat + 2) < 65536 ∧
      (cbbRootHdr cbbPtr chPtr ⋆ cbbChildSlot chPtr 0#64 (cbbPtr + 16#64) chOff 2#8 ⋆
        Eq ((cbbBufSt cbbBuf cbbLen cbbCap).At (cbbPtr + 16#64)) ⋆ Eq (bufBs.At cbbBuf) ⋆
        cell64 outDataPtr d0 ⋆ cell64 outLenPtr l0 ⋆ R) m ∧
      ∀ (bufBs' : List UInt8), bufBs'.length = cbbCap.toNat →
        IsWrite bufBs' bufBs (encodeU16BE (cbbLen.toNat - (chOff.toNat + 2))) chOff.toNat →
        ∀ m', (cbbRootHdr cbbPtr 0#64 ⋆ region chPtr 48 ⋆
          Eq ((cbbBufSt 0#64 cbbLen cbbCap).At (cbbPtr + 16#64)) ⋆
          Eq (bufBs'.At cbbBuf) ⋆ cell64 outDataPtr cbbBuf ⋆
          cell64 outLenPtr cbbLen ⋆ R) m' → Q (1#32, ()) m'
private theorem has_cbbFinishU16RootOk {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_finish" cbbFinishU16RootOkSpec := by
  have hbase := h.has (e := ⟨"CBB_finish", [i64, i64, i64], [i32], cbbFinishSpec, true⟩)
    (List.mem_of_getElem? (i := 22) rfl) (by xfree)
  rintro ⟨cbbPtr, outDataPtr, outLenPtr, ⟨⟩⟩ m Q X
    ⟨chPtr, chOff, d0, l0, cbbBuf, cbbLen, cbbCap, bufBs, R,
      hne16, hchNe, hdNe, hlNe, hbufL, hc1, hc2, hc3, hlt, hm, hQ⟩
  refine hbase _ m Q X ⟨false, chPtr, cbbPtr + 16#64, 0#64, 0#8, R,
    ⟨[⟨chPtr, chOff, 2#8⟩], cbbBufSt cbbBuf cbbLen cbbCap, bufBs, d0, l0,
      rfl, hne16, cbbBufSt_error cbbBuf cbbLen cbbCap, hbufL, ?_, ?_⟩⟩
  · rw [ite_eq_right hdNe, ite_eq_right hlNe]
    exact sep_mono_l (sep_mono_l (sep_mono_l (sep_mono_l (sep_mono_l
      (cbbChain_one_intro hchNe))))) m hm
  · rw [cbbFlushChainPure_u16_one ⟨hc1, hc2, hc3⟩ hlt, ite_eq_right hdNe, ite_eq_right hlNe]
    exact fun m' hm' => hQ _ (len_splice (pfx := encodeU16BE (cbbLen.toNat - (chOff.toNat + 2)))
      hbufL (Nat.le_trans hc2 hc3)) rfl m'
      (sep_mono_l (sep_mono_l (cbbFlushRegions_one_elim (B := _) (C := _) (D := _))) m' hm')
private noncomputable def cbsGetU8DropSpec : Spec [i64, i64] [i32] :=
  fun (cbsPtr, outPtr, ()) m Q _ =>
    ∃ (cbsData cbsLen : BitVec 64) (bs : List UInt8) (out0 : BitVec 8) (R : Mem 64 → Prop),
      bs.length = cbsLen.toNat ∧ 1 ≤ bs.length ∧
      (Eq (({ data := cbsData, len := cbsLen } : CBS).At cbsPtr) ⋆
        Eq (bs.At cbsData) ⋆ cell (t := i8) outPtr out0 ⋆ R) m ∧
      ∀ m', (Eq (({ data := cbsData + 1#64, len := cbsLen - 1#64 } : CBS).At cbsPtr) ⋆
        Eq ((bs.take 1).At cbsData) ⋆ Eq ((bs.drop 1).At (cbsData + 1#64)) ⋆
        cell (t := i8) outPtr (bs.getD 0 0).toBitVec ⋆ R) m' → Q (1#32, ()) m'
private theorem eq_take_drop_At {bs : List UInt8} {p sz : BitVec 64} (k : Nat)
    (hk : k ≤ bs.length) (hlen : bs.length = sz.toNat) :
    Eq (bs.At p) = (Eq ((bs.take k).At p) ⋆ Eq ((bs.drop k).At (p + BitVec.ofNat 64 k))) := by
  have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt sz.isLt
  have htk : (bs.take k).length = k := List.length_take_of_le hk
  conv => lhs; rw [← List.take_append_drop k bs]
  rw [eq_append_At p _ _ (by rw [htk, List.length_drop, Nat.add_sub_cancel' hk]; exact hfit), htk]
private theorem has_cbsGetU8Drop {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_get_u8" cbsGetU8DropSpec := by
  have hbase := h.has (e := ⟨"CBS_get_u8", [i64, i64], [i32], cbsGetU8Spec, true⟩)
    (List.mem_of_getElem? (i := 4) rfl) (by xfree)
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbsData, cbsLen, bs, out0, R, hlen, h1, hm, hQ⟩
  exact hbase _ m Q X ⟨{ data := cbsData, len := cbsLen }, bs, out0, R, hlen, hm,
    dif_pos_intro h1 fun m' hm' => by
      rw [eq_take_drop_At 1 h1 hlen, ← getD_eq_getElem bs 0 0 h1] at hm'
      exact hQ m' (sep_split_2nd hm')⟩
private noncomputable def cbsGetU16AdvSpec : Spec [i64, i64] [i32] :=
  fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs : CBS) (bs : List UInt8) (out0 : BitVec 16) (R : Mem 64 → Prop),
    bs.length = cbs.len.toNat ∧ 2 ≤ bs.length ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ cell (t := i16) outPtr out0 ⋆ R) m ∧
    let v := decodeU16BE (bs.getD 0 0) (bs.getD 1 0)
    ∀ m', (Eq (({ data := cbs.data + 2#64, len := cbs.len - 2#64 } : CBS).At cbsPtr) ⋆
      Eq ((bs.take 2).At cbs.data) ⋆ Eq ((bs.drop 2).At (cbs.data + 2#64)) ⋆
      cell (t := i16) outPtr (BitVec.ofNat 16 v) ⋆ R) m' → Q (1#32, ()) m'
private theorem has_cbsGetU16Adv {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_get_u16" cbsGetU16AdvSpec := by
  have hbase := h.has (e := ⟨"CBS_get_u16", [i64, i64], [i32], cbsGetU16Spec, true⟩)
    (List.mem_of_getElem? (i := 5) rfl) (by xfree)
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, h2, hm, hQ⟩
  exact hbase _ m Q X ⟨cbs, bs, out0, R, hlen, hm, dif_pos_intro h2 fun m' hm' => by
    rw [eq_take_drop_At 2 h2 hlen, ← getD_eq_getElem bs 0 0 (Nat.lt_of_lt_of_le (by decide) h2),
      ← getD_eq_getElem bs 0 1 h2] at hm'
    exact hQ m' (sep_split_2nd hm')⟩
private noncomputable def cbsGetU24AdvSpec : Spec [i64, i64] [i32] :=
  fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs : CBS) (bs : List UInt8) (out0 : BitVec 32) (R : Mem 64 → Prop),
    bs.length = cbs.len.toNat ∧ 3 ≤ bs.length ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ cell (t := i32) outPtr out0 ⋆ R) m ∧
    let v := decodeU24BE (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0)
    ∀ m', (Eq (({ data := cbs.data + 3#64, len := cbs.len - 3#64 } : CBS).At cbsPtr) ⋆
      Eq ((bs.take 3).At cbs.data) ⋆ Eq ((bs.drop 3).At (cbs.data + 3#64)) ⋆
      cell (t := i32) outPtr (BitVec.ofNat 32 v) ⋆ R) m' → Q (1#32, ()) m'
private theorem has_cbsGetU24Adv {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_get_u24" cbsGetU24AdvSpec := by
  have hbase := h.has (e := ⟨"CBS_get_u24", [i64, i64], [i32], cbsGetU24Spec, true⟩)
    (List.mem_of_getElem? (i := 6) rfl) (by xfree)
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, h3, hm, hQ⟩
  exact hbase _ m Q X ⟨cbs, bs, out0, R, hlen, hm, dif_pos_intro h3 fun m' hm' => by
    rw [eq_take_drop_At 3 h3 hlen, ← getD_eq_getElem bs 0 0 (Nat.lt_of_lt_of_le (by decide) h3),
      ← getD_eq_getElem bs 0 1 (Nat.lt_of_lt_of_le (by decide) h3),
      ← getD_eq_getElem bs 0 2 h3] at hm'
    exact hQ m' (sep_split_2nd hm')⟩
private noncomputable def cbsGetU32OkSpec : Spec [i64, i64] [i32] :=
  fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs : CBS) (bs : List UInt8) (out0 : BitVec 32) (R : Mem 64 → Prop),
    bs.length = cbs.len.toNat ∧ 4 ≤ bs.length ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ cell (t := i32) outPtr out0 ⋆ R) m ∧
    let v := decodeU32BE (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0) (bs.getD 3 0)
    ∀ m', (Eq (({ data := cbs.data + 4#64, len := cbs.len - 4#64 } : CBS).At cbsPtr) ⋆
      Eq (bs.At cbs.data) ⋆ cell (t := i32) outPtr (BitVec.ofNat 32 v) ⋆ R) m' → Q (1#32, ()) m'
private theorem has_cbsGetU32Ok {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_get_u32" cbsGetU32OkSpec := by
  have hbase := h.has (e := ⟨"CBS_get_u32", [i64, i64], [i32], cbsGetU32Spec, true⟩)
    (List.mem_of_getElem? (i := 7) rfl) (by xfree)
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, h4, hm, hQ⟩
  exact hbase _ m Q X ⟨cbs, bs, out0, R, hlen, hm, dif_pos_intro h4 fun m' hm' => by
    rw [← getD_eq_getElem bs 0 0 (Nat.lt_of_lt_of_le (by decide) h4),
      ← getD_eq_getElem bs 0 1 (Nat.lt_of_lt_of_le (by decide) h4),
      ← getD_eq_getElem bs 0 2 (Nat.lt_of_lt_of_le (by decide) h4),
      ← getD_eq_getElem bs 0 3 h4] at hm'
    exact hQ m' hm'⟩
private noncomputable def cbsGetBytesAdvSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbsPtr, outPtr, len, ()) m Q _ =>
    ∃ (cbs out0 : CBS) (pfx rest : List UInt8) (R : Mem 64 → Prop),
      pfx.length = len.toNat ∧ pfx.length + rest.length = cbs.len.toNat ∧
      (Eq (cbs.At cbsPtr) ⋆ Eq (out0.At outPtr) ⋆ Eq ((pfx ++ rest).At cbs.data) ⋆ R) m ∧
      ∀ m', (Eq (({ data := cbs.data + len, len := cbs.len - len } : CBS).At cbsPtr) ⋆
        Eq (({ data := cbs.data, len := len } : CBS).At outPtr) ⋆
        Eq (pfx.At cbs.data) ⋆ Eq (rest.At (cbs.data + len)) ⋆ R) m' → Q (1#32, ()) m'
private theorem has_cbsGetBytesAdv {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_get_bytes" cbsGetBytesAdvSpec := by
  have hbase := h.has (e := ⟨"CBS_get_bytes", [i64, i64, i64], [i32], cbsGetBytesSpec, true⟩)
    (List.mem_of_getElem? (i := 9) rfl) (by xfree)
  rintro ⟨cbsPtr, outPtr, len, ⟨⟩⟩ m Q X ⟨cbs, out0, pfx, rest, R, hpfx, hlen, hm, hQ⟩
  exact hbase _ m Q X ⟨cbs, out0, pfx ++ rest, R, by rw [List.length_append, hlen], hm,
    if_pos_intro (by rw [List.length_append, ← hpfx]; exact Nat.le_add_right _ _) fun m' hm' => by
      have hsp := eq_append_At_l (p := cbs.data) (xs := pfx) (ys := rest)
        (by rw [hpfx, BitVec.ofNat_toNat]) (hlen.symm ▸ Nat.le_of_lt cbs.len.isLt) rfl
      rw [hsp] at hm'; exact hQ m' (sep_split_3rd hm')⟩
private noncomputable def cbsGetU8LenPrefixedAdvSpec : Spec [i64, i64] [i32] :=
  fun (cbsPtr, outPtr, ()) m Q _ =>
    ∃ (cbs out0 : CBS) (sub rest : List UInt8) (R : Mem 64 → Prop),
      sub.length < 256 ∧ 1 + sub.length + rest.length = cbs.len.toNat ∧
      (Eq (cbs.At cbsPtr) ⋆ Eq (out0.At outPtr) ⋆
        Eq ((UInt8.ofNat sub.length :: (sub ++ rest)).At cbs.data) ⋆ R) m ∧
      ∀ m', (Eq (({ data := cbs.data + BitVec.ofNat 64 (1 + sub.length),
                    len := cbs.len - BitVec.ofNat 64 (1 + sub.length) } : CBS).At cbsPtr) ⋆
        Eq (({ data := cbs.data + 1#64, len := BitVec.ofNat 64 sub.length } : CBS).At outPtr) ⋆
        Eq ([UInt8.ofNat sub.length].At cbs.data) ⋆ Eq (sub.At (cbs.data + 1#64)) ⋆
        Eq (rest.At (cbs.data + BitVec.ofNat 64 (1 + sub.length))) ⋆ R) m' → Q (1#32, ()) m'
private theorem has_cbsGetU8LenPrefixedAdv {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_get_u8_length_prefixed" cbsGetU8LenPrefixedAdvSpec := by
  have hbase := h.has
    (e := ⟨"CBS_get_u8_length_prefixed", [i64, i64], [i32], cbsGetU8LenPrefixedSpec, true⟩)
    (List.mem_of_getElem? (i := 11) rfl) (by xfree)
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, out0, sub, rest, R, hlt, hlen, hm, hQ⟩
  have hsub : (UInt8.ofNat sub.length).toNat = sub.length := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  have hbsL : (UInt8.ofNat sub.length :: (sub ++ rest)).length = 1 + sub.length + rest.length := by
    rw [List.length_cons, List.length_append, Nat.add_comm _ 1, ← Nat.add_assoc]
  exact hbase _ m Q X ⟨cbs, out0, UInt8.ofNat sub.length :: (sub ++ rest), R, hbsL.trans hlen, hm,
    if_pos_intro (by
      rw [hbsL, show ((UInt8.ofNat sub.length :: (sub ++ rest)).getD 0 0).toNat = sub.length from
        hsub]
      exact ⟨Nat.le_add_right_of_le (Nat.le_add_right 1 _), Nat.le_add_right _ _⟩) fun m' hm' => by
        dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hm'
        rw [hsub] at hm'
        have hfit : 1 + sub.length + rest.length ≤ 2 ^ 64 := hlen.symm ▸ Nat.le_of_lt cbs.len.isLt
        have h1 : Eq (([UInt8.ofNat sub.length] ++ sub).At cbs.data) =
            (Eq ([UInt8.ofNat sub.length].At cbs.data) ⋆ Eq (sub.At (cbs.data + 1#64))) :=
          eq_append_At_l rfl (Nat.le_trans (Nat.le_add_right _ _) hfit) rfl
        have h2 : Eq ((UInt8.ofNat sub.length :: (sub ++ rest)).At cbs.data) =
            (Eq ([UInt8.ofNat sub.length].At cbs.data) ⋆ Eq (sub.At (cbs.data + 1#64)) ⋆
              Eq (rest.At (cbs.data + BitVec.ofNat 64 (1 + sub.length)))) :=
          eq_append_At_l (xs := [UInt8.ofNat sub.length] ++ sub) (ys := rest)
            (by rw [List.length_append, List.length_singleton])
            (by rw [List.length_append, List.length_singleton]; exact hfit) h1
        rw [h2] at hm'; exact hQ m' (sep_split3_3rd hm')⟩
private noncomputable def cbsGetU16LenPrefixedAdvSpec : Spec [i64, i64] [i32] :=
  fun (cbsPtr, outPtr, ()) m Q _ =>
    ∃ (cbs out0 : CBS) (sub rest : List UInt8) (R : Mem 64 → Prop),
      sub.length < 65536 ∧ 2 + sub.length + rest.length = cbs.len.toNat ∧
      (Eq (cbs.At cbsPtr) ⋆ Eq (out0.At outPtr) ⋆
        Eq ((encodeU16BE sub.length ++ sub ++ rest).At cbs.data) ⋆ R) m ∧
      ∀ m', (Eq (({ data := cbs.data + BitVec.ofNat 64 (2 + sub.length),
                    len := cbs.len - BitVec.ofNat 64 (2 + sub.length) } : CBS).At cbsPtr) ⋆
        Eq (({ data := cbs.data + 2#64, len := BitVec.ofNat 64 sub.length } : CBS).At outPtr) ⋆
        Eq ((encodeU16BE sub.length).At cbs.data) ⋆ Eq (sub.At (cbs.data + 2#64)) ⋆
        Eq (rest.At (cbs.data + BitVec.ofNat 64 (2 + sub.length))) ⋆ R) m' → Q (1#32, ()) m'
private theorem has_cbsGetU16LenPrefixedAdv {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_get_u16_length_prefixed" cbsGetU16LenPrefixedAdvSpec := by
  have hbase := h.has
    (e := ⟨"CBS_get_u16_length_prefixed", [i64, i64], [i32], cbsGetU16LenPrefixedSpec, true⟩)
    (List.mem_of_getElem? (i := 12) rfl) (by xfree)
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, out0, sub, rest, R, hlt, hlen, hm, hQ⟩
  let bs := encodeU16BE sub.length ++ sub ++ rest
  have hlenE : (encodeU16BE sub.length).length = 2 := rfl
  have hbsLen : bs.length = cbs.len.toNat := by
    simp only [bs, List.length_append, hlenE]; exact hlen
  have hdec : decodeU16BE (bs.getD 0 0) (bs.getD 1 0) = sub.length := by
    simp only [bs, encodeU16BE, List.cons_append, List.nil_append, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, decodeU16BE,
      UInt8.toNat_ofNat', Nat.mod_mod]
    rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hlt), Nat.mul_comm _ 256, Nat.div_add_mod]
  exact hbase _ m Q X ⟨cbs, out0, bs, R, hbsLen, hm,
    if_pos_intro (by
      rw [hdec]; simp only [bs, List.length_append, hlenE]
      exact ⟨Nat.le_trans (Nat.le_add_right 2 sub.length) (Nat.le_add_right _ _),
        Nat.le_add_right _ _⟩) fun m' hm' => by
      rw [hdec] at hm'
      have hfit : 2 + sub.length + rest.length ≤ 2 ^ 64 := hlen.symm ▸ Nat.le_of_lt cbs.len.isLt
      have h1 : Eq ((encodeU16BE sub.length ++ sub).At cbs.data) =
          (Eq ((encodeU16BE sub.length).At cbs.data) ⋆ Eq (sub.At (cbs.data + 2#64))) :=
        eq_append_At_l rfl (Nat.le_trans (Nat.le_add_right _ _) hfit) rfl
      have h2 : Eq (bs.At cbs.data) = (Eq ((encodeU16BE sub.length).At cbs.data) ⋆
          Eq (sub.At (cbs.data + 2#64)) ⋆
            Eq (rest.At (cbs.data + BitVec.ofNat 64 (2 + sub.length)))) :=
        eq_append_At_l (xs := encodeU16BE sub.length ++ sub) (ys := rest)
          (by rw [List.length_append, hlenE]) (by rw [List.length_append, hlenE]; exact hfit) h1
      rw [h2] at hm'; exact hQ m' (sep_split3_3rd hm')⟩
private noncomputable def cbsMemEqualEqSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbsPtr, dataPtr, len, ()) m Q _ =>
    ∃ (cbs : CBS) (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length = cbs.len.toNat ∧ bs.length = len.toNat ∧
      (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ Eq (bs.At dataPtr) ⋆ R) m ∧
      Q (1#32, ()) m
private theorem has_cbsMemEqualEq {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_mem_equal" cbsMemEqualEqSpec := by
  have hbase := h.has (e := ⟨"CBS_mem_equal", [i64, i64, i64], [i32], cbsMemEqualSpec, true⟩)
    (List.mem_of_getElem? (i := 14) rfl) (by xfree)
  rintro ⟨cbsPtr, dataPtr, len, ⟨⟩⟩ m Q X ⟨cbs, bs, R, hlenC, hlenD, hm, hQ⟩
  refine hbase _ m Q X ⟨cbs, bs, bs, R, hlenC, hlenD, hm, ?_⟩
  simpa only [↓reduceIte] using hQ

/-! ## 5. Pure Wire-Shape & `expected.At` Reassembly Helpers -/
private theorem drop_pfx_app_drop (pfx buf : List UInt8) (k1 k2 : Nat)
    (hk : pfx.length = k1) (hle : k1 ≤ k2) : (pfx ++ buf.drop k1).drop k2 = buf.drop k2 := by
  rw [List.drop_append, List.drop_of_length_le (hk.symm ▸ hle),
    List.nil_append, hk, List.drop_drop, Nat.add_sub_cancel' hle]
private theorem isWrite_ext {buf0 b' b pfx mid : List UInt8} {k n : Nat}
    (hb : b = pfx ++ buf0.drop k) (hw : IsWrite b' b mid k)
    (hp : pfx.length = k) (hn : k + mid.length = n) : b' = (pfx ++ mid) ++ buf0.drop n := by
  dsimp only [IsWrite] at hw; rw [hw, hb, List.take_left' hp, hn,
    drop_pfx_app_drop pfx buf0 k n hp (hn ▸ Nat.le_add_right k mid.length)]
private theorem isWrite_patch {buf0 b' b pre old sfx mid : List UInt8} {k m n : Nat} (hb : b = pre
    ++ (old ++ sfx) ++ buf0.drop n) (hw : IsWrite b' b mid k) (hp : pre.length = k) (ho : old.length
    = mid.length) (hm : k + mid.length = m) : b' = pre ++ (mid ++ sfx) ++ buf0.drop n := by
  dsimp only [IsWrite] at hw; rw [hw, show b = pre ++ (old ++ (sfx ++ buf0.drop n)) by
    simpa only [List.append_assoc] using hb, List.take_left' hp, hm, ← hm, ← List.drop_drop,
    List.drop_left' hp, List.drop_left' ho]; simp only [List.append_assoc]
private theorem roundtrip_wire_of_isWrite (labelBs ctxBs buf0
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11a b11b b11 b12 b13 b14 : List UInt8)
    (_hbuf0 : buf0.length = 520) (_hlab : labelBs.length ≤ 249) (_hctx : ctxBs.length ≤ 255)
    (hw0 : IsWrite b0 buf0 [0, 0] 0) (hw1 : IsWrite b1 b0 (encodeU16BE 32) 2)
    (hw2 : IsWrite b2 b1 [0] 4) (hw3 : IsWrite b3 b2 [0x74] 5) (hw4 : IsWrite b4 b3 [0x6c] 6)
    (hw5 : IsWrite b5 b4 [0x73] 7) (hw6 : IsWrite b6 b5 [0x31] 8) (hw7 : IsWrite b7 b6 [0x33] 9)
    (hw8 : IsWrite b8 b7 [0x20] 10) (hw9 : IsWrite b9 b8 labelBs 11)
    (hw10 : IsWrite b10 b9 [UInt8.ofNat (6 + labelBs.length)] 4)
    (hw11a : IsWrite b11a b10 [0] (11 + labelBs.length))
    (hw11b : IsWrite b11b b11a ctxBs (12 + labelBs.length))
    (hw11 : IsWrite b11 b11b [UInt8.ofNat ctxBs.length] (11 + labelBs.length))
    (hw12 : IsWrite b12 b11 (encodeU24BE 0x010203) (12 + labelBs.length + ctxBs.length))
    (hw13 : IsWrite b13 b12 [0x04] (15 + labelBs.length + ctxBs.length))
    (hw14 : IsWrite b14 b13 (encodeU16BE (14 + labelBs.length + ctxBs.length)) 0) :
    let hkdf := encodeHkdfLabel 32 labelBs ctxBs
    let expected := encodeU16BE (hkdf.length + 4) ++ hkdf ++ [0x01, 0x02, 0x03, 0x04]
    b14 = expected ++ buf0.drop (16 + labelBs.length + ctxBs.length) := by
  let L := labelBs.length; let C := ctxBs.length
  have s0 : b0 = [0, 0] ++ buf0.drop 2 := by simpa [IsWrite] using hw0
  have s1 := isWrite_ext s0 hw1 rfl rfl; have s2 := isWrite_ext s1 hw2 rfl rfl
  have s8 := isWrite_ext (isWrite_ext (isWrite_ext (isWrite_ext (isWrite_ext
    (isWrite_ext s2 hw3 rfl rfl) hw4 rfl rfl) hw5 rfl rfl) hw6 rfl rfl) hw7 rfl rfl) hw8 rfl rfl
  have s9 := isWrite_ext (n := 11 + L) s8 hw9 rfl rfl
  have s10 := isWrite_patch (pre := [0, 0] ++ encodeU16BE 32) (old := [0])
    (sfx := asciiBytes "tls13 " ++ labelBs) (by
      have htls : asciiBytes "tls13 " = [0x74, 0x6c, 0x73, 0x31, 0x33, 0x20] := by decide
      rw [htls]; simpa only [List.append_assoc, List.cons_append, List.nil_append, L] using s9)
    hw10 rfl rfl rfl
  let p11 := [0, 0] ++ encodeU16BE 32 ++ [UInt8.ofNat (6 + L)] ++ asciiBytes "tls13 " ++ labelBs
  have h6 : (asciiBytes "tls13 ").length = 6 := by decide
  have hp11 : p11.length = 11 + L := by
    simp only [p11, encodeU16BE, List.length_append, List.length_cons, List.length_nil, h6, L]
  have s11a := isWrite_ext (n := 12 + L) (pfx := p11)
    (by simpa only [p11, L, List.append_assoc] using s10) hw11a hp11
    (by rw [List.length_singleton, Nat.add_right_comm 11 L 1])
  have s11b := isWrite_ext (n := 12 + L + C) s11a hw11b
    (by rw [List.length_append, hp11, List.length_singleton, Nat.add_right_comm 11 L 1]) rfl
  have s11 := isWrite_patch (pre := p11) (old := [0]) (sfx := ctxBs)
    (by simpa only [List.append_assoc, L, C] using s11b) hw11 hp11 rfl rfl
  have s12 := isWrite_ext (n := 15 + L + C) (pfx := p11 ++ [UInt8.ofNat ctxBs.length] ++ ctxBs)
    (by simpa only [List.append_assoc] using s11) hw12
    (by simp only [List.length_append, List.length_singleton, hp11, L]; rw [Nat.add_right_comm 11 L
      1])
    (by rw [show (encodeU24BE 0x010203).length = 3 from rfl, Nat.add_right_comm (12 + L) C 3,
      Nat.add_right_comm 12 L 3])
  have s13 := isWrite_ext (n := 16 + L + C) s12 hw13
    (by simp only [List.length_append, List.length_singleton, hp11, L, C,
          show (encodeU24BE 0x010203).length = 3 from rfl]
        rw [Nat.add_right_comm 11 L 1, Nat.add_right_comm (12 + L) C 3, Nat.add_right_comm 12 L 3])
    (by rw [List.length_singleton, Nat.add_right_comm (15 + L) C 1, Nat.add_right_comm 15 L 1])
  have he24 : encodeU24BE 0x010203 = [0x01, 0x02, 0x03] := by decide
  have s14 := isWrite_patch (pre := []) (old := [0, 0])
    (sfx := encodeHkdfLabel 32 labelBs ctxBs ++ [0x01, 0x02, 0x03, 0x04])
    (by rw [he24] at s13; simpa only [p11, encodeHkdfLabel, List.append_assoc, List.cons_append,
          List.nil_append, L, C] using s13) hw14 rfl rfl rfl
  have hhkdfL : (encodeHkdfLabel 32 labelBs ctxBs).length + 4 = 14 + L + C := by
    rw [hkdf_len, Nat.add_right_comm (10 + L) C 4, Nat.add_right_comm 10 L 4]
  simpa only [hhkdfL, List.nil_append, List.append_assoc] using s14
private theorem tls13_split_At (b : BitVec 64) : Eq ((asciiBytes "tls13 ").At b) =
      (Eq ([0x74].At b) ⋆ Eq ([0x6c].At (b + 1#64)) ⋆ Eq ([0x73].At (b + 1#64 + 1#64)) ⋆
        Eq ([0x31].At (b + 1#64 + 1#64 + 1#64)) ⋆ Eq ([0x33].At (b + 1#64 + 1#64 + 1#64 + 1#64)) ⋆
        Eq ([0x20].At (b + 1#64 + 1#64 + 1#64 + 1#64 + 1#64))) := by
  have htls : asciiBytes "tls13 " = [0x74, 0x6c, 0x73, 0x31, 0x33, 0x20] := by decide
  rw [htls]
  rw [show ([0x74, 0x6c, 0x73, 0x31, 0x33, 0x20] : List UInt8) = [0x74] ++
        [0x6c, 0x73, 0x31, 0x33, 0x20] from rfl, eq_append_At b [0x74] _ (by decide),
    List.length_singleton,
    show ([0x6c, 0x73, 0x31, 0x33, 0x20] : List UInt8) = [0x6c] ++
        [0x73, 0x31, 0x33, 0x20] from rfl, eq_append_At (b + 1#64) [0x6c] _ (by decide),
    List.length_singleton,
    show ([0x73, 0x31, 0x33, 0x20] : List UInt8) = [0x73] ++ [0x31, 0x33, 0x20] from rfl,
    eq_append_At (b + 1#64 + 1#64) [0x73] _ (by decide), List.length_singleton,
    show ([0x31, 0x33, 0x20] : List UInt8) = [0x31] ++ [0x33, 0x20] from rfl,
    eq_append_At (b + 1#64 + 1#64 + 1#64) [0x31] _ (by decide), List.length_singleton,
    show ([0x33, 0x20] : List UInt8) = [0x33] ++ [0x20] from rfl,
    eq_append_At (b + 1#64 + 1#64 + 1#64 + 1#64) [0x33] _ (by decide), List.length_singleton]
  simp only [sep_assoc]
private theorem expected_split_At (scrPtr : BitVec 64) (labelBs ctxBs : List UInt8)
    (hlab : labelBs.length ≤ 249) (hctx : ctxBs.length ≤ 255) :
    let hkdf := encodeHkdfLabel 32 labelBs ctxBs; let body := hkdf ++ [0x01, 0x02, 0x03, 0x04]
    let expected := encodeU16BE (hkdf.length + 4) ++ hkdf ++ [0x01, 0x02, 0x03, 0x04]
    let lblBase := scrPtr + 2#64 + 2#64 + 1#64 + 6#64
    let tailBase0 := scrPtr + 2#64 + 2#64 + BitVec.ofNat 64 (1 + (6 + labelBs.length))
    Eq (expected.At scrPtr) = (Eq ((encodeU16BE body.length).At scrPtr) ⋆
      Eq ((encodeU16BE 32).At (scrPtr + 2#64)) ⋆
      Eq ([UInt8.ofNat (6 + labelBs.length)].At (scrPtr + 2#64 + 2#64)) ⋆
      Eq ((asciiBytes "tls13 ").At (scrPtr + 2#64 + 2#64 + 1#64)) ⋆
      Eq (labelBs.At lblBase) ⋆ Eq ([UInt8.ofNat ctxBs.length].At tailBase0) ⋆
      Eq (ctxBs.At (tailBase0 + 1#64)) ⋆
      Eq ([0x01, 0x02, 0x03].At (tailBase0 + BitVec.ofNat 64 (1 + ctxBs.length))) ⋆
      Eq ([0x04].At (tailBase0 + BitVec.ofNat 64 (1 + ctxBs.length) + 3#64))) := by
  intro hkdf body expected lblBase tailBase0
  have hhkdfL : hkdf.length = 10 + labelBs.length + ctxBs.length := hkdf_len labelBs ctxBs
  have hbodyL : body.length = 14 + labelBs.length + ctxBs.length := body_len labelBs ctxBs
  have hL11 : 11 + labelBs.length ≤ 260 := Nat.add_le_add_left hlab 11
  have hL12C : 12 + labelBs.length + ctxBs.length ≤ 516 :=
    Nat.add_le_add (Nat.add_le_add_left hlab 12) hctx
  have h16LC : 16 + labelBs.length + ctxBs.length ≤ 520 :=
    Nat.add_le_add (Nat.add_le_add_left hlab 16) hctx
  have hp0 : scrPtr + 2#64 + 2#64 = scrPtr + BitVec.ofNat 64 4 := ptr_add_ofNat_assoc scrPtr 2 2
  have hp1 : scrPtr + 2#64 + 2#64 + 1#64 = scrPtr + BitVec.ofNat 64 5 := by
    rw [hp0, ptr_add_ofNat_assoc]
  have hp2 : lblBase = scrPtr + BitVec.ofNat 64 11 := by
    dsimp only [lblBase]; rw [hp1, ptr_add_ofNat_assoc]
  have hp3 : tailBase0 = scrPtr + BitVec.ofNat 64 (11 + labelBs.length) := by
    dsimp only [tailBase0]; rw [hp0, ptr_add_ofNat_assoc]; congr 1; congr 1
    rw [← Nat.add_assoc, ← Nat.add_assoc]
  have hp4 : tailBase0 + 1#64 = scrPtr + BitVec.ofNat 64 (12 + labelBs.length) := by
    rw [hp3, ptr_add_ofNat_assoc]; congr 1; congr 1; exact Nat.add_right_comm 11 labelBs.length 1
  have hp5 : tailBase0 + BitVec.ofNat 64 (1 + ctxBs.length) =
      scrPtr + BitVec.ofNat 64 (12 + labelBs.length + ctxBs.length) := by
    rw [hp3, ptr_add_ofNat_assoc]; congr 1; congr 1
    rw [← Nat.add_assoc, Nat.add_right_comm 11 labelBs.length 1]
  have hp6 : tailBase0 + BitVec.ofNat 64 (1 + ctxBs.length) + 3#64 =
      scrPtr + BitVec.ofNat 64 (15 + labelBs.length + ctxBs.length) := by
    rw [hp5, ptr_add_ofNat_assoc]; congr 1; congr 1
    rw [Nat.add_right_comm (12 + labelBs.length) ctxBs.length 3,
      Nat.add_right_comm 12 labelBs.length 3]
  rw [hp6, hp5, hp4, hp3, hp2, hp1, hp0]; dsimp only [expected]
  rw [show hkdf.length + 4 = body.length from by simp [body]]
  dsimp only [hkdf, encodeHkdfLabel]; simp only [List.append_assoc]
  have hl6 : (asciiBytes "tls13 ").length = 6 := by decide
  have hl2 : ∀ n, (encodeU16BE n).length = 2 := fun _ => rfl
  have hfit0 : ∀ (a b : Nat), a ≤ 256 → b ≤ 600 → a + b ≤ 2 ^ 64 := fun a b ha hb =>
    Nat.le_trans (Nat.add_le_add ha hb) (by decide)
  have hctL : (ctxBs ++ [0x01, 0x02, 0x03, 0x04]).length ≤ 259 := by
    rw [List.length_append]; exact Nat.add_le_add_right hctx 4
  have h1ctL : ([UInt8.ofNat ctxBs.length] ++ (ctxBs ++ [0x01, 0x02, 0x03, 0x04])).length ≤ 260 :=
    by
    rw [List.length_append, List.length_singleton]; exact Nat.add_le_add_left hctL 1
  have hlabctL : (labelBs ++ ([UInt8.ofNat ctxBs.length] ++
      (ctxBs ++ [0x01, 0x02, 0x03, 0x04]))).length ≤ 509 := by
    rw [List.length_append]; exact Nat.add_le_add hlab h1ctL
  have htlsctL : (asciiBytes "tls13 " ++ (labelBs ++ ([UInt8.ofNat ctxBs.length] ++
      (ctxBs ++ [0x01, 0x02, 0x03, 0x04])))).length ≤ 515 := by
    rw [List.length_append, hl6]; exact Nat.add_le_add_left hlabctL 6
  have h1tlsL : ([UInt8.ofNat (6 + labelBs.length)] ++ (asciiBytes "tls13 " ++ (labelBs ++
      ([UInt8.ofNat ctxBs.length] ++ (ctxBs ++ [0x01, 0x02, 0x03, 0x04]))))).length ≤ 516 := by
    rw [List.length_append, List.length_singleton]; exact Nat.add_le_add_left htlsctL 1
  have h32L : (encodeU16BE 32 ++ ([UInt8.ofNat (6 + labelBs.length)] ++ (asciiBytes "tls13 " ++
      (labelBs ++ ([UInt8.ofNat ctxBs.length] ++
        (ctxBs ++ [0x01, 0x02, 0x03, 0x04])))))).length ≤ 518 := by
    rw [List.length_append, hl2]; exact Nat.add_le_add_left h1tlsL 2
  rw [eq_append_At scrPtr (encodeU16BE body.length) _ (hfit0 _ _ (by rw [hl2]; decide)
      (Nat.le_trans h32L (by decide))),
    hl2, eq_append_At (scrPtr + 2#64) (encodeU16BE 32) _ (hfit0 _ _ (by rw [hl2]; decide)
      (Nat.le_trans h1tlsL (by decide))),
    hl2, ptr_add_ofNat_assoc,
    eq_append_At (scrPtr + BitVec.ofNat 64 4) [UInt8.ofNat (6 + labelBs.length)] _
      (hfit0 _ _ (by rw [List.length_singleton]; decide) (Nat.le_trans htlsctL (by decide))),
    List.length_singleton, ptr_add_ofNat_assoc,
    eq_append_At (scrPtr + BitVec.ofNat 64 5) (asciiBytes "tls13 ") _
      (hfit0 _ _ (by rw [hl6]; decide) (Nat.le_trans hlabctL (by decide))), hl6,
    ptr_add_ofNat_assoc,
    eq_append_At (scrPtr + BitVec.ofNat 64 11) labelBs _
      (hfit0 _ _ (Nat.le_trans hlab (by decide)) (Nat.le_trans h1ctL (by decide))),
    ptr_add_ofNat_assoc, eq_append_At (scrPtr + BitVec.ofNat 64 (11 + labelBs.length))
      [UInt8.ofNat ctxBs.length] _
      (hfit0 _ _ (by rw [List.length_singleton]; decide) (Nat.le_trans hctL (by decide))),
    List.length_singleton, ptr_add_ofNat_assoc,
    Nat.add_right_comm 11 labelBs.length 1,
    eq_append_At (scrPtr + BitVec.ofNat 64 (12 + labelBs.length)) ctxBs _
      (hfit0 _ _ (Nat.le_trans hctx (by decide)) (by decide)),
    ptr_add_ofNat_assoc,
    show ([0x01, 0x02, 0x03, 0x04] : List UInt8) = [0x01, 0x02, 0x03] ++ [0x04] from rfl,
    eq_append_At (scrPtr + BitVec.ofNat 64 (12 + labelBs.length + ctxBs.length))
      [0x01, 0x02, 0x03] [0x04] (by decide),
    show ([0x01, 0x02, 0x03] : List UInt8).length = 3 from rfl, ptr_add_ofNat_assoc,
    Nat.add_right_comm (12 + labelBs.length) ctxBs.length 3,
    Nat.add_right_comm 12 labelBs.length 3]
  simp only [sep_assoc]
private noncomputable def cbbGuard (fn : String) (as : List Ty) (args : Tup (Arg Val) as)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.call fn (bs := [i32]) args fun p =>
    Expr.let_ (op2 (.ne i32) (Arg.var p.fst) (Arg.imm 0)) fun p =>
    Expr.jnz (Arg.var p.fst) k (Expr.ret (Arg.imm 0, ()))
private noncomputable def addU8Call (cbbPtr : Val i64) (imm : BitVec 32)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (op1 (.trunc 32 8) (Arg.imm imm)) fun p =>
    cbbGuard "CBB_add_u8" [i64, i8] (Arg.var cbbPtr, Arg.var p.fst, ()) k
private noncomputable def cbsExpectByte (pfxCbs tmpU8 : Val i64) (imm : BitVec 32)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  cbbGuard "CBS_get_u8" [i64, i64] (Arg.var pfxCbs, Arg.var tmpU8, ()) <|
  Expr.load i8 (Arg.var tmpU8) fun ld =>
  Expr.let_ (op1 (.zext 8 32) (Arg.var ld)) fun p =>
  Expr.let_ (op2 (.ne i32) (Arg.var p.fst) (Arg.imm imm)) fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) k
set_option allowUnsafeReducibility true in
attribute [local reducible] Arg.val vals
private theorem wp_call_has_rt {Γ : Env} {fn : Sym} {as bs : List Ty} {S : Spec as bs}
    (hFn : Γ.Has fn S) {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont [i64]}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hS : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) : wp Γ Q X (.call fn args k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X, hFn _ m _ X hS, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
private theorem cbbGuard_cont_one {Γ : Env} {k : Expr Val Cont [i64]} {m' : Mem 64} {Q : Post [i64]}
    {X : XPost} (hk : wp Γ Q X k m') : wp Γ Q X (Expr.let_ (op2 (.ne i32) (Arg.var 1#32) (Arg.imm
    0)) fun p => Expr.jnz (Arg.var p.fst) k (Expr.ret (Arg.imm 0, ()))) m' :=
  ⟨fun _ => hk, fun h => absurd h (by decide)⟩
private theorem cbbGuard_wp {Γ : Env} {fn : String} {as : List Ty} {S : Spec as [i32]} (hFn : Γ.Has
    fn S) {args : Tup (Arg Val) as} {k : Expr Val Cont [i64]} {m : Mem 64} {Q : Post [i64]} {X :
    XPost} (hS : S (vals args) m (fun r m' => r = (1#32, ()) ∧ wp Γ Q X k m') X) : wp Γ Q X
    (cbbGuard fn as args k) m :=
  ⟨fun r m' => r = (1#32, ()) ∧ wp Γ Q X k m', X, hFn _ m _ X hS,
    fun r _ h => by rcases r with ⟨_, ⟨⟩⟩; cases h.1; exact cbbGuard_cont_one h.2,
    fun _ _ _ _ hx => hx⟩
private theorem let_trunc32_8_wp {Γ : Env} {imm : BitVec 32} {k : Tup Val [i8] → Expr Val Cont
    [i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost} (hk : wp Γ Q X (k (imm.setWidth 8, ())) m) : wp
    Γ Q X (Expr.let_ (op1 (.trunc 32 8) (Arg.imm imm)) k) m :=
  hk
private theorem let_trunc32_16_wp {Γ : Env} {imm : BitVec 32} {k : Tup Val [i16] → Expr Val Cont
    [i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost} (hk : wp Γ Q X (k (imm.setWidth 16, ())) m) :
    wp Γ Q X (Expr.let_ (op1 (.trunc 32 16) (Arg.imm imm)) k) m :=
  hk
private theorem load_cell64_wp {Γ : Env} {p : Val i64} {v : BitVec 64} {R : Mem 64 → Prop} {m : Mem
    64} {Q : Post [i64]} {X : XPost} {k : Val i64 → Expr Val Cont [i64]} (hm : (cell64 p v ⋆ R) m)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (Expr.load i64 (Arg.var p) k) m :=
  wp_load_of (loadVal_cell64 hm) hk
private theorem addU8Call_wp {Γ : Env} (hAddU8 : Γ.Has "CBB_add_u8" cbbAddU8ChildOkSpec) {cbbPtr :
    Val i64} {imm : BitVec 32} {k : Expr Val Cont [i64]} {basePtr offset : BitVec 64} {pendLen :
    BitVec 8} {cbbBuf cbbLen cbbCap : BitVec 64} {bufBs : List UInt8} {R : Mem 64 → Prop} {m : Mem
    64} {Q : Post [i64]} {X : XPost} (hne : basePtr ≠ 0#64) (hbufL : bufBs.length = cbbCap.toNat)
    (hok : cbbLen.toNat + 1 ≤ cbbCap.toNat) (hm : (cbbChildSlot cbbPtr 0#64 basePtr offset pendLen ⋆
    Eq ((cbbBufSt cbbBuf cbbLen cbbCap).At basePtr) ⋆ Eq (bufBs.At cbbBuf) ⋆ R) m) (hk : ∀ (bufBs' :
    List UInt8), bufBs'.length = cbbCap.toNat → IsWrite bufBs' bufBs [UInt8.ofNat (imm.setWidth
    8).toNat] cbbLen.toNat → ∀ m', (cbbChildSlot cbbPtr 0#64 basePtr offset pendLen ⋆ Eq ((cbbBufSt
    cbbBuf (cbbLen + 1#64) cbbCap).At basePtr) ⋆ Eq (bufBs'.At cbbBuf) ⋆ R) m' → wp Γ Q X k m') : wp
    Γ Q X (addU8Call cbbPtr imm k) m :=
  let_trunc32_8_wp <| cbbGuard_wp hAddU8
    ⟨basePtr, offset, pendLen, cbbBuf, cbbLen, cbbCap, bufBs, R, hne, hbufL, hok, hm,
      fun bufBs' hL hw m' hm' => ⟨rfl, hk bufBs' hL hw m' hm'⟩⟩
private theorem addTls13Pfx_wp {Γ : Env} (hAddU8 : Γ.Has "CBB_add_u8" cbbAddU8ChildOkSpec) {lc
    basePtr scrPtr : BitVec 64} {w2 : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} {k : Expr Val Cont [i64]} (hne : basePtr ≠ 0#64) (hw2L : w2.length = 520) (hm :
    (cbbChildSlot lc 0#64 basePtr 4#64 1#8 ⋆ Eq ((cbbBufSt scrPtr 5#64 520#64).At basePtr) ⋆ Eq
    (w2.At scrPtr) ⋆ R) m) (hk : ∀ (w3 w4 w5 w6 w7 w8 : List UInt8), w8.length = 520 → IsWrite w3 w2
    [0x74] 5 → IsWrite w4 w3 [0x6c] 6 → IsWrite w5 w4 [0x73] 7 → IsWrite w6 w5 [0x31] 8 → IsWrite w7
    w6 [0x33] 9 → IsWrite w8 w7 [0x20] 10 → ∀ m', (cbbChildSlot lc 0#64 basePtr 4#64 1#8 ⋆ Eq
    ((cbbBufSt scrPtr 11#64 520#64).At basePtr) ⋆ Eq (w8.At scrPtr) ⋆ R) m' → wp Γ Q X k m') : wp Γ
    Q X (addU8Call lc 0x74#32 <| addU8Call lc 0x6c#32 <| addU8Call lc 0x73#32 <| addU8Call lc
    0x31#32 <| addU8Call lc 0x33#32 <| addU8Call lc 0x20#32 k) m := by
  refine addU8Call_wp hAddU8 hne hw2L (by decide) hm fun w3 hw3L hw3 m3 hm3 => ?_
  refine addU8Call_wp hAddU8 hne hw3L (by decide) hm3 fun w4 hw4L hw4 m4 hm4 => ?_
  refine addU8Call_wp hAddU8 hne hw4L (by decide) hm4 fun w5 hw5L hw5 m5 hm5 => ?_
  refine addU8Call_wp hAddU8 hne hw5L (by decide) hm5 fun w6 hw6L hw6 m6 hm6 => ?_
  refine addU8Call_wp hAddU8 hne hw6L (by decide) hm6 fun w7 hw7L hw7 m7 hm7 => ?_
  refine addU8Call_wp hAddU8 hne hw7L (by decide) hm7 fun w8 hw8L hw8 m8 hm8 => ?_
  exact hk w3 w4 w5 w6 w7 w8 hw8L hw3 hw4 hw5 hw6 hw7 hw8 m8 hm8
private theorem cbsExpectByte_tail_wp {Γ : Env} {tmpU8 : Val i64} {b : UInt8} {imm : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} {k : Expr Val Cont [i64]}
    (hb : b.toBitVec.setWidth 32 = imm) (hm : (cell (t := i8) tmpU8 b.toBitVec ⋆ R) m)
    (hk : wp Γ Q X k m) :
    wp Γ Q X (Expr.load i8 (Arg.var tmpU8) fun ld =>
      Expr.let_ (op1 (.zext 8 32) (Arg.var ld)) fun p =>
      Expr.let_ (op2 (.ne i32) (Arg.var p.fst) (Arg.imm imm)) fun p =>
      Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) k) m := by
  subst hb; refine wp_load_of (loadVal_cell (by decide) hm) ?_
  c0_hfast_nogrp_nobound
  · exact absurd trivial hc
  · exact hk
private theorem cbsExpectByte_wp {Γ : Env} (hGetU8 : Γ.Has "CBS_get_u8" cbsGetU8DropSpec)
    {pfxCbs tmpU8 : Val i64} {pData pLen : BitVec 64} {b : UInt8} {rest : List UInt8}
    {tu8 : BitVec 8} {imm : BitVec 32} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} {k : Expr Val Cont [i64]}
    (hlen : (b :: rest).length = pLen.toNat) (hb : b.toBitVec.setWidth 32 = imm)
    (hm : (Eq (({ data := pData, len := pLen } : CBS).At pfxCbs) ⋆
      Eq ((b :: rest).At pData) ⋆ cell (t := i8) tmpU8 tu8 ⋆ R) m)
    (hk : ∀ m', (Eq (({ data := pData + 1#64, len := pLen - 1#64 } : CBS).At pfxCbs) ⋆
      Eq ([b].At pData) ⋆ Eq (rest.At (pData + 1#64)) ⋆
      cell (t := i8) tmpU8 b.toBitVec ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (cbsExpectByte pfxCbs tmpU8 imm k) m :=
  cbbGuard_wp hGetU8
    ⟨pData, pLen, b :: rest, tu8, R, hlen, by simp, hm, fun m' hm' => ⟨rfl, by
      dsimp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons,
        List.drop_zero, List.getD, List.getElem?_cons_zero, Option.getD_some] at hm'
      exact cbsExpectByte_tail_wp hb (fperm% hm') (hk m' hm')⟩⟩
private theorem cbsExpectTls13Pfx_wp {Γ : Env} (hGetU8 : Γ.Has "CBS_get_u8" cbsGetU8DropSpec)
    {pfxCbs tmpU8 bPtr : Val i64} {tu80 : BitVec 8} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} {k : Expr Val Cont [i64]}
    (hm : (Eq (({ data := bPtr, len := 6#64 } : CBS).At pfxCbs) ⋆
      Eq ((asciiBytes "tls13 ").At bPtr) ⋆ cell (t := i8) tmpU8 tu80 ⋆ R) m)
    (hk : ∀ (pfx1 : CBS) m',
      (Eq (pfx1.At pfxCbs) ⋆ Eq ((asciiBytes "tls13 ").At bPtr) ⋆
        cell (t := i8) tmpU8 0x20#8 ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (cbsExpectByte pfxCbs tmpU8 0x74#32 <| cbsExpectByte pfxCbs tmpU8 0x6c#32 <|
      cbsExpectByte pfxCbs tmpU8 0x73#32 <| cbsExpectByte pfxCbs tmpU8 0x31#32 <|
      cbsExpectByte pfxCbs tmpU8 0x33#32 <| cbsExpectByte pfxCbs tmpU8 0x20#32 k) m := by
  have htls : asciiBytes "tls13 " = [0x74, 0x6c, 0x73, 0x31, 0x33, 0x20] := by decide
  rw [htls] at hm
  refine cbsExpectByte_wp hGetU8 rfl rfl hm fun m1 hm1 => ?_
  refine cbsExpectByte_wp hGetU8 rfl rfl (fperm% hm1) fun m2 hm2 => ?_
  refine cbsExpectByte_wp hGetU8 rfl rfl (fperm% hm2) fun m3 hm3 => ?_
  refine cbsExpectByte_wp hGetU8 rfl rfl (fperm% hm3) fun m4 hm4 => ?_
  refine cbsExpectByte_wp hGetU8 rfl rfl (fperm% hm4) fun m5 hm5 => ?_
  refine cbsExpectByte_wp hGetU8 rfl rfl (fperm% hm5) fun m6 hm6 => ?_
  rw [← eq_nil_At] at hm6
  refine hk ⟨bPtr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64,
    6#64 - 1#64 - 1#64 - 1#64 - 1#64 - 1#64 - 1#64⟩ m6 ?_
  rw [tls13_split_At bPtr]
  fperm hm6
private theorem cbsExpectLenZero_wp {Γ : Env} (hLen : Γ.Has "CBS_len" cbsLenSpec)
    {cbsPtr pData : Val i64} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} {k : Expr Val Cont [i64]}
    (hm : (Eq (({ data := pData, len := 0#64 } : CBS).At cbsPtr) ⋆ R) m)
    (hk : wp Γ Q X k m) :
    wp Γ Q X (Expr.call "CBS_len" (as := [i64]) (bs := [i64]) (Arg.var cbsPtr, ()) fun p =>
      Expr.let_ (op2 (.ne i64) (Arg.var p.fst) (Arg.imm 0#64)) fun p =>
      Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) k) m :=
  wp_call_has_rt hLen ⟨{ data := pData, len := 0#64 }, R, hm, by
    c0_hfast_nogrp_nobound
    · exact absurd trivial hc
    · exact hk⟩
private theorem loadExpectI16_32_wp {Γ : Env} {p : Val i64} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} {k : Expr Val Cont [i64]}
    (hm : (cell (t := i16) p 32#16 ⋆ R) m) (hk : wp Γ Q X k m) :
    wp Γ Q X (Expr.load i16 (Arg.var p) fun ld =>
      Expr.let_ (op1 (.zext 16 32) (Arg.var ld)) fun p =>
      Expr.let_ (op2 (.ne i32) (Arg.var p.fst) (Arg.imm 32#32)) fun p =>
      Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) k) m :=
  wp_load_of (loadVal_cell (by decide) hm) ⟨fun h => absurd h (by decide), fun _ => hk⟩
private theorem loadExpectI32_wp {Γ : Env} {p : Val i64} {imm : BitVec 32} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} {k : Expr Val Cont [i64]}
    (hm : (cell (t := i32) p imm ⋆ R) m) (hk : wp Γ Q X k m) :
    wp Γ Q X (Expr.load i32 (Arg.var p) fun ld =>
      Expr.let_ (op2 (.ne i32) (Arg.var ld) (Arg.imm imm)) fun p =>
      Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) k) m := by
  refine wp_load_of (loadVal_cell (by decide) hm) ?_
  c0_hfast_nogrp_nobound
  · exact absurd trivial hc
  · exact hk
private noncomputable def roundtripCbbRest (scrPtr labelPtr labelLen ctxPtr ctxLen : Val i64)
    (k : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  let cbb := scrPtr + 520#64; let fc := scrPtr + 568#64; let lc := scrPtr + 616#64
  let fd := scrPtr + 664#64; let fl := scrPtr + 672#64
  cbbGuard "CBB_init_fixed" [i64, i64, i64] (Arg.var cbb, Arg.var scrPtr, Arg.imm 520, ()) <|
  cbbGuard "CBB_add_u16_length_prefixed" [i64, i64] (Arg.var cbb, Arg.var fc, ()) <|
  Expr.let_ (op1 (.trunc 32 16) (Arg.imm 32)) fun p =>
  cbbGuard "CBB_add_u16" [i64, i16] (Arg.var fc, Arg.var p.fst, ()) <|
  cbbGuard "CBB_add_u8_length_prefixed" [i64, i64] (Arg.var fc, Arg.var lc, ()) <|
  addU8Call lc 0x74#32 <| addU8Call lc 0x6c#32 <| addU8Call lc 0x73#32 <|
  addU8Call lc 0x31#32 <| addU8Call lc 0x33#32 <| addU8Call lc 0x20#32 <|
  cbbGuard "CBB_add_bytes" [i64, i64, i64] (Arg.var lc, Arg.var labelPtr, Arg.var labelLen, ()) <|
  cbbGuard "CBB_flush" [i64] (Arg.var fc, ()) <|
  cbbGuard "CBB_add_u8_length_prefixed" [i64, i64] (Arg.var fc, Arg.var lc, ()) <|
  cbbGuard "CBB_add_bytes" [i64, i64, i64] (Arg.var lc, Arg.var ctxPtr, Arg.var ctxLen, ()) <|
  cbbGuard "CBB_add_u24" [i64, i32] (Arg.var fc, Arg.imm 0x010203#32, ()) <|
  addU8Call fc 0x04#32 <|
  cbbGuard "CBB_finish" [i64, i64, i64] (Arg.var cbb, Arg.var fd, Arg.var fl, ()) <|
  Expr.load i64 (Arg.var fl) k
private theorem ptr_add_ne_zero {p : BitVec 64} {k : Nat}
    (h : p.toNat + k < 2 ^ 64) (hk : 0 < k) : p + BitVec.ofNat 64 k ≠ 0#64 := by
  intro hz; have h1 := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left k p.toNat) h),
    Nat.mod_eq_of_lt h, show (0#64 : BitVec 64).toNat = 0 from rfl] at h1
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hk (Nat.le_add_left k p.toNat)) h1
private theorem bv64_add_toNat {a b : BitVec 64} {na nb : Nat}
    (ha : a.toNat = na) (hb : b.toNat = nb) (hlt : na + nb < 2 ^ 64) : (a + b).toNat = na + nb := by
  rw [BitVec.toNat_add, ha, hb, Nat.mod_eq_of_lt hlt]
private theorem roundtrip_cbb_phase_wp (Γ : Env) (hSat : Γ.Sat cbsCbbTable)
    (scrPtr labelPtr labelLen ctxPtr ctxLen : Val i64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (k : Val i64 → Expr Val Cont [i64]) (buf0 labelBs ctxBs : List UInt8) (d0 l0 : BitVec 64)
    (padCbb : Mem 64 → Prop) (hbuf0L : buf0.length = 520) (hscrNW : scrPtr.toNat + 688 < 2 ^ 64)
    (hlabL : labelBs.length = labelLen.toNat) (hctxL : ctxBs.length = ctxLen.toNat)
    (hlab249 : labelBs.length ≤ 249) (hctx255 : ctxBs.length ≤ 255)
    (hm : (Eq (buf0.At scrPtr) ⋆ region (scrPtr + 520#64) 48 ⋆ region (scrPtr + 568#64) 48 ⋆
      region (scrPtr + 616#64) 48 ⋆ cell64 (scrPtr + 664#64) d0 ⋆ cell64 (scrPtr + 672#64) l0 ⋆
      Eq (labelBs.At labelPtr) ⋆ Eq (ctxBs.At ctxPtr) ⋆ padCbb) m)
    (hk : let hkdf := encodeHkdfLabel 32 labelBs ctxBs
      let expected := encodeU16BE (hkdf.length + 4) ++ hkdf ++ [0x01, 0x02, 0x03, 0x04]
      let slack520 := buf0.drop (16 + labelBs.length + ctxBs.length)
      ∀ m', (Eq ((expected ++ slack520).At scrPtr) ⋆ cbbRootHdr (scrPtr + 520#64) 0#64 ⋆
        Eq ((cbbBufSt 0#64 (BitVec.ofNat 64 expected.length) 520#64).At (scrPtr + 520#64 + 16#64)) ⋆
        region (scrPtr + 568#64) 48 ⋆ region (scrPtr + 616#64) 48 ⋆
        cell64 (scrPtr + 664#64) scrPtr ⋆
        cell64 (scrPtr + 672#64) (BitVec.ofNat 64 expected.length) ⋆
        Eq (labelBs.At labelPtr) ⋆ Eq (ctxBs.At ctxPtr) ⋆ padCbb) m' →
        wp Γ Q X (k (BitVec.ofNat 64 expected.length)) m') :
    wp Γ Q X (roundtripCbbRest scrPtr labelPtr labelLen ctxPtr ctxLen k) m := by
  let cbb := scrPtr + 520#64; let basePtr := cbb + 16#64; let fc := scrPtr + 568#64
  let lc := scrPtr + 616#64; let fd := scrPtr + 664#64; let fl := scrPtr + 672#64
  have hptrLe : ∀ {k : Nat}, k ≤ 688 → scrPtr.toNat + k < 2 ^ 64 := fun hk =>
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hk scrPtr.toNat) hscrNW
  have hbaseNe : basePtr ≠ 0#64 := by
    dsimp [basePtr, cbb]; rw [ptr_add_ofNat_assoc]
    exact ptr_add_ne_zero (hptrLe (by decide)) (by decide)
  have hfcNe : fc ≠ 0#64 := ptr_add_ne_zero (hptrLe (by decide)) (by decide)
  have hlcNe : lc ≠ 0#64 := ptr_add_ne_zero (hptrLe (by decide)) (by decide)
  have hfdNe : fd ≠ 0#64 := ptr_add_ne_zero (hptrLe (by decide)) (by decide)
  have hflNe : fl ≠ 0#64 := ptr_add_ne_zero (hptrLe (by decide)) (by decide)
  have h11L_le : 11 + labelBs.length ≤ 260 := Nat.add_le_add_left hlab249 11
  have h12L_le : 12 + labelBs.length ≤ 261 := Nat.add_le_add_left hlab249 12
  have h12LC_le : 12 + labelBs.length + ctxBs.length ≤ 516 := Nat.add_le_add h12L_le hctx255
  have h15LC_le : 15 + labelBs.length + ctxBs.length ≤ 519 :=
    Nat.add_le_add (Nat.add_le_add_left hlab249 15) hctx255
  have h16LC_le : 16 + labelBs.length + ctxBs.length ≤ 520 :=
    Nat.add_le_add (Nat.add_le_add_left hlab249 16) hctx255
  have h11L : (11#64 + labelLen).toNat = 11 + labelBs.length :=
    bv64_add_toNat rfl hlabL.symm (rt_le_u64 (Nat.le_trans h11L_le (by decide)))
  have h12L : (11#64 + labelLen + 1#64).toNat = 12 + labelBs.length := by
    rw [bv64_add_toNat h11L (nb := 1) rfl
      (rt_le_u64 (Nat.le_trans (Nat.add_le_add_right h11L_le 1) (by decide))),
      Nat.add_right_comm 11 labelBs.length 1]
  have h12LC : (11#64 + labelLen + 1#64 + ctxLen).toNat = 12 + labelBs.length + ctxBs.length :=
    bv64_add_toNat h12L hctxL.symm (rt_le_u64 (Nat.le_trans h12LC_le (by decide)))
  have h15LC : (11#64 + labelLen + 1#64 + ctxLen + 3#64).toNat =
      15 + labelBs.length + ctxBs.length := by
    rw [bv64_add_toNat h12LC (nb := 3) rfl
      (rt_le_u64 (Nat.le_trans (Nat.add_le_add_right h12LC_le 3) (by decide))),
      Nat.add_right_comm (12 + labelBs.length) ctxBs.length 3,
      Nat.add_right_comm 12 labelBs.length 3]
  have h16LC : (11#64 + labelLen + 1#64 + ctxLen + 3#64 + 1#64).toNat =
      16 + labelBs.length + ctxBs.length := by
    rw [bv64_add_toNat h15LC (nb := 1) rfl
      (rt_le_u64 (Nat.le_trans (Nat.add_le_add_right h15LC_le 1) (by decide))),
      Nat.add_right_comm (15 + labelBs.length) ctxBs.length 1,
      Nat.add_right_comm 15 labelBs.length 1]
  have h520 : (520#64 : BitVec 64).toNat = 520 := rfl; have h11 : (11#64).toNat = 11 := rfl
  have h4 : (4#64 : BitVec 64).toNat = 4 := rfl; have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  dsimp only [roundtripCbbRest]
  refine cbbGuard_wp (has_cbbInitFixed hSat) ⟨_, fperm% hm, fun m0 hm0 => ⟨rfl, ?_⟩⟩
  refine cbbGuard_wp (has_cbbAddU16LPRootOk hSat) ⟨scrPtr, 0#64, 520#64, buf0, _, hbaseNe, hbuf0L,
    by decide, fperm% hm0, fun w0 hw0L hw0 m1 hm1 => ⟨rfl, ?_⟩⟩
  refine let_trunc32_16_wp <| cbbGuard_wp (has_cbbAddU16ChildOk hSat) ⟨basePtr, 0#64, 2#8, scrPtr,
    2#64, 520#64, w0, _, hbaseNe, hw0L, by decide, fperm% hm1,
    fun w1 hw1L hw1 m2 hm2 => ⟨rfl, ?_⟩⟩
  refine cbbGuard_wp (has_cbbAddU8LPChildOk hSat) ⟨basePtr, 0#64, 2#8, scrPtr, 4#64, 520#64, w1, _,
    hbaseNe, hw1L, by decide, fperm% hm2, fun w2 hw2L hw2 m3 hm3 => ⟨rfl, ?_⟩⟩
  refine addTls13Pfx_wp (has_cbbAddU8ChildOk hSat) hbaseNe hw2L
    (by rw [show (4#64 + 1#64 : BitVec 64) = 5#64 from rfl] at hm3; fperm hm3)
    fun w3 w4 w5 w6 w7 w8 hw8L hw3 hw4 hw5 hw6 hw7 hw8 m8 hm8 => ?_
  refine cbbGuard_wp (has_cbbAddBytesChildOk hSat) ⟨basePtr, 4#64, 1#8, scrPtr, 11#64, 520#64, w8,
    labelBs, _, hbaseNe, hw8L, hlabL,
    by rw [h520, h11, ← hlabL]; exact Nat.le_trans h11L_le (by decide),
    fperm% hm8, fun w9 hw9L hw9 m9 hm9 => ⟨rfl, ?_⟩⟩
  refine cbbGuard_wp (has_cbbFlushU8ChildOk hSat) ⟨lc, basePtr, 0#64, 4#64, 2#8, scrPtr,
    11#64 + labelLen, 520#64, w9, _, hbaseNe, hlcNe, hw9L, by decide,
    by rw [h4, h11L]; exact Nat.le_add_right_of_le (by decide),
    by rw [h11L, h520]; exact Nat.le_trans h11L_le (by decide),
    by rw [h11L, h4, show 11 + labelBs.length - (4 + 1) = 6 + labelBs.length from
         nat_sub_eq_of_add (Nat.add_assoc 5 6 labelBs.length).symm]
       exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hlab249 6) (by decide),
    fperm% hm9, fun w10 hw10L hw10 m10 hm10 => ⟨rfl, ?_⟩⟩
  refine cbbGuard_wp (has_cbbAddU8LPChildOk hSat) ⟨basePtr, 0#64, 2#8, scrPtr, 11#64 + labelLen,
    520#64, w10, _, hbaseNe, hw10L,
    by rw [h11L, h520]; exact Nat.le_trans (Nat.add_le_add_right h11L_le 1) (by decide),
    fperm% hm10, fun w11a hw11aL hw11a m11a hm11a => ⟨rfl, ?_⟩⟩
  refine cbbGuard_wp (has_cbbAddBytesChildOk hSat) ⟨basePtr, 11#64 + labelLen, 1#8, scrPtr,
    11#64 + labelLen + 1#64, 520#64, w11a, ctxBs, _, hbaseNe, hw11aL, hctxL,
    by rw [h12L, ← hctxL, h520]; exact Nat.le_trans h12LC_le (by decide), fperm% hm11a,
    fun w11b hw11bL hw11b m11b hm11b => ⟨rfl, ?_⟩⟩
  refine cbbGuard_wp (has_cbbAddU24ChildFlushU8Ok hSat) ⟨lc, basePtr, 0#64, 11#64 + labelLen, 2#8,
    scrPtr, 11#64 + labelLen + 1#64 + ctxLen, 520#64, w11b, _, hbaseNe, hlcNe, hw11bL,
    by rw [h11L]; exact rt_le_u64 (Nat.le_trans (Nat.add_le_add_right h11L_le 1) (by decide)),
    by rw [h11L, h12LC, Nat.add_right_comm 11 labelBs.length 1]; exact Nat.le_add_right _ _,
    by rw [h12LC, h520]; exact Nat.le_trans h12LC_le (by decide),
    by rw [h11L, h12LC, Nat.add_right_comm 11 labelBs.length 1, Nat.add_sub_cancel_left]
       exact Nat.lt_of_le_of_lt hctx255 (by decide),
    by decide,
    by rw [h12LC, h520]; exact Nat.le_trans (Nat.add_le_add_right h12LC_le 3) (by decide),
    fperm% hm11b, fun w11c w12 hw11cL hw11c hw12L hw12 m12 hm12 => ⟨rfl, ?_⟩⟩
  refine addU8Call_wp (has_cbbAddU8ChildOk hSat)
    (cbbLen := 11#64 + labelLen + 1#64 + ctxLen + 3#64) (cbbCap := 520#64) hbaseNe hw12L
    (by rw [h15LC, h520]; exact Nat.le_trans (Nat.add_le_add_right h15LC_le 1) (by decide))
    (fperm% hm12) fun w13 hw13L hw13 m13 hm13 => ?_
  refine cbbGuard_wp (has_cbbFinishU16RootOk hSat) ⟨fc, 0#64, d0, l0, scrPtr,
    11#64 + labelLen + 1#64 + ctxLen + 3#64 + 1#64, 520#64, w13, _, hbaseNe, hfcNe, hfdNe, hflNe,
    hw13L, by decide,
    by rw [h0, h16LC]; exact Nat.le_add_right_of_le (Nat.le_add_right_of_le (by decide)),
    by rw [h16LC, h520]; exact h16LC_le,
    by rw [h16LC, h0, show 16 + labelBs.length + ctxBs.length - (0 + 2) =
         14 + labelBs.length + ctxBs.length from nat_sub_eq_of_add
           (by rw [← Nat.add_assoc 2, ← Nat.add_assoc 2 14])]
       exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left hlab249 14) hctx255) (by
         decide),
    fperm% hm13, fun w14 hw14L hw14 mFin hmFin => ⟨rfl, ?_⟩⟩
  refine load_cell64_wp (fperm% hmFin) ?_
  let hkdf := encodeHkdfLabel 32 labelBs ctxBs
  let expected := encodeU16BE (hkdf.length + 4) ++ hkdf ++ [0x01, 0x02, 0x03, 0x04]
  let slack520 := buf0.drop (16 + labelBs.length + ctxBs.length)
  have hexpL : expected.length = 16 + labelBs.length + ctxBs.length := expected_len labelBs ctxBs
  have hw10' : IsWrite w10 w9 [UInt8.ofNat (6 + labelBs.length)] 4 := by
    rw [h11L] at hw10
    rwa [h4, show 11 + labelBs.length - (4 + 1) = 6 + labelBs.length from
      nat_sub_eq_of_add (Nat.add_assoc 5 6 labelBs.length).symm] at hw10
  have hw11a' : IsWrite w11a w10 [0] (11 + labelBs.length) := by rwa [h11L] at hw11a
  have hw11b' : IsWrite w11b w11a ctxBs (12 + labelBs.length) := by rwa [h12L] at hw11b
  have hw11c' : IsWrite w11c w11b [UInt8.ofNat ctxBs.length] (11 + labelBs.length) := by
    rw [h11L, h12LC] at hw11c
    rwa [Nat.add_right_comm 11 labelBs.length 1, Nat.add_sub_cancel_left] at hw11c
  have hw12' : IsWrite w12 w11c (encodeU24BE 0x010203) (12 + labelBs.length + ctxBs.length) := by
    rwa [h12LC] at hw12
  have hw13' : IsWrite w13 w12 [0x04] (15 + labelBs.length + ctxBs.length) := by rwa [h15LC] at hw13
  have hw14' : IsWrite w14 w13 (encodeU16BE (14 + labelBs.length + ctxBs.length)) 0 := by
    rw [h16LC] at hw14
    rwa [h0, show 16 + labelBs.length + ctxBs.length - (0 + 2) =
      14 + labelBs.length + ctxBs.length from
        nat_sub_eq_of_add (by rw [← Nat.add_assoc 2, ← Nat.add_assoc 2 14])] at hw14
  have hwireEq : w14 = expected ++ slack520 :=
    roundtrip_wire_of_isWrite labelBs ctxBs buf0 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11a
      w11b w11c w12 w13 w14 hbuf0L hlab249 hctx255 hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9
      hw10' hw11a' hw11b' hw11c' hw12' hw13' hw14'
  have htotL : (11#64 + labelLen + 1#64 + ctxLen + 3#64 + 1#64) =
      BitVec.ofNat 64 expected.length := by
    apply BitVec.eq_of_toNat_eq
    rw [h16LC, hexpL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rt_le_u64 (Nat.le_trans h16LC_le (by
      decide)))]
  dsimp only at hk hmFin; rw [htotL]; rw [htotL, hwireEq] at hmFin; exact hk mFin (fperm% hmFin)
private noncomputable def roundtripCbsHdr (scrPtr labelPtr labelLen totalLen : Val i64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  let cbs := scrPtr + 520#64; let frame := scrPtr + 536#64; let fullLbl := scrPtr + 552#64
  let pfxCbs := scrPtr + 568#64; let gotOutLen := scrPtr + 616#64; let tmpU8 := scrPtr + 624#64
  Expr.call "CBS_init" (as := [i64, i64, i64]) (bs := [])
    (Arg.var cbs, Arg.var scrPtr, Arg.var totalLen, ()) fun _ =>
  cbbGuard "CBS_get_u16_length_prefixed" [i64, i64] (Arg.var cbs, Arg.var frame, ()) <|
  Expr.call "CBS_len" (as := [i64]) (bs := [i64]) (Arg.var cbs, ()) fun p =>
  Expr.let_ (op2 (.ne i64) (Arg.var p.fst) (Arg.imm 0#64)) fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) <|
  cbbGuard "CBS_get_u16" [i64, i64] (Arg.var frame, Arg.var gotOutLen, ()) <|
  Expr.load i16 (Arg.var gotOutLen) fun ld =>
  Expr.let_ (op1 (.zext 16 32) (Arg.var ld)) fun p =>
  Expr.let_ (op2 (.ne i32) (Arg.var p.fst) (Arg.imm 32#32)) fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) <|
  cbbGuard "CBS_get_u8_length_prefixed" [i64, i64] (Arg.var frame, Arg.var fullLbl, ()) <|
  cbbGuard "CBS_get_bytes" [i64, i64, i64] (Arg.var fullLbl, Arg.var pfxCbs, Arg.imm 6#64, ()) <|
  cbsExpectByte pfxCbs tmpU8 0x74#32 <| cbsExpectByte pfxCbs tmpU8 0x6c#32 <|
  cbsExpectByte pfxCbs tmpU8 0x73#32 <| cbsExpectByte pfxCbs tmpU8 0x31#32 <|
  cbsExpectByte pfxCbs tmpU8 0x33#32 <| cbsExpectByte pfxCbs tmpU8 0x20#32 <|
  cbbGuard "CBS_mem_equal" [i64, i64, i64]
    (Arg.var fullLbl, Arg.var labelPtr, Arg.var labelLen, ()) k
private theorem bv64_ofNat_sub_ofNat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have hb : b < 2 ^ 64 := Nat.lt_of_le_of_lt hle ha
  have hleBv : BitVec.ofNat 64 b ≤ BitVec.ofNat 64 a := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ha]
    exact hle
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hleBv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)]
private theorem roundtrip_cbs_hdr_wp (Γ : Env) (hSat : Γ.Sat cbsCbbTable)
    (scrPtr labelPtr labelLen totalLen : Val i64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (k : Expr Val Cont [i64]) (labelBs ctxBs : List UInt8) (cbs0 frame0 fl0 pfx0 : CBS)
    (gol0 : BitVec 16) (tu80 : BitVec 8) (hdrRest : Mem 64 → Prop)
    (hlabL : labelBs.length = labelLen.toNat) (hlab249 : labelBs.length ≤ 249)
    (hctx255 : ctxBs.length ≤ 255)
    (htot : totalLen = BitVec.ofNat 64 (16 + labelBs.length + ctxBs.length))
    (hm : let body := encodeHkdfLabel 32 labelBs ctxBs ++ [0x01, 0x02, 0x03, 0x04]
      (Eq ((encodeU16BE body.length ++ body ++ []).At scrPtr) ⋆
        Eq (cbs0.At (scrPtr + 520#64)) ⋆ Eq (frame0.At (scrPtr + 536#64)) ⋆
        Eq (fl0.At (scrPtr + 552#64)) ⋆ Eq (pfx0.At (scrPtr + 568#64)) ⋆
        cell (t := i16) (scrPtr + 616#64) gol0 ⋆ cell (t := i8) (scrPtr + 624#64) tu80 ⋆
        Eq (labelBs.At labelPtr) ⋆ hdrRest) m)
    (hk : let body := encodeHkdfLabel 32 labelBs ctxBs ++ [0x01, 0x02, 0x03, 0x04]
      let ctxTail := UInt8.ofNat ctxBs.length :: (ctxBs ++ [0x01, 0x02, 0x03, 0x04])
      let tailBase := scrPtr + 2#64 + 2#64 + BitVec.ofNat 64 (1 + (6 + labelBs.length))
      ∀ (cbs1 pfx1 : CBS) m',
        (Eq ((encodeU16BE body.length).At scrPtr) ⋆ Eq ((encodeU16BE 32).At (scrPtr + 2#64)) ⋆
          Eq ([UInt8.ofNat (6 + labelBs.length)].At (scrPtr + 2#64 + 2#64)) ⋆
          Eq ((asciiBytes "tls13 ").At (scrPtr + 2#64 + 2#64 + 1#64)) ⋆
          Eq (labelBs.At (scrPtr + 2#64 + 2#64 + 1#64 + 6#64)) ⋆
          Eq (ctxTail.At tailBase) ⋆
          Eq (cbs1.At (scrPtr + 520#64)) ⋆
          Eq (({ data := tailBase, len := BitVec.ofNat 64 ctxTail.length } : CBS).At
            (scrPtr + 536#64)) ⋆
          Eq (({ data := scrPtr + 2#64 + 2#64 + 1#64 + 6#64, len := labelLen } : CBS).At
            (scrPtr + 552#64)) ⋆
          Eq (pfx1.At (scrPtr + 568#64)) ⋆
          cell (t := i16) (scrPtr + 616#64) 32#16 ⋆
          cell (t := i8) (scrPtr + 624#64) 0x20#8 ⋆
          Eq (labelBs.At labelPtr) ⋆ hdrRest) m' →
        wp Γ Q X k m') :
    wp Γ Q X (roundtripCbsHdr scrPtr labelPtr labelLen totalLen k) m := by
  let hkdf := encodeHkdfLabel 32 labelBs ctxBs; let body := hkdf ++ [0x01, 0x02, 0x03, 0x04]
  let ctxTail := UInt8.ofNat ctxBs.length :: (ctxBs ++ [0x01, 0x02, 0x03, 0x04])
  have h6 : (asciiBytes "tls13 ").length = 6 := by decide
  have hbodyL : body.length = 14 + labelBs.length + ctxBs.length := body_len labelBs ctxBs
  have hct : ctxTail.length = 5 + ctxBs.length := by
    simp only [ctxTail, List.length_cons, List.length_append, List.length_nil]
    rw [Nat.add_right_comm ctxBs.length 4 1, Nat.add_comm ctxBs.length 5]
  have h16LC_le : 16 + labelBs.length + ctxBs.length ≤ 520 :=
    Nat.add_le_add (Nat.add_le_add_left hlab249 16) hctx255
  have h14LC_le : 14 + labelBs.length + ctxBs.length ≤ 518 :=
    Nat.add_le_add (Nat.add_le_add_left hlab249 14) hctx255
  have h6L_le : 6 + labelBs.length ≤ 255 := Nat.add_le_add_left hlab249 6
  have hbody01 : body.getD 0 0 = 0 ∧ body.getD 1 0 = 32 := by
    simp [body, hkdf, encodeHkdfLabel, encodeU16BE, List.getD]
  have hbodyDrop2 : body.drop 2 = UInt8.ofNat (asciiBytes "tls13 " ++ labelBs).length ::
      ((asciiBytes "tls13 " ++ labelBs) ++ ctxTail) := by
    simp only [body, hkdf, encodeHkdfLabel, encodeU16BE, ctxTail, List.length_append, h6,
      List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, List.append_assoc]
  have hbodyTake2 : body.take 2 = encodeU16BE 32 := by
    simp [body, hkdf, encodeHkdfLabel, encodeU16BE]
  have hdec32 : decodeU16BE (body.getD 0 0) (body.getD 1 0) = 32 := by
    rw [hbody01.1, hbody01.2]; decide
  have h2bodyEq : 2 + body.length = 16 + labelBs.length + ctxBs.length := by
    rw [hbodyL, ← Nat.add_assoc 2, ← Nat.add_assoc 2 14]
  have hzero : BitVec.ofNat 64 (16 + labelBs.length + ctxBs.length) -
      BitVec.ofNat 64 (2 + body.length) = 0#64 := by
    rw [h2bodyEq, bv64_ofNat_sub_ofNat (Nat.le_refl _) (rt_le_u64 (Nat.le_trans h16LC_le (by
      decide))), Nat.sub_self]
  have hlabLenEq : labelLen = BitVec.ofNat 64 labelBs.length :=
    BitVec.eq_of_toNat_eq (by simp [hlabL])
  have hflLen : BitVec.ofNat 64 (asciiBytes "tls13 " ++ labelBs).length - 6#64 = labelLen := by
    rw [List.length_append, h6, hlabLenEq]
    change BitVec.ofNat 64 (6 + labelBs.length) - BitVec.ofNat 64 6 = _
    rw [bv64_ofNat_sub_ofNat (Nat.le_add_right 6 _) (rt_le_u64 (Nat.le_trans h6L_le (by decide))),
      Nat.add_sub_cancel_left]
  have hbodySub2 : 14 + labelBs.length + ctxBs.length - 2 = 12 + labelBs.length + ctxBs.length :=
    nat_sub_eq_of_add (by rw [← Nat.add_assoc 2, ← Nat.add_assoc 2 12])
  have h12Split : 1 + (6 + labelBs.length) + (5 + ctxBs.length) =
      12 + labelBs.length + ctxBs.length := by
    rw [← Nat.add_assoc 1 6, ← Nat.add_assoc (1 + 6 + labelBs.length) 5,
      Nat.add_right_comm 7 labelBs.length 5]
  have hctLen : BitVec.ofNat 64 body.length - 2#64 -
      BitVec.ofNat 64 (1 + (asciiBytes "tls13 " ++ labelBs).length) =
      BitVec.ofNat 64 ctxTail.length := by
    rw [hbodyL, List.length_append, h6, hct]; change BitVec.ofNat 64 _ - BitVec.ofNat 64 2 - _ = _
    rw [bv64_ofNat_sub_ofNat (Nat.le_add_right_of_le (Nat.le_add_right_of_le (by decide)))
        (rt_le_u64 (Nat.le_trans h14LC_le (by decide))), hbodySub2,
      bv64_ofNat_sub_ofNat (h12Split ▸ Nat.le_add_right _ _)
        (rt_le_u64 (Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hlab249 12) hctx255) (by
          decide))),
      nat_sub_eq_of_add h12Split]
  subst htot; dsimp only [roundtripCbsHdr] at hm hk ⊢
  refine wp_call_has_rt (has_cbsInit hSat) ⟨cbs0, _, fperm% hm, fun m1 hm1 => ?_⟩
  refine cbbGuard_wp (has_cbsGetU16LenPrefixedAdv hSat)
    ⟨⟨scrPtr, BitVec.ofNat 64 (16 + labelBs.length + ctxBs.length)⟩,
      frame0, body, [], _, Nat.lt_of_le_of_lt (hbodyL.symm ▸ h14LC_le) (by decide),
      by rw [List.length_nil, Nat.add_zero]; dsimp only
         rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rt_le_u64 (Nat.le_trans h16LC_le (by decide))),
           h2bodyEq],
      fperm% hm1, fun m2 hm2 => ⟨rfl, ?_⟩⟩
  rw [hzero, ← eq_nil_At] at hm2
  refine cbsExpectLenZero_wp (has_cbsLen hSat) (fperm% hm2) ?_
  refine cbbGuard_wp (has_cbsGetU16Adv hSat)
    ⟨⟨scrPtr + 2#64, BitVec.ofNat 64 body.length⟩, body, gol0, _,
      by dsimp only; rw [BitVec.toNat_ofNat,
           Nat.mod_eq_of_lt (rt_le_u64 (Nat.le_trans (hbodyL.symm ▸ h14LC_le) (by decide)))],
      hbodyL.symm ▸ Nat.le_add_right_of_le (Nat.le_add_right_of_le (by decide)),
      fperm% hm2, fun m3 hm3 => ⟨rfl, ?_⟩⟩
  dsimp only at hm3; rw [hdec32, hbodyTake2, hbodyDrop2] at hm3
  refine loadExpectI16_32_wp (fperm% hm3) ?_
  refine cbbGuard_wp (has_cbsGetU8LenPrefixedAdv hSat)
    ⟨⟨scrPtr + 2#64 + 2#64, BitVec.ofNat 64 body.length - 2#64⟩,
      fl0, asciiBytes "tls13 " ++ labelBs, ctxTail, _,
      by rw [List.length_append, h6]; exact Nat.lt_of_le_of_lt h6L_le (by decide),
      by dsimp only
         change _ = (BitVec.ofNat 64 body.length - BitVec.ofNat 64 2).toNat
         rw [List.length_append, h6, hct, hbodyL,
           bv64_ofNat_sub_ofNat (Nat.le_add_right_of_le (Nat.le_add_right_of_le (by decide)))
             (rt_le_u64 (Nat.le_trans h14LC_le (by decide))), hbodySub2,
           BitVec.toNat_ofNat,
           Nat.mod_eq_of_lt (rt_le_u64 (Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hlab249
             12) hctx255) (by decide))), h12Split],
      fperm% hm3, fun m4 hm4 => ⟨rfl, ?_⟩⟩
  refine cbbGuard_wp (has_cbsGetBytesAdv hSat)
    ⟨⟨scrPtr + 2#64 + 2#64 + 1#64, BitVec.ofNat 64 (asciiBytes "tls13 " ++ labelBs).length⟩,
      pfx0, asciiBytes "tls13 ", labelBs, _, h6,
      by dsimp only
         rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
           (by rw [List.length_append, h6]; exact rt_le_u64 (Nat.le_trans h6L_le (by decide))),
           List.length_append],
      fperm% hm4, fun m5 hm5 => ⟨rfl, ?_⟩⟩
  rw [hflLen, hctLen, List.length_append, h6] at hm5
  refine cbsExpectTls13Pfx_wp (has_cbsGetU8Drop hSat) (fperm% hm5)
    fun pfx1 m6 hm6 => ?_
  refine cbbGuard_wp (has_cbsMemEqualEq hSat)
    ⟨⟨scrPtr + 2#64 + 2#64 + 1#64 + 6#64, labelLen⟩, labelBs, _,
      hlabL, hlabL, fperm% hm6, ⟨rfl, ?_⟩⟩
  exact hk ⟨scrPtr + BitVec.ofNat 64 (2 + body.length), 0#64⟩
    pfx1 m6 (by dsimp only [body, hkdf, ctxTail] at hm6 ⊢; exact fperm% hm6)
private noncomputable def roundtripCbsTail (scrPtr ctxPtr ctxLen : Val i64) : Expr Val Cont [i64] :=
  let frame := scrPtr + 536#64; let gotCtx := scrPtr + 584#64; let u32Cbs := scrPtr + 600#64
  let tmpU8 := scrPtr + 624#64; let tmpU32 := scrPtr + 632#64
  cbbGuard "CBS_get_u8_length_prefixed" [i64, i64] (Arg.var frame, Arg.var gotCtx, ()) <|
  cbbGuard "CBS_mem_equal" [i64, i64, i64] (Arg.var gotCtx, Arg.var ctxPtr, Arg.var ctxLen, ()) <|
  Expr.call "CBS_data" (as := [i64]) (bs := [i64]) (Arg.var frame, ()) fun p =>
  Expr.call "CBS_len" (as := [i64]) (bs := [i64]) (Arg.var frame, ()) fun p1 =>
  Expr.call "CBS_init" (as := [i64, i64, i64]) (bs := [])
    (Arg.var u32Cbs, Arg.var p.fst, Arg.var p1.fst, ()) fun _ =>
  cbbGuard "CBS_get_u32" [i64, i64] (Arg.var u32Cbs, Arg.var tmpU32, ()) <|
  Expr.load i32 (Arg.var tmpU32) fun ld =>
  Expr.let_ (op2 (.ne i32) (Arg.var ld) (Arg.imm 0x01020304#32)) fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) <|
  cbbGuard "CBS_get_u24" [i64, i64] (Arg.var frame, Arg.var tmpU32, ()) <|
  Expr.load i32 (Arg.var tmpU32) fun ld =>
  Expr.let_ (op2 (.ne i32) (Arg.var ld) (Arg.imm 0x010203#32)) fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) <|
  cbsExpectByte frame tmpU8 0x04#32 <|
  Expr.call "CBS_len" (as := [i64]) (bs := [i64]) (Arg.var frame, ()) fun p =>
  Expr.let_ (op2 (.ne i64) (Arg.var p.fst) (Arg.imm 0#64)) fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) <| Expr.ret (Arg.imm 1, ())
private theorem roundtrip_cbs_tail_wp (Γ : Env) (hSat : Γ.Sat cbsCbbTable)
    (scrPtr ctxPtr ctxLen tailBase : Val i64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (ctxBs : List UInt8) (gctx0 u32c0 : CBS) (tu80 : BitVec 8) (tu320 : BitVec 32)
    (tailRest : Mem 64 → Prop) (hctxL : ctxBs.length = ctxLen.toNat) (hctx255 : ctxBs.length ≤ 255)
    (hm : let ctxTail := UInt8.ofNat ctxBs.length :: (ctxBs ++ [0x01, 0x02, 0x03, 0x04])
      (Eq (ctxTail.At tailBase) ⋆
        Eq (({ data := tailBase, len := BitVec.ofNat 64 ctxTail.length } : CBS).At
          (scrPtr + 536#64)) ⋆
        Eq (gctx0.At (scrPtr + 584#64)) ⋆ Eq (u32c0.At (scrPtr + 600#64)) ⋆
        cell (t := i8) (scrPtr + 624#64) tu80 ⋆ cell (t := i32) (scrPtr + 632#64) tu320 ⋆
        Eq (ctxBs.At ctxPtr) ⋆ tailRest) m)
    (hk : ∀ (frame1 gctx1 u32c1 : CBS) m',
      (Eq ([UInt8.ofNat ctxBs.length].At tailBase) ⋆ Eq (ctxBs.At (tailBase + 1#64)) ⋆
        Eq ([0x01, 0x02, 0x03].At (tailBase + BitVec.ofNat 64 (1 + ctxBs.length))) ⋆
        Eq ([0x04].At (tailBase + BitVec.ofNat 64 (1 + ctxBs.length) + 3#64)) ⋆
        Eq (frame1.At (scrPtr + 536#64)) ⋆ Eq (gctx1.At (scrPtr + 584#64)) ⋆
        Eq (u32c1.At (scrPtr + 600#64)) ⋆
        cell (t := i8) (scrPtr + 624#64) 0x04#8 ⋆
        cell (t := i32) (scrPtr + 632#64) 0x010203#32 ⋆
        Eq (ctxBs.At ctxPtr) ⋆ tailRest) m' →
      Q (1#64, ()) m') :
    wp Γ Q X (roundtripCbsTail scrPtr ctxPtr ctxLen) m := by
  let ctxTail := UInt8.ofNat ctxBs.length :: (ctxBs ++ [0x01, 0x02, 0x03, 0x04])
  have hctxLenEq : ctxLen = BitVec.ofNat 64 ctxBs.length := BitVec.eq_of_toNat_eq (by simp [hctxL])
  have hctLen : ctxTail.length = 1 + ctxBs.length + 4 := by
    simp only [ctxTail, List.length_cons, List.length_append, List.length_nil]
    rw [Nat.add_right_comm ctxBs.length 4 1, Nat.add_comm ctxBs.length 1]
  have hct_le : ctxTail.length ≤ 260 :=
    hctLen.symm ▸ Nat.add_le_add_right (Nat.add_le_add_left hctx255 1) 4
  have hctxRem : BitVec.ofNat 64 ctxTail.length - BitVec.ofNat 64 (1 + ctxBs.length) =
      4#64 := by
    rw [hctLen, bv64_ofNat_sub_ofNat (Nat.le_add_right _ 4)
      (rt_le_u64 (Nat.le_trans (hctLen ▸ hct_le) (by decide))), Nat.add_sub_cancel_left]
  have hu32 : BitVec.ofNat 32 (decodeU32BE (([0x01, 0x02, 0x03, 0x04] : List UInt8).getD 0 0)
      (([0x01, 0x02, 0x03, 0x04] : List UInt8).getD 1 0)
      (([0x01, 0x02, 0x03, 0x04] : List UInt8).getD 2 0)
      (([0x01, 0x02, 0x03, 0x04] : List UInt8).getD 3 0)) = 0x01020304#32 := by decide
  have hu24 : BitVec.ofNat 32 (decodeU24BE (([0x01, 0x02, 0x03, 0x04] : List UInt8).getD 0 0)
      (([0x01, 0x02, 0x03, 0x04] : List UInt8).getD 1 0)
      (([0x01, 0x02, 0x03, 0x04] : List UInt8).getD 2 0)) = 0x010203#32 := by decide
  dsimp only [roundtripCbsTail] at hm ⊢
  refine cbbGuard_wp (has_cbsGetU8LenPrefixedAdv hSat)
    ⟨⟨tailBase, BitVec.ofNat 64 ctxTail.length⟩, gctx0, ctxBs,
      [0x01, 0x02, 0x03, 0x04], _, Nat.lt_of_le_of_lt hctx255 (by decide),
      by dsimp only
         rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rt_le_u64 (Nat.le_trans hct_le (by decide))),
           hctLen]; rfl,
      fperm% hm, fun m1 hm1 => ⟨rfl, ?_⟩⟩
  rw [← hctxLenEq, hctxRem] at hm1
  refine cbbGuard_wp (has_cbsMemEqualEq hSat)
    ⟨⟨tailBase + 1#64, ctxLen⟩, ctxBs, _, hctxL, hctxL, fperm% hm1, ⟨rfl, ?_⟩⟩
  refine wp_call_has_rt (has_cbsData hSat)
    ⟨⟨tailBase + BitVec.ofNat 64 (1 + ctxBs.length), 4#64⟩, _, fperm% hm1, ?_⟩
  refine wp_call_has_rt (has_cbsLen hSat)
    ⟨⟨tailBase + BitVec.ofNat 64 (1 + ctxBs.length), 4#64⟩, _, fperm% hm1, ?_⟩
  refine wp_call_has_rt (has_cbsInit hSat) ⟨u32c0, _, fperm% hm1, fun m2 hm2 => ?_⟩
  refine cbbGuard_wp (has_cbsGetU32Ok hSat) ⟨⟨tailBase + BitVec.ofNat 64 (1 + ctxBs.length), 4#64⟩,
    [0x01, 0x02, 0x03, 0x04], tu320, _, rfl, by decide, fperm% hm2, fun m3 hm3 =>
      ⟨rfl, ?_⟩⟩
  dsimp only at hm3; rw [hu32] at hm3; refine loadExpectI32_wp (fperm% hm3) ?_
  refine cbbGuard_wp (has_cbsGetU24Adv hSat)
    ⟨⟨tailBase + BitVec.ofNat 64 (1 + ctxBs.length), 4#64⟩, [0x01, 0x02, 0x03, 0x04],
      0x01020304#32, _, rfl, by decide, fperm% hm3, fun m4 hm4 => ⟨rfl, ?_⟩⟩
  simp only [List.take, List.drop] at hm4; rw [hu24] at hm4
  refine loadExpectI32_wp (fperm% hm4) ?_
  refine cbsExpectByte_wp (has_cbsGetU8Drop hSat) (b := 0x04) (rest := []) rfl rfl
    (fperm% hm4) fun m5 hm5 => ?_
  rw [← eq_nil_At, show (4#64 - 3#64 - 1#64 : BitVec 64) = 0#64 from rfl] at hm5
  refine cbsExpectLenZero_wp (has_cbsLen hSat) (fperm% hm5) ?_
  exact hk ⟨tailBase + BitVec.ofNat 64 (1 + ctxBs.length) + 3#64 + 1#64, 0#64⟩
    ⟨tailBase + 1#64, ctxLen⟩ ⟨tailBase + BitVec.ofNat 64 (1 + ctxBs.length) + 4#64, 0#64⟩
    m5 (fperm% hm5)

/-! ## 6. End-to-End `cbs_cbb_roundtrip_entry_wp` & 39-Function `ModuleOk` -/
private c0_subexpr_slice! roundtripEntrySlice from cbs_cbb_roundtrip_entry_body at []
  cut [k at [to_jnz, jnzF, to_jnz, jnzF]]
private c0_subexpr! roundtripValidSub from cbs_cbb_roundtrip_entry_body at
  [to_jnz, jnzF, to_jnz, jnzF]
private theorem roundtripEntry_eq (scrPtr labelPtr labelLen ctxPtr ctxLen : Val i64) :
    cbs_cbb_roundtrip_entry_body Val Cont (scrPtr, labelPtr, labelLen, ctxPtr, ctxLen, ()) =
      roundtripEntrySlice labelLen ctxLen
        (roundtripValidSub scrPtr labelPtr labelLen ctxPtr ctxLen) :=
  roundtripEntrySlice_eq scrPtr labelPtr labelLen ctxPtr ctxLen
section
set_option allowUnsafeReducibility true
attribute [semireducible] roundtripValidSub
end
private theorem roundtripValid_wp (Γ : Env) (hSat : Γ.Sat cbsCbbTable)
    (scrPtr labelPtr labelLen ctxPtr ctxLen : Val i64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (buf0 labelBs ctxBs : List UInt8) (d0 l0 : BitVec 64) (R : Mem 64 → Prop)
    (hbuf0L : buf0.length = 520) (hscrNW : scrPtr.toNat + 688 < 2 ^ 64)
    (hlabL : labelBs.length = labelLen.toNat) (hctxL : ctxBs.length = ctxLen.toNat)
    (hlab249 : labelBs.length ≤ 249) (hctx255 : ctxBs.length ≤ 255)
    (hmCbb : (Eq (buf0.At scrPtr) ⋆ region (scrPtr + 520#64) 48 ⋆
      region (scrPtr + 568#64) 48 ⋆ region (scrPtr + 616#64) 48 ⋆
      cell64 (scrPtr + 664#64) d0 ⋆ cell64 (scrPtr + 672#64) l0 ⋆
      Eq (labelBs.At labelPtr) ⋆ Eq (ctxBs.At ctxPtr) ⋆ (region (scrPtr + 680#64) 8 ⋆ R)) m)
    (hpost : let hkdf := encodeHkdfLabel 32 labelBs ctxBs
      let expected := encodeU16BE (hkdf.length + 4) ++ hkdf ++ [0x01, 0x02, 0x03, 0x04]
      ∀ (outTail : List UInt8) m', outTail.length = 688 - expected.length →
        (Eq ((expected ++ outTail).At scrPtr) ⋆ Eq (labelBs.At labelPtr) ⋆
          Eq (ctxBs.At ctxPtr) ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (roundtripValidSub scrPtr labelPtr labelLen ctxPtr ctxLen) m := by
  unfold roundtripValidSub
  refine roundtrip_cbb_phase_wp Γ hSat scrPtr labelPtr labelLen ctxPtr ctxLen m Q X _
    buf0 labelBs ctxBs d0 l0 (region (scrPtr + 680#64) 8 ⋆ R) hbuf0L hscrNW hlabL hctxL
    hlab249 hctx255 hmCbb fun mFin hmFin => ?_
  let hkdf := encodeHkdfLabel 32 labelBs ctxBs; let body := hkdf ++ [0x01, 0x02, 0x03, 0x04]
  let expected := encodeU16BE (hkdf.length + 4) ++ hkdf ++ [0x01, 0x02, 0x03, 0x04]
  let slack520 := buf0.drop (16 + labelBs.length + ctxBs.length)
  have hexpL : expected.length = 16 + labelBs.length + ctxBs.length := expected_len labelBs ctxBs
  have hexpLe520 : expected.length ≤ 520 :=
    hexpL.symm ▸ Nat.add_le_add (Nat.add_le_add_left hlab249 16) hctx255
  have hslackL : slack520.length = 520 - expected.length := by
    dsimp [slack520]; rw [List.length_drop, hbuf0L, hexpL]
  have hexpPlusSlack : expected.length + slack520.length = 520 := by
    rw [hslackL, Nat.add_sub_cancel' hexpLe520]
  obtain ⟨cbs0, frame0, fl0, pfx0, gctx0, u32c0, gol0, tu80, tu320, hmCbs⟩ :=
    repack_cbb_to_cbs_168 scrPtr _ _ _
      (Eq ((expected ++ slack520).At scrPtr) ⋆ Eq (labelBs.At labelPtr) ⋆
        Eq (ctxBs.At ctxPtr) ⋆ R) (m := mFin) (fperm% hmFin)
  rw [eq_append_At scrPtr expected slack520 (by rw [hexpPlusSlack]; decide)] at hmCbs
  have hexpSplit : expected = encodeU16BE body.length ++ body ++ [] := by
    simp only [expected, body, List.append_assoc, List.append_nil,
      show hkdf.length + 4 = body.length by simp [body]]
  have hexpSplitL : (encodeU16BE body.length ++ body ++ []).length = expected.length :=
    congrArg List.length hexpSplit.symm
  rw [hexpSplit, hexpSplitL] at hmCbs
  obtain ⟨hdrRest, hhdrRestEq⟩ : ∃ hdrRest : Mem 64 → Prop, hdrRest =
      (Eq (slack520.At (scrPtr + BitVec.ofNat 64 expected.length)) ⋆
        Eq (gctx0.At (scrPtr + 584#64)) ⋆ Eq (u32c0.At (scrPtr + 600#64)) ⋆
        cell (t := i32) (scrPtr + 632#64) tu320 ⋆ region (scrPtr + 618#64) 6 ⋆
        region (scrPtr + 625#64) 7 ⋆ region (scrPtr + 636#64) 52 ⋆
        Eq (ctxBs.At ctxPtr) ⋆ R) := ⟨_, rfl⟩
  have hmHdr : (Eq ((encodeU16BE body.length ++ body ++ []).At scrPtr) ⋆
      Eq (cbs0.At (scrPtr + 520#64)) ⋆ Eq (frame0.At (scrPtr + 536#64)) ⋆
      Eq (fl0.At (scrPtr + 552#64)) ⋆ Eq (pfx0.At (scrPtr + 568#64)) ⋆
      cell (t := i16) (scrPtr + 616#64) gol0 ⋆ cell (t := i8) (scrPtr + 624#64) tu80 ⋆
      Eq (labelBs.At labelPtr) ⋆ hdrRest) mFin := by rw [hhdrRestEq]; exact fperm% hmCbs
  clear hmFin hmCbs
  refine roundtrip_cbs_hdr_wp Γ hSat scrPtr labelPtr labelLen (BitVec.ofNat 64 expected.length)
    mFin Q X _ labelBs ctxBs cbs0 frame0 fl0 pfx0 gol0 tu80 hdrRest hlabL hlab249 hctx255
    (by rw [hexpL]) hmHdr fun cbs1 pfx1 mHdr hmHdr' => ?_
  let tailBase := scrPtr + 2#64 + 2#64 + BitVec.ofNat 64 (1 + (6 + labelBs.length))
  obtain ⟨tailRest, htailRestEq⟩ : ∃ tailRest : Mem 64 → Prop, tailRest =
      (Eq ((encodeU16BE body.length).At scrPtr) ⋆ Eq ((encodeU16BE 32).At (scrPtr + 2#64)) ⋆
        Eq ([UInt8.ofNat (6 + labelBs.length)].At (scrPtr + 2#64 + 2#64)) ⋆
        Eq ((asciiBytes "tls13 ").At (scrPtr + 2#64 + 2#64 + 1#64)) ⋆
        Eq (labelBs.At (scrPtr + 2#64 + 2#64 + 1#64 + 6#64)) ⋆
        Eq (slack520.At (scrPtr + BitVec.ofNat 64 expected.length)) ⋆
        Eq (cbs1.At (scrPtr + 520#64)) ⋆
        Eq (({ data := scrPtr + 2#64 + 2#64 + 1#64 + 6#64, len := labelLen } : CBS).At
          (scrPtr + 552#64)) ⋆
        Eq (pfx1.At (scrPtr + 568#64)) ⋆ cell (t := i16) (scrPtr + 616#64) 32#16 ⋆
        region (scrPtr + 618#64) 6 ⋆ region (scrPtr + 625#64) 7 ⋆
        region (scrPtr + 636#64) 52 ⋆ Eq (labelBs.At labelPtr) ⋆ R) := ⟨_, rfl⟩
  let ctxTail := UInt8.ofNat ctxBs.length :: (ctxBs ++ [0x01, 0x02, 0x03, 0x04])
  have hmTail : (Eq (ctxTail.At tailBase) ⋆
      Eq (({ data := tailBase, len := BitVec.ofNat 64 ctxTail.length } : CBS).At
        (scrPtr + 536#64)) ⋆
      Eq (gctx0.At (scrPtr + 584#64)) ⋆ Eq (u32c0.At (scrPtr + 600#64)) ⋆
      cell (t := i8) (scrPtr + 624#64) 0x20#8 ⋆ cell (t := i32) (scrPtr + 632#64) tu320 ⋆
      Eq (ctxBs.At ctxPtr) ⋆ tailRest) mHdr := by
    rw [hhdrRestEq] at hmHdr'; rw [htailRestEq]; exact fperm% hmHdr'
  clear hmHdr'
  refine roundtrip_cbs_tail_wp Γ hSat scrPtr ctxPtr ctxLen tailBase mHdr Q X ctxBs gctx0
    u32c0 0x20#8 tu320 tailRest hctxL hctx255 hmTail fun frame1 gctx1 u32c1 mEnd hmEnd => ?_
  have hExp := expected_split_At scrPtr labelBs ctxBs hlab249 hctx255; dsimp only at hExp
  have hmExp : (Eq (cbs1.At (scrPtr + 520#64)) ⋆ (Eq (frame1.At (scrPtr + 536#64)) ⋆
      (Eq (({ data := scrPtr + 2#64 + 2#64 + 1#64 + 6#64, len := labelLen } : CBS).At
        (scrPtr + 552#64)) ⋆ (Eq (pfx1.At (scrPtr + 568#64)) ⋆
      (Eq (gctx1.At (scrPtr + 584#64)) ⋆ (Eq (u32c1.At (scrPtr + 600#64)) ⋆
      (cell (t := i16) (scrPtr + 616#64) 32#16 ⋆ (region (scrPtr + 618#64) 6 ⋆
      (cell (t := i8) (scrPtr + 624#64) 0x04#8 ⋆ (region (scrPtr + 625#64) 7 ⋆
      (cell (t := i32) (scrPtr + 632#64) 0x010203#32 ⋆ (region (scrPtr + 636#64) 52 ⋆
      (Eq (expected.At scrPtr) ⋆
        (Eq (slack520.At (scrPtr + BitVec.ofNat 64 expected.length)) ⋆
          (Eq (labelBs.At labelPtr) ⋆ Eq (ctxBs.At ctxPtr) ⋆ R))))))))))))))) mEnd := by
    rw [htailRestEq] at hmEnd; rw [hExp]; exact fperm% hmEnd
  obtain ⟨outTail, houtTailL, hmFinal⟩ := merge_cbs_scr_688 scrPtr expected slack520
    hexpPlusSlack cbs1 frame1 _ pfx1 gctx1 u32c1 32#16 0x04#8 0x010203#32
    (Eq (labelBs.At labelPtr) ⋆ Eq (ctxBs.At ctxPtr) ⋆ R) hmExp
  exact hpost outTail mEnd houtTailL (fperm% hmFinal)

public theorem cbs_cbb_roundtrip_entry_wp (Γ : Env) (hSat : Γ.Sat cbsCbbTable) : ∀ a m Q X,
    cbsRoundtripEntrySpec a m Q X → Func.wp Γ cbs_cbb_roundtrip_entry_body a m Q X := by
  rintro ⟨scrPtr, labelPtr, labelLen, ctxPtr, ctxLen, ⟨⟩⟩ m Q X
    ⟨scrBs, labelBs, ctxBs, R, hscrL, hscrNW, hlabL, hctxL, hm, hpost⟩
  unfold Func.wp; rw [roundtripEntry_eq]; unfold roundtripEntrySlice
  by_cases hbounds : labelBs.length ≤ 249 ∧ ctxBs.length ≤ 255
  · rw [ite_eq_left hbounds] at hpost
    obtain ⟨hlab249, hctx255⟩ := hbounds
    obtain ⟨buf0, d0, l0, hbuf0L, hmSplit⟩ := split_scr_cbb_688 scrPtr scrBs hscrL
      (Eq (labelBs.At labelPtr) ⋆ Eq (ctxBs.At ctxPtr) ⋆ R) (m := m) (fperm% hm)
    clear hm
    have hmCbb : (Eq (buf0.At scrPtr) ⋆ region (scrPtr + 520#64) 48 ⋆
        region (scrPtr + 568#64) 48 ⋆ region (scrPtr + 616#64) 48 ⋆
        cell64 (scrPtr + 664#64) d0 ⋆ cell64 (scrPtr + 672#64) l0 ⋆
        Eq (labelBs.At labelPtr) ⋆ Eq (ctxBs.At ctxPtr) ⋆
        (region (scrPtr + 680#64) 8 ⋆ R)) m := fperm% hmSplit
    clear hmSplit
    have hValid := roundtripValid_wp Γ hSat scrPtr labelPtr labelLen ctxPtr ctxLen m Q X
      buf0 labelBs ctxBs d0 l0 R hbuf0L hscrNW hlabL hctxL hlab249 hctx255 hmCbb hpost
    c0_hfast_nogrp_nobound
    · exact absurd (hlabL ▸ hc) (Nat.not_lt_of_ge hlab249)
    · exact absurd (hctxL ▸ hc) (Nat.not_lt_of_ge hctx255)
    · exact hValid
  · rw [ite_eq_right hbounds] at hpost
    c0_hfast_nogrp_nobound
    · exact hpost
    · exact hpost
    · have hL' : ¬ (249#64 : BitVec 64).toNat < labelLen.toNat := by assumption
      have hC' : ¬ (255#64 : BitVec 64).toNat < ctxLen.toNat := by assumption
      exact absurd ⟨Nat.le_of_not_lt (hlabL.symm ▸ hL'), Nat.le_of_not_lt (hctxL.symm ▸ hC')⟩
        hbounds
private theorem cbsCbbMod_acyclic : cbsCbb_module.checkAcyclic = true := by t_kernel_rfl

public theorem cbsCbbMod_ok : ModuleOk cbsCbbEnv cbsCbb_module :=
  Env.ofTable_moduleOk cbsCbbMod_acyclic
    ⟨ CBS_init_wf, CBS_data_wf, CBS_len_wf, CBS_skip_wf, CBS_get_u8_wf, CBS_get_u16_wf,
      CBS_get_u24_wf, CBS_get_u32_wf, CBS_get_u64_wf, CBS_get_bytes_wf, CBS_copy_bytes_wf,
      CBS_get_u8_length_prefixed_wf, CBS_get_u16_length_prefixed_wf,
      CBS_get_u24_length_prefixed_wf, CBS_mem_equal_wf,
      cbb_get_base_wf, cbb_on_error_wf, CBB_zero_wf, CBB_init_fixed_wf, CBB_cleanup_wf,
      CBB_flush_wf, CBB_discard_child_wf, CBB_finish_wf, CBB_data_wf, CBB_len_wf,
      CBB_reserve_wf, CBB_did_write_wf, CBB_add_space_wf, CBB_add_bytes_wf, CBB_add_u8_wf,
      CBB_add_u16_wf, CBB_add_u24_wf, CBB_add_u32_wf, CBB_add_u64_wf,
      cbb_add_length_prefixed_wf, CBB_add_u8_length_prefixed_wf,
      CBB_add_u16_length_prefixed_wf, CBB_add_u24_length_prefixed_wf,
      cbs_cbb_roundtrip_entry_wf, trivial ⟩
    ⟨ .of (CBS_init_wp _), .of (CBS_data_wp _), .of (CBS_len_wp _), .of (CBS_skip_wp _),
      .of (CBS_get_u8_wp _), .of (CBS_get_u16_wp _), .of (CBS_get_u24_wp _),
      .of (CBS_get_u32_wp _), .of (CBS_get_u64_wp _), .of (CBS_get_bytes_wp _),
      .of (CBS_copy_bytes_wp _), .of (CBS_get_u8_length_prefixed_wp _),
      .of (CBS_get_u16_length_prefixed_wp _), .of (CBS_get_u24_length_prefixed_wp _),
      .of (CBS_mem_equal_wp _),
      .of (cbb_get_base_wp _), .of (cbb_on_error_wp _ (has_cbbGetBase cbsCbbEnv_sat)),
      .of (CBB_zero_wp _), .of (CBB_init_fixed_wp _ (has_cbbZero cbsCbbEnv_sat)),
      .of (CBB_cleanup_wp _),
      .of (CBB_flush_wp _ (has_cbbGetBase cbsCbbEnv_sat) (has_cbbOnError cbsCbbEnv_sat)),
      .of (CBB_discard_child_wp _ (has_cbbGetBase cbsCbbEnv_sat)),
      .of (CBB_finish_wp _ (has_cbbFlush cbsCbbEnv_sat) (has_cbbCleanup cbsCbbEnv_sat)),
      .of (CBB_data_wp _), .of (CBB_len_wp _),
      .of (CBB_reserve_wp _ (has_cbbFlush cbsCbbEnv_sat) (has_cbbGetBase cbsCbbEnv_sat)),
      .of (CBB_did_write_wp _ (has_cbbGetBase cbsCbbEnv_sat)),
      .of (CBB_add_space_wp _ (has_cbbReserve cbsCbbEnv_sat) (has_cbbGetBase cbsCbbEnv_sat)),
      .of (CBB_add_bytes_wp _ (has_cbbFlush cbsCbbEnv_sat) (has_cbbGetBase cbsCbbEnv_sat)),
      .of (CBB_add_u8_wp _ (has_cbbFlush cbsCbbEnv_sat) (has_cbbGetBase cbsCbbEnv_sat)),
      .of (CBB_add_u16_wp _ (has_cbbFlush cbsCbbEnv_sat) (has_cbbGetBase cbsCbbEnv_sat)),
      .of (CBB_add_u24_wp _ (has_cbbFlush cbsCbbEnv_sat) (has_cbbOnError cbsCbbEnv_sat)
        (has_cbbGetBase cbsCbbEnv_sat)),
      .of (CBB_add_u32_wp _ (has_cbbFlush cbsCbbEnv_sat) (has_cbbGetBase cbsCbbEnv_sat)),
      .of (CBB_add_u64_wp _ (has_cbbFlush cbsCbbEnv_sat) (has_cbbGetBase cbsCbbEnv_sat)),
      .of (cbb_add_length_prefixed_wp _ (has_cbbFlush cbsCbbEnv_sat)
        (has_cbbGetBase cbsCbbEnv_sat) (has_cbbZero cbsCbbEnv_sat)),
      .of (CBB_add_u8_length_prefixed_wp _ (has_cbbAddLenPrefixed cbsCbbEnv_sat)),
      .of (CBB_add_u16_length_prefixed_wp _ (has_cbbAddLenPrefixed cbsCbbEnv_sat)),
      .of (CBB_add_u24_length_prefixed_wp _ (has_cbbAddLenPrefixed cbsCbbEnv_sat)),
      .of (cbs_cbb_roundtrip_entry_wp _ cbsCbbEnv_sat), trivial ⟩
#assert_std3 cbsCbbMod_ok

end LeanQbe.T.Examples.Crypto.CbsCbb
