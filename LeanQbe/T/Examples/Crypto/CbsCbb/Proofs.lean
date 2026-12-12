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

namespace LeanQbe.T.Examples.Crypto.CbsCbb

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open scoped LeanQbe.T.FC

/-! ## 1. Entry Specification, 39-Function `cbsCbbTable`, & `cbsCbbEnv` -/

public section

@[expose] def cbsRoundtripEntrySpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (scrPtr, labelPtr, labelLen, ctxPtr, ctxLen, ()) m Q _ =>
    ∃ (scrBs labelBs ctxBs : List UInt8) (R : Mem 64 → Prop),
      scrBs.length = 688 ∧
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

@[expose] def cbsCbbTable : List SpecEntry :=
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

@[expose] def cbsCbbEnv : Env := Env.ofTable cbsCbbTable

theorem cbsCbbEnv_sat : cbsCbbEnv.Sat cbsCbbTable :=
  Env.Sat.ofTable (by decide) fun _ h => h

end

/-! ## 2. Direct `Γ.Has` Extractors from `cbsCbbTable` -/

private theorem has_cbbGetBase {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "cbb_get_base" cbbGetBaseSpec :=
  h.has (e := ⟨"cbb_get_base", [i64], [i64], cbbGetBaseSpec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)

private theorem has_cbbOnError {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "cbb_on_error" cbbOnErrorSpec :=
  h.has (e := ⟨"cbb_on_error", [i64], [], cbbOnErrorSpec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)

private theorem has_cbbZero {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_zero" cbbZeroSpec :=
  h.has (e := ⟨"CBB_zero", [i64], [], cbbZeroSpec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)

private theorem has_cbbInitFixed {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_init_fixed" cbbInitFixedSpec :=
  h.has (e := ⟨"CBB_init_fixed", [i64, i64, i64], [i32], cbbInitFixedSpec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)

private theorem has_cbbCleanup {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_cleanup" cbbCleanupSpec :=
  h.has (e := ⟨"CBB_cleanup", [i64], [], cbbCleanupSpec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)

private theorem has_cbbFlush {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_flush" cbbFlushSpec :=
  h.has (e := ⟨"CBB_flush", [i64], [i32], cbbFlushSpec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)

private theorem has_cbbReserve {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_reserve" cbbReserveSpec :=
  h.has (e := ⟨"CBB_reserve", [i64, i64, i64], [i32], cbbReserveSpec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)

private theorem has_cbbAddLenPrefixed {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "cbb_add_length_prefixed" cbbAddLenPrefixedSpec :=
  h.has (e := ⟨"cbb_add_length_prefixed", [i64, i64, i8], [i32], cbbAddLenPrefixedSpec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)

private theorem has_cbsInit {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_init" cbsInitSpec :=
  h.has (e := ⟨"CBS_init", [i64, i64, i64], [], cbsInitSpec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)

private theorem has_cbsData {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_data" cbsDataSpec :=
  h.has (e := ⟨"CBS_data", [i64], [i64], cbsDataSpec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)

private theorem has_cbsLen {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_len" cbsLenSpec :=
  h.has (e := ⟨"CBS_len", [i64], [i64], cbsLenSpec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)

/-! ## 3. Scratch-Arena Split / Repack / Merge Helpers (`688` B) -/

private theorem mrg_reg_step (n1 n2 n : Nat) {a p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hp : p = a + BitVec.ofNat 64 n1) (hs : n1 + n2 = n) (hf : n ≤ 2 ^ 64)
    (h : (region a n1 ⋆ (region p n2 ⋆ R)) m) : (region a n ⋆ R) m := by
  have h' : ((region a n1 ⋆ region p n2) ⋆ R) m := by framecalc using h
  rwa [region_merge_of_sum hp hs hf] at h'

private theorem split_scr_cbb_688 (scrPtr : BitVec 64) (scrBs : List UInt8)
    (hlen : scrBs.length = 688) (R : Mem 64 → Prop) {m : Mem 64}
    (hm : (Eq (scrBs.At scrPtr) ⋆ R) m) :
    ∃ (buf0 : List UInt8) (d0 l0 : BitVec 64), buf0.length = 520 ∧
      (Eq (buf0.At scrPtr) ⋆
        region (scrPtr + 520#64) 48 ⋆ region (scrPtr + 568#64) 48 ⋆
        region (scrPtr + 616#64) 48 ⋆ cell64 (scrPtr + 664#64) d0 ⋆
        cell64 (scrPtr + 672#64) l0 ⋆ region (scrPtr + 680#64) 8 ⋆ R) m := by
  have hm1 : (Eq ((scrBs.take 520).At scrPtr) ⋆ region (scrPtr + 520#64) 168 ⋆ R) m := by
    have hsp : scrBs = scrBs.take 520 ++ scrBs.drop 520 := (List.take_append_drop 520 scrBs).symm
    rw [hsp, eq_append_At scrPtr _ _ (by simp [hlen])] at hm
    rw [List.length_take_of_le (by omega : 520 ≤ scrBs.length)] at hm
    have hreg : ∀ m0, Eq ((scrBs.drop 520).At (scrPtr + 520#64)) m0 →
        region (scrPtr + 520#64) 168 m0 := fun _ h => h ▸ ⟨scrBs.drop 520, by simp [hlen], rfl⟩
    have hm0 : (Eq ((scrBs.take 520).At scrPtr) ⋆
        (Eq ((scrBs.drop 520).At (scrPtr + 520#64)) ⋆ R)) m := by framecalc using hm
    have hm1' : (Eq ((scrBs.take 520).At scrPtr) ⋆ (region (scrPtr + 520#64) 168 ⋆ R)) m :=
      sep_mono_r (fun _ h => sep_mono hreg h) hm0
    framecalc using hm1'
  let carve (a : BitVec 64) (n1 n2 : Nat) (h : n1 + n2 ≤ 2 ^ 64) :=
    region_split_eq (a := a) (n1 := n1) (n2 := n2) rfl h
  rw [carve (scrPtr + 520#64) 48 120 (by decide)] at hm1
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 568#64) 48 72 (by decide)] at hm1
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 616#64) 48 24 (by decide)] at hm1
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 664#64) 8 16 (by decide)] at hm1
  obtain ⟨dBs, hdL, hm1⟩ := region_sep_elim (a := scrPtr + 664#64) (n := 8) (M := m)
    (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 672#64) 8 8 (by decide)] at hm1
  obtain ⟨lBs, hlL, hm1⟩ := region_sep_elim (a := scrPtr + 672#64) (n := 8) (M := m)
    (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc] at hm1
  have hdCell := fun m0 h0 => FC.cell64_of_bytes (scrPtr + 664#64) dBs hdL m0 h0
  have hlCell := fun m0 h0 => FC.cell64_of_bytes (scrPtr + 672#64) lBs hlL m0 h0
  refine ⟨scrBs.take 520, BitVec.ofInt 64 (Int.ofBytes dBs), BitVec.ofInt 64 (Int.ofBytes lBs),
    by rw [List.length_take_of_le (by omega : 520 ≤ scrBs.length)], ?_⟩
  have hmA : (Eq (dBs.At (scrPtr + 664#64)) ⋆ (Eq (lBs.At (scrPtr + 672#64)) ⋆
      (Eq ((scrBs.take 520).At scrPtr) ⋆ region (scrPtr + 520#64) 48 ⋆
        region (scrPtr + 568#64) 48 ⋆ region (scrPtr + 616#64) 48 ⋆
        region (scrPtr + 680#64) 8 ⋆ R))) m := by framecalc using hm1
  have hmB : (cell64 (scrPtr + 664#64) (BitVec.ofInt 64 (Int.ofBytes dBs)) ⋆
      (cell64 (scrPtr + 672#64) (BitVec.ofInt 64 (Int.ofBytes lBs)) ⋆
      (Eq ((scrBs.take 520).At scrPtr) ⋆ region (scrPtr + 520#64) 48 ⋆
        region (scrPtr + 568#64) 48 ⋆ region (scrPtr + 616#64) 48 ⋆
        region (scrPtr + 680#64) 8 ⋆ R))) m :=
    sep_mono hdCell (sep_mono_r (fun _ h => sep_mono hlCell h) hmA)
  framecalc using hmB

private theorem repack_cbb_to_cbs_168 (scrPtr : BitVec 64) (base : cbb_buffer_st)
    (d1 l1 : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64}
    (hm : (cbbRootHdr (scrPtr + 520#64) 0#64 ⋆
      Eq (base.At (scrPtr + 520#64 + 16#64)) ⋆ region (scrPtr + 568#64) 48 ⋆
      region (scrPtr + 616#64) 48 ⋆ cell64 (scrPtr + 664#64) d1 ⋆
      cell64 (scrPtr + 672#64) l1 ⋆ region (scrPtr + 680#64) 8 ⋆ R) m) :
    ∃ (cbs0 frame0 fl0 pfx0 gctx0 u32c0 : CBS)
      (gol0 : BitVec 16) (tu80 : BitVec 8) (tu320 : BitVec 32),
      (Eq (cbs0.At (scrPtr + 520#64)) ⋆ Eq (frame0.At (scrPtr + 536#64)) ⋆
        Eq (fl0.At (scrPtr + 552#64)) ⋆ Eq (pfx0.At (scrPtr + 568#64)) ⋆
        Eq (gctx0.At (scrPtr + 584#64)) ⋆ Eq (u32c0.At (scrPtr + 600#64)) ⋆
        cell (t := i16) (scrPtr + 616#64) gol0 ⋆ region (scrPtr + 618#64) 6 ⋆
        cell (t := i8) (scrPtr + 624#64) tu80 ⋆ region (scrPtr + 625#64) 7 ⋆
        cell (t := i32) (scrPtr + 632#64) tu320 ⋆ region (scrPtr + 636#64) 52 ⋆ R) m := by
  have hroot := cbbRoot_to_region (scrPtr + 520#64) 0#64 base (m := m) (by framecalc using hm)
  have hmReg : (region (scrPtr + 520#64) 48 ⋆ (region (scrPtr + 568#64) 48 ⋆
      (region (scrPtr + 616#64) 48 ⋆ (region (scrPtr + 664#64) 8 ⋆
      (region (scrPtr + 672#64) 8 ⋆ (region (scrPtr + 680#64) 8 ⋆ R)))))) m := by
    framecalc using hroot
  have h520 : ∀ k1 k2 : Nat, scrPtr + BitVec.ofNat 64 (520 + k1 + k2) =
      scrPtr + BitVec.ofNat 64 (520 + k1) + BitVec.ofNat 64 k2 :=
    fun k1 k2 => (ptr_add_ofNat_assoc scrPtr (520 + k1) k2).symm
  have hmReg := mrg_reg_step 48 48 96 (h520 0 48) rfl (by decide) hmReg
  have hmReg := mrg_reg_step 96 48 144 (h520 0 96) rfl (by decide) hmReg
  have hmReg := mrg_reg_step 144 8 152 (h520 0 144) rfl (by decide) hmReg
  have hmReg := mrg_reg_step 152 8 160 (h520 0 152) rfl (by decide) hmReg
  have hm1 : (region (scrPtr + 520#64) 168 ⋆ R) m :=
    mrg_reg_step 160 8 168 (h520 0 160) rfl (by decide) hmReg
  let carve (a : BitVec 64) (n1 n2 : Nat) (h : n1 + n2 ≤ 2 ^ 64) :=
    region_split_eq (a := a) (n1 := n1) (n2 := n2) rfl h
  rw [carve (scrPtr + 520#64) 16 152 (by decide)] at hm1
  obtain ⟨cbs0, hm1⟩ := CBS.of_region_frame (m := m) (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 536#64) 16 136 (by decide)] at hm1
  obtain ⟨frame0, hm1⟩ := CBS.of_region_frame (m := m) (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 552#64) 16 120 (by decide)] at hm1
  obtain ⟨fl0, hm1⟩ := CBS.of_region_frame (m := m) (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 568#64) 16 104 (by decide)] at hm1
  obtain ⟨pfx0, hm1⟩ := CBS.of_region_frame (m := m) (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 584#64) 16 88 (by decide)] at hm1
  obtain ⟨gctx0, hm1⟩ := CBS.of_region_frame (m := m) (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 600#64) 16 72 (by decide)] at hm1
  obtain ⟨u32c0, hm1⟩ := CBS.of_region_frame (m := m) (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 616#64) 2 70 (by decide)] at hm1
  obtain ⟨golBs, hgolL, hm1⟩ := region_sep_elim (a := scrPtr + 616#64) (n := 2) (M := m)
    (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 618#64) 6 64 (by decide)] at hm1
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 624#64) 1 63 (by decide)] at hm1
  obtain ⟨tu8Bs, htu8L, hm1⟩ := region_sep_elim (a := scrPtr + 624#64) (n := 1) (M := m)
    (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 625#64) 7 56 (by decide)] at hm1
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 632#64) 4 52 (by decide)] at hm1
  obtain ⟨tu32Bs, htu32L, hm1⟩ := region_sep_elim (a := scrPtr + 632#64) (n := 4) (M := m)
    (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc] at hm1
  have hgol := fun m0 h0 => FC.cell_i16_of_bytes (scrPtr + 616#64) golBs hgolL m0 h0
  have htu8 := fun m0 h0 => FC.cell_i8_of_bytes (scrPtr + 624#64) tu8Bs htu8L m0 h0
  have htu32 := fun m0 h0 => FC.cell_i32_of_bytes (scrPtr + 632#64) tu32Bs htu32L m0 h0
  refine ⟨cbs0, frame0, fl0, pfx0, gctx0, u32c0, BitVec.ofInt 16 (Int.ofBytes golBs),
    BitVec.ofInt 8 (Int.ofBytes tu8Bs), BitVec.ofInt 32 (Int.ofBytes tu32Bs), ?_⟩
  have hmA : (Eq (golBs.At (scrPtr + 616#64)) ⋆ (Eq (tu8Bs.At (scrPtr + 624#64)) ⋆
      (Eq (tu32Bs.At (scrPtr + 632#64)) ⋆ (Eq (cbs0.At (scrPtr + 520#64)) ⋆
        Eq (frame0.At (scrPtr + 536#64)) ⋆ Eq (fl0.At (scrPtr + 552#64)) ⋆
        Eq (pfx0.At (scrPtr + 568#64)) ⋆ Eq (gctx0.At (scrPtr + 584#64)) ⋆
        Eq (u32c0.At (scrPtr + 600#64)) ⋆ region (scrPtr + 618#64) 6 ⋆
        region (scrPtr + 625#64) 7 ⋆ region (scrPtr + 636#64) 52 ⋆ R)))) m := by
    framecalc using hm1
  have hmB : (cell (t := i16) (scrPtr + 616#64) (BitVec.ofInt 16 (Int.ofBytes golBs)) ⋆
      (cell (t := i8) (scrPtr + 624#64) (BitVec.ofInt 8 (Int.ofBytes tu8Bs)) ⋆
      (cell (t := i32) (scrPtr + 632#64) (BitVec.ofInt 32 (Int.ofBytes tu32Bs)) ⋆
      (Eq (cbs0.At (scrPtr + 520#64)) ⋆ Eq (frame0.At (scrPtr + 536#64)) ⋆
        Eq (fl0.At (scrPtr + 552#64)) ⋆ Eq (pfx0.At (scrPtr + 568#64)) ⋆
        Eq (gctx0.At (scrPtr + 584#64)) ⋆ Eq (u32c0.At (scrPtr + 600#64)) ⋆
        region (scrPtr + 618#64) 6 ⋆ region (scrPtr + 625#64) 7 ⋆
        region (scrPtr + 636#64) 52 ⋆ R)))) m :=
    sep_mono hgol (sep_mono_r (fun _ h => sep_mono htu8
      (sep_mono_r (fun _ h' => sep_mono htu32 h') h)) hmA)
  framecalc using hmB

private theorem merge_cbs_scr_688 (scrPtr : BitVec 64) (expected slack520 : List UInt8)
    (hsl : expected.length + slack520.length = 520)
    (cbs frame fl pfx gctx u32c : CBS) (gol : BitVec 16) (tu8 : BitVec 8) (tu32 : BitVec 32)
    (R : Mem 64 → Prop) {m : Mem 64}
    (hm : (Eq (expected.At scrPtr) ⋆ Eq (slack520.At (scrPtr + BitVec.ofNat 64 expected.length)) ⋆
      Eq (cbs.At (scrPtr + 520#64)) ⋆ Eq (frame.At (scrPtr + 536#64)) ⋆
      Eq (fl.At (scrPtr + 552#64)) ⋆ Eq (pfx.At (scrPtr + 568#64)) ⋆
      Eq (gctx.At (scrPtr + 584#64)) ⋆ Eq (u32c.At (scrPtr + 600#64)) ⋆
      cell (t := i16) (scrPtr + 616#64) gol ⋆ region (scrPtr + 618#64) 6 ⋆
      cell (t := i8) (scrPtr + 624#64) tu8 ⋆ region (scrPtr + 625#64) 7 ⋆
      cell (t := i32) (scrPtr + 632#64) tu32 ⋆ region (scrPtr + 636#64) 52 ⋆ R) m) :
    ∃ (outTail : List UInt8), outTail.length = 688 - expected.length ∧
      (Eq ((expected ++ outTail).At scrPtr) ⋆ R) m := by
  have hmReg : (region (scrPtr + 520#64) 16 ⋆ (region (scrPtr + 536#64) 16 ⋆
      (region (scrPtr + 552#64) 16 ⋆ (region (scrPtr + 568#64) 16 ⋆ (region (scrPtr + 584#64) 16 ⋆
      (region (scrPtr + 600#64) 16 ⋆ (region (scrPtr + 616#64) 2 ⋆ (region (scrPtr + 618#64) 6 ⋆
      (region (scrPtr + 624#64) 1 ⋆ (region (scrPtr + 625#64) 7 ⋆ (region (scrPtr + 632#64) 4 ⋆
      (region (scrPtr + 636#64) 52 ⋆ (Eq (expected.At scrPtr) ⋆
        Eq (slack520.At (scrPtr + BitVec.ofNat 64 expected.length)) ⋆ R))))))))))))) m := by
    framecalc
  have h520 : ∀ k1 k2 : Nat, scrPtr + BitVec.ofNat 64 (520 + k1 + k2) =
      scrPtr + BitVec.ofNat 64 (520 + k1) + BitVec.ofNat 64 k2 :=
    fun k1 k2 => (ptr_add_ofNat_assoc scrPtr (520 + k1) k2).symm
  have hmReg := mrg_reg_step 16 16 32 (h520 0 16) rfl (by decide) hmReg
  have hmReg := mrg_reg_step 32 16 48 (h520 0 32) rfl (by decide) hmReg
  have hmReg := mrg_reg_step 48 16 64 (h520 0 48) rfl (by decide) hmReg
  have hmReg := mrg_reg_step 64 16 80 (h520 0 64) rfl (by decide) hmReg
  have hmReg := mrg_reg_step 80 16 96 (h520 0 80) rfl (by decide) hmReg
  have hmReg := mrg_reg_step 96 2 98 (h520 0 96) rfl (by decide) hmReg
  have hmReg := mrg_reg_step 98 6 104 (h520 0 98) rfl (by decide) hmReg
  have hmReg := mrg_reg_step 104 1 105 (h520 0 104) rfl (by decide) hmReg
  have hmReg := mrg_reg_step 105 7 112 (h520 0 105) rfl (by decide) hmReg
  have hmReg := mrg_reg_step 112 4 116 (h520 0 112) rfl (by decide) hmReg
  have hmReg := mrg_reg_step 116 52 168 (h520 0 116) rfl (by decide) hmReg
  obtain ⟨tail168, htail168L, hm2⟩ := region_sep_elim hmReg
  refine ⟨slack520 ++ tail168, by simp [htail168L]; omega, ?_⟩
  have hp520 : scrPtr + 520#64 =
      scrPtr + BitVec.ofNat 64 expected.length + BitVec.ofNat 64 slack520.length := by
    rw [ptr_add_ofNat_assoc, hsl]
  rw [hp520] at hm2
  have hm3 : ((Eq (expected.At scrPtr) ⋆
    (Eq (slack520.At (scrPtr + BitVec.ofNat 64 expected.length)) ⋆
      Eq (tail168.At (scrPtr + BitVec.ofNat 64 expected.length +
        BitVec.ofNat 64 slack520.length)))) ⋆ R) m := by framecalc using hm2
  rwa [← eq_append_At (scrPtr + BitVec.ofNat 64 expected.length) slack520 tail168 (by omega),
    ← eq_append_At scrPtr expected (slack520 ++ tail168)
      (by simp [List.length_append, htail168L]; omega)] at hm3

/-! ## 4. Branchless Success & Cursor-Advancing Helpers for `cbs_cbb_roundtrip_entry` -/

private def IsWrite (buf' buf pfx : List UInt8) (pos : Nat) : Prop :=
  buf' = buf.take pos ++ pfx ++ buf.drop (pos + pfx.length)

private theorem cbbNode_false_intro (p next : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cbbRootHdr p next ⋆ R) m) :
    (cbbNode false p next (p + 16#64) 0#64 0#8 ⋆ R) m :=
  sep_pure_l.mpr ⟨rfl, h⟩

private theorem cbbNode_false_elim (p next : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cbbNode false p next (p + 16#64) 0#64 0#8 ⋆ R) m) :
    (cbbRootHdr p next ⋆ R) m :=
  (sep_pure_l.mp h).2

private abbrev cbbBufSt (buf len cap : BitVec 64) : cbb_buffer_st :=
  ⟨buf, len, cap, 0#32, 0#32⟩

private theorem cbbBufSt_error (buf len cap : BitVec 64) :
    (cbbBufSt buf len cap).error = 0#1 := by
  dsimp only [cbbBufSt, cbb_buffer_st.error]; decide

private theorem cbbBufSt_not_error (buf len cap : BitVec 64) :
    ¬ ((cbbBufSt buf len cap).error ≠ 0#1) := by
  simp [cbbBufSt_error]

private def cbbAddU16LPRootOkSpec : Spec [i64, i64] [i32] :=
  fun (cbbPtr, outPtr, ()) m Q _ =>
    ∃ (cbbBuf cbbLen cbbCap : BitVec 64) (bufBs : List UInt8) (R : Mem 64 → Prop),
      cbbPtr + 16#64 ≠ 0#64 ∧ bufBs.length = cbbCap.toNat ∧
      cbbLen.toNat + 2 ≤ cbbCap.toNat ∧
      (cbbRootHdr cbbPtr 0#64 ⋆
        Eq ((cbbBufSt cbbBuf cbbLen cbbCap).At (cbbPtr + 16#64)) ⋆ Eq (bufBs.At cbbBuf) ⋆
        region outPtr 48 ⋆ R) m ∧
      ∀ (bufBs' : List UInt8), bufBs'.length = cbbCap.toNat →
        IsWrite bufBs' bufBs [0, 0] cbbLen.toNat →
        ∀ m', (cbbRootHdr cbbPtr outPtr ⋆
          cbbChildSlot outPtr 0#64 (cbbPtr + 16#64) cbbLen 2#8 ⋆
          Eq ((cbbBufSt cbbBuf (cbbLen + 2#64) cbbCap).At (cbbPtr + 16#64)) ⋆
          Eq (bufBs'.At cbbBuf) ⋆ R) m' → Q (1#32, ()) m'

private theorem has_cbbAddU16LPRootOk {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_add_u16_length_prefixed" cbbAddU16LPRootOkSpec := by
  have hbase := h.has
    (e := ⟨"CBB_add_u16_length_prefixed", [i64, i64], [i32], cbbAddU16LenPrefixedSpec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbbPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbbBuf, cbbLen, cbbCap, bufBs, R, hne, hbufL, hok, hm, hQ⟩
  refine hbase _ m Q X ⟨false, cbbPtr + 16#64, 0#64, 0#8, [], R, ?_⟩
  rw [ite_eq_right hne]
  refine ⟨cbbBufSt cbbBuf cbbLen cbbCap, ?_⟩
  rw [ite_eq_right (cbbBufSt_not_error cbbBuf cbbLen cbbCap)]
  refine ⟨bufBs, hbufL, ?_, ?_⟩
  · have h1 := cbbNode_false_intro cbbPtr 0#64 (m := m) (by framecalc using hm)
    simp only [cbbChainNext, cbbChain, sep_emp]; framecalc using h1
  · simp only [cbbFlushChainPure, show (2#8 : BitVec 8).toNat = 2 from rfl,
      show (2#8 : BitVec 8).setWidth 64 = 2#64 from rfl]
    rw [ite_eq_left hok]; intro m' hm'
    have h1 := cbbNode_false_elim cbbPtr outPtr (m := m') (by framecalc using hm')
    simp only [cbbFlushedRegions] at h1
    have hrep2 : List.replicate 2 (0 : UInt8) = [0, 0] := rfl
    rw [hrep2] at h1
    exact hQ _ (hbufL ▸ length_splice_eq bufBs [0, 0] cbbLen.toNat (by simp; omega)) rfl m'
      (by framecalc using h1)

private def cbbAddU8LPChildOkSpec : Spec [i64, i64] [i32] :=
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
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbbPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨basePtr, offset, pendLen, cbbBuf, cbbLen, cbbCap, bufBs, R, hne, hbufL, hok, hm, hQ⟩
  refine hbase _ m Q X ⟨true, basePtr, offset, pendLen, [], R, ?_⟩
  rw [ite_eq_right hne]
  refine ⟨cbbBufSt cbbBuf cbbLen cbbCap, ?_⟩
  rw [ite_eq_right (cbbBufSt_not_error cbbBuf cbbLen cbbCap)]
  refine ⟨bufBs, hbufL, ?_, ?_⟩
  · simp only [cbbNode, ↓reduceIte, cbbChainNext, cbbChain, sep_emp]; framecalc using hm
  · simp only [cbbFlushChainPure, cbbNode, ↓reduceIte, cbbFlushedRegions, sep_emp,
      show (1#8 : BitVec 8).toNat = 1 from rfl, show (1#8 : BitVec 8).setWidth 64 = 1#64 from rfl,
      List.replicate_one]
    rw [ite_eq_left hok]; intro m' hm'
    exact hQ _ (hbufL ▸ length_splice_eq bufBs [0] cbbLen.toNat (by simp; omega)) rfl m'
      (by framecalc using hm')

private def cbbAddU8ChildOkSpec : Spec [i64, i8] [i32] :=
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
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X
    ⟨basePtr, offset, pendLen, cbbBuf, cbbLen, cbbCap, bufBs, R, hne, hbufL, hok, hm, hQ⟩
  refine hbase _ m Q X ⟨true, basePtr, offset, pendLen, [], R, ?_⟩
  rw [ite_eq_right hne]
  refine ⟨cbbBufSt cbbBuf cbbLen cbbCap, ?_⟩
  rw [ite_eq_right (cbbBufSt_not_error cbbBuf cbbLen cbbCap)]
  refine ⟨bufBs, hbufL, ?_, ?_⟩
  · simp only [cbbNode, ↓reduceIte, cbbChainNext, cbbChain, sep_emp]; framecalc using hm
  · simp only [cbbFlushChainPure, cbbNode, ↓reduceIte, cbbFlushedRegions, sep_emp]
    rw [ite_eq_left hok]; intro m' hm'
    exact hQ _ (hbufL ▸ length_splice_eq bufBs _ cbbLen.toNat (by simp; omega)) rfl m'
      (by framecalc using hm')

private def cbbAddU16ChildOkSpec : Spec [i64, i16] [i32] :=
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
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X
    ⟨basePtr, offset, pendLen, cbbBuf, cbbLen, cbbCap, bufBs, R, hne, hbufL, hok, hm, hQ⟩
  refine hbase _ m Q X ⟨true, basePtr, offset, pendLen, [], R, ?_⟩
  rw [ite_eq_right hne]
  refine ⟨cbbBufSt cbbBuf cbbLen cbbCap, ?_⟩
  rw [ite_eq_right (cbbBufSt_not_error cbbBuf cbbLen cbbCap)]
  refine ⟨bufBs, hbufL, ?_, ?_⟩
  · simp only [cbbNode, ↓reduceIte, cbbChainNext, cbbChain, sep_emp]; framecalc using hm
  · simp only [cbbFlushChainPure, cbbNode, ↓reduceIte, cbbFlushedRegions, sep_emp]
    rw [ite_eq_left hok]; intro m' hm'
    have hl2 : (encodeU16BE v.toNat).length = 2 := rfl
    exact hQ _ (hbufL ▸ length_splice_eq bufBs _ cbbLen.toNat (by rw [hl2]; omega))
      rfl m' (by rw [hl2]; framecalc using hm')

private def cbbAddBytesChildOkSpec : Spec [i64, i64, i64] [i32] :=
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
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbbPtr, dataPtr, len, ⟨⟩⟩ m Q X
    ⟨basePtr, offset, pendLen, cbbBuf, cbbLen, cbbCap, bufBs, dataBs, R,
      hne, hbufL, hdataL, hok, hm, hQ⟩
  refine hbase _ m Q X ⟨dataBs, hdataL, true, basePtr, offset, pendLen, [], R, ?_⟩
  rw [ite_eq_right hne]
  refine ⟨cbbBufSt cbbBuf cbbLen cbbCap, ?_⟩
  rw [ite_eq_right (cbbBufSt_not_error cbbBuf cbbLen cbbCap)]
  refine ⟨bufBs, hbufL, ?_, ?_⟩
  · simp only [cbbNode, ↓reduceIte, cbbChainNext, cbbChain, sep_emp]; framecalc using hm
  · simp only [cbbFlushChainPure, cbbNode, ↓reduceIte, cbbFlushedRegions, sep_emp]
    rw [ite_eq_left hok]; intro m' hm'
    have hm'' : (cbbChildSlot cbbPtr 0#64 basePtr offset pendLen ⋆
        Eq ((cbbBufSt cbbBuf (cbbLen + len) cbbCap).At basePtr) ⋆
        Eq ((bufBs.take cbbLen.toNat ++ dataBs ++
          bufBs.drop (cbbLen.toNat + dataBs.length)).At cbbBuf) ⋆
        Eq (dataBs.At dataPtr) ⋆ R) m' := by rw [hdataL]; framecalc using hm'
    exact hQ _ (hbufL ▸ length_splice_eq bufBs dataBs cbbLen.toNat (by omega)) rfl m' hm''

private theorem cbbFlushChainPure_u8_one {bufBs : List UInt8}
    {baseLen baseCap chPtr chOff : BitVec 64}
    (hc1 : chOff.toNat + 1 < 2 ^ 64 ∧ chOff.toNat + 1 ≤ baseLen.toNat ∧
      baseLen.toNat ≤ baseCap.toNat)
    (hc2 : baseLen.toNat - (chOff.toNat + 1) < 256) :
    cbbFlushChainPure bufBs baseLen baseCap [⟨chPtr, chOff, 1#8⟩] =
      some (bufBs.take chOff.toNat ++
        [UInt8.ofNat (baseLen.toNat - (chOff.toNat + 1))] ++
        bufBs.drop (chOff.toNat + 1)) := by
  simp only [cbbFlushChainPure, cbbFlushChildPure, show (1#8 : BitVec 8).toNat = 1 from rfl,
    Nat.pow_one]
  rw [ite_eq_left hc1, ite_eq_left hc2, encodeBE_1, Nat.mod_eq_of_lt hc2]

private theorem cbbFlushChainPure_u16_one {bufBs : List UInt8}
    {baseLen baseCap chPtr chOff : BitVec 64}
    (hc1 : chOff.toNat + 2 < 2 ^ 64 ∧ chOff.toNat + 2 ≤ baseLen.toNat ∧
      baseLen.toNat ≤ baseCap.toNat)
    (hc2 : baseLen.toNat - (chOff.toNat + 2) < 65536) :
    cbbFlushChainPure bufBs baseLen baseCap [⟨chPtr, chOff, 2#8⟩] =
      some (bufBs.take chOff.toNat ++
        encodeU16BE (baseLen.toNat - (chOff.toNat + 2)) ++
        bufBs.drop (chOff.toNat + 2)) := by
  simp only [cbbFlushChainPure, cbbFlushChildPure, show (2#8 : BitVec 8).toNat = 2 from rfl,
    show (256 : Nat) ^ 2 = 65536 by decide]
  rw [ite_eq_left hc1, ite_eq_left hc2, encodeBE_2]

private def cbbFlushU8ChildOkSpec : Spec [i64] [i32] :=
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
  refine hbase _ m Q X ⟨true, basePtr, offset, pendLen, [⟨chPtr, chOff, 1#8⟩], R, ?_⟩
  rw [ite_eq_right hne]
  refine ⟨cbbBufSt cbbBuf cbbLen cbbCap, ?_⟩
  rw [ite_eq_right (cbbBufSt_not_error cbbBuf cbbLen cbbCap)]
  refine ⟨bufBs, hbufL, ?_, ?_⟩
  · have hch : (cbbChain basePtr [⟨chPtr, chOff, 1#8⟩] ⋆
        (cbbChildSlot cbbPtr chPtr basePtr offset pendLen ⋆
          Eq ((cbbBufSt cbbBuf cbbLen cbbCap).At basePtr) ⋆ Eq (bufBs.At cbbBuf) ⋆ R)) m := by
      unfold cbbChain
      exact sep_pure_l.mpr ⟨hchNe, by
        simp only [cbbChainNext, cbbChain, sep_emp]; framecalc using hm⟩
    simp only [cbbNode, ↓reduceIte, cbbChainNext]; framecalc using hch
  · rw [cbbFlushChainPure_u8_one ⟨hc1, hc2, hc3⟩ hlt]
    intro m' hm'
    simp only [cbbNode, ↓reduceIte, cbbFlushedRegions, sep_emp] at hm'
    exact hQ _ (hbufL ▸ length_splice_eq bufBs _ chOff.toNat (by simp; omega)) rfl m'
      (by framecalc using hm')

private def cbbAddU24ChildFlushU8OkSpec : Spec [i64, i32] [i32] :=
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
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X
    ⟨chPtr, basePtr, offset, chOff, pendLen, cbbBuf, cbbLen, cbbCap, bufBs, R,
      hne, hchNe, hbufL, hc1, hc2, hc3, hlt, hv, hok, hm, hQ⟩
  refine hbase _ m Q X ⟨true, basePtr, offset, pendLen, [⟨chPtr, chOff, 1#8⟩], R, ?_⟩
  rw [ite_eq_right hne]
  refine ⟨cbbBufSt cbbBuf cbbLen cbbCap, ?_⟩
  rw [ite_eq_right (cbbBufSt_not_error cbbBuf cbbLen cbbCap)]
  refine ⟨bufBs, hbufL, ?_, ?_⟩
  · have hch : (cbbChain basePtr [⟨chPtr, chOff, 1#8⟩] ⋆
        (cbbChildSlot cbbPtr chPtr basePtr offset pendLen ⋆
          Eq ((cbbBufSt cbbBuf cbbLen cbbCap).At basePtr) ⋆ Eq (bufBs.At cbbBuf) ⋆ R)) m := by
      unfold cbbChain
      exact sep_pure_l.mpr ⟨hchNe, by
        simp only [cbbChainNext, cbbChain, sep_emp]; framecalc using hm⟩
    simp only [cbbNode, ↓reduceIte, cbbChainNext]; framecalc using hch
  · simp only [cbbFlushChainPure_u8_one ⟨hc1, hc2, hc3⟩ hlt]
    rw [ite_eq_left ⟨hv, hok⟩]; intro m' hm'
    simp only [cbbNode, ↓reduceIte, cbbFlushedRegions, sep_emp] at hm'
    have h1L : (bufBs.take chOff.toNat ++ [UInt8.ofNat (cbbLen.toNat - (chOff.toNat + 1))] ++
        bufBs.drop (chOff.toNat + 1)).length = cbbCap.toNat :=
      hbufL ▸ length_splice_eq bufBs _ chOff.toNat (by simp; omega)
    have hl3 : (encodeU24BE v.toNat).length = 3 := rfl
    have h2L : ((bufBs.take chOff.toNat ++ [UInt8.ofNat (cbbLen.toNat - (chOff.toNat + 1))] ++
        bufBs.drop (chOff.toNat + 1)).take cbbLen.toNat ++ encodeU24BE v.toNat ++
        (bufBs.take chOff.toNat ++ [UInt8.ofNat (cbbLen.toNat - (chOff.toNat + 1))] ++
        bufBs.drop (chOff.toNat + 1)).drop (cbbLen.toNat + 3)).length = cbbCap.toNat :=
      h1L ▸ length_splice_eq _ _ cbbLen.toNat (by rw [h1L, hl3]; omega)
    exact hQ _ _ h1L rfl h2L rfl m' (by framecalc using hm')

private def cbbFinishU16RootOkSpec : Spec [i64, i64, i64] [i32] :=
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
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbbPtr, outDataPtr, outLenPtr, ⟨⟩⟩ m Q X
    ⟨chPtr, chOff, d0, l0, cbbBuf, cbbLen, cbbCap, bufBs, R,
      hne16, hchNe, hdNe, hlNe, hbufL, hc1, hc2, hc3, hlt, hm, hQ⟩
  refine hbase _ m Q X ⟨false, chPtr, cbbPtr + 16#64, 0#64, 0#8, R, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨[⟨chPtr, chOff, 2#8⟩], cbbBufSt cbbBuf cbbLen cbbCap, bufBs, d0, l0,
    rfl, hne16, cbbBufSt_error cbbBuf cbbLen cbbCap, hbufL, ?_, ?_⟩
  · have hch : (cbbChain (cbbPtr + 16#64) [⟨chPtr, chOff, 2#8⟩] ⋆
        (cbbRootHdr cbbPtr chPtr ⋆
          Eq ((cbbBufSt cbbBuf cbbLen cbbCap).At (cbbPtr + 16#64)) ⋆ Eq (bufBs.At cbbBuf) ⋆
          cell64 outDataPtr d0 ⋆ cell64 outLenPtr l0 ⋆ R)) m := by
      unfold cbbChain
      exact sep_pure_l.mpr ⟨hchNe, by
        simp only [cbbChainNext, cbbChain, sep_emp]; framecalc using hm⟩
    simp only [cbbChainNext, ite_eq_right hdNe, ite_eq_right hlNe]; framecalc using hch
  · rw [cbbFlushChainPure_u16_one ⟨hc1, hc2, hc3⟩ hlt]
    simp only [ite_eq_right hdNe, ite_eq_right hlNe, cbbFlushedRegions, sep_emp]
    intro m' hm'
    have hl2 : (encodeU16BE (cbbLen.toNat - (chOff.toNat + 2))).length = 2 := rfl
    exact hQ _ (hbufL ▸ length_splice_eq bufBs _ chOff.toNat (by rw [hl2]; omega))
      rfl m' (by rw [hl2]; framecalc using hm')

private def cbsGetU8DropSpec : Spec [i64, i64] [i32] :=
  fun (cbsPtr, outPtr, ()) m Q _ =>
    ∃ (cbsData cbsLen : BitVec 64) (bs : List UInt8) (out0 : BitVec 8) (R : Mem 64 → Prop),
      bs.length = cbsLen.toNat ∧ 1 ≤ bs.length ∧
      (Eq (({ data := cbsData, len := cbsLen } : CBS).At cbsPtr) ⋆
        Eq (bs.At cbsData) ⋆ cell (t := i8) outPtr out0 ⋆ R) m ∧
      ∀ m', (Eq (({ data := cbsData + 1#64, len := cbsLen - 1#64 } : CBS).At cbsPtr) ⋆
        Eq ((bs.take 1).At cbsData) ⋆ Eq ((bs.drop 1).At (cbsData + 1#64)) ⋆
        cell (t := i8) outPtr (bs.getD 0 0).toBitVec ⋆ R) m' → Q (1#32, ()) m'

private theorem has_cbsGetU8Drop {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_get_u8" cbsGetU8DropSpec := by
  have hbase := h.has (e := ⟨"CBS_get_u8", [i64, i64], [i32], cbsGetU8Spec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbsData, cbsLen, bs, out0, R, hlen, h1, hm, hQ⟩
  refine hbase _ m Q X ⟨{ data := cbsData, len := cbsLen }, bs, out0, R, hlen, hm, ?_⟩
  simp only [h1, ↓reduceDIte]; intro m' hm'; apply hQ
  have hsplit : Eq (bs.At cbsData) =
      (Eq ((bs.take 1).At cbsData) ⋆ Eq ((bs.drop 1).At (cbsData + 1#64))) := by
    have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbsLen.isLt
    have ht1 : (bs.take 1).length = 1 := List.length_take_of_le h1
    conv => lhs; rw [← List.take_append_drop 1 bs]
    rw [eq_append_At cbsData _ _
      (by simp only [List.length_take_of_le h1, List.length_drop]; omega), ht1]
  have hgd : bs.getD 0 0 = bs[0]'(by omega) := getD_eq_getElem bs 0 0 (by omega)
  rw [hsplit] at hm'; rw [hgd]; framecalc using hm'

private def cbsGetU16AdvSpec : Spec [i64, i64] [i32] := fun (cbsPtr, outPtr, ()) m Q _ =>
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
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, h2, hm, hQ⟩
  refine hbase _ m Q X ⟨cbs, bs, out0, R, hlen, hm, ?_⟩
  simp only [h2, ↓reduceDIte]; intro m' hm'; apply hQ
  have hsplit : Eq (bs.At cbs.data) =
      (Eq ((bs.take 2).At cbs.data) ⋆ Eq ((bs.drop 2).At (cbs.data + 2#64))) := by
    have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
    have ht2 : (bs.take 2).length = 2 := List.length_take_of_le h2
    conv => lhs; rw [← List.take_append_drop 2 bs]
    rw [eq_append_At cbs.data _ _
      (by simp only [List.length_take_of_le h2, List.length_drop]; omega), ht2]
  have hg0 : bs.getD 0 0 = bs[0]'(by omega) := getD_eq_getElem bs 0 0 (by omega)
  have hg1 : bs.getD 1 0 = bs[1]'(by omega) := getD_eq_getElem bs 0 1 (by omega)
  dsimp only at hQ ⊢; rw [hsplit] at hm'; rw [hg0, hg1]; framecalc using hm'

private def cbsGetU24AdvSpec : Spec [i64, i64] [i32] := fun (cbsPtr, outPtr, ()) m Q _ =>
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
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, h3, hm, hQ⟩
  refine hbase _ m Q X ⟨cbs, bs, out0, R, hlen, hm, ?_⟩
  simp only [h3, ↓reduceDIte]; intro m' hm'; apply hQ
  have hsplit : Eq (bs.At cbs.data) =
      (Eq ((bs.take 3).At cbs.data) ⋆ Eq ((bs.drop 3).At (cbs.data + 3#64))) := by
    have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
    have ht3 : (bs.take 3).length = 3 := List.length_take_of_le h3
    conv => lhs; rw [← List.take_append_drop 3 bs]
    rw [eq_append_At cbs.data _ _
      (by simp only [List.length_take_of_le h3, List.length_drop]; omega), ht3]
  have hg0 : bs.getD 0 0 = bs[0]'(by omega) := getD_eq_getElem bs 0 0 (by omega)
  have hg1 : bs.getD 1 0 = bs[1]'(by omega) := getD_eq_getElem bs 0 1 (by omega)
  have hg2 : bs.getD 2 0 = bs[2]'(by omega) := getD_eq_getElem bs 0 2 (by omega)
  dsimp only at hQ ⊢; rw [hsplit] at hm'; rw [hg0, hg1, hg2]; framecalc using hm'

private def cbsGetU32OkSpec : Spec [i64, i64] [i32] := fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs : CBS) (bs : List UInt8) (out0 : BitVec 32) (R : Mem 64 → Prop),
    bs.length = cbs.len.toNat ∧ 4 ≤ bs.length ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ cell (t := i32) outPtr out0 ⋆ R) m ∧
    let v := decodeU32BE (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0) (bs.getD 3 0)
    ∀ m', (Eq (({ data := cbs.data + 4#64, len := cbs.len - 4#64 } : CBS).At cbsPtr) ⋆
      Eq (bs.At cbs.data) ⋆ cell (t := i32) outPtr (BitVec.ofNat 32 v) ⋆ R) m' → Q (1#32, ()) m'

private theorem has_cbsGetU32Ok {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_get_u32" cbsGetU32OkSpec := by
  have hbase := h.has (e := ⟨"CBS_get_u32", [i64, i64], [i32], cbsGetU32Spec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, h4, hm, hQ⟩
  refine hbase _ m Q X ⟨cbs, bs, out0, R, hlen, hm, ?_⟩
  simp only [h4, ↓reduceDIte]
  have hg0 : bs.getD 0 0 = bs[0]'(by omega) := getD_eq_getElem bs 0 0 (by omega)
  have hg1 : bs.getD 1 0 = bs[1]'(by omega) := getD_eq_getElem bs 0 1 (by omega)
  have hg2 : bs.getD 2 0 = bs[2]'(by omega) := getD_eq_getElem bs 0 2 (by omega)
  have hg3 : bs.getD 3 0 = bs[3]'(by omega) := getD_eq_getElem bs 0 3 (by omega)
  dsimp only at hQ ⊢; rw [← hg0, ← hg1, ← hg2, ← hg3]; exact hQ

private def cbsGetBytesAdvSpec : Spec [i64, i64, i64] [i32] :=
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
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbsPtr, outPtr, len, ⟨⟩⟩ m Q X ⟨cbs, out0, pfx, rest, R, hpfx, hlen, hm, hQ⟩
  refine hbase _ m Q X ⟨cbs, out0, pfx ++ rest, R, by simp [hlen], hm, ?_⟩
  rw [ite_eq_left (by simp; omega)]; intro m' hm'; apply hQ
  have hsplit : Eq ((pfx ++ rest).At cbs.data) =
      (Eq (pfx.At cbs.data) ⋆ Eq (rest.At (cbs.data + len))) := by
    rw [eq_append_At cbs.data pfx rest (by have := cbs.len.isLt; omega), hpfx, BitVec.ofNat_toNat]
    simp
  rw [hsplit] at hm'; framecalc using hm'

private def cbsGetU8LenPrefixedAdvSpec : Spec [i64, i64] [i32] :=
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
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, out0, sub, rest, R, hlt, hlen, hm, hQ⟩
  refine hbase _ m Q X ⟨cbs, out0, UInt8.ofNat sub.length :: (sub ++ rest), R,
    by simp only [List.length_cons, List.length_append]; omega, hm, ?_⟩
  have hsub : (UInt8.ofNat sub.length).toNat = sub.length := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  have hcond : 1 ≤ (UInt8.ofNat sub.length :: (sub ++ rest)).length ∧
      1 + ((UInt8.ofNat sub.length :: (sub ++ rest)).getD 0 0).toNat ≤
        (UInt8.ofNat sub.length :: (sub ++ rest)).length := by simp [List.getD, hsub]; omega
  rw [ite_eq_left hcond]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
  rw [hsub]; intro m' hm'; apply hQ
  have hsplit : Eq ((UInt8.ofNat sub.length :: (sub ++ rest)).At cbs.data) =
      (Eq ([UInt8.ofNat sub.length].At cbs.data) ⋆ Eq (sub.At (cbs.data + 1#64)) ⋆
        Eq (rest.At (cbs.data + BitVec.ofNat 64 (1 + sub.length)))) := by
    have hfit : 1 + sub.length + rest.length ≤ 2 ^ 64 := by have := cbs.len.isLt; omega
    rw [show UInt8.ofNat sub.length :: (sub ++ rest) = [UInt8.ofNat sub.length] ++ (sub ++ rest)
      from rfl,
      eq_append_At cbs.data _ (sub ++ rest) (by simp; omega), List.length_singleton,
      eq_append_At (cbs.data + 1#64) sub rest (by omega), ptr_add_ofNat_assoc]
    simp only [sep_assoc]
  rw [hsplit] at hm'; framecalc using hm'

private def cbsGetU16LenPrefixedAdvSpec : Spec [i64, i64] [i32] :=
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
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, out0, sub, rest, R, hlt, hlen, hm, hQ⟩
  let bs := encodeU16BE sub.length ++ sub ++ rest
  have hbsLen : bs.length = cbs.len.toNat := by simp [bs, encodeU16BE, List.length_append]; omega
  have hdec : decodeU16BE (bs.getD 0 0) (bs.getD 1 0) = sub.length := by
    simp only [bs, encodeU16BE, List.cons_append, List.nil_append, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, decodeU16BE,
      UInt8.toNat_ofNat', Nat.mod_mod]; omega
  refine hbase _ m Q X ⟨cbs, out0, bs, R, hbsLen, hm, ?_⟩
  have hcond : 2 ≤ bs.length ∧ 2 + decodeU16BE (bs.getD 0 0) (bs.getD 1 0) ≤ bs.length := by
    rw [hdec]; simp [bs, encodeU16BE]; omega
  rw [ite_eq_left hcond]; dsimp only; rw [hdec]; intro m' hm'; apply hQ
  have hsplit : Eq (bs.At cbs.data) = (Eq ((encodeU16BE sub.length).At cbs.data) ⋆
      Eq (sub.At (cbs.data + 2#64)) ⋆
        Eq (rest.At (cbs.data + BitVec.ofNat 64 (2 + sub.length)))) := by
    have hfit : 2 + sub.length + rest.length ≤ 2 ^ 64 := by have := cbs.len.isLt; omega
    have hlenE : (encodeU16BE sub.length).length = 2 := by simp [encodeU16BE]
    rw [show bs = encodeU16BE sub.length ++ (sub ++ rest) from by simp only [bs, List.append_assoc],
      eq_append_At cbs.data _ (sub ++ rest) (by rw [hlenE, List.length_append]; omega), hlenE,
      eq_append_At (cbs.data + 2#64) sub rest (by omega), ptr_add_ofNat_assoc]
    simp only [sep_assoc]
  rw [hsplit] at hm'; framecalc using hm'

private def cbsMemEqualEqSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbsPtr, dataPtr, len, ()) m Q _ =>
    ∃ (cbs : CBS) (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length = cbs.len.toNat ∧ bs.length = len.toNat ∧
      (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ Eq (bs.At dataPtr) ⋆ R) m ∧
      Q (1#32, ()) m

private theorem has_cbsMemEqualEq {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_mem_equal" cbsMemEqualEqSpec := by
  have hbase := h.has (e := ⟨"CBS_mem_equal", [i64, i64, i64], [i32], cbsMemEqualSpec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbsPtr, dataPtr, len, ⟨⟩⟩ m Q X ⟨cbs, bs, R, hlenC, hlenD, hm, hQ⟩
  refine hbase _ m Q X ⟨cbs, bs, bs, R, hlenC, hlenD, hm, ?_⟩
  simpa only [↓reduceIte] using hQ

/-! ## 5. Pure Wire-Shape & `expected.At` Reassembly Helpers -/

private theorem drop_pfx_app_drop (pfx buf : List UInt8) (k1 k2 : Nat)
    (hk : pfx.length = k1) (hle : k1 ≤ k2) :
    (pfx ++ buf.drop k1).drop k2 = buf.drop k2 := by
  rw [List.drop_append, List.drop_of_length_le (by omega : pfx.length ≤ k2),
    List.nil_append, hk, List.drop_drop, show k1 + (k2 - k1) = k2 by omega]

private theorem roundtrip_wire_shape (labelBs ctxBs buf0 : List UInt8)
    (_hbuf0 : buf0.length = 520) (hlab : labelBs.length ≤ 249) (hctx : ctxBs.length ≤ 255) :
    let hkdf := encodeHkdfLabel 32 labelBs ctxBs
    let expected := encodeU16BE (hkdf.length + 4) ++ hkdf ++ [0x01, 0x02, 0x03, 0x04]
    let L := labelBs.length
    let C := ctxBs.length
    let b0 := buf0.take 0 ++ [0, 0] ++ buf0.drop 2
    let b1 := b0.take 2 ++ encodeU16BE 32 ++ b0.drop 4
    let b2 := b1.take 4 ++ [0] ++ b1.drop 5
    let b3 := b2.take 5 ++ [0x74] ++ b2.drop 6
    let b4 := b3.take 6 ++ [0x6c] ++ b3.drop 7
    let b5 := b4.take 7 ++ [0x73] ++ b4.drop 8
    let b6 := b5.take 8 ++ [0x31] ++ b5.drop 9
    let b7 := b6.take 9 ++ [0x33] ++ b6.drop 10
    let b8 := b7.take 10 ++ [0x20] ++ b7.drop 11
    let b9 := b8.take 11 ++ labelBs ++ b8.drop (11 + L)
    let b10 := b9.take 4 ++ [UInt8.ofNat (6 + L)] ++ b9.drop 5
    let b11a := b10.take (11 + L) ++ [0] ++ b10.drop (12 + L)
    let b11b := b11a.take (12 + L) ++ ctxBs ++ b11a.drop (12 + L + C)
    let b11 := b11b.take (11 + L) ++ [UInt8.ofNat C] ++ b11b.drop (12 + L)
    let b12 := b11.take (12 + L + C) ++ encodeU24BE 0x010203 ++ b11.drop (12 + L + C + 3)
    let b13 := b12.take (15 + L + C) ++ [0x04] ++ b12.drop (15 + L + C + 1)
    let b14 := b13.take 0 ++ encodeU16BE (14 + L + C) ++ b13.drop 2
    b14 = expected ++ buf0.drop (16 + L + C) ∧
      expected.length = 16 + L + C ∧
      expected.length ≤ 520 ∧
      hkdf.length = 10 + L + C := by
  intro hkdf expected L C b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11a b11b b11 b12 b13 b14
  have hhkdfL : hkdf.length = 10 + L + C := by
    simp [hkdf, encodeHkdfLabel, encodeU16BE, asciiBytes, L, C]; omega
  have hexpL : expected.length = 16 + L + C := by simp [expected, hhkdfL, encodeU16BE]; omega
  have hexp520 : expected.length ≤ 520 := by omega
  have hb0 : b0 = [0, 0] ++ buf0.drop 2 := by simp [b0]
  have hb1 : b1 = [0, 0] ++ encodeU16BE 32 ++ buf0.drop 4 := by simp [b1, hb0, encodeU16BE]
  have hb2 : b2 = [0, 0] ++ encodeU16BE 32 ++ [0] ++ buf0.drop 5 := by simp [b2, hb1, encodeU16BE]
  have hb8 : b8 = [0, 0] ++ encodeU16BE 32 ++ [0] ++ asciiBytes "tls13 " ++ buf0.drop 11 := by
    have htls : asciiBytes "tls13 " = [0x74, 0x6c, 0x73, 0x31, 0x33, 0x20] := by decide
    rw [htls]; simp only [b8, b7, b6, b5, b4, b3, hb2, encodeU16BE, List.cons_append,
      List.nil_append, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_drop]
  have hb9len : ([0, 0] ++ encodeU16BE 32 ++ [0] ++ asciiBytes "tls13 ").length = 11 := by decide
  have hb9 : b9 = [0, 0] ++ encodeU16BE 32 ++ [0] ++ asciiBytes "tls13 " ++ labelBs ++
      buf0.drop (11 + L) := by
    let pfx9 := [0, 0] ++ encodeU16BE 32 ++ [0] ++ asciiBytes "tls13 "
    have hpfx9 : pfx9.length = 11 := hb9len
    have h1 : b8 = pfx9 ++ buf0.drop 11 := by simpa only [pfx9, List.append_assoc] using hb8
    dsimp only [b9]; rw [h1, List.take_left' hpfx9,
      drop_pfx_app_drop pfx9 buf0 11 (11 + L) hpfx9 (by omega)]
  have hb10 : b10 = [0, 0] ++ encodeU16BE 32 ++ [UInt8.ofNat (6 + L)] ++
      asciiBytes "tls13 " ++ labelBs ++ buf0.drop (11 + L) := by
    have hpre : ([0, 0] ++ encodeU16BE 32).length = 4 := by decide
    have h1 : b9 = ([0, 0] ++ encodeU16BE 32) ++ ([0] ++ (asciiBytes "tls13 " ++ labelBs ++
        buf0.drop (11 + L))) := by simpa only [List.append_assoc] using hb9
    dsimp only [b10]; rw [h1, List.take_left' hpre, show (5 : Nat) = 4 + 1 by decide,
      ← List.drop_drop, List.drop_left' hpre]
    simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
      List.append_assoc]
  let pfx11 := [0, 0] ++ encodeU16BE 32 ++ [UInt8.ofNat (6 + L)] ++
    asciiBytes "tls13 " ++ labelBs
  have hpfx11 : pfx11.length = 11 + L := by simp [pfx11, encodeU16BE, asciiBytes, L]; omega
  have hb11a : b11a = pfx11 ++ [0] ++ buf0.drop (12 + L) := by
    have h1 : b10 = pfx11 ++ buf0.drop (11 + L) := by
      simpa only [pfx11, List.append_assoc] using hb10
    dsimp only [b11a]; rw [h1, List.take_left' hpfx11,
      drop_pfx_app_drop pfx11 buf0 (11 + L) (12 + L) hpfx11 (by omega)]
  have hb11b : b11b = pfx11 ++ [0] ++ ctxBs ++ buf0.drop (12 + L + C) := by
    have hp12 : (pfx11 ++ [0]).length = 12 + L := by simp [hpfx11]; omega
    have h1 : b11a = (pfx11 ++ [0]) ++ buf0.drop (12 + L) := hb11a
    dsimp only [b11b]; rw [h1, List.take_left' hp12,
      drop_pfx_app_drop (pfx11 ++ [0]) buf0 (12 + L) (12 + L + C) hp12 (by omega)]
  have hb11 : b11 = pfx11 ++ [UInt8.ofNat C] ++ ctxBs ++ buf0.drop (12 + L + C) := by
    have h1 : b11b = pfx11 ++ ([0] ++ (ctxBs ++ buf0.drop (12 + L + C))) := by
      simpa only [List.append_assoc] using hb11b
    dsimp only [b11]; rw [h1, List.take_left' hpfx11,
      show 12 + L = (11 + L) + 1 by omega, ← List.drop_drop, List.drop_left' hpfx11]
    simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
      List.append_assoc]
  have hb12 : b12 = pfx11 ++ [UInt8.ofNat C] ++ ctxBs ++ [0x01, 0x02, 0x03] ++
      buf0.drop (15 + L + C) := by
    let pfx12 := pfx11 ++ [UInt8.ofNat C] ++ ctxBs
    have hpfx12 : pfx12.length = 12 + L + C := by simp [pfx12, hpfx11, C]; omega
    have h1 : b11 = pfx12 ++ buf0.drop (12 + L + C) := by
      simpa only [pfx12, List.append_assoc] using hb11
    dsimp only [b12]; rw [h1, List.take_left' hpfx12,
      drop_pfx_app_drop pfx12 buf0 (12 + L + C) (12 + L + C + 3) hpfx12 (by omega),
      show 12 + L + C + 3 = 15 + L + C by omega]
    have he24 : encodeU24BE 0x010203 = [0x01, 0x02, 0x03] := (by decide); rw [he24]
  have hb13 : b13 = [0, 0] ++ hkdf ++ [0x01, 0x02, 0x03, 0x04] ++ buf0.drop (16 + L + C) := by
    let pfx13 := pfx11 ++ [UInt8.ofNat C] ++ ctxBs ++ [0x01, 0x02, 0x03]
    have hpfx13 : pfx13.length = 15 + L + C := by simp [pfx13, hpfx11, C]; omega
    have h1 : b12 = pfx13 ++ buf0.drop (15 + L + C) := by
      simpa only [pfx13, List.append_assoc] using hb12
    dsimp only [b13]; rw [h1, List.take_left' hpfx13,
      drop_pfx_app_drop pfx13 buf0 (15 + L + C) (15 + L + C + 1) hpfx13 (by omega),
      show 15 + L + C + 1 = 16 + L + C by omega]
    simp only [pfx13, pfx11, hkdf, encodeHkdfLabel, List.append_assoc, List.cons_append,
      List.nil_append, L, C]
  have hb14 : b14 = expected ++ buf0.drop (16 + L + C) := by
    dsimp only [b14]; rw [hb13]; simp only [List.take_zero, List.nil_append, List.cons_append,
      List.drop_succ_cons, List.drop_zero, expected, show hkdf.length + 4 = 14 + L + C by omega,
      List.append_assoc]
  exact ⟨hb14, hexpL, hexp520, hhkdfL⟩

private theorem roundtrip_wire_of_isWrite (labelBs ctxBs buf0
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11a b11b b11 b12 b13 b14 : List UInt8)
    (hbuf0 : buf0.length = 520) (hlab : labelBs.length ≤ 249) (hctx : ctxBs.length ≤ 255)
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
  dsimp only [IsWrite] at *
  have hl2 : ∀ n, (encodeU16BE n).length = 2 := fun _ => rfl
  have hl3 : ∀ n, (encodeU24BE n).length = 3 := fun _ => rfl
  simp only [List.length_cons, List.length_nil, hl2, hl3, Nat.zero_add, Nat.add_assoc] at *
  have h12 : 11 + (labelBs.length + 1) = 12 + labelBs.length := by omega
  rw [h12] at hw11a hw11
  subst b14 b13 b12 b11 b11b b11a b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0
  simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc] using
    (roundtrip_wire_shape labelBs ctxBs buf0 hbuf0 hlab hctx).1

private theorem tls13_split_At (b : BitVec 64) :
    Eq ((asciiBytes "tls13 ").At b) =
      (Eq ([0x74].At b) ⋆ Eq ([0x6c].At (b + 1#64)) ⋆ Eq ([0x73].At (b + 1#64 + 1#64)) ⋆
        Eq ([0x31].At (b + 1#64 + 1#64 + 1#64)) ⋆
        Eq ([0x33].At (b + 1#64 + 1#64 + 1#64 + 1#64)) ⋆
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
    let hkdf := encodeHkdfLabel 32 labelBs ctxBs
    let body := hkdf ++ [0x01, 0x02, 0x03, 0x04]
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
  have hhkdfL : hkdf.length = 10 + labelBs.length + ctxBs.length := by
    simp [hkdf, encodeHkdfLabel, encodeU16BE, asciiBytes]; omega
  have hbodyL : body.length = 14 + labelBs.length + ctxBs.length := by
    simp only [body, List.length_append, List.length_cons, List.length_nil, hhkdfL]; omega
  have hp0 : scrPtr + 2#64 + 2#64 = scrPtr + BitVec.ofNat 64 4 := by bv_omega
  have hp1 : scrPtr + 2#64 + 2#64 + 1#64 = scrPtr + BitVec.ofNat 64 5 := by bv_omega
  have hp2 : lblBase = scrPtr + BitVec.ofNat 64 11 := by dsimp [lblBase]; bv_omega
  have hp3 : tailBase0 = scrPtr + BitVec.ofNat 64 (11 + labelBs.length) := by
    dsimp [tailBase0]; bv_omega
  have hp4 : tailBase0 + 1#64 = scrPtr + BitVec.ofNat 64 (12 + labelBs.length) := by
    dsimp [tailBase0]; bv_omega
  have hp5 : tailBase0 + BitVec.ofNat 64 (1 + ctxBs.length) =
      scrPtr + BitVec.ofNat 64 (12 + labelBs.length + ctxBs.length) := by
    dsimp [tailBase0]; bv_omega
  have hp6 : tailBase0 + BitVec.ofNat 64 (1 + ctxBs.length) + 3#64 =
      scrPtr + BitVec.ofNat 64 (15 + labelBs.length + ctxBs.length) := by
    dsimp [tailBase0]; bv_omega
  rw [hp6, hp5, hp4, hp3, hp2, hp1, hp0]; dsimp only [expected]
  rw [show hkdf.length + 4 = body.length from by omega]
  dsimp only [hkdf, encodeHkdfLabel]; simp only [List.append_assoc]
  have hl6 : (asciiBytes "tls13 ").length = 6 := by decide
  have hl2 : ∀ n, (encodeU16BE n).length = 2 := fun _ => rfl
  have hsz : ∀ (xs ys : List UInt8), xs.length ≤ 256 → ys.length ≤ 600 →
      xs.length + ys.length ≤ 2 ^ 64 := fun xs ys hx hy => by omega
  rw [eq_append_At scrPtr (encodeU16BE body.length) _ (hsz _ _ (by rw [hl2]; omega)
      (by simp only [List.length_append, List.length_cons, List.length_nil, hl2, hl6]; omega)),
    hl2, eq_append_At (scrPtr + 2#64) (encodeU16BE 32) _ (hsz _ _ (by rw [hl2]; omega)
      (by simp only [List.length_append, List.length_cons, List.length_nil, hl6]; omega)),
    hl2, ptr_add_ofNat_assoc,
    eq_append_At (scrPtr + BitVec.ofNat 64 4) [UInt8.ofNat (6 + labelBs.length)] _
      (hsz _ _ (by simp)
        (by simp only [List.length_append, List.length_cons, List.length_nil, hl6]; omega)),
    List.length_singleton, ptr_add_ofNat_assoc,
    eq_append_At (scrPtr + BitVec.ofNat 64 5) (asciiBytes "tls13 ") _
      (hsz _ _ (by rw [hl6]; omega) (by simp; omega)), hl6, ptr_add_ofNat_assoc,
    eq_append_At (scrPtr + BitVec.ofNat 64 11) labelBs _ (by simp; omega),
    ptr_add_ofNat_assoc, eq_append_At (scrPtr + BitVec.ofNat 64 (11 + labelBs.length))
      [UInt8.ofNat ctxBs.length] _ (by simp; omega), List.length_singleton,
    ptr_add_ofNat_assoc, show 11 + labelBs.length + 1 = 12 + labelBs.length by omega,
    eq_append_At (scrPtr + BitVec.ofNat 64 (12 + labelBs.length)) ctxBs _ (by simp; omega),
    ptr_add_ofNat_assoc,
    show ([0x01, 0x02, 0x03, 0x04] : List UInt8) = [0x01, 0x02, 0x03] ++ [0x04] from rfl,
    eq_append_At (scrPtr + BitVec.ofNat 64 (12 + labelBs.length + ctxBs.length))
      [0x01, 0x02, 0x03] [0x04] (by decide),
    show ([0x01, 0x02, 0x03] : List UInt8).length = 3 from rfl, ptr_add_ofNat_assoc,
    show 12 + labelBs.length + ctxBs.length + 3 = 15 + labelBs.length + ctxBs.length by omega]
  simp only [sep_assoc]

@[reducible] private def cbbGuard (fn : String) (as : List Ty) (args : Tup (Arg Val) as)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.call fn (bs := [i32]) args fun p =>
    Expr.let_ (op2 (.ne i32) (Arg.var p.fst) (Arg.imm 0)) fun p =>
    Expr.jnz (Arg.var p.fst) k (Expr.ret (Arg.imm 0, ()))

@[reducible] private def addU8Call (cbbPtr : Val i64) (imm : BitVec 32)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (op1 (.trunc 32 8) (Arg.imm imm)) fun p =>
    cbbGuard "CBB_add_u8" [i64, i8] (Arg.var cbbPtr, Arg.var p.fst, ()) k

@[reducible] private def cbsExpectByte (pfxCbs tmpU8 : Val i64) (imm : BitVec 32)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  cbbGuard "CBS_get_u8" [i64, i64] (Arg.var pfxCbs, Arg.var tmpU8, ()) <|
  Expr.load i8 (Arg.var tmpU8) fun ld =>
  Expr.let_ (op1 (.zext 8 32) (Arg.var ld)) fun p =>
  Expr.let_ (op2 (.ne i32) (Arg.var p.fst) (Arg.imm imm)) fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) k

private def roundtripCbbRest (scrPtr labelPtr labelLen ctxPtr ctxLen : Val i64)
    (k : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  let cbb := scrPtr + 520#64
  let fc := scrPtr + 568#64
  let lc := scrPtr + 616#64
  let fd := scrPtr + 664#64
  let fl := scrPtr + 672#64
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
      ∀ m', (Eq ((expected ++ slack520).At scrPtr) ⋆
        cbbRootHdr (scrPtr + 520#64) 0#64 ⋆
        Eq ((cbbBufSt 0#64 (BitVec.ofNat 64 expected.length) 520#64).At
          (scrPtr + 520#64 + 16#64)) ⋆
        region (scrPtr + 568#64) 48 ⋆ region (scrPtr + 616#64) 48 ⋆
        cell64 (scrPtr + 664#64) scrPtr ⋆
        cell64 (scrPtr + 672#64) (BitVec.ofNat 64 expected.length) ⋆
        Eq (labelBs.At labelPtr) ⋆ Eq (ctxBs.At ctxPtr) ⋆ padCbb) m' →
        wp Γ Q X (k (BitVec.ofNat 64 expected.length)) m') :
    wp Γ Q X (roundtripCbbRest scrPtr labelPtr labelLen ctxPtr ctxLen k) m := by
  have hbaseNe : scrPtr + 520#64 + 16#64 ≠ 0#64 := by bv_omega
  have hfcNe : scrPtr + 568#64 ≠ 0#64 := by bv_omega
  have hlcNe : scrPtr + 616#64 ≠ 0#64 := by bv_omega
  have hfdNe : scrPtr + 664#64 ≠ 0#64 := by bv_omega
  have hflNe : scrPtr + 672#64 ≠ 0#64 := by bv_omega
  simp only [roundtripCbbRest, cbbGuard, addU8Call]
  sym =>
    fsteps
    fcall (has_cbbInitFixed hSat) using hm
    fsteps; fcall (has_cbbAddU16LPRootOk hSat); ftactic => rename_i w0 hw0L hw0 _
    fsteps; fcall (has_cbbAddU16ChildOk hSat); ftactic => rename_i w1 hw1L hw1 _
    fsteps; fcall (has_cbbAddU8LPChildOk hSat); ftactic => rename_i w2 hw2L hw2 _
    fsteps; fcall (has_cbbAddU8ChildOk hSat); ftactic => rename_i w3 hw3L hw3 _
    fsteps; fcall (has_cbbAddU8ChildOk hSat); ftactic => rename_i w4 hw4L hw4 _
    fsteps; fcall (has_cbbAddU8ChildOk hSat); ftactic => rename_i w5 hw5L hw5 _
    fsteps; fcall (has_cbbAddU8ChildOk hSat); ftactic => rename_i w6 hw6L hw6 _
    fsteps; fcall (has_cbbAddU8ChildOk hSat); ftactic => rename_i w7 hw7L hw7 _
    fsteps; fcall (has_cbbAddU8ChildOk hSat); ftactic => rename_i w8 hw8L hw8 _
    fsteps; fcall (has_cbbAddBytesChildOk hSat); ftactic => rename_i w9 hw9L hw9 _
    fsteps; fcall (has_cbbFlushU8ChildOk hSat); ftactic => rename_i w10 hw10L hw10 _
    fsteps; fcall (has_cbbAddU8LPChildOk hSat); ftactic => rename_i w11a hw11aL hw11a _
    fsteps; fcall (has_cbbAddBytesChildOk hSat); ftactic => rename_i w11b hw11bL hw11b _
    fsteps; fcall (has_cbbAddU24ChildFlushU8Ok hSat)
    ftactic => rename_i w11c w12 hw11cL hw11c hw12L hw12 _
    fsteps; fcall (has_cbbAddU8ChildOk hSat); ftactic => rename_i w13 hw13L hw13 _
    fsteps; fcall (has_cbbFinishU16RootOk hSat); ftactic => rename_i w14 hw14L hw14 mFin
    fsteps
    tactic =>
      let hkdf := encodeHkdfLabel 32 labelBs ctxBs
      let expected := encodeU16BE (hkdf.length + 4) ++ hkdf ++ [0x01, 0x02, 0x03, 0x04]
      let slack520 := buf0.drop (16 + labelBs.length + ctxBs.length)
      have hhkdfL : hkdf.length = 10 + labelBs.length + ctxBs.length := by
        simp [hkdf, encodeHkdfLabel, encodeU16BE, asciiBytes]; omega
      have hexpL : expected.length = 16 + labelBs.length + ctxBs.length := by
        simp [expected, hhkdfL, encodeU16BE]; omega
      have h11 : (0#64 + 2#64 + 2#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 +
          1#64 : BitVec 64) = 11#64 := rfl
      have h4 : (0#64 + 2#64 + 2#64 : BitVec 64) = 4#64 := rfl
      have h11L : (11#64 + labelLen).toNat = 11 + labelBs.length := by bv_omega
      have h12L : (11#64 + labelLen + 1#64).toNat = 12 + labelBs.length := by bv_omega
      have h12LC : (11#64 + labelLen + 1#64 + ctxLen).toNat =
          12 + labelBs.length + ctxBs.length := by bv_omega
      have h15LC : (11#64 + labelLen + 1#64 + ctxLen + 3#64).toNat =
          15 + labelBs.length + ctxBs.length := by bv_omega
      have h16LC : (11#64 + labelLen + 1#64 + ctxLen + 3#64 + 1#64).toNat =
          16 + labelBs.length + ctxBs.length := by bv_omega
      have hw10' : IsWrite w10 w9 [UInt8.ofNat (6 + labelBs.length)] 4 := by
        rw [h11, h4, h11L] at hw10
        rwa [show (4#64 : BitVec 64).toNat = 4 from rfl,
          show 11 + labelBs.length - (4 + 1) = 6 + labelBs.length by omega] at hw10
      have hw11a' : IsWrite w11a w10 [0] (11 + labelBs.length) := by
        rw [h11, h11L] at hw11a; exact hw11a
      have hw11b' : IsWrite w11b w11a ctxBs (12 + labelBs.length) := by
        rw [h11, h12L] at hw11b; exact hw11b
      have hw11c' : IsWrite w11c w11b [UInt8.ofNat ctxBs.length] (11 + labelBs.length) := by
        rw [h11, h11L, h12LC] at hw11c
        rwa [show 12 + labelBs.length + ctxBs.length - (11 + labelBs.length + 1) =
          ctxBs.length by omega] at hw11c
      have hw12' : IsWrite w12 w11c (encodeU24BE 0x010203)
          (12 + labelBs.length + ctxBs.length) := by
        rw [h11, h12LC] at hw12; exact hw12
      have hw13' : IsWrite w13 w12 [0x04] (15 + labelBs.length + ctxBs.length) := by
        rw [h11, h15LC] at hw13; exact hw13
      have hw14' : IsWrite w14 w13 (encodeU16BE (14 + labelBs.length + ctxBs.length)) 0 := by
        rw [h11, h16LC] at hw14
        rwa [show (0#64 : BitVec 64).toNat = 0 from rfl,
          show 16 + labelBs.length + ctxBs.length - (0 + 2) =
            14 + labelBs.length + ctxBs.length by omega] at hw14
      have hwireEq : w14 = expected ++ slack520 :=
        roundtrip_wire_of_isWrite labelBs ctxBs buf0 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11a
          w11b w11c w12 w13 w14 hbuf0L hlab249 hctx255 hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9
          hw10' hw11a' hw11b' hw11c' hw12' hw13' hw14'
      have htotL : (0#64 + 2#64 + 2#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 +
          labelLen + 1#64 + ctxLen + 3#64 + 1#64) = BitVec.ofNat 64 expected.length := by
        apply BitVec.eq_of_toNat_eq
        rw [h11, h16LC, hexpL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      dsimp only at hk hm; rw [htotL]; rw [htotL, hwireEq] at hm
      exact hk mFin (by framecalc using hm)

private def roundtripCbsHdr (scrPtr labelPtr labelLen totalLen : Val i64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  let cbs := scrPtr + 520#64
  let frame := scrPtr + 536#64
  let fullLbl := scrPtr + 552#64
  let pfxCbs := scrPtr + 568#64
  let gotOutLen := scrPtr + 616#64
  let tmpU8 := scrPtr + 624#64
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
        (Eq ((encodeU16BE body.length).At scrPtr) ⋆
          Eq ((encodeU16BE 32).At (scrPtr + 2#64)) ⋆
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
  let hkdf := encodeHkdfLabel 32 labelBs ctxBs
  let body := hkdf ++ [0x01, 0x02, 0x03, 0x04]
  let ctxTail := UInt8.ofNat ctxBs.length :: (ctxBs ++ [0x01, 0x02, 0x03, 0x04])
  have h6 : (asciiBytes "tls13 ").length = 6 := by decide
  have htls : asciiBytes "tls13 " = [0x74, 0x6c, 0x73, 0x31, 0x33, 0x20] := by decide
  have hhkdfL : hkdf.length = 10 + labelBs.length + ctxBs.length := by
    simp [hkdf, encodeHkdfLabel, encodeU16BE, asciiBytes]; omega
  have hbodyL : body.length = 14 + labelBs.length + ctxBs.length := by
    simp only [body, List.length_append, List.length_cons, List.length_nil, hhkdfL]; omega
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
  have hzero : BitVec.ofNat 64 (16 + labelBs.length + ctxBs.length) -
      BitVec.ofNat 64 (2 + body.length) = 0#64 := by rw [hbodyL]; bv_omega
  have hlabLenEq : labelLen = BitVec.ofNat 64 labelBs.length :=
    BitVec.eq_of_toNat_eq (by simp [hlabL])
  have hflLen : BitVec.ofNat 64 ([0x74, 0x6c, 0x73, 0x31, 0x33, 0x20] ++ labelBs).length -
      6#64 = labelLen := by
    rw [List.length_append, hlabLenEq]
    have h6' : ([0x74, 0x6c, 0x73, 0x31, 0x33, 0x20] : List UInt8).length = 6 := rfl
    rw [h6']; apply BitVec.eq_of_toNat_eq; bv_omega
  have hctLen : BitVec.ofNat 64 body.length - 2#64 -
      BitVec.ofNat 64 (1 + (asciiBytes "tls13 " ++ labelBs).length) =
      BitVec.ofNat 64 ctxTail.length := by
    have hct : ctxTail.length = 5 + ctxBs.length := by
      simp [ctxTail, List.length_append, List.length_cons, List.length_nil]; omega
    rw [hbodyL, List.length_append, h6, hct]; apply BitVec.eq_of_toNat_eq; bv_omega
  subst htot
  dsimp only at hm hk
  simp only [roundtripCbsHdr, cbbGuard, cbsExpectByte]
  sym =>
    fsteps; fcall (has_cbsInit hSat) using hm
    fsteps; fcall (has_cbsGetU16LenPrefixedAdv hSat)
    ftactic => rw [hzero] at hm
    fsteps; fcall (has_cbsLen hSat); fsteps
    fcall (has_cbsGetU16Adv hSat); ftactic => rw [hdec32] at hm
    fsteps; ftactic => rw [hbodyDrop2] at hm
    fcall (has_cbsGetU8LenPrefixedAdv hSat); fsteps
    ftactic =>
      have htlsL : (asciiBytes "tls13 " ++ labelBs) =
          [0x74, 0x6c, 0x73, 0x31, 0x33, 0x20] ++ labelBs := by rw [htls]
      rw [htlsL] at hm
    fcall (has_cbsGetBytesAdv hSat)
    fsteps; fcall (has_cbsGetU8Drop hSat); fsteps; fcall (has_cbsGetU8Drop hSat)
    fsteps; fcall (has_cbsGetU8Drop hSat); fsteps; fcall (has_cbsGetU8Drop hSat)
    fsteps; fcall (has_cbsGetU8Drop hSat); fsteps; fcall (has_cbsGetU8Drop hSat)
    fsteps; ftactic => rw [hflLen] at hm
    fcall (has_cbsMemEqualEq hSat)
    fsteps
    tactic =>
      dsimp only at hm
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] at hm
      rw [show (([32] : List UInt8).getD 0 0).toBitVec = 32#8 from rfl,
        ← htls, hbodyTake2, hctLen, List.length_append, h6] at hm
      refine hk ⟨scrPtr + BitVec.ofNat 64 (2 + body.length), 0#64⟩
        ⟨scrPtr + 2#64 + 2#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64,
          6#64 - 1#64 - 1#64 - 1#64 - 1#64 - 1#64 - 1#64⟩ _ ?_
      rw [tls13_split_At (scrPtr + 2#64 + 2#64 + 1#64)]
      dsimp only [body, hkdf, ctxTail] at hm ⊢
      framecalc using hm

private def roundtripCbsTail (scrPtr ctxPtr ctxLen : Val i64) : Expr Val Cont [i64] :=
  let frame := scrPtr + 536#64
  let gotCtx := scrPtr + 584#64
  let u32Cbs := scrPtr + 600#64
  let tmpU8 := scrPtr + 624#64
  let tmpU32 := scrPtr + 632#64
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
  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) <|
  Expr.ret (Arg.imm 1, ())

private theorem roundtrip_cbs_tail_wp (Γ : Env) (hSat : Γ.Sat cbsCbbTable)
    (scrPtr ctxPtr ctxLen tailBase : Val i64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (ctxBs : List UInt8) (gctx0 u32c0 : CBS) (tu80 : BitVec 8) (tu320 : BitVec 32)
    (tailRest : Mem 64 → Prop) (hctxL : ctxBs.length = ctxLen.toNat)
    (hctx255 : ctxBs.length ≤ 255)
    (hm : let ctxTail := UInt8.ofNat ctxBs.length :: (ctxBs ++ [0x01, 0x02, 0x03, 0x04])
      (Eq (ctxTail.At tailBase) ⋆
        Eq (({ data := tailBase, len := BitVec.ofNat 64 ctxTail.length } : CBS).At
          (scrPtr + 536#64)) ⋆
        Eq (gctx0.At (scrPtr + 584#64)) ⋆ Eq (u32c0.At (scrPtr + 600#64)) ⋆
        cell (t := i8) (scrPtr + 624#64) tu80 ⋆ cell (t := i32) (scrPtr + 632#64) tu320 ⋆
        Eq (ctxBs.At ctxPtr) ⋆ tailRest) m)
    (hk : ∀ (frame1 gctx1 u32c1 : CBS) m',
      (Eq ([UInt8.ofNat ctxBs.length].At tailBase) ⋆
        Eq (ctxBs.At (tailBase + 1#64)) ⋆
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
  have hctxLenEq : ctxLen = BitVec.ofNat 64 ctxBs.length :=
    BitVec.eq_of_toNat_eq (by simp [hctxL])
  have hctxRem : BitVec.ofNat 64 ctxTail.length - BitVec.ofNat 64 (1 + ctxBs.length) =
      4#64 := by simp [ctxTail, List.length_append]; apply BitVec.eq_of_toNat_eq; bv_omega
  have hu32 : BitVec.ofNat 32 (decodeU32BE (([0x01, 0x02, 0x03, 0x04] : List UInt8).getD 0 0)
      (([0x01, 0x02, 0x03, 0x04] : List UInt8).getD 1 0)
      (([0x01, 0x02, 0x03, 0x04] : List UInt8).getD 2 0)
      (([0x01, 0x02, 0x03, 0x04] : List UInt8).getD 3 0)) = 0x01020304#32 := by decide
  have hu24 : BitVec.ofNat 32 (decodeU24BE (([0x01, 0x02, 0x03, 0x04] : List UInt8).getD 0 0)
      (([0x01, 0x02, 0x03, 0x04] : List UInt8).getD 1 0)
      (([0x01, 0x02, 0x03, 0x04] : List UInt8).getD 2 0)) = 0x010203#32 := by decide
  have h04 : ([0x01, 0x02, 0x03, 0x04] : List UInt8).drop 3 = [0x04] := rfl
  dsimp only at hm
  simp only [roundtripCbsTail, cbbGuard, cbsExpectByte]
  sym =>
    fsteps; fcall (has_cbsGetU8LenPrefixedAdv hSat) using hm
    fsteps; ftactic => rw [← hctxLenEq, hctxRem] at hm
    fcall (has_cbsMemEqualEq hSat)
    fsteps; fcall (has_cbsData hSat); fsteps; fcall (has_cbsLen hSat); fsteps
    fcall (has_cbsInit hSat)
    fsteps; fcall (has_cbsGetU32Ok hSat); ftactic => rw [hu32] at hm
    fsteps; fcall (has_cbsGetU24Adv hSat); ftactic => rw [hu24, h04] at hm
    fsteps; fcall (has_cbsGetU8Drop hSat); fsteps; fcall (has_cbsLen hSat); fsteps
    tactic =>
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] at hm
      exact hk _ _ _ _ (by framecalc using hm)

/-! ## 6. End-to-End `cbs_cbb_roundtrip_entry_wp` & 39-Function `ModuleOk` -/

public section

theorem cbs_cbb_roundtrip_entry_wp (Γ : Env) (hSat : Γ.Sat cbsCbbTable) :
    ∀ a m Q X, cbsRoundtripEntrySpec a m Q X →
      Func.wp Γ cbs_cbb_roundtrip_entry_body a m Q X := by
  rintro ⟨scrPtr, labelPtr, labelLen, ctxPtr, ctxLen, ⟨⟩⟩ m Q X
    ⟨scrBs, labelBs, ctxBs, R, hscrL, hscrNW, hlabL, hctxL, hm, hpost⟩
  unfold Func.wp cbs_cbb_roundtrip_entry_body
  by_cases hbounds : labelBs.length ≤ 249 ∧ ctxBs.length ≤ 255
  · rw [ite_eq_left hbounds] at hpost
    obtain ⟨hlab249, hctx255⟩ := hbounds
    have hnotGtL : ¬ (249#64 < labelLen) := by bv_omega
    have hnotGtC : ¬ (255#64 < ctxLen) := by bv_omega
    obtain ⟨buf0, d0, l0, hbuf0L, hmSplit⟩ := split_scr_cbb_688 scrPtr scrBs hscrL
      (Eq (labelBs.At labelPtr) ⋆ Eq (ctxBs.At ctxPtr) ⋆ R) (m := m) (by framecalc using hm)
    clear hm
    have hmCbb : (Eq (buf0.At scrPtr) ⋆ region (scrPtr + 520#64) 48 ⋆
        region (scrPtr + 568#64) 48 ⋆ region (scrPtr + 616#64) 48 ⋆
        cell64 (scrPtr + 664#64) d0 ⋆ cell64 (scrPtr + 672#64) l0 ⋆
        Eq (labelBs.At labelPtr) ⋆ Eq (ctxBs.At ctxPtr) ⋆
        (region (scrPtr + 680#64) 8 ⋆ R)) m := by framecalc using hmSplit
    clear hmSplit
    sym =>
      fsteps
      ftactic =>
        refine roundtrip_cbb_phase_wp Γ hSat scrPtr labelPtr labelLen ctxPtr ctxLen m Q X _
          buf0 labelBs ctxBs d0 l0 (region (scrPtr + 680#64) 8 ⋆ R) hbuf0L hscrNW hlabL hctxL
          hlab249 hctx255 hmCbb ?_
      ftactic => dsimp only; intro mFin hmFin
      fsteps
      tactic =>
        let hkdf := encodeHkdfLabel 32 labelBs ctxBs
        let body := hkdf ++ [0x01, 0x02, 0x03, 0x04]
        let expected := encodeU16BE (hkdf.length + 4) ++ hkdf ++ [0x01, 0x02, 0x03, 0x04]
        let slack520 := buf0.drop (16 + labelBs.length + ctxBs.length)
        have hhkdfL : hkdf.length = 10 + labelBs.length + ctxBs.length := by
          simp [hkdf, encodeHkdfLabel, encodeU16BE, asciiBytes]; omega
        have hbodyL : body.length = 14 + labelBs.length + ctxBs.length := by
          simp only [body, List.length_append, List.length_cons, List.length_nil, hhkdfL]; omega
        have hexpL : expected.length = 16 + labelBs.length + ctxBs.length := by
          simp [expected, hhkdfL, encodeU16BE]; omega
        have hslackL : slack520.length = 520 - expected.length := by
          dsimp [slack520]; rw [List.length_drop, hbuf0L, hexpL]
        obtain ⟨cbs0, frame0, fl0, pfx0, gctx0, u32c0, gol0, tu80, tu320, hmCbs⟩ :=
          repack_cbb_to_cbs_168 scrPtr _ _ _
            (Eq ((expected ++ slack520).At scrPtr) ⋆ Eq (labelBs.At labelPtr) ⋆
              Eq (ctxBs.At ctxPtr) ⋆ R) (m := mFin) (by framecalc using hmFin)
        rw [eq_append_At scrPtr expected slack520 (by rw [hslackL]; omega)] at hmCbs
        have hexpSplit : expected = encodeU16BE body.length ++ body ++ [] := by
          simp only [expected, body, List.append_assoc, List.append_nil,
            show hkdf.length + 4 = body.length by omega]
        rw [hexpSplit] at hmCbs
        obtain ⟨hdrRest, hhdrRestEq⟩ : ∃ hdrRest : Mem 64 → Prop, hdrRest =
            (Eq (slack520.At (scrPtr + BitVec.ofNat 64 expected.length)) ⋆
              Eq (gctx0.At (scrPtr + 584#64)) ⋆ Eq (u32c0.At (scrPtr + 600#64)) ⋆
              cell (t := i32) (scrPtr + 632#64) tu320 ⋆
              region (scrPtr + 618#64) 6 ⋆ region (scrPtr + 625#64) 7 ⋆
              region (scrPtr + 636#64) 52 ⋆ Eq (ctxBs.At ctxPtr) ⋆ R) := ⟨_, rfl⟩
        have hmHdr : (Eq ((encodeU16BE body.length ++ body ++ []).At scrPtr) ⋆
            Eq (cbs0.At (scrPtr + 520#64)) ⋆ Eq (frame0.At (scrPtr + 536#64)) ⋆
            Eq (fl0.At (scrPtr + 552#64)) ⋆ Eq (pfx0.At (scrPtr + 568#64)) ⋆
            cell (t := i16) (scrPtr + 616#64) gol0 ⋆ cell (t := i8) (scrPtr + 624#64) tu80 ⋆
            Eq (labelBs.At labelPtr) ⋆ hdrRest) mFin := by
          rw [hhdrRestEq]; framecalc using hmCbs
        clear hmFin hmCbs
        refine roundtrip_cbs_hdr_wp Γ hSat scrPtr labelPtr labelLen
          (BitVec.ofNat 64 expected.length) mFin Q X _ labelBs ctxBs cbs0 frame0 fl0 pfx0 gol0 tu80
          hdrRest hlabL hlab249 hctx255 (by rw [hexpL]) hmHdr ?_
        dsimp only
        intro cbs1 pfx1 mHdr hmHdr'
        let tailBase := scrPtr + 2#64 + 2#64 + BitVec.ofNat 64 (1 + (6 + labelBs.length))
        obtain ⟨tailRest, htailRestEq⟩ : ∃ tailRest : Mem 64 → Prop, tailRest =
            (Eq ((encodeU16BE body.length).At scrPtr) ⋆
              Eq ((encodeU16BE 32).At (scrPtr + 2#64)) ⋆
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
          rw [hhdrRestEq] at hmHdr'; rw [htailRestEq]; framecalc using hmHdr'
        clear hmHdr'
        refine roundtrip_cbs_tail_wp Γ hSat scrPtr ctxPtr ctxLen tailBase mHdr Q X ctxBs gctx0
          u32c0 0x20#8 tu320 tailRest hctxL hctx255 hmTail ?_
        intro frame1 gctx1 u32c1 mEnd hmEnd
        have hExp := expected_split_At scrPtr labelBs ctxBs hlab249 hctx255
        dsimp only at hExp
        have hmExp : (Eq (expected.At scrPtr) ⋆
            Eq (slack520.At (scrPtr + BitVec.ofNat 64 expected.length)) ⋆
            Eq (cbs1.At (scrPtr + 520#64)) ⋆ Eq (frame1.At (scrPtr + 536#64)) ⋆
            Eq (({ data := scrPtr + 2#64 + 2#64 + 1#64 + 6#64, len := labelLen } : CBS).At
              (scrPtr + 552#64)) ⋆
            Eq (pfx1.At (scrPtr + 568#64)) ⋆ Eq (gctx1.At (scrPtr + 584#64)) ⋆
            Eq (u32c1.At (scrPtr + 600#64)) ⋆
            cell (t := i16) (scrPtr + 616#64) 32#16 ⋆ region (scrPtr + 618#64) 6 ⋆
            cell (t := i8) (scrPtr + 624#64) 0x04#8 ⋆ region (scrPtr + 625#64) 7 ⋆
            cell (t := i32) (scrPtr + 632#64) 0x010203#32 ⋆ region (scrPtr + 636#64) 52 ⋆
            (Eq (labelBs.At labelPtr) ⋆ Eq (ctxBs.At ctxPtr) ⋆ R)) mEnd := by
          rw [htailRestEq] at hmEnd; rw [hExp]; framecalc using hmEnd
        obtain ⟨outTail, houtTailL, hmFinal⟩ := merge_cbs_scr_688 scrPtr expected slack520
          (by omega) cbs1 frame1 _ pfx1 gctx1 u32c1 32#16 0x04#8 0x010203#32
          (Eq (labelBs.At labelPtr) ⋆ Eq (ctxBs.At ctxPtr) ⋆ R) hmExp
        exact hpost outTail mEnd houtTailL (by framecalc using hmFinal)
  · rw [ite_eq_right hbounds] at hpost
    have hbv : 249#64 < labelLen ∨ 255#64 < ctxLen := by bv_omega
    rcases hbv with h1 | h2
    · sym => fsteps
    · by_cases h1 : 249#64 < labelLen
      · sym => fsteps
      · sym => fsteps

theorem cbsCbbMod_acyclic : cbsCbb_module.checkAcyclic = true := by t_kernel_rfl

theorem cbsCbbMod_ok : ModuleOk cbsCbbEnv cbsCbb_module :=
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

end

end LeanQbe.T.Examples.Crypto.CbsCbb
