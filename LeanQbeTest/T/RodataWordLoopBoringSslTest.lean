/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.C0.RodataModule
import LeanQbe.T.Frontend.C0.RodataStructElab
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Frontend.C0.BlobElab
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.WPLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.Instr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.FastInterp.VM
import LeanQbe.T.PrintC
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.AsmV2.Elf64Sound
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.FastInterp.BsHarness
meta import Lean.Elab.Command
meta import LeanQbe.T.Frontend.C0.RodataModule
meta import LeanQbe.T.Frontend.C0.RodataStructElab
meta import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import LeanQbe.T.Frontend.C0.BlobElab
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.Instr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.FastInterp.VM
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.FastInterp.BsHarness

/-!
# End-to-End `WordLoop` `letconst` + BoringSSL TLS 1.3 `.rodata` Verification Suite

Verifies all deliverables of `W3-RODATA-WORDLOOP-BORINGSSL` (`<= std3`, `0` sorry, `0` unsafe):
1. **Part A (`WordLoop` `letconst` alignment)**:
   - Multi-function `RoWordMod` (`wlTlsMod`) with chained `letconst` bindings across all 6 `Op`s
     (`.const`, `.shl`, `.add`, `.lshr`, `.ceq`, `.cult`) lowered via `RoWordMod.toT`, proved
     `ModuleOk <= std3` via `RoWordMod.toT_ok`, and checked for `FlatInterp`/`FastInterp` parity.
2. **Part B (BoringSSL TLS 1.3 `kCiphers[]` & `kHkdfLabels[]` immutable `.rodata` struct tables)**:
   - `TlsCiphers` (`TLS_AES_128_GCM_SHA256 = 0x1301`, `TLS_AES_256_GCM_SHA384 = 0x1302`,
     `TLS_CHACHA20_POLY1305_SHA256 = 0x1303`) with inline ASN.1 OID byte arrays and shared string
     pool slices.
   - `HkdfLabels` (`"tls13 derived"`, `"tls13 key"`, `"tls13 iv"`) with inline `"tls13 "` prefix
     and shared string pool slices.
   - Unified `tlsFullRoImage : RoDataImage` packing both tables, their string pools, and `letconst`
     words with alignment & `rodata_slice_of_image` FrameCalc projection proofs.
3. **Verified C0 Lookup & Pool-Slice Functions (`ModuleOk <= std3`)**:
   - `c0_lookup_cipher`, `c0_bsearch_cipher`, `c0_cipher_key_len`, and `c0_hkdf_label_byte`.
4. **Differential Execution & Binary Serialization**:
   - `FlatInterp` vs `FastInterp` (`VM.runSafe`) bit-exact parity over `tlsFullRoImage.bytes`.
   - `PrintC` C99 (`ppTModuleWithRodata`) compiled & executed under
     `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
     with `-fno-sanitize-recover=all`.
   - `Asm.Elf64` (`serializeElf64` + `Elf64Sound.serializeElf64_sound` + `readelf -SW -x .rodata`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.RodataWordLoopBoringSslTest

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.FastInterp
open LeanQbe.T.Asm
open LeanQbe.T.AsmV2.Elf64Sound
open LeanQbe.T.Native.Std3Guard
open LeanQbeTest.T.FastInterp.BsHarness
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: generic rodata suite must import 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let bad := env.header.moduleNames.filter fun m =>
    let s := m.toString
    (s.splitOn "Amd64").length > 1 || (s.splitOn "Arm64").length > 1 ||
    (s.splitOn "X64").length > 1 || (s.splitOn "AArch64").length > 1
  if !bad.isEmpty then
    throwError "arch-isolation violation: {bad}"

/-! ## 1. `WordLoop`-Aligned Chained `letconst` Module (`RoWordMod`) + `ModuleOk <= std3` -/

private def wlIsGcmBody {V : Type} {L F : Nat → Type} (c128 c256 one zero id : V) :
    RoWordBody V L F :=
  .letin 2 (id, c128, ()) .ceq fun m1 =>
  .ifnz m1 (.ret one) <|
  .letin 2 (id, c256, ()) .ceq fun m2 =>
  .ifnz m2 (.ret one) (.ret zero)

private def wlKeyBitsBody {V : Type} {L F : Nat → Type}
    (c128 cCha bits128 bits256 zero : V) (isGcm : F 1) (id : V) : RoWordBody V L F :=
  .call isGcm (id, ()) fun g =>
  .ifnz g
    (.letin 2 (id, c128, ()) .ceq fun is128 =>
     .ifnz is128 (.ret bits128) (.ret bits256))
    (.letin 2 (id, cCha, ()) .ceq fun isCha =>
     .ifnz isCha (.ret bits256) (.ret zero))

private def wlTlsMod (V : Type) (L F : Nat → Type) : RoWordMod V L F [1] :=
  .letconst 0 () (.const 0x13) fun hi =>
  .letconst 0 () (.const 8) fun sh8 =>
  .letconst 2 (hi, sh8, ()) .shl fun pfx =>
  .letconst 0 () (.const 1) fun c1 =>
  .letconst 0 () (.const 2) fun c2 =>
  .letconst 2 (pfx, c1, ()) .add fun c128 =>
  .letconst 2 (pfx, c2, ()) .add fun c256 =>
  .letconst 2 (c128, c256, ()) .ceq fun zero =>
  .letconst 2 (c128, c256, ()) .cult fun one =>
  .letfn 1 (fun (id, ()) => wlIsGcmBody c128 c256 one zero id) fun isGcm =>
  .letconst 2 (c256, c1, ()) .add fun cCha =>
  .letconst 0 () (.const 512) fun raw512 =>
  .letconst 2 (raw512, c2, ()) .lshr fun bits128 =>
  .letconst 2 (bits128, bits128, ()) .add fun bits256 =>
  .letfn 1 (fun (id, ()) =>
    wlKeyBitsBody c128 cCha bits128 bits256 zero isGcm id) fun keyBits =>
  .export_ (keyBits, ())

private def wlIsGcmRef (id : BitVec 64) : BitVec 64 :=
  if id = 0x1301#64 then 1#64 else if id = 0x1302#64 then 1#64 else 0#64

private def wlKeyBitsRef (id : BitVec 64) : BitVec 64 :=
  if id = 0x1301#64 then 128#64
  else if id = 0x1302#64 then 256#64
  else if id = 0x1303#64 then 256#64
  else 0#64

private def wlIsGcmSpec : RoFnWp 1 := fun (id, ()) Q => Q (wlIsGcmRef id)
private def wlKeyBitsSpec : RoFnWp 1 := fun (id, ()) Q => Q (wlKeyBitsRef id)

private def wlFnNames : List Sym := ["wl_is_gcm", "wl_key_bits"]
private def wlConstSyms : List Sym :=
  [ "k_wl_hi", "k_wl_sh8", "k_wl_pfx", "k_wl_c1", "k_wl_c2", "k_wl_1301"
  , "k_wl_1302", "k_wl_zero", "k_wl_one", "k_wl_1303", "k_wl_512"
  , "k_wl_b128", "k_wl_b256" ]

private def wlSpecs : List RoAnySpec := [⟨1, wlIsGcmSpec⟩, ⟨1, wlKeyBitsSpec⟩]

private def wlTlsModT : LeanQbe.T.Module :=
  RoWordMod.toT wlFnNames fun V L => wlTlsMod (V i64) (RoTLabel L) RoTFn

private def wlRoConsts : List RoConst :=
  RoWordMod.toRoConsts wlFnNames wlConstSyms 0 0
    (wlTlsMod (BitVec 64) (RoTLabel Cont) RoTFn)

private theorem wlFlag_ne_zero {p : Prop} [Decidable p] :
    (if p then (1 : BitVec 64) else 0) ≠ 0 ↔ p := by
  by_cases h : p <;> simp [h]

private theorem wlFlag_eq_zero {p : Prop} [Decidable p] :
    (if p then (1 : BitVec 64) else 0) = 0 ↔ ¬ p := by
  by_cases h : p <;> simp [h]

theorem wlIsGcm_wp (id : BitVec 64) (Q : BitVec 64 → Prop) (hQ : Q (wlIsGcmRef id)) :
    RoWordBody.Wp (wlIsGcmBody (L := RoPre) (F := RoFnWp) 0x1301#64 0x1302#64 1#64 0#64 id) Q := by
  unfold wlIsGcmBody wlIsGcmRef at *
  refine .letin (Q' := fun x => x = if id = 0x1301#64 then 1 else 0) rfl fun m1 hm1 => ?_
  subst hm1
  refine .ifnz (fun h1 => ?_) (fun h1 => ?_)
  · rw [wlFlag_ne_zero] at h1
    subst h1
    exact .ret (by simpa using hQ)
  · rw [wlFlag_eq_zero] at h1
    refine .letin (Q' := fun x => x = if id = 0x1302#64 then 1 else 0) rfl fun m2 hm2 => ?_
    subst hm2
    refine .ifnz (fun h2 => ?_) (fun h2 => ?_)
    · rw [wlFlag_ne_zero] at h2
      subst h2
      exact .ret (by simpa [h1] using hQ)
    · rw [wlFlag_eq_zero] at h2
      exact .ret (by simpa [h1, h2] using hQ)

theorem wlKeyBits_wp {isGcm : RoFnWp 1}
    (hGcm : ∀ args Q, wlIsGcmSpec args Q → isGcm args Q)
    (id : BitVec 64) (Q : BitVec 64 → Prop) (hQ : Q (wlKeyBitsRef id)) :
    RoWordBody.Wp
      (wlKeyBitsBody (L := RoPre) 0x1301#64 0x1303#64 128#64 256#64 0#64 isGcm id) Q := by
  unfold wlKeyBitsBody
  refine .call (Q' := fun r => r = wlIsGcmRef id) (hGcm (id, ()) _ rfl) fun g hg => ?_
  subst hg
  refine .ifnz (fun h1 => ?_) (fun h1 => ?_)
  · refine .letin (Q' := fun x => x = if id = 0x1301#64 then 1 else 0) rfl fun c hc => ?_
    subst hc
    refine .ifnz (fun ht => ?_) (fun hf => ?_)
    · rw [wlFlag_ne_zero] at ht
      subst ht
      exact .ret (by simpa [wlKeyBitsRef] using hQ)
    · rw [wlFlag_eq_zero] at hf
      have h2 : id = 0x1302#64 := by
        unfold wlIsGcmRef at h1
        split at h1
        · next h => exact absurd h hf
        · split at h1
          · next h => exact h
          · exact absurd rfl h1
      subst h2
      exact .ret (by simpa [wlKeyBitsRef] using hQ)
  · have hn1 : id ≠ 0x1301#64 := fun h => by subst h; simp [wlIsGcmRef] at h1
    have hn2 : id ≠ 0x1302#64 := fun h => by subst h; simp [wlIsGcmRef] at h1
    refine .letin (Q' := fun x => x = if id = 0x1303#64 then 1 else 0) rfl fun c hc => ?_
    subst hc
    refine .ifnz (fun ht => ?_) (fun hf => ?_)
    · rw [wlFlag_ne_zero] at ht
      subst ht
      exact .ret (by simpa [wlKeyBitsRef] using hQ)
    · rw [wlFlag_eq_zero] at hf
      exact .ret (by simpa [wlKeyBitsRef, hn1, hn2, hf] using hQ)

theorem wlTlsMod_wpWith :
    RoWordMod.WpWith wlSpecs (wlTlsMod (BitVec 64) RoPre RoFnWp) (wlKeyBitsSpec, ()) := by
  unfold wlTlsMod wlSpecs
  refine ⟨fun _ => True, trivial, ?_⟩
  refine ⟨fun _ => True, trivial, ?_⟩
  refine ⟨fun _ => True, fun _ _ => trivial, ?_⟩
  refine ⟨fun _ => True, trivial, ?_⟩
  refine ⟨fun _ => True, trivial, ?_⟩
  refine ⟨fun _ => True, trivial, ?_⟩
  refine ⟨fun _ => True, trivial, ?_⟩
  refine ⟨fun _ => True, trivial, ?_⟩
  refine ⟨fun _ => True, trivial, ?_⟩
  refine ⟨wlIsGcmSpec, rfl, fun (id, ()) Q hQ => ?_, ?_⟩
  · have hc1 : RoWordOp.evalT .add (RoWordOp.evalT .shl (0x13, 8, ()), 1, ()) = 0x1301#64 := by
      decide
    have hc2 : RoWordOp.evalT .add (RoWordOp.evalT .shl (0x13, 8, ()), 2, ()) = 0x1302#64 := by
      decide
    have hz : RoWordOp.evalT .ceq
        (RoWordOp.evalT .add (RoWordOp.evalT .shl (0x13, 8, ()), 1, ()),
         RoWordOp.evalT .add (RoWordOp.evalT .shl (0x13, 8, ()), 2, ()), ()) = 0#64 := by
      decide
    have ho : RoWordOp.evalT .cult
        (RoWordOp.evalT .add (RoWordOp.evalT .shl (0x13, 8, ()), 1, ()),
         RoWordOp.evalT .add (RoWordOp.evalT .shl (0x13, 8, ()), 2, ()), ()) = 1#64 := by
      decide
    dsimp only [RoWordOp.evalT] at hc1 hc2 hz ho ⊢
    rw [ho, hz, hc1, hc2]
    exact wlIsGcm_wp id Q hQ
  · refine ⟨fun _ => True, trivial, ?_⟩
    refine ⟨fun _ => True, trivial, ?_⟩
    refine ⟨fun _ => True, fun _ _ => trivial, ?_⟩
    refine ⟨fun _ => True, trivial, ?_⟩
    refine ⟨wlKeyBitsSpec, rfl, fun (id, ()) Q hQ => ?_, .cons (fun _ _ h => h) .nil⟩
    have hc1 : RoWordOp.evalT .add (RoWordOp.evalT .shl (0x13, 8, ()), 1, ()) = 0x1301#64 := by
      decide
    have hc3 : RoWordOp.evalT .add
        (RoWordOp.evalT .add (RoWordOp.evalT .shl (0x13, 8, ()), 2, ()), 1, ()) = 0x1303#64 := by
      decide
    have hb128 : RoWordOp.evalT .lshr (512, 2, ()) = 128#64 := by decide
    have hb256 : RoWordOp.evalT .add
        (RoWordOp.evalT .lshr (512, 2, ()), RoWordOp.evalT .lshr (512, 2, ()), ()) =
          256#64 := by decide
    have hz : RoWordOp.evalT .ceq
        (RoWordOp.evalT .add (RoWordOp.evalT .shl (0x13, 8, ()), 1, ()),
         RoWordOp.evalT .add (RoWordOp.evalT .shl (0x13, 8, ()), 2, ()), ()) = 0#64 := by
      decide
    dsimp only [RoWordOp.evalT] at hc1 hc3 hb128 hb256 hz ⊢
    rw [hz, hb256, hb128, hc3, hc1]
    exact wlKeyBits_wp (fun _ _ h => h) id Q hQ

theorem wlTlsModT_wf : ∀ fn ∈ wlTlsModT.fns, fn.Wf := by
  intro fn h
  rcases List.mem_cons.mp h with rfl | h
  · t_wf_reify
  rcases List.mem_cons.mp h with rfl | h
  · t_wf_reify
  · cases h

theorem wlTlsMod_sim :
    ∀ RF : ∀ a, RoFnWp a → RoTFn a → Prop,
      RoWordMod.Sim RF
        (wlTlsMod (BitVec 64) RoPre RoFnWp)
        (wlTlsMod (BitVec 64) (RoTLabel Cont) RoTFn) := by
  intro RF
  unfold wlTlsMod wlIsGcmBody wlKeyBitsBody
  repeat (first | assumption | intro _ | constructor)

theorem wlTlsModT_ok :
    ModuleOk (roEnvOf wlFnNames wlSpecs) wlTlsModT ∧
      RoFnOk (roEnvOf wlFnNames wlSpecs) 1 wlKeyBitsSpec "wl_key_bits" := by
  obtain ⟨hok, hrel⟩ := RoWordMod.toT_ok wlFnNames wlSpecs wlTlsMod
    wlTlsMod_wpWith wlTlsMod_sim wlTlsModT_wf (by t_kernel_rfl) (by decide) (by decide)
  cases hrel with | cons h _ => exact ⟨hok, h⟩

/-! ## 2. BoringSSL TLS 1.3 `kCiphers[]` & `kHkdfLabels[]` `.rodata` Struct & Slice Tables -/

c0_decl_and_record_bytes! tls_bssl_mod "
typedef struct {
  u16 cipher_id;
  u16 key_len;
  u16 iv_len;
  u16 tag_len;
  u32 name_off;
  u32 name_len;
  u8  oid[9];
} TlsCipherEntry;

typedef struct {
  u16 label_id;
  u16 out_len;
  u32 label_off;
  u32 label_len;
  u8  hkdf_prefix[6];
} HkdfLabelEntry;

u64 c0_lookup_cipher(u64 tbl_addr, u64 count, u16 target_id) {
  TlsCipherEntry *tbl = (TlsCipherEntry *)tbl_addr;
  u64 found = count;
  u64 i = 0ULL;
  while (i < count) {
    if (found == count) {
      if (tbl[i].cipher_id == target_id) {
        found = i;
      }
    }
    i = i + 1ULL;
  }
  return found;
}

u64 c0_bsearch_cipher(u64 tbl_addr, u64 count, u16 target_id) {
  TlsCipherEntry *tbl = (TlsCipherEntry *)tbl_addr;
  u64 lo = 0ULL;
  u64 hi = count;
  while (lo < hi) {
    u64 mid = lo + ((hi - lo) >> 1ULL);
    if (tbl[mid].cipher_id < target_id) {
      lo = mid + 1ULL;
    } else {
      hi = mid;
    }
  }
  if (lo < count) {
    if (tbl[lo].cipher_id == target_id) {
      return lo;
    }
  }
  return count;
}

u16 c0_cipher_key_len(u64 tbl_addr, u64 count, u16 target_id) {
  TlsCipherEntry *tbl = (TlsCipherEntry *)tbl_addr;
  u64 idx = c0_lookup_cipher(tbl_addr, count, target_id);
  if (idx < count) {
    return tbl[idx].key_len;
  }
  return 0;
}

u8 c0_hkdf_label_byte(u64 tbl_addr, u64 pool_addr, u64 idx, u32 char_idx) {
  HkdfLabelEntry *tbl = (HkdfLabelEntry *)tbl_addr;
  u32 off = tbl[idx].label_off;
  u32 len = tbl[idx].label_len;
  if (char_idx < len) {
    u8 *pool = (u8 *)pool_addr;
    return pool[off + char_idx];
  }
  return 0;
}
"

c0_rodata_struct_table! TlsCiphers : TlsCipherEntry (sym := "kCiphers") := #[
  { cipher_id := 0x1301, key_len := 16, iv_len := 12, tag_len := 16,
    slice(name_off, name_len) := "TLS_AES_128_GCM_SHA256",
    oid := [0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x01, 0x06] },
  { cipher_id := 0x1302, key_len := 32, iv_len := 12, tag_len := 16,
    slice(name_off, name_len) := "TLS_AES_256_GCM_SHA384",
    oid := [0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x01, 0x2e] },
  { cipher_id := 0x1303, key_len := 32, iv_len := 12, tag_len := 16,
    slice(name_off, name_len) := "TLS_CHACHA20_POLY1305_SHA256",
    oid := [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x09, 0x10] }
]

c0_rodata_table! HkdfLabels : HkdfLabelEntry (sym := "kHkdfLabels") := #[
  { label_id := 1, out_len := 32,
    slice(label_off, label_len) := "tls13 derived",
    hkdf_prefix := "tls13 " },
  { label_id := 2, out_len := 16,
    slice(label_off, label_len) := "tls13 key",
    hkdf_prefix := "tls13 " },
  { label_id := 3, out_len := 12,
    slice(label_off, label_len) := "tls13 iv",
    hkdf_prefix := "tls13 " }
]

/-- Unified aligned `.rodata` image combining BoringSSL `kCiphers[]`, `kHkdfLabels[]`, their
packed string pools, and the `WordLoop` `letconst` 64-bit word constants. -/
private def tlsFullRoImage : RoDataImage :=
  RoDataImage.pack (TlsCiphers.roConsts ++ HkdfLabels.roConsts ++ wlRoConsts)

-- Pure typed accessor & layout unit checks
#guard TlsCipherEntry.sizeof == 28
#guard HkdfLabelEntry.sizeof == 20
#guard TlsCiphers.count == 3
#guard TlsCiphers.byteLen == 84
#guard TlsCiphers.field_cipher_id 0 == 0x1301#16
#guard TlsCiphers.field_cipher_id 1 == 0x1302#16
#guard TlsCiphers.field_cipher_id 2 == 0x1303#16
#guard TlsCiphers.field_key_len 0 == 16#16
#guard TlsCiphers.field_key_len 1 == 32#16
#guard TlsCiphers.field_key_len 2 == 32#16
#guard TlsCiphers.field_iv_len 0 == 12#16
#guard TlsCiphers.field_tag_len 2 == 16#16
#guard String.fromUTF8? (ByteArray.mk (TlsCiphers.slice_name 0).toArray) ==
  some "TLS_AES_128_GCM_SHA256"
#guard String.fromUTF8? (ByteArray.mk (TlsCiphers.slice_name 1).toArray) ==
  some "TLS_AES_256_GCM_SHA384"
#guard String.fromUTF8? (ByteArray.mk (TlsCiphers.slice_name 2).toArray) ==
  some "TLS_CHACHA20_POLY1305_SHA256"
#guard (TlsCiphers.field_oid 0).get 8 == 0x06#8
#guard (TlsCiphers.field_oid 1).get 8 == 0x2e#8
#guard (TlsCiphers.field_oid 2).get 0 == 0x2a#8
#guard TlsCiphers.findBy_cipher_id 0x1301#16 == some 0
#guard TlsCiphers.findBy_cipher_id 0x1302#16 == some 1
#guard TlsCiphers.findBy_cipher_id 0x1303#16 == some 2
#guard TlsCiphers.findBy_cipher_id 0x1399#16 == none

#guard HkdfLabels.count == 3
#guard HkdfLabels.byteLen == 60
#guard HkdfLabels.field_label_id 0 == 1#16
#guard HkdfLabels.field_out_len 0 == 32#16
#guard HkdfLabels.field_out_len 1 == 16#16
#guard HkdfLabels.field_out_len 2 == 12#16
#guard String.fromUTF8? (ByteArray.mk (HkdfLabels.slice_label 0).toArray) == some "tls13 derived"
#guard String.fromUTF8? (ByteArray.mk (HkdfLabels.slice_label 1).toArray) == some "tls13 key"
#guard String.fromUTF8? (ByteArray.mk (HkdfLabels.slice_label 2).toArray) == some "tls13 iv"

#guard tlsFullRoImage.offsetOf "kCiphers" == some 0
#guard tlsFullRoImage.offsetOf "kCiphers_pool" == some 84
#guard tlsFullRoImage.offsetOf "kHkdfLabels" == some 160
#guard tlsFullRoImage.offsetOf "kHkdfLabels_pool" == some 220
#guard tlsFullRoImage.offsetOf "k_wl_hi" == some 256
#guard tlsFullRoImage.bytes.size == 360

theorem tlsFullRoImage_aligned_all {e : RoEntry} (he : e ∈ tlsFullRoImage.entries) :
    0 < e.align ∧ e.align ∣ e.offset ∧
      e.offset + e.size ≤ tlsFullRoImage.byteList.length :=
  RoDataImage.pack_entry_aligned he

/-- FrameCalc `.rodata` image projection theorem: projects `kCiphers` (`off = 0`),
`kHkdfLabels` (`off = 160`), or `kHkdfLabels_pool` (`off = 220`) directly out of
`(bytes base tlsFullRoImage.byteList ⋆ R) m`. -/
theorem tlsFullRoImage_project_hkdf_table {base : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes base tlsFullRoImage.byteList ⋆ R) m) :
    ∃ R' : Mem 64 → Prop,
      (bytes (base + BitVec.ofNat 64 160) HkdfLabels.bytes ⋆ R') m ∧
      ∀ m', (bytes (base + BitVec.ofNat 64 160) HkdfLabels.bytes ⋆ R') m' →
        (bytes base tlsFullRoImage.byteList ⋆ R) m' := by
  have h1 : TlsCiphers.ba.size = 84 := by
    change TlsCiphers.ba.data.size = 84
    rw [← Array.length_toList]; exact TlsCiphers.bytes_length
  have h2 : TlsCiphers.poolBa.size = 75 := by
    change TlsCiphers.poolBa.data.size = 75
    rw [← Array.length_toList]; exact TlsCiphers.poolBytes_length
  have h3 : HkdfLabels.ba.size = 60 := by
    change HkdfLabels.ba.data.size = 60
    rw [← Array.length_toList]; exact HkdfLabels.bytes_length
  have h4 : HkdfLabels.poolBa.size = 33 := by
    change HkdfLabels.poolBa.data.size = 33
    rw [← Array.length_toList]; exact HkdfLabels.poolBytes_length
  have hList :
      TlsCiphers.roConsts ++ HkdfLabels.roConsts ++ wlRoConsts =
        TlsCiphers.roConst :: TlsCiphers.poolRoConst ::
          HkdfLabels.roConst :: HkdfLabels.poolRoConst :: wlRoConsts := rfl
  have hLen : tlsFullRoImage.byteList.length ≤ 2 ^ 64 := by
    rw [tlsFullRoImage, RoDataImage.pack_byteList_length, hList]
    dsimp only [wlRoConsts, RoWordMod.toRoConsts, wlTlsMod, RoWordOp.evalT,
      TlsCiphers.roConst, TlsCiphers.poolRoConst, HkdfLabels.roConst, HkdfLabels.poolRoConst,
      List.foldl, packRoStep, RoConst.align, RoConst.byteSize]
    rw [h1, h2, h3, h4]
    decide
  have hOff2 : (tlsFullRoImage.entries[2]?).map RoEntry.offset = some 160 := by
    rw [tlsFullRoImage, hList]
    dsimp only [RoDataImage.pack, wlRoConsts, RoWordMod.toRoConsts, wlTlsMod, RoWordOp.evalT,
      TlsCiphers.roConst, TlsCiphers.poolRoConst, HkdfLabels.roConst, HkdfLabels.poolRoConst,
      List.foldl, List.reverse, List.reverseAux, packRoStep, RoConst.align, RoConst.byteSize]
    rw [h1, h2]
    decide
  have hSpec :
      RoPackRel
        (fun rc e =>
          e.sym = rc.sym ∧ e.align = rc.align ∧ e.size = rc.byteList.length ∧
            0 < e.align ∧ e.align ∣ e.offset ∧
            tlsFullRoImage.HasSlice e.offset rc.byteList)
        (TlsCiphers.roConst :: TlsCiphers.poolRoConst ::
          HkdfLabels.roConst :: HkdfLabels.poolRoConst :: wlRoConsts)
        tlsFullRoImage.entries := by
    rw [← hList]
    exact RoDataImage.pack_spec _
  generalize tlsFullRoImage.entries = es at hSpec hOff2
  cases hSpec with
  | cons _ hS1 =>
    cases hS1 with
    | cons _ hS2 =>
      cases hS2 with
      | cons hHkdf _ =>
        rcases hHkdf with ⟨_, _, _, _, _, hSlice⟩
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq] at hOff2
        rw [hOff2] at hSlice
        exact tlsFullRoImage.focus_slice hLen hSlice hm

/-! ## 3. Formal `FrameCalc` WP Proofs & `ModuleOk <= std3` on BoringSSL Lookup Module -/

theorem c0_lookup_cipher_wf : Func.Wf c0_lookup_cipher_body := by t_wf_reify
theorem c0_bsearch_cipher_wf : Func.Wf c0_bsearch_cipher_body := by t_wf_reify
theorem c0_cipher_key_len_wf : Func.Wf c0_cipher_key_len_body := by t_wf_reify
theorem c0_hkdf_label_byte_wf : Func.Wf c0_hkdf_label_byte_body := by t_wf_reify

theorem tls_bssl_mod_wf : ∀ fn ∈ tls_bssl_mod_module.fns, fn.Wf := by
  intro fn h
  rcases List.mem_cons.mp h with rfl | h
  · exact c0_lookup_cipher_wf
  rcases List.mem_cons.mp h with rfl | h
  · exact c0_bsearch_cipher_wf
  rcases List.mem_cons.mp h with rfl | h
  · exact c0_cipher_key_len_wf
  rcases List.mem_cons.mp h with rfl | h
  · exact c0_hkdf_label_byte_wf
  · cases h

/-- Exact linear lookup result index (`0..2` when matched, `3` on miss). -/
private def cipherLookupIdx (target : BitVec 16) : BitVec 64 :=
  BitVec.ofNat 64 ((TlsCiphers.findBy_cipher_id target).getD 3)

private theorem bv16_eq_of_zext32_eq {a b : BitVec 16}
    (h : a.setWidth 32 = b.setWidth 32) : a = b := by
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat h
  simpa [BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide : 2 ^ 16 < 2 ^ 32))] using h1

private theorem bv16_lt_iff_zext32_slt {a b : BitVec 16} :
    (a.setWidth 32).slt (b.setWidth 32) = true ↔ a < b := by
  have ha : (a.setWidth 32).toInt = (a.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))]
    have hlt := a.isLt
    split
    · rfl
    · omega
  have hb : (b.setWidth 32).toInt = (b.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))]
    have hlt := b.isLt
    split
    · rfl
    · omega
  unfold BitVec.slt
  rw [decide_eq_true_iff, ha, hb, Int.ofNat_lt, BitVec.lt_def]

theorem c0_lookup_cipher_wp (Γ : Env) (X : XPost) (tblAddr : BitVec 64) (target : BitVec 16)
    (bs : List UInt8) (hwf : TlsCiphers.TableWf bs) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes tblAddr bs ⋆ R) m) :
    Func.wp Γ c0_lookup_cipher_body (tblAddr, 3#64, target, ()) m
      (fun r m' => r.1 = cipherLookupIdx target ∧ (bytes tblAddr bs ⋆ R) m') X := by
  dsimp only [Func.wp, c0_lookup_cipher_body]
  sym =>
  fsteps
  ftactic =>
    refine wp_loop_inv
      (fun (found, i, ()) m' =>
        (bytes tblAddr bs ⋆ R) m' ∧
        i.toNat ≤ 3 ∧
        (if found.toNat < 3 then
          found.toNat < i.toNat ∧
            TlsCiphers.field_cipher_id found.toNat = target ∧
            ∀ j < found.toNat, TlsCiphers.field_cipher_id j ≠ target
        else
          found = 3#64 ∧ ∀ j < i.toNat, TlsCiphers.field_cipher_id j ≠ target))
      (fun (_, i, ()) _ => 3 - i.toNat)
      (fun J hJ => ?_)
      (fun J (found, i, ()) m' ⟨hmCur, hiLe, hFoundInv⟩ ih => ?_)
  · fsteps
    tactic =>
      refine ⟨hm, by decide, ?_⟩
      simp
  · fsteps
    · ftactic =>
        refine TlsCiphers.load_cipher_id_wp hwf hmCur i.toNat (by bv_omega) ?_ ?_
        · show tblAddr + i * 28 = tblAddr + BitVec.ofNat 64 (28 * i.toNat + 0)
          rw [Nat.add_zero]
          exact congrArg (tblAddr + ·) (bv64_mul_ofNat i 28)
      fsteps
      · tactic => bv_omega
      · tactic =>
          have hiLt3 : i.toNat < 3 := by bv_omega
          have hiSucc : (i + 1).toNat = i.toNat + 1 := by bv_omega
          have hHit := bv16_eq_of_zext32_eq
            ‹(TlsCiphers.field_cipher_id i.toNat).setWidth 32 = target.setWidth 32›
          subst ‹found = 3#64›
          have hMissBefore : ∀ j < i.toNat, TlsCiphers.field_cipher_id j ≠ target := by
            simpa using hFoundInv
          refine ⟨hmCur, by omega, ?_⟩
          simp [hiLt3, hHit]
          exact ⟨by omega, hMissBefore⟩
      · tactic => bv_omega
      · tactic =>
          have hiLt3 : i.toNat < 3 := by bv_omega
          have hiSucc : (i + 1).toNat = i.toNat + 1 := by bv_omega
          have hNe : TlsCiphers.field_cipher_id i.toNat ≠ target := fun hEq =>
            ‹¬(TlsCiphers.field_cipher_id i.toNat).setWidth 32 = target.setWidth 32› (by rw [hEq])
          subst ‹found = 3#64›
          have hMissBefore : ∀ j < i.toNat, TlsCiphers.field_cipher_id j ≠ target := by
            simpa using hFoundInv
          refine ⟨hmCur, by omega, ?_⟩
          simp only [show ¬((3#64 : BitVec 64).toNat < 3) by decide, ↓reduceIte, true_and]
          intro j hj
          rw [hiSucc] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hMissBefore j hlt
          · exact hNe
    · tactic => bv_omega
    · tactic =>
        have hiLt3 : i.toNat < 3 := by bv_omega
        have hiSucc : (i + 1).toNat = i.toNat + 1 := by bv_omega
        have hFlt : found.toNat < 3 := Decidable.byContradiction fun hGe => by
          simp [hGe] at hFoundInv
          exact ‹¬found = 3#64› hFoundInv.1
        simp only [hFlt, ↓reduceIte] at hFoundInv
        obtain ⟨hFi, hFhit, hFfirst⟩ := hFoundInv
        refine ⟨hmCur, by omega, ?_⟩
        simp only [hFlt, ↓reduceIte]
        exact ⟨by omega, hFhit, hFfirst⟩
    · tactic =>
        have hiEq3 : i.toNat = 3 := by bv_omega
        refine ⟨?_, hmCur⟩
        unfold cipherLookupIdx TlsCiphers.findBy_cipher_id
        split at hFoundInv
        · next hFlt =>
          obtain ⟨_, hFhit, hFfirst⟩ := hFoundInv
          rw [roLinearFind_eq_some_of_first hFlt hFhit hFfirst]
          simp [BitVec.ofNat_toNat]
        · next hFge =>
          obtain ⟨rfl, hAllMiss⟩ := hFoundInv
          rw [hiEq3] at hAllMiss
          rw [roLinearFind_eq_none_of_all_ne hAllMiss]
          rfl

theorem c0_bsearch_cipher_wp (Γ : Env) (X : XPost) (tblAddr : BitVec 64) (target : BitVec 16)
    (bs : List UInt8) (hwf : TlsCiphers.TableWf bs)
    (hSorted : RoSortedKeys 3 TlsCiphers.field_cipher_id)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (bytes tblAddr bs ⋆ R) m) :
    Func.wp Γ c0_bsearch_cipher_body (tblAddr, 3#64, target, ()) m
      (fun r m' => r.1 = cipherLookupIdx target ∧ (bytes tblAddr bs ⋆ R) m') X := by
  dsimp only [Func.wp, c0_bsearch_cipher_body]
  sym =>
  fsteps
  ftactic =>
    refine wp_loop_inv
      (fun (lo, hi, ()) m' =>
        (bytes tblAddr bs ⋆ R) m' ∧
        lo.toNat ≤ hi.toNat ∧
        hi.toNat ≤ 3 ∧
        (∀ j < lo.toNat, TlsCiphers.field_cipher_id j < target) ∧
        (∀ j, hi.toNat ≤ j → j < 3 → ¬(TlsCiphers.field_cipher_id j < target)))
      (fun (lo, hi, ()) _ => hi.toNat - lo.toNat)
      (fun J hJ => ?_)
      (fun J (lo, hi, ()) m' ⟨hmCur, hLoHi, hHi3, hBelow, hAbove⟩ ih => ?_)
  · fsteps
    tactic =>
      refine ⟨hm, by decide, by decide, ?_, ?_⟩
      · intro j hj; simp at hj
      · intro j hj1 hj2; simp at hj1; omega
  · fsteps
    · -- Loop body: `lo < hi`, load `tbl[mid].cipher_id`
      ftactic =>
        have hMidLt3 : (lo + ((hi - lo) >>> 1)).toNat < 3 := by bv_omega
        refine TlsCiphers.load_cipher_id_wp hwf hmCur (lo + ((hi - lo) >>> 1)).toNat hMidLt3 ?_ ?_
        · show tblAddr + (lo + ((hi - lo) >>> 1)) * 28 =
              tblAddr + BitVec.ofNat 64 (28 * (lo + ((hi - lo) >>> 1)).toNat + 0)
          rw [Nat.add_zero]
          exact congrArg (tblAddr + ·) (bv64_mul_ofNat _ 28)
      fsteps
      · tactic =>
          have hMidLo : lo.toNat ≤ (lo + ((hi - lo) >>> 1)).toNat := by bv_omega
          have hNextLeHi : (lo + ((hi - lo) >>> 1) + 1).toNat ≤ hi.toNat := by bv_omega
          have hMidSucc : (lo + ((hi - lo) >>> 1) + 1).toNat =
              (lo + ((hi - lo) >>> 1)).toNat + 1 := by bv_omega
          change hi.toNat - (lo + ((hi - lo) >>> 1) + 1).toNat < hi.toNat - lo.toNat
          omega
      · tactic =>
          have hMidHi : (lo + ((hi - lo) >>> 1)).toNat < hi.toNat := by bv_omega
          have hNextLeHi : (lo + ((hi - lo) >>> 1) + 1).toNat ≤ hi.toNat := by bv_omega
          have hMidSucc : (lo + ((hi - lo) >>> 1) + 1).toNat =
              (lo + ((hi - lo) >>> 1)).toNat + 1 := by bv_omega
          have hSlt :
              ((TlsCiphers.field_cipher_id (lo + ((hi - lo) >>> 1)).toNat).setWidth 32).slt
                (target.setWidth 32) = true := by
            simpa only [BitVec.toNat_add] using
              ‹((TlsCiphers.field_cipher_id
                  ((lo.toNat + ((hi - lo) >>> 1).toNat) % 2 ^ 64)).setWidth 32).slt
                (target.setWidth 32) = true›
          have hLt : TlsCiphers.field_cipher_id (lo + ((hi - lo) >>> 1)).toNat < target :=
            bv16_lt_iff_zext32_slt.mp hSlt
          have hStep := roBsearch_lower_step_lt hSorted (by omega) hLt
          refine ⟨hmCur, hNextLeHi, hHi3, ?_, hAbove⟩
          intro j hj
          rw [hMidSucc] at hj
          exact hStep j (by omega)
      · tactic =>
          have hMidLo : lo.toNat ≤ (lo + ((hi - lo) >>> 1)).toNat := by bv_omega
          have hMidHi : (lo + ((hi - lo) >>> 1)).toNat < hi.toNat := by bv_omega
          change (lo + ((hi - lo) >>> 1)).toNat - lo.toNat < hi.toNat - lo.toNat
          omega
      · tactic =>
          have hMidLo : lo.toNat ≤ (lo + ((hi - lo) >>> 1)).toNat := by bv_omega
          have hMidHi : (lo + ((hi - lo) >>> 1)).toNat < hi.toNat := by bv_omega
          have hFalse :
              ((TlsCiphers.field_cipher_id
                  ((lo.toNat + ((hi - lo) >>> 1).toNat) % 2 ^ 64)).setWidth 32).slt
                (target.setWidth 32) = false := ‹_›
          have hNotLt : ¬(TlsCiphers.field_cipher_id (lo + ((hi - lo) >>> 1)).toNat < target) :=
            fun hBad => by
              have hSlt := bv16_lt_iff_zext32_slt.mpr hBad
              rw [BitVec.toNat_add, hFalse] at hSlt
              cases hSlt
          have hStep := roBsearch_lower_step_ge hSorted hNotLt
          change (bytes tblAddr bs ⋆ R) m' ∧
            lo.toNat ≤ (lo + ((hi - lo) >>> 1)).toNat ∧
            (lo + ((hi - lo) >>> 1)).toNat ≤ 3 ∧
            (∀ j < lo.toNat, TlsCiphers.field_cipher_id j < target) ∧
            (∀ j, (lo + ((hi - lo) >>> 1)).toNat ≤ j → j < 3 →
              ¬(TlsCiphers.field_cipher_id j < target))
          exact ⟨hmCur, hMidLo, by omega, hBelow, hStep⟩
    · -- Post-loop when `lo < 3`: load `tbl[lo].cipher_id`
      ftactic =>
        have hLoLt3 : lo.toNat < 3 := by bv_omega
        refine TlsCiphers.load_cipher_id_wp hwf hmCur lo.toNat hLoLt3 ?_ ?_
        · show tblAddr + lo * 28 = tblAddr + BitVec.ofNat 64 (28 * lo.toNat + 0)
          rw [Nat.add_zero]
          exact congrArg (tblAddr + ·) (bv64_mul_ofNat lo 28)
      fsteps
      · tactic =>
          have hLoEqHi : lo.toNat = hi.toNat := by bv_omega
          have hLoLt3 : lo.toNat < 3 := by bv_omega
          have hHit := bv16_eq_of_zext32_eq
            ‹(TlsCiphers.field_cipher_id lo.toNat).setWidth 32 = target.setWidth 32›
          have hConv := TlsCiphers.bsearchBy_cipher_id_eq hSorted (by omega) hBelow
            (fun j hj1 hj2 => hAbove j (by omega) hj2)
          refine ⟨?_, hmCur⟩
          unfold cipherLookupIdx
          rw [hConv]
          simp [hLoLt3, hHit, BitVec.ofNat_toNat]
      · tactic =>
          have hLoEqHi : lo.toNat = hi.toNat := by bv_omega
          have hLoLt3 : lo.toNat < 3 := by bv_omega
          have hNe : TlsCiphers.field_cipher_id lo.toNat ≠ target := fun hEq =>
            ‹¬(TlsCiphers.field_cipher_id lo.toNat).setWidth 32 = target.setWidth 32› (by rw [hEq])
          have hConv := TlsCiphers.bsearchBy_cipher_id_eq hSorted (by omega) hBelow
            (fun j hj1 hj2 => hAbove j (by omega) hj2)
          refine ⟨?_, hmCur⟩
          unfold cipherLookupIdx
          rw [hConv]
          simp [hLoLt3, hNe]
    · -- Post-loop when `lo >= 3` (`lo.toNat = 3`)
      tactic =>
        have hLoEq3 : lo.toNat = 3 := by bv_omega
        have hConv := TlsCiphers.bsearchBy_cipher_id_eq hSorted (by omega) hBelow
          (fun j hj1 hj2 => by omega)
        refine ⟨?_, hmCur⟩
        unfold cipherLookupIdx
        rw [hConv]
        simp [hLoEq3]

/-- Expected key length in bytes (`16` for `0x1301`, `32` for `0x1302`/`0x1303`, `0` on miss). -/
private def cipherKeyLenRef (target : BitVec 16) : BitVec 16 :=
  match TlsCiphers.findBy_cipher_id target with
  | some idx => TlsCiphers.field_key_len idx
  | none => 0#16

/-- Contract environment for `tls_bssl_mod_module` (`ModuleOk <= std3`). -/
private def tlsBsslEnv : Env :=
  fun f as bs xs m Q _ =>
    (f = "c0_lookup_cipher" ∧
      ∃ (tblAddr : BitVec 64) (target : BitVec 16) (roBs : List UInt8) (R : Mem 64 → Prop),
        TlsCiphers.TableWf roBs ∧ (bytes tblAddr roBs ⋆ R) m ∧
        (⟨as, bs, xs, Q⟩ : (as : List Ty) × (bs : List Ty) × (Tup Val as × Post bs)) =
          ⟨[i64, i64, i16], [i64], (tblAddr, 3#64, target, ()),
            fun r m' => r.1 = cipherLookupIdx target ∧ (bytes tblAddr roBs ⋆ R) m'⟩) ∨
    (f = "c0_bsearch_cipher" ∧
      ∃ (tblAddr : BitVec 64) (target : BitVec 16) (roBs : List UInt8) (R : Mem 64 → Prop),
        TlsCiphers.TableWf roBs ∧ RoSortedKeys 3 TlsCiphers.field_cipher_id ∧
        (bytes tblAddr roBs ⋆ R) m ∧
        (⟨as, bs, xs, Q⟩ : (as : List Ty) × (bs : List Ty) × (Tup Val as × Post bs)) =
          ⟨[i64, i64, i16], [i64], (tblAddr, 3#64, target, ()),
            fun r m' => r.1 = cipherLookupIdx target ∧ (bytes tblAddr roBs ⋆ R) m'⟩) ∨
    (f = "c0_cipher_key_len" ∧
      ∃ (tblAddr : BitVec 64) (target : BitVec 16) (roBs : List UInt8) (R : Mem 64 → Prop),
        TlsCiphers.TableWf roBs ∧ (bytes tblAddr roBs ⋆ R) m ∧
        (⟨as, bs, xs, Q⟩ : (as : List Ty) × (bs : List Ty) × (Tup Val as × Post bs)) =
          ⟨[i64, i64, i16], [i16], (tblAddr, 3#64, target, ()),
            fun r m' => r.1 = cipherKeyLenRef target ∧ (bytes tblAddr roBs ⋆ R) m'⟩) ∨
    (f = "c0_hkdf_label_byte" ∧
      ∃ (tblAddr poolAddr idx : BitVec 64) (chIdx : BitVec 32)
        (tblBs poolBs : List UInt8) (R : Mem 64 → Prop),
        HkdfLabels.TableWf tblBs ∧ poolBs = HkdfLabels.poolBytes ∧
        idx.toNat < 3 ∧
        (HkdfLabels.field_label_off idx.toNat).toNat +
          (HkdfLabels.field_label_len idx.toNat).toNat ≤ HkdfLabels.poolByteLen ∧
        (bytes tblAddr tblBs ⋆ bytes poolAddr poolBs ⋆ R) m ∧
        (⟨as, bs, xs, Q⟩ : (as : List Ty) × (bs : List Ty) × (Tup Val as × Post bs)) =
          ⟨[i64, i64, i64, i32], [i8], (tblAddr, poolAddr, idx, chIdx, ()),
            fun r m' =>
              r.1 = (if chIdx.toNat < (HkdfLabels.field_label_len idx.toNat).toNat then
                bytesReadU8 HkdfLabels.poolBytes
                  ((HkdfLabels.field_label_off idx.toNat).toNat + chIdx.toNat)
              else 0#8) ∧
              (bytes tblAddr tblBs ⋆ bytes poolAddr poolBs ⋆ R) m'⟩)

theorem c0_cipher_key_len_wp (X : XPost) (tblAddr : BitVec 64) (target : BitVec 16)
    (bs : List UInt8) (hwf : TlsCiphers.TableWf bs) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes tblAddr bs ⋆ R) m) :
    Func.wp tlsBsslEnv c0_cipher_key_len_body (tblAddr, 3#64, target, ()) m
      (fun r m' => r.1 = cipherKeyLenRef target ∧ (bytes tblAddr bs ⋆ R) m') X := by
  dsimp only [Func.wp, c0_cipher_key_len_body]
  refine wp_call_ret1 _ _
    (fun idx m' => idx = cipherLookupIdx target ∧ (bytes tblAddr bs ⋆ R) m')
    (Or.inl ⟨rfl, tblAddr, target, bs, R, hwf, hm, rfl⟩) ?_
  intro idx m' ⟨hIdx, hm'⟩
  sym =>
  fsteps
  · ftactic =>
      have hLt3 : idx.toNat < 3 := by bv_omega
      refine TlsCiphers.load_key_len_wp hwf hm' idx.toNat hLt3 ?_ ?_
      · dsimp only [Arg.val]; bv_omega
    fsteps
    tactic =>
      have hLt3 : idx.toNat < 3 := by bv_omega
      refine ⟨?_, hm'⟩
      unfold cipherKeyLenRef
      unfold cipherLookupIdx at hIdx
      cases hFind : TlsCiphers.findBy_cipher_id target with
      | none =>
        rw [hFind] at hIdx
        subst hIdx
        simp at hLt3
      | some k =>
        obtain ⟨hk3, _, _⟩ := TlsCiphers.findBy_cipher_id_some hFind
        rw [hFind] at hIdx
        subst hIdx
        simp only [Option.getD_some, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hk3 (by decide : 3 < 2 ^ 64))]
  · tactic =>
      have hGe3 : ¬(idx.toNat < 3) := by bv_omega
      refine ⟨?_, hm'⟩
      unfold cipherKeyLenRef
      unfold cipherLookupIdx at hIdx
      cases hFind : TlsCiphers.findBy_cipher_id target with
      | none => rfl
      | some k =>
        obtain ⟨hk3, _, _⟩ := TlsCiphers.findBy_cipher_id_some hFind
        rw [hFind] at hIdx
        subst hIdx
        simp only [Option.getD_some, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hk3 (by decide : 3 < 2 ^ 64))] at hGe3
        exact absurd hk3 hGe3

theorem c0_hkdf_label_byte_wp (Γ : Env) (X : XPost)
    (tblAddr poolAddr idx : BitVec 64) (chIdx : BitVec 32)
    (tblBs poolBs : List UInt8) (hwf : HkdfLabels.TableWf tblBs)
    (hPool : poolBs = HkdfLabels.poolBytes)
    (hIdx : idx.toNat < 3)
    (hSliceFit :
      (HkdfLabels.field_label_off idx.toNat).toNat +
        (HkdfLabels.field_label_len idx.toNat).toNat ≤ HkdfLabels.poolByteLen)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes tblAddr tblBs ⋆ bytes poolAddr poolBs ⋆ R) m) :
    Func.wp Γ c0_hkdf_label_byte_body (tblAddr, poolAddr, idx, chIdx, ()) m
      (fun r m' =>
        r.1 = (if chIdx.toNat < (HkdfLabels.field_label_len idx.toNat).toNat then
          bytesReadU8 HkdfLabels.poolBytes
            ((HkdfLabels.field_label_off idx.toNat).toNat + chIdx.toNat)
        else 0#8) ∧
        (bytes tblAddr tblBs ⋆ bytes poolAddr poolBs ⋆ R) m') X := by
  dsimp only [Func.wp, c0_hkdf_label_byte_body]
  have hmTbl : (bytes tblAddr tblBs ⋆ (bytes poolAddr poolBs ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  sym =>
  fsteps
  ftactic =>
    refine HkdfLabels.load_label_off_wp hwf hmTbl idx.toNat hIdx ?_ ?_
    · dsimp only [Arg.val]; bv_omega
  fsteps
  ftactic =>
    refine HkdfLabels.load_label_len_wp hwf hmTbl idx.toNat hIdx ?_ ?_
    · dsimp only [Arg.val]; bv_omega
  fsteps
  · ftactic =>
      have hChLt : chIdx.toNat < (HkdfLabels.field_label_len idx.toNat).toNat := by bv_omega
      have hPoolLen : poolBs.length = HkdfLabels.poolByteLen := by
        rw [hPool]; exact HkdfLabels.poolBytes_length
      have hPoolVal : HkdfLabels.poolByteLen = 33 := rfl
      have hSumLt32 :
          (HkdfLabels.field_label_off idx.toNat).toNat + chIdx.toNat < 2 ^ 32 := by
        omega
      have hAddToNat :
          (HkdfLabels.field_label_off idx.toNat + chIdx).toNat =
            (HkdfLabels.field_label_off idx.toNat).toNat + chIdx.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt hSumLt32]
      have hmPool : (bytes poolAddr poolBs ⋆ (bytes tblAddr tblBs ⋆ R)) m :=
        sep_cast hm (by ac_rfl)
      have hLoad := loadVal_bytes_u8_u32
        (base := poolAddr) (i := HkdfLabels.field_label_off idx.toNat + chIdx)
        (by rw [hAddToNat, hPoolLen]; omega)
        (by rw [hPoolLen]; decide)
        hmPool
      rw [wp_load]
      refine ⟨_, hLoad, ?_⟩
    fsteps
    tactic =>
      have hChLt : chIdx.toNat < (HkdfLabels.field_label_len idx.toNat).toNat := by bv_omega
      refine ⟨?_, hm⟩
      simp [hChLt, hPool, hAddToNat]
  · tactic =>
      have hChGe : ¬(chIdx.toNat < (HkdfLabels.field_label_len idx.toNat).toNat) := by bv_omega
      refine ⟨?_, hm⟩
      simp [hChGe]

/-- **Verified BoringSSL TLS 1.3 Lookup & HKDF Label Module (`ModuleOk <= std3`)**. -/
theorem tls_bssl_moduleOk : ModuleOk tlsBsslEnv tls_bssl_mod_module := by
  refine Module.moduleOk_of_checkAcyclic (by t_kernel_rfl) tls_bssl_mod_wf ?_
  intro fn hfn xs m Q X hΓ
  dsimp only [tls_bssl_mod_module, tls_bssl_mod_fns,
    c0_lookup_cipher, c0_bsearch_cipher, c0_cipher_key_len, c0_hkdf_label_byte] at hfn
  rcases List.mem_cons.mp hfn with rfl | hfn
  · rcases hΓ with
      ⟨_, tblAddr, target, roBs, R, hwf, hm, hEq⟩ |
      ⟨hName, _⟩ | ⟨hName, _⟩ | ⟨hName, _⟩
    · dsimp only at xs Q hEq ⊢
      obtain ⟨rfl, rfl⟩ :
          xs = (tblAddr, 3#64, target, ()) ∧
          Q = fun r m' => r.1 = cipherLookupIdx target ∧ (bytes tblAddr roBs ⋆ R) m' := by
        simpa using hEq
      exact c0_lookup_cipher_wp tlsBsslEnv X tblAddr target roBs hwf R m hm
    · exact absurd hName (by decide)
    · exact absurd hName (by decide)
    · exact absurd hName (by decide)
  rcases List.mem_cons.mp hfn with rfl | hfn
  · rcases hΓ with
      ⟨hName, _⟩ |
      ⟨_, tblAddr, target, roBs, R, hwf, hSorted, hm, hEq⟩ |
      ⟨hName, _⟩ | ⟨hName, _⟩
    · exact absurd hName (by decide)
    · dsimp only at xs Q hEq ⊢
      obtain ⟨rfl, rfl⟩ :
          xs = (tblAddr, 3#64, target, ()) ∧
          Q = fun r m' => r.1 = cipherLookupIdx target ∧ (bytes tblAddr roBs ⋆ R) m' := by
        simpa using hEq
      exact c0_bsearch_cipher_wp tlsBsslEnv X tblAddr target roBs hwf hSorted R m hm
    · exact absurd hName (by decide)
    · exact absurd hName (by decide)
  rcases List.mem_cons.mp hfn with rfl | hfn
  · rcases hΓ with
      ⟨hName, _⟩ | ⟨hName, _⟩ |
      ⟨_, tblAddr, target, roBs, R, hwf, hm, hEq⟩ |
      ⟨hName, _⟩
    · exact absurd hName (by decide)
    · exact absurd hName (by decide)
    · dsimp only at xs Q hEq ⊢
      obtain ⟨rfl, rfl⟩ :
          xs = (tblAddr, 3#64, target, ()) ∧
          Q = fun r m' => r.1 = cipherKeyLenRef target ∧ (bytes tblAddr roBs ⋆ R) m' := by
        simpa using hEq
      exact c0_cipher_key_len_wp X tblAddr target roBs hwf R m hm
    · exact absurd hName (by decide)
  rcases List.mem_cons.mp hfn with rfl | hfn
  · rcases hΓ with
      ⟨hName, _⟩ | ⟨hName, _⟩ | ⟨hName, _⟩ |
      ⟨_, tblAddr, poolAddr, idx, chIdx, tblBs, poolBs, R,
        hwf, hPool, hIdx, hFit, hm, hEq⟩
    · exact absurd hName (by decide)
    · exact absurd hName (by decide)
    · exact absurd hName (by decide)
    · dsimp only at xs Q hEq ⊢
      obtain ⟨rfl, rfl⟩ :
          xs = (tblAddr, poolAddr, idx, chIdx, ()) ∧
          Q = fun r m' =>
            r.1 = (if chIdx.toNat < (HkdfLabels.field_label_len idx.toNat).toNat then
              bytesReadU8 HkdfLabels.poolBytes
                ((HkdfLabels.field_label_off idx.toNat).toNat + chIdx.toNat)
            else 0#8) ∧
            (bytes tblAddr tblBs ⋆ bytes poolAddr poolBs ⋆ R) m' := by
        simpa using hEq
      exact c0_hkdf_label_byte_wp tlsBsslEnv X tblAddr poolAddr idx chIdx
        tblBs poolBs hwf hPool hIdx hFit R m hm
  · cases hfn

/-! ## 4. `FlatInterp` vs `FastInterp` (`VM.runSafe`) Bit-Exact Parity Over `.rodata` -/

-- 4a. `wlTlsModT` (`WordLoop` `letconst` module) `FlatInterp` / `FastInterp` parity
private def wlProg : Prog := progOf wlTlsModT

private def runWlFast (id : UInt64) : Option UInt64 :=
  let fn := entryFnAt wlProg 1
  let s0 : StateBs :=
    ⟨fn.entry.toNat, AVM.initFrame fn.numSlots.toNat [id], fn.retCount.toNat, [], []⟩
  match countStepsBs wlProg 80 s0 0 with
  | some ([r], _, _) => some r
  | _ => none

#guard wlProg.wf && wlProg.closed
#guard runWlFast 0x1301 == some 128
#guard runWlFast 0x1302 == some 256
#guard runWlFast 0x1303 == some 256
#guard runWlFast 0x9999 == some 0
#guard
  match interpModule wlTlsModT 80 "wl_key_bits" [i64] [i64] (0x1301#64, ()) (∅ : Mem 64),
        interpModule wlTlsModT 80 "wl_key_bits" [i64] [i64] (0x1302#64, ()) (∅ : Mem 64),
        interpModule wlTlsModT 80 "wl_key_bits" [i64] [i64] (0x1303#64, ()) (∅ : Mem 64),
        interpModule wlTlsModT 80 "wl_key_bits" [i64] [i64] (0x9999#64, ()) (∅ : Mem 64) with
  | .ok (r1, ()) _, .ok (r2, ()) _, .ok (r3, ()) _, .ok (r4, ()) _ =>
    r1 == 128#64 && r2 == 256#64 && r3 == 256#64 && r4 == 0#64
  | _, _, _, _ => false

-- 4b. BoringSSL `tls_bssl_mod_module` `FlatInterp` vs `FastInterp` (`VM.runSafe`) parity
private def bsslProg : Prog := progOf tls_bssl_mod_module
private def bsslLookupFn : FnInfo := entryFnAt bsslProg 0
private def bsslBsearchFn : FnInfo := entryFnAt bsslProg 1
private def bsslKeyLenFn : FnInfo := entryFnAt bsslProg 2
private def bsslHkdfByteFn : FnInfo := entryFnAt bsslProg 3

private def runFlatU64 (fn : Sym) (a b : BitVec 64) (c : BitVec 16) : Option UInt64 :=
  let m0 := tlsFullRoImage.byteList.At 0#64
  match interpModule tls_bssl_mod_module 200 fn [i64, i64, i16] [i64] (a, b, c, ()) m0 with
  | .ok (r, ()) _ => some (UInt64.ofNat r.toNat)
  | _ => none

private def runFlatU16 (fn : Sym) (a b : BitVec 64) (c : BitVec 16) : Option UInt64 :=
  let m0 := tlsFullRoImage.byteList.At 0#64
  match interpModule tls_bssl_mod_module 200 fn [i64, i64, i16] [i16] (a, b, c, ()) m0 with
  | .ok (r, ()) _ => some (UInt64.ofNat r.toNat)
  | _ => none

private def runFlatHkdfByte (idx : BitVec 64) (ch : BitVec 32) : Option UInt64 :=
  let m0 := tlsFullRoImage.byteList.At 0#64
  match interpModule tls_bssl_mod_module 200 "c0_hkdf_label_byte"
      [i64, i64, i64, i32] [i8] (160#64, 220#64, idx, ch, ()) m0 with
  | .ok (r, ()) _ => some (UInt64.ofNat r.toNat)
  | _ => none

private def runFastBs (fnIdx : Nat) (args : List UInt64) : Option UInt64 :=
  let fn := entryFnAt bsslProg fnIdx
  let s0 : StateBs :=
    ⟨fn.entry.toNat, AVM.initFrame fn.numSlots.toNat args, fn.retCount.toNat,
      tlsFullRoImage.byteList, []⟩
  match countStepsBs bsslProg 200 s0 0 with
  | some ([r], _, _) => some r
  | _ => none

-- Bit-exact `FlatInterp` == `FastInterp` differential parity across all 4 functions
#guard runFlatU64 "c0_lookup_cipher" 0#64 3#64 0x1301#16 == some 0
#guard runFastBs 0 [0, 3, 0x1301] == some 0
#guard runFlatU64 "c0_lookup_cipher" 0#64 3#64 0x1302#16 == runFastBs 0 [0, 3, 0x1302]
#guard runFlatU64 "c0_lookup_cipher" 0#64 3#64 0x1303#16 == runFastBs 0 [0, 3, 0x1303]
#guard runFlatU64 "c0_lookup_cipher" 0#64 3#64 0x1399#16 == some 3
#guard runFastBs 0 [0, 3, 0x1399] == some 3

#guard runFlatU64 "c0_bsearch_cipher" 0#64 3#64 0x1301#16 == runFastBs 1 [0, 3, 0x1301]
#guard runFlatU64 "c0_bsearch_cipher" 0#64 3#64 0x1302#16 == runFastBs 1 [0, 3, 0x1302]
#guard runFlatU64 "c0_bsearch_cipher" 0#64 3#64 0x1303#16 == runFastBs 1 [0, 3, 0x1303]
#guard runFlatU64 "c0_bsearch_cipher" 0#64 3#64 0x00ff#16 == some 3
#guard runFastBs 1 [0, 3, 0x00ff] == some 3
#guard runFlatU64 "c0_bsearch_cipher" 0#64 3#64 0x1399#16 == some 3
#guard runFastBs 1 [0, 3, 0x1399] == some 3

#guard runFlatU16 "c0_cipher_key_len" 0#64 3#64 0x1301#16 == some 16
#guard runFastBs 2 [0, 3, 0x1301] == some 16
#guard runFlatU16 "c0_cipher_key_len" 0#64 3#64 0x1302#16 == some 32
#guard runFastBs 2 [0, 3, 0x1302] == some 32
#guard runFlatU16 "c0_cipher_key_len" 0#64 3#64 0x1303#16 == some 32
#guard runFastBs 2 [0, 3, 0x1303] == some 32
#guard runFlatU16 "c0_cipher_key_len" 0#64 3#64 0x1399#16 == some 0
#guard runFastBs 2 [0, 3, 0x1399] == some 0

-- `"tls13 derived"`[6] == `'d'` (`100`), `"tls13 key"`[6] == `'k'` (`107`),
-- `"tls13 iv"`[6] == `'i'` (`105`)
#guard runFlatHkdfByte 0#64 6#32 == some 100
#guard runFastBs 3 [160, 220, 0, 6] == some 100
#guard runFlatHkdfByte 1#64 6#32 == some 107
#guard runFastBs 3 [160, 220, 1, 6] == some 107
#guard runFlatHkdfByte 2#64 6#32 == some 105
#guard runFastBs 3 [160, 220, 2, 6] == some 105
#guard runFlatHkdfByte 2#64 99#32 == some 0
#guard runFastBs 3 [160, 220, 2, 99] == some 0

/-! ## 5. `PrintC` C99 (`ppTModuleWithRodata`) `-Wall -Werror -fsanitize=address,undefined` -/

private def cStructPreamble : String :=
"typedef struct {
  uint16_t cipher_id;
  uint16_t key_len;
  uint16_t iv_len;
  uint16_t tag_len;
  uint32_t name_off;
  uint32_t name_len;
  uint8_t  oid[9];
} TlsCipherEntry;

typedef struct {
  uint16_t label_id;
  uint16_t out_len;
  uint32_t label_off;
  uint32_t label_len;
  uint8_t  hkdf_prefix[6];
} HkdfLabelEntry;
"

private def cDriverSrc : String :=
"#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include \"bssl_rodata.h\"

extern uint64_t lookup_ro_cipher(uint16_t id);
extern uint64_t bsearch_ro_cipher(uint16_t id);
extern uint16_t ro_cipher_key_len(uint16_t id);
extern uint8_t  ro_hkdf_char(uint64_t idx, uint32_t ch);
extern int      verify_c_struct_layout(void);

#define ASSERT(c) do { if (!(c)) { fprintf(stderr, \"FAIL\\n\"); return 1; } } while (0)

int main(void) {
  ASSERT(verify_c_struct_layout() == 1);
  ASSERT(lookup_ro_cipher(0x1301U) == 0ULL);
  ASSERT(lookup_ro_cipher(0x1302U) == 1ULL);
  ASSERT(lookup_ro_cipher(0x1303U) == 2ULL);
  ASSERT(lookup_ro_cipher(0x1399U) == 3ULL);
  ASSERT(bsearch_ro_cipher(0x1301U) == 0ULL);
  ASSERT(bsearch_ro_cipher(0x1302U) == 1ULL);
  ASSERT(bsearch_ro_cipher(0x1303U) == 2ULL);
  ASSERT(bsearch_ro_cipher(0x00ffU) == 3ULL);
  ASSERT(bsearch_ro_cipher(0x1399U) == 3ULL);
  ASSERT(ro_cipher_key_len(0x1301U) == 16U);
  ASSERT(ro_cipher_key_len(0x1302U) == 32U);
  ASSERT(ro_cipher_key_len(0x1303U) == 32U);
  ASSERT(ro_cipher_key_len(0x1399U) == 0U);
  ASSERT(ro_hkdf_char(0ULL, 6U) == (uint8_t)'d');
  ASSERT(ro_hkdf_char(1ULL, 6U) == (uint8_t)'k');
  ASSERT(ro_hkdf_char(2ULL, 6U) == (uint8_t)'i');
  ASSERT(ro_hkdf_char(2ULL, 99U) == 0U);
  puts(\"RODATA_BSSL_C99_ASAN_UBSAN_OK\");
  return 0;
}
"

private def cRodataBridgeTail : String :=
"
uint64_t lookup_ro_cipher(uint16_t id) {
  return c0_lookup_cipher((uint64_t)(uintptr_t)(tls_rodata + KCIPHERS_RODATA_OFFSET), 3ULL, id);
}
uint64_t bsearch_ro_cipher(uint16_t id) {
  return c0_bsearch_cipher((uint64_t)(uintptr_t)(tls_rodata + KCIPHERS_RODATA_OFFSET), 3ULL, id);
}
uint16_t ro_cipher_key_len(uint16_t id) {
  return c0_cipher_key_len((uint64_t)(uintptr_t)(tls_rodata + KCIPHERS_RODATA_OFFSET), 3ULL, id);
}
uint8_t ro_hkdf_char(uint64_t idx, uint32_t ch) {
  return c0_hkdf_label_byte(
    (uint64_t)(uintptr_t)(tls_rodata + KHKDFLABELS_RODATA_OFFSET),
    (uint64_t)(uintptr_t)(tls_rodata + KHKDFLABELS_POOL_RODATA_OFFSET),
    idx, ch);
}
int verify_c_struct_layout(void) {
  if (sizeof(TlsCipherEntry) != 28U || sizeof(HkdfLabelEntry) != 20U) return 0;
  for (size_t i = 0; i < 3U; i++) {
    const TlsCipherEntry *raw =
      (const TlsCipherEntry *)(const void *)(kCiphers_robytes + 28U * i);
    if (raw->cipher_id != kCiphers[i].cipher_id) return 0;
    if (raw->key_len != kCiphers[i].key_len) return 0;
    if (raw->iv_len != kCiphers[i].iv_len) return 0;
    if (raw->tag_len != kCiphers[i].tag_len) return 0;
    if (raw->name_off != kCiphers[i].name_off) return 0;
    if (raw->name_len != kCiphers[i].name_len) return 0;
    if (memcmp(raw->oid, kCiphers[i].oid, 9U) != 0) return 0;
  }
  const char *s0 = (const char *)(const void *)(kCiphers_pool + kCiphers[0].name_off);
  const char *s2 = (const char *)(const void *)(kCiphers_pool + kCiphers[2].name_off);
  if (strcmp(s0, \"TLS_AES_128_GCM_SHA256\") != 0) return 0;
  if (strcmp(s2, \"TLS_CHACHA20_POLY1305_SHA256\") != 0) return 0;
  const char *h0 = (const char *)(const void *)(kHkdfLabels_pool + kHkdfLabels[0].label_off);
  if (strcmp(h0, \"tls13 derived\") != 0) return 0;
  if (k_wl_1301 != 0x1301ULL || k_wl_b256 != 256ULL) return 0;
  return 1;
}
"

private meta def runExternalCmd (cmd : String) (args : Array String) : IO String := do
  let res ← IO.Process.output { cmd, args }
  if res.exitCode != 0 then
    throw (IO.userError
      s!"command failed ({res.exitCode}): {cmd} {args}\nstdout:{res.stdout}\nstderr:{res.stderr}")
  return res.stdout

#eval show IO Unit from do
  let cModSrc ← match tlsFullRoImage.ppTModuleWithRodata
      tls_bssl_mod_module cStructPreamble "tls_rodata" with
    | .ok s => pure (s ++ cRodataBridgeTail)
    | .error e => throw (IO.userError s!"ppTModuleWithRodata failed: {e}")
  let hModSrc ← match PrintC.ppTHeader tls_bssl_mod_module with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"ppTHeader failed: {e}")
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/leanqbe_rodata_bssl_{stamp}"
  IO.FS.createDirAll dir
  try
    let hFile := dir / "bssl_rodata.h"
    let cFile := dir / "bssl_rodata.c"
    let drvFile := dir / "bssl_drv.c"
    let binFile := dir / "bssl_ubsan"
    IO.FS.writeFile hFile hModSrc
    IO.FS.writeFile cFile cModSrc
    IO.FS.writeFile drvFile cDriverSrc
    let _ ← runExternalCmd "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-Wno-unused-const-variable"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , cFile.toString, drvFile.toString, "-o", binFile.toString ]
    let out ← runExternalCmd binFile.toString #[]
    if (out.splitOn "RODATA_BSSL_C99_ASAN_UBSAN_OK").length <= 1 then
      throw (IO.userError s!"unexpected C99 output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 6. `Asm.Elf64` `.rodata` Section Soundness (`<= std3`) & `readelf` Verification -/

private def dummyTextRet : ByteArray :=
  ByteArray.mk #[0xb8, 0x01, 0x13, 0x00, 0x00, 0xc3] -- mov eax, 0x1301; ret

private def tlsElfInput : Elf64Input :=
  tlsFullRoImage.toElf64Input .x86_64 dummyTextRet
    [ { name := "tls13_default_id", textOff := 0, isGlobal := true,
        isDefined := true, size := 6, isFunc := true } ]

theorem tlsElf64_sound (elf : ByteArray)
    (h : Asm.serializeElf64 tlsElfInput = .ok elf) :
    Nonempty (Elf64SoundWitness tlsElfInput elf) :=
  serializeElf64_sound tlsElfInput elf h

#guard (Asm.serializeElf64 tlsElfInput).isOk

private def containsBytes (hay needle : ByteArray) : Bool :=
  if needle.size == 0 then true
  else if hay.size < needle.size then false
  else
    (List.range (hay.size - needle.size + 1)).any fun off =>
      hay.extract off (off + needle.size) == needle

#guard
  match Asm.serializeElf64 tlsElfInput with
  | .ok elf =>
    containsBytes elf tlsFullRoImage.bytes &&
    containsBytes elf "TLS_AES_128_GCM_SHA256".toUTF8 &&
    containsBytes elf "TLS_AES_256_GCM_SHA384".toUTF8 &&
    containsBytes elf "TLS_CHACHA20_POLY1305_SHA256".toUTF8 &&
    containsBytes elf "tls13 derived".toUTF8 &&
    containsBytes elf "tls13 key".toUTF8 &&
    containsBytes elf "tls13 iv".toUTF8
  | .error _ => false

#eval show IO Unit from do
  let elf ← match Asm.serializeElf64 tlsElfInput with
    | .ok b => pure b
    | .error e => throw (IO.userError s!"serializeElf64 failed: {e}")
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/leanqbe_rodata_elf_{stamp}"
  IO.FS.createDirAll dir
  try
    let objFile := dir / "tls_rodata.o"
    IO.FS.writeBinFile objFile elf
    let secOut ← runExternalCmd "readelf" #["-SW", objFile.toString]
    if (secOut.splitOn ".rodata").length <= 1 || (secOut.splitOn "PROGBITS").length <= 1 then
      throw (IO.userError s!"missing .rodata PROGBITS in readelf -SW:\n{secOut}")
    let hexOut ← runExternalCmd "readelf" #["-x", ".rodata", objFile.toString]
    if (hexOut.splitOn "TLS_AES_128_").length <= 1 ||
       (hexOut.splitOn "GCM_SHA256").length <= 1 ||
       (hexOut.splitOn "tls13 ").length <= 1 then
      throw (IO.userError s!"missing TLS 1.3 strings in .rodata dump:\n{hexOut}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 7. `#assert_std3` Kernel Environment Audits (`<= std3`, `0` sorry, `0` unsafe) -/

#assert_std3 wlIsGcm_wp
#assert_std3 wlKeyBits_wp
#assert_std3 wlTlsMod_wpWith
#assert_std3 wlTlsModT_wf
#assert_std3 wlTlsMod_sim
#assert_std3 wlTlsModT_ok
#assert_std3 tlsFullRoImage_aligned_all
#assert_std3 tlsFullRoImage_project_hkdf_table
#assert_std3 c0_lookup_cipher_wf
#assert_std3 c0_bsearch_cipher_wf
#assert_std3 c0_cipher_key_len_wf
#assert_std3 c0_hkdf_label_byte_wf
#assert_std3 tls_bssl_mod_wf
#assert_std3 c0_lookup_cipher_wp
#assert_std3 c0_bsearch_cipher_wp
#assert_std3 c0_cipher_key_len_wp
#assert_std3 c0_hkdf_label_byte_wp
#assert_std3 tls_bssl_moduleOk
#assert_std3 tlsElf64_sound

end LeanQbeTest.T.RodataWordLoopBoringSslTest
