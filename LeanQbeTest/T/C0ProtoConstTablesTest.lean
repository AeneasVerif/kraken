/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.C0
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.FlatLemmas
import LeanQbe.T.PrintCpp
import LeanQbe.T.Driver
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbeTest.T.Common.C0TestKit
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.PrintATTAlign
meta import LeanQbeTest.T.Common.C0TestKit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Verification Suite for C0 Constant Tables & Large `c0_rodata_blob!` (`C0ProtoConstTablesTest`)

Verifies both halves of Extension 5:
1. Inline `static const T tbl[N] = {...}`:
   - `POW10[10]` (10 × `u64` > 64 bits -> balanced 1-block `Expr.group` `.ult` tree)
   - `TBL8[]` (8 × `u8` ≤ 64 bits -> single 64-bit bit-packed `u64` constant + shift/trunc)
   - `FLAGS[4]` (4 × `bool` ≤ 64 bits -> bit-packed `u64` constant + `& 1 != 0`)
   - `HEXSTR[4] = "AB"` (string initializer with trailing NUL zero-padding)
   - Zero `.rodata` globals / zero `LFn` `Env` pollution (`*_fns` holds only user functions)
   - Constant-index folding (`POW10[3]`), `sizeof(tbl)` in `_Static_assert`
   - `Func.Wf`, `PrintCpp`, x86-64 asm compilation, WP proofs via `*_get_wp` & `*_packed_get`
2. Large `c0_rodata_blob!`:
   - 4096-byte `ByteArray` table (`Blob4K`) and hex-literal tables (`U16Blob`, `U32Blob`, `U64Blob`)
   - `O(1)` `TableWf` & `bytes_wf`, typed `.read` accessors, FrameCalc `read_of_slice` lemmas
   - End-to-end FrameCalc `fsteps` WP proofs over `(bytes p bs ⋆ R) m`
3. Negative tests for disallowed mutable globals, `N > 16`, `&tbl`/`&tbl[i]`, decay, OOB, writes.
4. `#print axioms` strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.C0ProtoConstTablesTest

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbeTest.T.Common.C0TestKit

private def checkX64Fns (fns : List Fn) : Except String (Nat × Nat) := do
  let dirs ← Driver.compileFns Amd64.x64Isa Amd64.x64LegalTarget fns
  let asm := Amd64.toATTWithAlign none dirs
  let instrs := dirs.filter fun | .instr _ => true | _ => false
  let lines := (asm.splitOn "\n").filter (· != "")
  pure (instrs.length, lines.length)

/-! ## 1. Inline Tree Const Table: 10-Entry `POW10[10]` -/

section Pow10Tree

c0_decl! pow10Mod "
static const u64 POW10[10] = {
  1ULL, 10ULL, 100ULL, 1000ULL, 10000ULL,
  100000ULL, 1000000ULL, 10000000ULL, 100000000ULL, 1000000000ULL
};
_Static_assert(sizeof(POW10) == 80, \"POW10 byte size\");
u64 pow10_lookup_c(u32 i) {
  return POW10[i];
}
u64 pow10_add1_c(u32 i) {
  return POW10[i] + 1ULL;
}
u64 pow10_const_c(void) {
  return POW10[3];
}
"

#guard pow10Mod_fns.map (·.name) == ["pow10_lookup_c", "pow10_add1_c", "pow10_const_c"]
#guard pow10Mod_module.externs.isEmpty
#guard POW10_vals.length == 10
theorem pow10_vals_len_simp : POW10_vals.length = 10 := by simp
#guard POW10_lookup 0#64 == 1#64
#guard POW10_lookup 3#64 == 1000#64
#guard POW10_lookup 9#64 == 1000000000#64

theorem pow10_lookup_c_wf : Func.Wf pow10_lookup_c_body := by t_wf_reify
theorem pow10_add1_c_wf : Func.Wf pow10_add1_c_body := by t_wf_reify
theorem pow10_const_c_wf : Func.Wf pow10_const_c_body := by t_wf_reify

#guard match PrintCpp.ppModule pow10Mod_fns with
  | .ok cpp => strContains cpp "pow10_lookup_c" && strContains cpp "pow10_const_c"
  | .error _ => false

#guard match checkX64Fns pow10Mod_fns with
  | .ok (ni, nl) => ni > 0 && nl > 0
  | .error _ => false

theorem pow10_const_c_wp (Γ : Env) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : Q (1000#64, ()) m) :
    Func.wp Γ pow10_const_c_body () m Q X := by
  dsimp only [Func.wp, pow10_const_c_body]
  c0_hsteps
  exact hQ

theorem pow10_lookup_c_wp (Γ : Env) (i : BitVec 32) (hi : i.toNat < POW10_vals.length)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : Q (POW10_vals[i.toNat]'hi, ()) m) :
    Func.wp Γ pow10_lookup_c_body (i, ()) m Q X := by
  dsimp only [Func.wp, pow10_lookup_c_body]
  c0_hstep
  have hi10 : i.toNat < 10 := by simpa using hi
  have hi64 : (i.setWidth 64).toNat < POW10_vals.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hi
  refine POW10_get_wp hi64 ?_
  intro J
  c0_hsteps
  have h_el : POW10_vals[(i.setWidth 64).toNat]'hi64 = POW10_vals[i.toNat]'hi := by congr 1
  dsimp only [Arg.val]
  rw [h_el]
  exact hQ

theorem pow10_add1_c_wp (Γ : Env) (i : BitVec 32) (hi : i.toNat < POW10_vals.length)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : Q (POW10_vals[i.toNat]'hi + 1#64, ()) m) :
    Func.wp Γ pow10_add1_c_body (i, ()) m Q X := by
  dsimp only [Func.wp, pow10_add1_c_body]
  c0_hstep
  have hi10 : i.toNat < 10 := by simpa using hi
  have hi64 : (i.setWidth 64).toNat < POW10_vals.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hi
  refine POW10_get_wp hi64 ?_
  intro J
  c0_hsteps
  have h_el : POW10_vals[(i.setWidth 64).toNat]'hi64 = POW10_vals[i.toNat]'hi := by congr 1
  dsimp only [Arg.val]
  rw [h_el]
  exact hQ

end Pow10Tree

/-! ## 2. Inline Bit-Packed Tables: `TBL8[]`, `FLAGS[4]`, and String Init `HEXSTR[4]` -/

section PackedTables

c0_decl! packMod "
static const u8 TBL8[] = { 1, 2, 3, 4, 5, 6, 7, 8 };
static const bool FLAGS[4] = { true, false, true, false };
static const u8 HEXSTR[4] = \"AB\";
_Static_assert(sizeof(TBL8) == 8, \"TBL8 size\");
_Static_assert(sizeof(FLAGS) == 4, \"FLAGS size\");
_Static_assert(sizeof(HEXSTR) == 4, \"HEXSTR size\");
u8 tbl8_get(u32 i) {
  return TBL8[i];
}
bool flag_get(u32 i) {
  return FLAGS[i];
}
u8 hexstr_get(u32 i) {
  return HEXSTR[i];
}
"

#guard packMod_fns.map (·.name) == ["tbl8_get", "flag_get", "hexstr_get"]
#guard packMod_module.externs.isEmpty
#guard TBL8_packed == 0x0807060504030201#64
#guard TBL8_lookup 0#64 == 1#8
#guard TBL8_lookup 5#64 == 6#8
#guard TBL8_lookup 7#64 == 8#8
#guard FLAGS_lookup 0#64 == true
#guard FLAGS_lookup 1#64 == false
#guard FLAGS_lookup 2#64 == true
#guard HEXSTR_vals == [65#8, 66#8, 0#8, 0#8]
#guard HEXSTR_lookup 0#64 == 65#8
#guard HEXSTR_lookup 1#64 == 66#8
#guard HEXSTR_lookup 3#64 == 0#8

theorem tbl8_get_wf : Func.Wf tbl8_get_body := by t_wf_reify
theorem flag_get_wf : Func.Wf flag_get_body := by t_wf_reify
theorem hexstr_get_wf : Func.Wf hexstr_get_body := by t_wf_reify

#guard match PrintCpp.ppModule packMod_fns with
  | .ok cpp => strContains cpp "tbl8_get" && strContains cpp "flag_get"
  | .error _ => false

#guard match checkX64Fns packMod_fns with
  | .ok (ni, nl) => ni > 0 && nl > 0
  | .error _ => false

theorem tbl8_get_wp (Γ : Env) (i : BitVec 32) (hi : i.toNat < TBL8_vals.length)
    (m : Mem 64) (Q : Post [i8]) (X : XPost)
    (hQ : Q (TBL8_vals[i.toNat]'hi, ()) m) :
    Func.wp Γ tbl8_get_body (i, ()) m Q X := by
  dsimp only [Func.wp, tbl8_get_body]
  c0_hstep
  have hi8 : i.toNat < 8 := by simpa using hi
  have hi64 : (i.setWidth 64).toNat < TBL8_vals.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hi
  refine TBL8_get_wp hi64 ?_
  c0_hsteps
  have h_el : TBL8_vals[(i.setWidth 64).toNat]'hi64 = TBL8_vals[i.toNat]'hi := by congr 1
  dsimp only [Arg.val]
  rw [h_el]
  exact hQ

theorem flag_get_wp (Γ : Env) (i : BitVec 32) (hi : i.toNat < FLAGS_vals.length)
    (m : Mem 64) (Q : Post [.bool]) (X : XPost)
    (hQ : Q (FLAGS_vals[i.toNat]'hi, ()) m) :
    Func.wp Γ flag_get_body (i, ()) m Q X := by
  dsimp only [Func.wp, flag_get_body]
  c0_hstep
  have hi4 : i.toNat < 4 := by simpa using hi
  have hi64 : (i.setWidth 64).toNat < FLAGS_vals.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hi
  refine FLAGS_get_wp hi64 ?_
  c0_hsteps
  have h_el : FLAGS_vals[(i.setWidth 64).toNat]'hi64 = FLAGS_vals[i.toNat]'hi := by congr 1
  dsimp only [Arg.val]
  rw [h_el]
  exact hQ

theorem flag_packed_get_simp (i : BitVec 64) (hi : i.toNat < FLAGS_vals.length) :
    ((FLAGS_packed >>> (i.toNat % 64)) &&& 1#64 != 0#64) =
      FLAGS_vals[i.toNat]'hi := by
  simp only [FLAGS_packed_get i hi]

theorem flag_packed_bit_grind (i : BitVec 64) (hi : i.toNat < FLAGS_vals.length) :
    ((FLAGS_packed >>> (i.toNat % 64)) &&& 1#64) =
      (if FLAGS_vals[i.toNat]'hi then 1#64 else 0#64) ∧
    FLAGS_vals.length = 4 := by
  refine ⟨by grind, by grind (ematch := 0)⟩

end PackedTables

/-! ## 3. Large `c0_rodata_blob!` (`Blob4K`, `U16Blob`, `U32Blob`, `U64Blob`) -/

section LargeBlobs
open scoped LeanQbe.T.FC

private def mkBa4k : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin 4096 => UInt8.ofNat ((i.1 * 17 + 5) % 256))

c0_rodata_blob! Blob4K mkBa4k
c0_rodata_blob! (ty := u16) U16Blob "3412cdab"
c0_rodata_blob! (ty := u32) U32Blob "01000000efbeadde11223344aabbccdd"
c0_rodata_blob! (ty := u64) U64Blob "0100000000000000efbeadde00000000"

#guard Blob4K.byteLen == 4096
#guard Blob4K.len == 4096
#guard Blob4K.read 0 == 5#8
#guard Blob4K.read 123 == BitVec.ofNat 8 ((123 * 17 + 5) % 256)
#guard Blob4K.read 4095 == BitVec.ofNat 8 ((4095 * 17 + 5) % 256)
#guard U16Blob.len == 2
#guard U16Blob.read 0 == 0x1234#16
#guard U16Blob.read 1 == 0xabcd#16
#guard U32Blob.len == 4
#guard U32Blob.read 0 == 0x00000001#32
#guard U32Blob.read 1 == 0xdeadbeef#32
#guard U32Blob.read 3 == 0xddccbbaa#32
#guard U64Blob.len == 2
#guard U64Blob.read 0 == 1#64
#guard U64Blob.read 1 == 0x00000000deadbeef#64

c0_decl! blobMod "
u8 blob_u8_sum2(u8 *p, u32 i) {
  return p[0] + p[i];
}
u32 blob_u32_read(u32 *p, u32 i) {
  return p[i];
}
u32 blob_u32_read_off(u32 *p, u32 off, u32 k) {
  return p[off + k];
}
"

theorem blob_u8_sum2_wf : Func.Wf blob_u8_sum2_body := by t_wf_reify
theorem blob_u32_read_wf : Func.Wf blob_u32_read_body := by t_wf_reify
theorem blob_u32_read_off_wf : Func.Wf blob_u32_read_off_body := by t_wf_reify

#guard match checkX64Fns blobMod_fns with
  | .ok (ni, nl) => ni > 0 && nl > 0
  | .error _ => false

theorem blob4k_u8_sum2_wp (Γ : Env) (p : BitVec 64) (i : BitVec 32)
    (hi : i.toNat < Blob4K.len) (bs : List UInt8) (hwf : Blob4K.TableWf bs)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (bytes p bs ⋆ R) m)
    (Q : Post [i8]) (X : XPost)
    (hQ : Q (Blob4K.read 0 + Blob4K.read i.toNat, ()) m) :
    Func.wp Γ blob_u8_sum2_body (p, i, ()) m Q X := by
  dsimp only [Func.wp, blob_u8_sum2_body]
  have hlen : bs.length = 4096 := hwf.length_eq
  have hlenBound : bs.length ≤ 2 ^ 64 := by omega
  have hiLen : i.toNat < 4096 := hi
  sym =>
    fsteps
    tactic =>
      simp +zetaDelta only [Blob4K.read_of_slice_zero hwf, Blob4K.read_of_slice hwf i.toNat hi]
      have hsum : ((Blob4K.read 0).setWidth 32 + (Blob4K.read i.toNat).setWidth 32).setWidth 8 =
          Blob4K.read 0 + Blob4K.read i.toNat := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth, BitVec.toNat_add]
      rw [hsum]
      exact hQ

theorem blob32_read_wp (Γ : Env) (p : BitVec 64) (i : BitVec 32)
    (hi : i.toNat < U32Blob.len) (bs : List UInt8) (hwf : U32Blob.TableWf bs)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (bytes p bs ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : Q (U32Blob.read i.toNat, ()) m) :
    Func.wp Γ blob_u32_read_body (p, i, ()) m Q X := by
  dsimp only [Func.wp, blob_u32_read_body]
  have hlen : bs.length = 16 := hwf.length_eq
  have hlenBound : bs.length ≤ 2 ^ 64 := by omega
  have hiLen : i.toNat < 4 := hi
  sym =>
    fsteps
    tactic =>
      simp +zetaDelta only [U32Blob.read_of_slice hwf i.toNat hi]
      exact hQ

theorem blob32_read_off_wp (Γ : Env) (p : BitVec 64) (off k : BitVec 32)
    (hoff : off.toNat + k.toNat < U32Blob.len)
    (hsum : off.toNat + k.toNat < 2 ^ 32)
    (bs : List UInt8) (hwf : U32Blob.TableWf bs)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (bytes p bs ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : Q (U32Blob.read (off.toNat + k.toNat), ()) m) :
    Func.wp Γ blob_u32_read_off_body (p, off, k, ()) m Q X := by
  dsimp only [Func.wp, blob_u32_read_off_body]
  have hlen : bs.length = 16 := hwf.length_eq
  have hlenBound : bs.length ≤ 2 ^ 64 := by omega
  have hoffLen : off.toNat + k.toNat < 4 := hoff
  have hlt : (off + k).toNat < 4 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum]; exact hoffLen
  sym =>
    fsteps
    tactic =>
      have hadd : (off + k).toNat = off.toNat + k.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum]
      simp +zetaDelta only [hadd, U32Blob.read_of_slice hwf (off.toNat + k.toNat) hoff]
      exact hQ

end LargeBlobs

/-! ## 4. Negative Diagnostics -/

section NegativeTests

#guard match lowerC0Str "u8 M[4] = {1, 2, 3, 4}; u8 f(void) { return 0; }" with
  | .error e => strContains e "mutable global array"
  | .ok _ => false

#guard match parseC0 "extern const u64 E[2] = {1, 2}; u64 f(void) { return 0; }" with
  | .error e => strContains e "extern"
  | .ok _ => false

#guard match parseC0 "inline static const u64 I[2] = {1, 2}; u64 f(void) { return 0; }" with
  | .error e => strContains e "inline"
  | .ok _ => false

#guard match parseC0 "static const u64 Z[0] = {}; u64 f(void) { return 0; }" with
  | .error _ => true
  | .ok _ => false

#guard match parseC0 "static const u8 D[2][2] = {1, 2, 3, 4}; u8 f(void) { return 0; }" with
  | .error _ => true
  | .ok _ => false

#guard match lowerC0Str "
  static const u64 BIG[17] = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16};
  u64 f(u32 i) { return BIG[i]; }" with
  | .error e => strContains e "exceeds limit"
  | .ok _ => false

#guard match lowerC0Str "
  static const u64 T[2] = {1, 2};
  u64 f(void) { return (u64)(&T); }" with
  | .error e => strContains e "address"
  | .ok _ => false

#guard match lowerC0Str "
  static const u64 T[2] = {1, 2};
  u64 f(void) { return (u64)(&T[0]); }" with
  | .error e => strContains e "address"
  | .ok _ => false

#guard match lowerC0Str "
  static const u64 T[2] = {1, 2};
  u64 f(void) { u64 *p = T; return p[0]; }" with
  | .error e => strContains e "decay to pointer"
  | .ok _ => false

#guard match lowerC0Str "
  static const u64 T[2] = {1, 2};
  u64 f(void) { return T[2]; }" with
  | .error e => strContains e "out of bounds"
  | .ok _ => false

#guard match lowerC0Str "
  static const u64 T[2] = {1, 2};
  u64 f(void) { return T[-1]; }" with
  | .error e => strContains e "out of bounds"
  | .ok _ => false

#guard match lowerC0Str "
  static const u8 T[4] = {1, 2, 3, 4};
  void f(void) { T[0] = 9; }" with
  | .error e => strContains e "read-only"
  | .ok _ => false

end NegativeTests

/-! ## 5. Axiom Cleanliness Checks -/

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``pow10_lookup_c_wf
    , ``pow10_const_c_wp
    , ``pow10_lookup_c_wp
    , ``pow10_add1_c_wp
    , ``tbl8_get_wp
    , ``flag_get_wp
    , ``flag_packed_get_simp
    , ``flag_packed_bit_grind
    , ``blob4k_u8_sum2_wp
    , ``blob32_read_wp
    , ``blob32_read_off_wp
    ]

end

end LeanQbeTest.T.C0ProtoConstTablesTest
