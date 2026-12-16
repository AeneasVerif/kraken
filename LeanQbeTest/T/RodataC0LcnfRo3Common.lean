/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rodata
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Frontend.C0
public import LeanQbe.T.LeanLCNF.Basic
public import LeanQbe.T.LeanLCNF.Lower1Fast
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Native.RoSpec
public import LeanQbe.T.Native.Arena
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Asm.Elf64
public import LeanQbe.T.AsmV2.Elf64Sound
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.LeanLCNF.Basic
meta import LeanQbe.T.LeanLCNF.Lower1Fast

/-!
# Arch-Free Shared Fixtures & SLRO `Func.wpRo` Specs for `RO-3` (C0 + LeanLCNF `.rodata`)

Shared, architecture-free fixtures and closed SLRO `Func.wpRo` proofs imported by both
`RodataC0LcnfRo3X64` and `RodataC0LcnfRo3Arm64`:
1. **C0 `static const` byte & word tables (`c0Ro3`):** 32-byte `K_BYTE_SBOX[32]` (`u8`) and
   20-word `K_WORD_SHA[20]` (`u32`, `> 16` entries & `> 64` bits), lowered via `elabC0Module
   (rodataTables := true)` onto `Expr.roAddr` + `Module.rodata`, with `&K_BYTE_SBOX[0]`,
   direct `K_WORD_SHA[iw]`, and `sizeof(...)`.
2. **LeanLCNF `Lower1.lowerModuleRo` persistent `m_rc = 0` `.rodata` (`lcnfRo3Mod`):**
   ASCII & multi-byte UTF-8 string literals (`"LeanQbe!"`, `"λ-QBE"`), alias `_closed_str`,
   boxed `UInt64` `_closed_box64`, and scalar-field `ctor` `_closed_pair`, lowered with
   `0` string startup allocations, `0` `rt->globals` slots, and `PROT_READ`-safe `inc`/`dec`.
-/

set_option autoImplicit false

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF

namespace LeanQbeTest.T.RodataC0LcnfRo3

/-! ## 1. C0 `static const` Byte & Word `.rodata` Fixture (`c0_ro_mix`) -/

local elab "c0_ro3_decl!" pfx:ident src:str : command =>
  elabC0Module (some pfx.getId) src.getString (forceExpose := true) (emitWf := true)
    (rodataTables := true)

c0_ro3_decl! c0Ro3 "
static const u8 K_BYTE_SBOX[32] = {
  0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5,
  0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
  0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0,
  0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0
};

static const u32 K_WORD_SHA[20] = {
  0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
  0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
  0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
  0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
  0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu
};

u64 c0_ro_mix(const u8 *buf, u64 len) {
  u8 b = buf[0];
  u64 i5 = (u64)(b & 31u);
  const u8 *sp = &K_BYTE_SBOX[0];
  u8 sb = sp[i5];
  u64 iw = (u64)(b & 15u);
  u32 w = K_WORD_SHA[iw];
  u64 sz = (u64)sizeof(K_BYTE_SBOX) + (u64)sizeof(K_WORD_SHA);
  return ((u64)w << 8) ^ (u64)sb ^ sz;
}
"

@[expose] public def kByteSboxList : List UInt8 :=
  [ 0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5
  , 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76
  , 0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0
  , 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0 ]

@[expose] public def kWordShaList : List UInt32 :=
  [ 0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5
  , 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5
  , 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3
  , 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174
  , 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc ]

@[expose] public def c0RoPackedBytes : List UInt8 :=
  K_BYTE_SBOX_rodata.evalBytes ++ K_WORD_SHA_rodata.evalBytes

@[expose] public def expectedC0Mix (b : UInt8) : BitVec 64 :=
  let sb : BitVec 64 := (BitVec.ofNat 8 (kByteSboxList.getD (b.toNat % 32) 0).toNat).setWidth 64
  let w : BitVec 64 := (BitVec.ofNat 32 (kWordShaList.getD (b.toNat % 16) 0).toNat).setWidth 64
  (w <<< 8) ^^^ sb ^^^ 112#64

@[expose] public def ro3Abi : NativeAbi :=
  { args := #[.ptr 0, .len 0], scratch := #[], outs := #[] }

@[expose] public def c0RoDom : NativeDom :=
  fun ins =>
    nativeArenaDom ro3Abi 64 ins &&
    decide (ins.size = 1) &&
    match ins[0]? with
    | some bs => decide (1 ≤ bs.length)
    | none => false

@[expose] public def c0RoPost : NativePost :=
  fun ins obs =>
    match ins[0]? with
    | some (b :: _) => obs.rc = expectedC0Mix b ∧ obs.outs = #[]
    | _ => False

@[expose] public def C0RoImgMatchesLayout (img : RoCodeImage) : Prop :=
  img.rodataList = c0RoPackedBytes ∧
  img.roEntry? "K_BYTE_SBOX" = some img.rodataOff ∧
  img.roEntry? "K_WORD_SHA" = some (img.rodataOff + 32)

@[expose] public def checkC0RoImgLayout (img : RoCodeImage) : Bool :=
  (img.rodataList == c0RoPackedBytes) &&
  (img.roEntry? "K_BYTE_SBOX" == some img.rodataOff) &&
  (img.roEntry? "K_WORD_SHA" == some (img.rodataOff + 32))

private theorem loadVal_c0Ro_sbox (p : BitVec 64) {i : Nat} (hi : i < 32) :
    loadVal (c0RoPackedBytes.At p) i8 (p + BitVec.ofNat 64 i) =
      some (BitVec.ofNat 8 (kByteSboxList.getD i 0).toNat) := by
  have hlen : c0RoPackedBytes.length ≤ 2 ^ 64 := by decide
  have h0 : (c0RoPackedBytes.At p).get? (p + BitVec.ofNat 64 i + BitVec.ofNat 64 0) =
      c0RoPackedBytes[i]? := by
    have hadd : p + BitVec.ofNat 64 i + BitVec.ofNat 64 0 = p + BitVec.ofNat 64 i := by
      simp
    rw [hadd]
    exact get?_At_idx c0RoPackedBytes p i (by omega) hlen
  unfold loadVal
  rw [mem_loadInt_def, mem_loadBytes_def]
  have hr : List.range (Ty.bytes i8) = [0] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, h0]
  have hcases : ∀ k : Fin 32,
      ((Option.map Int.ofBytes (List.mapM id [c0RoPackedBytes[k.val]?])).bind fun v =>
        some (ofBits (Ty.bits 8) (BitVec.ofInt 8 v))) =
        some (BitVec.ofNat 8 (kByteSboxList.getD k.val 0).toNat) := by decide
  exact hcases ⟨i, hi⟩

private theorem loadVal_c0Ro_sha (p : BitVec 64) {i : Nat} (hi : i < 16) :
    loadVal (c0RoPackedBytes.At p) i32 (p + 32#64 + BitVec.ofNat 64 (4 * i)) =
      some (BitVec.ofNat 32 (kWordShaList.getD i 0).toNat) := by
  have hlen : c0RoPackedBytes.length ≤ 2 ^ 64 := by decide
  have hbytes : ∀ (k : Nat), k < 4 →
      (c0RoPackedBytes.At p).get? (p + 32#64 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 k) =
        c0RoPackedBytes[32 + 4 * i + k]? := fun k hk => by
    have hadd : p + 32#64 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 k =
        p + BitVec.ofNat 64 (32 + 4 * i + k) := by
      rw [BitVec.add_assoc, BitVec.add_assoc]
      change p + (BitVec.ofNat 64 32 + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 k)) =
        p + BitVec.ofNat 64 (32 + 4 * i + k)
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 2; omega
    rw [hadd]
    exact get?_At_idx c0RoPackedBytes p (32 + 4 * i + k) (by omega) hlen
  unfold loadVal
  rw [mem_loadInt_def, mem_loadBytes_def]
  have hr : List.range (Ty.bytes i32) = [0, 1, 2, 3] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil,
    hbytes 0 (by omega), hbytes 1 (by omega), hbytes 2 (by omega), hbytes 3 (by omega)]
  have hcases : ∀ k : Fin 16,
      ((Option.map Int.ofBytes (List.mapM id [c0RoPackedBytes[32 + 4 * k.val]?,
          c0RoPackedBytes[32 + 4 * k.val + 1]?, c0RoPackedBytes[32 + 4 * k.val + 2]?,
          c0RoPackedBytes[32 + 4 * k.val + 3]?])).bind fun v =>
        some (ofBits (Ty.bits 32) (BitVec.ofInt 32 v))) =
      some (BitVec.ofNat 32 (kWordShaList.getD k.val 0).toNat) := by decide
  exact hcases ⟨i, hi⟩

private theorem loadVal_u8_head (ptr : BitVec 64) (b : UInt8) (bs : List UInt8)
    (hlen : (b :: bs).length ≤ 2 ^ 64) :
    loadVal ((b :: bs).At ptr) i8 ptr = some b.toBitVec := by
  have h0 : ((b :: bs).At ptr).get? (ptr + BitVec.ofNat 64 0) = some b :=
    get?_At_idx (b :: bs) ptr 0 (by simp) hlen
  unfold loadVal
  rw [mem_loadInt_def, mem_loadBytes_def]
  have hr : List.range (Ty.bytes i8) = [0] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, h0]
  change some (BitVec.ofInt 8 (Int.ofBytes [b])) = some b.toBitVec
  apply congrArg some
  apply BitVec.eq_of_toNat_eq
  simp [Int.ofBytes]

private theorem u8_and31_eq (b : UInt8) :
    (b.toBitVec.setWidth 32 &&& 31#32).setWidth 64 = BitVec.ofNat 64 (b.toNat % 32) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b.toNat < 256 := b.toFin.isLt
  have h31 : (31#32).toNat = 2 ^ 5 - 1 := rfl
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, h31, BitVec.toNat_ofNat,
    UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega),
    Nat.and_two_pow_sub_one_eq_mod]

private theorem u8_and15_shl2_eq (b : UInt8) :
    ((b.toBitVec.setWidth 32 &&& 15#32).setWidth 64 <<< 2) =
      BitVec.ofNat 64 (4 * (b.toNat % 16)) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b.toNat < 256 := b.toFin.isLt
  have h15 : (15#32).toNat = 2 ^ 4 - 1 := rfl
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_and, h15,
    BitVec.toNat_ofNat, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega),
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  omega

/-- Exact SLRO `Func.wpRo` proof of C0-compiled `c0_ro_mix` over any `ro : RoState` holding
`c0RoPackedBytes` at `roBase` with `K_BYTE_SBOX ↦ roBase` and `K_WORD_SHA ↦ roBase + 32`. -/
public theorem c0_ro_mix_wpRo {ro : RoState} {roBase : BitVec 64}
    (hm : ro.mem = c0RoPackedBytes.At roBase)
    (ha1 : ro.addr "K_BYTE_SBOX" = some roBase)
    (ha2 : ro.addr "K_WORD_SHA" = some (roBase + 32#64))
    (Γ : Env) (ptr len : BitVec 64) (b : UInt8) (bs : List UInt8)
    (hlen : (b :: bs).length ≤ 2 ^ 64)
    (hdisj : ro.mem.inter ((b :: bs).At ptr) = ∅) :
    Func.wpRo ro Γ c0_ro_mix_body (ptr, len, ()) ((b :: bs).At ptr)
      (fun rets m' => rets.1 = expectedC0Mix b ∧ m' = (b :: bs).At ptr)
      (fun _ _ _ _ => False) := by
  have hdisj' : ((b :: bs).At ptr).inter ro.mem = ∅ := Std.ExtHashMap.disjoint_symm hdisj
  dsimp only [Func.wpRo, c0_ro_mix_body, wpRo, Op.wp, OpCode.wp, vals, Arg.val, lift2]
  have hptr0 : ptr + 0#64 = ptr := BitVec.add_zero ptr
  have hloadB :
      loadVal (roLoadMem ro.mem ((b :: bs).At ptr)) i8 (ptr + 0#64) = some b.toBitVec := by
    rw [hptr0]
    exact loadVal_roLoadMem_of_mem (loadVal_u8_head ptr b bs hlen)
  refine ⟨b.toBitVec, hloadB, ?_⟩
  refine ⟨roBase, ha1, ?_⟩
  have hi5Lt : b.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  have hloadSb :
      loadVal (roLoadMem ro.mem ((b :: bs).At ptr)) i8
        (roBase + 0#64 + (b.toBitVec.setWidth 32 &&& 31#32).setWidth 64) =
      some (BitVec.ofNat 8 (kByteSboxList.getD (b.toNat % 32) 0).toNat) := by
    rw [BitVec.add_zero, u8_and31_eq b]
    have h1 := loadVal_c0Ro_sbox roBase hi5Lt
    rw [← hm] at h1
    exact loadVal_roLoadMem_of_ro hdisj' h1
  refine ⟨BitVec.ofNat 8 (kByteSboxList.getD (b.toNat % 32) 0).toNat, hloadSb, ?_⟩
  refine ⟨roBase + 32#64, ha2, ?_⟩
  have hiwLt : b.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have hloadW :
      loadVal (roLoadMem ro.mem ((b :: bs).At ptr)) i32
        (roBase + 32#64 + ((b.toBitVec.setWidth 32 &&& 15#32).setWidth 64 <<< 2)) =
      some (BitVec.ofNat 32 (kWordShaList.getD (b.toNat % 16) 0).toNat) := by
    rw [u8_and15_shl2_eq b]
    have h1 := loadVal_c0Ro_sha roBase hiwLt
    rw [← hm] at h1
    exact loadVal_roLoadMem_of_ro hdisj' h1
  refine ⟨BitVec.ofNat 32 (kWordShaList.getD (b.toNat % 16) 0).toNat, hloadW, ?_⟩
  refine ⟨?_, rfl⟩
  unfold expectedC0Mix
  have hsh8 : (BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64 = 8 := by decide
  have hsz : ((32 : BitVec 64) + 80) = 112#64 := by decide
  dsimp only
  rw [hsh8, hsz]

/-- Specialize `c0_ro_mix_wpRo` to any `RoCodeImage` matching `c0RoPackedBytes`. -/
public theorem c0_ro_mix_spec_of_roImg {img : RoCodeImage} {baseAddr : Int64}
    (hbytes : img.rodataList = c0RoPackedBytes)
    (he1 : img.roEntry? "K_BYTE_SBOX" = some img.rodataOff)
    (he2 : img.roEntry? "K_WORD_SHA" = some (img.rodataOff + 32))
    (ins : NativeInputs) (hdom : c0RoDom ins = true)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs ro3Abi.scratch)
    (m : Mem 64) (harena : (arenaMem inBufs ⋆ arenaMem scrBufs) m)
    (hdisj : (img.roMemAt baseAddr).inter m = ∅) :
    Func.specRo (img.roStateAt baseAddr) (fun _ _ _ _ _ _ _ => False) c0_ro_mix_body
      (nativeArgs inBufs scrBufs ro3Abi.args.toList) m
      (fun rets m' => ∃ outs, ArenaReadsOuts m' scrBufs ro3Abi.outs outs ∧
        c0RoPost ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) := by
  simp only [c0RoDom, Bool.and_eq_true, decide_eq_true_eq] at hdom
  have hdomA := hdom.1.1
  have hszIns : ins.size = 1 := hdom.1.2
  have hget0 : ins[0]? = some (ins[0]'(by omega)) := Array.getElem?_eq_getElem (by omega)
  cases hbs : ins[0]'(by omega) with
  | nil =>
    have h1 := hdom.2
    rw [hget0, hbs] at h1
    simp at h1
  | cons b rest =>
    have hlenIn : inBufs.length = 1 := hin.1.trans hszIns
    have hlenScr : scrBufs.length = 0 := hscr.1
    cases inBufs with
    | nil => simp at hlenIn
    | cons p0 inTail =>
      cases inTail with
      | cons _ _ => simp at hlenIn
      | nil =>
        cases scrBufs with
        | cons _ _ => simp at hlenScr
        | nil =>
          rcases p0 with ⟨ptr, buf⟩
          have hbufEq : buf = b :: rest := by
            have h0 := hin.2 0 (by omega)
            simpa [hbs] using h0
          subst hbufEq
          have hmEq : m = (b :: rest).At ptr := by
            have h1 : (Eq ((b :: rest).At ptr) ⋆ Std.ExtHashMap.emp ⋆ Std.ExtHashMap.emp) m := by
              simpa [arenaMem] using harena
            rw [Std.ExtHashMap.sep_emp, Std.ExtHashMap.sep_emp] at h1
            exact h1.symm
          subst hmEq
          have hlenBound : (b :: rest).length ≤ 2 ^ 64 := by
            have hx := NativeAbi.extra_of_guardDom hdomA
            have hlist : ins.toList = [b :: rest] := by
              apply List.ext_getElem
              · simp [hszIns]
              · intro i hi _
                have hi0 : i = 0 := by simp [hszIns] at hi; omega
                subst hi0; simpa using hbs
            simp [hlist] at hx
            simp only [List.length_cons]
            omega
          have ha1 : (img.roStateAt baseAddr).addr "K_BYTE_SBOX" =
              some (baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff) := by
            simp [RoCodeImage.roStateAt, he1]
          have ha2 : (img.roStateAt baseAddr).addr "K_WORD_SHA" =
              some ((baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff) + 32#64) := by
            simp only [RoCodeImage.roStateAt, he2, Option.map_some, Option.some.injEq]
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          have hmemRo : (img.roStateAt baseAddr).mem =
              c0RoPackedBytes.At (baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff) := by
            simp [RoCodeImage.roStateAt, RoCodeImage.roMemAt, hbytes]
          have hwp := c0_ro_mix_wpRo hmemRo ha1 ha2 (fun _ _ _ _ _ _ _ => False)
            ptr (BitVec.ofNat 64 (b :: rest).length) b rest hlenBound hdisj
          have hargsEq : nativeArgs [(ptr, b :: rest)] [] ro3Abi.args.toList =
              (ptr, BitVec.ofNat 64 (b :: rest).length, ()) := rfl
          rw [hargsEq]
          exact wpRo_mono
            (fun rets m' ⟨hrc, _⟩ =>
              ⟨#[], ArenaReadsOuts.empty, by simp [c0RoPost, hget0, hbs, hrc]⟩)
            (fun _ _ _ _ h => False.elim h) _ _ hwp

/-! ## 2. LeanLCNF `Lower1.lowerModuleRo` Persistent `m_rc = 0` `.rodata` Fixture -/

/-- Pure LeanLCNF module exercising:
* `_closed_str` returning ASCII string `"LeanQbe!"` (`m_rc = 0`, `m_tag = 249`, 48 B)
* inline multi-byte UTF-8 string literal `"λ-QBE"` (`m_rc = 0`, `m_tag = 249`, 40 B)
* `_closed_box64` returning persistent boxed `UInt64` `0xCAFEBABE12345678` (`m_rc = 0`, 16 B)
* `_closed_pair` returning persistent scalar `ctor(cidx=1, size=2, ssize=4)` (`m_rc = 0`, 32 B)
* `lcnf_ro_probe`: reads all 4 persistent `.rodata` objects AND runs `.inc` (`incRefRo`) with
  `0` external calls and `0` stores to `.rodata`
* `lcnf_ro_rc_probe`: additionally runs `.dec` (`decRefJRo`) on all 4 persistent `.rodata`
  objects for live ELF64 PIE/no-PIE hardware `PROT_READ` + `0`-alloc verification. -/
@[expose] public def lcnfRo3Mod : LcModule :=
  let closedStr : LcDecl :=
    { name := "_closed_str"
      params := []
      retTy := .object
      body := .let_ 1 .object (.lit (.str "LeanQbe!")) (.ret (.var 1)) }
  let closedBox64 : LcDecl :=
    { name := "_closed_box64"
      params := []
      retTy := .object
      body :=
        .let_ 1 .uint64 (.lit (.scalar 0xCAFEBABE12345678))
          (.let_ 2 .object (.box .uint64 1) (.ret (.var 2))) }
  let closedPair : LcDecl :=
    { name := "_closed_pair"
      params := []
      retTy := .object
      body :=
        .let_ 1 .tagged (.lit (.nat 10))
          (.let_ 2 .tagged (.lit (.nat 20))
            (.let_ 3 .uint32 (.lit (.scalar 0x42))
              (.let_ 4 .object
                (.ctor { name := "Pair", cidx := 1, size := 2, usize := 0, ssize := 4 }
                  [.var 1, .var 2])
                (.sset 4 2 0 3 .uint32 (.ret (.var 4)))))) }
  let probeBody (withDec : Bool) : LcCode :=
    let finish (k : LcCode) : LcCode :=
      if withDec then
        .dec 2 1 false (.dec 4 1 false (.dec 6 1 false (.dec 8 1 false k)))
      else k
    .let_ 2 .object (.fap "_closed_str" [])
      (.inc 2 1 false
        (.let_ 3 .tagged (.fap "String.length" [.var 2])
          (.let_ 4 .object (.lit (.str "λ-QBE"))
            (.inc 4 1 false
              (.let_ 5 .tagged (.fap "String.utf8ByteSize" [.var 4])
                (.let_ 6 .object (.fap "_closed_box64" [])
                  (.inc 6 1 false
                    (.let_ 7 .uint64 (.unbox 6)
                      (.let_ 8 .object (.fap "_closed_pair" [])
                        (.inc 8 1 false
                          (.let_ 9 .tagged (.oproj 0 8)
                            (.let_ 10 .tagged (.oproj 1 8)
                              (.let_ 11 .uint32 (.sproj 2 0 8)
                                (.let_ 12 .uint64 (.fap "UInt32.toUInt64" [.var 11])
                                  (.let_ 13 .uint64 (.fap "UInt64.add" [.var 1, .var 3])
                                    (.let_ 14 .uint64 (.fap "UInt64.add" [.var 13, .var 5])
                                      (.let_ 15 .uint64 (.fap "UInt64.add" [.var 14, .var 9])
                                        (.let_ 16 .uint64 (.fap "UInt64.add" [.var 15, .var 10])
                                          (.let_ 17 .uint64 (.fap "UInt64.add" [.var 16, .var 12])
                                            (.let_ 18 .uint64 (.fap "UInt64.xor" [.var 7, .var 17])
                                              (finish (.ret (.var 18)))))))))))))))))))))))
  let probeDecl : LcDecl :=
    { name := "lcnf_ro_probe"
      params := [{ id := 1, ty := .uint64 }]
      retTy := .uint64
      body := probeBody false }
  let rcProbeDecl : LcDecl :=
    { name := "lcnf_ro_rc_probe"
      params := [{ id := 1, ty := .uint64 }]
      retTy := .uint64
      body := probeBody true }
  { name := "Ro3Lcnf"
    roots := ["lcnf_ro_probe", "lcnf_ro_rc_probe"]
    decls := [closedStr, closedBox64, closedPair, probeDecl, rcProbeDecl]
    externs := []
    snaps := [] }

private meta def spliceRo3ArgK (tE : Lean.Expr) : {t : Ty} → Arg K t → Lean.Expr
  | _, .var idx =>
    Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.Arg.var) (Lean.mkConst ``LeanQbe.T.K) tE
      (Lean.mkNatLit idx)
  | t, .imm v =>
    Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.Arg.imm) (Lean.mkConst ``LeanQbe.T.K) tE (valToExpr t v)

private meta def spliceRo3TupArgK : (ts : List Ty) → Tup (Arg K) ts → Lean.Expr
  | [], () =>
    Lean.mkConst ``Unit.unit
  | t :: ts, (a, rest) =>
    let tE := tyToExpr t
    let aE := spliceRo3ArgK tE a
    let rE := spliceRo3TupArgK ts rest
    let argK := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Arg) (Lean.mkConst ``LeanQbe.T.K)
    let lhsTy := Lean.mkApp argK tE
    let rhsTy := LeanQbe.T.Notation.mkTupTy (Lean.mkConst ``LeanQbe.T.Ty) argK (ts.map tyToExpr)
    Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) lhsTy rhsTy aE rE

mutual
private meta partial def spliceRo3TFlat (rsE : Lean.Expr) {rs : List Ty} :
    TFlat rs → Except String Lean.Expr
  | .let_ (ts := ts) (@Op.mk _ _ sig code args) k => do
    let tyC := Lean.mkConst ``LeanQbe.T.Ty
    let tsE := LeanQbe.T.Notation.listLit tyC (ts.map tyToExpr)
    let sigE := LeanQbe.T.Notation.listLit tyC (sig.map tyToExpr)
    let codeE ← opCodeToExpr code
    let argsE := spliceRo3TupArgK sig args
    let opE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.Op.mk)
      #[Lean.mkConst ``LeanQbe.T.K, tsE, sigE, codeE, argsE]
    let kE ← spliceRo3TFlat rsE k
    pure <| Lean.mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.let_) #[rsE, tsE, opE, kE]
  | .roAddr sym k => do
    let kE ← spliceRo3TFlat rsE k
    pure <| Lean.mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.roAddr) #[rsE, Lean.mkStrLit sym, kE]
  | .fnAddr sym k => do
    let kE ← spliceRo3TFlat rsE k
    pure <| Lean.mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.fnAddr) #[rsE, Lean.mkStrLit sym, kE]
  | .load t a k => do
    let tE := tyToExpr t
    let aE := spliceRo3ArgK (tyToExpr i64) a
    let kE ← spliceRo3TFlat rsE k
    pure <| Lean.mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.load) #[rsE, tE, aE, kE]
  | .store (t := t) v a k => do
    let tE := tyToExpr t
    let vE := spliceRo3ArgK tE v
    let aE := spliceRo3ArgK (tyToExpr i64) a
    let kE ← spliceRo3TFlat rsE k
    pure <| Lean.mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.store) #[rsE, tE, vE, aE, kE]
  | .call f (as := as) bs (hint := hint) args k => do
    let tyC := Lean.mkConst ``LeanQbe.T.Ty
    let asE := LeanQbe.T.Notation.listLit tyC (as.map tyToExpr)
    let bsE := LeanQbe.T.Notation.listLit tyC (bs.map tyToExpr)
    let argsE := spliceRo3TupArgK as args
    let kE ← spliceRo3TFlat rsE k
    let hintE := match hint with
      | .auto => Lean.mkConst ``LeanQbe.T.InlineHint.auto
      | .inline => Lean.mkConst ``LeanQbe.T.InlineHint.inline
      | .noinline => Lean.mkConst ``LeanQbe.T.InlineHint.noinline
      | .alwaysInline => Lean.mkConst ``LeanQbe.T.InlineHint.alwaysInline
    pure <| Lean.mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.call)
      #[rsE, Lean.mkStrLit f, asE, bsE, argsE, kE, hintE]
  | .jnz c t e => do
    let cE := spliceRo3ArgK (tyToExpr .bool) c
    let tE ← spliceRo3TFlat rsE t
    let eE ← spliceRo3TFlat rsE e
    pure <| Lean.mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.jnz) #[rsE, cE, tE, eE]
  | .jump (ts := ts) j args => do
    let tyC := Lean.mkConst ``LeanQbe.T.Ty
    let tsE := LeanQbe.T.Notation.listLit tyC (ts.map tyToExpr)
    let argsE := spliceRo3TupArgK ts args
    pure <| Lean.mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.jump) #[rsE, tsE, Lean.mkNatLit j, argsE]
  | .ret vs =>
    pure <| Lean.mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.ret) #[rsE, spliceRo3TupArgK rs vs]
  | .exit f (as := as) args =>
    let tyC := Lean.mkConst ``LeanQbe.T.Ty
    let asE := LeanQbe.T.Notation.listLit tyC (as.map tyToExpr)
    pure <| Lean.mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.exit)
      #[rsE, Lean.mkStrLit f, asE, spliceRo3TupArgK as args]
  | .hlt => pure <| Lean.mkApp (Lean.mkConst ``LeanQbe.T.TFlat.hlt) rsE
  | .group (sig := sig) bodies k => do
    let tyC := Lean.mkConst ``LeanQbe.T.Ty
    let listTyC := Lean.mkApp (Lean.mkConst ``List [.zero]) tyC
    let sigE := LeanQbe.T.Notation.listLit listTyC
      (sig.map fun ts => LeanQbe.T.Notation.listLit tyC (ts.map tyToExpr))
    let bE ← spliceRo3TBlocks rsE bodies
    let kE ← spliceRo3TFlat rsE k
    pure <| Lean.mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.group) #[rsE, sigE, bE, kE]
  | .callTable _ _ _ _ _ => throw "callTable not expected in ro3 fixture"
  | .callInd _ _ _ _ => throw "callInd not expected in ro3 fixture"
  | .stackalloc _ _ _ _ _ => throw "stackalloc not expected in ro3 fixture"

private meta partial def spliceRo3TBlocks (rsE : Lean.Expr) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Except String Lean.Expr
  | _, .nil => pure <| Lean.mkApp (Lean.mkConst ``LeanQbe.T.TBlocks.nil) rsE
  | _, .cons (ts := ts) (sig := restSig) b bs => do
    let tyC := Lean.mkConst ``LeanQbe.T.Ty
    let listTyC := Lean.mkApp (Lean.mkConst ``List [.zero]) tyC
    let tsE := LeanQbe.T.Notation.listLit tyC (ts.map tyToExpr)
    let sigE := LeanQbe.T.Notation.listLit listTyC
      (restSig.map fun ts' => LeanQbe.T.Notation.listLit tyC (ts'.map tyToExpr))
    let bE ← spliceRo3TFlat rsE b
    let bsE ← spliceRo3TBlocks rsE bs
    pure <| Lean.mkAppN (Lean.mkConst ``LeanQbe.T.TBlocks.cons) #[rsE, tsE, sigE, bE, bsE]
end

private meta def spliceRo3TFlatFn (tf : Frontend.C0.TFlatFn) : Except String Lean.Expr := do
  let tyC := Lean.mkConst ``LeanQbe.T.Ty
  let asE := LeanQbe.T.Notation.listLit tyC (tf.as.map tyToExpr)
  let rsE := LeanQbe.T.Notation.listLit tyC (tf.rs.map tyToExpr)
  let flatE ← spliceRo3TFlat rsE tf.flat
  pure <| Lean.mkAppN (Lean.mkConst ``LeanQbe.T.Frontend.C0.TFlatFn.mk)
    #[Lean.mkStrLit tf.name, asE, rsE, flatE]

local elab "splice_ro3_lcnf!" : command => do
  let closedStr : LcDecl :=
    { name := "_closed_str"
      params := []
      retTy := .object
      body := .let_ 1 .object (.lit (.str "LeanQbe!")) (.ret (.var 1)) }
  let closedBox64 : LcDecl :=
    { name := "_closed_box64"
      params := []
      retTy := .object
      body :=
        .let_ 1 .uint64 (.lit (.scalar 0xCAFEBABE12345678))
          (.let_ 2 .object (.box .uint64 1) (.ret (.var 2))) }
  let closedPair : LcDecl :=
    { name := "_closed_pair"
      params := []
      retTy := .object
      body :=
        .let_ 1 .tagged (.lit (.nat 10))
          (.let_ 2 .tagged (.lit (.nat 20))
            (.let_ 3 .uint32 (.lit (.scalar 0x42))
              (.let_ 4 .object
                (.ctor { name := "Pair", cidx := 1, size := 2, usize := 0, ssize := 4 }
                  [.var 1, .var 2])
                (.sset 4 2 0 3 .uint32 (.ret (.var 4)))))) }
  let probeBody (withDec : Bool) : LcCode :=
    let finish (k : LcCode) : LcCode :=
      if withDec then
        .dec 2 1 false (.dec 4 1 false (.dec 6 1 false (.dec 8 1 false k)))
      else k
    .let_ 2 .object (.fap "_closed_str" [])
      (.inc 2 1 false
        (.let_ 3 .tagged (.fap "String.length" [.var 2])
          (.let_ 4 .object (.lit (.str "λ-QBE"))
            (.inc 4 1 false
              (.let_ 5 .tagged (.fap "String.utf8ByteSize" [.var 4])
                (.let_ 6 .object (.fap "_closed_box64" [])
                  (.inc 6 1 false
                    (.let_ 7 .uint64 (.unbox 6)
                      (.let_ 8 .object (.fap "_closed_pair" [])
                        (.inc 8 1 false
                          (.let_ 9 .tagged (.oproj 0 8)
                            (.let_ 10 .tagged (.oproj 1 8)
                              (.let_ 11 .uint32 (.sproj 2 0 8)
                                (.let_ 12 .uint64 (.fap "UInt32.toUInt64" [.var 11])
                                  (.let_ 13 .uint64 (.fap "UInt64.add" [.var 1, .var 3])
                                    (.let_ 14 .uint64 (.fap "UInt64.add" [.var 13, .var 5])
                                      (.let_ 15 .uint64 (.fap "UInt64.add" [.var 14, .var 9])
                                        (.let_ 16 .uint64 (.fap "UInt64.add" [.var 15, .var 10])
                                          (.let_ 17 .uint64 (.fap "UInt64.add" [.var 16, .var 12])
                                            (.let_ 18 .uint64 (.fap "UInt64.xor" [.var 7, .var 17])
                                              (finish (.ret (.var 18)))))))))))))))))))))))
  let m : LcModule :=
    { name := "Ro3Lcnf"
      roots := ["lcnf_ro_probe", "lcnf_ro_rc_probe"]
      decls := [closedStr, closedBox64, closedPair,
        { name := "lcnf_ro_probe", params := [{ id := 1, ty := .uint64 }],
          retTy := .uint64, body := probeBody false },
        { name := "lcnf_ro_rc_probe", params := [{ id := 1, ty := .uint64 }],
          retTy := .uint64, body := probeBody true }]
      externs := []
      snaps := [] }
  let res ← match lowerModuleRo m with
    | .ok r => pure r
    | .error e => throwError "lowerModuleRo lcnfRo3Mod failed: {e}"
  let ns ← Lean.getCurrNamespace
  let tfListEs ← res.fns.mapM fun tf => do
    match spliceRo3TFlatFn tf with
    | .ok e => pure e
    | .error e => throwError "spliceRo3TFlatFn failed: {e}"
  let tfTy := Lean.mkConst ``LeanQbe.T.Frontend.C0.TFlatFn
  let fnsE := LeanQbe.T.Notation.listLit tfTy tfListEs
  let rdTy := Lean.mkConst ``LeanQbe.T.RodataDef
  let roE := LeanQbe.T.Notation.listLit rdTy (res.rodata.map rodataDefToExpr)
  let packedBytes := (res.rodata.map RodataDef.evalBytes).flatten
  let u8Ty := Lean.mkConst ``UInt8
  let packedE := LeanQbe.T.Notation.listLit u8Ty (packedBytes.map fun b =>
    Lean.mkApp (Lean.mkConst ``UInt8.ofNat) (Lean.mkNatLit b.toNat))
  let resE := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.LeanLCNF.LoweredRoResult.mk)
    fnsE roE (Lean.mkNatLit res.globalSlotsUsed)
  Lean.Elab.Command.liftCoreM <|
    addExposedDecl (ns ++ `lcnfRo3Res) (Lean.mkConst ``LeanQbe.T.LeanLCNF.LoweredRoResult)
      resE (forceExpose := true)
  Lean.Elab.Command.liftCoreM <|
    addExposedDecl (ns ++ `lcnfRoDefs) (Lean.mkApp (Lean.mkConst ``List [.zero]) rdTy)
      roE (forceExpose := true)
  Lean.Elab.Command.liftCoreM <|
    addExposedDecl (ns ++ `lcnfRoPackedBytes) (Lean.mkApp (Lean.mkConst ``List [.zero]) u8Ty)
      packedE (forceExpose := true)
  let some probeE := tfListEs[3]? | throwError "missing probe fn"
  let some rcProbeE := tfListEs[4]? | throwError "missing rc probe fn"
  Lean.Elab.Command.liftCoreM <|
    addExposedDecl (ns ++ `lcnfRoProbeFlatFn) tfTy probeE (forceExpose := true)
  Lean.Elab.Command.liftCoreM <|
    addExposedDecl (ns ++ `lcnfRoRcProbeFlatFn) tfTy rcProbeE (forceExpose := true)

splice_ro3_lcnf!

public theorem lcnfRo3_lower_ok : lowerModuleRo lcnfRo3Mod = .ok lcnfRo3Res := by
  c0_kernel_rfl

/-- Zero dynamic `rt->globals` slots are consumed by `lcnfRo3Mod` (all strings and scalar
closed constants live directly in persistent `m_rc = 0` `.rodata`). -/
public theorem lcnfRo3_zero_globals : lcnfRo3Res.globalSlotsUsed = 0 := rfl

public theorem lcnfRoDefs_eq_res : lcnfRo3Res.rodata = lcnfRoDefs := rfl

/-- Every emitted LeanLCNF `.rodata` object is 8-byte aligned and persistent (`m_rc = 0`,
first 4 bytes all zero). -/
public theorem lcnfRoDefs_all_persistent_m_rc_zero :
    lcnfRoDefs.length = 4 ∧
    lcnfRoDefs.all (fun d => d.align == 8 && d.evalBytes.take 4 == [0, 0, 0, 0]) = true := by
  decide

public theorem lcnfRoProbeFlatFn_eq_res :
    lcnfRo3Res.fns[3]? = some lcnfRoProbeFlatFn := rfl

public theorem lcnfRoRcProbeFlatFn_eq_res :
    lcnfRo3Res.fns[4]? = some lcnfRoRcProbeFlatFn := rfl

@[expose] public def lcnfRoProbeFn : Fn :=
  ⟨"l_lcnf_ro_probe", [i64, i64], [i64], denoteFunc (as := [i64, i64]) lcnfRoProbeFlatFn.flat⟩

@[expose] public def lcnfRoRcProbeFn : Fn :=
  ⟨"l_lcnf_ro_rc_probe", [i64, i64], [i64], denoteFunc (as := [i64, i64]) lcnfRoRcProbeFlatFn.flat⟩

public theorem lcnfRoProbeFn_eq : lcnfRoProbeFlatFn.toFn = lcnfRoProbeFn := rfl

public theorem lcnfRoRcProbeFn_eq : lcnfRoRcProbeFlatFn.toFn = lcnfRoRcProbeFn := rfl

public theorem lcnfRoProbe_wf : lcnfRoProbeFn.Wf := by
  rw [← lcnfRoProbeFn_eq]; exact lcnfRoProbeFlatFn.toFn_wf

public theorem lcnfRoRcProbe_wf : lcnfRoRcProbeFn.Wf := by
  rw [← lcnfRoRcProbeFn_eq]; exact lcnfRoRcProbeFlatFn.toFn_wf

mutual
/-- Check that a `TFlat` tree contains ZERO calls to `sym`. -/
@[expose] public def tflatNoCall (sym : Sym) : ∀ {rs : List Ty}, TFlat rs → Bool
  | _, .let_ _ k | _, .roAddr _ k | _, .fnAddr _ k | _, .load _ _ k | _, .store _ _ k =>
      tflatNoCall sym k
  | _, .call f _ _ k _ => f != sym && tflatNoCall sym k
  | _, .callTable tbl _ _ _ k => !tbl.targets.contains sym && tflatNoCall sym k
  | _, .callInd .. => false
  | _, .stackalloc _ _ _ body k => tflatNoCall sym body && tflatNoCall sym k
  | _, .jnz _ t e => tflatNoCall sym t && tflatNoCall sym e
  | _, .jump _ _ | _, .ret _ | _, .exit _ _ | _, .hlt => true
  | _, .group bs k => tblocksNoCall sym bs && tflatNoCall sym k

/-- Check that a `TBlocks` list contains ZERO calls to `sym`. -/
@[expose] public def tblocksNoCall (sym : Sym) :
    ∀ {rs : List Ty} {sig : List (List Ty)}, TBlocks rs sig → Bool
  | _, _, .nil => true
  | _, _, .cons b bs => tflatNoCall sym b && tblocksNoCall sym bs
end

/-- **Zero String Startup Allocations (`<= std3`):** NONE of the lowered `lcnfRo3Res` functions
call `lcnf_str_alloc`, `lcnf_alloc`, or `lcnf_mark_persistent`. -/
public theorem lcnfRo3_zero_string_allocs :
    lcnfRo3Res.fns.all (fun f =>
      tflatNoCall "lcnf_str_alloc" f.flat &&
      tflatNoCall "lcnf_alloc" f.flat &&
      tflatNoCall "lcnf_mark_persistent" f.flat) = true := by
  decide +kernel

public theorem lcnfRoPackedBytes_eq :
    (lcnfRoDefs.map RodataDef.evalBytes).flatten = lcnfRoPackedBytes := by
  decide +kernel

/-- Pure functional specification for `lcnf_ro_probe(rt, x)`:
`0xCAFEBABE12345678 ^^^ (x + 17 + 13 + 21 + 41 + 0x42)` where `17 = box(8)` (`"LeanQbe!".length`),
`13 = box(6)` (`"λ-QBE".utf8ByteSize`), `21 = box(10)`, `41 = box(20)`, `0x42 = sproj 2 0`. -/
@[expose] public def expectedLcnfProbe (x : BitVec 64) : BitVec 64 :=
  0xCAFEBABE12345678#64 ^^^ (x + 17#64 + 13#64 + 21#64 + 41#64 + 0x42#64)

@[expose] public def lcnfRoDom : NativeDom :=
  fun ins =>
    nativeArenaDom ro3Abi 64 ins &&
    decide (ins.size = 1)

@[expose] public def lcnfRoPost : NativePost :=
  fun ins obs =>
    match ins[0]? with
    | some bs => obs.rc = expectedLcnfProbe (BitVec.ofNat 64 bs.length) ∧ obs.outs = #[]
    | none => False

@[expose] public def LcnfRoImgMatchesLayout (img : RoCodeImage) : Prop :=
  img.rodataList = lcnfRoPackedBytes ∧
  img.roEntry? "lcnf_ro_str_0" = some img.rodataOff ∧
  img.roEntry? "lcnf_ro_str_1" = some (img.rodataOff + 48) ∧
  img.roEntry? "lcnf_ro_closed_l__closed_box64" = some (img.rodataOff + 88) ∧
  img.roEntry? "lcnf_ro_closed_l__closed_pair" = some (img.rodataOff + 104)

@[expose] public def checkLcnfRoImgLayout (img : RoCodeImage) : Bool :=
  (img.rodataList == lcnfRoPackedBytes) &&
  (img.roEntry? "lcnf_ro_str_0" == some img.rodataOff) &&
  (img.roEntry? "lcnf_ro_str_1" == some (img.rodataOff + 48)) &&
  (img.roEntry? "lcnf_ro_closed_l__closed_box64" == some (img.rodataOff + 88)) &&
  (img.roEntry? "lcnf_ro_closed_l__closed_pair" == some (img.rodataOff + 104))

private theorem loadVal_lcnfRo_i32 (p : BitVec 64) (off : Nat) (v : BitVec 32)
    (hok : off + 4 ≤ lcnfRoPackedBytes.length)
    (hval : ((Option.map Int.ofBytes (List.mapM id [lcnfRoPackedBytes[off + 0]?,
        lcnfRoPackedBytes[off + 1]?, lcnfRoPackedBytes[off + 2]?,
        lcnfRoPackedBytes[off + 3]?])).bind fun x =>
        some (ofBits (Ty.bits 32) (BitVec.ofInt 32 x))) = some v) :
    loadVal (lcnfRoPackedBytes.At p) i32 (p + BitVec.ofNat 64 off) = some v := by
  have hlen : lcnfRoPackedBytes.length ≤ 2 ^ 64 := by decide +kernel
  have hbytes : ∀ k : Nat, k < 4 →
      (lcnfRoPackedBytes.At p).get? (p + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
        lcnfRoPackedBytes[off + k]? := fun k hk => by
    have hadd : p + BitVec.ofNat 64 off + BitVec.ofNat 64 k = p + BitVec.ofNat 64 (off + k) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd]
    exact get?_At_idx lcnfRoPackedBytes p (off + k) (by omega) hlen
  unfold loadVal
  rw [mem_loadInt_def, mem_loadBytes_def]
  have hr : List.range (Ty.bytes i32) = [0, 1, 2, 3] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil,
    hbytes 0 (by omega), hbytes 1 (by omega), hbytes 2 (by omega), hbytes 3 (by omega)]
  exact hval

private theorem loadVal_lcnfRo_i64 (p : BitVec 64) (off : Nat) (v : BitVec 64)
    (hok : off + 8 ≤ lcnfRoPackedBytes.length)
    (hval : ((Option.map Int.ofBytes (List.mapM id [lcnfRoPackedBytes[off + 0]?,
        lcnfRoPackedBytes[off + 1]?, lcnfRoPackedBytes[off + 2]?,
        lcnfRoPackedBytes[off + 3]?, lcnfRoPackedBytes[off + 4]?,
        lcnfRoPackedBytes[off + 5]?, lcnfRoPackedBytes[off + 6]?,
        lcnfRoPackedBytes[off + 7]?])).bind fun x =>
        some (ofBits (Ty.bits 64) (BitVec.ofInt 64 x))) = some v) :
    loadVal (lcnfRoPackedBytes.At p) i64 (p + BitVec.ofNat 64 off) = some v := by
  have hlen : lcnfRoPackedBytes.length ≤ 2 ^ 64 := by decide +kernel
  have hbytes : ∀ k : Nat, k < 8 →
      (lcnfRoPackedBytes.At p).get? (p + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
        lcnfRoPackedBytes[off + k]? := fun k hk => by
    have hadd : p + BitVec.ofNat 64 off + BitVec.ofNat 64 k = p + BitVec.ofNat 64 (off + k) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd]
    exact get?_At_idx lcnfRoPackedBytes p (off + k) (by omega) hlen
  unfold loadVal
  rw [mem_loadInt_def, mem_loadBytes_def]
  have hr : List.range (Ty.bytes i64) = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil,
    hbytes 0 (by omega), hbytes 1 (by omega), hbytes 2 (by omega), hbytes 3 (by omega),
    hbytes 4 (by omega), hbytes 5 (by omega), hbytes 6 (by omega), hbytes 7 (by omega)]
  exact hval

private theorem bv_add_ofNat_assoc (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem wpRo_denote_roAddr {ro : RoState} {Γ : Env} {rs : List Ty}
    {Q : Post rs} {X : XPost} {sym : Sym} {k : TFlat rs}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)} {m : Mem 64}
    (p : BitVec 64) (hp : ro.addr sym = some p)
    (hk : wpRo ro Γ Q X (denote Val Cont k (⟨i64, p⟩ :: vs) ls) m) :
    wpRo ro Γ Q X (denote Val Cont (.roAddr sym k) vs ls) m :=
  ⟨p, hp, hk⟩

private theorem wpRo_denote_load_var {ro : RoState} {Γ : Env} {rs : List Ty}
    {Q : Post rs} {X : XPost} {t : Ty} {idx : Nat} {k : TFlat rs}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)} {m : Mem 64}
    (p : BitVec 64) (ha : denoteArg vs (.var (t := i64) idx) = some (@Arg.var Val i64 p))
    (v : Val t) (hld : loadVal (roLoadMem ro.mem m) t p = some v)
    (hk : wpRo ro Γ Q X (denote Val Cont k (⟨t, v⟩ :: vs) ls) m) :
    wpRo ro Γ Q X (denote Val Cont (.load t (.var idx) k) vs ls) m := by
  dsimp only [denote]; rw [ha]; exact ⟨v, hld, hk⟩

private theorem wpRo_denote_let1 {ro : RoState} {Γ : Env} {rs : List Ty}
    {Q : Post rs} {X : XPost} {rTy : Ty} {sig : List Ty} {code : OpCode sig [rTy]}
    {args : Tup (Arg K) sig} {k : TFlat rs}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)} {m : Mem 64}
    (args' : Tup (Arg Val) sig) (ha : denoteArgs vs args = some args')
    (res : Val rTy) (hop : ∀ P : Tup Val [rTy] → Prop, P (res, ()) → code.wp (vals args') P)
    (hk : wpRo ro Γ Q X (denote Val Cont k (⟨rTy, res⟩ :: vs) ls) m) :
    wpRo ro Γ Q X (denote Val Cont (.let_ (ts := [rTy]) ⟨code, args⟩ k) vs ls) m := by
  dsimp only [denote]; rw [ha]
  exact hop _ hk

private theorem wpRo_denote_incRefRo_zero {ro : RoState} {Γ : Env} {rs : List Ty}
    {Q : Post rs} {X : XPost} {blk tBr : TFlat rs} {cond : Arg K .bool}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)} {m : Mem 64}
    (hc : denoteArg vs cond = some (.var false))
    (hk : ∀ (J : Cont []), wpRo ro Γ Q X (denote Val Cont blk vs (⟨[], J⟩ :: ls)) m) :
    wpRo ro Γ Q X
      (denote Val Cont
        (.group (sig := [[]]) (.cons blk .nil) (.jnz cond tBr (.jump (ts := []) 0 ())))
        vs ls) m := by
  intro Js hcl
  dsimp only [denote]
  rw [hc]
  dsimp only [wpRo, Arg.val]
  constructor
  · intro h; cases h
  · intro _
    dsimp only [denote, lookupL, listGet?, castListTy, denoteArgs, pushTup, wpRo]
    exact hcl.1 () m (hk Js.1)

private theorem wpRo_denote_ret1 {ro : RoState} {Γ : Env} {rTy : Ty}
    {Q : Post [rTy]} {X : XPost} {a : Arg K rTy}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)} {m : Mem 64}
    (v : Val rTy) (ha : denoteArgs (ts := [rTy]) vs (a, ()) = some (@Arg.var Val rTy v, ()))
    (hQ : Q (v, ()) m) :
    wpRo ro Γ Q X (denote Val Cont (.ret (a, ())) vs ls) m := by
  dsimp only [denote]; rw [ha]; exact hQ

/-- Exact SLRO `Func.wpRo` proof of `lcnfRoProbeFn` (generated by `Lower1.lowerModuleRo`) over
any `ro : RoState` holding `lcnfRoPackedBytes` at `roBase` and any disjoint mutable memory `m`.
Because all 4 persistent `.rodata` objects have `m_rc = 0`, all 4 `incRefRo` joins take the
store-free branch — zero writes to `.rodata` and zero mutations to `m`. -/
public theorem lcnfRoProbe_wpRo {ro : RoState} {roBase : BitVec 64}
    (hm : ro.mem = lcnfRoPackedBytes.At roBase)
    (ha0 : ro.addr "lcnf_ro_str_0" = some roBase)
    (ha1 : ro.addr "lcnf_ro_str_1" = some (roBase + 48#64))
    (ha2 : ro.addr "lcnf_ro_closed_l__closed_box64" = some (roBase + 88#64))
    (ha3 : ro.addr "lcnf_ro_closed_l__closed_pair" = some (roBase + 104#64))
    (Γ : Env) (rt x : BitVec 64) (m : Mem 64)
    (hdisj : ro.mem.inter m = ∅) :
    Func.wpRo ro Γ lcnfRoProbeFn.body (rt, x, ()) m
      (fun rets m' => rets.1 = expectedLcnfProbe x ∧ m' = m)
      (fun _ _ _ _ => False) := by
  have hdisj' : m.inter ro.mem = ∅ := Std.ExtHashMap.disjoint_symm hdisj
  have hLd32 : ∀ (off : Nat) (v : BitVec 32), off + 4 ≤ lcnfRoPackedBytes.length →
      ((Option.map Int.ofBytes (List.mapM id [lcnfRoPackedBytes[off + 0]?,
          lcnfRoPackedBytes[off + 1]?, lcnfRoPackedBytes[off + 2]?,
          lcnfRoPackedBytes[off + 3]?])).bind fun x =>
          some (ofBits (Ty.bits 32) (BitVec.ofInt 32 x))) = some v →
      loadVal (roLoadMem ro.mem m) i32 (roBase + BitVec.ofNat 64 off) = some v := by
    intro off v hok hv
    have h1 := loadVal_lcnfRo_i32 roBase off v hok hv
    rw [← hm] at h1
    exact loadVal_roLoadMem_of_ro hdisj' h1
  have hLd64 : ∀ (off : Nat) (v : BitVec 64), off + 8 ≤ lcnfRoPackedBytes.length →
      ((Option.map Int.ofBytes (List.mapM id [lcnfRoPackedBytes[off + 0]?,
          lcnfRoPackedBytes[off + 1]?, lcnfRoPackedBytes[off + 2]?,
          lcnfRoPackedBytes[off + 3]?, lcnfRoPackedBytes[off + 4]?,
          lcnfRoPackedBytes[off + 5]?, lcnfRoPackedBytes[off + 6]?,
          lcnfRoPackedBytes[off + 7]?])).bind fun x =>
          some (ofBits (Ty.bits 64) (BitVec.ofInt 64 x))) = some v →
      loadVal (roLoadMem ro.mem m) i64 (roBase + BitVec.ofNat 64 off) = some v := by
    intro off v hok hv
    have h1 := loadVal_lcnfRo_i64 roBase off v hok hv
    rw [← hm] at h1
    exact loadVal_roLoadMem_of_ro hdisj' h1
  have hrc0 : loadVal (roLoadMem ro.mem m) i32 roBase = some 0#32 := by
    simpa using hLd32 0 0#32 (by decide +kernel) (by decide +kernel)
  have hlen0 : loadVal (roLoadMem ro.mem m) i64 (roBase + 24#64) = some 8#64 :=
    hLd64 24 8#64 (by decide +kernel) (by decide +kernel)
  have hrc1 : loadVal (roLoadMem ro.mem m) i32 (roBase + 48#64) = some 0#32 :=
    hLd32 48 0#32 (by decide +kernel) (by decide +kernel)
  have hsz1 : loadVal (roLoadMem ro.mem m) i64 (roBase + 48#64 + 8#64) = some 7#64 := by
    rw [bv_add_ofNat_assoc roBase 48 8]
    exact hLd64 56 7#64 (by decide +kernel) (by decide +kernel)
  have hrc2 : loadVal (roLoadMem ro.mem m) i32 (roBase + 88#64) = some 0#32 :=
    hLd32 88 0#32 (by decide +kernel) (by decide +kernel)
  have hbox2 : loadVal (roLoadMem ro.mem m) i64 (roBase + 88#64 + 8#64) =
      some 0xCAFEBABE12345678#64 := by
    rw [bv_add_ofNat_assoc roBase 88 8]
    exact hLd64 96 0xCAFEBABE12345678#64 (by decide +kernel) (by decide +kernel)
  have hrc3 : loadVal (roLoadMem ro.mem m) i32 (roBase + 104#64) = some 0#32 :=
    hLd32 104 0#32 (by decide +kernel) (by decide +kernel)
  have hp0 : loadVal (roLoadMem ro.mem m) i64 (roBase + 104#64 + 8#64) = some 21#64 := by
    rw [bv_add_ofNat_assoc roBase 104 8]
    exact hLd64 112 21#64 (by decide +kernel) (by decide +kernel)
  have hp1 : loadVal (roLoadMem ro.mem m) i64 (roBase + 104#64 + 16#64) = some 41#64 := by
    rw [bv_add_ofNat_assoc roBase 104 16]
    exact hLd64 120 41#64 (by decide +kernel) (by decide +kernel)
  have hs3 : loadVal (roLoadMem ro.mem m) i32 (roBase + 104#64 + 24#64) = some 0x42#32 := by
    rw [bv_add_ofNat_assoc roBase 104 24]
    exact hLd32 128 0x42#32 (by decide +kernel) (by decide +kernel)
  dsimp only [Func.wpRo, lcnfRoProbeFn, lcnfRoProbeFlatFn, denoteFunc, pushTup]
  -- 1. roAddr lcnf_ro_str_0 + incRefRo (m_rc = 0 -> store-free false branch!)
  refine wpRo_denote_roAddr roBase ha0 ?_
  refine wpRo_denote_load_var roBase rfl 0#32 hrc0 ?_
  refine wpRo_denote_let1 (.var 0#32, .imm 0#32, ()) rfl false (fun _ h => h) ?_
  refine wpRo_denote_incRefRo_zero rfl fun _ => ?_
  -- 2. String.length ("LeanQbe!") -> roBase + 24 -> 8 -> boxSmall (shl 1, or 1) -> 17
  refine wpRo_denote_let1 (.var roBase, .imm 24#64, ()) rfl (roBase + 24#64) (fun _ h => h) ?_
  refine wpRo_denote_load_var (roBase + 24#64) rfl 8#64 hlen0 ?_
  refine wpRo_denote_let1 (.var 8#64, .imm 1#64, ()) rfl 16#64 (fun _ h => h) ?_
  refine wpRo_denote_let1 (.var 16#64, .imm 1#64, ()) rfl 17#64 (fun _ h => h) ?_
  -- 3. roAddr lcnf_ro_str_1 + incRefRo (m_rc = 0)
  refine wpRo_denote_roAddr (roBase + 48#64) ha1 ?_
  refine wpRo_denote_load_var (roBase + 48#64) rfl 0#32 hrc1 ?_
  refine wpRo_denote_let1 (.var 0#32, .imm 0#32, ()) rfl false (fun _ h => h) ?_
  refine wpRo_denote_incRefRo_zero rfl fun _ => ?_
  -- 4. String.utf8ByteSize ("λ-QBE") -> (roBase + 48) + 8 -> 7 -> sub 1 -> boxSmall -> 13
  refine wpRo_denote_let1 (.var (roBase + 48#64), .imm 8#64, ()) rfl (roBase + 48#64 + 8#64)
    (fun _ h => h) ?_
  refine wpRo_denote_load_var (roBase + 48#64 + 8#64) rfl 7#64 hsz1 ?_
  refine wpRo_denote_let1 (.var 7#64, .imm 1#64, ()) rfl 6#64 (fun _ h => h) ?_
  refine wpRo_denote_let1 (.var 6#64, .imm 1#64, ()) rfl 12#64 (fun _ h => h) ?_
  refine wpRo_denote_let1 (.var 12#64, .imm 1#64, ()) rfl 13#64 (fun _ h => h) ?_
  -- 5. roAddr lcnf_ro_closed_l__closed_box64 + incRefRo (m_rc = 0)
  refine wpRo_denote_roAddr (roBase + 88#64) ha2 ?_
  refine wpRo_denote_load_var (roBase + 88#64) rfl 0#32 hrc2 ?_
  refine wpRo_denote_let1 (.var 0#32, .imm 0#32, ()) rfl false (fun _ h => h) ?_
  refine wpRo_denote_incRefRo_zero rfl fun _ => ?_
  -- 6. unbox -> (roBase + 88) + 8 -> 0xCAFEBABE12345678
  refine wpRo_denote_let1 (.var (roBase + 88#64), .imm 8#64, ()) rfl (roBase + 88#64 + 8#64)
    (fun _ h => h) ?_
  refine wpRo_denote_load_var (roBase + 88#64 + 8#64) rfl 0xCAFEBABE12345678#64 hbox2 ?_
  -- 7. roAddr lcnf_ro_closed_l__closed_pair + incRefRo (m_rc = 0)
  refine wpRo_denote_roAddr (roBase + 104#64) ha3 ?_
  refine wpRo_denote_load_var (roBase + 104#64) rfl 0#32 hrc3 ?_
  refine wpRo_denote_let1 (.var 0#32, .imm 0#32, ()) rfl false (fun _ h => h) ?_
  refine wpRo_denote_incRefRo_zero rfl fun _ => ?_
  -- 8. oproj 0 (21), oproj 1 (41), sproj 2 0 (0x42), zext 32->64, 5 adds, xor, ret
  refine wpRo_denote_let1 (.var (roBase + 104#64), .imm 8#64, ()) rfl (roBase + 104#64 + 8#64)
    (fun _ h => h) ?_
  refine wpRo_denote_load_var (roBase + 104#64 + 8#64) rfl 21#64 hp0 ?_
  refine wpRo_denote_let1 (.var (roBase + 104#64), .imm 16#64, ()) rfl (roBase + 104#64 + 16#64)
    (fun _ h => h) ?_
  refine wpRo_denote_load_var (roBase + 104#64 + 16#64) rfl 41#64 hp1 ?_
  refine wpRo_denote_let1 (.var (roBase + 104#64), .imm 24#64, ()) rfl (roBase + 104#64 + 24#64)
    (fun _ h => h) ?_
  refine wpRo_denote_load_var (roBase + 104#64 + 24#64) rfl 0x42#32 hs3 ?_
  refine wpRo_denote_let1 (.var 0x42#32, ()) rfl 0x42#64 (fun _ h => h) ?_
  refine wpRo_denote_let1 (.var x, .var 17#64, ()) rfl (x + 17#64) (fun _ h => h) ?_
  refine wpRo_denote_let1 (.var (x + 17#64), .var 13#64, ()) rfl (x + 17#64 + 13#64)
    (fun _ h => h) ?_
  refine wpRo_denote_let1 (.var (x + 17#64 + 13#64), .var 21#64, ()) rfl
    (x + 17#64 + 13#64 + 21#64) (fun _ h => h) ?_
  refine wpRo_denote_let1 (.var (x + 17#64 + 13#64 + 21#64), .var 41#64, ()) rfl
    (x + 17#64 + 13#64 + 21#64 + 41#64) (fun _ h => h) ?_
  refine wpRo_denote_let1 (.var (x + 17#64 + 13#64 + 21#64 + 41#64), .var 0x42#64, ()) rfl
    (x + 17#64 + 13#64 + 21#64 + 41#64 + 0x42#64) (fun _ h => h) ?_
  refine wpRo_denote_let1
    (.var 0xCAFEBABE12345678#64, .var (x + 17#64 + 13#64 + 21#64 + 41#64 + 0x42#64), ()) rfl
    (expectedLcnfProbe x) (fun _ h => h) ?_
  refine wpRo_denote_ret1 (expectedLcnfProbe x) rfl ⟨rfl, rfl⟩

/-- Specialize `lcnfRoProbe_wpRo` to any `RoCodeImage` matching `lcnfRoPackedBytes`. -/
public theorem lcnfRoProbe_spec_of_roImg {img : RoCodeImage} {baseAddr : Int64}
    (hbytes : img.rodataList = lcnfRoPackedBytes)
    (he0 : img.roEntry? "lcnf_ro_str_0" = some img.rodataOff)
    (he1 : img.roEntry? "lcnf_ro_str_1" = some (img.rodataOff + 48))
    (he2 : img.roEntry? "lcnf_ro_closed_l__closed_box64" = some (img.rodataOff + 88))
    (he3 : img.roEntry? "lcnf_ro_closed_l__closed_pair" = some (img.rodataOff + 104))
    (ins : NativeInputs) (hdom : lcnfRoDom ins = true)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs ro3Abi.scratch)
    (m : Mem 64) (_harena : (arenaMem inBufs ⋆ arenaMem scrBufs) m)
    (hdisj : (img.roMemAt baseAddr).inter m = ∅) :
    Func.specRo (img.roStateAt baseAddr) (fun _ _ _ _ _ _ _ => False) lcnfRoProbeFn.body
      (nativeArgs inBufs scrBufs ro3Abi.args.toList) m
      (fun rets m' => ∃ outs, ArenaReadsOuts m' scrBufs ro3Abi.outs outs ∧
        lcnfRoPost ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) := by
  simp only [lcnfRoDom, Bool.and_eq_true, decide_eq_true_eq] at hdom
  have hszIns : ins.size = 1 := hdom.2
  have hget0 : ins[0]? = some (ins[0]'(by omega)) := Array.getElem?_eq_getElem (by omega)
  have hlenIn : inBufs.length = 1 := hin.1.trans hszIns
  have hlenScr : scrBufs.length = 0 := hscr.1
  cases inBufs with
  | nil => simp at hlenIn
  | cons p0 inTail =>
    cases inTail with
    | cons _ _ => simp at hlenIn
    | nil =>
      cases scrBufs with
      | cons _ _ => simp at hlenScr
      | nil =>
        rcases p0 with ⟨ptr, buf⟩
        have hbufEq : buf = ins[0]'(by omega) := hin.2 0 (by omega)
        rw [hbufEq]
        have ha0 : (img.roStateAt baseAddr).addr "lcnf_ro_str_0" =
            some (baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff) := by
          simp [RoCodeImage.roStateAt, he0]
        have ha1 : (img.roStateAt baseAddr).addr "lcnf_ro_str_1" =
            some ((baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff) + 48#64) := by
          simp only [RoCodeImage.roStateAt, he1, Option.map_some, Option.some.injEq]
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have ha2 : (img.roStateAt baseAddr).addr "lcnf_ro_closed_l__closed_box64" =
            some ((baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff) + 88#64) := by
          simp only [RoCodeImage.roStateAt, he2, Option.map_some, Option.some.injEq]
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have ha3 : (img.roStateAt baseAddr).addr "lcnf_ro_closed_l__closed_pair" =
            some ((baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff) + 104#64) := by
          simp only [RoCodeImage.roStateAt, he3, Option.map_some, Option.some.injEq]
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hmemRo : (img.roStateAt baseAddr).mem =
            lcnfRoPackedBytes.At (baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff) := by
          simp [RoCodeImage.roStateAt, RoCodeImage.roMemAt, hbytes]
        have hwp := lcnfRoProbe_wpRo hmemRo ha0 ha1 ha2 ha3
          (fun _ _ _ _ _ _ _ => False) ptr (BitVec.ofNat 64 (ins[0]'(by omega)).length) m hdisj
        have hargsEq : nativeArgs [(ptr, ins[0]'(by omega))] [] ro3Abi.args.toList =
            (ptr, BitVec.ofNat 64 (ins[0]'(by omega)).length, ()) := rfl
        rw [hargsEq]
        exact wpRo_mono
          (fun rets m' ⟨hrc, _⟩ =>
            ⟨#[], ArenaReadsOuts.empty, by simp [lcnfRoPost, hget0, hrc]⟩)
          (fun _ _ _ _ h => False.elim h) _ _ hwp

@[expose] public def ro3ElfBytes (inp : Asm.Elf64Input) : ByteArray :=
  match Asm.serializeElf64 inp with
  | .ok bs => bs
  | .error _ => ByteArray.empty

public theorem ro3Elf_sound (inp : Asm.Elf64Input) {bs : ByteArray}
    (hser : Asm.serializeElf64 inp = .ok bs) :
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness inp bs) :=
  AsmV2.Elf64Sound.serializeElf64_sound inp bs hser

end LeanQbeTest.T.RodataC0LcnfRo3
