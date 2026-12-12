/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rodata
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Asm.Elf64
public import LeanQbe.T.AsmV2.Elf64Sound
public import LeanQbe.T.Notation
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Native.RoSpec
public import LeanQbe.T.Native.Arena
public import LeanQbe.T.Native.Portable
import LeanQbe.T.Logic.MemLemmas

/-!
# Arch-Free Shared Fixtures & SLRO `Func.wpRo` Spec for `RO-2` Dual-Arch Tests

Shared, architecture-free `.rodata` constant lookup tables (`k_mix32` + 16-byte aligned
`k_pad_hdr`), QBE function `lookupAndMix`, `Func.Wf`, and `Func.wpRo` proof imported by both
`RodataDualArchRo2X64` and `RodataDualArchRo2Arm64`.
-/

set_option autoImplicit false

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native

namespace LeanQbeTest.T.RodataDualArchRo2

/-- First 4 SHA-256 round constants as a 4-byte aligned `u32` `.rodata` lookup table (16 bytes). -/
@[expose] public def kMix32Vals : List UInt32 :=
  [0x428A2F98, 0x71374491, 0xB5C0FBCF, 0xE9B5DBA5]

@[expose] public def kMix32Def : RodataDef :=
  RodataDef.ofU32s "k_mix32" kMix32Vals (align := 4)

/-- 16-byte aligned `.rodata` header combining `.bytes` and `.zero` (16 bytes). -/
@[expose] public def kPadHdrDef : RodataDef :=
  { name := "k_pad_hdr"
    align := 16
    items :=
      [ .bytes (ByteArray.mk #[0x51, 0x42, 0x45, 0x31])
      , .zero 4
      , .bytes (ByteArray.mk #[0xEF, 0xBE, 0xAD, 0xDE, 0x00, 0x00, 0x00, 0x00])
      ] }

@[expose] public def roDefs : List RodataDef := [kMix32Def, kPadHdrDef]

@[expose] public def roPackedBytes : List UInt8 := kMix32Def.evalBytes ++ kPadHdrDef.evalBytes

/-- Pure functional reference result for input byte `b : UInt8`:
`u32_to_u64(k_mix32[b & 3]) ^ hdrLo ^ hdrHi`. -/
@[expose] public def expectedMix (b : UInt8) : BitVec 64 :=
  let idx := b.toNat % 4
  let k32 : BitVec 32 := BitVec.ofNat 32 (kMix32Vals.getD idx 0).toNat
  k32.setWidth 64 ^^^ 0x0000000031454251#64 ^^^ 0x00000000DEADBEEF#64

/-- Reads 1 byte `b` from mutable input buffer `%inPtr`, looks up `k_mix32[b & 3]` and both
64-bit lanes of 16-byte aligned `k_pad_hdr` in `.rodata`, and returns their XOR. -/
@[expose] public def lookupAndMix : Func [i64, i64] [i64] := tqbe(%inPtr:l, %inLen:l) {
  %b8 =i8 load %inPtr
  %b =w extub %b8
  %idx =w and %b, 3:w
  %idx64 =l extuw %idx
  %off =l shl %idx64, 2:l
  %tbl =l roaddr $k_mix32
  %elemPtr =l add %tbl, %off
  %k =w load %elemPtr
  %k64 =l extuw %k
  %hdr =l roaddr $k_pad_hdr
  %lo =l load %hdr
  %hdr8 =l add %hdr, 8:l
  %hi =l load %hdr8
  %x1 =l xor %k64, %lo
  %res =l xor %x1, %hi
  ret %res
}

@[expose] public def lookupAndMixFn : Fn := ⟨"lookup_and_mix", [i64, i64], [i64], lookupAndMix⟩

public theorem lookupAndMix_wf : lookupAndMix.Wf := by t_wf_reify

/-- Native ABI: 1 input buffer (`ptr 0, len 0`), 0 scratch/out buffers, returns `i64`. -/
@[expose] public def lookupAbi : NativeAbi :=
  { args := #[.ptr 0, .len 0]
    scratch := #[]
    outs := #[] }

/-- Domain predicate: 1 input buffer of at least 1 byte, total arena size `≤ 64` bytes. -/
@[expose] public def lookupDom : NativeDom :=
  fun ins =>
    nativeArenaDom lookupAbi 64 ins &&
    decide (ins.size = 1) &&
    match ins[0]? with
    | some bs => decide (1 ≤ bs.length)
    | none => false

/-- Postcondition: return register equals `expectedMix (ins[0]![0]!)` and outputs are `#[]`. -/
@[expose] public def lookupPost : NativePost :=
  fun ins obs =>
    match ins[0]? with
    | some (b :: _) => obs.rc = expectedMix b ∧ obs.outs = #[]
    | _ => False

/-- Layout witness tying an assembled `RoCodeImage`'s `.rodata` slice to `roPackedBytes`. -/
@[expose] public def RoImgMatchesLayout (img : RoCodeImage) : Prop :=
  img.rodataList = roPackedBytes ∧
  img.roEntry? "k_mix32" = some img.rodataOff ∧
  img.roEntry? "k_pad_hdr" = some (img.rodataOff + 16)

@[expose] public def checkRoImgLayout (img : RoCodeImage) : Bool :=
  (img.rodataList == roPackedBytes) &&
  (img.roEntry? "k_mix32" == some img.rodataOff) &&
  (img.roEntry? "k_pad_hdr" == some (img.rodataOff + 16))

private theorem loadVal_roPacked_kMix32 (p : BitVec 64) {idx : BitVec 32} (hidx : idx.toNat < 4) :
    loadVal (roPackedBytes.At p) i32 (p + (idx.setWidth 64 <<< 2)) =
      some (BitVec.ofNat 32 (kMix32Vals.getD idx.toNat 0).toNat) := by
  have hlen : roPackedBytes.length ≤ 2 ^ 64 := by decide
  have hbytes : ∀ (k : Nat), k < 4 →
      (roPackedBytes.At p).get? (p + BitVec.ofNat 64 (4 * idx.toNat + k)) =
        roPackedBytes[4 * idx.toNat + k]? := fun k hk =>
    get?_At_idx roPackedBytes p (4 * idx.toNat + k) (by omega) hlen
  have haddr : ∀ (k : Nat),
      p + (idx.setWidth 64 <<< 2) + BitVec.ofNat 64 k =
        p + BitVec.ofNat 64 (4 * idx.toNat + k) := fun k => by
    have hsh : idx.setWidth 64 <<< 2 = BitVec.ofNat 64 (4 * idx.toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
      omega
    rw [hsh, BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold loadVal
  rw [mem_loadInt_def, mem_loadBytes_def]
  have hr : List.range (Ty.bytes i32) = [0, 1, 2, 3] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, haddr]
  rw [hbytes 0 (by omega), hbytes 1 (by omega), hbytes 2 (by omega), hbytes 3 (by omega)]
  have h0123 : idx.toNat = 0 ∨ idx.toNat = 1 ∨ idx.toNat = 2 ∨ idx.toNat = 3 := by omega
  rcases h0123 with hi | hi | hi | hi <;> rw [hi] <;> decide

private theorem loadVal_roPacked_hdr0 (p : BitVec 64) :
    loadVal (roPackedBytes.At p) i64 (p + 16#64) = some 0x0000000031454251#64 := by
  have hlen : roPackedBytes.length ≤ 2 ^ 64 := by decide
  have hbytes : ∀ (k : Nat), k < 8 →
      (roPackedBytes.At p).get? (p + 16#64 + BitVec.ofNat 64 k) =
        roPackedBytes[16 + k]? := fun k hk => by
    have hadd : p + 16#64 + BitVec.ofNat 64 k = p + BitVec.ofNat 64 (16 + k) := by
      rw [BitVec.add_assoc]
      change p + (BitVec.ofNat 64 16 + BitVec.ofNat 64 k) = p + BitVec.ofNat 64 (16 + k)
      rw [← BitVec.ofNat_add]
    rw [hadd]
    exact get?_At_idx roPackedBytes p (16 + k) (by omega) hlen
  unfold loadVal
  rw [mem_loadInt_def, mem_loadBytes_def]
  have hr : List.range (Ty.bytes i64) = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil,
    hbytes 0 (by omega), hbytes 1 (by omega), hbytes 2 (by omega), hbytes 3 (by omega),
    hbytes 4 (by omega), hbytes 5 (by omega), hbytes 6 (by omega), hbytes 7 (by omega)]
  decide

private theorem loadVal_roPacked_hdr8 (p : BitVec 64) :
    loadVal (roPackedBytes.At p) i64 (p + 16#64 + 8#64) = some 0x00000000DEADBEEF#64 := by
  have hlen : roPackedBytes.length ≤ 2 ^ 64 := by decide
  have hbytes : ∀ (k : Nat), k < 8 →
      (roPackedBytes.At p).get? (p + 16#64 + 8#64 + BitVec.ofNat 64 k) =
        roPackedBytes[24 + k]? := fun k hk => by
    have hadd : p + 16#64 + 8#64 + BitVec.ofNat 64 k = p + BitVec.ofNat 64 (24 + k) := by
      rw [BitVec.add_assoc, BitVec.add_assoc]
      change p + (BitVec.ofNat 64 16 + (BitVec.ofNat 64 8 + BitVec.ofNat 64 k)) =
        p + BitVec.ofNat 64 (24 + k)
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 2; omega
    rw [hadd]
    exact get?_At_idx roPackedBytes p (24 + k) (by omega) hlen
  unfold loadVal
  rw [mem_loadInt_def, mem_loadBytes_def]
  have hr : List.range (Ty.bytes i64) = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil,
    hbytes 0 (by omega), hbytes 1 (by omega), hbytes 2 (by omega), hbytes 3 (by omega),
    hbytes 4 (by omega), hbytes 5 (by omega), hbytes 6 (by omega), hbytes 7 (by omega)]
  decide

private theorem loadVal_u8_at_head (ptr : BitVec 64) (b : UInt8) (bs : List UInt8)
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

/-- Exact SLRO `Func.wpRo` proof of `lookupAndMix` over any `ro : RoState` whose `ro.mem` holds
`roPackedBytes` at `roBase` with `k_mix32 ↦ roBase` and `k_pad_hdr ↦ roBase + 16`. -/
public theorem lookupAndMix_wpRo {ro : RoState} {roBase : BitVec 64}
    (hm : ro.mem = roPackedBytes.At roBase)
    (ha1 : ro.addr "k_mix32" = some roBase)
    (ha2 : ro.addr "k_pad_hdr" = some (roBase + 16#64))
    (Γ : Env) (ptr len : BitVec 64) (b : UInt8) (bs : List UInt8)
    (hlen : (b :: bs).length ≤ 2 ^ 64)
    (hdisj : ro.mem.inter ((b :: bs).At ptr) = ∅) :
    Func.wpRo ro Γ lookupAndMix (ptr, len, ()) ((b :: bs).At ptr)
      (fun rets m' => rets.1 = expectedMix b ∧ m' = (b :: bs).At ptr)
      (fun _ _ _ _ => False) := by
  have hdisj' : ((b :: bs).At ptr).inter ro.mem = ∅ := Std.ExtHashMap.disjoint_symm hdisj
  dsimp only [Func.wpRo, lookupAndMix, wpRo, Op.wp, OpCode.wp, vals, Arg.val]
  have hloadB : loadVal (roLoadMem ro.mem ((b :: bs).At ptr)) i8 ptr = some b.toBitVec :=
    loadVal_roLoadMem_of_mem (loadVal_u8_at_head ptr b bs hlen)
  refine ⟨b.toBitVec, hloadB, ?_⟩
  refine ⟨roBase, ha1, ?_⟩
  let idx32 : BitVec 32 := b.toBitVec.setWidth 32 &&& 3#32
  have hidxNat : idx32.toNat = b.toNat % 4 := by
    change (b.toBitVec.setWidth 32 &&& 3#32).toNat = b.toNat % 4
    rw [BitVec.toNat_and, BitVec.toNat_setWidth]
    have hb : b.toNat < 256 := b.toNat_lt
    change (b.toNat % 2 ^ 32) &&& (2 ^ 2 - 1) = b.toNat % 4
    rw [Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
  have hidxLt : idx32.toNat < 4 := by omega
  have hloadK :
      loadVal (roLoadMem ro.mem ((b :: bs).At ptr)) i32 (roBase + (idx32.setWidth 64 <<< 2)) =
        some (BitVec.ofNat 32 (kMix32Vals.getD (b.toNat % 4) 0).toNat) := by
    have h1 := loadVal_roPacked_kMix32 roBase hidxLt
    rw [hidxNat] at h1
    rw [← hm] at h1
    exact loadVal_roLoadMem_of_ro hdisj' h1
  refine ⟨BitVec.ofNat 32 (kMix32Vals.getD (b.toNat % 4) 0).toNat, hloadK, ?_⟩
  refine ⟨roBase + 16#64, ha2, ?_⟩
  have hloadLo :
      loadVal (roLoadMem ro.mem ((b :: bs).At ptr)) i64 (roBase + 16#64) =
        some 0x0000000031454251#64 := by
    have h1 := loadVal_roPacked_hdr0 roBase
    rw [← hm] at h1
    exact loadVal_roLoadMem_of_ro hdisj' h1
  refine ⟨0x0000000031454251#64, hloadLo, ?_⟩
  have hloadHi :
      loadVal (roLoadMem ro.mem ((b :: bs).At ptr)) i64 (roBase + 16#64 + 8#64) =
        some 0x00000000DEADBEEF#64 := by
    have h1 := loadVal_roPacked_hdr8 roBase
    rw [← hm] at h1
    exact loadVal_roLoadMem_of_ro hdisj' h1
  refine ⟨0x00000000DEADBEEF#64, hloadHi, ?_⟩
  exact ⟨rfl, rfl⟩

/-- Shared helper specializing `lookupAndMix_wpRo` to any `RoCodeImage` whose `.rodata` slice equals
`roPackedBytes` with `k_mix32 ↦ rodataOff` and `k_pad_hdr ↦ rodataOff + 16`. -/
public theorem lookupAndMix_spec_of_roImg {img : RoCodeImage} {baseAddr : Int64}
    (hbytes : img.rodataList = roPackedBytes)
    (he1 : img.roEntry? "k_mix32" = some img.rodataOff)
    (he2 : img.roEntry? "k_pad_hdr" = some (img.rodataOff + 16))
    (ins : NativeInputs) (hdom : lookupDom ins = true)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs lookupAbi.scratch)
    (m : Mem 64) (harena : (arenaMem inBufs ⋆ arenaMem scrBufs) m)
    (hdisj : (img.roMemAt baseAddr).inter m = ∅) :
    Func.specRo (img.roStateAt baseAddr) (fun _ _ _ _ _ _ _ => False) lookupAndMix
      (nativeArgs inBufs scrBufs lookupAbi.args.toList) m
      (fun rets m' => ∃ outs, ArenaReadsOuts m' scrBufs lookupAbi.outs outs ∧
        lookupPost ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) := by
  simp only [lookupDom, Bool.and_eq_true, decide_eq_true_eq] at hdom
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
          have ha1 : (img.roStateAt baseAddr).addr "k_mix32" =
              some (baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff) := by
            simp [RoCodeImage.roStateAt, he1]
          have ha2 : (img.roStateAt baseAddr).addr "k_pad_hdr" =
              some ((baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff) + 16#64) := by
            simp only [RoCodeImage.roStateAt, he2, Option.map_some, Option.some.injEq]
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          have hmemRo : (img.roStateAt baseAddr).mem =
              roPackedBytes.At (baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff) := by
            simp [RoCodeImage.roStateAt, RoCodeImage.roMemAt, hbytes]
          have hwp := lookupAndMix_wpRo hmemRo ha1 ha2 (fun _ _ _ _ _ _ _ => False)
            ptr (BitVec.ofNat 64 (b :: rest).length) b rest hlenBound hdisj
          have hargsEq : nativeArgs [(ptr, b :: rest)] [] lookupAbi.args.toList =
              (ptr, BitVec.ofNat 64 (b :: rest).length, ()) := by
            rfl
          rw [hargsEq]
          exact wpRo_mono
            (fun rets m' ⟨hrc, _⟩ =>
              ⟨#[], ArenaReadsOuts.empty, by simp [lookupPost, hget0, hbs, hrc]⟩)
            (fun _ _ _ _ h => False.elim h) _ _ hwp

@[expose] public def lookupAndMixFlatFn : TFlatFn :=
  ⟨lookupAndMixFn.name, lookupAndMixFn.as, lookupAndMixFn.rs, reifyFunc lookupAndMixFn.body⟩

public theorem roImg_nx_bounds {img : RoCodeImage} (hbytes : img.rodataList = roPackedBytes)
    (hcodeLe : img.codeSize ≤ img.rodataOff)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    baseAddr.toUInt64.toNat + img.codeSize ≤
      (baseAddr + Int64.ofNat img.rodataOff).toUInt64.toNat ∧
    (baseAddr + Int64.ofNat img.rodataOff).toUInt64.toNat <
      baseAddr.toUInt64.toNat + img.text.size := by
  have hroLt : img.rodataOff < img.text.size := by
    have hlen : img.rodataList.length = 32 := by rw [hbytes]; decide
    simp only [RoCodeImage.rodataList, RoCodeImage.rodataBytes, Array.length_toList] at hlen
    change (img.text.extract img.rodataOff img.text.size).size = 32 at hlen
    rw [ByteArray.size_extract] at hlen
    omega
  have h1 : (baseAddr + Int64.ofNat img.rodataOff).toBitVec.toNat =
      baseAddr.toUInt64.toNat + img.rodataOff := by
    have hb : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
    rw [Int64.toBitVec_add, Int64.toBitVec_ofNat', BitVec.toNat_add, BitVec.toNat_ofNat, hb]
    omega
  have hge : baseAddr.toUInt64.toNat + img.codeSize ≤
      (baseAddr + Int64.ofNat img.rodataOff).toUInt64.toNat := by
    change baseAddr.toUInt64.toNat + img.codeSize ≤
      (baseAddr + Int64.ofNat img.rodataOff).toBitVec.toNat
    rw [h1]; omega
  have hlt : (baseAddr + Int64.ofNat img.rodataOff).toUInt64.toNat <
      baseAddr.toUInt64.toNat + img.text.size := by
    change (baseAddr + Int64.ofNat img.rodataOff).toBitVec.toNat <
      baseAddr.toUInt64.toNat + img.text.size
    rw [h1]; omega
  exact ⟨hge, hlt⟩

@[expose] public def roElfBytesOf (inp : Asm.Elf64Input) : ByteArray :=
  match Asm.serializeElf64 inp with
  | .ok bs => bs
  | .error _ => ByteArray.empty

public theorem roElf_sound_of (inp : Asm.Elf64Input) {bs : ByteArray}
    (hser : Asm.serializeElf64 inp = .ok bs) :
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness inp bs) :=
  AsmV2.Elf64Sound.serializeElf64_sound inp bs hser

end LeanQbeTest.T.RodataDualArchRo2
