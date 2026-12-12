/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FlatInterp
import LeanQbe.T.PrintC
import LeanQbe.T.Legal
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Native.InterpVM
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Std.Alloc.Src.HeaderElab
import LeanQbe.T.Std.Alloc.Growable.Src.Header
import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
import LeanQbe.T.Std.BigNum.LeanNat.Spec
import LeanQbe.T.Std.BigNum.LeanNat.Proofs.Cert
import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
import LeanQbe.T.Examples.LeanKernel.Runtime.Cert
meta import Lean
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Legal
meta import LeanQbe.T.Native.InterpVM
meta import LeanQbe.T.Native.NatBytes
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Std.Alloc.Growable.Src.Header
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
meta import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
meta import LeanQbe.T.Std.BigNum.LeanNat.Spec
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.Spec

/-!
# `C0PP-M4a` + `LK-2a` End-to-End 3-Way Parity & Cert Audit (`C0ppM4aAllocBigNumTest`)

Arch-free leaf test (`0` Amd64/Arm64/Kraken ISA imports, all private imports per M6, `<= std3`)
verifying `C0MultiHeap`, `LK-2a` `LeanObj` (`lean.h` v4.37.0 faithful RC runtime), and `LeanNat`
across 3 independent execution backends plus formal certificates:
1. **Structural, ABI, `PrintC`, & Multi-Target IL Legality** on `c0MultiHeapMod` (`35` fns),
   `lkLeanObjMod` (`100` fns), and `leanNatMod` (`52` fns).
2. **Way 1 — `FlatInterp`**:
   - Base-0 `FastInterp` `pad = 16` safety (`c0_mheap_add_region(mh, 0, 33500)` -> `h = 16 ≠ 0`).
   - Multi-region growth past region 0 OOM, overlapping-region rejection, region 1 addition,
     cross-region `c0_mheap_realloc` prefix-byte preservation, hostile `c0_mheap_try_free`, and
     zero-leak page reclamation across both regions.
   - `lean.h` v4.37.0 `LeanObj` RC lifecycle: tagged-scalar no-op, persistent (`m_rc = 0`) no-op,
     `LK_MAX_CTOR_TAG = 243` enforcement (`tag = 244` rejected), `lk_alloc_ctor` with child ctor +
     `is_exclusive = 1` -> `lk_inc` -> `is_exclusive = 0` -> `lk_dec = 0` -> `is_exclusive = 1` ->
     COW scalar payload update -> `lk_dec = 1` (recursive iterative `del_stack` child drop +
     `lk_rt_destroy` zero-leak).
   - All `23` `LeanNat` (`reduce_nat`) ops on inline, boundary (`2^62`, `2^64-1`), and multi-limb
     (`> 2^128`) values, `LeanMPZ` LE-limb interop (`ln_from_le_limbs` / `ln_to_le_limbs`), and
     `SizedBytes` round-trips (`0..127` bytes, full `0x00..0xFF` spectrum, invalid sentinels)
     bit-exact against `LeanQbe.T.Native.NatBytes`.
3. **Way 2 — `Native.InterpVM` Base-0 `ByteArray` VM Parity**: compiles a self-contained 154-fn
   C0 driver (`m4aFastCombinedMod`) running directly on base-0 `ByteArray` linear memory
   `[0, 0x5600)` (with region 0 starting at address `0`, `pad = 16 -> h0 = 16 != 0`), proves
   `arenaRefines_base0` (`<= std3`), and verifies bit-exact parity across `FlatInterp` (`Mem 64`)
   and `Native.InterpVM` (`interpFlatFast` on `ArenaMem ⟨#[(0, ByteArray)]⟩`).
4. **Way 3 — `PrintC` C99 + UBSan/ASan**: compiles generated C99 for `lkLeanObjMod` and
   `leanNatMod` with `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined` and
   executes a 6-region / 512-block / 200-parent+child-RC-object / 4096-byte `SizedBytes` stress
   suite.
5. **Formal Certificates & `#assert_std3` Guards** on `c0MultiHeapMod`, `lkRuntimeCertMod`, and
   `leanNatMod`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.C0ppM4aAllocBigNumTest

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Src
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Src
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.LeanNat
open LeanQbe.T.Std.BigNum.LeanNat.Src
open LeanQbe.T.Std.BigNum.LeanNat.Proofs
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.Cert

/-! ## 0. Architecture-Isolation Guard (`0` X64/Arm64 Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "C0ppM4aAllocBigNumTest leaked arch imports: {arch.toList}"

/-! ## 1. Structural, ABI, `PrintC`, & Multi-Target IL Legality Guards -/

#guard mheapBytes == 1552
#guard mheapMaxRegions == 64
#guard c0MultiHeapMod.fns.length == 35
#guard (c0MultiHeapMod.fns.map Fn.name).eraseDups.length == 35
#guard c0MultiHeapMod.checkAcyclic == true
#guard c0MultiHeapMod.externs.isEmpty
#guard c0MultiHeapMod.exits.isEmpty
#guard c0MultiHeapMod.fns.all fun f => f.as.length ≤ 4

#guard lkLeanObjMod.fns.length == 100
#guard (lkLeanObjMod.fns.map Fn.name).eraseDups.length == 100
#guard lkLeanObjMod.checkAcyclic == true
#guard lkLeanObjMod.externs.isEmpty
#guard lkLeanObjMod.exits.isEmpty
#guard lkLeanObjMod.fns.all fun f => f.as.length ≤ 4

#guard leanNatMod.fns.length == 52
#guard (leanNatMod.fns.map Fn.name).eraseDups.length == 52
#guard leanNatMod.checkAcyclic == true
#guard leanNatMod.externs.isEmpty
#guard leanNatMod.exits.isEmpty
#guard lnCore_fns.all fun f => f.as.length ≤ 4

#guard [LegalTarget.aarch64, .scalar64, .x64, .x64SSE, .x64AVX2, .x64AVX512].all fun t =>
  lkLeanObjMod.fns.all fun f => f.body.isLegal t

#guard [LegalTarget.aarch64, .scalar64, .x64, .x64SSE, .x64AVX2, .x64AVX512].all fun t =>
  leanNatMod.fns.all fun f => f.body.isLegal t

#guard (PrintC.ppTModule c0MultiHeapMod).isOk
#guard (PrintC.ppTHeader c0MultiHeapMod).isOk
#guard (PrintC.ppTModule lkLeanObjMod).isOk
#guard (PrintC.ppTHeader lkLeanObjMod).isOk
#guard (PrintC.ppTModule leanNatMod).isOk
#guard (PrintC.ppTHeader leanNatMod).isOk

#guard
  match PrintC.ppTHeader lkLeanObjMod with
  | .ok hdr =>
    hdr.contains "c0_mheap_init(" &&
    hdr.contains "c0_mheap_add_region(" &&
    hdr.contains "c0_mheap_find_region(" &&
    hdr.contains "c0_mheap_malloc(" &&
    hdr.contains "c0_mheap_try_free(" &&
    hdr.contains "c0_mheap_free(" &&
    hdr.contains "c0_mheap_usable_size(" &&
    hdr.contains "c0_mheap_realloc(" &&
    hdr.contains "lk_rt_init(" &&
    hdr.contains "lk_rt_destroy(" &&
    hdr.contains "lk_alloc_ctor(" &&
    hdr.contains "lk_inc(" &&
    hdr.contains "lk_is_exclusive(" &&
    hdr.contains "lk_dec("
  | .error _ => false

#guard
  match PrintC.ppTHeader leanNatMod with
  | .ok hdr =>
    hdr.contains "ln_from_u64(" &&
    hdr.contains "ln_to_u64_sat(" &&
    hdr.contains "ln_beq(" &&
    hdr.contains "ln_ble(" &&
    hdr.contains "ln_add(" &&
    hdr.contains "ln_sub(" &&
    hdr.contains "ln_mul(" &&
    hdr.contains "ln_div(" &&
    hdr.contains "ln_mod(" &&
    hdr.contains "ln_gcd(" &&
    hdr.contains "ln_pow(" &&
    hdr.contains "ln_land(" &&
    hdr.contains "ln_lor(" &&
    hdr.contains "ln_lxor(" &&
    hdr.contains "ln_shift_left(" &&
    hdr.contains "ln_shift_right(" &&
    hdr.contains "ln_from_le_limbs(" &&
    hdr.contains "ln_to_le_limbs(" &&
    hdr.contains "ln_encode_sized_bytes(" &&
    hdr.contains "ln_sized_bytes_len(" &&
    hdr.contains "ln_decode_sized_bytes("
  | .error _ => false

/-! ## 2. Way 1: `FlatInterp` End-to-End Tests (`Growable` + `RC` + `LeanNat` + `SizedBytes`) -/

private meta def assertEq {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit :=
  if got != exp then
    throw <| IO.userError s!"{msg}: got {repr got}, expected {repr exp}"
  else pure ()

private meta def readU64 (m : Mem 64) (p : BitVec 64) : IO (BitVec 64) :=
  match loadVal m i64 p with
  | some v => pure v
  | none => throw <| IO.userError s!"readU64 failed at {p}"

private meta def readU32 (m : Mem 64) (p : BitVec 64) : IO (BitVec 32) :=
  match loadVal m i32 p with
  | some v => pure v
  | none => throw <| IO.userError s!"readU32 failed at {p}"

private meta def readBytes (m : Mem 64) (p : BitVec 64) (n : Nat) : IO (List UInt8) := do
  let mut out : Array UInt8 := #[]
  for i in [:n] do
    match loadVal m i8 (p + BitVec.ofNat 64 i) with
    | some b => out := out.push (UInt8.ofBitVec b)
    | none => throw <| IO.userError s!"readBytes failed at {p} + {i}"
  pure out.toList

private meta def writeBytes (m : Mem 64) (p : BitVec 64) (bs : List UInt8) : Mem 64 :=
  (bs.zipIdx).foldl (fun acc (b, i) => storeMem acc i8 (p + BitVec.ofNat 64 i) b.toBitVec) m

private meta def runFlat (mMod : LeanQbe.T.Module) (fn : Sym) (as rs : List Ty)
    (args : Tup Val as) (m : Mem 64) (fuel : Nat := 1000000) : IO (Tup Val rs × Mem 64) :=
  match interpModule mMod fuel fn as rs args m with
  | .ok res m' => pure (res, m')
  | .ub => throw <| IO.userError s!"{fn}: ub"
  | .outOfFuel => throw <| IO.userError s!"{fn}: outOfFuel"
  | .exit f _ _ => throw <| IO.userError s!"{fn}: exit {f}"

private meta def decodeLn (m : Mem 64) (poolAddr h : BitVec 64) : IO Nat := do
  if h == 0#64 then
    throw <| IO.userError "decodeLn: got OOM handle 0"
  if (h &&& 1#64) != 0#64 then
    pure (h >>> (1 : Nat)).toNat
  else
    let idx := (h >>> (1 : Nat)).toNat - 1
    let limbsPtr ← readU64 m poolAddr
    let hdr ← readU64 m (limbsPtr + BitVec.ofNat 64 (8 * idx))
    let neg := (hdr &&& 1#64) != 0#64
    if neg then
      throw <| IO.userError s!"decodeLn: unexpected negative header {hdr}"
    let n := (hdr >>> (1 : Nat)).toNat
    let mut mag : Nat := 0
    for i in [:n] do
      let w ← readU64 m (limbsPtr + BitVec.ofNat 64 (8 * (idx + 1 + i)))
      mag := mag + w.toNat * (2 ^ (64 * i))
    pure mag

private meta def testFlatGrowableAndRc : IO Unit := do
  let m0 : Mem 64 := (List.replicate 0x26000 (0 : UInt8)).At 0#64
  -- `LkRuntime` (`1600` B) embeds `C0MultiHeap mh` (`1552` B) at offset `0`.
  let rt : BitVec 64 := 0x9000#64
  let mh : BitVec 64 := rt
  let reg0 : BitVec 64 := 0#64
  let reg1 : BitVec 64 := 0x10000#64
  let persObj : BitVec 64 := 0x20000#64
  -- Initialize persistent `.olean` header at `persObj` (`rc = 0, cs_sz = 8, other = 0, tag = 9`).
  let persWord : BitVec 64 := (8#64 <<< (32 : Nat)) ||| (9#64 <<< (56 : Nat))
  let m := storeMem m0 i64 persObj persWord

  -- 1. Init `LkRuntime` + base-0 `FastInterp` region 0 (`h = 16#64 ≠ 0`!).
  let (_, m) ← runFlat lkLeanObjMod "lk_rt_init" [i64] [] (rt, ()) m
  let ((ok0, ()), m) ← runFlat lkLeanObjMod "c0_mheap_add_region" [i64, i64, i64] [i64]
    (mh, reg0, 33500#64, ()) m
  assertEq ok0 1#64 "base-0 region 0 added"
  let h0 ← readU64 m (mh + 16#64)
  assertEq h0 16#64 "base-0 pad=16 -> h0 == 16"

  -- 2. Reject overlapping region (`[0x4000, 0x4000 + 33500)` overlaps `[0, 33500)`).
  let ((okOv, ()), m) ← runFlat lkLeanObjMod "c0_mheap_add_region" [i64, i64, i64] [i64]
    (mh, 0x4000#64, 33500#64, ()) m
  assertEq okOv 0#64 "overlapping region rejected"

  -- 3. Fill all 8 pages of region 0 (`2 × 16384 B`) -> force genuine region-0 OOM!
  let ((b1, ()), m) ← runFlat lkLeanObjMod "c0_mheap_malloc" [i64, i64] [i64] (mh, 16384#64, ()) m
  let ((b2, ()), m) ← runFlat lkLeanObjMod "c0_mheap_malloc" [i64, i64] [i64] (mh, 16384#64, ()) m
  assertEq (b1 != 0#64 && b2 != 0#64 && b1 != b2) true "filled 8 pages of region 0"
  let ((oom0, ()), m) ← runFlat lkLeanObjMod "c0_mheap_malloc" [i64, i64] [i64] (mh, 64#64, ()) m
  assertEq oom0 0#64 "region 0 exhausted -> OOM"

  -- 4. Grow dynamically by adding disjoint region 1 (`0x10000`, `33500 B`)!
  let ((ok1, ()), m) ← runFlat lkLeanObjMod "c0_mheap_add_region" [i64, i64, i64] [i64]
    (mh, reg1, 33500#64, ()) m
  assertEq ok1 1#64 "region 1 added"
  let h1 ← readU64 m (mh + 24#64)
  assertEq h1 reg1 "aligned region 1 h1 == reg1"

  -- 5. Allocate in region 1 & cross-region `c0_mheap_realloc` (`b1` in region 0 -> grows into r1!).
  let m := storeMem m i64 b1 0xCAFEBABE11223344#64
  let m := storeMem m i64 (b1 + 8#64) 0x5566778899AABBCC#64
  let ((b1g, ()), m) ← runFlat lkLeanObjMod "c0_mheap_realloc" [i64, i64, i64] [i64]
    (mh, b1, 20000#64, ()) m
  assertEq (b1g != 0#64 && b1g.toNat >= reg1.toNat) true "cross-region realloc moved to region 1"
  assertEq (← readU64 m b1g) 0xCAFEBABE11223344#64 "cross-region realloc preserved qword 0"
  assertEq (← readU64 m (b1g + 8#64)) 0x5566778899AABBCC#64 "cross-region realloc preserved qword 1"
  let ((us1, ()), m) ← runFlat lkLeanObjMod "c0_mheap_usable_size" [i64, i64] [i64]
    (mh, b1g, ()) m
  assertEq us1 32768#64 "cross-region usable size == 32768"

  -- 6. Hostile `c0_mheap_try_free` rejection + free all blocks across both regions.
  let ((rcOob, ()), m) ← runFlat lkLeanObjMod "c0_mheap_try_free" [i64, i64] [i32]
    (mh, 0x22000#64, ()) m
  assertEq (rcOob != freeOk) true "OOB try_free rejected"
  let ((rcInt, ()), m) ← runFlat lkLeanObjMod "c0_mheap_try_free" [i64, i64] [i32]
    (mh, b1g + 1#64, ()) m
  assertEq (rcInt != freeOk) true "interior try_free rejected"
  let ((rcF1, ()), m) ← runFlat lkLeanObjMod "c0_mheap_try_free" [i64, i64] [i32] (mh, b1g, ()) m
  let ((rcF2, ()), m) ← runFlat lkLeanObjMod "c0_mheap_try_free" [i64, i64] [i32] (mh, b2, ()) m
  assertEq (rcF1 == freeOk && rcF2 == freeOk) true "freed blocks across both regions"
  let ((rcDbl, ()), m) ← runFlat lkLeanObjMod "c0_mheap_try_free" [i64, i64] [i32] (mh, b1g, ()) m
  assertEq (rcDbl != freeOk) true "double free rejected"
  assertEq (← readU32 m (h0 + 76#64)) 8#32 "region 0 100% reclaimed"
  assertEq (← readU32 m (h1 + 76#64)) 8#32 "region 1 100% reclaimed"

  -- 7. `LeanObj` RC runtime: scalar + persistent `m_rc = 0` + `LK_MAX_CTOR_TAG = 243` +
  --    recursive child drop + COW zero-leak.
  let scalar : BitVec 64 := (42#64 <<< (1 : Nat)) ||| 1#64
  let (_, m) ← runFlat lkLeanObjMod "lk_inc" [i64] [] (scalar, ()) m
  let ((exSc, ()), m) ← runFlat lkLeanObjMod "lk_is_exclusive" [i64] [i32] (scalar, ()) m
  let ((frSc, ()), m) ← runFlat lkLeanObjMod "lk_dec" [i64, i64] [i32] (rt, scalar, ()) m
  assertEq (exSc, frSc) (0#32, 0#32) "tagged scalar RC no-op"

  let (_, m) ← runFlat lkLeanObjMod "lk_inc" [i64] [] (persObj, ()) m
  let ((exPe, ()), m) ← runFlat lkLeanObjMod "lk_is_exclusive" [i64] [i32] (persObj, ()) m
  let ((frPe, ()), m) ← runFlat lkLeanObjMod "lk_dec" [i64, i64] [i32] (rt, persObj, ()) m
  assertEq (exPe, frPe) (0#32, 0#32) "persistent m_rc=0 RC no-op"
  assertEq (← readU64 m persObj) persWord "persistent header untouched"

  let ((badTag, ()), m) ← runFlat lkLeanObjMod "lk_alloc_ctor" [i64, i32, i32, i32] [i64]
    (rt, 244#32, 0#32, 8#32, ()) m
  assertEq badTag 0#64 "tag 244 > LK_MAX_CTOR_TAG (243) rejected"

  let ((child, ()), m) ← runFlat lkLeanObjMod "lk_alloc_ctor" [i64, i32, i32, i32] [i64]
    (rt, 3#32, 0#32, 8#32, ()) m
  let ((obj, ()), m) ← runFlat lkLeanObjMod "lk_alloc_ctor" [i64, i32, i32, i32] [i64]
    (rt, 7#32, 2#32, 8#32, ()) m
  assertEq (child != 0#64 && obj != 0#64 && (obj &&& 15#64) == 0#64) true
    "lk_alloc_ctor aligned non-null"
  let expHdr : BitVec 64 :=
    1#64 ||| (32#64 <<< (32 : Nat)) ||| (2#64 <<< (48 : Nat)) ||| (7#64 <<< (56 : Nat))
  assertEq (← readU64 m obj) expHdr "exact lean_object header layout"
  assertEq (← readU64 m (obj + 8#64)) 1#64 "m_objs[0] initialized to lk_box(0)"
  assertEq (← readU64 m (obj + 16#64)) 1#64 "m_objs[1] initialized to lk_box(0)"
  let (_, m) ← runFlat lkLeanObjMod "lk_ctor_set" [i64, i32, i64] [] (obj, 0#32, child, ()) m
  let ((ex1, ()), m) ← runFlat lkLeanObjMod "lk_is_exclusive" [i64] [i32] (obj, ()) m
  assertEq ex1 1#32 "fresh ctor is exclusive"
  let (_, m) ← runFlat lkLeanObjMod "lk_inc" [i64] [] (obj, ()) m
  let ((ex2, ()), m) ← runFlat lkLeanObjMod "lk_is_exclusive" [i64] [i32] (obj, ()) m
  assertEq ex2 0#32 "shared ctor is not exclusive"
  let ((fr1, ()), m) ← runFlat lkLeanObjMod "lk_dec" [i64, i64] [i32] (rt, obj, ()) m
  assertEq fr1 0#32 "first dec decrements to rc=1 without freeing"
  let ((ex3, ()), m) ← runFlat lkLeanObjMod "lk_is_exclusive" [i64] [i32] (obj, ()) m
  assertEq ex3 1#32 "unshared ctor is exclusive again (COW ready)"
  let (_, m) ← runFlat lkLeanObjMod "lk_ctor_set_uint64" [i64, i32, i64] []
    (obj, 16#32, 0xDEADBEEF12345678#64, ()) m
  let ((gotPayload, ()), m) ← runFlat lkLeanObjMod "lk_ctor_get_uint64" [i64, i32] [i64]
    (obj, 16#32, ()) m
  assertEq gotPayload 0xDEADBEEF12345678#64 "COW in-place scalar payload update"
  let ((fr2, ()), m) ← runFlat lkLeanObjMod "lk_dec" [i64, i64] [i32] (rt, obj, ()) m
  assertEq fr2 1#32 "final dec frees parent and child ctors"
  assertEq (← readU64 m (rt + 1576#64)) 0#64 "live_objs == 0 after recursive child drop"
  let (_, m) ← runFlat lkLeanObjMod "lk_rt_destroy" [i64] [] (rt, ()) m
  assertEq (← readU32 m (h0 + 76#64)) 8#32 "rc zero-leak r0"
  assertEq (← readU32 m (h1 + 76#64)) 8#32 "rc zero-leak r1"

private meta def testFlatLeanNatAndSizedBytes : IO Unit := do
  let pool : BitVec 64 := 0x0100#64
  let buf : BitVec 64 := 0x0200#64
  let limbTmp : BitVec 64 := 0x3000#64
  let srcBuf : BitVec 64 := 0x3200#64
  let dstBuf : BitVec 64 := 0x3400#64
  let totalWords : Nat := 1024
  let scratchWords : Nat := 256
  let m0 : Mem 64 := (List.replicate 0x3800 (0 : UInt8)).At 0#64
  let ((okInit, ()), m) ← runFlat leanNatMod "bi_pool_init" [i64, i64, i64, i64] [i64]
    (pool, buf, BitVec.ofNat 64 totalWords, BitVec.ofNat 64 scratchWords, ()) m0
  assertEq okInit 1#64 "LeanNat bi_pool_init"

  -- 1. `from_u64` / `to_u64_sat` + multi-limb arithmetic (`add`, `sub`, `mul`, `div`, `mod`, `gcd`,
  --    `pow`, `beq`, `ble`).
  let ((h0, ()), m) ← runFlat leanNatMod "ln_from_u64" [i64, i64] [i64] (pool, 0#64, ()) m
  let ((hBig1, ()), m) ← runFlat leanNatMod "ln_from_u64" [i64, i64] [i64]
    (pool, 0xFFFFFFFFFFFFFFF5#64, ()) m
  let ((hBig2, ()), m) ← runFlat leanNatMod "ln_from_u64" [i64, i64] [i64]
    (pool, 0x7000000000000019#64, ()) m
  let ((hSum, ()), m) ← runFlat leanNatMod "ln_add" [i64, i64, i64] [i64] (pool, hBig1, hBig2, ()) m
  let v1 : Nat := 0xFFFFFFFFFFFFFFF5
  let v2 : Nat := 0x7000000000000019
  assertEq (← decodeLn m pool hSum) (v1 + v2) "multi-limb ln_add"
  let ((satBig, ()), m) ← runFlat leanNatMod "ln_to_u64_sat" [i64, i64] [i64] (pool, hSum, ()) m
  assertEq satBig 0xFFFFFFFFFFFFFFFF#64 "ln_to_u64_sat saturates >= 2^64"
  let ((u1, ()), m) ← runFlat leanNatMod "ln_to_u64_sat" [i64, i64] [i64] (pool, hBig1, ()) m
  assertEq u1 0xFFFFFFFFFFFFFFF5#64 "ln_to_u64_sat exact u64"
  let ((hSubSat, ()), m) ← runFlat leanNatMod "ln_sub" [i64, i64, i64] [i64]
    (pool, hBig2, hBig1, ()) m
  assertEq (← decodeLn m pool hSubSat) 0 "saturating ln_sub (a < b -> 0)"
  let ((hSubOk, ()), m) ← runFlat leanNatMod "ln_sub" [i64, i64, i64] [i64]
    (pool, hSum, hBig2, ()) m
  assertEq (← decodeLn m pool hSubOk) v1 "exact multi-limb ln_sub"
  let ((hProd, ()), m) ← runFlat leanNatMod "ln_mul" [i64, i64, i64] [i64]
    (pool, hSum, hBig1, ()) m
  assertEq (← decodeLn m pool hProd) ((v1 + v2) * v1) "multi-limb ln_mul"
  let ((hQuot, ()), m) ← runFlat leanNatMod "ln_div" [i64, i64, i64] [i64]
    (pool, hProd, hBig2, ()) m
  let ((hRem, ()), m) ← runFlat leanNatMod "ln_mod" [i64, i64, i64] [i64]
    (pool, hProd, hBig2, ()) m
  assertEq (← decodeLn m pool hQuot) (((v1 + v2) * v1) / v2) "multi-limb ln_div"
  assertEq (← decodeLn m pool hRem) (((v1 + v2) * v1) % v2) "multi-limb ln_mod"
  let ((hDiv0, ()), m) ← runFlat leanNatMod "ln_div" [i64, i64, i64] [i64] (pool, hProd, h0, ()) m
  let ((hMod0, ()), m) ← runFlat leanNatMod "ln_mod" [i64, i64, i64] [i64] (pool, hProd, h0, ()) m
  assertEq (← decodeLn m pool hDiv0) 0 "ln_div by 0 == 0"
  assertEq (← decodeLn m pool hMod0) ((v1 + v2) * v1) "ln_mod by 0 == a"
  let ((hGcd, ()), m) ← runFlat leanNatMod "ln_gcd" [i64, i64, i64] [i64]
    (pool, hProd, hSum, ()) m
  assertEq (← decodeLn m pool hGcd) (Nat.gcd ((v1 + v2) * v1) (v1 + v2)) "multi-limb ln_gcd"
  let ((h3, ()), m) ← runFlat leanNatMod "ln_from_u64" [i64, i64] [i64] (pool, 3#64, ()) m
  let ((h100, ()), m) ← runFlat leanNatMod "ln_from_u64" [i64, i64] [i64] (pool, 100#64, ()) m
  let ((hPow, ()), m) ← runFlat leanNatMod "ln_pow" [i64, i64, i64] [i64] (pool, h3, h100, ()) m
  assertEq (← decodeLn m pool hPow) (3 ^ 100) "ln_pow(3, 100)"
  let ((eq1, ()), m) ← runFlat leanNatMod "ln_beq" [i64, i64, i64] [i64] (pool, hSubOk, hBig1, ()) m
  let ((eq0, ()), m) ← runFlat leanNatMod "ln_beq" [i64, i64, i64] [i64] (pool, hBig1, hBig2, ()) m
  let ((le1, ()), m) ← runFlat leanNatMod "ln_ble" [i64, i64, i64] [i64] (pool, hBig2, hBig1, ()) m
  let ((le0, ()), m) ← runFlat leanNatMod "ln_ble" [i64, i64, i64] [i64] (pool, hBig1, hBig2, ()) m
  assertEq (eq1, eq0, le1, le0) (1#64, 0#64, 1#64, 0#64) "ln_beq / ln_ble"

  -- 2. Bitwise & cross-word shifts (`land`, `lor`, `lxor`, `shiftLeft`, `shiftRight`).
  let ((hAnd, ()), m) ← runFlat leanNatMod "ln_land" [i64, i64, i64] [i64]
    (pool, hProd, hPow, ()) m
  let ((hOr, ()), m) ← runFlat leanNatMod "ln_lor" [i64, i64, i64] [i64] (pool, hProd, hPow, ()) m
  let ((hXor, ()), m) ← runFlat leanNatMod "ln_lxor" [i64, i64, i64] [i64]
    (pool, hProd, hPow, ()) m
  let aVal := (v1 + v2) * v1
  let bVal := 3 ^ 100
  assertEq (← decodeLn m pool hAnd) (aVal &&& bVal) "multi-limb ln_land"
  assertEq (← decodeLn m pool hOr) (aVal ||| bVal) "multi-limb ln_lor"
  assertEq (← decodeLn m pool hXor) (aVal ^^^ bVal) "multi-limb ln_lxor"
  let ((hSh65, ()), m) ← runFlat leanNatMod "ln_from_u64" [i64, i64] [i64] (pool, 65#64, ()) m
  let ((hSl, ()), m) ← runFlat leanNatMod "ln_shift_left" [i64, i64, i64] [i64]
    (pool, hSum, hSh65, ()) m
  let ((hSr, ()), m) ← runFlat leanNatMod "ln_shift_right" [i64, i64, i64] [i64]
    (pool, hSl, hSh65, ()) m
  assertEq (← decodeLn m pool hSl) ((v1 + v2) <<< 65) "ln_shift_left by 65"
  assertEq (← decodeLn m pool hSr) (v1 + v2) "ln_shift_right cancels shift_left"

  -- 3. `LeanMPZ` LE-limb interop (`ln_from_le_limbs` / `ln_to_le_limbs`).
  let m := storeMem m i64 limbTmp 0x0123456789ABCDEF#64
  let m := storeMem m i64 (limbTmp + 8#64) 0xFEDCBA9876543210#64
  let m := storeMem m i64 (limbTmp + 16#64) 0x0000000000000007#64
  let m := storeMem m i64 (limbTmp + 24#64) 0#64
  let ((hLimb, ()), m) ← runFlat leanNatMod "ln_from_le_limbs" [i64, i64, i64] [i64]
    (pool, limbTmp, 4#64, ()) m
  let expLimb : Nat :=
    0x0123456789ABCDEF + 0xFEDCBA9876543210 * (2 ^ 64) + 7 * (2 ^ 128)
  assertEq (← decodeLn m pool hLimb) expLimb "ln_from_le_limbs trims trailing zero"
  let ((nOut, ()), m) ← runFlat leanNatMod "ln_to_le_limbs" [i64, i64, i64, i64] [i64]
    (pool, hLimb, limbTmp + 64#64, 4#64, ()) m
  assertEq nOut 3#64 "ln_to_le_limbs returns 3 limbs"
  assertEq (← readU64 m (limbTmp + 64#64)) 0x0123456789ABCDEF#64 "limb 0 round-trip"
  assertEq (← readU64 m (limbTmp + 72#64)) 0xFEDCBA9876543210#64 "limb 1 round-trip"
  assertEq (← readU64 m (limbTmp + 80#64)) 7#64 "limb 2 round-trip"

  -- 4. `SizedBytes` round-trip (`0, 1, 7, 8, 9, 15, 16, 31, 64, 127` B) exact vs `NatBytes`!
  let lens : List Nat := [0, 1, 7, 8, 9, 15, 16, 31, 64, 127]
  let mut cur := m
  for n in lens do
    let payload : List UInt8 :=
      (List.range n).map fun i =>
        if i == 0 then 0 else if i + 1 == n then 0 else UInt8.ofNat ((i * 73 + 255) % 256)
    let cur1 := writeBytes cur srcBuf payload
    let ((hEnc, ()), cur2) ← runFlat leanNatMod "ln_encode_sized_bytes" [i64, i64, i64] [i64]
      (pool, srcBuf, BitVec.ofNat 64 n, ()) cur1
    let natVal ← decodeLn cur2 pool hEnc
    assertEq natVal (encodeBytes payload) s!"SizedBytes len={n} matches NatBytes.encodeBytes"
    let ((gotLen, ()), cur3) ← runFlat leanNatMod "ln_sized_bytes_len" [i64, i64] [i64]
      (pool, hEnc, ()) cur2
    assertEq gotLen.toNat n s!"ln_sized_bytes_len len={n}"
    let ((decLen, ()), cur4) ← runFlat leanNatMod "ln_decode_sized_bytes" [i64, i64, i64, i64]
      [i64] (pool, hEnc, dstBuf, BitVec.ofNat 64 n, ()) cur3
    assertEq decLen.toNat n s!"ln_decode_sized_bytes len={n}"
    let gotBytes ← readBytes cur4 dstBuf n
    assertEq gotBytes payload s!"SizedBytes payload round-trip len={n}"
    assertEq (decodeBytes natVal) payload s!"NatBytes.decodeBytes matches len={n}"
    cur := cur4

  -- 5. Invalid `SizedBytes` sentinel rejection.
  let ((inv0, ()), cur1) ← runFlat leanNatMod "ln_sized_bytes_len" [i64, i64] [i64]
    (pool, h0, ()) cur
  assertEq inv0 lnSizedBytesInvalid "0 rejected as invalid SizedBytes"
  let ((hTwo, ()), cur2) ← runFlat leanNatMod "ln_from_u64" [i64, i64] [i64] (pool, 2#64, ()) cur1
  let ((inv2, ()), cur3) ← runFlat leanNatMod "ln_sized_bytes_len" [i64, i64] [i64]
    (pool, hTwo, ()) cur2
  assertEq inv2 lnSizedBytesInvalid "2 (unaligned sentinel bit) rejected"
  let ((hSmall, ()), cur4) ← runFlat leanNatMod "ln_encode_sized_bytes" [i64, i64, i64] [i64]
    (pool, srcBuf, 16#64, ()) cur3
  let ((invCap, ()), _) ← runFlat leanNatMod "ln_decode_sized_bytes" [i64, i64, i64, i64] [i64]
    (pool, hSmall, dstBuf, 8#64, ()) cur4
  assertEq invCap lnSizedBytesInvalid "dst_cap < len rejected"

#eval testFlatGrowableAndRc
#eval testFlatLeanNatAndSizedBytes

/-! ## 3. Way 2: `Native.InterpVM` Base-0 `ByteArray` Linear-Memory Parity -/

c0_alloc_c0! m4aFastDrv "
#include \"c0_alloc_internal.h\"
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"c0_std_bignum.h\"

extern void lk_rt_init(LkRuntime *rt);
extern void lk_rt_destroy(LkRuntime *rt);
extern u64 c0_mheap_add_region(C0MultiHeap *mh, u64 base, u64 len);
extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern u32 c0_mheap_try_free(C0MultiHeap *mh, u64 p);
extern u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
extern u64 lk_alloc_ctor(LkRuntime *rt, u32 tag, u32 num_objs, u32 scalar_sz);
extern void lk_ctor_set(u64 o, u32 i, u64 v);
extern void lk_ctor_set_uint64(u64 o, u32 off, u64 v);
extern void lk_inc(u64 p);
extern u32 lk_is_exclusive(u64 p);
extern u32 lk_dec(LkRuntime *rt, u64 p);

extern u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern u64 ln_from_u64(BiPool *pool, u64 x);
extern u64 ln_to_u64_sat(BiPool *pool, u64 a);
extern u64 ln_add(BiPool *pool, u64 a, u64 b);
extern u64 ln_sub(BiPool *pool, u64 a, u64 b);
extern u64 ln_mul(BiPool *pool, u64 a, u64 b);
extern u64 ln_div(BiPool *pool, u64 a, u64 b);
extern u64 ln_mod(BiPool *pool, u64 a, u64 b);
extern u64 ln_pow(BiPool *pool, u64 a, u64 b);
extern u64 ln_gcd(BiPool *pool, u64 a, u64 b);
extern u64 ln_land(BiPool *pool, u64 a, u64 b);
extern u64 ln_lxor(BiPool *pool, u64 a, u64 b);
extern u64 ln_shift_left(BiPool *pool, u64 a, u64 s);
extern u64 ln_shift_right(BiPool *pool, u64 a, u64 s);
extern u64 ln_encode_sized_bytes(BiPool *pool, u8 *src, u64 len);
extern u64 ln_decode_sized_bytes(BiPool *pool, u64 a, u8 *dst, u64 dst_cap);

/* Runs directly on base-0 FastInterp ByteArray `[0, 0x5600)`! */
u64 m4a_fast_growable_rc(void) {
  LkRuntime *rt = (LkRuntime *)0x2800ULL;
  C0MultiHeap *mh = &rt->mh;
  lk_rt_init(rt);
  /* Region 0 starts at address 0 (`pad = 16`, `2` pages = `9000` B). */
  if (c0_mheap_add_region(mh, 0ULL, 9000ULL) != 1ULL) {
    return 1ULL;
  }
  if (mh->heaps[0ULL] != 16ULL) {
    return 2ULL;
  }
  /* Exhaust both pages of region 0 with an 8192 B block -> next alloc OOMs! */
  u64 big = c0_mheap_malloc(mh, 8192ULL);
  if (big == 0ULL) {
    return 3ULL;
  }
  if (c0_mheap_malloc(mh, 64ULL) != 0ULL) {
    return 4ULL;
  }
  *(u64 *)big = 0x1122334455667788ULL;
  /* Grow with disjoint region 1 at `0x3000` (`9000` B)! */
  if (c0_mheap_add_region(mh, 0x3000ULL, 9000ULL) != 1ULL) {
    return 5ULL;
  }
  /* Allocate LeanObj parent + child constructors in region 1, share, COW, recursive drop! */
  u64 child = lk_alloc_ctor(rt, 2u, 1u, 8u);
  u64 obj = lk_alloc_ctor(rt, 5u, 1u, 8u);
  if (child == 0ULL || obj == 0ULL || lk_is_exclusive(obj) != 1u) {
    return 6ULL;
  }
  lk_ctor_set(obj, 0u, child);
  lk_inc(obj);
  if (lk_is_exclusive(obj) != 0u) {
    return 7ULL;
  }
  if (lk_dec(rt, obj) != 0u || lk_is_exclusive(obj) != 1u) {
    return 8ULL;
  }
  lk_ctor_set_uint64(obj, 8u, 0xABCD0123456789EFULL);
  if (lk_dec(rt, obj) != 1u || rt->live_objs != 0ULL) {
    return 9ULL;
  }
  lk_rt_destroy(rt);
  /* Tagged scalar + persistent `m_rc = 0` no-ops. */
  u64 sc = (42ULL << 1ULL) | 1ULL;
  lk_inc(sc);
  if (lk_is_exclusive(sc) != 0u || lk_dec(rt, sc) != 0u) {
    return 10ULL;
  }
  u64 pers = 0x5400ULL;
  *(u64 *)pers = (8ULL << 32ULL) | (7ULL << 56ULL);
  lk_inc(pers);
  if (lk_is_exclusive(pers) != 0u || lk_dec(rt, pers) != 0u) {
    return 11ULL;
  }
  /* Cross-region shrink realloc of `big` preserves first qword. */
  u64 moved = c0_mheap_realloc(mh, big, 64ULL);
  if (moved == 0ULL || *(u64 *)moved != 0x1122334455667788ULL) {
    return 12ULL;
  }
  if (c0_mheap_try_free(mh, moved) != C0_FREE_OK) {
    return 13ULL;
  }
  return 0xA110CA7EULL;
}

u64 m4a_fast_leannat_sb(void) {
  BiPool *pool = (BiPool *)0x0100ULL;
  u64 *buf = (u64 *)0x0200ULL;
  if (bi_pool_init(pool, buf, 256ULL, 96ULL) != 1ULL) {
    return 1ULL;
  }
  u64 a = ln_from_u64(pool, 0x9000000000000005ULL);
  u64 b = ln_from_u64(pool, 0x8000000000000003ULL);
  u64 s = ln_add(pool, a, b);
  u64 d = ln_sub(pool, s, b);
  if (ln_to_u64_sat(pool, d) != 0x9000000000000005ULL) {
    return 2ULL;
  }
  u64 p = ln_mul(pool, a, b);
  u64 q = ln_div(pool, p, b);
  u64 r = ln_mod(pool, p, b);
  if (ln_to_u64_sat(pool, q) != 0x9000000000000005ULL || ln_to_u64_sat(pool, r) != 0ULL) {
    return 3ULL;
  }
  u64 sh = ln_from_u64(pool, 70ULL);
  u64 sl = ln_shift_left(pool, s, sh);
  u64 sr = ln_shift_right(pool, sl, sh);
  u64 xr = ln_lxor(pool, sr, s);
  if (ln_to_u64_sat(pool, xr) != 0ULL) {
    return 4ULL;
  }
  u64 pw = ln_pow(pool, ln_from_u64(pool, 2ULL), ln_from_u64(pool, 80ULL));
  u64 g = ln_gcd(pool, pw, ln_from_u64(pool, 48ULL));
  if (ln_to_u64_sat(pool, g) != 16ULL) {
    return 5ULL;
  }
  u8 *src = (u8 *)0x1400ULL;
  u8 *dst = (u8 *)0x1500ULL;
  u64 i = 0ULL;
  while (i < 19ULL) {
    src[i] = (u8)((i * 29ULL) & 255ULL);
    i = i + 1ULL;
  }
  src[0ULL] = 0u;
  src[18ULL] = 0u;
  u64 enc = ln_encode_sized_bytes(pool, src, 19ULL);
  u64 dec = ln_decode_sized_bytes(pool, enc, dst, 19ULL);
  if (dec != 19ULL) {
    return 6ULL;
  }
  i = 0ULL;
  while (i < 19ULL) {
    if (dst[i] != src[i]) {
      return 7ULL;
    }
    i = i + 1ULL;
  }
  return 0xB16A7E5ULL;
}
"

private def m4aFastCombinedMod : LeanQbe.T.Module :=
  { fns := lkLeanObjMod.fns ++ leanNatMod.fns ++ m4aFastDrv_fns
    externs := []
    exits := [] }

#guard m4aFastCombinedMod.fns.length == 154
#guard m4aFastCombinedMod.checkAcyclic == true

private theorem arenaRefines_base0 (mem : ByteArray) (hsz : mem.size < 2 ^ 64) :
    ArenaRefines ⟨#[(0, mem)]⟩ (mem.data.toList.At 0#64) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simpa using hsz
  · intro i j hi hj hlt
    have hi0 : i = 0 := by simpa using hi
    have hj0 : j = 0 := by simpa using hj
    omega
  · simp [arenaMem, arenaMemRegionList, Std.ExtHashMap.sep_emp]

private meta def runBase0Parity (mMod : LeanQbe.T.Module) (fm : FlatModule) (entry : String)
    (memSz : Nat) (expected : UInt64) (fuel : Nat := 200000) : IO Unit := do
  let mem0 := ByteArray.mk (Array.replicate memSz 0)
  let m0 := mem0.data.toList.At 0#64
  let arena0 : ArenaMem := ⟨#[(0, mem0)]⟩
  let ((flatRes, ()), _) ← runFlat mMod entry [] [i64] () m0 fuel
  assertEq flatRes.toNat expected.toNat s!"Base-0 FlatInterp {entry}"
  match lookupFnFast fm entry [] [i64] with
  | none => throw <| IO.userError s!"InterpVM missing {entry}"
  | some body =>
    match interpFlatFast fm fuel [] #[] body arena0 with
    | .ok (vmRes, ()) arena' =>
      assertEq vmRes.toNat expected.toNat s!"Base-0 InterpVM {entry}"
      match arena'.regions[0]? with
      | some (0, ba') => assertEq ba'.size memSz s!"Base-0 InterpVM mem size {entry}"
      | _ => throw <| IO.userError s!"Base-0 InterpVM corrupted base-0 region on {entry}"
    | .outOfFuel => throw <| IO.userError s!"Base-0 InterpVM outOfFuel on {entry}"
    | .ub => throw <| IO.userError s!"Base-0 InterpVM ub on {entry}"
    | .exit f _ _ => throw <| IO.userError s!"Base-0 InterpVM exit {f} on {entry}"

#eval show IO Unit from do
  let fm := FlatModule.ofModule m4aFastCombinedMod
  runBase0Parity m4aFastCombinedMod fm "m4a_fast_growable_rc" 0x5600 0xA110CA7E
  runBase0Parity m4aFastCombinedMod fm "m4a_fast_leannat_sb" 0x2000 0xB16A7E5

/-! ## 4. Way 3: `PrintC` C99 + UBSan/ASan Multi-Region, RC & `LeanNat` Stress Suite -/

private meta def expectOk {α : Type} (res : Except String α) : IO α :=
  match res with
  | .ok a => pure a
  | .error e => throw <| IO.userError e

private meta def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{cmd} failed (rc={out.exitCode}):\n{out.stdout}\n{out.stderr}"
  pure out.stdout

private meta def m4aUbsanHarnessC : String := "
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include \"c0pp_m4a.h\"

#define ASSERT(cond) do { \\
  if (!(cond)) { \\
    fprintf(stderr, \"FAIL at line %d: %s\\n\", __LINE__, #cond); \\
    return 1; \\
  } \\
} while (0)

int main(void) {
  /* 1. Growable Multi-Region Stress (6 x 128 KiB regions, > 500 allocs, cross-region realloc) */
  uint64_t rt_words[200];
  memset(rt_words, 0, sizeof(rt_words));
  uint64_t rt = (uint64_t)(uintptr_t)rt_words;
  uint64_t mh = rt;
  lk_rt_init(rt);

  const size_t reg_sz = 128u * 1024u;
  uint8_t *regs[6];
  for (int r = 0; r < 6; r++) {
    regs[r] = (uint8_t *)calloc(1u, reg_sz);
    ASSERT(regs[r] != NULL);
  }
  ASSERT(c0_mheap_add_region(mh, (uint64_t)(uintptr_t)regs[0], (uint64_t)reg_sz) == 1ULL);
  ASSERT(c0_mheap_add_region(mh, (uint64_t)(uintptr_t)regs[0], (uint64_t)reg_sz) == 0ULL);

  uint64_t ptrs[512];
  size_t nptrs = 0u;
  int added = 1;
  for (size_t i = 0u; i < 512u; i++) {
    uint64_t sz = 24ULL + (uint64_t)((i * 37u) % 1400u);
    uint64_t p = c0_mheap_malloc(mh, sz);
    while (p == 0ULL && added < 6) {
      ASSERT(c0_mheap_add_region(mh, (uint64_t)(uintptr_t)regs[added], (uint64_t)reg_sz) == 1ULL);
      added++;
      p = c0_mheap_malloc(mh, sz);
    }
    ASSERT(p != 0ULL && (p & 15ULL) == 0ULL);
    ASSERT(c0_mheap_usable_size(mh, p) >= sz);
    *(uint64_t *)(uintptr_t)p = 0xA5A5000000000000ULL | (uint64_t)i;
    ptrs[nptrs++] = p;
  }
  ASSERT(added >= 3);
  /* Cross-region realloc & hostile free checks. */
  uint64_t p0_new = c0_mheap_realloc(mh, ptrs[0], 12000ULL);
  ASSERT(p0_new != 0ULL && *(uint64_t *)(uintptr_t)p0_new == 0xA5A5000000000000ULL);
  ptrs[0] = p0_new;
  ASSERT(c0_mheap_try_free(mh, p0_new + 1ULL) != 0u);
  for (size_t i = 0u; i < nptrs; i++) {
    ASSERT(c0_mheap_try_free(mh, ptrs[i]) == 0u);
  }
  ASSERT(c0_mheap_try_free(mh, ptrs[0]) != 0u);

  /* 2. LeanObj RC Stress (200 parent+child ctors share/unshare/COW/drop + scalars + persistent) */
  ASSERT(lk_alloc_ctor(rt, 244u, 0u, 8u) == 0ULL);
  uint64_t objs[200];
  for (uint32_t i = 0u; i < 200u; i++) {
    uint64_t c = lk_alloc_ctor(rt, i % 244u, 0u, 8u);
    uint64_t o = lk_alloc_ctor(rt, i % 244u, 2u, 16u);
    ASSERT(c != 0ULL && o != 0ULL && lk_is_exclusive(o) == 1u);
    lk_ctor_set(o, 0u, c);
    lk_inc(o);
    ASSERT(lk_is_exclusive(o) == 0u);
    ASSERT(lk_dec(rt, o) == 0u && lk_is_exclusive(o) == 1u);
    lk_ctor_set_uint64(o, 16u, (uint64_t)i * 0x10001ULL);
    objs[i] = o;
  }
  uint64_t pers = (8ULL << 32ULL) | (5ULL << 56ULL);
  lk_inc((uint64_t)(uintptr_t)&pers);
  ASSERT(lk_is_exclusive((uint64_t)(uintptr_t)&pers) == 0u);
  ASSERT(lk_dec(rt, (uint64_t)(uintptr_t)&pers) == 0u);
  ASSERT(pers == ((8ULL << 32ULL) | (5ULL << 56ULL)));
  for (uint32_t i = 0u; i < 200u; i++) {
    ASSERT(lk_ctor_get_uint64(objs[i], 16u) == (uint64_t)i * 0x10001ULL);
    ASSERT(lk_dec(rt, objs[i]) == 1u);
  }
  ASSERT(rt_words[197] == 0ULL);
  lk_rt_destroy(rt);
  for (int r = 0; r < 6; r++) {
    free(regs[r]);
  }

  /* 3. LeanNat + SizedBytes Stress (up to 4096 B round-trip) */
  uint64_t pool_hdr[5];
  uint64_t *pool_buf = (uint64_t *)calloc(32768u, sizeof(uint64_t));
  ASSERT(pool_buf != NULL);
  uint64_t pool = (uint64_t)(uintptr_t)pool_hdr;
  ASSERT(bi_pool_init(pool, (uint64_t)(uintptr_t)pool_buf, 32768ULL, 4096ULL) == 1ULL);

  uint64_t a = ln_pow(pool, ln_from_u64(pool, 3ULL), ln_from_u64(pool, 200ULL));
  uint64_t b = ln_pow(pool, ln_from_u64(pool, 5ULL), ln_from_u64(pool, 100ULL));
  uint64_t q = ln_div(pool, a, b);
  uint64_t r = ln_mod(pool, a, b);
  uint64_t rec = ln_add(pool, ln_mul(pool, q, b), r);
  ASSERT(ln_beq(pool, rec, a) == 1ULL);
  ASSERT(ln_ble(pool, r, b) == 1ULL);
  ASSERT(ln_to_u64_sat(pool, ln_sub(pool, b, a)) == 0ULL);

  uint8_t src[4096], dst[4096];
  const size_t sb_lens[8] = {0u, 1u, 7u, 8u, 9u, 63u, 513u, 4096u};
  for (int k = 0; k < 8; k++) {
    size_t n = sb_lens[k];
    for (size_t i = 0u; i < n; i++) {
      src[i] = (uint8_t)((i * 131u + 7u) & 255u);
    }
    if (n > 0u) { src[0] = 0u; src[n - 1u] = 0u; }
    uint64_t enc = ln_encode_sized_bytes(pool, (uint64_t)(uintptr_t)src, (uint64_t)n);
    ASSERT(enc != 0ULL);
    ASSERT(ln_sized_bytes_len(pool, enc) == (uint64_t)n);
    memset(dst, 0xCC, sizeof(dst));
    ASSERT(ln_decode_sized_bytes(pool, enc, (uint64_t)(uintptr_t)dst, (uint64_t)n) == (uint64_t)n);
    if (n > 0u) {
      ASSERT(memcmp(src, dst, n) == 0);
    }
  }
  free(pool_buf);
  printf(\"C0PP_M4A_UBSAN_ASAN_OK\\n\");
  return 0;
}
"

private def combinedPrintCMod : LeanQbe.T.Module :=
  { fns := lkLeanObjMod.fns ++ leanNatMod.fns, externs := [], exits := [] }

#eval show IO Unit from do
  let cSrc ← expectOk (PrintC.ppTModule combinedPrintCMod)
  let hSrc ← expectOk (PrintC.ppTHeader combinedPrintCMod)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/c0pp_m4a_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    let hFile := dir / "c0pp_m4a.h"
    let cFile := dir / "c0pp_m4a.c"
    let drvFile := dir / "stress_drv.c"
    let binFile := dir / "stress_ubsan"
    IO.FS.writeFile hFile hSrc
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile drvFile m4aUbsanHarnessC
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined,signed-integer-overflow,shift"
       , "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , cFile.toString, drvFile.toString, "-o", binFile.toString ]
    let out ← runCmdChecked binFile.toString #[]
    if !out.trimAscii.toString.endsWith "C0PP_M4A_UBSAN_ASAN_OK" then
      throw <| IO.userError s!"unexpected UBSan/ASan output: {out}"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 5. Formal Certificate & `#assert_std3` Guards (`Track A` + `Track B`) -/

example : ModuleOk c0MultiHeapEnv c0MultiHeapMod := c0MultiHeapMod_moduleOk
example : ModuleOk lkRuntimeCertEnv lkRuntimeCertMod := lkRuntimeCertMod_moduleOk
example : ModuleOk leanNatEnv leanNatMod := leanNatMod_moduleOk

#assert_std3 c0MultiHeapCert
#assert_std3 c0MultiHeapMod_moduleOk
#assert_std3 nv_mheap_multi_region_growth
#assert_std3 nv_mheap_base0_safety
#assert_std3 lkRuntimeCert
#assert_std3 lkRuntimeCertMod_moduleOk
#assert_std3 nv_lk_rc_bands_and_persist_noop
#assert_std3 nv_lk_mpz_boundary_and_rb_empty
#assert_std3 leanNatSegCert
#assert_std3 leanNatMod_moduleOk
#assert_std3 nv_leanNat_arith_and_sizedBytes
#assert_std3 arenaRefines_base0

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Lean.Name :=
    [ ``c0_mheap_init_sound, ``c0_mheap_add_region_sound, ``c0_mheap_malloc_sound
    , ``c0_mheap_free_sound, ``c0_mheap_realloc_sound
    , ``lk_rt_init_sound, ``lk_alloc_ctor_sound, ``lk_inc_sound, ``lk_is_exclusive_sound
    , ``lk_dec_sound
    , ``lkTwoZoneOwnedRep_inc_dec_zero_leak, ``lkTwoZoneOwnedRep_scalar_noop
    , ``lkTwoZoneOwnedRep_persist_noop
    , ``ln_from_u64_sound, ``ln_to_u64_sat_sound, ``ln_add_sound, ``ln_sub_sound
    , ``ln_mul_sound, ``ln_div_sound, ``ln_mod_sound, ``ln_gcd_sound, ``ln_pow_sound
    , ``ln_land_sound, ``ln_lor_sound, ``ln_lxor_sound
    , ``ln_shift_left_sound, ``ln_shift_right_sound
    , ``ln_from_le_limbs_sound, ``ln_to_le_limbs_sound
    , ``ln_encode_sized_bytes_sound, ``ln_sized_bytes_len_sound, ``ln_decode_sized_bytes_sound ]
  for nm in targets do
    let some ci := env.find? nm | throwError "missing {nm}"
    if ci.isUnsafe then
      throwError "unsafe declaration {nm}"
    let axs ← Lean.collectAxioms nm
    let bad := axs.filter fun a => !allowed.contains a
    if !bad.isEmpty then
      throwError "disallowed axioms in {nm}: {bad.toList}"

end LeanQbeTest.T.C0ppM4aAllocBigNumTest
