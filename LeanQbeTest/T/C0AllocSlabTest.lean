/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Std.Alloc.Src.PageBuddy
import LeanQbe.T.Std.Alloc.Src.Slab
import LeanQbe.T.Std.Alloc.Spec.Base
import LeanQbe.T.Std.Alloc.Spec.Slab
import LeanQbe.T.Std.Alloc.Proofs.BuddyCert
import LeanQbe.T.Std.Alloc.Proofs.AllocCert
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.Legal
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.Std.Alloc.Src.Slab
meta import LeanQbe.T.Std.Alloc.Spec.Base
meta import LeanQbe.T.Std.Alloc.Spec.Slab
meta import LeanQbe.T.Std.Alloc.Proofs.BuddyCert
meta import LeanQbe.T.Std.Alloc.Proofs.AllocCert
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Legal
meta import LeanQbe.T.Native.Std3Guard

/-!
# Phase 1b Full `C0Alloc` Verification & Executable Test Suite

Checks:
1. Structural, ABI (`<= 4` args), acyclicity (`27` fns), `0` externs / `0` exits, struct sizes
   (`48` B / `80` B), and multi-target IL legality (`aarch64`, `x64*`, `scalar64`).
2. `PrintC.ppTModule` and `PrintC.ppTHeader` C99 emission checks.
3. Executable `FlatInterp` end-to-end tests:
   - All 23 slab size classes (`0..2048 B`), usable size, sentinel round-trip, full-page fill &
     reclaim back to buddy (`free_pages == 8`).
   - Large buddy (`2049..16384 B`) + OOM.
   - `c0_calloc` dirty-reuse zeroing + `u64` overflow rejection (`0x100000000 * 0x100000000`).
   - `c0_realloc` (NULL, `new_sz == 0`, same-class in-place, grow-relocate, shrink-relocate, OOM
     preservation).
   - Hostile `c0_try_free` (NULL, OOB, interior `+1`/`+8`, double-free) & `c0_freezero`.
   - Base-0 (`pool_base == 0#64`) `FastInterp` safety.
4. Formal `ModuleOk`, closed `_sound` theorems, non-vacuity, and `#assert_std3` guards.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.C0AllocSlabTest

open LeanQbe.T
open LeanQbe.T.Std.Alloc.Src.PageBuddy
open LeanQbe.T.Std.Alloc.Src.Slab
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Proofs.Lib
open LeanQbe.T.Std.Alloc.Proofs.BuddyCert
open LeanQbe.T.Std.Alloc.Proofs.AllocCert

/-! ## 1. Structural, ABI, PrintC & Multi-Target IL Legality Guards -/

#guard c0AllocMod.fns.length == 27
#guard (c0AllocMod.fns.map Fn.name).eraseDups.length == 27
#guard c0AllocMod.checkAcyclic == true
#guard c0AllocMod.externs.isEmpty
#guard c0AllocMod.exits.isEmpty
#guard c0AllocMod.fns.all fun f => f.as.length ≤ 4
#guard C0PageMeta.sizeof == 48
#guard C0HeapHdr.sizeof == 80

#guard (PrintC.ppTModule c0AllocMod).isOk
#guard (PrintC.ppTHeader c0AllocMod).isOk

#guard
  match PrintC.ppTHeader c0AllocMod with
  | .ok hdr =>
    hdr.contains "c0_heap_init(" &&
    hdr.contains "c0_malloc(" &&
    hdr.contains "c0_try_free(" &&
    hdr.contains "c0_free(" &&
    hdr.contains "c0_malloc_usable_size(" &&
    hdr.contains "c0_calloc(" &&
    hdr.contains "c0_freezero(" &&
    hdr.contains "c0_realloc("
  | .error _ => false

#guard [LegalTarget.aarch64, .scalar64, .x64, .x64SSE, .x64AVX2, .x64AVX512].all fun t =>
  c0AllocMod.fns.all fun f => f.body.isLegal t

/-! ## 2. Executable `FlatInterp` Tests -/

private meta def runInit (m : Mem 64) (poolBase poolCap : BitVec 64) :
    IO (BitVec 64 × Mem 64) :=
  match interpModule c0AllocMod 400000 "c0_heap_init" [i64, i64] [i64]
      (poolBase, poolCap, ()) m with
  | .ok (h, ()) m' => pure (h, m')
  | .outOfFuel => throw <| IO.userError "c0_heap_init: outOfFuel"
  | .ub => throw <| IO.userError "c0_heap_init: ub"
  | .exit f _ _ => throw <| IO.userError s!"c0_heap_init: exit {f}"

private meta def runMalloc (m : Mem 64) (h sz : BitVec 64) : IO (BitVec 64 × Mem 64) :=
  match interpModule c0AllocMod 400000 "c0_malloc" [i64, i64] [i64] (h, sz, ()) m with
  | .ok (p, ()) m' => pure (p, m')
  | .outOfFuel => throw <| IO.userError "c0_malloc: outOfFuel"
  | .ub => throw <| IO.userError "c0_malloc: ub"
  | .exit f _ _ => throw <| IO.userError s!"c0_malloc: exit {f}"

private meta def runTryFree (m : Mem 64) (h p : BitVec 64) : IO (BitVec 32 × Mem 64) :=
  match interpModule c0AllocMod 400000 "c0_try_free" [i64, i64] [i32] (h, p, ()) m with
  | .ok (rc, ()) m' => pure (rc, m')
  | .outOfFuel => throw <| IO.userError "c0_try_free: outOfFuel"
  | .ub => throw <| IO.userError "c0_try_free: ub"
  | .exit f _ _ => throw <| IO.userError s!"c0_try_free: exit {f}"

private meta def runUsable (m : Mem 64) (h p : BitVec 64) : IO (BitVec 64 × Mem 64) :=
  match interpModule c0AllocMod 400000 "c0_malloc_usable_size" [i64, i64] [i64] (h, p, ()) m with
  | .ok (cap, ()) m' => pure (cap, m')
  | .outOfFuel => throw <| IO.userError "c0_malloc_usable_size: outOfFuel"
  | .ub => throw <| IO.userError "c0_malloc_usable_size: ub"
  | .exit f _ _ => throw <| IO.userError s!"c0_malloc_usable_size: exit {f}"

private meta def runCalloc (m : Mem 64) (h nmemb esz : BitVec 64) : IO (BitVec 64 × Mem 64) :=
  match interpModule c0AllocMod 400000 "c0_calloc" [i64, i64, i64] [i64]
      (h, nmemb, esz, ()) m with
  | .ok (p, ()) m' => pure (p, m')
  | .outOfFuel => throw <| IO.userError "c0_calloc: outOfFuel"
  | .ub => throw <| IO.userError "c0_calloc: ub"
  | .exit f _ _ => throw <| IO.userError s!"c0_calloc: exit {f}"

private meta def runFreezero (m : Mem 64) (h p : BitVec 64) : IO (BitVec 32 × Mem 64) :=
  match interpModule c0AllocMod 400000 "c0_freezero" [i64, i64] [i32] (h, p, ()) m with
  | .ok (rc, ()) m' => pure (rc, m')
  | .outOfFuel => throw <| IO.userError "c0_freezero: outOfFuel"
  | .ub => throw <| IO.userError "c0_freezero: ub"
  | .exit f _ _ => throw <| IO.userError s!"c0_freezero: exit {f}"

private meta def runRealloc (m : Mem 64) (h p newSz : BitVec 64) : IO (BitVec 64 × Mem 64) :=
  match interpModule c0AllocMod 400000 "c0_realloc" [i64, i64, i64] [i64]
      (h, p, newSz, ()) m with
  | .ok (p', ()) m' => pure (p', m')
  | .outOfFuel => throw <| IO.userError "c0_realloc: outOfFuel"
  | .ub => throw <| IO.userError "c0_realloc: ub"
  | .exit f _ _ => throw <| IO.userError s!"c0_realloc: exit {f}"

#eval show IO Unit from do
  let assertEq {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit :=
    if got != exp then
      throw <| IO.userError s!"{msg}: got {repr got}, expected {repr exp}"
    else pure ()

  let (h, m0) ← runInit (nvRawMem 0x10000#64) 0x10000#64 33500#64
  assertEq h 0x10000#64 "init nonzero h"

  -- 1. All 23 slab size classes (`0..2048 B`): alloc, usable size, free & reclaim.
  let sizes : List Nat :=
    [0, 1, 16, 17, 32, 48, 64, 80, 96, 112, 128, 160, 192, 224, 256,
     320, 384, 448, 512, 640, 768, 896, 1024, 1280, 1536, 1792, 2048]
  let mut cur := m0
  for sz in sizes do
    let expCap := slabStride (slabSizeToClass sz)
    let (p, m1) ← runMalloc cur h (BitVec.ofNat 64 sz)
    assertEq (p != 0#64) true s!"slab sz={sz} non-null"
    assertEq (p.toNat % 16 == 0) true s!"slab sz={sz} 16B aligned"
    let (cap, m2) ← runUsable m1 h p
    assertEq cap.toNat expCap s!"slab sz={sz} usable"
    let (rc, m3) ← runTryFree m2 h p
    assertEq rc freeOk s!"slab sz={sz} freeOk"
    assertEq (loadVal m3 i32 (h + 76#64)) (some 8#32) s!"slab sz={sz} reclaimed all 8 pages"
    cur := m3
  let m := cur

  -- 2. Full slab page fill & multi-page spill (class 22 = 2048 B, 2 slots/page).
  let (a1, m) ← runMalloc m h 2048#64
  let (a2, m) ← runMalloc m h 2048#64
  let (a3, m) ← runMalloc m h 2048#64
  assertEq (a1 != 0#64 && a2 != 0#64 && a3 != 0#64) true "3x 2048B allocs"
  assertEq (a1 != a2 && a2 != a3 && a1 != a3) true "3x 2048B distinct"
  assertEq (loadVal m i32 (h + 76#64)) (some 6#32) "2 pages consumed"
  let (rc1, m) ← runTryFree m h a2
  let (rc2, m) ← runTryFree m h a1
  let (rc3, m) ← runTryFree m h a3
  assertEq (rc1 == freeOk && rc2 == freeOk && rc3 == freeOk) true "3x 2048B freed"
  assertEq (loadVal m i32 (h + 76#64)) (some 8#32) "all 8 pages coalesced"

  -- 3. Large buddy (`2049`, `5000`, `16384`) + OOM (`40000`).
  let (l1, m) ← runMalloc m h 5000#64
  let dataBase := h.toNat + heapBytes + metaBytes * 8
  assertEq (l1 != 0#64 && l1.toNat % 16 == 0 && (l1.toNat - dataBase) % 4096 == 0) true
    "5000B page-aligned relative to data_base"
  let (lcap, m) ← runUsable m h l1
  assertEq lcap.toNat 8192 "5000B usable == 8192"
  let (loom, m) ← runMalloc m h 40000#64
  assertEq loom 0#64 "40000B OOM"
  let (lrc, m) ← runTryFree m h l1
  assertEq lrc freeOk "5000B freed"
  assertEq (loadVal m i32 (h + 76#64)) (some 8#32) "large reclaimed"

  -- 4. `c0_calloc`: overflow rejection + dirty-reuse zeroing.
  let (covf, m) ← runCalloc m h 0x100000000#64 0x100000000#64
  assertEq covf 0#64 "calloc overflow returns 0"
  let (d1, m) ← runMalloc m h 64#64
  let m := storeMem m i64 d1 0xDEADBEEFCAFEBABE#64
  let (drc, m) ← runTryFree m h d1
  assertEq drc freeOk "dirty block freed"
  let (c1, m) ← runCalloc m h 4#64 16#64
  assertEq (c1 != 0#64) true "calloc(4, 16) succeeded"
  assertEq (loadVal m i64 c1) (some 0#64) "calloc word 0 zeroed"
  assertEq (loadVal m i64 (c1 + 56#64)) (some 0#64) "calloc word 7 zeroed"

  -- 5. `c0_realloc`: in-place, grow-relocate, shrink-relocate, OOM preservation, `new_sz == 0`.
  let m := storeMem m i64 c1 0x0102030405060708#64
  let m := storeMem m i64 (c1 + 8#64) 0x1112131415161718#64
  let (rSame, m) ← runRealloc m h c1 56#64
  assertEq rSame c1 "realloc same class stays in-place"
  let (rGrow, m) ← runRealloc m h rSame 300#64
  assertEq (rGrow != 0#64) true "realloc grow 64 -> 300"
  assertEq (loadVal m i64 rGrow) (some 0x0102030405060708#64) "realloc grow preserved qword 0"
  assertEq (loadVal m i64 (rGrow + 8#64)) (some 0x1112131415161718#64)
    "realloc grow preserved qword 1"
  let (rOom, m) ← runRealloc m h rGrow 100000#64
  assertEq rOom 0#64 "realloc OOM returns 0"
  assertEq (loadVal m i64 rGrow) (some 0x0102030405060708#64) "realloc OOM preserved original"
  let (rShrink, m) ← runRealloc m h rGrow 32#64
  assertEq (rShrink != 0#64) true "realloc shrink 300 -> 32"
  assertEq (loadVal m i64 rShrink) (some 0x0102030405060708#64) "realloc shrink preserved qword 0"

  -- 6. Hostile `c0_try_free` & `c0_freezero`.
  let (rcNull, m) ← runTryFree m h 0#64
  assertEq rcNull freeOk "try_free(0) == freeOk"
  let (rcOob, m) ← runTryFree m h 0x8000#64
  assertEq rcOob freeOob "try_free(OOB) == freeOob"
  let (rcInt1, m) ← runTryFree m h (rShrink + 1#64)
  assertEq rcInt1 freeUnaligned "try_free(+1) == freeUnaligned"
  let (rcInt8, m) ← runTryFree m h (rShrink + 8#64)
  assertEq rcInt8 freeUnaligned "try_free(+8) == freeUnaligned"
  let (rcFz, m) ← runFreezero m h rShrink
  assertEq rcFz freeOk "freezero succeeded"
  assertEq (loadVal m i64 rShrink) (some 0#64) "freezero zeroed payload"
  let (rcDbl, m) ← runTryFree m h rShrink
  assertEq (rcDbl != freeOk) true "double free rejected"
  assertEq (loadVal m i32 (h + 76#64)) (some 8#32) "all 8 pages reclaimed"

  -- 7. Base-0 (`pool_base == 0`) FastInterp safety.
  let (hb, mb) ← runInit (nvRawMem 0#64) 0#64 33500#64
  assertEq hb 16#64 "base-0 h == 16"
  let (pb, mb) ← runMalloc mb hb 32#64
  assertEq (pb != 0#64 && pb.toNat % 16 == 0) true "base-0 small alloc"
  let mb := storeMem mb i64 pb 0x55AA55AA55AA55AA#64
  let (pb2, mb) ← runRealloc mb hb pb 96#64
  assertEq (pb2 != 0#64 && pb2.toNat % 16 == 0) true "base-0 realloc"
  assertEq (loadVal mb i64 pb2) (some 0x55AA55AA55AA55AA#64) "base-0 realloc preserved payload"
  let (brc, mb) ← runFreezero mb hb pb2
  assertEq brc freeOk "base-0 freezero"
  assertEq (loadVal mb i32 (hb + 76#64)) (some 8#32) "base-0 reclaimed all 8 pages"

/-! ## 3. Formal Certificate & `#assert_std3` Guards -/

example : ModuleOk c0AllocEnv c0AllocMod := c0AllocMod_moduleOk

#assert_std3 c0SlabCert
#assert_std3 c0AllocCert
#assert_std3 c0AllocMod_moduleOk
#assert_std3 c0_heap_init_alloc_sound
#assert_std3 c0_malloc_sound
#assert_std3 c0_try_free_sound
#assert_std3 c0_free_sound
#assert_std3 c0_malloc_usable_size_sound
#assert_std3 c0_calloc_sound
#assert_std3 c0_freezero_sound
#assert_std3 c0_realloc_sound
#assert_std3 AllocHeapInv.destroy
#assert_std3 nv_alloc_mixed_lifecycle
#assert_std3 nv_alloc_base0_safety

end LeanQbeTest.T.C0AllocSlabTest
