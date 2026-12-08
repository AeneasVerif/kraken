/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Std.Alloc.Src.PageBuddy
import LeanQbe.T.Std.Alloc.Spec.Base
import LeanQbe.T.Std.Alloc.Spec.Buddy
import LeanQbe.T.Std.Alloc.Proofs.BuddyCert
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.Legal
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.Std.Alloc.Spec.Base
meta import LeanQbe.T.Std.Alloc.Proofs.BuddyCert
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Legal
meta import LeanQbe.T.Native.Std3Guard

/-!
# Phase 1a `C0Alloc` Page-Buddy Verification & Executable Test Suite

Checks:
1. Structural, ABI (`<= 4` args), acyclicity, `0` externs / `0` exits, struct sizes
   (`48` B / `80` B), and multi-target IL legality (`aarch64`, `x64*`, `scalar64`).
2. `PrintC.ppTModule` and `PrintC.ppTHeader` C99 emission checks.
3. Executable `FlatInterp` end-to-end tests: nonzero base `init -> alloc (0, 2, 0) -> out-of-order
   free (2, 0, 0) -> full coalescing to single order-3 block`, base-0 `pool_base == 0` safety, and
   all boundary/error paths (zero cap, wraparound, too-small cap, OOM, `ord >= 24`).
4. Formal `ModuleOk`, non-vacuity, and `#assert_std3` guards.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.C0AllocBuddyTest

open LeanQbe.T
open LeanQbe.T.Std.Alloc.Src.PageBuddy
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Buddy
open LeanQbe.T.Std.Alloc.Proofs.Lib
open LeanQbe.T.Std.Alloc.Proofs.BuddyCert

/-! ## 1. Structural, ABI, Struct Layout, PrintC, PrintQbe & IL Legality Guards -/

#guard c0BuddyMod.fns.length == 6
#guard (c0BuddyMod.fns.map Fn.name).eraseDups.length == 6
#guard c0BuddyMod.checkAcyclic == true
#guard c0BuddyMod.externs.isEmpty
#guard c0BuddyMod.exits.isEmpty
#guard c0BuddyMod.fns.all fun f => f.as.length ≤ 4
#guard C0PageMeta.sizeof == 48
#guard C0HeapHdr.sizeof == 80

#guard (PrintC.ppTModule c0BuddyMod).isOk
#guard (PrintC.ppTHeader c0BuddyMod).isOk

#guard
  match PrintC.ppTHeader c0BuddyMod with
  | .ok hdr =>
    hdr.contains "c0_heap_init(" &&
    hdr.contains "c0_buddy_alloc(" &&
    hdr.contains "c0_buddy_free(" &&
    hdr.contains "c0_buddy_free_range("
  | .error _ => false

#guard [LegalTarget.aarch64, .scalar64, .x64, .x64SSE, .x64AVX2, .x64AVX512].all fun t =>
  c0BuddyMod.fns.all fun f => f.body.isLegal t

/-! ## 2. Executable `FlatInterp` Tests (Nonzero Base, Base-0 & Boundary Paths) -/

private meta def runInit (m : Mem 64) (poolBase poolCap : BitVec 64) :
    IO (BitVec 64 × Mem 64) :=
  match interpModule c0BuddyMod 200000 "c0_heap_init" [i64, i64] [i64]
      (poolBase, poolCap, ()) m with
  | .ok (h, ()) m' => pure (h, m')
  | .outOfFuel => throw <| IO.userError "c0_heap_init: outOfFuel"
  | .ub => throw <| IO.userError "c0_heap_init: ub"
  | .exit f _ _ => throw <| IO.userError s!"c0_heap_init: exit {f}"

private meta def runAlloc (m : Mem 64) (h : BitVec 64) (ord : BitVec 32) :
    IO (BitVec 32 × Mem 64) :=
  match interpModule c0BuddyMod 200000 "c0_buddy_alloc" [i64, i32] [i32] (h, ord, ()) m with
  | .ok (pidx, ()) m' => pure (pidx, m')
  | .outOfFuel => throw <| IO.userError "c0_buddy_alloc: outOfFuel"
  | .ub => throw <| IO.userError "c0_buddy_alloc: ub"
  | .exit f _ _ => throw <| IO.userError s!"c0_buddy_alloc: exit {f}"

private meta def runFree (m : Mem 64) (h : BitVec 64) (pidx ord : BitVec 32) :
    IO (Mem 64) :=
  match interpModule c0BuddyMod 200000 "c0_buddy_free" [i64, i32, i32] []
      (h, pidx, ord, ()) m with
  | .ok () m' => pure m'
  | .outOfFuel => throw <| IO.userError "c0_buddy_free: outOfFuel"
  | .ub => throw <| IO.userError "c0_buddy_free: ub"
  | .exit f _ _ => throw <| IO.userError s!"c0_buddy_free: exit {f}"

#eval show IO Unit from do
  let assertEq {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit :=
    if got != exp then
      throw <| IO.userError s!"{msg}: got {repr got}, expected {repr exp}"
    else pure ()

  -- 1. Error paths (`pool_cap == 0`, wraparound, too-small buffer).
  let (hZero, _) ← runInit (∅ : Mem 64) 0x10000#64 0#64
  assertEq hZero 0#64 "zero cap"
  let (hWrap, _) ← runInit (∅ : Mem 64) 0xFFFFFFFFFFFFF000#64 8192#64
  assertEq hWrap 0#64 "wraparound"
  let (hSmall, _) ← runInit (∅ : Mem 64) 0#64 4431#64
  assertEq hSmall 0#64 "base-0 too small"

  -- 2. Nonzero-base lifecycle: `init -> alloc (0, 2, 0) -> out-of-order free (2, 0, 0) ->
  --    coalesce`.
  let m0 := nvRawMem 0x10000#64
  let (h, m1) ← runInit m0 0x10000#64 33500#64
  assertEq h 0x10000#64 "nonzero h"
  assertEq (loadVal m1 i32 (h + 72#64)) (some 8#32) "num_pages == 8"
  assertEq (loadVal m1 i32 (h + 76#64)) (some 8#32) "free_pages == 8"
  assertEq (loadVal m1 i64 (h + 40#64)) (some 8#64) "buddy_nonempty == 1<<3"
  assertEq (loadVal m1 i32 (h + 80#64 + 12#64)) (some 0#32) "buddy_head[3] == 0"

  let (pBad, m1b) ← runAlloc m1 h 24#32
  assertEq pBad nilPage "ord >= 24 returns NIL"
  let (pOom, m1c) ← runAlloc m1b h 4#32
  assertEq pOom nilPage "order 4 OOM on 8-page heap"

  let (p1, m2) ← runAlloc m1c h 0#32
  let (p2, m3) ← runAlloc m2 h 2#32
  let (p3, m4) ← runAlloc m3 h 0#32
  assertEq (loadVal m4 i32 (h + 76#64)) (some 2#32) "free_pages after (0, 2, 0) == 2"
  assertEq (p1 != nilPage && p2 != nilPage && p3 != nilPage) true "all 3 allocs succeeded"
  assertEq (p2.toNat % 4 == 0) true "order-2 block 4-page aligned"

  -- Free out-of-order: `p2` (ord 2), then `p1` (ord 0), then `p3` (ord 0).
  let m5 ← runFree m4 h p2 2#32
  let m6 ← runFree m5 h p1 0#32
  let m7 ← runFree m6 h p3 0#32
  assertEq (loadVal m7 i32 (h + 76#64)) (some 8#32) "coalesced free_pages == 8"
  assertEq (loadVal m7 i64 (h + 40#64)) (some 8#64) "coalesced buddy_nonempty == 1<<3"
  assertEq (loadVal m7 i32 (h + 80#64 + 12#64)) (some 0#32) "coalesced buddy_head[3] == 0"

  -- 3. Base-0 (`pool_base == 0`) FastInterp safety.
  let b0 := nvRawMem 0#64
  let (hb, mb1) ← runInit b0 0#64 33500#64
  assertEq hb 16#64 "base-0 h == 16"
  assertEq (loadVal mb1 i64 (hb + 24#64)) (some 672#64) "base-0 data_base == 672 >= 336"
  let (pb, mb2) ← runAlloc mb1 hb 0#32
  assertEq (pb != nilPage) true "base-0 alloc succeeded"
  let mb3 ← runFree mb2 hb pb 0#32
  assertEq (loadVal mb3 i32 (hb + 76#64)) (some 8#32) "base-0 coalesced free_pages == 8"
  assertEq (loadVal mb3 i64 (hb + 40#64)) (some 8#64) "base-0 coalesced buddy_nonempty == 1<<3"

/-! ## 3. Formal Certificate & `#assert_std3` Guards -/

example : ModuleOk c0BuddyEnv c0BuddyMod := c0BuddyMod_moduleOk

#assert_std3 c0BuddyMod_moduleOk
#assert_std3 c0_heap_init_sound
#assert_std3 c0_buddy_alloc_sound
#assert_std3 c0_buddy_free_sound
#assert_std3 c0_buddy_free_range_sound
#assert_std3 c0_buddy_free_large_sound
#assert_std3 HeapInv.destroy
#assert_std3 coalesced_single_block_of_pow2
#assert_std3 nv_buddy_lifecycle_nonzero
#assert_std3 nv_buddy_base0_safety

end LeanQbeTest.T.C0AllocBuddyTest
