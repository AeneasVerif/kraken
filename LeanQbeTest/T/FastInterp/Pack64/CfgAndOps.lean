/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64

/-!
# FastInterp Pack64 CFG-Safety, Dirty-Frame & Promoted Opcodes (`Pack64.CfgAndOps`)

Sharded from `FastInterpPack64Test` (Sections 3b, 3d, 3e):
- Negative `verifySuperWords` / `checkPacked` CFG-safety tests.
- Dirty-frame gate, limb side-table negative checks & `CallBank` dirty reuse.
- Promoted opcodes (`114..126`) zero-cold encoding & decode round-trip.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.Pack64.CfgAndOps

open LeanQbe.T.FastInterp

/-! ## 1. Negative `verifySuperWords` / `checkPacked` CFG-Safety Test -/

#guard
  let P : Prog := {
    code := #[.jmp 1, .movI 0 1, .movI 1 2, .ret 0]
    fns := #[⟨0, 4, 0, 1, 2⟩]
    fnNames := #["f"] }
  let pp := packProg P
  let plan := scanSuperOps P
  -- `pc=1` is jump target of `.jmp 1`, `pc=2` is interior (`movI -> movI` is op `43`).
  -- Fusing `(pc=1, pc=2)` is legal; forging op `43` at `pc=0` (`jmp 1` crossing target `pc=1`)
  -- or forging op `43` at `pc=2` (`movI -> ret`, wrong component + `.ret`) must be rejected!
  let pBadCross := { pp with words := pp.words.set! 0 43 }
  let pBadComp := { pp with words := pp.words.set! (2 * 8) 43 }
  checkPacked P pp && verifySuperScan P plan && (plan[1]! == 16) &&
    !checkPacked P pBadCross && !checkPacked P pBadComp &&
    !verifySuperWords P pBadCross.words && !verifySuperWords P pBadComp.words

/-! ## 2. Dirty-Frame Gate, Limb Side-Table Negative Checks & `CallBank` Dirty Reuse -/

#guard
  -- Uninit-entry read: `arity = 0`, `numSlots = 2`, reads slot `1` before writing it.
  -- `packProg` must set `dirtyOk = false`, and forging `dirtyOk = true` or a bogus `limbs`
  -- side-table entry must be rejected by `checkPacked`.
  let pUninit : Prog := {
    code := #[.ret 1]
    fns := #[⟨0, 1, 0, 1, 2⟩]
    fnNames := #["bad_uninit"] }
  let ppU := packProg pUninit
  let ppForgeDirty := { ppU with dirtyOk := true }
  let ppForgeLimb := { ppU with limbs := #[default] }
  -- Clean caller + callee exercising dirty recycled `CallBank` frames across repeated calls:
  -- fn 0 (`main`, 2 slots): call f(10) -> s0, call f(20) -> s1, add s0 s1 -> s0, ret s0.
  -- fn 1 (`f`, 1 arg, 4 slots): writes dirty non-zero temporaries to slots 1..3, returns a + 7.
  let pClean : Prog := {
    code := #[
      .movI 0 10, .call 1 0 0, .movI 1 20, .call 1 1 1,
      .addM 0 0 1 0xffffffffffffffff, .ret 0,
      .movI 1 0xdeadbeef, .movI 2 0xcafebabe, .movI 3 0x12345678,
      .addI 0 0 7 0xffffffffffffffff, .ret 0]
    fns := #[⟨0, 6, 0, 1, 2⟩, ⟨6, 5, 1, 1, 4⟩]
    fnNames := #["main", "f"] }
  let ppC := packProg pClean
  let ppCForgeLimb := { ppC with limbs := #[default] }
  checkPacked pUninit ppU && !ppU.dirtyOk &&
    !checkPacked pUninit ppForgeDirty && !checkPacked pUninit ppForgeLimb &&
    checkPacked pClean ppC && ppC.dirtyOk && ppC.limbs.isEmpty &&
    !checkPacked pClean ppCForgeLimb

/-! ## 3. Promoted Opcodes (`114..126`) Zero-Cold Encoding & Decode Round-Trip -/

#guard
  let m64 : UInt64 := 0xffffffffffffffff
  let m32 : UInt64 := 0xffffffff
  let pPromo : Prog := {
    code := #[
      .addI 0 0 0x9e3779b97f4a7c15 m64,
      .mulI 0 0 0xbf58476d1ce4e5b9 m64,
      .subI 0 0 0x94d049bb133111eb m64,
      .sext 1 0 32 m64,
      .ashrI 2 1 63 0 m64,
      .negM 2 2 m64,
      .shlM 3 0 1 32 m32,
      .lshr 3 3 1 32,
      .notM 3 3 m32,
      .cmpI 6 4 0 5 32,
      .cmpI 7 4 0 5 32,
      .cmpI 8 4 0 0 0,
      .cmpI 9 4 0 0 0,
      .ret 0]
    fns := #[⟨0, 14, 1, 1, 5⟩]
    fnNames := #["promo114_126"] }
  let pp := packProg pPromo
  let pBad127 := { pp with words := pp.words.set! 0 127 }
  let opsOk := (List.range 13).all fun i => pp.words[i * 8]! == UInt8.ofNat (114 + i)
  checkPacked pPromo pp && pp.cold.isEmpty && opsOk && !checkPacked pPromo pBad127

end LeanQbeTest.T.FastInterp.Pack64.CfgAndOps
