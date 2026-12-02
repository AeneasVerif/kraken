/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.Arith

/-!
# Shared Pure Helpers for `Proofs.Definition` DFa1 (`Proofs.Definition.Fa1Basic`)

Pure BitVec, arithmetic, index-calculation, and `FidK6BufOk` preservation lemmas shared
across the DFa1 FrameCalc proofs (`0` `Proof.*` imports, `0` `Src.*` imports, `0` `public section`,
`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. `fidK6MaxV` BitVec 64 Equivalence -/

public theorem fidK6MaxV_bv64_eq {cap : Nat} (hlt : cap < 2 ^ 64) :
    let cap64 := BitVec.ofNat 64 cap
    let r64 : BitVec 64 :=
      if cap64 < 16384#64 then 0#64
      else if 524288#64 ≤ cap64 then 8192#64
      else
        let raw := ((cap64 - 4224#64) / 64#64) &&& 0xFFFFFFFFFFFFFFC0#64
        if raw < 256#64 then 256#64 else if 8192#64 < raw then 8192#64 else raw
    r64 = BitVec.ofNat 64 (fidK6MaxV cap) := by
  grind [fidK6MaxV]

/-! ## 2. BitVec & Arithmetic Helpers -/

public theorem fa1_bv32_lshr1 (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by
  grind

public theorem fa1_bv32_shl1 {x : BitVec 32} (hx : 2 * x.toNat < 2 ^ 32) :
    (x <<< 1#32).toNat = 2 * x.toNat := by
  grind

public theorem fa1_bv32_shl2 {x : BitVec 32} (hx : 4 * x.toNat < 2 ^ 32) :
    (x <<< 2#32).toNat = 4 * x.toNat := by
  grind

public theorem fa1_bv32_shl1_or1 {x : BitVec 32} (hx : 2 * x.toNat + 1 < 2 ^ 32) :
    ((x <<< 1#32) ||| 1#32).toNat = 2 * x.toNat + 1 := by
  have : 2 * x.toNat ||| 1 = 2 * x.toNat + 1 :=
    (Nat.two_pow_add_eq_or_of_lt (i := 1) (by omega) x.toNat).symm
  grind

public theorem fa1_bv32_xor1_toNat (l : BitVec 32) :
    (l ^^^ 1#32).toNat = l.toNat + 1 - 2 * (l.toNat % 2) :=
  Nat.eq_of_testBit_eq fun i => by cases i <;> grind

public theorem fa1_bv32_xor1_lt {n : Nat} (l : BitVec 32) (hl : l.toNat < 2 * n) :
    (l ^^^ 1#32).toNat < 2 * n := by
  grind [fa1_bv32_xor1_toNat]

public theorem fa1_bv32_add1 {x : BitVec 32} (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  grind

public theorem fa1_bv32_sub1 {x : BitVec 32} (hx : 0 < x.toNat) :
    (x - 1#32).toNat = x.toNat - 1 := by
  grind

public theorem fa1_bv32_and_ffff (x : BitVec 32) :
    (x &&& 0xFFFF#32).toNat = x.toNat % 65536 := by
  grind

public theorem fa1_bv32_and_ffff_le (x : BitVec 32) :
    (x &&& 0xFFFF#32).toNat ≤ 65535 := by
  grind

public theorem fa1_bv32_and_litMask (x : BitVec 32) :
    (x &&& 0x7FFFFFFF#32).toNat = x.toNat % 2 ^ 31 := by
  grind

public theorem fa1_slot_xor1_lt (w : BitVec 32) :
    ((w &&& 1#32) ^^^ 1#32).toNat < 2 := by
  grind [fa1_bv32_xor1_toNat]

public theorem fa1_arr32_mul4_div4 (idx : BitVec 32) :
    (idx.setWidth 64 * 4#64).toNat / 4 = idx.toNat := by
  grind

public theorem fa1_k6_off_k (mv : BitVec 32) {k : Nat}
    (hmv : mv.toNat ≤ 8192) (hk : k ≤ 45) :
    (4224#32 + BitVec.ofNat 32 k * mv).toNat = 4224 + k * mv.toNat := by
  have := Nat.mul_le_mul hk hmv; grind

public theorem fa1_k6_off_add (mv : BitVec 32) {k : Nat} (x : BitVec 32)
    (hmv : mv.toNat ≤ 8192) (hk : k ≤ 45) (hx : x.toNat < 2 ^ 30) :
    (4224#32 + BitVec.ofNat 32 k * mv + x).toNat = 4224 + k * mv.toNat + x.toNat := by
  have := Nat.mul_le_mul hk hmv; grind

public theorem fa1_k6_off_add2 (mv x y : BitVec 32) {k : Nat}
    (hmv : mv.toNat ≤ 8192) (hk : k ≤ 45) (hxy : x.toNat + y.toNat < 2 ^ 30) :
    (4224#32 + BitVec.ofNat 32 k * mv + x + y).toNat =
      4224 + k * mv.toNat + x.toNat + y.toNat := by
  have := Nat.mul_le_mul hk hmv; grind

end LeanQbe.T.Examples.Kissat.Proofs.Definition