/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Predicates & Layout Constants for `Spec.Definition` (`Spec.Definition.Base`)

Canonical `FullMem`-free vocabulary for `Src/Definition.lean` (`26` functions):
- M7 fallback K6 slab constants (`k6Base`, `k6Fixed`, `kh*`, `k6Cl*`) and `K6BufOk`.
- Fidelity K6 scratch-window constants (`fidK6Base`, `fkh*`, `m7*`, `m8*`), `fidK6MaxV`,
  and `FidK6BufOk`.
- Array-level zero-mark predicate `TmkZeroArr` over `tarjan_mark` and `cur_vars`.

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero theorems, zero `: Spec`
declarations.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-! ## 1. M7 Fallback K6 Slab Constants & `K6BufOk` -/

/-- Base offset of the M7 fallback K6 micro-solver slab inside `scratch_buf`. -/
@[expose] def k6Base : Nat := 1096

/-- Fixed prefix length of the M7 fallback K6 `u32 *k` slab before its clause arena. -/
@[expose] def k6Fixed : Nat := 2912

@[expose] def khNv : Nat := 0
@[expose] def khNc : Nat := 1
@[expose] def khOrigNc : Nat := 2
@[expose] def khLvl : Nat := 3
@[expose] def khProp : Nat := 4
@[expose] def khTrlEnd : Nat := 5
@[expose] def khUnass : Nat := 6
@[expose] def khIncons : Nat := 7
@[expose] def khQfirst : Nat := 8
@[expose] def khQlast : Nat := 9
@[expose] def khQsearch : Nat := 10
@[expose] def khQstamp : Nat := 11
@[expose] def khTicks : Nat := 12
@[expose] def khTickLim : Nat := 13
@[expose] def khAlen : Nat := 14
@[expose] def khAcap : Nat := 15
@[expose] def khNana : Nat := 16
@[expose] def khNkl : Nat := 17
@[expose] def khNres : Nat := 18
@[expose] def khNunits : Nat := 19
@[expose] def khOpen : Nat := 20
@[expose] def khPhase : Nat := 21

@[expose] def k6ClOff : Nat := 1888
@[expose] def k6ClMeta : Nat := 2144
@[expose] def k6ClAux : Nat := 2400

/-- Length of the `FullHdr` trailing `u64` word array starting at `h + 32`. -/
@[expose] def hdrTailLen : Nat := 140

/-- Word index of `FullHdr.fuel` inside the `140`-word tail array starting at `h + 32`. -/
@[expose] def hdrFuelIdx : Nat := 17

/-- Structural and arena safety invariant on the M7 K6 micro-solver `u32 *k` slab. -/
@[expose] def K6BufOk (slab : List (BitVec 32)) : Prop :=
  let nc := slab[khNc]?.getD 0#32
  let alen := slab[khAlen]?.getD 0#32
  let acap := slab[khAcap]?.getD 0#32
  2912 + acap.toNat ≤ slab.length ∧ slab.length < 2 ^ 28 ∧
  nc.toNat ≤ 256 ∧ alen.toNat ≤ acap.toNat ∧
  ∀ cid < nc.toNat,
    let off := (slab[1888 + cid]?.getD 0#32).toNat
    let cm := slab[2144 + cid]?.getD 0#32
    let sz := (cm &&& 0xFFFF#32).toNat
    let aux := (slab[2400 + cid]?.getD 0#32).toNat
    off + sz ≤ acap.toNat ∧ ((cm &&& 0x40000000#32) ≠ 0#32 → off + sz + aux ≤ acap.toNat)

/-! ## 2. Fidelity K6 & BVE Scratch Window Constants, `fidK6MaxV`, & `FidK6BufOk` -/

@[expose] def m7NegOff : Nat := 512
@[expose] def m7PosMask : Nat := 1024
@[expose] def m7NegMask : Nat := 1040
@[expose] def m7GfIdx : Nat := 1056
@[expose] def m7RgIdx : Nat := 1057
@[expose] def m7MinCap : Nat := 1088
@[expose] def m7DefMinCap : Nat := 8192

@[expose] def m8NegOff : Nat := 2001
@[expose] def m8PosMask : Nat := 4002
@[expose] def m8NegMask : Nat := 4066
@[expose] def m8GfIdx : Nat := 4130
@[expose] def m8RgIdx : Nat := 4131
@[expose] def m8MinCap : Nat := 16384

@[expose] def fidK6Base : Nat := 4192
@[expose] def fidK6HdrEnd : Nat := 4224
@[expose] def fidK6MinLen : Nat := 15744
@[expose] def fidK6MinScr : Nat := 16384
@[expose] def fidK6MaxVCap : Nat := 8192

@[expose] def fkhNv : Nat := 4192
@[expose] def fkhNc : Nat := 4193
@[expose] def fkhOrigNc : Nat := 4194
@[expose] def fkhLvl : Nat := 4195
@[expose] def fkhProp : Nat := 4196
@[expose] def fkhTrlEnd : Nat := 4197
@[expose] def fkhUnass : Nat := 4198
@[expose] def fkhIncons : Nat := 4199
@[expose] def fkhQfirst : Nat := 4200
@[expose] def fkhQlast : Nat := 4201
@[expose] def fkhQsearch : Nat := 4202
@[expose] def fkhQstamp : Nat := 4203
@[expose] def fkhTicks : Nat := 4204
@[expose] def fkhTickLim : Nat := 4205
@[expose] def fkhAlen : Nat := 4206
@[expose] def fkhAcap : Nat := 4207
@[expose] def fkhNana : Nat := 4208
@[expose] def fkhNkl : Nat := 4209
@[expose] def fkhNres : Nat := 4210
@[expose] def fkhNunits : Nat := 4211
@[expose] def fkhOpen : Nat := 4212
@[expose] def fkhPhase : Nat := 4213
@[expose] def fkhMaxV : Nat := 4214
@[expose] def fkhMaxCl : Nat := 4215
@[expose] def fkhMaxOrig : Nat := 4216

/-- Dynamic K6 variable capacity inside `scratch_buf[4192..)` (`[256, 8192]`, mult of `64`). -/
@[expose] def fidK6MaxV (cap : Nat) : Nat :=
  if cap < 16384 then 0
  else if 524288 ≤ cap then 8192
  else
    let raw := ((cap - 4224) / 64) / 64 * 64
    max 256 (min 8192 raw)

/-- Dynamic structural and arena bounds invariant for fidelity K6 inside `scr[4192..)`. -/
@[expose] def FidK6BufOk (scr : List (BitVec 32)) : Prop :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nc := (scr[fkhNc]?.getD 0#32).toNat
  let alen := (scr[fkhAlen]?.getD 0#32).toNat
  let acap := (scr[fkhAcap]?.getD 0#32).toNat
  256 ≤ mv ∧ mv ≤ 8192 ∧
  4224 + 45 * mv + acap ≤ scr.length ∧ scr.length < 2 ^ 30 ∧
  nc ≤ 4 * mv ∧ alen ≤ acap ∧
  ∀ cid < nc,
    let off := (scr[4224 + 29 * mv + cid]?.getD 0#32).toNat
    let cm := scr[4224 + 33 * mv + cid]?.getD 0#32
    let sz := (cm &&& 0xFFFF#32).toNat
    let aux := (scr[4224 + 37 * mv + cid]?.getD 0#32).toNat
    off + sz ≤ acap ∧ ((cm &&& 0x40000000#32) ≠ 0#32 → off + sz + aux ≤ acap)

/-! ## 3. Array-Level `TmkZero` Predicate -/

/-- Zero-initialized `tarjan_mark[0 ..< nv)` invariant over the raw `tarjan_mark` array. -/
@[expose] def TmkZeroArr (tmk : List (BitVec 32)) (nv : Nat) : Prop :=
  ∀ v < nv, tmk[v]?.getD 0#32 = 0#32

end LeanQbe.T.Examples.Kissat.Spec.Definition
