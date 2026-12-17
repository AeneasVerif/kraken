/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Core.Slot

/-!
# RB64 Core Instruction Family (`LeanQbe.T.FastInterp.RB64.CoreIsa`)

M1-clean (zero `FastInterp.Instr`/`Descr` imports) base instruction family for the L2 unified
4-family RB64 ISA (`core | opt | amode | fbr`):
* `Width` (`w8 | w16 | w32 | w64`) with derived `Width.shift` / `Width.mask` (zero raw `(sh, m)`
  masks in the ISA).
* `CoreOp` (68 leaves): clean Δ0 RV64IM+Zbb-aligned scalar, zero-extended `*zw`, typed-width
  division, displacement load/store, branch, wide-arith, and CallBank operations.
* `CoreOp.{tgt?, isTerminator, wf, canon}` per-family helpers.

Re-exported by `LeanQbe.T.FastInterp.RB64.Isa` alongside `OptOp`, `AmodeOp`, `FbrOp`, `Instr`,
and `Prog` so every `RB64/*.olean` stays strictly `< 2.0 MB` public (`A8`).
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T.FastInterp

@[expose] public section

/-- Bit-width tag for signed division/remainder and comparison intrinsics
(zero raw `(sh, m)` masks in ISA). -/
inductive Width where
  | w8
  | w16
  | w32
  | w64
  deriving DecidableEq, Inhabited

/-- Sign-extension shift `64 - width` derived from `Width`. -/
@[inline] def Width.shift (w : Width) : UInt8 :=
  Width.casesOn w 56 48 32 0

/-- Low-bits truncation mask `2^width - 1` derived from `Width`. -/
@[inline] def Width.mask (w : Width) : UInt64 :=
  Width.casesOn w 0xff 0xffff 0xffffffff 0xffffffffffffffff

/-- Compiled RB64 function metadata (definitionally identical to `FastInterp.FnInfo` from
`Core.Slot`, so `(P.toFI).fns = P.fns` holds by `rfl`). -/
abbrev FnInfo := FastInterp.FnInfo

/-- Construct `FnInfo` from its five scalar fields. -/
def FnInfo.ofSimple (entry codeLen : UInt32) (arity retCount numSlots : UInt16) : FnInfo :=
  { entry, codeLen, arity, retCount, numSlots }

/-- Check that a PC target `tgt` falls within `caller`'s code range (shared with `Core.Slot`). -/
abbrev tgtInRange := FastInterp.tgtInRange

/-- Family 1 (`CoreOp`, 68 leaves): clean Δ0 RV64IM+Zbb-aligned scalar, zero-extended `*zw`,
typed-width division, displacement load/store, branch, wide-arith, and CallBank operations. -/
inductive CoreOp where
  /-- 64-bit wrapping addition `d := a + b`. -/
  | add (d a b : Slot)
  /-- 64-bit wrapping subtraction `d := a - b`. -/
  | sub (d a b : Slot)
  /-- 64-bit bitwise AND `d := a &&& b`. -/
  | and (d a b : Slot)
  /-- 64-bit bitwise OR `d := a ||| b`. -/
  | or (d a b : Slot)
  /-- 64-bit bitwise XOR `d := a ^^^ b`. -/
  | xor (d a b : Slot)
  /-- 64-bit logical left shift `d := a <<< (b &&& 63)`. -/
  | sll (d a b : Slot)
  /-- 64-bit logical right shift `d := a >>> (b &&& 63)`. -/
  | srl (d a b : Slot)
  /-- 64-bit arithmetic right shift `d := a >>s (b &&& 63)`. -/
  | sra (d a b : Slot)
  /-- 64-bit wrapping multiplication `d := a * b`. -/
  | mul (d a b : Slot)
  /-- 64-bit rotate left `d := rol64(a, b &&& 63)`. -/
  | rol (d a b : Slot)
  /-- 64-bit rotate right `d := ror64(a, b &&& 63)`. -/
  | ror (d a b : Slot)
  /-- Zero-extended 32-bit addition `d := (a + b) &&& mask32`. -/
  | addzw (d a b : Slot)
  /-- Zero-extended 32-bit subtraction `d := (a - b) &&& mask32`. -/
  | subzw (d a b : Slot)
  /-- Zero-extended 32-bit multiplication `d := (a * b) &&& mask32`. -/
  | mulzw (d a b : Slot)
  /-- Zero-extended 32-bit logical left shift `d := (a <<< (b &&& 31)) &&& mask32`. -/
  | sllzw (d a b : Slot)
  /-- Zero-extended 32-bit arithmetic right shift `d := zext32(sext32(a) >>s (b &&& 31))`. -/
  | srazw (d a b : Slot)
  /-- Zero-extended 32-bit logical right shift `d := a >>> (b &&& 31)` (total). -/
  | srlzw (d a b : Slot)
  /-- 64-bit add immediate `d := a + imm`. -/
  | addi (d a : Slot) (imm : UInt64)
  /-- 64-bit bitwise AND immediate `d := a &&& imm`. -/
  | andi (d a : Slot) (imm : UInt64)
  /-- 64-bit bitwise OR immediate `d := a ||| imm`. -/
  | ori (d a : Slot) (imm : UInt64)
  /-- 64-bit bitwise XOR immediate `d := a ^^^ imm`. -/
  | xori (d a : Slot) (imm : UInt64)
  /-- Zero-extended 32-bit add immediate `d := (a + imm) &&& mask32`. -/
  | addizw (d a : Slot) (imm : UInt64)
  /-- Zero-extended 32-bit shift-left immediate `d := (a <<< amt) &&& mask32` (`amt < 32`). -/
  | sllizw (d a : Slot) (amt : UInt8)
  /-- RV64 32-bit sign-extending arithmetic right shift imm `d := sext32(a) >>s amt` (`< 32`). -/
  | sraiw (d a : Slot) (amt : UInt8)
  /-- 64-bit logical left shift immediate `d := a <<< amt` (`amt < 64`). -/
  | slli (d a : Slot) (amt : UInt8)
  /-- 64-bit logical right shift immediate `d := a >>> amt` (`amt < 64`). -/
  | srli (d a : Slot) (amt : UInt8)
  /-- 64-bit arithmetic right shift immediate `d := a >>s amt` (`amt < 64`). -/
  | srai (d a : Slot) (amt : UInt8)
  /-- 64-bit rotate right immediate `d := ror64(a, amt)` (`amt < 64`). -/
  | rori (d a : Slot) (amt : UInt8)
  /-- Slot-to-slot 64-bit copy `d := a`. -/
  | mov (d a : Slot)
  /-- 64-bit immediate materialization `d := imm`. -/
  | movi (d : Slot) (imm : UInt64)
  /-- 64-bit two's-complement negation `d := 0 - a`. -/
  | neg (d a : Slot)
  /-- 64-bit bitwise complement `d := ~~~a`. -/
  | not (d a : Slot)
  /-- Sign-extend low 8 bits to 64 bits `d := sext8(a)`. -/
  | sextb (d a : Slot)
  /-- Sign-extend low 16 bits to 64 bits `d := sext16(a)`. -/
  | sexth (d a : Slot)
  /-- Sign-extend low 32 bits to 64 bits `d := sext32(a)`. -/
  | sextw (d a : Slot)
  /-- Zero-extend low 32 bits to 64 bits `d := a &&& 0xffffffff`. -/
  | zextw (d a : Slot)
  /-- 64-bit count leading zeros (`clz(0) = 64`). -/
  | clz (d a : Slot)
  /-- 64-bit count trailing zeros (`ctz(0) = 64`). -/
  | ctz (d a : Slot)
  /-- 64-bit population count. -/
  | cpop (d a : Slot)
  /-- 64-bit byte-order reversal (RV64 Zbb `rev8`). -/
  | rev8 (d a : Slot)
  /-- Trapping unsigned division (traps on `b == 0`; 1:1 with FI `.udiv`). -/
  | udivt (d a b : Slot)
  /-- Trapping unsigned remainder (traps on `b == 0`; 1:1 with FI `.urem`). -/
  | uremt (d a b : Slot)
  /-- Trapping signed division at width `w` (traps on `/0`, `intMin / -1`). -/
  | sdivt (d a b : Slot) (w : Width)
  /-- Trapping signed remainder at width `w` (traps on `%0`, `intMin % -1`). -/
  | sremt (d a b : Slot) (w : Width)
  /-- Total unsigned division returning `0` on `b == 0` (1:1 with FI `.udiv0`). -/
  | udivz (d a b : Slot)
  /-- Total signed division (`a/0 = 0`, `intMin / -1 = intMin`) at width `w`. -/
  | sdivz (d a b : Slot) (w : Width)
  /-- 1-byte LE zero-extending load from `base + disp` (traps on unmapped memory). -/
  | lbu (d base : Slot) (disp : UInt64)
  /-- 2-byte LE zero-extending load from `base + disp` (`wf` requires `disp = 0`). -/
  | lhu (d base : Slot) (disp : UInt64)
  /-- 4-byte LE zero-extending load from `base + disp` (traps on unmapped memory). -/
  | lwu (d base : Slot) (disp : UInt64)
  /-- 8-byte LE load from `base + disp` (traps on unmapped memory). -/
  | ld (d base : Slot) (disp : UInt64)
  /-- 1-byte LE store of `v` to `base + disp` (traps on unmapped memory). -/
  | sb (v base : Slot) (disp : UInt64)
  /-- 2-byte LE store of `v` to `base + disp` (`wf` requires `disp = 0`). -/
  | sh (v base : Slot) (disp : UInt64)
  /-- 4-byte LE store of `v` to `base + disp` (traps on unmapped memory). -/
  | sw (v base : Slot) (disp : UInt64)
  /-- 8-byte LE store of `v` to `base + disp` (traps on unmapped memory). -/
  | sd (v base : Slot) (disp : UInt64)
  /-- Unconditional jump to PC `tgt`. -/
  | jmp (tgt : UInt32)
  /-- Branch to `tgt` if `c == 0`. -/
  | beqz (c : Slot) (tgt : UInt32)
  /-- Branch to `tgt` if `c != 0`. -/
  | bnez (c : Slot) (tgt : UInt32)
  /-- Branch to `tgt` if `a == b`. -/
  | beq (a b : Slot) (tgt : UInt32)
  /-- Branch to `tgt` if `a != b`. -/
  | bne (a b : Slot) (tgt : UInt32)
  /-- Branch to `tgt` if `a <u b` (64-bit unsigned). -/
  | bltu (a b : Slot) (tgt : UInt32)
  /-- Branch to `tgt` if `a ≥u b` (64-bit unsigned). -/
  | bgeu (a b : Slot) (tgt : UInt32)
  /-- Conditional select `d := if c != 0 then a else b`. -/
  | select (d c a b : Slot)
  /-- 64-bit add with carry `(dsum, dcout) := evalAddc 64 mask64 a b c`. -/
  | addc (dsum dcout a b c : Slot)
  /-- 64-bit subtract with borrow `(ddiff, dbout) := evalSubb mask64 a b c`. -/
  | subb (ddiff dbout a b c : Slot)
  /-- 64×64→128 unsigned widening multiply `(dlo, dhi) := umul64 a b`. -/
  | umulw (dlo dhi a b : Slot)
  /-- CallBank function call reading `arity` args at `argBase`, writing results at `retBase`. -/
  | bcall (fn : UInt32) (argBase retBase : Slot)
  /-- Indirect CallBank call via `callTables[tblIdx]` indexed by 32-bit `idxSlot`. -/
  | bcallt (tblIdx : UInt32) (idxSlot argBase retBase : Slot) (arity retCount : UInt16)
  /-- Indirect CallBank call via 64-bit sentinel code handle in `ptrSlot`. -/
  | bcalli (ptrSlot argBase retBase : Slot) (arity retCount : UInt16)
  /-- Compute 64-bit guest stack slab address `d := sp + off.toUInt64` from active `sp`. -/
  | stackAddr (d : Slot) (off : UInt32)
  /-- Compute 64-bit `.rodata`/`.data.rel.ro` address `d := roBase + off.toUInt64`. -/
  | roAddr (d : Slot) (off : UInt32)
  /-- CallBank return of `retCount` values starting at `resBase`. -/
  | bret (resBase : Slot)
  /-- Unconditional trap (undefined behavior / fault). -/
  | trap
  deriving Inhabited

/-- Flat field-projection tuple for `O(N)` `BEq CoreOp` (avoids both `CoreOp.match_on_same_ctor`
and per-ctor `CoreOp.ctorElim`, keeping `SlotAllocSpecLemmas.coreOp_eq_of_beq` fast). -/
abbrev CoreOpKey : Type :=
  Slot × Slot × Slot × Slot × Slot × UInt64 × UInt32 × UInt8 × Width

/-- Project a `CoreOp`'s payload fields into a flat `CoreOpKey` tuple in one `CoreOp.casesOn`. -/
abbrev coreOpKey (x : CoreOp) : CoreOpKey :=
  let f3 (a b c : Slot) : CoreOpKey := (a, b, c, 0, 0, 0, 0, 0, .w64)
  let f2 (a b : Slot) : CoreOpKey := (a, b, 0, 0, 0, 0, 0, 0, .w64)
  let f2q (a b : Slot) (q : UInt64) : CoreOpKey := (a, b, 0, 0, 0, q, 0, 0, .w64)
  let f2u (a b : Slot) (u : UInt8) : CoreOpKey := (a, b, 0, 0, 0, 0, 0, u, .w64)
  let f3w (a b c : Slot) (w : Width) : CoreOpKey := (a, b, c, 0, 0, 0, 0, 0, w)
  let f1d (a : Slot) (d : UInt32) : CoreOpKey := (a, 0, 0, 0, 0, 0, d, 0, .w64)
  let f2d (a b : Slot) (d : UInt32) : CoreOpKey := (a, b, 0, 0, 0, 0, d, 0, .w64)
  let f4 (a b c d : Slot) : CoreOpKey := (a, b, c, d, 0, 0, 0, 0, .w64)
  let f5 (a b c d e : Slot) : CoreOpKey := (a, b, c, d, e, 0, 0, 0, .w64)
  CoreOp.casesOn (motive := fun _ => CoreOpKey) x
    f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3
    f3 f3 f3 f3 f3 f3
    f2q f2q f2q f2q f2q f2u f2u f2u f2u f2u f2u
    f2 (fun a q => (a, 0, 0, 0, 0, q, 0, 0, .w64)) f2 f2 f2 f2 f2 f2 f2 f2 f2 f2
    f3 f3 f3w f3w f3 f3w
    f2q f2q f2q f2q f2q f2q f2q f2q
    (fun d => (0, 0, 0, 0, 0, 0, d, 0, .w64)) f1d f1d f2d f2d f2d f2d
    f4 f5 f5 f4
    (fun d a b => (a, b, 0, 0, 0, 0, d, 0, .w64))
    (fun d a b c e f => (a, b, c, e, f, 0, d, 0, .w64))
    f5 f1d f1d (fun a => (a, 0, 0, 0, 0, 0, 0, 0, .w64)) (0, 0, 0, 0, 0, 0, 0, 0, .w64)

/-- `O(N)` exposed `BEq` on `CoreOp` using `coreOpKey` + one `CoreOp.casesOn` (eliminates
the 12.6k-obj `CoreOp.match_on_same_ctor` + `.het` pair while staying fast & `rfl`-compatible
with `SlotAllocSpecLemmas.coreOp_eq_of_beq`). -/
def instBEqCoreOp.beq (a b : CoreOp) : Bool :=
  match a.ctorIdx.decEq b.ctorIdx with
  | isFalse _ => false
  | isTrue _ =>
    let fb := coreOpKey b
    let c1 (x : Slot) : Bool := decide (x = fb.1)
    let c2 (x y : Slot) : Bool := decide (x = fb.1) && decide (y = fb.2.1)
    let c3 (x y z : Slot) : Bool :=
      decide (x = fb.1) && decide (y = fb.2.1) && decide (z = fb.2.2.1)
    let c4 (x y z w : Slot) : Bool :=
      decide (x = fb.1) && decide (y = fb.2.1) && decide (z = fb.2.2.1) && decide (w = fb.2.2.2.1)
    let c5 (x y z w v : Slot) : Bool :=
      decide (x = fb.1) && decide (y = fb.2.1) && decide (z = fb.2.2.1) &&
        decide (w = fb.2.2.2.1) && decide (v = fb.2.2.2.2.1)
    let c2q (x y : Slot) (q : UInt64) : Bool :=
      decide (x = fb.1) && decide (y = fb.2.1) && decide (q = fb.2.2.2.2.2.1)
    let c2u (x y : Slot) (u : UInt8) : Bool :=
      decide (x = fb.1) && decide (y = fb.2.1) && decide (u = fb.2.2.2.2.2.2.2.1)
    let c3w (x y z : Slot) (w : Width) : Bool :=
      decide (x = fb.1) && decide (y = fb.2.1) && decide (z = fb.2.2.1) &&
        decide (w = fb.2.2.2.2.2.2.2.2)
    let c1d (x : Slot) (d : UInt32) : Bool :=
      decide (x = fb.1) && decide (d = fb.2.2.2.2.2.2.1)
    let c2d (x y : Slot) (d : UInt32) : Bool :=
      decide (x = fb.1) && decide (y = fb.2.1) && decide (d = fb.2.2.2.2.2.2.1)
    CoreOp.casesOn (motive := fun _ => Bool) a
      c3 c3 c3 c3 c3 c3 c3 c3 c3 c3 c3
      c3 c3 c3 c3 c3 c3
      c2q c2q c2q c2q c2q c2u c2u c2u c2u c2u c2u
      c2 (fun x q => decide (x = fb.1) && decide (q = fb.2.2.2.2.2.1))
      c2 c2 c2 c2 c2 c2 c2 c2 c2 c2
      c3 c3 c3w c3w c3 c3w
      c2q c2q c2q c2q c2q c2q c2q c2q
      (fun d => decide (d = fb.2.2.2.2.2.2.1)) c1d c1d c2d c2d c2d c2d
      c4 c5 c5 c4
      (fun d x y => decide (d = fb.2.2.2.2.2.2.1) && decide (x = fb.1) && decide (y = fb.2.1))
      (fun d x y z w v =>
        decide (d = fb.2.2.2.2.2.2.1) && decide (x = fb.1) && decide (y = fb.2.1) &&
          decide (z = fb.2.2.1) && decide (w = fb.2.2.2.1) && decide (v = fb.2.2.2.2.1))
      c5 c1d c1d c1 true

instance instBEqCoreOp : BEq CoreOp := ⟨instBEqCoreOp.beq⟩

/-- Extract the branch target `UInt32` of a `CoreOp`, if any. -/
def CoreOp.tgt? (ins : CoreOp) : Option UInt32 :=
  let n3 : Slot → Slot → Slot → Option UInt32 := fun _ _ _ => none
  let n2 : Slot → Slot → Option UInt32 := fun _ _ => none
  let n2q : Slot → Slot → UInt64 → Option UInt32 := fun _ _ _ => none
  let n2u : Slot → Slot → UInt8 → Option UInt32 := fun _ _ _ => none
  let n3w : Slot → Slot → Slot → Width → Option UInt32 := fun _ _ _ _ => none
  let n1d : Slot → UInt32 → Option UInt32 := fun _ _ => none
  let s1d : Slot → UInt32 → Option UInt32 := fun _ t => some t
  let s2d : Slot → Slot → UInt32 → Option UInt32 := fun _ _ t => some t
  let n4 : Slot → Slot → Slot → Slot → Option UInt32 := fun _ _ _ _ => none
  let n5 : Slot → Slot → Slot → Slot → Slot → Option UInt32 := fun _ _ _ _ _ => none
  CoreOp.casesOn (motive := fun _ => Option UInt32) ins
    n3 n3 n3 n3 n3 n3 n3 n3 n3 n3 n3
    n3 n3 n3 n3 n3 n3
    n2q n2q n2q n2q n2q n2u n2u n2u n2u n2u n2u
    n2 (fun _ _ => none) n2 n2 n2 n2 n2 n2 n2 n2 n2 n2
    n3 n3 n3w n3w n3 n3w
    n2q n2q n2q n2q n2q n2q n2q n2q
    some s1d s1d s2d s2d s2d s2d
    n4 n5 n5 n4
    (fun _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
    n1d n1d (fun _ => none) none

/-- `CoreOp` instructions that never fall through sequentially to `pc + 1`. -/
def CoreOp.isTerminator (ins : CoreOp) : Bool :=
  let f3 : Slot → Slot → Slot → Bool := fun _ _ _ => false
  let f2 : Slot → Slot → Bool := fun _ _ => false
  let f2q : Slot → Slot → UInt64 → Bool := fun _ _ _ => false
  let f2u : Slot → Slot → UInt8 → Bool := fun _ _ _ => false
  let f3w : Slot → Slot → Slot → Width → Bool := fun _ _ _ _ => false
  let f1d : Slot → UInt32 → Bool := fun _ _ => false
  let f2d : Slot → Slot → UInt32 → Bool := fun _ _ _ => false
  let f4 : Slot → Slot → Slot → Slot → Bool := fun _ _ _ _ => false
  let f5 : Slot → Slot → Slot → Slot → Slot → Bool := fun _ _ _ _ _ => false
  CoreOp.casesOn (motive := fun _ => Bool) ins
    f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3
    f3 f3 f3 f3 f3 f3
    f2q f2q f2q f2q f2q f2u f2u f2u f2u f2u f2u
    f2 (fun _ _ => false) f2 f2 f2 f2 f2 f2 f2 f2 f2 f2
    f3 f3 f3w f3w f3 f3w
    f2q f2q f2q f2q f2q f2q f2q f2q
    (fun _ => true) f1d f1d f2d f2d f2d f2d
    f4 f5 f5 f4
    (fun _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
    f1d f1d (fun _ => true) true

/-- Check slot and scalar-field well-formedness for one `CoreOp` inside `caller`. -/
def CoreOp.wf (fns : Array FnInfo) (caller : FnInfo) (ins : CoreOp) : Bool :=
  let ns := caller.numSlots.toNat
  let ok1 (a : Slot) : Bool := a.toNat < ns
  let ok2 (a b : Slot) : Bool := a.toNat < ns && b.toNat < ns
  let ok3 (a b c : Slot) : Bool := a.toNat < ns && b.toNat < ns && c.toNat < ns
  let ok4 (a b c d : Slot) : Bool := ok3 a b c && d.toNat < ns
  let ok5 (a b c d e : Slot) : Bool := ok4 a b c d && e.toNat < ns
  let ok2q (d a : Slot) (_ : UInt64) : Bool := ok2 d a
  let ok2q0 (d a : Slot) (disp : UInt64) : Bool := ok2 d a && disp == 0
  let ok2u64 (d a : Slot) (amt : UInt8) : Bool := ok2 d a && amt.toNat < 64
  let ok2u32 (d a : Slot) (amt : UInt8) : Bool := ok2 d a && amt.toNat < 32
  let ok3w (d a b : Slot) (_ : Width) : Bool := ok3 d a b
  let ok1d (d : Slot) (_ : UInt32) : Bool := ok1 d
  let ok1br (c : Slot) (tgt : UInt32) : Bool := ok1 c && tgtInRange caller tgt
  let ok2br (a b : Slot) (tgt : UInt32) : Bool := ok2 a b && tgtInRange caller tgt
  CoreOp.casesOn (motive := fun _ => Bool) ins
    ok3 ok3 ok3 ok3 ok3 ok3 ok3 ok3 ok3 ok3 ok3
    ok3 ok3 ok3 ok3 ok3 ok3
    ok2q ok2q ok2q ok2q ok2q ok2u32 ok2u32 ok2u64 ok2u64 ok2u64 ok2u64
    ok2 (fun d _ => ok1 d) ok2 ok2 ok2 ok2 ok2 ok2 ok2 ok2 ok2 ok2
    ok3 ok3 ok3w ok3w ok3 ok3w
    ok2q ok2q0 ok2q ok2q ok2q ok2q0 ok2q ok2q
    (fun tgt => tgtInRange caller tgt) ok1br ok1br ok2br ok2br ok2br ok2br
    ok4 ok5 ok5 ok4
    (fun fnIdx argBase retBase =>
      match fns[fnIdx.toNat]? with
      | none => false
      | some callee =>
        argBase.toNat + callee.arity.toNat ≤ ns &&
          retBase.toNat + callee.retCount.toNat ≤ ns)
    (fun _ idxSlot argBase retBase arity retCount =>
      ok1 idxSlot &&
        argBase.toNat + arity.toNat ≤ ns &&
        retBase.toNat + retCount.toNat ≤ ns)
    (fun ptrSlot argBase retBase arity retCount =>
      ok1 ptrSlot &&
        argBase.toNat + arity.toNat ≤ ns &&
        retBase.toNat + retCount.toNat ≤ ns)
    ok1d ok1d
    (fun resBase => resBase.toNat + caller.retCount.toNat ≤ ns)
    true

/-- Canonical-form predicate for `CoreOp` ensuring total 1:1 `toFI` injectivity (`A1`–`A3`). -/
def CoreOp.canon (ins : CoreOp) : Bool :=
  let t3 : Slot → Slot → Slot → Bool := fun _ _ _ => true
  let t2 : Slot → Slot → Bool := fun _ _ => true
  let t2q : Slot → Slot → UInt64 → Bool := fun _ _ _ => true
  let t2q0 : Slot → Slot → UInt64 → Bool := fun _ _ disp => disp == 0
  let t2u64 : Slot → Slot → UInt8 → Bool := fun _ _ amt => amt.toNat < 64
  let t2u32 : Slot → Slot → UInt8 → Bool := fun _ _ amt => amt.toNat < 32
  let t3w : Slot → Slot → Slot → Width → Bool := fun _ _ _ _ => true
  let t1d : Slot → UInt32 → Bool := fun _ _ => true
  let t2d : Slot → Slot → UInt32 → Bool := fun _ _ _ => true
  let t4 : Slot → Slot → Slot → Slot → Bool := fun _ _ _ _ => true
  let t5 : Slot → Slot → Slot → Slot → Slot → Bool := fun _ _ _ _ _ => true
  CoreOp.casesOn (motive := fun _ => Bool) ins
    t3 t3 t3 t3 t3 t3 t3 t3 t3 t3 t3
    t3 t3 t3 t3 t3 t3
    t2q t2q t2q t2q t2q t2u32 t2u32 t2u64 t2u64 t2u64 t2u64
    t2 (fun _ _ => true) t2 t2 t2 t2 t2 t2 t2 t2 t2 t2
    t3 t3 t3w t3w t3 t3w
    t2q t2q0 t2q t2q t2q t2q0 t2q t2q
    (fun _ => true) t1d t1d t2d t2d t2d t2d
    t4 t5 t5 t4
    (fun _ _ _ => true) (fun _ _ _ _ _ _ => true) (fun _ _ _ _ _ => true)
    t1d t1d (fun _ => true) true

end

/-! ## Non-exposed `Repr Width` -/

public section

deriving instance Repr for Width

end

end LeanQbe.T.FastInterp.RB64
