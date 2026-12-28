/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Core0Base

/-!
# Core 0 `.rodata` Bytecode Tables & XYZZ Curve Math (`P256.Ecdsa3Bio.Core0BcMath`)

Exact `.rodata` certificates and algebraic equivalence proofs for all 4 bytecode programs and
straight-line `sl_xyzz_madd` in `p256_3core_c0`:
- `bc_dbl` (`0xa40`, 19 halfwords) → `xyzzDblMont`
- `bc_mmadd` (`0xa66`, 14 halfwords) → `xyzzMmadd`
- `bc_dbl_xzz` (`0xa82`, 13 halfwords) → `xyzzDblXzz` (preserving `S3` & `S7`)
- `bc_xyzz_add` (`0xa9c`, 22 halfwords) → `xyzzAddMont`
- `sl_xyzz_madd` (`0x726..0x7a8`, 17 ops) → `xyzzMaddMont`
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-- Extract 16-bit halfword stream from 32-bit word list (little-endian). -/
noncomputable def c0WordsToHws : List (BitVec 32) → List (BitVec 16)
  | [] => []
  | w :: ws => w.truncate 16 :: (w >>> 16).truncate 16 :: c0WordsToHws ws

/-- `bc_dbl` (`0xa40..0xa66`, 19 halfwords incl. `0xffff` terminator). -/
noncomputable def c0BcDblHws : List (BitVec 16) :=
  [ 0x1411#16, 0x0544#16, 0x0445#16, 0x0141#16, 0x0343#16, 0x0605#16
  , 0x1702#16, 0x2002#16, 0x0252#16, 0x1400#16, 0x1440#16, 0x0774#16
  , 0x0077#16, 0x2006#16, 0x2006#16, 0x2460#16, 0x0474#16, 0x2141#16, 0xffff#16 ]

/-- `bc_mmadd` (`0xa66..0xa82`, 14 halfwords incl. `0xffff`). -/
noncomputable def c0BcMmaddHws : List (BitVec 16) :=
  [ 0x2640#16, 0x2751#16, 0x0266#16, 0x0362#16, 0x0602#16, 0x0077#16
  , 0x2003#16, 0x2006#16, 0x2006#16, 0x2460#16, 0x0474#16, 0x0613#16, 0x2146#16, 0xffff#16 ]

/-- `bc_dbl_xzz` (`0xa82..0xa9c`, 13 halfwords incl. `0xffff`). -/
noncomputable def c0BcDblXzzHws : List (BitVec 16) :=
  [ 0x1411#16, 0x0544#16, 0x0605#16, 0x2402#16, 0x1102#16, 0x0441#16
  , 0x1144#16, 0x1441#16, 0x0044#16, 0x2006#16, 0x2006#16, 0x0152#16, 0xffff#16 ]

/-- `bc_xyzz_add` (`0xa9c..0xac8`, 22 halfwords incl. `0xffff`). -/
noncomputable def c0BcXyzzAddHws : List (BitVec 16) :=
  [ 0x0006#16, 0x0442#16, 0x0117#16, 0x0553#16, 0x0226#16, 0x0337#16
  , 0x2440#16, 0x2551#16, 0x0644#16, 0x0746#16, 0x0226#16, 0x0337#16
  , 0x0606#16, 0x0055#16, 0x2007#16, 0x2006#16, 0x2006#16, 0x2460#16
  , 0x0454#16, 0x0117#16, 0x2141#16, 0xffff#16 ]

/-- Single kernel reduction verifying all 4 Core 0 bytecode programs in `c0RodataWords`
(`0xa40`, `0xa66`, `0xa82`, `0xa9c`) and total `.rodata` length (`290` words). -/
theorem c0_rodata_bytecodes_exact :
    let roHws := c0WordsToHws (c0RodataWords.take 34)
    roHws.take 19 = c0BcDblHws ∧
    (roHws.drop 19).take 14 = c0BcMmaddHws ∧
    (roHws.drop 33).take 13 = c0BcDblXzzHws ∧
    (roHws.drop 46).take 22 = c0BcXyzzAddHws ∧
    c0RodataWords.length = 290 := by
  have h : (let roHws := c0WordsToHws (c0RodataWords.take 34)
    (roHws.take 19 == c0BcDblHws) &&
    ((roHws.drop 19).take 14 == c0BcMmaddHws) &&
    ((roHws.drop 33).take 13 == c0BcDblXzzHws) &&
    ((roHws.drop 46).take 22 == c0BcXyzzAddHws)) = true := by
    decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2, c0RodataWords_length⟩

/-- Decoded bytecode operation tag (`0 = mul`, `1 = add`, `2 = sub`). -/
inductive C0BcTag where
  | mul | add | sub
  deriving DecidableEq

/-- Decoded 3-bit slot index `S0..S7` for Core 0 bytecode execution. -/
inductive C0BcSlot where
  | s0 | s1 | s2 | s3 | s4 | s5 | s6 | s7
  deriving DecidableEq

/-- Decode 4-bit slot index `0..7` to `C0BcSlot`. -/
noncomputable def C0BcSlot.fromNat : Nat → C0BcSlot
  | 0 => .s0 | 1 => .s1 | 2 => .s2 | 3 => .s3 | 4 => .s4 | 5 => .s5 | 6 => .s6 | _ => .s7

/-- 8-slot field register file `S0..S7` for Core 0 `run_bc` & `sl_xyzz_madd`. -/
structure C0BcSlots where
  s0 : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  s4 : Nat
  s5 : Nat
  s6 : Nat
  s7 : Nat

/-- Read slot `idx` of `C0BcSlots`. -/
noncomputable def C0BcSlots.get (b : C0BcSlots) : C0BcSlot → Nat
  | .s0 => b.s0 | .s1 => b.s1 | .s2 => b.s2 | .s3 => b.s3
  | .s4 => b.s4 | .s5 => b.s5 | .s6 => b.s6 | .s7 => b.s7

/-- Write slot `idx` of `C0BcSlots`. -/
noncomputable def C0BcSlots.set (b : C0BcSlots) (idx : C0BcSlot) (v : Nat) : C0BcSlots :=
  match idx with
  | .s0 => { b with s0 := v } | .s1 => { b with s1 := v }
  | .s2 => { b with s2 := v } | .s3 => { b with s3 := v }
  | .s4 => { b with s4 := v } | .s5 => { b with s5 := v }
  | .s6 => { b with s6 := v } | .s7 => { b with s7 := v }

/-- Decode one bytecode halfword `hw` (`none` iff `hw ≥ 0x8000` terminator). -/
noncomputable def c0DecodeBcHw (hw : BitVec 16) :
    Option (C0BcTag × C0BcSlot × C0BcSlot × C0BcSlot) :=
  if hw.toNat ≥ 0x8000 then none
  else
    let tag := match hw.toNat / 4096 with | 0 => .mul | 1 => .add | _ => .sub
    some (tag, C0BcSlot.fromNat ((hw.toNat / 256) % 16),
      C0BcSlot.fromNat ((hw.toNat / 16) % 16), C0BcSlot.fromNat (hw.toNat % 16))

/-- Execute one decoded bytecode operation over `C0BcSlots`. -/
noncomputable def c0ExecDecodedOp (mul add sub : Nat → Nat → Nat) (b : C0BcSlots) :
    C0BcTag × C0BcSlot × C0BcSlot × C0BcSlot → C0BcSlots
  | (.mul, d, x, y) => b.set d (mul (b.get x) (b.get y))
  | (.add, d, x, y) => b.set d (add (b.get x) (b.get y))
  | (.sub, d, x, y) => b.set d (sub (b.get x) (b.get y))

/-- Execute a `0xffff`-terminated bytecode halfword stream over `C0BcSlots`. -/
noncomputable def c0ExecBcProg (mul add sub : Nat → Nat → Nat) (b : C0BcSlots) :
    List (BitVec 16) → C0BcSlots
  | [] => b
  | hw :: rest =>
      match c0DecodeBcHw hw with
      | none => b
      | some op => c0ExecBcProg mul add sub (c0ExecDecodedOp mul add sub b op) rest

/-- Execute a pre-decoded list of operations over `C0BcSlots`. -/
noncomputable def c0ExecDecodedList (mul add sub : Nat → Nat → Nat) (b : C0BcSlots) :
    List (Option (C0BcTag × C0BcSlot × C0BcSlot × C0BcSlot)) → C0BcSlots
  | [] => b
  | none :: _ => b
  | some op :: rest => c0ExecDecodedList mul add sub (c0ExecDecodedOp mul add sub b op) rest

theorem c0ExecBcProg_eq_decoded (mul add sub : Nat → Nat → Nat) (b : C0BcSlots)
    (hws : List (BitVec 16)) :
    c0ExecBcProg mul add sub b hws = c0ExecDecodedList mul add sub b (hws.map c0DecodeBcHw) := by
  induction hws generalizing b with
  | nil => rfl
  | cons hw rest ih =>
    simp only [c0ExecBcProg, List.map_cons]
    cases c0DecodeBcHw hw with
    | none => rfl
    | some op => exact ih _

private theorem fpSub_twice (a b : Nat) : fpSub (fpSub a b) b = fpSub a (fpAdd b b) := by
  simp only [fpSub, fpAdd]
  have hp : 0 < p256 := by decide
  generalize p256 = p at hp ⊢
  have hb := Nat.mod_lt b hp
  rw [Nat.mod_mod _ p, Nat.mod_mod _ p, Nat.add_mod b b p]
  have hL : ((a % p + (p - b % p)) % p + (p - b % p)) % p =
      (a % p + (p - b % p) + (p - b % p)) % p := by
    rw [Nat.add_mod _ (p - b % p) p, Nat.mod_mod _ p, ← Nat.add_mod]
  rw [hL]
  by_cases hlt : b % p + b % p < p
  · rw [Nat.mod_eq_of_lt hlt]
    have heq : a % p + (p - b % p) + (p - b % p) = a % p + (p - (b % p + b % p)) + p := by omega
    rw [heq, Nat.add_mod_right]
  · have hmod : (b % p + b % p) % p = b % p + b % p - p := by
      have : b % p + b % p < 2 * p := by omega
      calc (b % p + b % p) % p
        _ = ((b % p + b % p - p) + p) % p := congrArg (· % p) (by omega)
        _ = (b % p + b % p - p) % p := Nat.add_mod_right _ _
        _ = b % p + b % p - p := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have heq : a % p + (p - b % p) + (p - b % p) = a % p + (p - (b % p + b % p - p)) := by omega
    rw [heq]

private theorem montMul_three_right (a b : Nat) :
    montMul a (fpAdd (fpAdd b b) b) =
    fpAdd (fpAdd (montMul a b) (montMul a b)) (montMul a b) := by
  simp only [montMul, FiatCrypto.P256.P256AddSubMath.p256MontMul, fpAdd]
  generalize p256 = p
  have hmod3 : ∀ x : Nat, ((x % p + x % p) % p + x % p) % p = (x + x + x) % p := fun x => by
    calc ((x % p + x % p) % p + x % p) % p
      _ = ((x + x) % p + x % p) % p := by rw [Nat.add_mod x x p]
      _ = (x + x + x) % p := (Nat.add_mod (x + x) x p).symm
  have hb3 : ((b + b) % p + b) % p = (b + b + b) % p := by
    rw [Nat.add_mod (b + b) b p, Nat.add_mod ((b + b) % p) b p, Nat.mod_mod _ p]
  rw [hmod3 (a * b * p256RInv), hb3]
  have hmul : a * ((b + b + b) % p) * p256RInv % p = a * (b + b + b) * p256RInv % p := by
    rw [Nat.mul_mod (a * _) p256RInv p, Nat.mul_mod a ((b + b + b) % p) p, Nat.mod_mod _ p,
      ← Nat.mul_mod a (b + b + b) p, ← Nat.mul_mod (a * (b + b + b)) p256RInv p]
  rw [hmul]
  refine congrArg (· % p) ?_
  simp only [Nat.mul_add, Nat.add_mul]

private def c0BcDblDec : List (Option (C0BcTag × C0BcSlot × C0BcSlot × C0BcSlot)) :=
  [ some (.add, .s4, .s1, .s1), some (.mul, .s5, .s4, .s4), some (.mul, .s4, .s4, .s5)
  , some (.mul, .s1, .s4, .s1), some (.mul, .s3, .s4, .s3), some (.mul, .s6, .s0, .s5)
  , some (.add, .s7, .s0, .s2), some (.sub, .s0, .s0, .s2), some (.mul, .s2, .s5, .s2)
  , some (.add, .s4, .s0, .s0), some (.add, .s4, .s4, .s0), some (.mul, .s7, .s7, .s4)
  , some (.mul, .s0, .s7, .s7), some (.sub, .s0, .s0, .s6), some (.sub, .s0, .s0, .s6)
  , some (.sub, .s4, .s6, .s0), some (.mul, .s4, .s7, .s4), some (.sub, .s1, .s4, .s1), none ]

private def c0BcMmaddDec : List (Option (C0BcTag × C0BcSlot × C0BcSlot × C0BcSlot)) :=
  [ some (.sub, .s6, .s4, .s0), some (.sub, .s7, .s5, .s1), some (.mul, .s2, .s6, .s6)
  , some (.mul, .s3, .s6, .s2), some (.mul, .s6, .s0, .s2), some (.mul, .s0, .s7, .s7)
  , some (.sub, .s0, .s0, .s3), some (.sub, .s0, .s0, .s6), some (.sub, .s0, .s0, .s6)
  , some (.sub, .s4, .s6, .s0), some (.mul, .s4, .s7, .s4), some (.mul, .s6, .s1, .s3)
  , some (.sub, .s1, .s4, .s6), none ]

private def c0BcDblXzzDec : List (Option (C0BcTag × C0BcSlot × C0BcSlot × C0BcSlot)) :=
  [ some (.add, .s4, .s1, .s1), some (.mul, .s5, .s4, .s4), some (.mul, .s6, .s0, .s5)
  , some (.sub, .s4, .s0, .s2), some (.add, .s1, .s0, .s2), some (.mul, .s4, .s4, .s1)
  , some (.add, .s1, .s4, .s4), some (.add, .s4, .s4, .s1), some (.mul, .s0, .s4, .s4)
  , some (.sub, .s0, .s0, .s6), some (.sub, .s0, .s0, .s6), some (.mul, .s1, .s5, .s2), none ]

private def c0BcXyzzAddDec : List (Option (C0BcTag × C0BcSlot × C0BcSlot × C0BcSlot)) :=
  [ some (.mul, .s0, .s0, .s6), some (.mul, .s4, .s4, .s2), some (.mul, .s1, .s1, .s7)
  , some (.mul, .s5, .s5, .s3), some (.mul, .s2, .s2, .s6), some (.mul, .s3, .s3, .s7)
  , some (.sub, .s4, .s4, .s0), some (.sub, .s5, .s5, .s1), some (.mul, .s6, .s4, .s4)
  , some (.mul, .s7, .s4, .s6), some (.mul, .s2, .s2, .s6), some (.mul, .s3, .s3, .s7)
  , some (.mul, .s6, .s0, .s6), some (.mul, .s0, .s5, .s5), some (.sub, .s0, .s0, .s7)
  , some (.sub, .s0, .s0, .s6), some (.sub, .s0, .s0, .s6), some (.sub, .s4, .s6, .s0)
  , some (.mul, .s4, .s5, .s4), some (.mul, .s1, .s1, .s7), some (.sub, .s1, .s4, .s1), none ]

private theorem c0BcDec_eq :
    c0BcDblHws.map c0DecodeBcHw = c0BcDblDec ∧
    c0BcMmaddHws.map c0DecodeBcHw = c0BcMmaddDec ∧
    c0BcDblXzzHws.map c0DecodeBcHw = c0BcDblXzzDec ∧
    c0BcXyzzAddHws.map c0DecodeBcHw = c0BcXyzzAddDec :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem c0BcDbl_exec_gen (mul add sub : Nat → Nat → Nat)
    (x y zz zzz s4 s5 s6 s7 : Nat) :
    c0ExecDecodedList mul add sub ⟨x, y, zz, zzz, s4, s5, s6, s7⟩ c0BcDblDec =
    let u := add y y
    let v := mul u u
    let w := mul u v
    let wy := mul w y
    let zzz3 := mul w zzz
    let s := mul x v
    let xpz := add x zz
    let xmz := sub x zz
    let zz3 := mul v zz
    let t2 := add xmz xmz
    let t3 := add t2 xmz
    let m := mul xpz t3
    let mm := mul m m
    let x3a := sub mm s
    let x3 := sub x3a s
    let d := sub s x3
    let md := mul m d
    let y3 := sub md wy
    ⟨x3, y3, zz3, zzz3, md, v, s, m⟩ := rfl

private theorem c0BcMmadd_exec_gen (mul add sub : Nat → Nat → Nat)
    (x1 y1 s2 s3 x2 y2 s6 s7 : Nat) :
    c0ExecDecodedList mul add sub ⟨x1, y1, s2, s3, x2, y2, s6, s7⟩ c0BcMmaddDec =
    let h := sub x2 x1
    let r := sub y2 y1
    let hh := mul h h
    let hhh := mul h hh
    let q := mul x1 hh
    let rr := mul r r
    let t1 := sub rr hhh
    let t2 := sub t1 q
    let x3 := sub t2 q
    let d := sub q x3
    let rd := mul r d
    let y1h := mul y1 hhh
    let y3 := sub rd y1h
    ⟨x3, y3, hh, hhh, rd, y2, y1h, r⟩ := rfl

private theorem c0BcDblXzz_exec_gen (mul add sub : Nat → Nat → Nat)
    (x y zz zzz s4 s5 s6 s7 : Nat) :
    c0ExecDecodedList mul add sub ⟨x, y, zz, zzz, s4, s5, s6, s7⟩ c0BcDblXzzDec =
    let u := add y y
    let v := mul u u
    let s := mul x v
    let xmz := sub x zz
    let xpz := add x zz
    let m1 := mul xmz xpz
    let m2 := add m1 m1
    let m := add m1 m2
    let mm := mul m m
    let x3a := sub mm s
    let x3 := sub x3a s
    let zz3 := mul v zz
    ⟨x3, zz3, zz, zzz, m, v, s, s7⟩ := rfl

private theorem c0BcXyzzAdd_exec_gen (mul add sub : Nat → Nat → Nat)
    (x1 y1 zz1 zzz1 x2 y2 zz2 zzz2 : Nat) :
    c0ExecDecodedList mul add sub ⟨x1, y1, zz1, zzz1, x2, y2, zz2, zzz2⟩ c0BcXyzzAddDec =
    let u1 := mul x1 zz2
    let u2 := mul x2 zz1
    let s1 := mul y1 zzz2
    let s2 := mul y2 zzz1
    let zz12 := mul zz1 zz2
    let zzz12 := mul zzz1 zzz2
    let p := sub u2 u1
    let r := sub s2 s1
    let pp := mul p p
    let ppp := mul p pp
    let zz3 := mul zz12 pp
    let zzz3 := mul zzz12 ppp
    let q := mul u1 pp
    let rr := mul r r
    let t1 := sub rr ppp
    let t2 := sub t1 q
    let x3 := sub t2 q
    let d := sub q x3
    let rd := mul r d
    let s1p := mul s1 ppp
    let y3 := sub rd s1p
    ⟨x3, y3, zz3, zzz3, rd, r, q, ppp⟩ := rfl

/-- Decoded 17-op sequence of straight-line `sl_xyzz_madd` (`0x726..0x7a8`). -/
noncomputable def c0SlXyzzMaddDec : List (Option (C0BcTag × C0BcSlot × C0BcSlot × C0BcSlot)) :=
  [ some (.mul, .s6, .s4, .s2), some (.sub, .s6, .s6, .s0), some (.mul, .s7, .s5, .s3)
  , some (.sub, .s7, .s7, .s1), some (.mul, .s4, .s6, .s6), some (.mul, .s5, .s6, .s4)
  , some (.mul, .s6, .s0, .s4), some (.mul, .s2, .s2, .s4), some (.mul, .s3, .s3, .s5)
  , some (.mul, .s0, .s7, .s7), some (.sub, .s0, .s0, .s5), some (.sub, .s0, .s0, .s6)
  , some (.sub, .s0, .s0, .s6), some (.sub, .s4, .s6, .s0), some (.mul, .s4, .s7, .s4)
  , some (.mul, .s6, .s1, .s5), some (.sub, .s1, .s4, .s6), none ]

private theorem c0SlXyzzMadd_exec_gen (mul add sub : Nat → Nat → Nat)
    (x1 y1 zz1 zzz1 x2 y2 s6 s7 : Nat) :
    c0ExecDecodedList mul add sub ⟨x1, y1, zz1, zzz1, x2, y2, s6, s7⟩ c0SlXyzzMaddDec =
    let u2 := mul x2 zz1
    let p := sub u2 x1
    let s2 := mul y2 zzz1
    let r := sub s2 y1
    let pp := mul p p
    let ppp := mul p pp
    let q := mul x1 pp
    let zz3 := mul zz1 pp
    let zzz3 := mul zzz1 ppp
    let rr := mul r r
    let t1 := sub rr ppp
    let t2 := sub t1 q
    let x3 := sub t2 q
    let d := sub q x3
    let rd := mul r d
    let y1p := mul y1 ppp
    let y3 := sub rd y1p
    ⟨x3, y3, zz3, zzz3, rd, ppp, y1p, r⟩ := rfl

/-- Exact Montgomery-field semantics of `c0BcDblHws` (`bc_dbl`): matches `xyzzDblMont`. -/
theorem c0BcDbl_eq_xyzzDblMont (P : XyzzPt) (s4 s5 s6 s7 : Nat) :
    let res := c0ExecBcProg montMul fpAdd fpSub ⟨P.X, P.Y, P.ZZ, P.ZZZ, s4, s5, s6, s7⟩
      c0BcDblHws
    let Q := xyzzDblMont P
    res.s0 = Q.X ∧ res.s1 = Q.Y ∧ res.s2 = Q.ZZ ∧ res.s3 = Q.ZZZ := by
  dsimp only [xyzzDblMont]
  rw [c0ExecBcProg_eq_decoded, c0BcDec_eq.1,
    c0BcDbl_exec_gen montMul fpAdd fpSub P.X P.Y P.ZZ P.ZZZ s4 s5 s6 s7]
  dsimp only
  rw [montMul_three_right, fpSub_twice]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact field semantics of `c0BcMmaddHws` (`bc_mmadd`): matches `xyzzMmadd`. -/
theorem c0BcMmadd_eq_xyzzMmadd (x1 y1 x2 y2 s2 s3 s6 s7 : Nat) :
    let res := c0ExecBcProg fpMul fpAdd fpSub ⟨x1, y1, s2, s3, x2, y2, s6, s7⟩ c0BcMmaddHws
    let Q := xyzzMmadd x1 y1 x2 y2
    res.s0 = Q.X ∧ res.s1 = Q.Y ∧ res.s2 = Q.ZZ ∧ res.s3 = Q.ZZZ := by
  dsimp only [xyzzMmadd]
  rw [c0ExecBcProg_eq_decoded, c0BcDec_eq.2.1,
    c0BcMmadd_exec_gen fpMul fpAdd fpSub x1 y1 s2 s3 x2 y2 s6 s7]
  dsimp only
  rw [fpSub_twice]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact field semantics of `c0BcDblXzzHws` (`bc_dbl_xzz`): computes `(X_dbl, ZZ_dbl)` in
`(S0, S1)` while preserving `S3` (`X_add`) and `S7` (`ZZ_add`) untouched! -/
theorem c0BcDblXzz_eq_xyzzDblXzz (P : XyzzPt) (s4 s5 s6 s7 : Nat) :
    let res := c0ExecBcProg fpMul fpAdd fpSub ⟨P.X, P.Y, P.ZZ, P.ZZZ, s4, s5, s6, s7⟩
      c0BcDblXzzHws
    let Q := xyzzDblXzz P
    res.s0 = Q.1 ∧ res.s1 = Q.2 ∧ res.s3 = P.ZZZ ∧ res.s7 = s7 := by
  dsimp only [xyzzDblXzz]
  rw [c0ExecBcProg_eq_decoded, c0BcDec_eq.2.2.1,
    c0BcDblXzz_exec_gen fpMul fpAdd fpSub P.X P.Y P.ZZ P.ZZZ s4 s5 s6 s7]
  dsimp only
  have hcommM : fpMul (fpSub P.X P.ZZ) (fpAdd P.X P.ZZ) =
      fpMul (fpAdd P.X P.ZZ) (fpSub P.X P.ZZ) := by simp only [fpMul, Nat.mul_comm]
  have hcommA : ∀ t, fpAdd t (fpAdd t t) = fpAdd (fpAdd t t) t := fun t => by
    simp only [fpAdd, Nat.add_comm]
  rw [hcommM, hcommA, fpSub_twice]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact Montgomery-field semantics of `c0BcXyzzAddHws` (`bc_xyzz_add`): matches `xyzzAddMont`. -/
theorem c0BcXyzzAdd_eq_xyzzAddMont (P1 P2 : XyzzPt) :
    let res := c0ExecBcProg montMul fpAdd fpSub
      ⟨P1.X, P1.Y, P1.ZZ, P1.ZZZ, P2.X, P2.Y, P2.ZZ, P2.ZZZ⟩ c0BcXyzzAddHws
    let Q := xyzzAddMont P1 P2
    res.s0 = Q.X ∧ res.s1 = Q.Y ∧ res.s2 = Q.ZZ ∧ res.s3 = Q.ZZZ := by
  dsimp only [xyzzAddMont]
  rw [c0ExecBcProg_eq_decoded, c0BcDec_eq.2.2.2,
    c0BcXyzzAdd_exec_gen montMul fpAdd fpSub P1.X P1.Y P1.ZZ P1.ZZZ P2.X P2.Y P2.ZZ P2.ZZZ]
  dsimp only
  rw [fpSub_twice]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact Montgomery-field semantics of straight-line `sl_xyzz_madd`: matches `xyzzMaddMont`. -/
theorem c0SlXyzzMadd_eq_xyzzMaddMont (P : XyzzPt) (x2 y2 s6 s7 : Nat) :
    let res := c0ExecDecodedList montMul fpAdd fpSub
      ⟨P.X, P.Y, P.ZZ, P.ZZZ, x2, y2, s6, s7⟩ c0SlXyzzMaddDec
    let Q := xyzzMaddMont P x2 y2
    res.s0 = Q.X ∧ res.s1 = Q.Y ∧ res.s2 = Q.ZZ ∧ res.s3 = Q.ZZZ := by
  dsimp only [xyzzMaddMont]
  rw [c0SlXyzzMadd_exec_gen montMul fpAdd fpSub P.X P.Y P.ZZ P.ZZZ x2 y2 s6 s7]
  dsimp only
  rw [fpSub_twice]
  exact ⟨rfl, rfl, rfl, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
