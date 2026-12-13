/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Sim.SimIR
public import LeanQbe.T.Examples.Quartz.Sim.EmitCppSim
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# QuartzSim 64-Bit Limb Algebra & Slot-Arena Separation Logic (`Quartz.Sim.LimbSpec`)

Formal limb representation, `array64` slot-arena invariants (`pIn`, `pSt`, `pOut`, `pTmp`,
`≤ 4` `i64` arguments), and bit-exact 64-bit limb evaluation rules across **all 20 `WordOp`s**
(`<= std3`, `0` `sorry`, `0` warnings):
- Reuses `Sim.numLimbs w := if w == 0 then 0 else (w + 63) / 64` from `EmitCppSim`, paired with
  `topMask64 w`, general `k`-limb `LimbVal` / `bvToLimbs64` / `limbsToBytes` / `array64`
  predicates, and 1-limb (`w ≤ 64`) canonical zero-extended `encode64` / `decode64` bridges.
- Complete 1-limb (`w ≤ 64`) operator semantics (`limb64Const` .. `limb64Ite`) matching
  `LeanQbe.T.OpCode.wp` verbatim, with explicit `s >= w` shift saturation guarding QBE's mod-64
  `OpCode.{shl, lshr, ashr}` semantics.
- `_BitInt(N)` fast-path vs 64-bit limb model equivalence (`evalLimbModel_eq_evalBitIntModel`)
  covering all 20 `WordOp` constructors.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Sim

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Quartz.Backend

@[expose] public section

/-! ## 1. `topMask64`, Multi-Limb `LimbVal`, & 1-Limb `encode64` / `decode64` -/

/-- Canonical 64-bit low-`w`-bit mask (`0#64` for `w = 0`, `2^w - 1` for `1 ≤ w < 64`,
`0xFFFF_FFFF_FFFF_FFFF#64` for `w ≥ 64`), matching `qz::u_mask<W>()` in `qz_sim_rt.hpp`. -/
def topMask64 (w : Nat) : BitVec 64 :=
  BitVec.allOnes 64 >>> (64 - Nat.min w 64)

/-- Encode any `w`-bit `BitVec w` into a single 64-bit limb (zero-extended in bits `w .. 63`). -/
def encode64 {w : Nat} (v : BitVec w) : BitVec 64 :=
  v.setWidth 64

/-- Decode the low `w` bits of a 64-bit limb into `BitVec w`. -/
def decode64 (w : Nat) (x : BitVec 64) : BitVec w :=
  x.setWidth w

/-- Little-endian natural value of a list of 64-bit limbs. -/
def limbsVal64 : List (BitVec 64) → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ 64 * limbsVal64 xs

/-- Split a `Nat` into `k` little-endian 64-bit words. -/
def natToLimbs64 : Nat → Nat → List (BitVec 64)
  | 0, _ => []
  | k + 1, n => BitVec.ofNat 64 n :: natToLimbs64 k (n / 2 ^ 64)

/-- Encode an arbitrary-width `BitVec w` into `numLimbs w` little-endian 64-bit words. -/
def bvToLimbs64 {w : Nat} (v : BitVec w) : List (BitVec 64) :=
  natToLimbs64 (numLimbs w) v.toNat

/-- Decode a little-endian `BitVec 64` limb list back into `BitVec w`. -/
def limbs64ToBv (w : Nat) (xs : List (BitVec 64)) : BitVec w :=
  BitVec.ofNat w (limbsVal64 xs)

/-- Multi-limb representation invariant: `xs` has `numLimbs w` words whose `limbsVal64` equals
`v.toNat` (implying canonical zero-masking above bit `w`). -/
def LimbVal {w : Nat} (xs : List (BitVec 64)) (v : BitVec w) : Prop :=
  xs.length = numLimbs w ∧ limbsVal64 xs = v.toNat

/-- Little-endian byte serialization of `xs : List (BitVec 64)` (`8 * xs.length` bytes). -/
def limbsToBytes : List (BitVec 64) → List UInt8
  | [] => []
  | x :: xs => Int.toBytes 8 x.toInt ++ limbsToBytes xs

/-- Byte serialization of an arbitrary-width `BitVec w` padded to `8 * numLimbs w` bytes. -/
def bvLimbBytes {w : Nat} (v : BitVec w) : List UInt8 :=
  limbsToBytes (bvToLimbs64 v)

/-! ## 2. Heterogeneous `BitVecs ws` ↔ `array64` Slot-Arena Marshaling (`≤ 4` `i64` Args) -/

/-- Check that every width in `ws` fits in a single 64-bit limb (`w ≤ 64`). -/
def allWidthsLe64 (ws : List Nat) : Bool :=
  ws.all (· ≤ 64)

/-- Check that a single `WordOp`'s operand and result bitwidths fit in `≤ 64` bits. -/
def checkWordOpLe64 (op : WordOp) : Bool :=
  match op with
  | .shl w nw _ _ | .lshr w nw _ _ | .ashr w nw _ _ => (w ≤ 64) && (nw ≤ 64)
  | .eq w _ _ | .ult w _ _ | .slt w _ _ => w ≤ 64
  | .extract aw _ len _ => (aw ≤ 64) && (len ≤ 64)
  | .concat w1 w2 _ _ => w1 + w2 ≤ 64
  | .zext aw w' _ | .sext aw w' _ => (aw ≤ 64) && (w' ≤ 64)
  | _ => op.outWidth ≤ 64

/-- Check that a `WordModule` is `checkWf` and every slot fits in `≤ 64` bits. -/
def checkWordModuleLe64 {In Reg Out : List Nat} (wm : WordModule In Reg Out) : Bool :=
  wm.checkWf && allWidthsLe64 In && allWidthsLe64 Reg && allWidthsLe64 Out &&
  wm.stmts.toList.all checkWordOpLe64

/-- Check that a `SimModule` is `checkWf`, has zero blackboxes, and fits in `≤ 64` bits per slot
and `≤ 64` domains. -/
def checkSimModuleLe64 {In Reg Out : List Nat} (sm : SimModule In Reg Out) : Bool :=
  sm.checkWf && sm.blackboxes.isEmpty && (sm.domains.size ≤ 64) &&
  allWidthsLe64 In && allWidthsLe64 Reg && allWidthsLe64 Out &&
  sm.stmts.toList.all checkWordOpLe64

/-- Marshal a `BitVecs ws` tuple into `ws.length` zero-extended 64-bit words. -/
def encodeHVec64 : {ws : List Nat} → BitVecs ws → List (BitVec 64)
  | [], () => []
  | _ :: _, (x, xs) => encode64 x :: encodeHVec64 xs

/-- Unmarshal a `List (BitVec 64)` back into `BitVecs ws`. -/
def decodeHVec64 : (ws : List Nat) → List (BitVec 64) → BitVecs ws
  | [], _ => ()
  | w :: ws, xs => (decode64 w (xs.headD 0#64), decodeHVec64 ws xs.tail)

/-- Separation-logic slot-arena invariant over `4` `i64` pointers `(pIn, pSt, pOut, pTmp)`
plus caller frame `R`. -/
def SimArenaMem (pIn pSt pOut pTmp : BitVec 64)
    (inWords stWords outWords tmpWords : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 pIn inWords ⋆ array64 pSt stWords ⋆ array64 pOut outWords ⋆
    array64 pTmp tmpWords ⋆ R

/-! ## 3. 1-Limb (`w ≤ 64`) Operator Models Matching `LeanQbe.T.OpCode.wp` Verbatim -/

/-- `.const w val` on 64-bit limb. -/
def limb64Const {w : Nat} (val : BitVec w) : BitVec 64 :=
  encode64 val

/-- `.not w a`: bitwise complement masked to `w` bits. -/
def limb64Not (w : Nat) (x : BitVec 64) : BitVec 64 :=
  (~~~x) &&& topMask64 w

/-- `.and w a b` on zero-extended 64-bit limbs. -/
def limb64And (x y : BitVec 64) : BitVec 64 :=
  x &&& y

/-- `.or w a b` on zero-extended 64-bit limbs. -/
def limb64Or (x y : BitVec 64) : BitVec 64 :=
  x ||| y

/-- `.xor w a b` on zero-extended 64-bit limbs. -/
def limb64Xor (x y : BitVec 64) : BitVec 64 :=
  x ^^^ y

/-- `.add w a b` masked to `w` bits. -/
def limb64Add (w : Nat) (x y : BitVec 64) : BitVec 64 :=
  (x + y) &&& topMask64 w

/-- `.sub w a b` masked to `w` bits. -/
def limb64Sub (w : Nat) (x y : BitVec 64) : BitVec 64 :=
  (x - y) &&& topMask64 w

/-- `.mul w a b` masked to `w` bits. -/
def limb64Mul (w : Nat) (x y : BitVec 64) : BitVec 64 :=
  (x * y) &&& topMask64 w

/-- `.shl w nw a s`: saturates to `0#64` when `sh >= w`, avoiding `OpCode.shl`'s mod-64 wrap. -/
def limb64Shl (w : Nat) (x sh : BitVec 64) : BitVec 64 :=
  if sh.ult (BitVec.ofNat 64 w) then (x <<< (sh.toNat % 64)) &&& topMask64 w else 0#64

/-- `.lshr w nw a s`: saturates to `0#64` when `sh >= w`, avoiding `OpCode.lshr`'s mod-64 wrap. -/
def limb64Lshr (w : Nat) (x sh : BitVec 64) : BitVec 64 :=
  if sh.ult (BitVec.ofNat 64 w) then x >>> (sh.toNat % 64) else 0#64

/-- Sign-extend the low `w` (`1 ≤ w ≤ 64`) bits of `x` to 64 bits via `shl (64-w)` + `ashr (64-w)`,
written with `(% 64)` to match `OpCode.wp` by `rfl`. -/
def limb64Sext64 (w : Nat) (x : BitVec 64) : BitVec 64 :=
  let pad := (BitVec.ofNat 64 (64 - w)).toNat % 64
  (x <<< pad).sshiftRight pad

/-- `.ashr w nw a s`: sign-extends `w` to `64`, clamps `sh >= w` to `63`, and masks to `w` bits. -/
def limb64Ashr (w : Nat) (x sh : BitVec 64) : BitVec 64 :=
  if w == 0 then 0#64
  else
    let sx := limb64Sext64 w x
    let eff := if sh.ult (BitVec.ofNat 64 w) then sh else 63#64
    (sx.sshiftRight (eff.toNat % 64)) &&& topMask64 w

/-- `.eq w a b` returning `0#64` or `1#64` (`OpCode.cmp .eq` + `OpCode.ofBool 64`). -/
def limb64Eq (x y : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (decide (x = y)).toNat

/-- `.ult w a b` returning `0#64` or `1#64` (`OpCode.cmp .ult` + `OpCode.ofBool 64`). -/
def limb64Ult (x y : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (x.ult y).toNat

/-- `.slt w a b` returning `0#64` or `1#64` via `limb64Sext64` + `OpCode.cmp .slt`. -/
def limb64Slt (w : Nat) (x y : BitVec 64) : BitVec 64 :=
  if w == 0 then 0#64
  else BitVec.ofNat 64 ((limb64Sext64 w x).slt (limb64Sext64 w y)).toNat

/-- `.extract aw lo len a` via `lshr lo` (`lo < 64`, else `0#64`) + `topMask64 len`. -/
def limb64Extract (lo len : Nat) (x : BitVec 64) : BitVec 64 :=
  if lo < 64 then (x >>> ((BitVec.ofNat 64 lo).toNat % 64)) &&& topMask64 len else 0#64

/-- `.concat w1 w2 hi lo` (`w1 + w2 ≤ 64`) via `(hi <<< w2) ||| lo`. -/
def limb64Concat (w2 : Nat) (xHi xLo : BitVec 64) : BitVec 64 :=
  if w2 < 64 then (xHi <<< ((BitVec.ofNat 64 w2).toNat % 64)) ||| xLo else xLo

/-- `.zext aw w' a` (`w' ≤ 64`) via `x &&& topMask64 w'` (handles both widening and narrowing). -/
def limb64Zext (w' : Nat) (x : BitVec 64) : BitVec 64 :=
  x &&& topMask64 w'

/-- `.sext aw w' a` (`aw, w' ≤ 64`) via `limb64Sext64 aw x &&& topMask64 w'`. -/
def limb64Sext (aw w' : Nat) (x : BitVec 64) : BitVec 64 :=
  if aw == 0 then 0#64 else (limb64Sext64 aw x) &&& topMask64 w'

/-- `.rep ew n a` (`ew * n ≤ 64`) via `n`-fold unrolled `limb64Concat` matching `replicate_succ`. -/
def limb64Rep (ew : Nat) : Nat → BitVec 64 → BitVec 64
  | 0, _ => 0#64
  | k + 1, x => limb64Concat (ew * k) x (limb64Rep ew k x)

/-- `.ite w c t f` via `decide (xC = 1#64)` + `select`. -/
def limb64Ite (xC xT xF : BitVec 64) : BitVec 64 :=
  if decide (xC = 1#64) then xT else xF

/-- `_BitInt(N)` C++23 fast-path reference model (exact `BitVec op.outWidth` semantics). -/
def evalBitIntModel (env : Array (Σ w : Nat, BitVec w)) (op : WordOp) : BitVec op.outWidth :=
  evalWordOp env op

/-- 64-bit QBE limb model evaluating `op` over a flat `Array (BitVec 64)` slot file. -/
def evalLimbModel (env64 : Array (BitVec 64)) : WordOp → BitVec 64
  | .const _ val => limb64Const val
  | .not w a => limb64Not w (env64.getD a 0#64)
  | .and _ a b => limb64And (env64.getD a 0#64) (env64.getD b 0#64)
  | .or _ a b => limb64Or (env64.getD a 0#64) (env64.getD b 0#64)
  | .xor _ a b => limb64Xor (env64.getD a 0#64) (env64.getD b 0#64)
  | .add w a b => limb64Add w (env64.getD a 0#64) (env64.getD b 0#64)
  | .sub w a b => limb64Sub w (env64.getD a 0#64) (env64.getD b 0#64)
  | .mul w a b => limb64Mul w (env64.getD a 0#64) (env64.getD b 0#64)
  | .shl w _ a s => limb64Shl w (env64.getD a 0#64) (env64.getD s 0#64)
  | .lshr w _ a s => limb64Lshr w (env64.getD a 0#64) (env64.getD s 0#64)
  | .ashr w _ a s => limb64Ashr w (env64.getD a 0#64) (env64.getD s 0#64)
  | .eq _ a b => limb64Eq (env64.getD a 0#64) (env64.getD b 0#64)
  | .ult _ a b => limb64Ult (env64.getD a 0#64) (env64.getD b 0#64)
  | .slt w a b => limb64Slt w (env64.getD a 0#64) (env64.getD b 0#64)
  | .extract _ lo len a => limb64Extract lo len (env64.getD a 0#64)
  | .concat _ w2 hi lo => limb64Concat w2 (env64.getD hi 0#64) (env64.getD lo 0#64)
  | .zext _ w' a => limb64Zext w' (env64.getD a 0#64)
  | .sext aw w' a => limb64Sext aw w' (env64.getD a 0#64)
  | .rep ew n a => limb64Rep ew n (env64.getD a 0#64)
  | .ite _ c t f => limb64Ite (env64.getD c 0#64) (env64.getD t 0#64) (env64.getD f 0#64)

end

/-! ## 4. Algebraic Proofs for `numLimbs`, `LimbVal`, Arena Marshaling, & All 20 `WordOp`s -/

public section

theorem numLimbs_zero : numLimbs 0 = 0 := rfl

theorem numLimbs_of_pos_le64 {w : Nat} (hpos : 0 < w) (hle : w ≤ 64) : numLimbs w = 1 := by
  unfold numLimbs
  have hne : (w == 0) = false := beq_false_of_ne (by omega)
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

theorem limbsToBytes_length : ∀ (xs : List (BitVec 64)),
    (limbsToBytes xs).length = 8 * xs.length
  | [] => rfl
  | x :: xs => by
    dsimp only [limbsToBytes, List.length_cons]
    rw [List.length_append, Int.toBytes_length, limbsToBytes_length xs]
    omega

theorem natToLimbs64_length : ∀ (k n : Nat), (natToLimbs64 k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [natToLimbs64, natToLimbs64_length k]

theorem limbsVal64_natToLimbs64 :
    ∀ (k n : Nat), n < 2 ^ (64 * k) → limbsVal64 (natToLimbs64 k n) = n
  | 0, n, hlt => by simp [natToLimbs64, limbsVal64] at hlt ⊢; omega
  | k + 1, n, hlt => by
    have hpow : 2 ^ (64 * (k + 1)) = 2 ^ 64 * 2 ^ (64 * k) := by
      rw [show 64 * (k + 1) = 64 + 64 * k by omega, Nat.pow_add]
    have hdiv : n / 2 ^ 64 < 2 ^ (64 * k) := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64), Nat.mul_comm, ← hpow]
      exact hlt
    dsimp only [natToLimbs64, limbsVal64]
    rw [BitVec.toNat_ofNat, limbsVal64_natToLimbs64 k (n / 2 ^ 64) hdiv]
    exact Nat.mod_add_div n (2 ^ 64)

theorem bvToLimbs64_limbVal {w : Nat} (v : BitVec w) : LimbVal (bvToLimbs64 v) v := by
  refine ⟨natToLimbs64_length (numLimbs w) v.toNat, ?_⟩
  apply limbsVal64_natToLimbs64
  by_cases hw0 : w = 0
  · subst hw0
    have hv : v.toNat < 2 ^ 0 := v.isLt
    simpa [numLimbs] using hv
  · have hle : w ≤ 64 * numLimbs w := by
      unfold numLimbs
      have hne : (w == 0) = false := beq_false_of_ne hw0
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    exact Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hle)

theorem limbs64ToBv_of_limbVal {w : Nat} {xs : List (BitVec 64)} {v : BitVec w}
    (h : LimbVal xs v) : limbs64ToBv w xs = v := by
  apply BitVec.eq_of_toNat_eq
  rw [limbs64ToBv, BitVec.toNat_ofNat, h.2, Nat.mod_eq_of_lt v.isLt]

theorem encodeHVec64_length : ∀ {ws : List Nat} (xs : BitVecs ws),
    (encodeHVec64 xs).length = ws.length
  | [], () => rfl
  | _ :: ws, (_, xs) => congrArg Nat.succ (encodeHVec64_length (ws := ws) xs)

theorem decode64_encode64 {w : Nat} (hw : w ≤ 64) (v : BitVec w) :
    decode64 w (encode64 v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [decode64, encode64, hi, Nat.lt_of_lt_of_le hi hw]

theorem decodeHVec64_encodeHVec64 :
    ∀ {ws : List Nat} (_h : allWidthsLe64 ws = true) (xs : BitVecs ws),
      decodeHVec64 ws (encodeHVec64 xs) = xs
  | [], _, () => rfl
  | _ :: ws, h, (x, xs) => by
    simp only [allWidthsLe64, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    dsimp only [encodeHVec64, decodeHVec64, List.headD_cons, List.tail_cons]
    rw [decode64_encode64 h.1, decodeHVec64_encodeHVec64 h.2 xs]

theorem encode64_getLsbD {w : Nat} (v : BitVec w) (i : Nat) :
    (encode64 v).getLsbD i = (decide (i < 64) && v.getLsbD i) := by
  simp [encode64, BitVec.getLsbD_setWidth]

theorem encode64_toNat {w : Nat} (hw : w ≤ 64) (v : BitVec w) :
    (encode64 v).toNat = v.toNat := by
  simp only [encode64, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hw))

theorem encode64_inj {w : Nat} (hw : w ≤ 64) {a b : BitVec w}
    (h : encode64 a = encode64 b) : a = b := by
  have h1 := congrArg (decode64 w) h
  rwa [decode64_encode64 hw, decode64_encode64 hw] at h1

theorem getLsbD_topMask64 {w i : Nat} (_hi : i < 64) :
    (topMask64 w).getLsbD i = decide (i < Nat.min w 64) := by
  have h1 := BitVec.getLsbD_ushiftRight (BitVec.allOnes 64) (64 - Nat.min w 64) i
  change (topMask64 w).getLsbD i = _ at h1
  rw [h1, BitVec.getLsbD_allOnes]
  by_cases hlt : i < Nat.min w 64
  · have h2 : 64 - Nat.min w 64 + i < 64 := by omega
    simp [hlt, h2]
  · have h2 : ¬(64 - Nat.min w 64 + i < 64) := by omega
    simp [hlt, h2]

theorem getLsbD_topMask64_of_le {w i : Nat} (hw : w ≤ 64) (hi : i < 64) :
    (topMask64 w).getLsbD i = decide (i < w) := by
  rw [getLsbD_topMask64 hi]
  have hmin : Nat.min w 64 = w := Nat.min_eq_left hw
  rw [hmin]

theorem and_topMask64_eq_setWidth {w : Nat} (hw : w ≤ 64) (z : BitVec 64) :
    z &&& topMask64 w = encode64 (z.setWidth w) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, getLsbD_topMask64_of_le hw hi, encode64_getLsbD, BitVec.getLsbD_setWidth]
  by_cases hiw : i < w <;> simp [hi, hiw]

/-! ### Per-`WordOp` 1-Limb Soundness Lemmas (1–20) -/

theorem limb64Const_sound {w : Nat} (val : BitVec w) :
    limb64Const val = encode64 val := rfl

theorem limb64Not_sound {w : Nat} (hw : w ≤ 64) (a : BitVec w) :
    limb64Not w (encode64 a) = encode64 (~~~a) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [limb64Not, BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_topMask64_of_le hw hi,
    encode64_getLsbD, encode64_getLsbD]
  by_cases hiw : i < w
  · simp [hi, hiw]
  · have hge : w ≤ i := by omega
    simp [hi, hiw, BitVec.getLsbD_of_ge a i hge]

theorem limb64And_sound {w : Nat} (a b : BitVec w) :
    limb64And (encode64 a) (encode64 b) = encode64 (a &&& b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [limb64And, encode64, hi]

theorem limb64Or_sound {w : Nat} (a b : BitVec w) :
    limb64Or (encode64 a) (encode64 b) = encode64 (a ||| b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [limb64Or, encode64, hi]

theorem limb64Xor_sound {w : Nat} (a b : BitVec w) :
    limb64Xor (encode64 a) (encode64 b) = encode64 (a ^^^ b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [limb64Xor, encode64, hi]

theorem limb64Add_sound {w : Nat} (hw : w ≤ 64) (a b : BitVec w) :
    limb64Add w (encode64 a) (encode64 b) = encode64 (a + b) := by
  rw [limb64Add, and_topMask64_eq_setWidth hw]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, encode64_toNat hw, encode64_toNat hw,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw), BitVec.toNat_add]

theorem limb64Sub_sound {w : Nat} (hw : w ≤ 64) (a b : BitVec w) :
    limb64Sub w (encode64 a) (encode64 b) = encode64 (a - b) := by
  rw [limb64Sub, and_topMask64_eq_setWidth hw]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_sub, encode64_toNat hw, encode64_toNat hw,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw), BitVec.toNat_sub]
  have hbLt : b.toNat < 2 ^ w := b.isLt
  have hdvd : 2 ^ 64 = 2 ^ w * (2 ^ (64 - w) - 1) + 2 ^ w := by
    have hp : 1 ≤ 2 ^ (64 - w) := Nat.one_le_pow (64 - w) 2 (by decide)
    have hmul : 2 ^ w * 2 ^ (64 - w) = 2 ^ 64 := by
      rw [← Nat.pow_add, show w + (64 - w) = 64 by omega]
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, hmul]
    have hle : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hw
    omega
  have hsplit : 2 ^ 64 - b.toNat + a.toNat =
      2 ^ w * (2 ^ (64 - w) - 1) + (2 ^ w - b.toNat + a.toNat) := by omega
  rw [hsplit, Nat.mul_add_mod]

theorem limb64Mul_sound {w : Nat} (hw : w ≤ 64) (a b : BitVec w) :
    limb64Mul w (encode64 a) (encode64 b) = encode64 (a * b) := by
  rw [limb64Mul, and_topMask64_eq_setWidth hw]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_mul, encode64_toNat hw, encode64_toNat hw,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw), BitVec.toNat_mul]

private theorem encode64_ult_ofNat_iff {nw w : Nat} (hnw : nw ≤ 64) (hw : w ≤ 64)
    (s : BitVec nw) :
    (encode64 s).ult (BitVec.ofNat 64 w) = decide (s.toNat < w) := by
  have hw64 : (BitVec.ofNat 64 w).toNat = w := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 2 ^ 64)]
  rw [BitVec.ult, encode64_toNat hnw, hw64]

theorem limb64Shl_sound {w nw : Nat} (hw : w ≤ 64) (hnw : nw ≤ 64)
    (a : BitVec w) (s : BitVec nw) :
    limb64Shl w (encode64 a) (encode64 s) = encode64 (a <<< s) := by
  unfold limb64Shl
  rw [encode64_ult_ofNat_iff hnw hw, encode64_toNat hnw]
  by_cases hlt : s.toNat < w
  · simp only [decide_eq_true hlt, ↓reduceIte,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hw)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, getLsbD_topMask64_of_le hw hi, BitVec.getLsbD_shiftLeft,
      encode64_getLsbD, encode64_getLsbD, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft]
    by_cases hiw : i < w
    · have his64 : i - s.toNat < 64 := by omega
      simp [hi, hiw, his64]
    · simp [hi, hiw]
  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
    symm
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encode64_getLsbD, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft]
    by_cases hiw : i < w
    · have his : i < s.toNat := by omega
      simp [hi, hiw, his]
    · simp [hi, hiw]

theorem limb64Lshr_sound {w nw : Nat} (hw : w ≤ 64) (hnw : nw ≤ 64)
    (a : BitVec w) (s : BitVec nw) :
    limb64Lshr w (encode64 a) (encode64 s) = encode64 (a >>> s) := by
  unfold limb64Lshr
  rw [encode64_ult_ofNat_iff hnw hw, encode64_toNat hnw]
  by_cases hlt : s.toNat < w
  · simp only [decide_eq_true hlt, ↓reduceIte,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hw)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_ushiftRight, encode64_getLsbD, encode64_getLsbD,
      BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
    by_cases hsi : s.toNat + i < w
    · have hsi64 : s.toNat + i < 64 := by omega
      simp [hi, hsi64]
    · have hge : w ≤ s.toNat + i := by omega
      simp [hi, BitVec.getLsbD_of_ge a (s.toNat + i) hge]
  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
    symm
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encode64_getLsbD, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
    have hge : w ≤ s.toNat + i := by omega
    simp [hi, BitVec.getLsbD_of_ge a (s.toNat + i) hge]

theorem limb64Sext64_sound {w : Nat} (hpos : 0 < w) (hw : w ≤ 64) (a : BitVec w) :
    limb64Sext64 w (encode64 a) = a.signExtend 64 := by
  unfold limb64Sext64
  have hpad : (BitVec.ofNat 64 (64 - w)).toNat % 64 = 64 - w := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 - w < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 64 - w < 64)]
  dsimp only
  rw [hpad]
  have hmsb : ((encode64 a) <<< (64 - w)).msb = a.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft, encode64_getLsbD,
      BitVec.msb_eq_getLsbD_last]
    have hn1 : ¬(63 < 64 - w) := by omega
    have hsub : 63 - (64 - w) = w - 1 := by omega
    have hw64 : w - 1 < 64 := by omega
    simp [hn1, hsub, hw64]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend]
  have hni : ¬(64 ≤ i) := by omega
  simp only [hni, decide_false, Bool.not_false, Bool.true_and, hi, decide_true]
  by_cases hiw : i < w
  · have h1 : 64 - w + i < 64 := by omega
    have h2 : ¬(64 - w + i < 64 - w) := by omega
    have h3 : (64 - w + i) - (64 - w) = i := by omega
    rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), BitVec.getLsbD_shiftLeft, encode64_getLsbD]
    simp [hi, hiw, h1, h2, h3]
  · have h1 : ¬(64 - w + i < 64) := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h h1), hmsb]
    simp [hiw]

theorem limb64Ashr_sound {w nw : Nat} (hw : w ≤ 64) (hnw : nw ≤ 64)
    (a : BitVec w) (s : BitVec nw) :
    limb64Ashr w (encode64 a) (encode64 s) = encode64 (BitVec.sshiftRight' a s) := by
  unfold limb64Ashr BitVec.sshiftRight'
  by_cases hw0 : w = 0
  · subst hw0
    simp only [beq_self_eq_true, ↓reduceIte]
    symm; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [encode64, hi]
  · have hpos : 0 < w := by omega
    have hne : (w == 0) = false := beq_false_of_ne hw0
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [limb64Sext64_sound hpos hw, encode64_ult_ofNat_iff hnw hw]
    have hmsb : (a.signExtend 64).msb = a.msb := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last]
      by_cases hw64 : w = 64
      · subst hw64; simp
      · have hn63 : ¬(63 < w) := by omega
        simp [hn63]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, getLsbD_topMask64_of_le hw hi, encode64_getLsbD,
      BitVec.getLsbD_sshiftRight]
    by_cases hiw : i < w
    · have hni64 : ¬(64 ≤ i) := by omega
      have hniw : ¬(w ≤ i) := by omega
      by_cases hlt : s.toNat < w
      · have hsMod : (encode64 s).toNat % 64 = s.toNat := by
          rw [encode64_toNat hnw, Nat.mod_eq_of_lt (by omega : s.toNat < 64)]
        simp only [decide_eq_true hlt, ↓reduceIte, hsMod, BitVec.getLsbD_sshiftRight,
          hi, hiw, hni64, hniw, decide_false, Bool.not_false, Bool.true_and, decide_true]
        by_cases hsi64 : s.toNat + i < 64
        · rw [ite_eq_left_iff.mpr (fun h => absurd hsi64 h), BitVec.getLsbD_signExtend]
          simp [hsi64]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hsi64), hmsb]
          have hsiw : ¬(s.toNat + i < w) := by omega
          simp [hsiw]
      · have hsiw : ¬(s.toNat + i < w) := by omega
        have h63 : (63#64 : BitVec 64).toNat % 64 = 63 := rfl
        simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, h63,
          BitVec.getLsbD_sshiftRight, hi, hiw, hni64, hniw, hsiw,
          decide_false, Bool.not_false, Bool.true_and, decide_true]
        by_cases hi0 : i = 0
        · subst hi0
          simp only [Nat.add_zero, show (63 < 64) = True by decide, ↓reduceIte, Bool.and_true]
          rw [← BitVec.msb_eq_getLsbD_last, hmsb]
        · have h63i : ¬(63 + i < 64) := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h h63i), hmsb, Bool.and_true]
    · have hge : w ≤ i := by omega
      simp [hi, hiw, hge]

theorem limb64Eq_sound {w : Nat} (hw : w ≤ 64) (a b : BitVec w) :
    limb64Eq (encode64 a) (encode64 b) = encode64 (if a == b then 1#1 else 0#1) := by
  unfold limb64Eq
  by_cases hab : a = b
  · subst hab; simp [encode64]
  · have hne64 : encode64 a ≠ encode64 b := fun h => hab (encode64_inj hw h)
    have hbeq : (a == b) = false := beq_false_of_ne hab
    rw [decide_eq_false hne64, hbeq]
    rfl

theorem limb64Ult_sound {w : Nat} (hw : w ≤ 64) (a b : BitVec w) :
    limb64Ult (encode64 a) (encode64 b) = encode64 (if a < b then 1#1 else 0#1) := by
  unfold limb64Ult
  have hltEq : (encode64 a).ult (encode64 b) = decide (a < b) := by
    rw [BitVec.ult, encode64_toNat hw, encode64_toNat hw]
    by_cases h : a < b
    · have hn : a.toNat < b.toNat := BitVec.lt_def.mp h
      simp [h, hn]
    · have hn : ¬(a.toNat < b.toNat) := fun h' => h (BitVec.lt_def.mpr h')
      simp [h, hn]
  rw [hltEq]
  by_cases hlt : a < b <;> simp [hlt, encode64]

theorem limb64Slt_sound {w : Nat} (hw : w ≤ 64) (a b : BitVec w) :
    limb64Slt w (encode64 a) (encode64 b) = encode64 (if BitVec.slt a b then 1#1 else 0#1) := by
  unfold limb64Slt
  by_cases hw0 : w = 0
  · subst hw0
    have ha : a = 0#0 := Subsingleton.elim _ _
    have hb : b = 0#0 := Subsingleton.elim _ _
    subst ha hb; rfl
  · have hpos : 0 < w := by omega
    have hne : (w == 0) = false := beq_false_of_ne hw0
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [limb64Sext64_sound hpos hw, limb64Sext64_sound hpos hw]
    have hslt : (a.signExtend 64).slt (b.signExtend 64) = a.slt b := by
      simp only [BitVec.slt, BitVec.toInt_signExtend_of_le hw]
    rw [hslt]
    cases a.slt b <;> rfl

theorem limb64Extract_sound {aw : Nat} (lo len : Nat) (haw : aw ≤ 64) (hlen : len ≤ 64)
    (a : BitVec aw) :
    limb64Extract lo len (encode64 a) = encode64 (a.extractLsb' lo len) := by
  unfold limb64Extract
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [encode64_getLsbD, BitVec.getLsbD_extractLsb']
  by_cases hlo : lo < 64
  · have hloMod : (BitVec.ofNat 64 lo).toNat % 64 = lo := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lo < 2 ^ 64), Nat.mod_eq_of_lt hlo]
    rw [ite_eq_left_iff.mpr (fun h => absurd hlo h), hloMod, BitVec.getLsbD_and,
      getLsbD_topMask64_of_le hlen hi, BitVec.getLsbD_ushiftRight, encode64_getLsbD]
    by_cases hil : i < len
    · by_cases hloi : lo + i < 64
      · simp [hi, hil, hloi]
      · simp [hi, hil, hloi, BitVec.getLsbD_of_ge a (lo + i) (by omega : aw ≤ lo + i)]
    · simp [hi, hil]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hlo)]
    simp [hi, BitVec.getLsbD_of_ge a (lo + i) (by omega : aw ≤ lo + i)]

theorem limb64Concat_sound {w1 w2 : Nat} (hsum : w1 + w2 ≤ 64)
    (hi : BitVec w1) (lo : BitVec w2) :
    limb64Concat w2 (encode64 hi) (encode64 lo) = encode64 (hi ++ lo) := by
  unfold limb64Concat
  by_cases hw2 : w2 < 64
  · have hw2Mod : (BitVec.ofNat 64 w2).toNat % 64 = w2 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w2 < 2 ^ 64), Nat.mod_eq_of_lt hw2]
    rw [ite_eq_left_iff.mpr (fun h => absurd hw2 h), hw2Mod]
    apply BitVec.eq_of_getLsbD_eq
    intro i hiLt
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, encode64_getLsbD, encode64_getLsbD,
      encode64_getLsbD, BitVec.getLsbD_append]
    by_cases hiw2 : i < w2
    · simp [hiLt, hiw2]
    · have hge : w2 ≤ i := by omega
      have hsub64 : i - w2 < 64 := by omega
      simp [hiLt, hiw2, hsub64, BitVec.getLsbD_of_ge lo i hge]
  · have hw2Eq : w2 = 64 := by omega
    have hw1Eq : w1 = 0 := by omega
    subst hw2Eq hw1Eq
    rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.lt_irrefl 64))]
    apply BitVec.eq_of_getLsbD_eq
    intro i hiLt
    rw [encode64_getLsbD, encode64_getLsbD, BitVec.getLsbD_append]
    simp [hiLt]

theorem limb64Zext_sound {aw : Nat} (w' : Nat) (hw' : w' ≤ 64) (a : BitVec aw) :
    limb64Zext w' (encode64 a) = encode64 (a.setWidth w') := by
  unfold limb64Zext
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, getLsbD_topMask64_of_le hw' hi, encode64_getLsbD,
    encode64_getLsbD, BitVec.getLsbD_setWidth]
  by_cases hiw' : i < w' <;> simp [hi, hiw']

theorem limb64Sext_sound {aw : Nat} (w' : Nat) (haw : aw ≤ 64) (hw' : w' ≤ 64)
    (a : BitVec aw) :
    limb64Sext aw w' (encode64 a) = encode64 (a.signExtend w') := by
  unfold limb64Sext
  by_cases haw0 : aw = 0
  · subst haw0
    have ha : a = 0#0 := Subsingleton.elim _ _
    subst ha
    simp only [beq_self_eq_true, ↓reduceIte]
    symm; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [encode64_getLsbD, BitVec.getLsbD_signExtend]
    simp [hi]
  · have hpos : 0 < aw := by omega
    have hne : (aw == 0) = false := beq_false_of_ne haw0
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [limb64Sext64_sound hpos haw]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, getLsbD_topMask64_of_le hw' hi, encode64_getLsbD,
      BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend]
    by_cases hiw' : i < w' <;> simp [hi, hiw']

theorem limb64Rep_sound {ew : Nat} (n : Nat) (hprod : ew * n ≤ 64) (a : BitVec ew) :
    limb64Rep ew n (encode64 a) = encode64 (BitVec.replicate n a) := by
  induction n with
  | zero =>
    dsimp only [limb64Rep]
    symm; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [encode64, hi]
  | succ k ih =>
    have hsum : ew + ew * k ≤ 64 := by rw [Nat.mul_succ] at hprod; omega
    have hkLe : ew * k ≤ 64 := by omega
    dsimp only [limb64Rep]
    rw [ih hkLe, limb64Concat_sound hsum, BitVec.replicate_succ]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encode64_getLsbD, encode64_getLsbD]
    simp [hi]

theorem limb64Ite_sound {w : Nat} (c : BitVec 1) (t f : BitVec w) :
    limb64Ite (encode64 c) (encode64 t) (encode64 f) =
      encode64 (if c == 1#1 then t else f) := by
  unfold limb64Ite
  have hcEq : decide (encode64 c = 1#64) = (c == 1#1) := by
    by_cases hc : c = 1#1
    · subst hc; rfl
    · have hne : encode64 c ≠ 1#64 := by
        intro h
        exact hc (encode64_inj (by decide : 1 ≤ 64) (a := c) (b := 1#1) h)
      simp [hc, hne]
  rw [hcEq]
  cases (c == 1#1) <;> rfl

/-! ### Master `_BitInt(N)` Fast-Path ↔ 64-Bit Limb Model Equivalence (All 20 `WordOp`s) -/

theorem evalLimbModel_eq_evalBitIntModel
    (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w))
    (env64 : Array (BitVec 64)) (op : WordOp)
    (hWf : checkWordOpWf widths op = true)
    (hOpLe : checkWordOpLe64 op = true)
    (hEnv : ∀ s w, checkSlotWidth widths s w = true → w ≤ 64 →
      env64.getD s 0#64 = encode64 (lookupBv env w s)) :
    evalLimbModel env64 op = encode64 (evalBitIntModel env op) := by
  cases op with
  | const w val => exact limb64Const_sound val
  | not w a =>
    dsimp only [evalLimbModel, evalBitIntModel, evalWordOp, checkWordOpWf,
      checkWordOpLe64, WordOp.outWidth] at hWf hOpLe ⊢
    have hw : w ≤ 64 := of_decide_eq_true hOpLe
    rw [hEnv a w hWf hw]; exact limb64Not_sound hw _
  | and w a b =>
    dsimp only [evalLimbModel, evalBitIntModel, evalWordOp, checkWordOpWf,
      checkWordOpLe64, WordOp.outWidth] at hWf hOpLe ⊢
    rw [Bool.and_eq_true] at hWf
    have hw : w ≤ 64 := of_decide_eq_true hOpLe
    rw [hEnv a w hWf.1 hw, hEnv b w hWf.2 hw]; exact limb64And_sound _ _
  | or w a b =>
    dsimp only [evalLimbModel, evalBitIntModel, evalWordOp, checkWordOpWf,
      checkWordOpLe64, WordOp.outWidth] at hWf hOpLe ⊢
    rw [Bool.and_eq_true] at hWf
    have hw : w ≤ 64 := of_decide_eq_true hOpLe
    rw [hEnv a w hWf.1 hw, hEnv b w hWf.2 hw]; exact limb64Or_sound _ _
  | xor w a b =>
    dsimp only [evalLimbModel, evalBitIntModel, evalWordOp, checkWordOpWf,
      checkWordOpLe64, WordOp.outWidth] at hWf hOpLe ⊢
    rw [Bool.and_eq_true] at hWf
    have hw : w ≤ 64 := of_decide_eq_true hOpLe
    rw [hEnv a w hWf.1 hw, hEnv b w hWf.2 hw]; exact limb64Xor_sound _ _
  | add w a b =>
    dsimp only [evalLimbModel, evalBitIntModel, evalWordOp, checkWordOpWf,
      checkWordOpLe64, WordOp.outWidth] at hWf hOpLe ⊢
    rw [Bool.and_eq_true] at hWf
    have hw : w ≤ 64 := of_decide_eq_true hOpLe
    rw [hEnv a w hWf.1 hw, hEnv b w hWf.2 hw]; exact limb64Add_sound hw _ _
  | sub w a b =>
    dsimp only [evalLimbModel, evalBitIntModel, evalWordOp, checkWordOpWf,
      checkWordOpLe64, WordOp.outWidth] at hWf hOpLe ⊢
    rw [Bool.and_eq_true] at hWf
    have hw : w ≤ 64 := of_decide_eq_true hOpLe
    rw [hEnv a w hWf.1 hw, hEnv b w hWf.2 hw]; exact limb64Sub_sound hw _ _
  | mul w a b =>
    dsimp only [evalLimbModel, evalBitIntModel, evalWordOp, checkWordOpWf,
      checkWordOpLe64, WordOp.outWidth] at hWf hOpLe ⊢
    rw [Bool.and_eq_true] at hWf
    have hw : w ≤ 64 := of_decide_eq_true hOpLe
    rw [hEnv a w hWf.1 hw, hEnv b w hWf.2 hw]; exact limb64Mul_sound hw _ _
  | shl w nw a s =>
    dsimp only [evalLimbModel, evalBitIntModel, evalWordOp, checkWordOpWf,
      checkWordOpLe64] at hWf hOpLe ⊢
    rw [Bool.and_eq_true] at hWf hOpLe
    have hw : w ≤ 64 := of_decide_eq_true hOpLe.1
    have hnw : nw ≤ 64 := of_decide_eq_true hOpLe.2
    rw [hEnv a w hWf.1 hw, hEnv s nw hWf.2 hnw]
    exact limb64Shl_sound hw hnw _ _
  | lshr w nw a s =>
    dsimp only [evalLimbModel, evalBitIntModel, evalWordOp, checkWordOpWf,
      checkWordOpLe64] at hWf hOpLe ⊢
    rw [Bool.and_eq_true] at hWf hOpLe
    have hw : w ≤ 64 := of_decide_eq_true hOpLe.1
    have hnw : nw ≤ 64 := of_decide_eq_true hOpLe.2
    rw [hEnv a w hWf.1 hw, hEnv s nw hWf.2 hnw]
    exact limb64Lshr_sound hw hnw _ _
  | ashr w nw a s =>
    dsimp only [evalLimbModel, evalBitIntModel, evalWordOp, checkWordOpWf,
      checkWordOpLe64] at hWf hOpLe ⊢
    rw [Bool.and_eq_true] at hWf hOpLe
    have hw : w ≤ 64 := of_decide_eq_true hOpLe.1
    have hnw : nw ≤ 64 := of_decide_eq_true hOpLe.2
    rw [hEnv a w hWf.1 hw, hEnv s nw hWf.2 hnw]
    exact limb64Ashr_sound hw hnw _ _
  | eq w a b =>
    dsimp only [evalLimbModel, evalBitIntModel, evalWordOp, checkWordOpWf,
      checkWordOpLe64] at hWf hOpLe ⊢
    rw [Bool.and_eq_true] at hWf
    have hw : w ≤ 64 := of_decide_eq_true hOpLe
    rw [hEnv a w hWf.1 hw, hEnv b w hWf.2 hw]; exact limb64Eq_sound hw _ _
  | ult w a b =>
    dsimp only [evalLimbModel, evalBitIntModel, evalWordOp, checkWordOpWf,
      checkWordOpLe64] at hWf hOpLe ⊢
    rw [Bool.and_eq_true] at hWf
    have hw : w ≤ 64 := of_decide_eq_true hOpLe
    rw [hEnv a w hWf.1 hw, hEnv b w hWf.2 hw]; exact limb64Ult_sound hw _ _
  | slt w a b =>
    dsimp only [evalLimbModel, evalBitIntModel, evalWordOp, checkWordOpWf,
      checkWordOpLe64] at hWf hOpLe ⊢
    rw [Bool.and_eq_true] at hWf
    have hw : w ≤ 64 := of_decide_eq_true hOpLe
    rw [hEnv a w hWf.1 hw, hEnv b w hWf.2 hw]; exact limb64Slt_sound hw _ _
  | extract aw lo len a =>
    dsimp only [evalLimbModel, evalBitIntModel, evalWordOp, checkWordOpWf,
      checkWordOpLe64] at hWf hOpLe ⊢
    rw [Bool.and_eq_true] at hOpLe
    have haw : aw ≤ 64 := of_decide_eq_true hOpLe.1
    have hlen : len ≤ 64 := of_decide_eq_true hOpLe.2
    rw [hEnv a aw hWf haw]; exact limb64Extract_sound lo len haw hlen _
  | concat w1 w2 hi lo =>
    dsimp only [evalLimbModel, evalBitIntModel, evalWordOp, checkWordOpWf,
      checkWordOpLe64] at hWf hOpLe ⊢
    rw [Bool.and_eq_true] at hWf
    have hsum : w1 + w2 ≤ 64 := of_decide_eq_true hOpLe
    rw [hEnv hi w1 hWf.1 (by omega), hEnv lo w2 hWf.2 (by omega)]
    exact limb64Concat_sound hsum _ _
  | zext aw w' a =>
    dsimp only [evalLimbModel, evalBitIntModel, evalWordOp, checkWordOpWf,
      checkWordOpLe64] at hWf hOpLe ⊢
    rw [Bool.and_eq_true] at hOpLe
    have haw : aw ≤ 64 := of_decide_eq_true hOpLe.1
    have hw' : w' ≤ 64 := of_decide_eq_true hOpLe.2
    rw [hEnv a aw hWf haw]; exact limb64Zext_sound w' hw' _
  | sext aw w' a =>
    dsimp only [evalLimbModel, evalBitIntModel, evalWordOp, checkWordOpWf,
      checkWordOpLe64] at hWf hOpLe ⊢
    rw [Bool.and_eq_true] at hOpLe
    have haw : aw ≤ 64 := of_decide_eq_true hOpLe.1
    have hw' : w' ≤ 64 := of_decide_eq_true hOpLe.2
    rw [hEnv a aw hWf haw]; exact limb64Sext_sound w' haw hw' _
  | rep ew n a =>
    dsimp only [evalLimbModel, evalBitIntModel, evalWordOp, checkWordOpWf,
      checkWordOpLe64, WordOp.outWidth] at hWf hOpLe ⊢
    have hprod : ew * n ≤ 64 := of_decide_eq_true hOpLe
    by_cases hn0 : n = 0
    · subst hn0
      dsimp only [limb64Rep]
      symm; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [encode64, hi]
    · have hewLe : ew ≤ 64 := by
        have : ew * 1 ≤ ew * n := Nat.mul_le_mul_left ew (Nat.pos_of_ne_zero hn0)
        omega
      rw [hEnv a ew hWf hewLe]
      exact limb64Rep_sound n hprod _
  | ite w c t f =>
    dsimp only [evalLimbModel, evalBitIntModel, evalWordOp, checkWordOpWf,
      checkWordOpLe64, WordOp.outWidth] at hWf hOpLe ⊢
    simp only [Bool.and_eq_true] at hWf
    have hw : w ≤ 64 := of_decide_eq_true hOpLe
    rw [hEnv c 1 hWf.1.1 (by decide), hEnv t w hWf.1.2 hw, hEnv f w hWf.2 hw]
    exact limb64Ite_sound _ _ _

#assert_std3 topMask64
#assert_std3 bvToLimbs64_limbVal
#assert_std3 decodeHVec64_encodeHVec64
#assert_std3 evalLimbModel_eq_evalBitIntModel

end

end LeanQbe.T.Examples.Quartz.Sim
