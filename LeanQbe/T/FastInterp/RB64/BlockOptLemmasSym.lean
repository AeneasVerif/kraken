/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FastInterp.RB64.Live
public import LeanQbe.T.FastInterp.RB64.BlockOptCheck
public import LeanQbe.T.FastInterp.RB64.ProgPassSim
import LeanQbe.T.OpsLemmas

/-!
# Symbolic Semantics & Algebraic Normalization Proofs (`RB64.BlockOptLemmasSym`)

Concrete denotation (`evalSym`, `evalSymCond`, `replayEvents`) and algebraic soundness proofs for
`LeanQbe.T.FastInterp.RB64.BlockOptCheck`:
* `BEq` soundness (`symVal_eq_of_beq`, `symEvent_eq_of_beq`, `symCond_eq_of_beq`).
* Affine sum, shift distributivity, bitmask, and store-width normalization soundness
  (`evalSym_mkAdd`, `evalSym_mkShlI`, `evalSym_mkAndI`, `memStore_storeValNorm`).
* Branch condition normalization & negation soundness (`evalSymCond_neg`,
  `evalSymCond_mkCondOfNonZero`, including `isSgt8` / `isSge8` / `isSlt8` 8-bit signed bridges).
* Live-slot congruence (`evalSym_congr`, `evalSymCond_congr`, `replayEvents_congr`),
  event append factorization (`replayEvents_append`), and fresh-ID monotonicity.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T.FastInterp

public section

/-! ## 1. Concrete Denotation of `SymVal`, `SymEvent`, and `SymCond` -/

/-- Low-byte truncation mask matching `AVM.memLoad` byte widths. -/
@[expose] def bytesMask : Nat → UInt64
  | 1 => 0xff
  | 2 => 0xffff
  | 4 => 0xffffffff
  | _ => 0xffffffffffffffff

/-- Concrete evaluation of a non-fusable unary `UnOpTag`. -/
@[expose] def evalUnOp (tag : UnOpTag) (a : UInt64) : UInt64 :=
  match tag with
  | .ori imm => a ||| imm
  | .xori imm => a ^^^ imm
  | .sraiw amt => evalSraiw amt a
  | .srli amt => a >>> (amt &&& 63).toUInt64
  | .srai amt => evalSrai64 amt a
  | .rori amt => evalRori64 amt a
  | .neg => 0 - a
  | .not => ~~~ a
  | .sextb => sext8U a
  | .sexth => sext16U a
  | .sextw => sext32U a
  | .clz => clz64 a
  | .ctz => ctz64 a
  | .cpop => popcnt64 a
  | .rev8 => bswap64 a
  | .muli imm => a * imm
  | .mulizw imm => (a * imm) &&& mask32
  | .subi imm => a - imm
  | .subizw imm => (a - imm) &&& mask32
  | .negzw => (0 - a) &&& mask32
  | .clzw sh => clz64 a - sh.toUInt64
  | .ctzw n => evalCtz n a
  | .bswapw sh => bswap64 a >>> sh.toUInt64

/-- Concrete evaluation of a non-fusable binary `BinOpTag`. -/
@[expose] def evalBinOp (tag : BinOpTag) (a b : UInt64) : UInt64 :=
  match tag with
  | .sub => a - b
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .sll => a <<< (b &&& 63)
  | .srl => a >>> (b &&& 63)
  | .sra => evalSra64 a b
  | .mul => a * b
  | .rol => evalRol64 a b
  | .ror => evalRor64 a b
  | .subzw => (a - b) &&& mask32
  | .mulzw => (a * b) &&& mask32
  | .sllzw => (a <<< (b &&& 31)) &&& mask32
  | .srazw => evalSrazw a b
  | .srlzw => a >>> (b &&& 31)
  | .udivz => if b == 0 then 0 else a / b
  | .sdivz w => evalSdiv0 w.shift w.mask a b

/-- Concrete evaluation of an eliminable 32-bit unary `ElimUnTag`. -/
@[expose] def evalElimUn (tag : ElimUnTag) (a : UInt64) : UInt64 :=
  match tag with
  | .addizw imm => (a + imm) &&& mask32
  | .sllizw amt => (a <<< (amt &&& 31).toUInt64) &&& mask32

/-- Concrete evaluation of a trapping `DivKind` (`none` = trap). -/
@[expose] def evalDivKind (k : DivKind) (a b : UInt64) : Option UInt64 :=
  match k with
  | .udiv => if b == 0 then none else some (a / b)
  | .urem => if b == 0 then none else some (a % b)
  | .sdiv w => evalSdiv w.shift w.mask a b
  | .srem w => evalSrem w.shift w.mask a b

mutual
/-- Concrete evaluation of `SymVal` against initial frame `f0`, stack pointer `sp`, and event
result arrays. -/
@[expose] def evalSym (f0 : List UInt64) (sp : UInt64) (loads divs pures : Array UInt64) :
    SymVal → UInt64
  | .slot s => AVM.frameGet f0 s
  | .imm v => v
  | .sp => sp
  | .loadRes id bytes => loads.getD id 0 &&& bytesMask bytes
  | .divRes id => divs.getD id 0
  | .pureRes id bytes => pures.getD id 0 &&& bytesMask bytes
  | .add ts off => evalTerms f0 sp loads divs pures ts + off
  | .shlI a amt => evalSym f0 sp loads divs pures a <<< (amt &&& 63).toUInt64
  | .andI a imm => evalSym f0 sp loads divs pures a &&& imm
  | .cmp o w a b =>
    evalCmp o w.shift (evalSym f0 sp loads divs pures a) (evalSym f0 sp loads divs pures b)
  | .elim1 tag a => evalElimUn tag (evalSym f0 sp loads divs pures a)
  | .elim2 a b =>
    (evalSym f0 sp loads divs pures a + evalSym f0 sp loads divs pures b) &&& mask32

/-- Concrete weighted sum of `List (SymVal × UInt64)`. -/
@[expose] def evalTerms (f0 : List UInt64) (sp : UInt64) (loads divs pures : Array UInt64) :
    List (SymVal × UInt64) → UInt64
  | [] => 0
  | (e, c) :: rest => c * evalSym f0 sp loads divs pures e + evalTerms f0 sp loads divs pures rest
end

/-- Concrete evaluation of a canonical `SymCond`. -/
@[expose] def evalSymCond (f0 : List UInt64) (sp : UInt64) (loads divs pures : Array UInt64) :
    SymCond → Bool
  | .eq a b => evalSym f0 sp loads divs pures a == evalSym f0 sp loads divs pures b
  | .ne a b => evalSym f0 sp loads divs pures a != evalSym f0 sp loads divs pures b
  | .ult a b => evalSym f0 sp loads divs pures a < evalSym f0 sp loads divs pures b
  | .uge a b => evalSym f0 sp loads divs pures a ≥ evalSym f0 sp loads divs pures b
  | .sgt8 a => isSgt8 (evalSym f0 sp loads divs pures a)
  | .sle8 a => !(isSgt8 (evalSym f0 sp loads divs pures a))
  | .sge8 a => isSge8 (evalSym f0 sp loads divs pures a)
  | .slt8 a => isSlt8 (evalSym f0 sp loads divs pures a)
  | .cmp o w a b =>
    evalCmpBool o w.shift (evalSym f0 sp loads divs pures a) (evalSym f0 sp loads divs pures b)
  | .ncmp o w a b =>
    !(evalCmpBool o w.shift (evalSym f0 sp loads divs pures a) (evalSym f0 sp loads divs pures b))

/-- Replay one `SymEvent` against `(m, loads, divs, pures)`, returning `none` iff it traps. -/
@[expose] def replayOneEvent (f0 : List UInt64) (sp roBase : UInt64) (m : Mem 64)
    (loads divs pures : Array UInt64) (ev : SymEvent) :
    Option (Mem 64 × Array UInt64 × Array UInt64 × Array UInt64) :=
  let evV := evalSym f0 sp loads divs pures
  match ev with
  | .load bytes addrE =>
    match AVM.memLoad m bytes false (evV addrE) (bytesMask bytes) with
    | none => none
    | some v => some (m, loads.push v, divs, pures)
  | .store bytes addrE valE =>
    match AVM.memStore m bytes (evV addrE) (evV valE) with
    | none => none
    | some m1 => some (m1, loads, divs, pures)
  | .div kind aE bE =>
    match evalDivKind kind (evV aE) (evV bE) with
    | none => none
    | some v => some (m, loads, divs.push v, pures)
  | .pure1 tag aE =>
    some (m, loads, divs, pures.push (evalUnOp tag (evV aE)))
  | .pure2 tag aE bE =>
    some (m, loads, divs, pures.push (evalBinOp tag (evV aE) (evV bE)))
  | .select cE aE bE =>
    let r := if evV cE != 0 then evV aE else evV bE
    some (m, loads, divs, pures.push r)
  | .umulw aE bE =>
    let (r0, r1) := umul64 (evV aE) (evV bE)
    some (m, loads, divs, (pures.push r0).push r1)
  | .addc aE bE cE =>
    let (r0, r1) := evalAddc 64 mask64 (evV aE) (evV bE) (evV cE)
    some (m, loads, divs, (pures.push r0).push r1)
  | .subb aE bE cE =>
    let (r0, r1) := evalSubb mask64 (evV aE) (evV bE) (evV cE)
    some (m, loads, divs, (pures.push r0).push r1)
  | .roAddr off =>
    some (m, loads, divs, pures.push (roBase + off.toUInt64))

/-- Replay an ordered list of `SymEvent`s from `(m, loads, divs, pures)`. -/
@[expose] def replayEvents (f0 : List UInt64) (sp roBase : UInt64) (m : Mem 64)
    (loads divs pures : Array UInt64) :
    List SymEvent → Option (Mem 64 × Array UInt64 × Array UInt64 × Array UInt64)
  | [] => some (m, loads, divs, pures)
  | ev :: rest =>
    match replayOneEvent f0 sp roBase m loads divs pures ev with
    | none => none
    | some (m1, l1, d1, p1) => replayEvents f0 sp roBase m1 l1 d1 p1 rest

end

/-! ## 2. `BEq` Soundness for `SymVal`, `SymEvent`, and `SymCond` -/

private theorem bf_elim {P : Prop} (h : false = true) : P := Bool.noConfusion h

private theorem u64_eq_of_beq {a b : UInt64} (h : (a == b) = true) : a = b :=
  beq_iff_eq.mp h

private theorem u8_eq_of_beq {a b : UInt8} (h : (a == b) = true) : a = b :=
  beq_iff_eq.mp h

private theorem nat_eq_of_beq {a b : Nat} (h : (a == b) = true) : a = b :=
  beq_iff_eq.mp h

private theorem and2_elim {a b : Bool} {P : Prop} (h : (a && b) = true)
    (k : a = true → b = true → P) : P := by
  cases a with
  | false => exact bf_elim h
  | true => exact k rfl h

private theorem and3_elim {a b c : Bool} {P : Prop} (h : (a && b && c) = true)
    (k : a = true → b = true → c = true → P) : P := by
  cases a with
  | false => exact bf_elim h
  | true =>
    cases b with
    | false => exact bf_elim h
    | true => exact k rfl rfl h

private theorem and4_elim {a b c d : Bool} {P : Prop} (h : (a && b && c && d) = true)
    (k : a = true → b = true → c = true → d = true → P) : P := by
  cases a with
  | false => exact bf_elim h
  | true =>
    cases b with
    | false => exact bf_elim h
    | true =>
      cases c with
      | false => exact bf_elim h
      | true => exact k rfl rfl rfl h

private theorem congr2 {α β γ : Type} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ := by
  subst ha; subst hb; rfl

private theorem congr3 {α β γ δ : Type} (f : α → β → γ → δ)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) : f a₁ b₁ c₁ = f a₂ b₂ c₂ := by
  subst ha; subst hb; subst hc; rfl

private theorem congr4 {α β γ δ ε : Type} (f : α → β → γ → δ → ε)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ} {d₁ d₂ : δ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
    f a₁ b₁ c₁ d₁ = f a₂ b₂ c₂ d₂ := by
  subst ha; subst hb; subst hc; subst hd; rfl

private theorem unOpTag_eq_of_beq {a b : UnOpTag} (h : (a == b) = true) : a = b := by
  revert h
  induction a using UnOpTag.casesOn <;> induction b using UnOpTag.casesOn <;> intro h <;>
    first
    | exact bf_elim h
    | rfl
    | exact congrArg _ (u64_eq_of_beq h)
    | exact congrArg _ (u8_eq_of_beq h)

private theorem binOpTag_eq_of_beq {a b : BinOpTag} (h : (a == b) = true) : a = b := by
  revert h
  induction a using BinOpTag.casesOn <;> induction b using BinOpTag.casesOn <;> intro h <;>
    first
    | exact bf_elim h
    | rfl
    | exact congrArg _ (beq_iff_eq.mp h)

public theorem symVal_eq_of_beq : ∀ {a b : SymVal}, (a == b) = true → a = b := by
  intro a
  induction a using SymVal.rec
      (motive_2 := fun xs => ∀ ys, SymVal.beqTerms xs ys = true → xs = ys)
      (motive_3 := fun p => ∀ q, SymVal.beq p.1 q.1 = true → p.2 = q.2 → p = q) with
  | slot _ =>
    intro b h; revert h; induction b using SymVal.casesOn <;> intro h <;>
      first | exact bf_elim h | exact congrArg _ (beq_iff_eq.mp h)
  | imm _ =>
    intro b h; revert h; induction b using SymVal.casesOn <;> intro h <;>
      first | exact bf_elim h | exact congrArg _ (u64_eq_of_beq h)
  | sp =>
    intro b h; revert h; induction b using SymVal.casesOn <;> intro h <;>
      first | exact bf_elim h | rfl
  | loadRes _ _ =>
    intro b h; revert h; induction b using SymVal.casesOn <;> intro h <;>
      first
      | exact bf_elim h
      | exact and2_elim h fun h1 h2 => congr2 _ (nat_eq_of_beq h1) (nat_eq_of_beq h2)
  | divRes _ =>
    intro b h; revert h; induction b using SymVal.casesOn <;> intro h <;>
      first | exact bf_elim h | exact congrArg _ (nat_eq_of_beq h)
  | pureRes _ _ =>
    intro b h; revert h; induction b using SymVal.casesOn <;> intro h <;>
      first
      | exact bf_elim h
      | exact and2_elim h fun h1 h2 => congr2 _ (nat_eq_of_beq h1) (nat_eq_of_beq h2)
  | add _ _ ihts =>
    intro b h; revert h; induction b using SymVal.casesOn <;> intro h <;>
      first
      | exact bf_elim h
      | exact and2_elim h fun h1 h2 => congr2 _ (ihts _ h1) (u64_eq_of_beq h2)
  | shlI _ _ iha =>
    intro b h; revert h; induction b using SymVal.casesOn <;> intro h <;>
      first
      | exact bf_elim h
      | exact and2_elim h fun h1 h2 => congr2 _ (iha h1) (u8_eq_of_beq h2)
  | andI _ _ iha =>
    intro b h; revert h; induction b using SymVal.casesOn <;> intro h <;>
      first
      | exact bf_elim h
      | exact and2_elim h fun h1 h2 => congr2 _ (iha h1) (u64_eq_of_beq h2)
  | cmp _ _ _ _ iha ihb =>
    intro y h; revert h; induction y using SymVal.casesOn <;> intro h <;>
      first
      | exact bf_elim h
      | exact and4_elim h fun h1 h2 h3 h4 =>
          congr4 _ (u8_eq_of_beq h1) (beq_iff_eq.mp h2) (iha h3) (ihb h4)
  | elim1 _ _ iha =>
    intro b h; revert h; induction b using SymVal.casesOn <;> intro h <;>
      first
      | exact bf_elim h
      | exact and2_elim h fun h1 h2 => congr2 _ (beq_iff_eq.mp h1) (iha h2)
  | elim2 _ _ iha ihb =>
    intro y h; revert h; induction y using SymVal.casesOn <;> intro h <;>
      first
      | exact bf_elim h
      | exact and2_elim h fun h1 h2 => congr2 _ (iha h1) (ihb h2)
  | nil =>
    rename_i ys h; cases ys with | nil => rfl | cons _ _ => exact bf_elim h
  | cons p ps ihp ihps =>
    rename_i ys h; cases ys with
    | nil => exact bf_elim h
    | cons q qs =>
      rcases p with ⟨x, c⟩; rcases q with ⟨y, d⟩
      exact and3_elim h fun h1 h2 h3 =>
        congr2 _ (ihp (y, d) h1 (u64_eq_of_beq h2)) (ihps qs h3)
  | mk x c ihx =>
    rename_i q h1 h2; rcases q with ⟨y, d⟩
    exact congr2 Prod.mk (ihx h1) h2

public theorem symEvent_eq_of_beq {a b : SymEvent} (h : (a == b) = true) : a = b := by
  revert h
  induction a using SymEvent.casesOn <;> induction b using SymEvent.casesOn <;> intro h <;>
    first
    | exact bf_elim h
    | exact congrArg _ (beq_iff_eq.mp h)
    | exact and2_elim h (fun h1 h2 => by
        first
        | exact congr2 _ (nat_eq_of_beq h1) (symVal_eq_of_beq h2)
        | exact congr2 _ (unOpTag_eq_of_beq h1) (symVal_eq_of_beq h2)
        | exact congr2 _ (symVal_eq_of_beq h1) (symVal_eq_of_beq h2))
    | exact and3_elim h (fun h1 h2 h3 => by
        first
        | exact congr3 _ (nat_eq_of_beq h1) (symVal_eq_of_beq h2) (symVal_eq_of_beq h3)
        | exact congr3 _ (beq_iff_eq.mp h1) (symVal_eq_of_beq h2) (symVal_eq_of_beq h3)
        | exact congr3 _ (binOpTag_eq_of_beq h1) (symVal_eq_of_beq h2) (symVal_eq_of_beq h3)
        | exact congr3 _ (symVal_eq_of_beq h1) (symVal_eq_of_beq h2) (symVal_eq_of_beq h3))

public theorem symCond_eq_of_beq {a b : SymCond} (h : (a == b) = true) : a = b := by
  revert h
  induction a using SymCond.casesOn <;> induction b using SymCond.casesOn <;> intro h <;>
    first
    | exact bf_elim h
    | exact congrArg _ (symVal_eq_of_beq h)
    | exact and2_elim h fun h1 h2 => congr2 _ (symVal_eq_of_beq h1) (symVal_eq_of_beq h2)
    | exact and4_elim h fun h1 h2 h3 h4 =>
        congr4 _ (u8_eq_of_beq h1) (beq_iff_eq.mp h2) (symVal_eq_of_beq h3) (symVal_eq_of_beq h4)

/-! ## 3. Algebraic Normalization Soundness (`mkAdd`, `mkShlI`, `mkAndI`, `storeValNorm`) -/

private theorem u64_add_mul_distrib (c d x : UInt64) : (c + d) * x = c * x + d * x := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_mul, UInt64.toBitVec_add, UInt64.toBitVec_add,
      UInt64.toBitVec_mul, UInt64.toBitVec_mul, BitVec.add_mul]

private theorem u64_shl_add_distrib (x y s : UInt64) : (x + y) <<< s = (x <<< s) + (y <<< s) := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_add, UInt64.toBitVec_add,
      UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftLeft]
  change (x.toBitVec + y.toBitVec) <<< (s.toBitVec % 64).toNat =
    (x.toBitVec <<< (s.toBitVec % 64).toNat) + (y.toBitVec <<< (s.toBitVec % 64).toNat)
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow,
      BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_mul]

private theorem u64_shl_zero (x : UInt64) : x <<< (0 : UInt64) = x := by
  apply UInt64.eq_of_toBitVec_eq; simp

private theorem u64_zero_shl (s : UInt64) : (0 : UInt64) <<< s = 0 := by
  apply UInt64.eq_of_toBitVec_eq; simp

public theorem sym_u64_and_mask64 (x : UInt64) : x &&& (0xffffffffffffffff : UInt64) = x := by
  apply UInt64.eq_of_toBitVec_eq
  have : (0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64 := by decide
  rw [UInt64.toBitVec_and, this, BitVec.and_allOnes]

public theorem u64_and_assoc (x a b : UInt64) : (x &&& a) &&& b = x &&& (a &&& b) := by
  apply UInt64.eq_of_toBitVec_eq
  simp [BitVec.and_assoc]

private theorem u64_and_comm (a b : UInt64) : a &&& b = b &&& a := by
  apply UInt64.eq_of_toBitVec_eq
  simp [BitVec.and_comm]

public theorem evalTerms_mergeTerms (f0 : List UInt64) (sp : UInt64) (l d p : Array UInt64) :
    ∀ (xs ys : List (SymVal × UInt64)),
      evalTerms f0 sp l d p (mergeTerms xs ys) =
        evalTerms f0 sp l d p xs + evalTerms f0 sp l d p ys
  | [], ys => by rw [mergeTerms.eq_1]; dsimp only [evalTerms]; exact (UInt64.zero_add _).symm
  | x :: xs, [] => by
    rw [mergeTerms.eq_2]; dsimp only [evalTerms]; exact (UInt64.add_zero _).symm
    exact fun h => by cases h
  | (x, cx) :: xs, (y, cy) :: ys => by
    rw [mergeTerms.eq_3]
    by_cases hxy : (x == y) = true
    · have heq : x = y := symVal_eq_of_beq hxy
      subst heq
      rw [ite_eq_left_of_eq_true _ _ (eq_true hxy)]
      by_cases hc : (cx + cy == 0) = true
      · have hc0 : cx + cy = 0 := beq_iff_eq.mp hc
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc), evalTerms_mergeTerms f0 sp l d p xs ys]
        have hd : cx * evalSym f0 sp l d p x + cy * evalSym f0 sp l d p x = 0 := by
          rw [← u64_add_mul_distrib, hc0, UInt64.zero_mul]
        calc evalTerms f0 sp l d p xs + evalTerms f0 sp l d p ys
            = 0 + (evalTerms f0 sp l d p xs + evalTerms f0 sp l d p ys) := (UInt64.zero_add _).symm
          _ = (cx * evalSym f0 sp l d p x + cy * evalSym f0 sp l d p x) +
                (evalTerms f0 sp l d p xs + evalTerms f0 sp l d p ys) := by rw [hd]
          _ = (cx * evalSym f0 sp l d p x + evalTerms f0 sp l d p xs) +
                (cy * evalSym f0 sp l d p x + evalTerms f0 sp l d p ys) := by
              rw [UInt64.add_assoc, UInt64.add_assoc]
              congr 1
              rw [← UInt64.add_assoc (cy * _),
                  UInt64.add_comm (cy * _) (evalTerms f0 sp l d p xs), UInt64.add_assoc]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        dsimp only [evalTerms]
        rw [evalTerms_mergeTerms f0 sp l d p xs ys, u64_add_mul_distrib,
            UInt64.add_assoc, UInt64.add_assoc]
        congr 1
        rw [← UInt64.add_assoc (cy * _),
            UInt64.add_comm (cy * _) (evalTerms f0 sp l d p xs), UInt64.add_assoc]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hxy)]
      by_cases hle : SymVal.leVal x y = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
        dsimp only [evalTerms]
        rw [evalTerms_mergeTerms f0 sp l d p xs ((y, cy) :: ys), evalTerms, UInt64.add_assoc]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hle)]
        dsimp only [evalTerms]
        rw [evalTerms_mergeTerms f0 sp l d p ((x, cx) :: xs) ys, evalTerms,
            ← UInt64.add_assoc (cy * _),
            UInt64.add_comm (cy * _) (cx * evalSym f0 sp l d p x + evalTerms f0 sp l d p xs),
            UInt64.add_assoc]

private theorem evalSym_splitAdd (f0 : List UInt64) (sp : UInt64) (l d p : Array UInt64)
    (e : SymVal) :
    let (ts, off) := splitAdd e
    evalTerms f0 sp l d p ts + off = evalSym f0 sp l d p e := by
  cases e with
  | imm c => dsimp only [splitAdd, evalTerms, evalSym]; exact UInt64.zero_add c
  | add _ _ => rfl
  | _ =>
    dsimp only [splitAdd, evalTerms, evalSym]
    rw [UInt64.one_mul, UInt64.add_zero, UInt64.add_zero]

public theorem evalSym_mkAdd (f0 : List UInt64) (sp : UInt64) (l d p : Array UInt64)
    (e1 e2 : SymVal) :
    evalSym f0 sp l d p (mkAdd e1 e2) = evalSym f0 sp l d p e1 + evalSym f0 sp l d p e2 := by
  have h1 := evalSym_splitAdd f0 sp l d p e1
  have h2 := evalSym_splitAdd f0 sp l d p e2
  unfold mkAdd
  generalize hs1 : splitAdd e1 = p1 at h1 ⊢
  generalize hs2 : splitAdd e2 = p2 at h2 ⊢
  rcases p1 with ⟨ts1, o1⟩; rcases p2 with ⟨ts2, o2⟩
  dsimp only at h1 h2 ⊢
  have hsum : evalTerms f0 sp l d p (mergeTerms ts1 ts2) + (o1 + o2) =
      evalSym f0 sp l d p e1 + evalSym f0 sp l d p e2 := by
    rw [evalTerms_mergeTerms, ← h1, ← h2]
    simp only [UInt64.add_assoc]
    congr 1
    rw [← UInt64.add_assoc (evalTerms f0 sp l d p ts2),
        UInt64.add_comm (evalTerms f0 sp l d p ts2) o1, UInt64.add_assoc]
  cases hm : mergeTerms ts1 ts2 with
  | nil =>
    rw [hm] at hsum; dsimp only [evalSym, evalTerms] at hsum ⊢
    rw [UInt64.zero_add] at hsum; exact hsum
  | cons tc rest =>
    cases rest with
    | nil =>
      rcases tc with ⟨t, c⟩
      rw [hm] at hsum
      by_cases h10 : (c == 1 && o1 + o2 == 0) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at h10
        simp only [h10.1, h10.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        dsimp only [evalTerms] at hsum
        rw [h10.1, h10.2, UInt64.one_mul, UInt64.add_zero, UInt64.add_zero] at hsum
        exact hsum
      · simp only [h10, Bool.false_eq_true, ↓reduceIte]
        exact hsum
    | cons _ _ =>
      rw [hm] at hsum; exact hsum

public theorem evalSym_mkShlI (f0 : List UInt64) (sp : UInt64) (l d p : Array UInt64) (e : SymVal)
    (amt : UInt8) :
    evalSym f0 sp l d p (mkShlI e amt) = evalSym f0 sp l d p e <<< (amt &&& 63).toUInt64 := by
  unfold mkShlI
  dsimp only
  have ha_and : (amt &&& 63) &&& 63 = amt &&& 63 := by
    apply UInt8.eq_of_toBitVec_eq; simp [BitVec.and_assoc]
  by_cases ha0 : (amt &&& 63 == 0) = true
  · have h0 : amt &&& 63 = 0 := beq_iff_eq.mp ha0
    simp only [h0, beq_self_eq_true, ↓reduceIte]
    exact (u64_shl_zero _).symm
  · simp only [ha0, Bool.false_eq_true, ↓reduceIte]
    cases e with
    | imm c => rfl
    | add ts off =>
      have hbase : evalSym f0 sp l d p (match ts with
          | [] => SymVal.imm 0
          | [(t, c)] => if c == 1 then SymVal.shlI t (amt &&& 63)
              else SymVal.shlI (SymVal.add [(t, c)] 0) (amt &&& 63)
          | _ => SymVal.shlI (SymVal.add ts 0) (amt &&& 63)) =
          evalTerms f0 sp l d p ts <<< (amt &&& 63).toUInt64 := by
        cases ts with
        | nil => dsimp only [evalSym, evalTerms]; exact (u64_zero_shl _).symm
        | cons tc rest =>
          cases rest with
          | nil =>
            rcases tc with ⟨t, c⟩
            by_cases hc1 : (c == 1) = true
            · have h1 : c = 1 := beq_iff_eq.mp hc1
              simp only [h1, beq_self_eq_true, ↓reduceIte]
              dsimp only [evalSym, evalTerms]
              rw [ha_and, UInt64.one_mul, UInt64.add_zero]
            · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
              dsimp only [evalSym, evalTerms]
              rw [ha_and, UInt64.add_zero, UInt64.add_zero]
          | cons _ _ =>
            dsimp only [evalSym]; rw [ha_and, UInt64.add_zero]
      by_cases hoff : (off == 0) = true
      · have ho0 : off = 0 := beq_iff_eq.mp hoff
        simp only [ho0, beq_self_eq_true, ↓reduceIte]
        dsimp only [evalSym]; rw [UInt64.add_zero]
        exact hbase
      · simp only [hoff, Bool.false_eq_true, ↓reduceIte, evalSym_mkAdd]
        dsimp only [evalSym]; rw [u64_shl_add_distrib]
        exact congrArg (· + off <<< (amt &&& 63).toUInt64) hbase
    | _ => dsimp only [evalSym]; rw [ha_and]

private theorem bytesMask_and_cond (v imm : UInt64) (bytes : Nat) :
    (match bytes with
     | 1 => if (imm &&& 0xff) == 0xff then v &&& bytesMask 1 else (v &&& bytesMask 1) &&& imm
     | 2 => if (imm &&& 0xffff) == 0xffff then v &&& bytesMask 2 else (v &&& bytesMask 2) &&& imm
     | 4 =>
       if (imm &&& 0xffffffff) == 0xffffffff then v &&& bytesMask 4
       else (v &&& bytesMask 4) &&& imm
     | b => (v &&& bytesMask b) &&& imm) =
    (v &&& bytesMask bytes) &&& imm := by
  cases bytes with
  | zero => rfl
  | succ b1 =>
    cases b1 with
    | zero =>
      by_cases h1 : (imm &&& 0xff == 0xff) = true
      · have h1' : imm &&& 0xff = 0xff := beq_iff_eq.mp h1
        simp only [h1, ↓reduceIte]
        rw [show bytesMask 1 = 0xff from rfl, u64_and_assoc, u64_and_comm 0xff imm, h1']
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    | succ b2 =>
      cases b2 with
      | zero =>
        by_cases h2 : (imm &&& 0xffff == 0xffff) = true
        · have h2' : imm &&& 0xffff = 0xffff := beq_iff_eq.mp h2
          simp only [h2, ↓reduceIte]
          rw [show bytesMask 2 = 0xffff from rfl, u64_and_assoc, u64_and_comm 0xffff imm, h2']
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      | succ b3 =>
        cases b3 with
        | zero => rfl
        | succ b4 =>
          cases b4 with
          | zero =>
            by_cases h4 : (imm &&& 0xffffffff == 0xffffffff) = true
            · have h4' : imm &&& 0xffffffff = 0xffffffff := beq_iff_eq.mp h4
              simp only [h4, ↓reduceIte]
              rw [show bytesMask 4 = 0xffffffff from rfl, u64_and_assoc,
                u64_and_comm 0xffffffff imm, h4']
            · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          | succ _ => rfl

public theorem evalSym_mkAndI (f0 : List UInt64) (sp : UInt64) (l d p : Array UInt64) (e : SymVal)
    (imm : UInt64) :
    evalSym f0 sp l d p (mkAndI e imm) = evalSym f0 sp l d p e &&& imm := by
  unfold mkAndI
  by_cases hfull : (imm == 0xffffffffffffffff) = true
  · have hf : imm = 0xffffffffffffffff := beq_iff_eq.mp hfull
    simp only [hf, beq_self_eq_true, ↓reduceIte]
    exact (sym_u64_and_mask64 _).symm
  · simp only [hfull, Bool.false_eq_true, ↓reduceIte]
    cases e with
    | imm c => rfl
    | andI e0 m0 =>
      by_cases hm : (m0 &&& imm == 0xffffffffffffffff) = true
      · have hmf : m0 &&& imm = 0xffffffffffffffff := beq_iff_eq.mp hm
        simp only [hmf, beq_self_eq_true, ↓reduceIte]
        dsimp only [evalSym]; rw [u64_and_assoc, hmf]
        exact (sym_u64_and_mask64 _).symm
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        dsimp only [evalSym]; rw [u64_and_assoc]
    | loadRes id bytes =>
      cases bytes with
      | zero => rfl
      | succ b1 =>
        cases b1 with
        | zero =>
          by_cases h1 : (imm &&& 0xff == 0xff) = true
          · have hb := bytesMask_and_cond (l.getD id 0) imm 1
            simp only [h1, ↓reduceIte] at hb ⊢; exact hb
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]; rfl
        | succ b2 =>
          cases b2 with
          | zero =>
            by_cases h2 : (imm &&& 0xffff == 0xffff) = true
            · have hb := bytesMask_and_cond (l.getD id 0) imm 2
              simp only [h2, ↓reduceIte] at hb ⊢; exact hb
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rfl
          | succ b3 =>
            cases b3 with
            | zero => rfl
            | succ b4 =>
              cases b4 with
              | zero =>
                by_cases h4 : (imm &&& 0xffffffff == 0xffffffff) = true
                · have hb := bytesMask_and_cond (l.getD id 0) imm 4
                  simp only [h4, ↓reduceIte] at hb ⊢; exact hb
                · simp only [h4, Bool.false_eq_true, ↓reduceIte]; rfl
              | succ _ => rfl
    | pureRes id bytes =>
      cases bytes with
      | zero => rfl
      | succ b1 =>
        cases b1 with
        | zero =>
          by_cases h1 : (imm &&& 0xff == 0xff) = true
          · have hb := bytesMask_and_cond (p.getD id 0) imm 1
            simp only [h1, ↓reduceIte] at hb ⊢; exact hb
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]; rfl
        | succ b2 =>
          cases b2 with
          | zero =>
            by_cases h2 : (imm &&& 0xffff == 0xffff) = true
            · have hb := bytesMask_and_cond (p.getD id 0) imm 2
              simp only [h2, ↓reduceIte] at hb ⊢; exact hb
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rfl
          | succ b3 =>
            cases b3 with
            | zero => rfl
            | succ b4 =>
              cases b4 with
              | zero =>
                by_cases h4 : (imm &&& 0xffffffff == 0xffffffff) = true
                · have hb := bytesMask_and_cond (p.getD id 0) imm 4
                  simp only [h4, ↓reduceIte] at hb ⊢; exact hb
                · simp only [h4, Bool.false_eq_true, ↓reduceIte]; rfl
              | succ _ => rfl
    | cmp o w a b =>
      by_cases h1 : (imm &&& 1 == 1) = true
      · have h1' : imm &&& 1 = 1 := beq_iff_eq.mp h1
        simp only [h1, ↓reduceIte]
        dsimp only [evalSym, evalCmp]
        cases evalCmpBool o w.shift (evalSym f0 sp l d p a) (evalSym f0 sp l d p b)
        · apply UInt64.eq_of_toBitVec_eq; simp
        · simp only [↓reduceIte]; rw [u64_and_comm 1 imm, h1']
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        dsimp only [evalSym, evalCmp]
        cases evalCmpBool o w.shift (evalSym f0 sp l d p a) (evalSym f0 sp l d p b)
        · apply UInt64.eq_of_toBitVec_eq; simp
        · simp only [↓reduceIte]; rw [u64_and_comm 1 imm]
          have hlt2 : (imm &&& 1).toNat < 2 := by
            rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod]
            exact Nat.mod_lt _ (by decide)
          have hne1 : (imm &&& 1).toNat ≠ 1 := fun he =>
            h1 (beq_iff_eq.mpr (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq he)))
          have h0 : (imm &&& 1).toNat = 0 := by omega
          exact (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h0))).symm
    | elim1 tag a =>
      by_cases h4 : (imm &&& 0xffffffff == 0xffffffff) = true
      · have h4' : imm &&& 0xffffffff = 0xffffffff := beq_iff_eq.mp h4
        simp only [h4, ↓reduceIte]
        cases tag <;> dsimp only [evalSym, evalElimUn, mask32] <;>
          rw [u64_and_assoc, u64_and_comm 0xffffffff imm, h4']
      · simp only [h4, Bool.false_eq_true, ↓reduceIte]; rfl
    | elim2 a b =>
      by_cases h4 : (imm &&& 0xffffffff == 0xffffffff) = true
      · have h4' : imm &&& 0xffffffff = 0xffffffff := beq_iff_eq.mp h4
        simp only [h4, ↓reduceIte]
        dsimp only [evalSym, mask32]
        rw [u64_and_assoc, u64_and_comm 0xffffffff imm, h4']
      · simp only [h4, Bool.false_eq_true, ↓reduceIte]; rfl
    | _ => rfl

public theorem evalSym_mkAddizw (f0 : List UInt64) (sp : UInt64) (l d p : Array UInt64)
    (e : SymVal) (imm : UInt64) :
    evalSym f0 sp l d p (mkAddizw e imm) = (evalSym f0 sp l d p e + imm) &&& mask32 := by
  dsimp only [mkAddizw, evalSym, evalElimUn, mask32]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_add, BitVec.toNat_and, BitVec.toNat_add,
    UInt64.toNat_toBitVec, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  have h64 : 2 ^ 32 ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
  rw [Nat.mod_mod_of_dvd _ h64, Nat.mod_mod_of_dvd _ h64, Nat.add_mod_mod]

private theorem u64_toNat_inj {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u64_add1_toNat {imm : UInt64} (hne : (imm == 0xffffffffffffffff) = false) :
    (imm + 1).toNat = imm.toNat + 1 := by
  have hlt : imm.toNat < 2 ^ 64 := imm.toBitVec.isLt
  have hmax : imm.toNat ≠ 2 ^ 64 - 1 := fun hm =>
    Bool.noConfusion (hne.symm.trans (beq_iff_eq.mpr
      (u64_toNat_inj (hm.trans (by decide : 2 ^ 64 - 1 = (0xffffffffffffffff : UInt64).toNat)))))
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

public theorem evalSym_mkCmpI (f0 : List UInt64) (sp : UInt64) (l d p : Array UInt64)
    (o : CmpCode) (w : Width) (a : SymVal) (imm : UInt64) :
    evalSym f0 sp l d p (mkCmpI o w a imm) =
      evalCmp o w.shift (evalSym f0 sp l d p a) imm := by
  let va := evalSym f0 sp l d p a
  have hva_lt : va.toNat < 2 ^ 64 := va.toBitVec.isLt
  have hmax_n : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := by decide
  unfold mkCmpI
  by_cases hw : (w == .w64) = true
  · have hwEq : w = .w64 := beq_iff_eq.mp hw
    subst hwEq
    simp only [beq_self_eq_true, ↓reduceIte]
    by_cases h0m : (o == 0 && imm == 0xffffffffffffffff) = true
    · simp only [h0m, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at h0m
      rcases h0m with ⟨rfl, rfl⟩
      dsimp only [evalSym, evalCmp, evalCmpBool, Width.shift]
      change (if decide ((0xffffffffffffffff : UInt64).toNat ≤ va.toNat) then (1 : UInt64) else 0) =
        if va == 0xffffffffffffffff then 1 else 0
      by_cases he : va = 0xffffffffffffffff
      · rw [he]; rfl
      · have hneN : va.toNat ≠ 2 ^ 64 - 1 := fun hn => he (u64_toNat_inj (hn.trans hmax_n.symm))
        rw [beq_eq_false_iff_ne.mpr he, decide_eq_false (by omega)]
    · simp only [h0m, Bool.false_eq_true, ↓reduceIte]
      by_cases h1m : (o == 1 && imm == 0xffffffffffffffff) = true
      · simp only [h1m, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at h1m
        rcases h1m with ⟨rfl, rfl⟩
        dsimp only [evalSym, evalCmp, evalCmpBool, Width.shift, bne]
        change (if decide (va.toNat < (0xffffffffffffffff : UInt64).toNat) then (1 : UInt64)
            else 0) =
          if !(va == 0xffffffffffffffff) then 1 else 0
        by_cases he : va = 0xffffffffffffffff
        · rw [he]; rfl
        · have hneN : va.toNat ≠ 2 ^ 64 - 1 := fun hn => he (u64_toNat_inj (hn.trans hmax_n.symm))
          rw [beq_eq_false_iff_ne.mpr he, decide_eq_true (by omega)]; rfl
      · simp only [h1m, Bool.false_eq_true, ↓reduceIte]
        by_cases ho3 : (o == 3) = true
        · have ho3' : o = 3 := beq_iff_eq.mp ho3
          subst ho3'; simp only [beq_self_eq_true, ↓reduceIte]
          by_cases hm : (imm == 0xffffffffffffffff) = true
          · have hm' : imm = 0xffffffffffffffff := beq_iff_eq.mp hm
            subst hm'; simp only [beq_self_eq_true, ↓reduceIte, evalSym, evalCmp, evalCmpBool]
            change 1 = if decide (va.toNat ≤ (0xffffffffffffffff : UInt64).toNat) then 1 else 0
            rw [decide_eq_true (by omega)]; rfl
          · simp only [hm, Bool.false_eq_true, ↓reduceIte]
            by_cases hz : (imm == 0) = true
            · have hz' : imm = 0 := beq_iff_eq.mp hz
              subst hz'; simp only [beq_self_eq_true, ↓reduceIte, evalSym, evalCmp, evalCmpBool]
              change (if va == 0 then (1 : UInt64) else 0) =
                if decide (va.toNat ≤ 0) then 1 else 0
              by_cases he0 : va = 0
              · rw [he0]; rfl
              · have hne0 : va.toNat ≠ 0 := fun h0 => he0 (u64_toNat_inj h0)
                rw [beq_eq_false_iff_ne.mpr he0, decide_eq_false (by omega)]
            · simp only [hz, Bool.false_eq_true, ↓reduceIte, evalSym, evalCmp, evalCmpBool]
              have ha1 := u64_add1_toNat (Bool.eq_false_iff.mpr hm)
              change (if decide (va.toNat < (imm + 1).toNat) then (1 : UInt64) else 0) =
                if decide (va.toNat ≤ imm.toNat) then 1 else 0
              by_cases hle : va.toNat ≤ imm.toNat
              · rw [decide_eq_true hle, decide_eq_true (by omega)]
              · rw [decide_eq_false hle, decide_eq_false (by omega)]
        · simp only [ho3, Bool.false_eq_true, ↓reduceIte]
          by_cases ho4 : (o == 4) = true
          · have ho4' : o = 4 := beq_iff_eq.mp ho4
            subst ho4'; simp only [beq_self_eq_true, ↓reduceIte]
            by_cases hm : (imm == 0xffffffffffffffff) = true
            · have hm' : imm = 0xffffffffffffffff := beq_iff_eq.mp hm
              subst hm'; simp only [beq_self_eq_true, ↓reduceIte, evalSym, evalCmp, evalCmpBool]
              change 0 = if decide ((0xffffffffffffffff : UInt64).toNat < va.toNat) then 1 else 0
              rw [decide_eq_false (by omega)]; rfl
            · simp only [hm, Bool.false_eq_true, ↓reduceIte]
              by_cases hz : (imm == 0) = true
              · have hz' : imm = 0 := beq_iff_eq.mp hz
                subst hz'
                simp only [beq_self_eq_true, ↓reduceIte, evalSym, evalCmp, evalCmpBool, bne]
                change (if !(va == 0) then (1 : UInt64) else 0) =
                  if decide (0 < va.toNat) then 1 else 0
                by_cases he0 : va = 0
                · rw [he0]; rfl
                · have hne0 : va.toNat ≠ 0 := fun h0 => he0 (u64_toNat_inj h0)
                  rw [beq_eq_false_iff_ne.mpr he0, decide_eq_true (by omega)]; rfl
              · simp only [hz, Bool.false_eq_true, ↓reduceIte, evalSym, evalCmp, evalCmpBool]
                have ha1 := u64_add1_toNat (Bool.eq_false_iff.mpr hm)
                change (if decide ((imm + 1).toNat ≤ va.toNat) then (1 : UInt64) else 0) =
                  if decide (imm.toNat < va.toNat) then 1 else 0
                by_cases hltI : imm.toNat < va.toNat
                · rw [decide_eq_true hltI, decide_eq_true (by omega)]
                · rw [decide_eq_false hltI, decide_eq_false (by omega)]
          · simp only [ho4, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]; rfl

/-! ### Store-Width Mask Soundness (`FUSEAMODE-TRUNC-ST4`) -/

private theorem int_ediv_emod_of_emod_mul (a : Int) (d M : Int) (hd : 0 < d) (hM : 0 < M) :
    (a / d) % M = (a % (d * M)) / d := by
  have hdM : 0 < d * M := Int.mul_pos hd hM
  have hdM_ne : d * M ≠ 0 := Int.ne_of_gt hdM
  have hd_ne : d ≠ 0 := Int.ne_of_gt hd
  have h1 : a = (d * M) * (a / (d * M)) + a % (d * M) := (Int.mul_ediv_add_emod a (d * M)).symm
  have h2 : a / d = M * (a / (d * M)) + (a % (d * M)) / d := by
    have hr := Int.emod_nonneg a hdM_ne
    have hmul : (d * M) * (a / (d * M)) = d * (M * (a / (d * M))) := by rw [Int.mul_assoc]
    conv => lhs; rw [h1, hmul, Int.add_comm]
    rw [Int.add_mul_ediv_left _ _ hd_ne, Int.add_comm]
  rw [h2, Int.mul_add_emod_self_left]
  have hr := Int.emod_nonneg a hdM_ne
  have hr2 := Int.emod_lt_of_pos a hdM
  have hr2' : a % (d * M) < M * d := by rw [Int.mul_comm M d]; exact hr2
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hr (Int.le_of_lt hd))
    (Int.ediv_lt_of_lt_mul hd hr2')

private theorem int_toBytes_eq_of_emod :
    ∀ (n : Nat) (a b : Int), a % (2 : Int) ^ (8 * n) = b % (2 : Int) ^ (8 * n) →
      Int.toBytes n a = Int.toBytes n b
  | 0, _, _, _ => rfl
  | n + 1, a, b, h => by
    have hpow : (2 : Int) ^ (8 * (n + 1)) = 256 * (2 : Int) ^ (8 * n) := by
      rw [show 8 * (n + 1) = 8 + 8 * n by omega, Int.pow_add]; rfl
    have hM : 0 < (2 : Int) ^ (8 * n) := Int.pow_pos (by decide)
    have h256 : a % 256 = b % 256 := by
      have ha : a % 256 = (a % (256 * (2 : Int) ^ (8 * n))) % 256 := by
        rw [Int.emod_emod_of_dvd _ ⟨(2 : Int) ^ (8 * n), rfl⟩]
      have hb : b % 256 = (b % (256 * (2 : Int) ^ (8 * n))) % 256 := by
        rw [Int.emod_emod_of_dvd _ ⟨(2 : Int) ^ (8 * n), rfl⟩]
      rw [ha, hb, ← hpow, h]
    have hdiv : (a / 256) % (2 : Int) ^ (8 * n) = (b / 256) % (2 : Int) ^ (8 * n) := by
      rw [int_ediv_emod_of_emod_mul a 256 _ (by decide) hM,
          int_ediv_emod_of_emod_mul b 256 _ (by decide) hM, ← hpow, h]
    simp only [Int.toBytes, Int.take]
    rw [show (2 : Int) ^ 8 = 256 by decide, h256,
        int_toBytes_eq_of_emod n (a / 256) (b / 256) hdiv]

private theorem u64_and_emod_low {k : Nat} (x m : UInt64)
    (hm : m.toNat % 2 ^ k = 2 ^ k - 1) :
    (x &&& m).toNat % 2 ^ k = x.toNat % 2 ^ k := by
  have h1 : (x &&& m).toNat = x.toNat &&& m.toNat := UInt64.toNat_and x m
  rw [h1, Nat.and_mod_two_pow, hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

private theorem memStore_and_mask (mem : Mem 64) (addr x m : UInt64) (bytes : Nat)
    (hm : m.toNat % 2 ^ (8 * bytes) = 2 ^ (8 * bytes) - 1) :
    AVM.memStore mem bytes addr (x &&& m) = AVM.memStore mem bytes addr x := by
  unfold AVM.memStore
  cases mem.loadInt addr.toBitVec bytes with
  | none => rfl
  | some _ =>
    dsimp only
    congr 1
    rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeInt_def]
    congr 1
    apply int_toBytes_eq_of_emod
    have hnat := u64_and_emod_low x m hm
    exact_mod_cast hnat

private theorem u64_mod_of_and_mask {k : Nat} (m mask : UInt64)
    (hmk : mask.toNat = 2 ^ k - 1) (heq : m &&& mask = mask) :
    m.toNat % 2 ^ k = 2 ^ k - 1 := by
  have h1 : (m &&& mask).toNat = 2 ^ k - 1 := by rw [heq, hmk]
  rw [UInt64.toNat_and, hmk, Nat.and_two_pow_sub_one_eq_mod] at h1
  exact h1

public theorem memStore_storeValNorm (f0 : List UInt64) (sp : UInt64) (l d p : Array UInt64)
    (mem : Mem 64) (bytes : Nat) (addr : UInt64) :
    ∀ (e : SymVal),
      AVM.memStore mem bytes addr (evalSym f0 sp l d p (storeValNorm bytes e)) =
      AVM.memStore mem bytes addr (evalSym f0 sp l d p e)
  | .andI e m => by
    unfold storeValNorm
    by_cases h1 : (bytes == 1 && (m &&& 0xff == 0xff)) = true
    · simp only [h1, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨rfl, hm⟩
      rw [memStore_storeValNorm f0 sp l d p mem 1 addr e]
      exact (memStore_and_mask mem addr (evalSym f0 sp l d p e) m 1
        (u64_mod_of_and_mask (k := 8) m 0xff (by decide) hm)).symm
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (bytes == 2 && (m &&& 0xffff == 0xffff)) = true
      · simp only [h2, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        rcases h2 with ⟨rfl, hm⟩
        rw [memStore_storeValNorm f0 sp l d p mem 2 addr e]
        exact (memStore_and_mask mem addr (evalSym f0 sp l d p e) m 2
          (u64_mod_of_and_mask (k := 16) m 0xffff (by decide) hm)).symm
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (bytes == 4 && (m &&& 0xffffffff == 0xffffffff)) = true
        · simp only [h4, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at h4
          rcases h4 with ⟨rfl, hm⟩
          rw [memStore_storeValNorm f0 sp l d p mem 4 addr e]
          exact (memStore_and_mask mem addr (evalSym f0 sp l d p e) m 4
            (u64_mod_of_and_mask (k := 32) m 0xffffffff (by decide) hm)).symm
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
  | .slot _ | .imm _ | .sp | .loadRes _ _ | .divRes _ | .pureRes _ _
  | .add _ _ | .shlI _ _ | .cmp _ _ _ _ | .elim1 _ _ | .elim2 _ _ => rfl

/-! ## 4. Branch Condition Soundness (`SymCond.neg`, `mkCondOfNonZero`, 8-bit Signed Bridges) -/

public theorem evalSymCond_neg (f0 : List UInt64) (sp : UInt64) (l d p : Array UInt64)
    (c : SymCond) :
    evalSymCond f0 sp l d p c.neg = !(evalSymCond f0 sp l d p c) := by
  cases c with
  | eq a b => rfl
  | ne a b =>
    dsimp only [SymCond.neg, evalSymCond, bne]
    cases (evalSym f0 sp l d p a == evalSym f0 sp l d p b) <;> rfl
  | ult a b =>
    dsimp only [SymCond.neg, evalSymCond]
    change decide (evalSym f0 sp l d p b ≤ evalSym f0 sp l d p a) =
      !(decide (evalSym f0 sp l d p a < evalSym f0 sp l d p b))
    by_cases h : evalSym f0 sp l d p a < evalSym f0 sp l d p b
    · have hge : ¬(evalSym f0 sp l d p b ≤ evalSym f0 sp l d p a) := Nat.not_le_of_lt h
      rw [decide_eq_true h, decide_eq_false hge]; rfl
    · have hge : evalSym f0 sp l d p b ≤ evalSym f0 sp l d p a := Nat.le_of_not_lt h
      rw [decide_eq_false h, decide_eq_true hge]; rfl
  | uge a b =>
    dsimp only [SymCond.neg, evalSymCond]
    change decide (evalSym f0 sp l d p a < evalSym f0 sp l d p b) =
      !(decide (evalSym f0 sp l d p b ≤ evalSym f0 sp l d p a))
    by_cases h : evalSym f0 sp l d p a < evalSym f0 sp l d p b
    · have hge : ¬(evalSym f0 sp l d p b ≤ evalSym f0 sp l d p a) := Nat.not_le_of_lt h
      rw [decide_eq_true h, decide_eq_false hge]; rfl
    · have hge : evalSym f0 sp l d p b ≤ evalSym f0 sp l d p a := Nat.le_of_not_lt h
      rw [decide_eq_false h, decide_eq_true hge]; rfl
  | sgt8 a => dsimp only [SymCond.neg, evalSymCond]
  | sle8 a => dsimp only [SymCond.neg, evalSymCond]; exact (Bool.not_not _).symm
  | sge8 a => rfl
  | slt8 a =>
    dsimp only [SymCond.neg, evalSymCond, isSge8, isSlt8, bne]
    cases (evalSym f0 sp l d p a &&& 0x80 == 0) <;> rfl
  | cmp o w a b => dsimp only [SymCond.neg, evalSymCond]
  | ncmp o w a b => dsimp only [SymCond.neg, evalSymCond]; exact (Bool.not_not _).symm

private theorem u64_beq_comm (a b : UInt64) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; rfl
  · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

public theorem evalSymCond_mkEq (f0 : List UInt64) (sp : UInt64) (l d p : Array UInt64)
    (a b : SymVal) :
    evalSymCond f0 sp l d p (mkEq a b) = (evalSym f0 sp l d p a == evalSym f0 sp l d p b) := by
  unfold mkEq
  split
  · rfl
  · exact u64_beq_comm _ _

public theorem evalSymCond_mkNe (f0 : List UInt64) (sp : UInt64) (l d p : Array UInt64)
    (a b : SymVal) :
    evalSymCond f0 sp l d p (mkNe a b) = (evalSym f0 sp l d p a != evalSym f0 sp l d p b) := by
  unfold mkNe
  split
  · rfl
  · dsimp only [evalSymCond, bne]; rw [u64_beq_comm]

private theorem u64_ne_max_eq_lt (x : UInt64) :
    (x != 0xffffffffffffffff) = decide (x < 0xffffffffffffffff) := by
  by_cases h : x = 0xffffffffffffffff
  · subst h
    have hirr : ¬((0xffffffffffffffff : UInt64) < 0xffffffffffffffff) := Nat.lt_irrefl _
    rw [bne_self_eq_false, decide_eq_false hirr]
  · have hlt : x < 0xffffffffffffffff := by
      change x.toNat < (0xffffffffffffffff : UInt64).toNat
      have h1 : x.toNat < 2 ^ 64 := x.toBitVec.isLt
      have h2 : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := by decide
      have h3 : x.toNat ≠ 2 ^ 64 - 1 := fun hn => h (u64_toNat_inj (hn.trans h2.symm))
      omega
    rw [bne_iff_ne.mpr h, decide_eq_true hlt]

private theorem u64_eq_max_eq_ge (x : UInt64) :
    (x == 0xffffffffffffffff) = decide (x ≥ 0xffffffffffffffff) := by
  by_cases h : x = 0xffffffffffffffff
  · subst h
    have hrefl : (0xffffffffffffffff : UInt64) ≥ 0xffffffffffffffff := Nat.le_refl _
    rw [beq_self_eq_true, decide_eq_true hrefl]
  · have hng : ¬(x ≥ 0xffffffffffffffff) := by
      change ¬((0xffffffffffffffff : UInt64).toNat ≤ x.toNat)
      have h1 : x.toNat < 2 ^ 64 := x.toBitVec.isLt
      have h2 : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := by decide
      have h3 : x.toNat ≠ 2 ^ 64 - 1 := fun hn => h (u64_toNat_inj (hn.trans h2.symm))
      omega
    rw [beq_eq_false_iff_ne.mpr h, decide_eq_false hng]

private theorem evalSymCond_ult_rhs (f0 : List UInt64) (sp : UInt64) (l d p : Array UInt64)
    (e b : SymVal) :
    evalSymCond f0 sp l d p
      (match b with
       | .imm vb => if vb == 0xffffffffffffffff then mkNe e (.imm 0xffffffffffffffff) else .ult e b
       | _ => .ult e b) =
    decide (evalSym f0 sp l d p e < evalSym f0 sp l d p b) := by
  cases b with
  | imm vb =>
    dsimp only
    by_cases hvb : (vb == 0xffffffffffffffff) = true
    · have hvb' : vb = 0xffffffffffffffff := beq_iff_eq.mp hvb
      subst hvb'
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [evalSymCond_mkNe]
      exact u64_ne_max_eq_lt (evalSym f0 sp l d p e)
    · simp only [hvb, Bool.false_eq_true, ↓reduceIte]; rfl
  | slot _ | sp | loadRes _ _ | divRes _ | pureRes _ _
  | add _ _ | shlI _ _ | andI _ _ | cmp _ _ _ _ | elim1 _ _ | elim2 _ _ => rfl

public theorem evalSymCond_mkUlt (f0 : List UInt64) (sp : UInt64) (l d p : Array UInt64)
    (a b : SymVal) :
    evalSymCond f0 sp l d p (mkUlt a b) =
      decide (evalSym f0 sp l d p a < evalSym f0 sp l d p b) := by
  cases a with
  | imm va =>
    dsimp only [mkUlt]
    by_cases hva : (va == 0) = true
    · have hv0 : va = 0 := beq_iff_eq.mp hva
      subst hv0
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [evalSymCond_mkNe]
      dsimp only [evalSym, bne]
      by_cases hb0 : evalSym f0 sp l d p b = 0
      · rw [hb0]; rfl
      · have hneN : (evalSym f0 sp l d p b).toNat ≠ 0 := fun h0 =>
          hb0 (u64_toNat_inj h0)
        have hlt : (0 : UInt64) < evalSym f0 sp l d p b := by
          change (0 : Nat) < (evalSym f0 sp l d p b).toNat; omega
        rw [beq_eq_false_iff_ne.mpr hb0]
        exact (decide_eq_true hlt).symm
    · simp only [hva, Bool.false_eq_true, ↓reduceIte]
      exact evalSymCond_ult_rhs f0 sp l d p (.imm va) b
  | slot _ | sp | loadRes _ _ | divRes _ | pureRes _ _
  | add _ _ | shlI _ _ | andI _ _ | cmp _ _ _ _ | elim1 _ _ | elim2 _ _ =>
    dsimp only [mkUlt]
    exact evalSymCond_ult_rhs f0 sp l d p _ b

private theorem evalSymCond_uge_rhs (f0 : List UInt64) (sp : UInt64) (l d p : Array UInt64)
    (e b : SymVal) :
    evalSymCond f0 sp l d p
      (match b with
       | .imm vb => if vb == 0xffffffffffffffff then mkEq e (.imm 0xffffffffffffffff) else .uge e b
       | _ => .uge e b) =
    decide (evalSym f0 sp l d p e ≥ evalSym f0 sp l d p b) := by
  cases b with
  | imm vb =>
    dsimp only
    by_cases hvb : (vb == 0xffffffffffffffff) = true
    · have hvb' : vb = 0xffffffffffffffff := beq_iff_eq.mp hvb
      subst hvb'
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [evalSymCond_mkEq]
      exact u64_eq_max_eq_ge (evalSym f0 sp l d p e)
    · simp only [hvb, Bool.false_eq_true, ↓reduceIte]; rfl
  | slot _ | sp | loadRes _ _ | divRes _ | pureRes _ _
  | add _ _ | shlI _ _ | andI _ _ | cmp _ _ _ _ | elim1 _ _ | elim2 _ _ => rfl

public theorem evalSymCond_mkUge (f0 : List UInt64) (sp : UInt64) (l d p : Array UInt64)
    (a b : SymVal) :
    evalSymCond f0 sp l d p (mkUge a b) =
      decide (evalSym f0 sp l d p a ≥ evalSym f0 sp l d p b) := by
  cases a with
  | imm va =>
    dsimp only [mkUge]
    by_cases hva : (va == 0) = true
    · have hv0 : va = 0 := beq_iff_eq.mp hva
      subst hv0
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [evalSymCond_mkEq]
      dsimp only [evalSym]
      by_cases hb0 : evalSym f0 sp l d p b = 0
      · rw [hb0]; rfl
      · have hneN : (evalSym f0 sp l d p b).toNat ≠ 0 := fun h0 =>
          hb0 (u64_toNat_inj h0)
        have hng : ¬((0 : UInt64) ≥ evalSym f0 sp l d p b) := by
          change ¬((evalSym f0 sp l d p b).toNat ≤ 0); omega
        rw [beq_eq_false_iff_ne.mpr hb0]
        exact (decide_eq_false hng).symm
    · simp only [hva, Bool.false_eq_true, ↓reduceIte]
      exact evalSymCond_uge_rhs f0 sp l d p (.imm va) b
  | slot _ | sp | loadRes _ _ | divRes _ | pureRes _ _
  | add _ _ | shlI _ _ | andI _ _ | cmp _ _ _ _ | elim1 _ _ | elim2 _ _ =>
    dsimp only [mkUge]
    exact evalSymCond_uge_rhs f0 sp l d p _ b

private theorem sext64_56_toInt (x : UInt64) :
    (sext64 56 x).toInt =
      if x.toNat % 256 < 128 then (x.toNat % 256 : Int) else (x.toNat % 256 : Int) - 256 := by
  have hb : (sext64 56 x).toBitVec = BitVec.signExtend 64 (x.toBitVec.setWidth 8) := by
    unfold sext64
    have h56 : (56 : UInt8).toUInt64 = 56 := by decide
    rw [h56]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hshl : (x <<< (56 : UInt64)).toBitVec = x.toBitVec <<< 56 := by
      rw [UInt64.toBitVec_shiftLeft]
      have hm : (56 : UInt64).toBitVec % 64 = 56 := by decide
      rw [hm]; rfl
    have hsshr : (((x <<< (56 : UInt64)).toInt64) >>> (56 : UInt64).toInt64).toBitVec =
        (x.toBitVec <<< 56).sshiftRight 56 := by
      rw [Int64.toBitVec_shiftRight]
      have h1 : ((x <<< (56 : UInt64)).toInt64).toBitVec = x.toBitVec <<< 56 := by
        rw [UInt64.toBitVec_toInt64, hshl]
      have h2 : (56 : UInt64).toInt64.toBitVec.smod 64 = 56#64 := by decide
      rw [h1, h2]; rfl
    rw [hsshr, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < 8
    · have h1 : 56 + i < 64 := by omega
      have h2 : ¬(56 + i < 56) := by omega
      have h3 : 56 + i - 56 = i := by omega
      simp [hi, hlt, h1, h2, h3]
    · have h1 : ¬(56 + i < 64) := by omega
      have hmsb1 : (x.toBitVec <<< 56).msb = x.toBitVec.getLsbD 7 := by
        rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
        simp
      have hmsb2 : (x.toBitVec.setWidth 8).msb = x.toBitVec.getLsbD 7 := by
        rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
        simp
      simp [hi, hlt, h1, hmsb1, hmsb2]
  have h1 : (sext64 56 x).toInt = (sext64 56 x).toBitVec.toInt := rfl
  rw [h1, hb, BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_cond]
  have htn : (x.toBitVec.setWidth 8).toNat = x.toNat % 256 := by
    rw [BitVec.toNat_setWidth, UInt64.toNat_toBitVec]
  rw [htn]
  simp only [show 2 ^ 8 = 256 by decide]
  split <;> omega

private theorem sext64_56_zero : (sext64 56 0).toInt = 0 := by
  rw [sext64_56_toInt]; decide

private theorem sext64_56_one : (sext64 56 1).toInt = 1 := by
  rw [sext64_56_toInt]; decide

private theorem u64_and_0xff_toNat (x : UInt64) : (x &&& 0xff).toNat = x.toNat % 256 := by
  rw [UInt64.toNat_and]
  simpa [show (0xff : UInt64).toNat = 2 ^ 8 - 1 by decide] using
    Nat.and_two_pow_sub_one_eq_mod x.toNat 8

private theorem u64_and_0x80_eq_zero_iff (x : UInt64) :
    ((x &&& 0x80) == 0) = decide (x.toNat % 256 < 128) := by
  have h1 : (x &&& 0x80).toNat = if x.toNat % 256 < 128 then 0 else 128 := by
    have htb : (x &&& 0x80).toNat = x.toNat &&& 128 := UInt64.toNat_and x 0x80
    rw [htb]
    have hmod : (x.toNat &&& 128) = if x.toNat.testBit 7 then 128 else 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have h128 : Nat.testBit 128 i = decide (7 = i) := by
        rw [show (128 : Nat) = 2 ^ 7 by decide, Nat.testBit_two_pow]
      rw [Nat.testBit_and, h128]
      by_cases hi : 7 = i
      · subst hi; cases x.toNat.testBit 7 <;> simp [h128]
      · cases x.toNat.testBit 7 <;> simp [hi, h128]
    rw [hmod]
    have htb7 : x.toNat.testBit 7 = decide (¬(x.toNat % 256 < 128)) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, show (2 ^ 7 : Nat) = 128 by decide,
          Nat.and_comm, Nat.and_one_is_mod]
      by_cases h : x.toNat % 256 < 128
      · have h0 : (x.toNat / 128) % 2 = 0 := by omega
        simp [h, h0]
      · have h1 : (x.toNat / 128) % 2 = 1 := by omega
        simp [h, h1]
    rw [htb7]
    by_cases h : x.toNat % 256 < 128 <;> simp [h]
  cases hlt : decide (x.toNat % 256 < 128) with
  | true =>
    have hlt' : x.toNat % 256 < 128 := of_decide_eq_true hlt
    simp only [hlt', ↓reduceIte] at h1
    have h0 : x &&& 0x80 = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)
    simp [h0]
  | false =>
    have hge : ¬(x.toNat % 256 < 128) := of_decide_eq_false hlt
    simp only [hge, ↓reduceIte] at h1
    have hne : x &&& 0x80 ≠ 0 := fun h0 => by rw [h0] at h1; cases h1
    simp [hne]

private theorem int64_lt_iff_toInt (a b : Int64) : (a < b) ↔ a.toInt < b.toInt := by
  exact Int64.lt_iff_toInt_lt

private theorem int64_le_iff_toInt (a b : Int64) : (a ≤ b) ↔ a.toInt ≤ b.toInt := by
  exact Int64.le_iff_toInt_le

private theorem evalCmpBool_6_56_0 (x : UInt64) :
    evalCmpBool 6 56 x 0 = isSlt8 x := by
  have hev : evalCmpBool 6 56 x 0 = decide (sext64 56 x < sext64 56 0) := rfl
  rw [hev]
  unfold isSlt8
  have hlt : decide (sext64 56 x < sext64 56 0) =
      decide ((sext64 56 x).toInt < (sext64 56 0).toInt) :=
    decide_eq_decide.mpr (int64_lt_iff_toInt _ _)
  rw [hlt, sext64_56_toInt, sext64_56_zero]
  simp only [bne, u64_and_0x80_eq_zero_iff]
  by_cases h : x.toNat % 256 < 128 <;> simp [h] <;> omega

private theorem evalCmpBool_9_56_0 (x : UInt64) :
    evalCmpBool 9 56 x 0 = isSge8 x := by
  have hev : evalCmpBool 9 56 x 0 = decide (sext64 56 0 ≤ sext64 56 x) := rfl
  rw [hev]
  unfold isSge8
  have hle : decide (sext64 56 0 ≤ sext64 56 x) =
      decide ((sext64 56 0).toInt ≤ (sext64 56 x).toInt) :=
    decide_eq_decide.mpr (int64_le_iff_toInt _ _)
  rw [hle, sext64_56_zero, sext64_56_toInt, u64_and_0x80_eq_zero_iff]
  by_cases h : x.toNat % 256 < 128 <;> simp [h] <;> omega

private theorem evalCmpBool_8_56_0 (x : UInt64) :
    evalCmpBool 8 56 x 0 = isSgt8 x := by
  have hev : evalCmpBool 8 56 x 0 = decide (sext64 56 0 < sext64 56 x) := rfl
  rw [hev]
  unfold isSgt8
  have hlt : decide (sext64 56 0 < sext64 56 x) =
      decide ((sext64 56 0).toInt < (sext64 56 x).toInt) :=
    decide_eq_decide.mpr (int64_lt_iff_toInt _ _)
  rw [hlt, sext64_56_zero, sext64_56_toInt]
  have hff := u64_and_0xff_toNat x
  have hlt_iff : ((x &&& 0xff) - 1 < (0x7f : UInt64)) ↔
      (1 ≤ x.toNat % 256 ∧ x.toNat % 256 < 128) := by
    change ((x &&& 0xff) - 1).toNat < 127 ↔ _
    have hsub : ((x &&& 0xff) - 1).toNat =
        if x.toNat % 256 == 0 then 2 ^ 64 - 1 else x.toNat % 256 - 1 := by
      have h1 : ((x &&& 0xff) - 1).toNat = (x.toNat % 256 + (2 ^ 64 - 1)) % 2 ^ 64 := by
        rw [UInt64.toNat_sub, hff]
        have h1n : (1 : UInt64).toNat = 1 := rfl
        rw [h1n]
        have hlt256 : x.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
        omega
      rw [h1]
      by_cases hz : x.toNat % 256 = 0
      · simp [hz]
      · simp only [beq_eq_false_iff_ne.mpr hz, Bool.false_eq_true, ↓reduceIte]
        have hlt256 : x.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
        omega
    rw [hsub]
    by_cases hz : x.toNat % 256 = 0 <;> simp [hz] <;> omega
  by_cases h1 : 1 ≤ x.toNat % 256 ∧ x.toNat % 256 < 128
  · have hlt2 : (x &&& 0xff) - 1 < (0x7f : UInt64) := hlt_iff.mpr h1
    simp [h1.2, hlt2]; omega
  · have hnl : ¬((x &&& 0xff) - 1 < (0x7f : UInt64)) := fun h => h1 (hlt_iff.mp h)
    by_cases h2 : x.toNat % 256 < 128 <;> simp [h2, hnl] <;> omega

private theorem evalCmpBool_9_56_1 (x : UInt64) :
    evalCmpBool 9 56 x 1 = isSgt8 x := by
  rw [← evalCmpBool_8_56_0]
  have hev1 : evalCmpBool 9 56 x 1 = decide (sext64 56 1 ≤ sext64 56 x) := rfl
  have hev2 : evalCmpBool 8 56 x 0 = decide (sext64 56 0 < sext64 56 x) := rfl
  rw [hev1, hev2]
  have h1 : decide (sext64 56 1 ≤ sext64 56 x) =
      decide ((sext64 56 1).toInt ≤ (sext64 56 x).toInt) :=
    decide_eq_decide.mpr (int64_le_iff_toInt _ _)
  have h2 : decide (sext64 56 0 < sext64 56 x) =
      decide ((sext64 56 0).toInt < (sext64 56 x).toInt) :=
    decide_eq_decide.mpr (int64_lt_iff_toInt _ _)
  rw [h1, h2, sext64_56_zero, sext64_56_one]
  exact decide_eq_decide.mpr (by omega)

private theorem eval_ite_step {f0 : List UInt64} {sp : UInt64} {l d p : Array UInt64}
    {c : Bool} {t e : SymCond} {res : Bool}
    (ht : c = true → evalSymCond f0 sp l d p t = res)
    (he : c = false → evalSymCond f0 sp l d p e = res) :
    evalSymCond f0 sp l d p (if c then t else e) = res := by
  cases c with
  | true => exact ht rfl
  | false => exact he rfl

public theorem evalSymCond_mkCondOfNonZero (f0 : List UInt64) (sp : UInt64)
    (l d p : Array UInt64) (v : SymVal) :
    evalSymCond f0 sp l d p (mkCondOfNonZero v) = (evalSym f0 sp l d p v != 0) := by
  cases v with
  | cmp o w a b =>
    have hcmp :
        (evalCmp o w.shift (evalSym f0 sp l d p a) (evalSym f0 sp l d p b) != 0) =
        evalCmpBool o w.shift (evalSym f0 sp l d p a) (evalSym f0 sp l d p b) := by
      unfold evalCmp
      cases evalCmpBool o w.shift (evalSym f0 sp l d p a) (evalSym f0 sp l d p b) <;> rfl
    rw [evalSym, hcmp]
    unfold mkCondOfNonZero
    apply eval_ite_step
    · intro h0; rw [u8_eq_of_beq h0]; exact evalSymCond_mkEq ..
    intro _; apply eval_ite_step
    · intro h1; rw [u8_eq_of_beq h1]; exact evalSymCond_mkNe ..
    intro _; apply eval_ite_step
    · intro h2; rw [u8_eq_of_beq h2]; exact evalSymCond_mkUlt ..
    intro _; apply eval_ite_step
    · intro h3; rw [u8_eq_of_beq h3]; exact evalSymCond_mkUge ..
    intro _; apply eval_ite_step
    · intro h4; rw [u8_eq_of_beq h4]; exact evalSymCond_mkUlt ..
    intro _; apply eval_ite_step
    · intro h5; rw [u8_eq_of_beq h5]; exact evalSymCond_mkUge ..
    intro _; apply eval_ite_step
    · intro h6
      exact and3_elim h6 fun ho hw hb => by
        rw [u8_eq_of_beq ho, beq_iff_eq.mp hw, symVal_eq_of_beq hb]
        exact (evalCmpBool_6_56_0 _).symm
    intro _; apply eval_ite_step
    · intro h8
      exact and3_elim h8 fun ho hw hb => by
        rw [u8_eq_of_beq ho, beq_iff_eq.mp hw, symVal_eq_of_beq hb]
        exact (evalCmpBool_8_56_0 _).symm
    intro _; apply eval_ite_step
    · intro h90
      exact and3_elim h90 fun ho hw hb => by
        rw [u8_eq_of_beq ho, beq_iff_eq.mp hw, symVal_eq_of_beq hb]
        exact (evalCmpBool_9_56_0 _).symm
    intro _; apply eval_ite_step
    · intro h91
      exact and3_elim h91 fun ho hw hb => by
        rw [u8_eq_of_beq ho, beq_iff_eq.mp hw, symVal_eq_of_beq hb]
        exact (evalCmpBool_9_56_1 _).symm
    intro _; rfl
  | _ =>
    unfold mkCondOfNonZero
    rw [evalSymCond_mkNe]
    rfl

/-! ## 5. Live-Slot Congruence, Fresh-ID Monotonicity, and Event Append -/

/-- Two frames agree on every slot whose bit is set in packed bitset `row`. -/
@[expose] public def LiveAgreeBits (row : Array UInt64) (f f' : List UInt64) : Prop :=
  ∀ v, liveBitGet row v = true → f.getD v 0 = f'.getD v 0

public theorem evalSym_congr_live {row : Array UInt64} {f f' : List UInt64} {sp : UInt64}
    {l d p : Array UInt64} (h : LiveAgreeBits row f f') :
    (∀ e : SymVal, e.allSlotsLive row = true →
      evalSym f sp l d p e = evalSym f' sp l d p e) ∧
    (∀ ts : List (SymVal × UInt64), SymVal.allSlotsLiveTerms row ts = true →
      evalTerms f sp l d p ts = evalTerms f' sp l d p ts) := by
  have hm : ∀ e : SymVal, e.allSlotsLive row = true →
      evalSym f sp l d p e = evalSym f' sp l d p e := by
    intro e
    induction e using SymVal.rec
        (motive_2 := fun ts => SymVal.allSlotsLiveTerms row ts = true →
          evalTerms f sp l d p ts = evalTerms f' sp l d p ts)
        (motive_3 := fun q => q.1.allSlotsLive row = true →
          evalSym f sp l d p q.1 = evalSym f' sp l d p q.1) with
    | slot s =>
      intro hl; exact h s.toNat hl
    | imm _ | sp | loadRes _ _ | divRes _ | pureRes _ _ =>
      intro _; rfl
    | add ts off ihts =>
      intro hl; dsimp only [evalSym]; rw [ihts hl]
    | shlI a amt iha | andI a imm iha | elim1 tag a iha =>
      intro hl; dsimp only [evalSym]; rw [iha hl]
    | cmp o w a b iha ihb | elim2 a b iha ihb =>
      intro hl
      dsimp only [SymVal.allSlotsLive] at hl
      simp only [Bool.and_eq_true] at hl
      dsimp only [evalSym]; rw [iha hl.1, ihb hl.2]
    | nil => rfl
    | cons q qs ihq ihqs =>
      rename_i hl
      rcases q with ⟨e0, c0⟩
      dsimp only [SymVal.allSlotsLiveTerms] at hl
      simp only [Bool.and_eq_true] at hl
      dsimp only [evalTerms]; rw [ihq hl.1, ihqs hl.2]
    | mk e0 _ ihe =>
      rename_i hl; exact ihe hl
  refine ⟨hm, ?_⟩
  intro ts
  induction ts with
  | nil => intro _; rfl
  | cons q qs ih =>
    rcases q with ⟨e0, c0⟩
    intro hl
    dsimp only [SymVal.allSlotsLiveTerms] at hl
    simp only [Bool.and_eq_true] at hl
    dsimp only [evalTerms]; rw [hm e0 hl.1, ih hl.2]

public theorem evalSym_congr {row : Array UInt64} {f f' : List UInt64} {sp : UInt64}
    {l d p : Array UInt64} (h : LiveAgreeBits row f f') {e : SymVal}
    (hl : e.allSlotsLive row = true) :
    evalSym f sp l d p e = evalSym f' sp l d p e :=
  (evalSym_congr_live h).1 e hl

public theorem evalSymCond_congr {row : Array UInt64} {f f' : List UInt64} {sp : UInt64}
    {l d p : Array UInt64} (h : LiveAgreeBits row f f') {c : SymCond}
    (hl : c.allSlotsLive row = true) :
    evalSymCond f sp l d p c = evalSymCond f' sp l d p c := by
  cases c with
  | eq a b | ne a b | ult a b | uge a b | cmp _ _ a b | ncmp _ _ a b =>
    dsimp only [SymCond.allSlotsLive] at hl
    simp only [Bool.and_eq_true] at hl
    dsimp only [evalSymCond]; rw [evalSym_congr h hl.1, evalSym_congr h hl.2]
  | sgt8 a | sle8 a | sge8 a | slt8 a =>
    dsimp only [SymCond.allSlotsLive] at hl
    dsimp only [evalSymCond]; rw [evalSym_congr h hl]

public theorem replayOneEvent_congr {row : Array UInt64} {f f' : List UInt64} {sp roBase : UInt64}
    {m : Mem 64} {l d p : Array UInt64} (h : LiveAgreeBits row f f') {ev : SymEvent}
    (hl : ev.allSlotsLive row = true) :
    replayOneEvent f sp roBase m l d p ev = replayOneEvent f' sp roBase m l d p ev := by
  cases ev with
  | load bytes a | pure1 tag a =>
    dsimp only [SymEvent.allSlotsLive] at hl
    dsimp only [replayOneEvent]; rw [evalSym_congr h hl]
  | store bytes a v | div k a v | pure2 tag a v | umulw a v =>
    dsimp only [SymEvent.allSlotsLive] at hl
    simp only [Bool.and_eq_true] at hl
    dsimp only [replayOneEvent]; rw [evalSym_congr h hl.1, evalSym_congr h hl.2]
  | select c a b | addc c a b | subb c a b =>
    dsimp only [SymEvent.allSlotsLive] at hl
    simp only [Bool.and_eq_true] at hl
    dsimp only [replayOneEvent]
    rw [evalSym_congr h hl.1.1, evalSym_congr h hl.1.2, evalSym_congr h hl.2]
  | roAddr _ => rfl

public theorem replayEvents_congr {row : Array UInt64} {f f' : List UInt64} {sp roBase : UInt64}
    {m : Mem 64} {l d p : Array UInt64} (h : LiveAgreeBits row f f') :
    ∀ {evs : List SymEvent},
      (∀ ev, ev ∈ evs → ev.allSlotsLive row = true) →
      replayEvents f sp roBase m l d p evs = replayEvents f' sp roBase m l d p evs
  | [], _ => rfl
  | ev :: rest, hall => by
    simp only [replayEvents]
    rw [replayOneEvent_congr h (hall ev (List.mem_cons_self ..))]
    cases replayOneEvent f' sp roBase m l d p ev with
    | none => rfl
    | some st =>
      exact replayEvents_congr h (fun e he => hall e (List.mem_cons_of_mem _ he))

public theorem replayEvents_append (f0 : List UInt64) (sp roBase : UInt64) (m : Mem 64)
    (l d p : Array UInt64) (es1 es2 : List SymEvent) :
    replayEvents f0 sp roBase m l d p (es1 ++ es2) =
      match replayEvents f0 sp roBase m l d p es1 with
      | none => none
      | some (m1, l1, d1, p1) => replayEvents f0 sp roBase m1 l1 d1 p1 es2 := by
  induction es1 generalizing m l d p with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.cons_append, replayEvents]
    cases replayOneEvent f0 sp roBase m l d p ev with
    | none => rfl
    | some st => exact ih st.1 st.2.1 st.2.2.1 st.2.2.2

mutual
/-- All `loadRes`/`divRes`/`pureRes` IDs inside `e` are strictly bounded by `(nL, nD, nP)`. -/
@[expose] public def SymVal.idsOk (nL nD nP : Nat) : SymVal → Prop
  | .slot _ | .imm _ | .sp => True
  | .loadRes id _ => id < nL
  | .divRes id => id < nD
  | .pureRes id _ => id < nP
  | .add ts _ => SymVal.termsIdsOk nL nD nP ts
  | .shlI a _ | .andI a _ | .elim1 _ a => a.idsOk nL nD nP
  | .cmp _ _ a b | .elim2 a b => a.idsOk nL nD nP ∧ b.idsOk nL nD nP

@[expose] public def SymVal.termsIdsOk (nL nD nP : Nat) : List (SymVal × UInt64) → Prop
  | [] => True
  | (e, _) :: rest => e.idsOk nL nD nP ∧ SymVal.termsIdsOk nL nD nP rest
end

private theorem array_getD_push_of_lt {α : Type} (a : Array α) (x d : α) {i : Nat}
    (hi : i < a.size) : (a.push x).getD i d = a.getD i d := by
  have hlt : i < (a.push x).size := by simp; omega
  simp only [Array.getD, hi, hlt, ↓reduceDIte]
  exact Array.getElem_push_lt hi

public theorem evalSym_prefix_eq {f0 : List UInt64} {sp : UInt64}
    {l1 l2 d1 d2 p1 p2 : Array UInt64}
    (hl : ∀ i, i < l1.size → l2.getD i 0 = l1.getD i 0)
    (hd : ∀ i, i < d1.size → d2.getD i 0 = d1.getD i 0)
    (hp : ∀ i, i < p1.size → p2.getD i 0 = p1.getD i 0) :
    (∀ e : SymVal, e.idsOk l1.size d1.size p1.size →
      evalSym f0 sp l2 d2 p2 e = evalSym f0 sp l1 d1 p1 e) ∧
    (∀ ts : List (SymVal × UInt64), SymVal.termsIdsOk l1.size d1.size p1.size ts →
      evalTerms f0 sp l2 d2 p2 ts = evalTerms f0 sp l1 d1 p1 ts) := by
  have hm : ∀ e : SymVal, e.idsOk l1.size d1.size p1.size →
      evalSym f0 sp l2 d2 p2 e = evalSym f0 sp l1 d1 p1 e := by
    intro e
    induction e using SymVal.rec
        (motive_2 := fun ts => SymVal.termsIdsOk l1.size d1.size p1.size ts →
          evalTerms f0 sp l2 d2 p2 ts = evalTerms f0 sp l1 d1 p1 ts)
        (motive_3 := fun q => q.1.idsOk l1.size d1.size p1.size →
          evalSym f0 sp l2 d2 p2 q.1 = evalSym f0 sp l1 d1 p1 q.1) with
    | slot _ | imm _ | sp => intro _; rfl
    | loadRes id bytes => intro h; dsimp only [evalSym]; rw [hl id h]
    | divRes id => intro h; dsimp only [evalSym]; rw [hd id h]
    | pureRes id bytes => intro h; dsimp only [evalSym]; rw [hp id h]
    | add ts off ihts => intro h; dsimp only [evalSym]; rw [ihts h]
    | shlI a amt iha | andI a imm iha | elim1 tag a iha =>
      intro h; dsimp only [evalSym]; rw [iha h]
    | cmp o w a b iha ihb | elim2 a b iha ihb =>
      intro h; dsimp only [evalSym]; rw [iha h.1, ihb h.2]
    | nil => rfl
    | cons q qs ihq ihqs =>
      rename_i h
      rcases q with ⟨e0, c0⟩
      dsimp only [evalTerms]; rw [ihq h.1, ihqs h.2]
    | mk e0 _ ihe =>
      rename_i h; exact ihe h
  refine ⟨hm, ?_⟩
  intro ts
  induction ts with
  | nil => intro _; rfl
  | cons q qs ih =>
    rcases q with ⟨e0, c0⟩
    intro h; dsimp only [evalTerms]; rw [hm e0 h.1, ih h.2]

public theorem SymVal.idsOk_mono {nL nD nP nL' nD' nP' : Nat}
    (hL : nL ≤ nL') (hD : nD ≤ nD') (hP : nP ≤ nP') :
    ∀ e : SymVal, e.idsOk nL nD nP → e.idsOk nL' nD' nP' := by
  intro e
  induction e using SymVal.rec
      (motive_2 := fun ts => SymVal.termsIdsOk nL nD nP ts → SymVal.termsIdsOk nL' nD' nP' ts)
      (motive_3 := fun q => q.1.idsOk nL nD nP → q.1.idsOk nL' nD' nP') with
  | slot _ | imm _ | sp => intro _; trivial
  | loadRes _ _ => intro h; exact Nat.lt_of_lt_of_le h hL
  | divRes _ => intro h; exact Nat.lt_of_lt_of_le h hD
  | pureRes _ _ => intro h; exact Nat.lt_of_lt_of_le h hP
  | add _ _ ihts => exact ihts
  | shlI _ _ iha | andI _ _ iha | elim1 _ _ iha => exact iha
  | cmp _ _ _ _ iha ihb | elim2 _ _ iha ihb => intro h; exact ⟨iha h.1, ihb h.2⟩
  | nil => trivial
  | cons _ _ ihq ihqs => rename_i h; exact ⟨ihq h.1, ihqs h.2⟩
  | mk _ _ ihe => rename_i h; exact ihe h

public theorem idsOk_mergeTerms {nL nD nP : Nat} :
    ∀ {xs ys : List (SymVal × UInt64)},
      SymVal.termsIdsOk nL nD nP xs → SymVal.termsIdsOk nL nD nP ys →
      SymVal.termsIdsOk nL nD nP (mergeTerms xs ys)
  | [], ys, _, hy => by rw [mergeTerms.eq_1]; exact hy
  | x :: xs, [], hx, _ => by rw [mergeTerms.eq_2]; exact hx; exact fun h => by cases h
  | (x, cx) :: xs, (y, cy) :: ys, hx, hy => by
    unfold mergeTerms
    by_cases hxy : (x == y) = true
    · simp only [hxy, ↓reduceIte]
      by_cases hc : (cx + cy == 0) = true
      · simp only [hc, ↓reduceIte]; exact idsOk_mergeTerms hx.2 hy.2
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hx.1, idsOk_mergeTerms hx.2 hy.2⟩
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : SymVal.leVal x y = true
      · simp only [hle, ↓reduceIte]; exact ⟨hx.1, idsOk_mergeTerms hx.2 hy⟩
      · simp only [hle, Bool.false_eq_true, ↓reduceIte]; exact ⟨hy.1, idsOk_mergeTerms hx hy.2⟩

public theorem idsOk_mkAdd {nL nD nP : Nat} {e1 e2 : SymVal}
    (h1 : e1.idsOk nL nD nP) (h2 : e2.idsOk nL nD nP) :
    (mkAdd e1 e2).idsOk nL nD nP := by
  have hs : ∀ e : SymVal, e.idsOk nL nD nP → SymVal.termsIdsOk nL nD nP (splitAdd e).1 := by
    intro e he; cases e <;> dsimp only [splitAdd, SymVal.termsIdsOk] <;>
      first | trivial | exact he | exact ⟨he, trivial⟩
  have hm := idsOk_mergeTerms (hs e1 h1) (hs e2 h2)
  unfold mkAdd
  generalize hp1 : splitAdd e1 = p1 at hm ⊢
  generalize hp2 : splitAdd e2 = p2 at hm ⊢
  rcases p1 with ⟨ts1, o1⟩; rcases p2 with ⟨ts2, o2⟩
  dsimp only at hm ⊢
  cases heq : mergeTerms ts1 ts2 with
  | nil => trivial
  | cons tc rest =>
    rw [heq] at hm
    cases rest with
    | nil =>
      rcases tc with ⟨t, c⟩
      by_cases h10 : (c == 1 && o1 + o2 == 0) = true
      · simp only [h10, ↓reduceIte]; exact hm.1
      · simp only [h10, Bool.false_eq_true, ↓reduceIte]; exact hm
    | cons _ _ => exact hm

public theorem idsOk_mkShlI {nL nD nP : Nat} {e : SymVal} (amt : UInt8)
    (he : e.idsOk nL nD nP) : (mkShlI e amt).idsOk nL nD nP := by
  unfold mkShlI
  dsimp only
  by_cases ha0 : (amt &&& 63 == 0) = true
  · simp only [ha0, ↓reduceIte]; exact he
  · simp only [ha0, Bool.false_eq_true, ↓reduceIte]
    cases e with
    | imm _ => trivial
    | add ts off =>
      have hbase : ∀ (ts' : List (SymVal × UInt64)), SymVal.termsIdsOk nL nD nP ts' →
          SymVal.idsOk nL nD nP (match ts' with
            | [] => SymVal.imm 0
            | [(t, c)] => if c == 1 then SymVal.shlI t (amt &&& 63)
                else SymVal.shlI (SymVal.add [(t, c)] 0) (amt &&& 63)
            | _ => SymVal.shlI (SymVal.add ts' 0) (amt &&& 63)) := by
        intro ts' hts'
        cases ts' with
        | nil => trivial
        | cons tc rest =>
          cases rest with
          | nil =>
            rcases tc with ⟨t, c⟩
            by_cases hc1 : (c == 1) = true
            · simp only [hc1, ↓reduceIte]; exact hts'.1
            · simp only [hc1, Bool.false_eq_true, ↓reduceIte]; exact hts'
          | cons _ _ => exact hts'
      have hb := hbase ts he
      by_cases hoff : (off == 0) = true
      · simp only [hoff, ↓reduceIte]; exact hb
      · simp only [hoff, Bool.false_eq_true, ↓reduceIte]; exact idsOk_mkAdd hb trivial
    | _ => exact he

public theorem idsOk_mkAndI {nL nD nP : Nat} {e : SymVal} (imm : UInt64)
    (he : e.idsOk nL nD nP) : (mkAndI e imm).idsOk nL nD nP := by
  unfold mkAndI
  by_cases hfull : (imm == 0xffffffffffffffff) = true
  · simp only [hfull, ↓reduceIte]; exact he
  · simp only [hfull, Bool.false_eq_true, ↓reduceIte]
    cases e with
    | imm _ => trivial
    | andI e0 m0 =>
      dsimp only
      by_cases hm : (m0 &&& imm == 0xffffffffffffffff) = true
      · simp only [hm, ↓reduceIte]; exact he
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]; exact he
    | loadRes id bytes | pureRes id bytes =>
      cases bytes with
      | zero => exact he
      | succ b1 =>
        cases b1 with
        | zero =>
          by_cases h1 : (imm &&& 0xff == 0xff) = true <;>
            simp only [h1, Bool.false_eq_true, ↓reduceIte] <;> exact he
        | succ b2 =>
          cases b2 with
          | zero =>
            by_cases h2 : (imm &&& 0xffff == 0xffff) = true <;>
              simp only [h2, Bool.false_eq_true, ↓reduceIte] <;> exact he
          | succ b3 =>
            cases b3 with
            | zero => exact he
            | succ b4 =>
              cases b4 with
              | zero =>
                by_cases h4 : (imm &&& 0xffffffff == 0xffffffff) = true <;>
                  simp only [h4, Bool.false_eq_true, ↓reduceIte] <;> exact he
              | succ _ => exact he
    | cmp _ _ _ _ =>
      by_cases h1 : (imm &&& 1 == 1) = true
      · simp only [h1, ↓reduceIte]; exact he
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]; trivial
    | elim1 _ _ | elim2 _ _ =>
      by_cases h4 : (imm &&& 0xffffffff == 0xffffffff) = true <;>
        simp only [h4, Bool.false_eq_true, ↓reduceIte] <;> exact he
    | _ => exact he

public theorem idsOk_mkCmpI {nL nD nP : Nat} (o : CmpCode) (w : Width) {a : SymVal}
    (imm : UInt64) (ha : a.idsOk nL nD nP) : (mkCmpI o w a imm).idsOk nL nD nP := by
  unfold mkCmpI
  by_cases hw : (w == .w64) = true
  · simp only [hw, ↓reduceIte]
    by_cases h0 : (o == 0 && imm == 0xffffffffffffffff) = true
    · simp only [h0, ↓reduceIte]; exact ⟨ha, trivial⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (o == 1 && imm == 0xffffffffffffffff) = true
      · simp only [h1, ↓reduceIte]; exact ⟨ha, trivial⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (o == 3) = true
        · simp only [h3, ↓reduceIte]
          by_cases hm : (imm == 0xffffffffffffffff) = true
          · simp only [hm, ↓reduceIte]; trivial
          · simp only [hm, Bool.false_eq_true, ↓reduceIte]
            by_cases hz : (imm == 0) = true <;>
              simp only [hz, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨ha, trivial⟩
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          by_cases h4 : (o == 4) = true
          · simp only [h4, ↓reduceIte]
            by_cases hm : (imm == 0xffffffffffffffff) = true
            · simp only [hm, ↓reduceIte]; trivial
            · simp only [hm, Bool.false_eq_true, ↓reduceIte]
              by_cases hz : (imm == 0) = true <;>
                simp only [hz, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨ha, trivial⟩
          · simp only [h4, Bool.false_eq_true, ↓reduceIte]; exact ⟨ha, trivial⟩
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]; exact ⟨ha, trivial⟩

public theorem replayEvents_noStore_mem_eq {f0 : List UInt64} {sp roBase : UInt64} {m0 m1 : Mem 64}
    {l0 d0 p0 l1 d1 p1 : Array UInt64} :
    ∀ {evs : List SymEvent},
      evs.all SymEvent.isNoStore = true →
      replayEvents f0 sp roBase m0 l0 d0 p0 evs = some (m1, l1, d1, p1) →
      m1 = m0
  | [], _, hrep => by
    simp only [replayEvents, Option.some.injEq, Prod.mk.injEq] at hrep
    exact hrep.1.symm
  | ev :: rest, hno, hrep => by
    simp only [List.all_cons, Bool.and_eq_true] at hno
    simp only [replayEvents] at hrep
    have h1 : ∀ {mA lA dA pA},
        replayOneEvent f0 sp roBase m0 l0 d0 p0 ev = some (mA, lA, dA, pA) → mA = m0 := by
      intro mA lA dA pA hro
      cases ev with
      | store _ _ _ => cases hno.1
      | load bytes addr =>
        dsimp only [replayOneEvent] at hro
        cases hml : AVM.memLoad m0 bytes false (evalSym f0 sp l0 d0 p0 addr) (bytesMask bytes) with
        | none => rw [hml] at hro; cases hro
        | some _ => rw [hml] at hro; exact (Prod.mk.inj (Option.some.inj hro)).1.symm
      | div kind a b =>
        dsimp only [replayOneEvent] at hro
        cases hdv : evalDivKind kind (evalSym f0 sp l0 d0 p0 a) (evalSym f0 sp l0 d0 p0 b) with
        | none => rw [hdv] at hro; cases hro
        | some _ => rw [hdv] at hro; exact (Prod.mk.inj (Option.some.inj hro)).1.symm
      | pure1 _ _ | pure2 _ _ | select _ _ _ | umulw _ _ | addc _ _ _ | subb _ _ _ | roAddr _ =>
        dsimp only [replayOneEvent] at hro
        exact (Prod.mk.inj (Option.some.inj hro)).1.symm
    cases hro : replayOneEvent f0 sp roBase m0 l0 d0 p0 ev with
    | none => rw [hro] at hrep; cases hrep
    | some tup =>
      rcases tup with ⟨mA, lA, dA, pA⟩
      rw [hro] at hrep
      exact (replayEvents_noStore_mem_eq hno.2 hrep).trans (h1 hro)

public theorem evalSym_idsOk_zero {f0 : List UInt64} {sp : UInt64} {l d p : Array UInt64}
    {e : SymVal} (h : e.idsOk 0 0 0) :
    evalSym f0 sp l d p e = evalSym f0 sp #[] #[] #[] e :=
  (evalSym_prefix_eq (l1 := #[]) (d1 := #[]) (p1 := #[])
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun _ hi => absurd hi (Nat.not_lt_zero _))).1 e h

public theorem evalSym_push_load {f0 : List UInt64} {sp : UInt64} {l d p : Array UInt64}
    {v : UInt64} {e : SymVal} (h : e.idsOk l.size d.size p.size) :
    evalSym f0 sp (l.push v) d p e = evalSym f0 sp l d p e :=
  (evalSym_prefix_eq (fun _ hi => array_getD_push_of_lt l v 0 hi)
    (fun _ _ => rfl) (fun _ _ => rfl)).1 e h

public theorem evalSym_push_div {f0 : List UInt64} {sp : UInt64} {l d p : Array UInt64}
    {v : UInt64} {e : SymVal} (h : e.idsOk l.size d.size p.size) :
    evalSym f0 sp l (d.push v) p e = evalSym f0 sp l d p e :=
  (evalSym_prefix_eq (fun _ _ => rfl)
    (fun _ hi => array_getD_push_of_lt d v 0 hi) (fun _ _ => rfl)).1 e h

public theorem evalSym_push_pure {f0 : List UInt64} {sp : UInt64} {l d p : Array UInt64}
    {v : UInt64} {e : SymVal} (h : e.idsOk l.size d.size p.size) :
    evalSym f0 sp l d (p.push v) e = evalSym f0 sp l d p e :=
  (evalSym_prefix_eq (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ hi => array_getD_push_of_lt p v 0 hi)).1 e h

public theorem evalSym_push_pure2 {f0 : List UInt64} {sp : UInt64} {l d p : Array UInt64}
    {v0 v1 : UInt64} {e : SymVal} (h : e.idsOk l.size d.size p.size) :
    evalSym f0 sp l d ((p.push v0).push v1) e = evalSym f0 sp l d p e := by
  have h1 := evalSym_push_pure (f0 := f0) (sp := sp) (v := v0) h
  have h2 := evalSym_push_pure (f0 := f0) (sp := sp) (p := p.push v0) (v := v1)
    (SymVal.idsOk_mono (Nat.le_refl _) (Nat.le_refl _) (by simp) e h)
  exact h2.trans h1

end LeanQbe.T.FastInterp.RB64
