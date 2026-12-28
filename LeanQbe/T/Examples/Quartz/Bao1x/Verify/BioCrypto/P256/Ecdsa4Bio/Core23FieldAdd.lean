/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23FieldSubrs
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas

/-!
# Shared Core 2 & 3 Lazy `fe_add` (`Ecdsa4Bio.Core23FieldAdd`)

Verifies `fe_add` (`0x0074`) in `sharedFieldImg` (`0x0008..0x01c0`, identical in `p256_4core_c2`
and `p256_4core_c3`), linking directly to `P256FieldMath.feLazyAdd_spec` with alias-safe
frame-read preconditions (`FrameRead8`) and lifting to `SeqCore.CoreIoExec` for Cores 2 and 3.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

/-! ## 1. Alias-Safe 8-Limb Frame Read Predicate (`FrameRead8`) -/

/-- Alias-safe read view of an 8-limb slot `ws` at `ptr` relative to `(outPtr, oldWs, R)`:
either in-place (`ptr = outPtr ∧ ws = oldWs`) or living inside the untouched frame `R`
(`∃ R', R = WordsAt ptr ws ⋆ R'`). Covers all 5 aliasing patterns (`out,x,y` disjoint, `x=y`,
`out=x`, `out=y`, `out=x=y`). -/
noncomputable def FrameRead8 (outPtr : BitVec 32) (oldWs : List (BitVec 32))
    (R : Mem 32 → Prop) (ptr : BitVec 32) (ws : List (BitVec 32)) : Prop :=
  ws.length = 8 ∧
  ((ptr = outPtr ∧ ws = oldWs) ∨ (∃ R' : Mem 32 → Prop, R = WordsAt ptr ws ⋆ R'))

theorem frameRead8_to_words8In {dm : Mem 32} {outPtr ptr : BitVec 32}
    {oldWs ws : List (BitVec 32)} {R : Mem 32 → Prop}
    (hmem : dm =⋆ WordsAt outPtr oldWs ⋆ R)
    (hs : FrameRead8 outPtr oldWs R ptr ws) : Words8In dm ptr ws := by
  rcases hs with ⟨hlen, ⟨rfl, rfl⟩ | ⟨R', hR⟩⟩
  · exact words8In_of_wordsAt hlen hmem
  · rw [hR] at hmem
    exact words8In_of_wordsAt hlen (by
      change dm =⋆ WordsAt ptr ws ⋆ (WordsAt outPtr oldWs ⋆ R')
      ecancel)

/-! ## 2. Pure Limb Arithmetic Bridge to `feLazyAdd` -/

/-- Single limb add with incoming carry `c ∈ {0, 1}` matching `fe_add` loop body. -/
noncomputable def feAddLimb (a b c : BitVec 32) : BitVec 32 × BitVec 32 :=
  let bc := b + c
  let c1 : BitVec 32 := if bc.ult c then 1#32 else 0#32
  let s := a + bc
  let c2 : BitVec 32 := if s.ult bc then 1#32 else 0#32
  (s, c2 + c1)

theorem feAddLimb_spec (a b c : BitVec 32) (hc : c.toNat ≤ 1) :
    (feAddLimb a b c).1.toNat + 2 ^ 32 * (feAddLimb a b c).2.toNat =
      a.toNat + b.toNat + c.toNat ∧
    (feAddLimb a b c).2.toNat ≤ 1 := by
  dsimp only [feAddLimb]
  have ⟨h1, hc1⟩ := u32_add_carry_spec c b
  rw [BitVec.add_comm] at h1 hc1
  have ⟨h2, hc2⟩ := u32_add_carry_spec (b + c) a
  rw [BitVec.add_comm] at h2 hc2
  generalize (if (b + c).ult c then 1#32 else 0#32) = c1 at h1 hc1 ⊢
  generalize (if (a + (b + c)).ult (b + c) then 1#32 else 0#32) = c2 at h2 hc2 ⊢
  have hltA := a.isLt
  have hltB := b.isLt
  have hsum : (a + (b + c)).toNat + 2 ^ 32 * (c2.toNat + c1.toNat) =
      a.toNat + b.toNat + c.toNat := by omega
  have hc12 : c2.toNat + c1.toNat ≤ 1 := by omega
  have hadd : (c2 + c1).toNat = c2.toNat + c1.toNat := by
    rw [BitVec.toNat_add]; omega
  rw [hadd]
  exact ⟨hsum, hc12⟩

/-- Full 8-limb ripple-carry addition returning `(sumLimbs, carryOut)`. -/
noncomputable def feAdd8Words : List (BitVec 32) → List (BitVec 32) → BitVec 32 →
  List (BitVec 32) × BitVec 32
  | a :: ar, b :: br, c =>
    let (s, c') := feAddLimb a b c
    let (sr, cf) := feAdd8Words ar br c'
    (s :: sr, cf)
  | _, _, c => ([], c)

theorem feAdd8Words_spec (xs ys : List (BitVec 32)) (c : BitVec 32)
    (hx : xs.length = 8) (hy : ys.length = 8) (hc : c.toNat ≤ 1) :
    (feAdd8Words xs ys c).1.length = 8 ∧
    (feAdd8Words xs ys c).2.toNat ≤ 1 ∧
    evalWords32 (feAdd8Words xs ys c).1 + 2 ^ 256 * (feAdd8Words xs ys c).2.toNat =
      evalWords32 xs + evalWords32 ys + c.toNat := by
  suffices hgen : ∀ (n : Nat) (xs ys : List (BitVec 32)) (c : BitVec 32),
      xs.length = n → ys.length = n → c.toNat ≤ 1 →
      (feAdd8Words xs ys c).1.length = n ∧
      (feAdd8Words xs ys c).2.toNat ≤ 1 ∧
      evalWords32 (feAdd8Words xs ys c).1 + 2 ^ (32 * n) * (feAdd8Words xs ys c).2.toNat =
        evalWords32 xs + evalWords32 ys + c.toNat from hgen 8 xs ys c hx hy hc
  intro n
  induction n with
  | zero =>
    intro xs ys c hx hy hc
    match xs, ys, hx, hy with
    | [], [], _, _ =>
      simp only [feAdd8Words, evalWords32_nil, List.length_nil, Nat.mul_zero, Nat.pow_zero,
        Nat.one_mul, Nat.zero_add]
      exact ⟨trivial, hc, trivial⟩
  | succ k ih =>
    intro xs ys c hx hy hc
    cases xs with
    | nil => simp at hx
    | cons a ar =>
      cases ys with
      | nil => simp at hy
      | cons b br =>
        have hxr : ar.length = k := by simp at hx; omega
        have hyr : br.length = k := by simp at hy; omega
        have ⟨h1, hc1⟩ := feAddLimb_spec a b c hc
        have ⟨hlen, hcf, heval⟩ := ih ar br (feAddLimb a b c).2 hxr hyr hc1
        simp only [feAdd8Words, List.length_cons, evalWords32_cons]
        refine ⟨by omega, hcf, ?_⟩
        have hpow : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
        rw [hpow, Nat.mul_assoc]
        omega

theorem feAdd_eq_feLazyAdd (xs ys : List (BitVec 32)) (hx : xs.length = 8) (hy : ys.length = 8) :
    let (us, c) := feAdd8Words xs ys 0#32
    let u7 := us.getD 7 0#32
    let h : BitVec 32 := if (u7 + c).ult c then 1#32 else 0#32
    let k := c + h
    evalWords32 (lazyFoldAddWords (us.getD 0 0#32) (us.getD 1 0#32) (us.getD 2 0#32)
      (us.getD 3 0#32) (us.getD 4 0#32) (us.getD 5 0#32) (us.getD 6 0#32) u7 k) =
      feLazyAdd (evalWords32 xs) (evalWords32 ys) := by
  have ⟨hlen, hc, heval⟩ := feAdd8Words_spec xs ys 0#32 hx hy (by decide)
  generalize hus : feAdd8Words xs ys 0#32 = pair at hlen hc heval ⊢
  rcases pair with ⟨us, c⟩
  match us, hlen with
  | [u0, u1, u2, u3, u4, u5, u6, u7], _ =>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at heval ⊢
    have hltU : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] < 2 ^ 256 := evalWords32_8_lt rfl
    have hltX : evalWords32 xs < 2 ^ 256 := evalWords32_8_lt hx
    have hltY : evalWords32 ys < 2 ^ 256 := evalWords32_8_lt hy
    have hlo : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] / 2 ^ 224 = u7.toNat := by
      have h7 : evalWords32 [u0, u1, u2, u3, u4, u5, u6] < 2 ^ 224 := by
        simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]
        have := u0.isLt; have := u1.isLt; have := u2.isLt; have := u3.isLt
        have := u4.isLt; have := u5.isLt; have := u6.isLt
        omega
      have heq : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] =
          evalWords32 [u0, u1, u2, u3, u4, u5, u6] + 2 ^ 224 * u7.toNat := by
        simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]
        omega
      rw [heq]; omega
    have ⟨hadd7, hh7⟩ := u32_add_carry_spec c u7
    rw [BitVec.add_comm] at hadd7 hh7
    have hsum : evalWords32 xs + evalWords32 ys =
        evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + 2 ^ 256 * c.toNat := by
      simpa using heval.symm
    have hdiv : (evalWords32 xs + evalWords32 ys) / 2 ^ 256 = c.toNat := by omega
    have hmod : (evalWords32 xs + evalWords32 ys) % 2 ^ 256 =
        evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] := by omega
    have hhh : (if (u7 + c).ult c then 1#32 else 0#32).toNat =
        if 2 ^ 32 ≤ u7.toNat + c.toNat then 1 else 0 := by
      have hu7 := (u7 + c).isLt
      by_cases h : (u7 + c).ult c = true
      · simp only [h, ↓reduceIte, BitVec.toNat_ofNat] at hadd7 ⊢
        have hge : 2 ^ 32 ≤ u7.toNat + c.toNat := by omega
        simp [hge]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat] at hadd7 ⊢
        have hlt : ¬ (2 ^ 32 ≤ u7.toNat + c.toNat) := by omega
        simp [hlt]
    have hkNat : (c + if (u7 + c).ult c then 1#32 else 0#32).toNat =
        feLazyAddK (evalWords32 xs) (evalWords32 ys) := by
      rw [BitVec.toNat_add, hhh]
      dsimp only [feLazyAddK]
      rw [hdiv, hmod, hlo]
      have : (if 2 ^ 32 ≤ u7.toNat + c.toNat then 1 else 0) ≤ 1 := by split <;> omega
      omega
    have hkLe : (c + if (u7 + c).ult c then 1#32 else 0#32).toNat ≤ 4 := by
      rw [hkNat]
      have := (feLazyAdd_spec hltX hltY).1
      omega
    rw [evalWords32_lazyFoldAddWords _ _ _ _ _ _ _ _ _ hkLe]
    dsimp only [feLazyAdd]
    rw [hmod, hkNat]

/-! ## 3. Exact `byteStepCT` Spec for `fe_add` (`0x0074`) -/

/-- Constant-time leakage trace of 1 iteration of `feAddLoopBody` + branch. -/
noncomputable def feAddIterLeak (o x y : BitVec 32) (taken : Bool) : LeakTrace 32 :=
  [ .fetch 0x0078#32 2, .load x .W32, .fetch 0x007a#32 2, .load y .W32
  , .fetch 0x007c#32 2, .fetch 0x007e#32 4, .fetch 0x0082#32 2, .fetch 0x0084#32 4
  , .fetch 0x0088#32 2, .store o .W32, .fetch 0x008a#32 2
  , .fetch 0x008c#32 2, .load (x + 4#32) .W32, .fetch 0x008e#32 2, .load (y + 4#32) .W32
  , .fetch 0x0090#32 2, .fetch 0x0092#32 4, .fetch 0x0096#32 2, .fetch 0x0098#32 4
  , .fetch 0x009c#32 2, .store (o + 4#32) .W32, .fetch 0x009e#32 2
  , .fetch 0x00a0#32 2, .fetch 0x00a2#32 2, .fetch 0x00a4#32 2, .fetch 0x00a6#32 2
  , .fetch 0x00a8#32 2, .branch taken ]

/-- Full constant-time leakage trace of `fe_add(outPtr, xPtr, yPtr)` returning to `ra`. -/
noncomputable def feAddLeak (outPtr xPtr yPtr ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x0074#32 2, .fetch 0x0076#32 2 ] ++
  feAddIterLeak outPtr xPtr yPtr true ++
  feAddIterLeak (outPtr + 8#32) (xPtr + 8#32) (yPtr + 8#32) true ++
  feAddIterLeak (outPtr + 16#32) (xPtr + 16#32) (yPtr + 16#32) true ++
  feAddIterLeak (outPtr + 24#32) (xPtr + 24#32) (yPtr + 24#32) false ++
  [ .fetch 0x00aa#32 2, .fetch 0x00ac#32 4, .jump ] ++
  lazyLoad8Leak outPtr 0x00b0#32 ++
  [ .fetch 0x00b0#32 4, .fetch 0x00b4#32 4, .fetch 0x00b8#32 4, .fetch 0x00bc#32 2, .jump ] ++
  lazyFoldAddLeak outPtr ra

private theorem feAddBne_chk :
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 80)
      [(2, ⟨.BNE .a4 .x0 (.int64 (-48))⟩)] = true := by decide +kernel

private theorem feAddJalLoad_chk :
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 82)
      [(4, ⟨.JAL .t2 (.int64 (-82))⟩)] = true := by decide +kernel

private theorem feAddPost2_chk :
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 84)
      [(4, ⟨.ADD .a3 .a2 .t0⟩), (4, ⟨.SLTU .a4 .a3 .t0⟩), (4, ⟨.ADD .a5 .t0 .a4⟩)] = true := by
  decide +kernel

private theorem feAddJFold_chk :
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 90)
      [(2, ⟨.JAL .x0 (.int64 168)⟩)] = true := by decide +kernel

/-- 8-instruction 1-limb step of `feAddLoopBody` keeping `feAddLimb` atomic (zero kernel blowup!).
-/
private theorem feAddLimb_sl {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off : Nat} {tr : LeakTrace 32} {imm : Int64}
    {o x y cIn o0 x0 y0 : BitVec 32} {F : Mem 32 → Prop}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop}
    (ha0 : rf.get .a0 = o) (ha1 : rf.get .a1 = x) (ha2 : rf.get .a2 = y) (ht0 : rf.get .t0 = cIn)
    (hmem : dm =⋆ Eq ((UInt32.ofBitVec o0).At (o + imm.toBitVec.setWidth 32)) ⋆ F)
    (hxMem : ∃ Rx, dm =⋆ Eq ((UInt32.ofBitVec x0).At (x + imm.toBitVec.setWidth 32)) ⋆ Rx)
    (hyMem : ∃ Ry, dm =⋆ Eq ((UInt32.ofBitVec y0).At (y + imm.toBitVec.setWidth 32)) ⋆ Ry)
    (hoAl : isAligned .W32 (o + imm.toBitVec.setWidth 32) = true)
    (hxAl : isAligned .W32 (x + imm.toBitVec.setWidth 32) = true)
    (hyAl : isAligned .W32 (y + imm.toBitVec.setWidth 32) = true)
    (hk : ∀ (rf' : RegFile 32) (dm' : Mem 32),
      (dm' =⋆ Eq ((UInt32.ofBitVec (feAddLimb x0 y0 cIn).1).At (o + imm.toBitVec.setWidth 32)) ⋆
        F) →
      rf'.get .t0 = (feAddLimb x0 y0 cIn).2 →
      (∀ r, r ≠ .a3 → r ≠ .a5 → r ≠ .s0 → r ≠ .t0 → rf'.get r = rf.get r) →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm', csrs⟩, pcAt base (off + 20)⟩,
          tr ++
          [ .fetch (base + BitVec.ofNat 32 off) 2, .load (x + imm.toBitVec.setWidth 32) .W32
          , .fetch (base + BitVec.ofNat 32 (off + 2)) 2, .load (y + imm.toBitVec.setWidth 32) .W32
          , .fetch (base + BitVec.ofNat 32 (off + 4)) 2, .fetch (base + BitVec.ofNat 32 (off + 6)) 4
          , .fetch (base + BitVec.ofNat 32 (off + 10)) 2,
            .fetch (base + BitVec.ofNat 32 (off + 12)) 4
          , .fetch (base + BitVec.ofNat 32 (off + 16)) 2, .store (o + imm.toBitVec.setWidth 32) .W32
          , .fetch (base + BitVec.ofNat 32 (off + 18)) 2 ]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩
      ([ (2, ⟨.LW .a3 ⟨.a1, .int64 imm⟩⟩), (2, ⟨.LW .a5 ⟨.a2, .int64 imm⟩⟩)
       , (2, ⟨.ADD .a5 .a5 .t0⟩), (4, ⟨.SLTU .s0 .a5 .t0⟩)
       , (2, ⟨.ADD .a3 .a3 .a5⟩), (4, ⟨.SLTU .t0 .a3 .a5⟩)
       , (2, ⟨.SW .a3 ⟨.a0, .int64 imm⟩⟩), (2, ⟨.ADD .t0 .t0 .s0⟩) ] ++ rest) Q := by
  obtain ⟨Rx, hxM⟩ := hxMem
  obtain ⟨Ry, hyM⟩ := hyMem
  let bc := y0 + cIn
  let ka : BitVec 32 := if bc.ult cIn then 1#32 else 0#32
  let s := x0 + bc
  let kb : BitVec 32 := if s.ult bc then 1#32 else 0#32
  let cOut := kb + ka
  refine sl_lw (v := x0) (by rw [ha1]; exact hxM) (by rw [ha1]; exact hxAl) fun r1 hr1 => ?_
  refine sl_lw (v := y0) (by rw [hr1]; rget_simp; rw [ha2]; exact hyM)
    (by rw [hr1]; rget_simp; rw [ha2]; exact hyAl) fun r2 hr2 => ?_
  refine sl_add (v := bc) (by rw [hr2, hr1]; rget_simp; rw [ht0]) fun r3 hr3 => ?_
  refine sl_sltu (v := ka) (by rw [hr3, hr2, hr1]; rget_simp; rw [ht0]) fun r4 hr4 => ?_
  refine sl_add (v := s) (by rw [hr4, hr3, hr2, hr1]; rget_simp; rfl) fun r5 hr5 => ?_
  refine sl_sltu (v := kb) (by rw [hr5, hr4, hr3]; rget_simp; rfl) fun r6 hr6 => ?_
  have hoA : r6.get .a0 + imm.toBitVec.setWidth 32 = o + imm.toBitVec.setWidth 32 := by
    rw [hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [ha0]
  refine sl_sw (old := UInt32.ofBitVec o0) (R := F) (by rw [hoA]; exact hmem)
    (by rw [hoA]; exact hoAl) fun d1 hd1 => ?_
  rw [hoA, show r6.get .a3 = s by rw [hr6, hr5]; rget_simp] at hd1
  refine sl_add (v := cOut) (by rw [hr6, hr5, hr4]; rget_simp; rfl) fun r7 hr7 => ?_
  have h1 : rf.get .a1 + imm.toBitVec.setWidth 32 = x + imm.toBitVec.setWidth 32 := by rw [ha1]
  have h2 : r1.get .a2 + imm.toBitVec.setWidth 32 = y + imm.toBitVec.setWidth 32 := by
    rw [hr1]; rget_simp; rw [ha2]
  have hpcEq : off + 2 + 2 + 2 + 4 + 2 + 4 + 2 + 2 = off + 20 := by omega
  have hlk : ((((((((tr ++ [.fetch (base + BitVec.ofNat 32 off) 2,
        .load (rf.get .a1 + imm.toBitVec.setWidth 32) .W32]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2)) 2,
          .load (r1.get .a2 + imm.toBitVec.setWidth 32) .W32]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2 + 2)) 2]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2 + 2 + 2)) 4]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2 + 2 + 2 + 4)) 2]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2 + 2 + 2 + 4 + 2)) 4]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2 + 2 + 2 + 4 + 2 + 4)) 2,
          .store (r6.get .a0 + imm.toBitVec.setWidth 32) .W32]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2 + 2 + 2 + 4 + 2 + 4 + 2)) 2]) =
      tr ++
      [ .fetch (base + BitVec.ofNat 32 off) 2, .load (x + imm.toBitVec.setWidth 32) .W32
      , .fetch (base + BitVec.ofNat 32 (off + 2)) 2, .load (y + imm.toBitVec.setWidth 32) .W32
      , .fetch (base + BitVec.ofNat 32 (off + 4)) 2, .fetch (base + BitVec.ofNat 32 (off + 6)) 4
      , .fetch (base + BitVec.ofNat 32 (off + 10)) 2, .fetch (base + BitVec.ofNat 32 (off + 12)) 4
      , .fetch (base + BitVec.ofNat 32 (off + 16)) 2, .store (o + imm.toBitVec.setWidth 32) .W32
      , .fetch (base + BitVec.ofNat 32 (off + 18)) 2 ] := by
    rw [h1, h2, hoA]
    simp only [Nat.add_assoc, List.append_assoc, List.cons_append, List.nil_append]
  rw [hpcEq, hlk]
  refine hk r7 d1 hd1 (by rw [hr7]; rget_simp; rfl) fun r h3 h5 hs ht => by
    rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1,
      RegFile.get_set_of_ne _ ht.symm, RegFile.get_set_of_ne _ ht.symm,
      RegFile.get_set_of_ne _ h3.symm, RegFile.get_set_of_ne _ hs.symm,
      RegFile.get_set_of_ne _ h5.symm, RegFile.get_set_of_ne _ h5.symm,
      RegFile.get_set_of_ne _ h3.symm]

theorem bv32_ofNat_ne_zero {k : Nat} (hk1 : 1 ≤ k) (hk2 : k < 2 ^ 32) :
    BitVec.ofNat 32 k ≠ 0#32 := fun h => by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2] at this
  omega

theorem bv32_add_neg1_int64 (k : Nat) (hk : 1 ≤ k) :
    BitVec.ofNat 32 k + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (k - 1) := by
  conv => lhs; rw [← Nat.sub_add_cancel hk]
  rw [BitVec.ofNat_add, show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl,
      BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero]

/-- Single iteration of `feAddLoopBody` (`0x0078..0x00a8`) with frame `F` holding any disjoint
read-only operands! -/
private theorem feAddIter_ct {o x y cIn : BitVec 32} {cnt : Nat}
    {o0 o1 x0 x1 y0 y1 : BitVec 32} {F : Mem 32 → Prop}
    (hoAl : isAligned .W32 o = true) (hxAl : isAligned .W32 x = true)
    (hyAl : isAligned .W32 y = true) (hcnt : 1 ≤ cnt ∧ cnt ≤ 4)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (ha0 : rf0.get .a0 = o) (ha1 : rf0.get .a1 = x) (ha2 : rf0.get .a2 = y)
    (ha4 : rf0.get .a4 = BitVec.ofNat 32 cnt) (ht0 : rf0.get .t0 = cIn)
    (hmem : dm0 =⋆ Eq ((UInt32.ofBitVec o0).At o) ⋆ Eq ((UInt32.ofBitVec o1).At (o + 4#32)) ⋆ F)
    (hxF : (x = o ∧ x0 = o0 ∧ x1 = o1) ∨
      ∃ Rx, F = Eq ((UInt32.ofBitVec x0).At x) ⋆ Eq ((UInt32.ofBitVec x1).At (x + 4#32)) ⋆ Rx)
    (hyF : (y = o ∧ y0 = o0 ∧ y1 = o1) ∨
      ∃ Ry, F = Eq ((UInt32.ofBitVec y0).At y) ⋆ Eq ((UInt32.ofBitVec y1).At (y + 4#32)) ⋆ Ry) :
    let (s0, c1) := feAddLimb x0 y0 cIn
    let (s1, c2) := feAddLimb x1 y1 c1
    let taken := decide (cnt - 1 ≠ 0)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedFieldImg 0x0008#32)
      (fun st =>
        st.ms.pc = (if taken then pcAt 0x0008#32 0x70 else pcAt 0x0008#32 0xa2) ∧
        (st.ms.data.dmem =⋆
          Eq ((UInt32.ofBitVec s0).At o) ⋆ Eq ((UInt32.ofBitVec s1).At (o + 4#32)) ⋆ F) ∧
        st.ms.data.regs.get .a0 = o + 8#32 ∧ st.ms.data.regs.get .a1 = x + 8#32 ∧
        st.ms.data.regs.get .a2 = y + 8#32 ∧
        st.ms.data.regs.get .a4 = BitVec.ofNat 32 (cnt - 1) ∧
        st.ms.data.regs.get .t0 = c2 ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧ st.ms.data.regs.get .ra = rf0.get .ra ∧
        st.leak = tr0 ++ feAddIterLeak o x y taken)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x0008#32 0x70⟩, tr0⟩ := by
  have hfit : (0x0008#32 : BitVec 32).toNat + 4 * sharedFieldWords.length ≤ 2 ^ 32 := by
    rw [sharedFieldWords_length]; decide
  have hbodyChk : checkStraightLineBlock Config.rv32imc sharedFieldImg 0x0008#32
      (pcAt 0x0008#32 0x70) feAddLoopBody = true :=
    checkStraightLineBlock_of_halfStream (h0 := 56) hfit (by decide)
      (checkHalfInsnStream_append_left feAddLoop_stream_ok)
  have hbneFd : fetchDecode Config.rv32imc sharedFieldImg 0x0008#32 (pcAt 0x0008#32 0xa0) =
      some (2, ⟨.BNE .a4 .x0 (.int64 (-48))⟩) :=
    fetchDecode_of_halfStream_single (h0 := 80) hfit (by decide) feAddBne_chk
  have h0Eq : ∀ p : BitVec 32, p + (0 : Int64).toBitVec.setWidth 32 = p := fun p => by
    rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  have h4Eq : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  have hx0Mem : ∃ Rx, dm0 =⋆ Eq ((UInt32.ofBitVec x0).At (x + (0 : Int64).toBitVec.setWidth 32)) ⋆
    Rx := by
    rw [h0Eq]
    rcases hxF with ⟨hxEq, hx0Eq, _⟩ | ⟨Rx, hF⟩
    · rw [hxEq, hx0Eq]; exact ⟨_, by ecancel⟩
    · rw [hF] at hmem; exact ⟨_, by ecancel⟩
  have hy0Mem : ∃ Ry, dm0 =⋆ Eq ((UInt32.ofBitVec y0).At (y + (0 : Int64).toBitVec.setWidth 32)) ⋆
    Ry := by
    rw [h0Eq]
    rcases hyF with ⟨hyEq, hy0Eq, _⟩ | ⟨Ry, hF⟩
    · rw [hyEq, hy0Eq]; exact ⟨_, by ecancel⟩
    · rw [hF] at hmem; exact ⟨_, by ecancel⟩
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hbodyChk
    (Q := fun st =>
      st.ms.pc = pcAt 0x0008#32 0xa0 ∧
      (st.ms.data.dmem =⋆
        Eq ((UInt32.ofBitVec (feAddLimb x0 y0 cIn).1).At o) ⋆
        Eq ((UInt32.ofBitVec (feAddLimb x1 y1 (feAddLimb x0 y0 cIn).2).1).At (o + 4#32)) ⋆ F) ∧
      st.ms.data.regs.get .a0 = o + 8#32 ∧ st.ms.data.regs.get .a1 = x + 8#32 ∧
      st.ms.data.regs.get .a2 = y + 8#32 ∧
      st.ms.data.regs.get .a4 = BitVec.ofNat 32 (cnt - 1) ∧
      st.ms.data.regs.get .t0 = (feAddLimb x1 y1 (feAddLimb x0 y0 cIn).2).2 ∧
      st.ms.data.regs.get .sp = rf0.get .sp ∧ st.ms.data.regs.get .ra = rf0.get .ra ∧
      st.leak = tr0 ++ (feAddIterLeak o x y true).take 26) ?_) ?_
  · unfold feAddLoopBody
    refine feAddLimb_sl (imm := 0) (F := Eq ((UInt32.ofBitVec o1).At (o + 4#32)) ⋆ F)
      ha0 ha1 ha2 ht0 (by rw [h0Eq]; ecancel) hx0Mem hy0Mem
      (by rw [h0Eq]; exact hoAl) (by rw [h0Eq]; exact hxAl) (by rw [h0Eq]; exact hyAl)
      fun r1 d1 hd1 ht0_1 hpr1 => ?_
    rw [h0Eq] at hd1
    have hx1Mem : ∃ Rx, d1 =⋆ Eq ((UInt32.ofBitVec x1).At (x + (4 : Int64).toBitVec.setWidth 32)) ⋆
      Rx := by
      rw [h4Eq]
      rcases hxF with ⟨hxEq, _, hx1Eq⟩ | ⟨Rx, hF⟩
      · rw [hxEq, hx1Eq]; exact ⟨_, by ecancel⟩
      · rw [hF] at hd1; exact ⟨_, by ecancel⟩
    have hy1Mem : ∃ Ry, d1 =⋆ Eq ((UInt32.ofBitVec y1).At (y + (4 : Int64).toBitVec.setWidth 32)) ⋆
      Ry := by
      rw [h4Eq]
      rcases hyF with ⟨hyEq, _, hy1Eq⟩ | ⟨Ry, hF⟩
      · rw [hyEq, hy1Eq]; exact ⟨_, by ecancel⟩
      · rw [hF] at hd1; exact ⟨_, by ecancel⟩
    refine feAddLimb_sl (imm := 4)
      (F := Eq ((UInt32.ofBitVec (feAddLimb x0 y0 cIn).1).At o) ⋆ F)
      (by rw [hpr1 .a0 (by decide) (by decide) (by decide) (by decide), ha0])
      (by rw [hpr1 .a1 (by decide) (by decide) (by decide) (by decide), ha1])
      (by rw [hpr1 .a2 (by decide) (by decide) (by decide) (by decide), ha2])
      ht0_1 (by rw [h4Eq]; ecancel) hx1Mem hy1Mem
      (by rw [h4Eq]; exact isAligned_w32_add hoAl 4 (by decide))
      (by rw [h4Eq]; exact isAligned_w32_add hxAl 4 (by decide))
      (by rw [h4Eq]; exact isAligned_w32_add hyAl 4 (by decide))
      fun r2 d2 hd2 ht0_2 hpr2 => ?_
    rw [h4Eq] at hd2
    have hpr : ∀ r, r ≠ .a3 → r ≠ .a5 → r ≠ .s0 → r ≠ .t0 → r2.get r = rf0.get r :=
      fun r h3 h5 hs ht => (hpr2 r h3 h5 hs ht).trans (hpr1 r h3 h5 hs ht)
    refine sl_addi (v := x + 8#32)
      (by rw [hpr .a1 (by decide) (by decide) (by decide) (by decide), ha1]; rfl) fun r3 hr3 => ?_
    refine sl_addi (v := y + 8#32)
      (by
        rw [hr3]; rget_simp; rw [hpr .a2 (by decide) (by decide) (by decide) (by decide), ha2]; rfl)
      fun r4 hr4 => ?_
    refine sl_addi (v := o + 8#32)
      (by
        rw [hr4, hr3]; rget_simp; rw [hpr .a0 (by decide) (by decide) (by decide)
          (by decide), ha0]; rfl)
      fun r5 hr5 => ?_
    refine sl_addi (v := BitVec.ofNat 32 (cnt - 1))
      (by rw [hr5, hr4, hr3]; rget_simp
          rw [hpr .a4 (by decide) (by decide) (by decide) (by decide), ha4]
          exact bv32_add_neg1_int64 cnt hcnt.1)
      fun r6 hr6 => ?_
    refine execStraightLineCT_nil ⟨rfl, (by ecancel),
      (by rw [hr6, hr5]; rget_simp),
      (by rw [hr6, hr5, hr4, hr3]; rget_simp),
      (by rw [hr6, hr5, hr4]; rget_simp),
      (by rw [hr6]; rget_simp),
      (by rw [hr6, hr5, hr4, hr3]; rget_simp; exact ht0_2),
      (by
        rw [hr6, hr5, hr4, hr3]; rget_simp; exact hpr .sp (by decide) (by decide) (by decide)
          (by decide)),
      (by
        rw [hr6, hr5, hr4, hr3]; rget_simp; exact hpr .ra (by decide) (by decide) (by decide)
          (by decide)), ?_⟩
    rw [h0Eq x, h0Eq y, h0Eq o, h4Eq]
    simp only [feAddIterLeak, List.take, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨rfl, hdF, ha0F, ha1F, ha2F, ha4F, ht0F, hspF, hraF, htrF⟩
    refine byteStepCT_bne_step hbneFd (tgtOff := 0x70) (by decide) (by decide) ?_
    have htk : (dF.regs.get .a4 != dF.regs.get .x0) = decide (cnt - 1 ≠ 0) := by
      rw [ha4F, RegFile.get_x0]
      have hlt32 : cnt - 1 < 2 ^ 32 := by omega
      cases hcz : decide (cnt - 1 ≠ 0)
      · have h0 : cnt - 1 = 0 := by simp at hcz; exact hcz
        rw [h0]; rfl
      · have hnz : cnt - 1 ≠ 0 := by simp at hcz; exact hcz
        have hne : BitVec.ofNat 32 (cnt - 1) ≠ 0#32 :=
          bv32_ofNat_ne_zero (by omega) (by omega)
        simp [bne_iff_ne, hne]
    dsimp only
    rw [htk]
    refine .done _ ⟨rfl, hdF, ha0F, ha1F, ha2F, ha4F, ht0F, hspF, hraF, ?_⟩
    dsimp only at htrF ⊢
    rw [htrF]
    cases decide (cnt - 1 ≠ 0) <;>
      (simp only [feAddIterLeak, List.take, List.append_assoc, List.cons_append,
        List.nil_append]; rfl)

private theorem feAdd8Words_of_limbs
    {x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : BitVec 32}
    {p0 p1 p2 p3 p4 p5 p6 p7 : BitVec 32 × BitVec 32}
    (h0 : feAddLimb x0 y0 0#32 = p0) (h1 : feAddLimb x1 y1 p0.2 = p1)
    (h2 : feAddLimb x2 y2 p1.2 = p2) (h3 : feAddLimb x3 y3 p2.2 = p3)
    (h4 : feAddLimb x4 y4 p3.2 = p4) (h5 : feAddLimb x5 y5 p4.2 = p5)
    (h6 : feAddLimb x6 y6 p5.2 = p6) (h7 : feAddLimb x7 y7 p6.2 = p7) :
    feAdd8Words [x0, x1, x2, x3, x4, x5, x6, x7] [y0, y1, y2, y3, y4, y5, y6, y7] 0#32 =
      ([p0.1, p1.1, p2.1, p3.1, p4.1, p5.1, p6.1, p7.1], p7.2) := by
  simp only [feAdd8Words, h0, h1, h2, h3, h4, h5, h6, h7]

/-- **`fe_add` (`0x0074`) Exact CT & Separation Spec (Alias-Safe for all 5 aliasing patterns).** -/
theorem feAdd_ct {outPtr xPtr yPtr ra : BitVec 32}
    {oldWs xs ys : List (BitVec 32)} {R : Mem 32 → Prop}
    (hoAl : isAligned .W32 outPtr = true) (hxAl : isAligned .W32 xPtr = true)
    (hyAl : isAligned .W32 yPtr = true) (hraEven : ra.getLsbD 0 = false)
    (holdLen : oldWs.length = 8)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (ha0 : rf0.get .a0 = outPtr) (ha1 : rf0.get .a1 = xPtr)
    (ha2 : rf0.get .a2 = yPtr) (hra : rf0.get .ra = ra)
    (hmem : dm0 =⋆ WordsAt outPtr oldWs ⋆ R)
    (hxSlot : FrameRead8 outPtr oldWs R xPtr xs)
    (hySlot : FrameRead8 outPtr oldWs R yPtr ys) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedFieldImg 0x0008#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (∃ res : List (BitVec 32), res.length = 8 ∧
          evalWords32 res = feLazyAdd (evalWords32 xs) (evalWords32 ys) ∧
          (st.ms.data.dmem =⋆ WordsAt outPtr res ⋆ R)) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = ra ∧
        st.leak = tr0 ++ feAddLeak outPtr xPtr yPtr ra)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x0008#32 0x6c⟩, tr0⟩ := by
  rcases hxSlot with ⟨hxLen, hxF0⟩
  rcases hySlot with ⟨hyLen, hyF0⟩
  match oldWs, xs, ys, holdLen, hxLen, hyLen with
  | [o0, o1, o2, o3, o4, o5, o6, o7], [x0, x1, x2, x3, x4, x5, x6, x7],
    [y0, y1, y2, y3, y4, y5, y6, y7], _, _, _ =>
    have hfit : (0x0008#32 : BitVec 32).toNat + 4 * sharedFieldWords.length ≤ 2 ^ 32 := by
      rw [sharedFieldWords_length]; decide
    have hinitChk : checkStraightLineBlock Config.rv32imc sharedFieldImg 0x0008#32
        (pcAt 0x0008#32 0x6c) [(2, ⟨.ADDI .t0 .x0 (.int64 0)⟩), (2, ⟨.ADDI .a4 .x0 (.int64 4)⟩)] =
        true :=
      checkStraightLineBlock_of_halfStream (h0 := 54) hfit (by decide) feAddInit_stream_ok
    have hpost1Chk : checkStraightLineBlock Config.rv32imc sharedFieldImg 0x0008#32
        (pcAt 0x0008#32 0xa2) [(2, ⟨.ADDI .a0 .a0 (.int64 (-32))⟩)] = true :=
      checkStraightLineBlock_of_halfStream (h0 := 81) hfit (by decide)
        (checkHalfInsnStream_append_left (b1 :=
          [(2, ⟨.ADDI .a0 .a0 (.int64 (-32))⟩)]) feAddPost_stream_ok)
    have hjalLoad : fetchDecode Config.rv32imc sharedFieldImg 0x0008#32 (pcAt 0x0008#32 0xa4) =
        some (4, ⟨.JAL .t2 (.int64 (-82))⟩) :=
      fetchDecode_of_halfStream_single (h0 := 82) hfit (by decide) feAddJalLoad_chk
    have hpost2Chk : checkStraightLineBlock Config.rv32imc sharedFieldImg 0x0008#32
        (pcAt 0x0008#32 0xa8)
        [(4, ⟨.ADD .a3 .a2 .t0⟩), (4, ⟨.SLTU .a4 .a3 .t0⟩), (4, ⟨.ADD .a5 .t0 .a4⟩)] = true :=
      checkStraightLineBlock_of_halfStream (h0 := 84) hfit (by decide) feAddPost2_chk
    have hjFold : fetchDecode Config.rv32imc sharedFieldImg 0x0008#32 (pcAt 0x0008#32 0xb4) =
        some (2, ⟨.JAL .x0 (.int64 168)⟩) :=
      fetchDecode_of_halfStream_single (h0 := 90) hfit (by decide) feAddJFold_chk
    have hAlAdd : ∀ {p : BitVec 32}, isAligned .W32 p = true →
        ∀ k, k % 4 = 0 → isAligned .W32 (p + BitVec.ofNat 32 k) = true :=
      fun hp k hk => isAligned_w32_add hp k hk
    have hAdd12 : ∀ p : BitVec 32, p + 8#32 + 4#32 = p + 12#32 := fun p => by
      rw [BitVec.add_assoc]; rfl
    have hAdd16 : ∀ p : BitVec 32, p + 8#32 + 8#32 = p + 16#32 := fun p => by
      rw [BitVec.add_assoc]; rfl
    have hAdd20 : ∀ p : BitVec 32, p + 16#32 + 4#32 = p + 20#32 := fun p => by
      rw [BitVec.add_assoc]; rfl
    have hAdd24 : ∀ p : BitVec 32, p + 16#32 + 8#32 = p + 24#32 := fun p => by
      rw [BitVec.add_assoc]; rfl
    have hAdd28 : ∀ p : BitVec 32, p + 24#32 + 4#32 = p + 28#32 := fun p => by
      rw [BitVec.add_assoc]; rfl
    rw [wordsAt8_unfold] at hmem
    -- Helper extracting pair `(w_a, w_b)` at `(p + off, p + off + 4)` from `R = WordsAt p ws ⋆ R'`
    let P0 := Eq ((UInt32.ofBitVec o0).At outPtr)
    let P1 := Eq ((UInt32.ofBitVec o1).At (outPtr + 4#32))
    let P2 := Eq ((UInt32.ofBitVec o2).At (outPtr + 8#32))
    let P3 := Eq ((UInt32.ofBitVec o3).At (outPtr + 12#32))
    let P4 := Eq ((UInt32.ofBitVec o4).At (outPtr + 16#32))
    let P5 := Eq ((UInt32.ofBitVec o5).At (outPtr + 20#32))
    let P6 := Eq ((UInt32.ofBitVec o6).At (outPtr + 24#32))
    let P7 := Eq ((UInt32.ofBitVec o7).At (outPtr + 28#32))
    let PE := Eq (([] : List UInt8).At (outPtr + 32#32))
    obtain ⟨p0, hp0⟩ : ∃ p, feAddLimb x0 y0 0#32 = p := ⟨_, rfl⟩
    obtain ⟨p1, hp1⟩ : ∃ p, feAddLimb x1 y1 p0.2 = p := ⟨_, rfl⟩
    obtain ⟨p2, hp2⟩ : ∃ p, feAddLimb x2 y2 p1.2 = p := ⟨_, rfl⟩
    obtain ⟨p3, hp3⟩ : ∃ p, feAddLimb x3 y3 p2.2 = p := ⟨_, rfl⟩
    obtain ⟨p4, hp4⟩ : ∃ p, feAddLimb x4 y4 p3.2 = p := ⟨_, rfl⟩
    obtain ⟨p5, hp5⟩ : ∃ p, feAddLimb x5 y5 p4.2 = p := ⟨_, rfl⟩
    obtain ⟨p6, hp6⟩ : ∃ p, feAddLimb x6 y6 p5.2 = p := ⟨_, rfl⟩
    obtain ⟨p7, hp7⟩ : ∃ p, feAddLimb x7 y7 p6.2 = p := ⟨_, rfl⟩
    let Q0 := Eq ((UInt32.ofBitVec p0.1).At outPtr)
    let Q1 := Eq ((UInt32.ofBitVec p1.1).At (outPtr + 4#32))
    let Q2 := Eq ((UInt32.ofBitVec p2.1).At (outPtr + 8#32))
    let Q3 := Eq ((UInt32.ofBitVec p3.1).At (outPtr + 12#32))
    let Q4 := Eq ((UInt32.ofBitVec p4.1).At (outPtr + 16#32))
    let Q5 := Eq ((UInt32.ofBitVec p5.1).At (outPtr + 20#32))
    let Q6 := Eq ((UInt32.ofBitVec p6.1).At (outPtr + 24#32))
    let Q7 := Eq ((UInt32.ofBitVec p7.1).At (outPtr + 28#32))
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hinitChk
      (Q := fun st =>
        st.ms.pc = pcAt 0x0008#32 0x70 ∧ st.ms.data.dmem = dm0 ∧
        st.ms.data.regs.get .a0 = outPtr ∧ st.ms.data.regs.get .a1 = xPtr ∧
        st.ms.data.regs.get .a2 = yPtr ∧ st.ms.data.regs.get .a4 = 4#32 ∧
        st.ms.data.regs.get .t0 = 0#32 ∧ st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = ra ∧
        st.leak = tr0 ++ [.fetch 0x0074#32 2, .fetch 0x0076#32 2]) ?_) ?_
    · refine sl_addi (v := 0#32) rfl fun r1 hr1 => ?_
      refine sl_addi (v := 4#32) (by rw [hr1]; rget_simp; rfl) fun r2 hr2 => ?_
      refine execStraightLineCT_nil ⟨rfl, rfl,
        (by rw [hr2, hr1]; rget_simp; exact ha0),
        (by rw [hr2, hr1]; rget_simp; exact ha1),
        (by rw [hr2, hr1]; rget_simp; exact ha2),
        (by rw [hr2]; rget_simp),
        (by rw [hr2, hr1]; rget_simp),
        (by rw [hr2, hr1]; rget_simp),
        (by rw [hr2, hr1]; rget_simp; exact hra),
        by simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
    · rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩
        ⟨rfl, hdm1, ha0_1, ha1_1, ha2_1, ha4_1, ht0_1, hsp_1, hra_1, htr1⟩
      subst hdm1
      -- Iteration 0 (limbs 0, 1; cnt = 4 -> 3)
      let F0 := P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ PE ⋆ R
      have hx0 : (xPtr = outPtr ∧ x0 = o0 ∧ x1 = o1) ∨
          ∃ Rx, F0 = Eq ((UInt32.ofBitVec x0).At xPtr) ⋆
            Eq ((UInt32.ofBitVec x1).At (xPtr + 4#32)) ⋆ Rx := by
        rcases hxF0 with ⟨h1, h2⟩ | ⟨Rx, hR⟩
        · cases h2; exact Or.inl ⟨h1, rfl, rfl⟩
        · right; refine ⟨?_, by dsimp only [F0]; rw [hR, wordsAt8_unfold]; ecancel⟩
      have hy0 : (yPtr = outPtr ∧ y0 = o0 ∧ y1 = o1) ∨
          ∃ Ry, F0 = Eq ((UInt32.ofBitVec y0).At yPtr) ⋆
            Eq ((UInt32.ofBitVec y1).At (yPtr + 4#32)) ⋆ Ry := by
        rcases hyF0 with ⟨h1, h2⟩ | ⟨Ry, hR⟩
        · cases h2; exact Or.inl ⟨h1, rfl, rfl⟩
        · right; refine ⟨?_, by dsimp only [F0]; rw [hR, wordsAt8_unfold]; ecancel⟩
      refine eventually_trans _ _ _ _
        (feAddIter_ct (F := F0) hoAl hxAl hyAl ⟨by decide, by decide⟩ rf1 dm1 cs1 tr1
          ha0_1 ha1_1 ha2_1 ha4_1 ht0_1 (by dsimp only [F0, P2, P3, P4, P5, P6, P7, PE]; ecancel)
          hx0 hy0) ?_
      rintro ⟨⟨⟨rf2, dm2, cs2⟩, pc2⟩, tr2⟩
        ⟨hpc2, hmem2, ha0_2, ha1_2, ha2_2, ha4_2, ht0_2, hsp_2, hra_2, htr2⟩
      change _ =⋆ Eq ((UInt32.ofBitVec (feAddLimb x0 y0 0#32).1).At outPtr) ⋆
        Eq ((UInt32.ofBitVec (feAddLimb x1 y1 (feAddLimb x0 y0 0#32).2).1).At (outPtr + 4#32)) ⋆
          F0 at hmem2
      change rf2.get .t0 = (feAddLimb x1 y1 (feAddLimb x0 y0 0#32).2).2 at ht0_2
      rw [hp0, hp1] at hmem2 ht0_2
      dsimp only at hpc2 ha0_2 ha1_2 ha2_2 ha4_2 hsp_2 hra_2 htr2
      subst hpc2
      -- Iteration 1 (limbs 2, 3; cnt = 3 -> 2)
      let F1 := Q0 ⋆ Q1 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ PE ⋆ R
      have hx1 : (xPtr + 8#32 = outPtr + 8#32 ∧ x2 = o2 ∧ x3 = o3) ∨
          ∃ Rx, F1 = Eq ((UInt32.ofBitVec x2).At (xPtr + 8#32)) ⋆
            Eq ((UInt32.ofBitVec x3).At (xPtr + 8#32 + 4#32)) ⋆ Rx := by
        rcases hxF0 with ⟨h1, h2⟩ | ⟨Rx, hR⟩
        · cases h2; exact Or.inl ⟨congrArg (· + 8#32) h1, rfl, rfl⟩
        · right; refine ⟨?_, by dsimp only [F1]; rw [hR, wordsAt8_unfold, hAdd12 xPtr]; ecancel⟩
      have hy1 : (yPtr + 8#32 = outPtr + 8#32 ∧ y2 = o2 ∧ y3 = o3) ∨
          ∃ Ry, F1 = Eq ((UInt32.ofBitVec y2).At (yPtr + 8#32)) ⋆
            Eq ((UInt32.ofBitVec y3).At (yPtr + 8#32 + 4#32)) ⋆ Ry := by
        rcases hyF0 with ⟨h1, h2⟩ | ⟨Ry, hR⟩
        · cases h2; exact Or.inl ⟨congrArg (· + 8#32) h1, rfl, rfl⟩
        · right; refine ⟨?_, by dsimp only [F1]; rw [hR, wordsAt8_unfold, hAdd12 yPtr]; ecancel⟩
      refine eventually_trans _ _ _ _
        (feAddIter_ct (F := F1) (hAlAdd hoAl 8 (by decide)) (hAlAdd hxAl 8 (by decide))
          (hAlAdd hyAl 8 (by decide)) ⟨by decide, by decide⟩ rf2 dm2 cs2 tr2
          ha0_2 ha1_2 ha2_2 ha4_2 ht0_2
          (by dsimp only [F0, F1, Q0, Q1, P2, P3, P4, P5, P6, P7, PE] at hmem2 ⊢
              rw [hAdd12 outPtr]; ecancel)
          hx1 hy1) ?_
      rintro ⟨⟨⟨rf3, dm3, cs3⟩, pc3⟩, tr3⟩
        ⟨hpc3, hmem3, ha0_3, ha1_3, ha2_3, ha4_3, ht0_3, hsp_3, hra_3, htr3⟩
      change _ =⋆ Eq ((UInt32.ofBitVec (feAddLimb x2 y2 p1.2).1).At (outPtr + 8#32)) ⋆
        Eq ((UInt32.ofBitVec (feAddLimb x3 y3 (feAddLimb x2 y2 p1.2).2).1).At (outPtr + 8#32 +
          4#32)) ⋆ F1 at hmem3
      change rf3.get .t0 = (feAddLimb x3 y3 (feAddLimb x2 y2 p1.2).2).2 at ht0_3
      rw [hp2, hp3] at hmem3 ht0_3
      dsimp only at hpc3 ha0_3 ha1_3 ha2_3 ha4_3 hsp_3 hra_3 htr3
      subst hpc3
      rw [hAdd16 outPtr] at ha0_3
      rw [hAdd16 xPtr] at ha1_3
      rw [hAdd16 yPtr] at ha2_3
      -- Iteration 2 (limbs 4, 5; cnt = 2 -> 1)
      let F2 := Q0 ⋆ Q1 ⋆ Q2 ⋆ Q3 ⋆ P6 ⋆ P7 ⋆ PE ⋆ R
      have hx2 : (xPtr + 16#32 = outPtr + 16#32 ∧ x4 = o4 ∧ x5 = o5) ∨
          ∃ Rx, F2 = Eq ((UInt32.ofBitVec x4).At (xPtr + 16#32)) ⋆
            Eq ((UInt32.ofBitVec x5).At (xPtr + 16#32 + 4#32)) ⋆ Rx := by
        rcases hxF0 with ⟨h1, h2⟩ | ⟨Rx, hR⟩
        · cases h2; exact Or.inl ⟨congrArg (· + 16#32) h1, rfl, rfl⟩
        · right; refine ⟨?_, by dsimp only [F2]; rw [hR, wordsAt8_unfold, hAdd20 xPtr]; ecancel⟩
      have hy2 : (yPtr + 16#32 = outPtr + 16#32 ∧ y4 = o4 ∧ y5 = o5) ∨
          ∃ Ry, F2 = Eq ((UInt32.ofBitVec y4).At (yPtr + 16#32)) ⋆
            Eq ((UInt32.ofBitVec y5).At (yPtr + 16#32 + 4#32)) ⋆ Ry := by
        rcases hyF0 with ⟨h1, h2⟩ | ⟨Ry, hR⟩
        · cases h2; exact Or.inl ⟨congrArg (· + 16#32) h1, rfl, rfl⟩
        · right; refine ⟨?_, by dsimp only [F2]; rw [hR, wordsAt8_unfold, hAdd20 yPtr]; ecancel⟩
      refine eventually_trans _ _ _ _
        (feAddIter_ct (F := F2) (hAlAdd hoAl 16 (by decide)) (hAlAdd hxAl 16 (by decide))
          (hAlAdd hyAl 16 (by decide)) ⟨by decide, by decide⟩ rf3 dm3 cs3 tr3
          ha0_3 ha1_3 ha2_3 ha4_3 ht0_3
          (by dsimp only [F1, F2, Q0, Q1, Q2, Q3, P4, P5, P6, P7, PE] at hmem3 ⊢
              rw [hAdd12 outPtr] at hmem3; rw [hAdd20 outPtr]; ecancel)
          hx2 hy2) ?_
      rintro ⟨⟨⟨rf4, dm4, cs4⟩, pc4⟩, tr4⟩
        ⟨hpc4, hmem4, ha0_4, ha1_4, ha2_4, ha4_4, ht0_4, hsp_4, hra_4, htr4⟩
      change _ =⋆ Eq ((UInt32.ofBitVec (feAddLimb x4 y4 p3.2).1).At (outPtr + 16#32)) ⋆
        Eq ((UInt32.ofBitVec (feAddLimb x5 y5 (feAddLimb x4 y4 p3.2).2).1).At (outPtr + 16#32 +
          4#32)) ⋆ F2 at hmem4
      change rf4.get .t0 = (feAddLimb x5 y5 (feAddLimb x4 y4 p3.2).2).2 at ht0_4
      rw [hp4, hp5] at hmem4 ht0_4
      dsimp only at hpc4 ha0_4 ha1_4 ha2_4 ha4_4 hsp_4 hra_4 htr4
      subst hpc4
      rw [hAdd24 outPtr] at ha0_4
      rw [hAdd24 xPtr] at ha1_4
      rw [hAdd24 yPtr] at ha2_4
      -- Iteration 3 (limbs 6, 7; cnt = 1 -> 0, branch NOT taken -> 0x00aa)
      let F3 := Q0 ⋆ Q1 ⋆ Q2 ⋆ Q3 ⋆ Q4 ⋆ Q5 ⋆ PE ⋆ R
      have hx3 : (xPtr + 24#32 = outPtr + 24#32 ∧ x6 = o6 ∧ x7 = o7) ∨
          ∃ Rx, F3 = Eq ((UInt32.ofBitVec x6).At (xPtr + 24#32)) ⋆
            Eq ((UInt32.ofBitVec x7).At (xPtr + 24#32 + 4#32)) ⋆ Rx := by
        rcases hxF0 with ⟨h1, h2⟩ | ⟨Rx, hR⟩
        · cases h2; exact Or.inl ⟨congrArg (· + 24#32) h1, rfl, rfl⟩
        · right; refine ⟨?_, by dsimp only [F3]; rw [hR, wordsAt8_unfold, hAdd28 xPtr]; ecancel⟩
      have hy3 : (yPtr + 24#32 = outPtr + 24#32 ∧ y6 = o6 ∧ y7 = o7) ∨
          ∃ Ry, F3 = Eq ((UInt32.ofBitVec y6).At (yPtr + 24#32)) ⋆
            Eq ((UInt32.ofBitVec y7).At (yPtr + 24#32 + 4#32)) ⋆ Ry := by
        rcases hyF0 with ⟨h1, h2⟩ | ⟨Ry, hR⟩
        · cases h2; exact Or.inl ⟨congrArg (· + 24#32) h1, rfl, rfl⟩
        · right; refine ⟨?_, by dsimp only [F3]; rw [hR, wordsAt8_unfold, hAdd28 yPtr]; ecancel⟩
      refine eventually_trans _ _ _ _
        (feAddIter_ct (F := F3) (hAlAdd hoAl 24 (by decide)) (hAlAdd hxAl 24 (by decide))
          (hAlAdd hyAl 24 (by decide)) ⟨by decide, by decide⟩ rf4 dm4 cs4 tr4
          ha0_4 ha1_4 ha2_4 ha4_4 ht0_4
          (by dsimp only [F2, F3, Q0, Q1, Q2, Q3, Q4, Q5, P6, P7, PE] at hmem4 ⊢
              rw [hAdd20 outPtr] at hmem4; rw [hAdd28 outPtr]; ecancel)
          hx3 hy3) ?_
      rintro ⟨⟨⟨rf5, dm5, cs5⟩, pc5⟩, tr5⟩
        ⟨hpc5, hmem5, ha0_5, _, _, _, ht0_5, hsp_5, hra_5, htr5⟩
      change _ =⋆ Eq ((UInt32.ofBitVec (feAddLimb x6 y6 p5.2).1).At (outPtr + 24#32)) ⋆
        Eq ((UInt32.ofBitVec (feAddLimb x7 y7 (feAddLimb x6 y6 p5.2).2).1).At (outPtr + 24#32 +
          4#32)) ⋆ F3 at hmem5
      change rf5.get .t0 = (feAddLimb x7 y7 (feAddLimb x6 y6 p5.2).2).2 at ht0_5
      rw [hp6, hp7] at hmem5 ht0_5
      dsimp only at hpc5 ha0_5 hsp_5 hra_5 htr5
      subst hpc5
      let us := [p0.1, p1.1, p2.1, p3.1, p4.1, p5.1, p6.1, p7.1]
      have hdm5 : dm5 =⋆ WordsAt outPtr us ⋆ R := by
        rw [wordsAt8_unfold]
        dsimp only [F3, Q0, Q1, Q2, Q3, Q4, Q5, PE] at hmem5
        rw [hAdd28 outPtr] at hmem5
        ecancel
      have hsub32 : outPtr + 24#32 + 8#32 + (-32 : Int64).toBitVec.setWidth 32 = outPtr := by
        rw [BitVec.add_assoc, BitVec.add_assoc]
        have : (24#32 + (8#32 + (-32 : Int64).toBitVec.setWidth 32)) = 0#32 := by decide
        rw [this, BitVec.add_zero]
      refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hpost1Chk
        (Q := fun st =>
          st.ms.pc = pcAt 0x0008#32 0xa4 ∧ st.ms.data.dmem = dm5 ∧
          st.ms.data.regs.get .a0 = outPtr ∧ st.ms.data.regs.get .t0 = p7.2 ∧
          st.ms.data.regs.get .sp = rf0.get .sp ∧ st.ms.data.regs.get .ra = ra ∧
          st.leak = tr5 ++ [.fetch 0x00aa#32 2]) ?_) ?_
      · refine sl_addi (v := outPtr) (by rw [ha0_5]; exact hsub32) fun r6 hr6 => ?_
        refine execStraightLineCT_nil ⟨rfl, rfl, (by rw [hr6]; rget_simp),
          (by rw [hr6]; rget_simp; exact ht0_5),
          (by rw [hr6]; rget_simp; rw [hsp_5, hsp_4, hsp_3, hsp_2, hsp_1]),
          (by rw [hr6]; rget_simp; rw [hra_5, hra_4, hra_3, hra_2, hra_1]), rfl⟩
      · rintro ⟨⟨⟨rf6, dm6, cs6⟩, pc6⟩, tr6⟩ ⟨rfl, hdm6, ha0_6, ht0_6, hsp_6, hra_6, htr6⟩
        subst hdm6
        refine byteStepCT_jal_step hjalLoad (tgtOff := 0x52) (by decide) (by decide) ?_
        refine eventually_trans _ _ _ _
          (lazyLoad8_ct hoAl (t2 := 0x00b0#32) (by decide) (ws := us) rfl
            (rf6.set .t2 (0x0008#32 + BitVec.ofNat 32 (0xa4 + 4))) dm6 cs6 _
            (by rget_simp; exact ha0_6) (by rget_simp; decide) hdm5) ?_
        rintro ⟨⟨⟨rf7, dm7, cs7⟩, pc7⟩, tr7⟩
          ⟨hpc7, hdm7, hs0, hs1, hgp, htp, h26, h27, ha1_7, ha2_7, ha0_7, hsp_7, hra_7, ht0_7, htr7⟩
        subst hdm7
        dsimp only [us, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some] at hs0 hs1 hgp htp h26 h27 ha1_7 ha2_7
        have hpc7' : pc7 = pcAt 0x0008#32 0xa8 := hpc7
        subst hpc7'
        rw [RegFile.get_set_of_ne _ (by decide)] at hsp_7 hra_7 ht0_7
        let h7 : BitVec 32 := if (p7.1 + p7.2).ult p7.2 then 1#32 else 0#32
        let k7 := p7.2 + h7
        refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hpost2Chk
          (Q := fun st =>
            st.ms.pc = pcAt 0x0008#32 0xb4 ∧ st.ms.data.dmem = dm7 ∧
            st.ms.data.regs.get .s0 = p0.1 ∧ st.ms.data.regs.get .s1 = p1.1 ∧
            st.ms.data.regs.get .gp = p2.1 ∧ st.ms.data.regs.get .tp = p3.1 ∧
            st.ms.data.regs.get .x26 = p4.1 ∧ st.ms.data.regs.get .x27 = p5.1 ∧
            st.ms.data.regs.get .a1 = p6.1 ∧ st.ms.data.regs.get .a2 = p7.1 ∧
            st.ms.data.regs.get .a5 = k7 ∧ st.ms.data.regs.get .a0 = outPtr ∧
            st.ms.data.regs.get .sp = rf0.get .sp ∧ st.ms.data.regs.get .ra = ra ∧
            st.leak = tr7 ++ [.fetch 0x00b0#32 4, .fetch 0x00b4#32 4, .fetch 0x00b8#32 4]) ?_) ?_
        · refine sl_add (v := p7.1 + p7.2) (by rw [ha2_7, ht0_7, ht0_6]) fun r8 hr8 => ?_
          refine sl_sltu (v := h7) (by rw [hr8]; rget_simp; rw [ht0_7, ht0_6]) fun r9 hr9 => ?_
          refine sl_add (v := k7) (by rw [hr9, hr8]; rget_simp; rw [ht0_7, ht0_6]) fun r10 hr10 =>
            ?_
          refine execStraightLineCT_nil ⟨rfl, rfl,
            (by rw [hr10, hr9, hr8]; rget_simp; exact hs0),
            (by rw [hr10, hr9, hr8]; rget_simp; exact hs1),
            (by rw [hr10, hr9, hr8]; rget_simp; exact hgp),
            (by rw [hr10, hr9, hr8]; rget_simp; exact htp),
            (by rw [hr10, hr9, hr8]; rget_simp; exact h26),
            (by rw [hr10, hr9, hr8]; rget_simp; exact h27),
            (by rw [hr10, hr9, hr8]; rget_simp; exact ha1_7),
            (by rw [hr10, hr9, hr8]; rget_simp; exact ha2_7),
            (by rw [hr10]; rget_simp),
            (by rw [hr10, hr9, hr8]; rget_simp; exact ha0_7),
            (by rw [hr10, hr9, hr8]; rget_simp; rw [hsp_7, hsp_6]),
            (by rw [hr10, hr9, hr8]; rget_simp; rw [hra_7, hra_6]),
            by simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
        · rintro ⟨⟨⟨rf8, dm8, cs8⟩, pc8⟩, tr8⟩
            ⟨rfl, hdm8, hs0', hs1', hgp', htp', h26', h27', ha1', ha2', ha5', ha0', hsp', hra',
              htr8⟩
          subst hdm8
          refine byteStepCT_jal_step hjFold (tgtOff := 0x15c) (by decide) (by decide) ?_
          rw [RegFile.set_x0]
          refine eventually_trans _ _ _ _
            (lazyFoldAdd_ct hoAl hraEven (oldWs := us) rfl rf8 dm8 cs8 _ ha0' hra' hdm5) ?_
          rintro stF ⟨hpcF, hmemF, ha0F, hspF, hraF, htrF⟩
          refine .done _ ⟨hpcF, ?_, ha0F, hsp' ▸ hspF, hraF, ?_⟩
          · refine ⟨lazyFoldAddWords p0.1 p1.1 p2.1 p3.1 p4.1 p5.1 p6.1 p7.1 k7, rfl, ?_, ?_⟩
            · have hspec := feAdd_eq_feLazyAdd [x0, x1, x2, x3, x4, x5, x6, x7]
                [y0, y1, y2, y3, y4, y5, y6, y7] rfl rfl
              rw [feAdd8Words_of_limbs hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7] at hspec
              exact hspec
            · rwa [hs0', hs1', hgp', htp', h26', h27', ha1', ha2', ha5'] at hmemF
          · dsimp only at htrF htr8 htr7 htr6 htr5 htr4 htr3 htr2 htr1 ⊢
            rw [htrF, htr8, htr7, htr6, htr5, htr4, htr3, htr2, htr1]
            simp only [feAddLeak, List.append_assoc, List.cons_append, List.nil_append]
            rfl

/-! ## 4. Lifted `CoreIoExec` Contract for Core 2 and Core 3 -/

private theorem feAddIterLeak_fetchPure (o x y : BitVec 32) (t : Bool) :
    ∀ pc ∈ fetchPcsOfLeak (feAddIterLeak o x y t),
      BioFetchPureAt sharedFieldImg 0x0008#32 pc := by
  have hfit : (0x0008#32 : BitVec 32).toNat + 4 * sharedFieldWords.length ≤ 2 ^ 32 := by
    rw [sharedFieldWords_length]; decide
  have h2 := bioFetchPureAt_of_halfStream (h0 := 56) hfit (by decide) feAddLoop_stream_ok
  have hsub : ∀ pc ∈ fetchPcsOfLeak (feAddIterLeak o x y t),
      pc ∈ blockPcs 0x0008#32 (2 * 56) (feAddLoopBody ++ [(2, ⟨.BNE .a4 .x0 (.int64 (-48))⟩)]) := by
    intro pc hm
    simp only [feAddIterLeak, fetchPcsOfLeak, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  exact fun pc hm => h2 pc (hsub pc hm)

theorem feAddLeak_fetchPure (outPtr xPtr yPtr ra : BitVec 32) :
    ∀ pc ∈ fetchPcsOfLeak (feAddLeak outPtr xPtr yPtr ra),
      BioFetchPureAt sharedFieldImg 0x0008#32 pc := by
  have hfit : (0x0008#32 : BitVec 32).toNat + 4 * sharedFieldWords.length ≤ 2 ^ 32 := by
    rw [sharedFieldWords_length]; decide
  have h1 := bioFetchPureAt_of_halfStream (h0 := 54) hfit (by decide) feAddInit_stream_ok
  have h3 := bioFetchPureAt_of_halfStream (h0 := 81) hfit (by decide) feAddPost_stream_ok
  have h4 := bioFetchPureAt_of_halfStream (h0 := 41) hfit (by decide) lazyLoad8_stream_ok
  have h5 := bioFetchPureAt_of_halfStream (h0 := 174) hfit (by decide) lazyFoldAdd_stream_ok
  intro pc hm
  simp only [feAddLeak, fetchPcsOfLeak_append, List.mem_append] at hm
  rcases hm with (((((((hInit | hi0) | hi1) | hi2) | hi3) | hP1) | hLd) | hP2) | hFold
  · simp only [fetchPcsOfLeak, List.mem_cons, List.not_mem_nil, or_false] at hInit
    rcases hInit with rfl | rfl <;> exact h1 _ (by decide)
  · exact feAddIterLeak_fetchPure _ _ _ _ pc hi0
  · exact feAddIterLeak_fetchPure _ _ _ _ pc hi1
  · exact feAddIterLeak_fetchPure _ _ _ _ pc hi2
  · exact feAddIterLeak_fetchPure _ _ _ _ pc hi3
  · simp only [fetchPcsOfLeak, List.mem_cons, List.not_mem_nil, or_false] at hP1
    rcases hP1 with rfl | rfl <;> exact h3 _ (by decide)
  · simp only [lazyLoad8Leak, fetchPcsOfLeak, List.mem_cons, List.not_mem_nil, or_false] at hLd
    rcases hLd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact h4 _ (by decide)
  · simp only [fetchPcsOfLeak, List.mem_cons, List.not_mem_nil, or_false] at hP2
    rcases hP2 with rfl | rfl | rfl | rfl <;> exact h3 _ (by decide)
  · simp only [lazyFoldAddLeak, fetchPcsOfLeak, List.mem_cons, List.not_mem_nil, or_false] at hFold
    rcases hFold with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact h5 _ (by decide)

/-- Constant PC trace of `fe_add` (independent of all limb values and pointers!). -/
noncomputable def feAddPcs : List (BitVec 32) := fetchPcsOfLeak (feAddLeak 0#32 0#32 0#32 0#32)

theorem fetchPcsOfLeak_feAddLeak (o x y ra : BitVec 32) :
    fetchPcsOfLeak (feAddLeak o x y ra) = feAddPcs := by
  simp only [feAddPcs, feAddLeak, feAddIterLeak, lazyLoad8Leak, lazyFoldAddLeak, fetchPcsOfLeak,
    List.cons_append, List.nil_append]

/-- **Shared Core 2 & 3 `CoreIoExec` Contract for `fe_add` (`0x0074`).** -/
theorem feAdd_io {cid : CoreId} {img : ByteArray} {outPtr xPtr yPtr ra : BitVec 32}
    {oldWs xs ys : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hsub : SubImageAt img sharedFieldImg 0#32 0x0008#32)
    (hrel₀ : BioKrakenRelScratch cid img 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0x0008#32 0x6c)
    (hoAl : isAligned .W32 outPtr = true) (hxAl : isAligned .W32 xPtr = true)
    (hyAl : isAligned .W32 yPtr = true) (hraEven : ra.getLsbD 0 = false)
    (holdLen : oldWs.length = 8)
    (ha0 : ks₀.data.regs.get .a0 = outPtr) (ha1 : ks₀.data.regs.get .a1 = xPtr)
    (ha2 : ks₀.data.regs.get .a2 = yPtr) (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ WordsAt outPtr oldWs ⋆ R)
    (hxSlot : FrameRead8 outPtr oldWs R xPtr xs)
    (hySlot : FrameRead8 outPtr oldWs R yPtr ys) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (res : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = feAddPcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] feAddPcs) ∧
      BioKrakenRelScratch cid img 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      res.length = 8 ∧
      evalWords32 res = feLazyAdd (evalWords32 xs) (evalWords32 ys) ∧
      (ks'.data.dmem =⋆ WordsAt outPtr res ⋆ R) ∧
      ks'.data.regs.get .a0 = outPtr ∧
      ks'.data.regs.get .sp = ks₀.data.regs.get .sp ∧
      ks'.data.regs.get .ra = ra ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hev := feAdd_ct hoAl hxAl hyAl hraEven holdLen
    ks₀.data.regs ks₀.data.dmem ks₀.data.csrs [] ha0 ha1 ha2 hra hmem hxSlot hySlot
  have hks : (⟨⟨⟨ks₀.data.regs, ks₀.data.dmem, ks₀.data.csrs⟩, pcAt 0x0008#32 0x6c⟩, []⟩ :
      MachineStateCT 32) = ⟨ks₀, []⟩ := by
    cases ks₀ with | mk d pc => cases d; dsimp only at hpc₀; rw [hpc₀]
  rw [hks] at hev
  let P : MachineState 32 → LeakTrace 32 → Prop := fun ms L =>
    ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
    (∃ res : List (BitVec 32), res.length = 8 ∧
      evalWords32 res = feLazyAdd (evalWords32 xs) (evalWords32 ys) ∧
      (ms.data.dmem =⋆ WordsAt outPtr res ⋆ R)) ∧
    ms.data.regs.get .a0 = outPtr ∧
    ms.data.regs.get .sp = ks₀.data.regs.get .sp ∧
    ms.data.regs.get .ra = ra ∧
    L = feAddLeak outPtr xPtr yPtr ra
  have hev' : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedFieldImg 0x0008#32)
      (fun st => ∃ L, st.leak = [] ++ L ∧
        (∀ pc ∈ fetchPcsOfLeak L, BioFetchPureAt sharedFieldImg 0x0008#32 pc) ∧ P st.ms L)
      ⟨ks₀, []⟩ :=
    eventually_trans _ _ _ _ hev fun st h => .done _
      ⟨feAddLeak outPtr xPtr yPtr ra, h.2.2.2.2.2, feAddLeak_fetchPure outPtr xPtr yPtr ra,
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, rfl⟩⟩
  obtain ⟨L, core', shared', ks', hExec, hrel', ⟨hpc', ⟨res, hrl, hre, hrm⟩, ha0', hsp', hra', rfl⟩,
    hdom', hoff'⟩ := coreIoExec_of_eventually_subimage_fetchPure (P := P) hsub hrel₀ hlocal₀ hev'
  rw [fetchPcsOfLeak_feAddLeak] at hExec
  exact ⟨core', shared', ks', res, hExec, hrel', hpc', hrl, hre, hrm, ha0', hsp', hra', hdom',
    hoff'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
