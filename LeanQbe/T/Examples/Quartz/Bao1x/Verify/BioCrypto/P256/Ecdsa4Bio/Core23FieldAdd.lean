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

private abbrev u32 (v a : BitVec 32) : Mem 32 → Prop := Eq ((UInt32.ofBitVec v).At a)

private theorem wordsAt_cons2_fa (q w0 w1 : BitVec 32) (ws : List (BitVec 32)) :
    WordsAt q (w0 :: w1 :: ws) = u32 w0 q ⋆ u32 w1 (q + 4#32) ⋆ WordsAt (q + 8#32) ws := by
  simp only [WordsAt, u32, BitVec.add_assoc, show (4#32 : BitVec 32) + 4#32 = 8#32 from rfl]
  ac_rfl

private theorem sharedField_fit' :
    (0x0008#32 : BitVec 32).toNat + 4 * sharedFieldWords.length ≤ 2 ^ 32 := by
  rw [sharedFieldWords_length]
  decide

/-! ## 1. Alias-Safe 8-Limb Frame Read Predicate (`FrameRead8`) -/

/-- Alias-safe read view of an 8-limb slot `ws` at `ptr` relative to `(outPtr, oldWs, R)`. -/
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
    exact words8In_of_wordsAt hlen
      (by change dm =⋆ WordsAt ptr ws ⋆ (WordsAt outPtr oldWs ⋆ R'); ecancel)

/-! ## 2. Pure Limb Arithmetic Bridge to `feLazyAdd` -/

/-- Single limb add with incoming carry `c ∈ {0, 1}` matching `fe_add` loop body. -/
noncomputable def feAddLimb (a b c : BitVec 32) : BitVec 32 × BitVec 32 :=
  let bc := b + c; let c1 : BitVec 32 := if bc.ult c then 1#32 else 0#32
  let s := a + bc; let c2 : BitVec 32 := if s.ult bc then 1#32 else 0#32
  (s, c2 + c1)

theorem feAddLimb_spec (a b c : BitVec 32) (hc : c.toNat ≤ 1) :
    (feAddLimb a b c).1.toNat + 2 ^ 32 * (feAddLimb a b c).2.toNat =
      a.toNat + b.toNat + c.toNat ∧ (feAddLimb a b c).2.toNat ≤ 1 := by
  dsimp only [feAddLimb]
  have ⟨h1, hc1⟩ := u32_add_carry_spec c b
  rw [BitVec.add_comm] at h1 hc1
  have ⟨h2, hc2⟩ := u32_add_carry_spec (b + c) a
  rw [BitVec.add_comm] at h2 hc2
  generalize (if (b + c).ult c then 1#32 else 0#32) = c1 at h1 hc1 ⊢
  generalize (if (a + (b + c)).ult (b + c) then 1#32 else 0#32) = c2 at h2 hc2 ⊢
  have := a.isLt
  have := b.isLt
  rw [show (c2 + c1).toNat = c2.toNat + c1.toNat by rw [BitVec.toNat_add]; omega]
  exact ⟨by omega, by omega⟩

/-- Full 8-limb ripple-carry addition returning `(sumLimbs, carryOut)`. -/
noncomputable def feAdd8Words : List (BitVec 32) → List (BitVec 32) → BitVec 32 →
    List (BitVec 32) × BitVec 32
  | a :: ar, b :: br, c =>
    let (s, c') := feAddLimb a b c; let (sr, cf) := feAdd8Words ar br c'; (s :: sr, cf)
  | _, _, c => ([], c)

theorem feAdd8Words_spec (xs ys : List (BitVec 32)) (c : BitVec 32)
    (hx : xs.length = 8) (hy : ys.length = 8) (hc : c.toNat ≤ 1) :
    (feAdd8Words xs ys c).1.length = 8 ∧ (feAdd8Words xs ys c).2.toNat ≤ 1 ∧
    evalWords32 (feAdd8Words xs ys c).1 + 2 ^ 256 * (feAdd8Words xs ys c).2.toNat =
      evalWords32 xs + evalWords32 ys + c.toNat := by
  suffices hgen : ∀ (n : Nat) (xs ys : List (BitVec 32)) (c : BitVec 32),
      xs.length = n → ys.length = n → c.toNat ≤ 1 →
      (feAdd8Words xs ys c).1.length = n ∧ (feAdd8Words xs ys c).2.toNat ≤ 1 ∧
      evalWords32 (feAdd8Words xs ys c).1 + 2 ^ (32 * n) * (feAdd8Words xs ys c).2.toNat =
        evalWords32 xs + evalWords32 ys + c.toNat from hgen 8 xs ys c hx hy hc
  intro n
  induction n with
  | zero =>
    intro xs ys c hx hy hc
    match xs, ys, hx, hy with
    | [], [], _, _ => simpa [feAdd8Words, evalWords32_nil] using hc
  | succ k ih =>
    intro xs ys c hx hy hc
    cases xs with | nil => simp at hx | cons a ar =>
    cases ys with | nil => simp at hy | cons b br =>
    have ⟨h1, hc1⟩ := feAddLimb_spec a b c hc
    have ⟨hlen, hcf, heval⟩ := ih ar br (feAddLimb a b c).2 (by simp at hx; omega)
      (by simp at hy; omega) hc1
    simp only [feAdd8Words, List.length_cons, evalWords32_cons]
    refine ⟨by omega, hcf, ?_⟩
    rw [show 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm], Nat.mul_assoc]; omega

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
    have hltU := evalWords32_8_lt (ws := [u0, u1, u2, u3, u4, u5, u6, u7]) rfl
    have hltX := evalWords32_8_lt hx
    have hltY := evalWords32_8_lt hy
    have hlo : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] / 2 ^ 224 = u7.toNat := by
      have := u0.isLt
      have := u1.isLt
      have := u2.isLt
      have := u3.isLt
      have := u4.isLt
      have := u5.isLt
      have := u6.isLt
      simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]
      omega
    have ⟨hadd7, _⟩ := u32_add_carry_spec c u7
    rw [BitVec.add_comm] at hadd7
    have hsum : evalWords32 xs + evalWords32 ys =
        evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + 2 ^ 256 * c.toNat := by
          simpa using heval.symm
    have hdiv : (evalWords32 xs + evalWords32 ys) / 2 ^ 256 = c.toNat := by omega
    have hmod : (evalWords32 xs + evalWords32 ys) % 2 ^ 256 =
        evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] := by omega
    have hhh : (if (u7 + c).ult c then 1#32 else 0#32).toNat =
        if 2 ^ 32 ≤ u7.toNat + c.toNat then 1 else 0 := by
      have hu7 := (u7 + c).isLt
      by_cases h : (u7 + c).ult c = true <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat] at hadd7 ⊢
      · simp [show 2 ^ 32 ≤ u7.toNat + c.toNat by omega]
      · simp [show ¬(2 ^ 32 ≤ u7.toNat + c.toNat) by omega]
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

private theorem feAdd_sub_chks :
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 80)
      [(2, ⟨.BNE .a4 .x0 (.int64 (-48))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 82)
      [(4, ⟨.JAL .t2 (.int64 (-82))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 84)
      [(4, ⟨.ADD .a3 .a2 .t0⟩), (4, ⟨.SLTU .a4 .a3 .t0⟩), (4, ⟨.ADD .a5 .t0 .a4⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 90)
      [(2, ⟨.JAL .x0 (.int64 168)⟩)] = true := by
  repeat' (first | apply And.intro | decide +kernel)

/-- 8-instruction 1-limb step of `feAddLoopBody` keeping `feAddLimb` atomic. -/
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
      (∀ r, (r ≠ .a3 ∧ r ≠ .a5 ∧ r ≠ .s0 ∧ r ≠ .t0) → rf'.get r = rf.get r) →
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
  refine sl_lw (v := x0) (by rw [ha1]; exact hxM) (by rw [ha1]; exact hxAl) fun r1 hr1 => ?_
  rw [ha1]
  have ha2_1 : r1.get .a2 = y := by
    rw [hr1]
    rget_simp
    exact ha2
  refine sl_lw (v := y0) (by rw [ha2_1]; exact hyM) (by rw [ha2_1]; exact hyAl) fun r2 hr2 => ?_
  rw [ha2_1]
  refine sl_add (v := bc) (by rw [hr2, hr1]; rget_simp; rw [ht0]) fun r3 hr3 => ?_
  refine sl_sltu (v := ka) (by rw [hr3, hr2, hr1]; rget_simp; rw [ht0]) fun r4 hr4 => ?_
  refine sl_add (v := s) (by rw [hr4, hr3, hr2, hr1]; rget_simp; rfl) fun r5 hr5 => ?_
  refine sl_sltu (v := kb) (by rw [hr5, hr4, hr3]; rget_simp; rfl) fun r6 hr6 => ?_
  have ha0_6 : r6.get .a0 = o := by
    rw [hr6, hr5, hr4, hr3, hr2, hr1]
    rget_simp
    exact ha0
  refine sl_sw (old := UInt32.ofBitVec o0) (R := F) (by rw [ha0_6]; exact hmem)
    (by rw [ha0_6]; exact hoAl) fun d1 hd1 => ?_
  rw [ha0_6, show r6.get .a3 = s by rw [hr6, hr5]; rget_simp] at hd1
  rw [ha0_6]
  refine sl_add (v := kb + ka) (by rw [hr6, hr5, hr4]; rget_simp) fun r7 hr7 => ?_
  simp only [Nat.add_assoc, List.append_assoc, List.cons_append, List.nil_append]
  refine hk r7 d1 hd1 (by rw [hr7]; rget_simp; rfl) fun r ⟨h3, h5, hs, ht⟩ => by
    rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1, RegFile.get_set_of_ne _ ht.symm,
      RegFile.get_set_of_ne _ ht.symm, RegFile.get_set_of_ne _ h3.symm,
      RegFile.get_set_of_ne _ hs.symm, RegFile.get_set_of_ne _ h5.symm,
      RegFile.get_set_of_ne _ h5.symm, RegFile.get_set_of_ne _ h3.symm]

theorem bv32_ofNat_ne_zero {k : Nat} (hk1 : 1 ≤ k) (hk2 : k < 2 ^ 32) :
    BitVec.ofNat 32 k ≠ 0#32 := fun h => by
  have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2] at this
  omega

theorem bv32_add_neg1_int64 (k : Nat) (hk : 1 ≤ k) :
    BitVec.ofNat 32 k + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (k - 1) := by
  conv => lhs; rw [← Nat.sub_add_cancel hk]
  rw [BitVec.ofNat_add, show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl,
    BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero]

/-- Single iteration of `feAddLoopBody` (`0x0078..0x00a8`). -/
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
    let (s0, c1) := feAddLimb x0 y0 cIn; let (s1, c2) := feAddLimb x1 y1 c1
    let taken := decide (cnt - 1 ≠ 0)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedFieldImg 0x0008#32)
      (fun st =>
        st.ms.pc = (if taken then pcAt 0x0008#32 0x70 else pcAt 0x0008#32 0xa2) ∧
        (st.ms.data.dmem =⋆
          Eq ((UInt32.ofBitVec s0).At o) ⋆ Eq ((UInt32.ofBitVec s1).At (o + 4#32)) ⋆ F) ∧
        st.ms.data.regs.get .a0 = o + 8#32 ∧ st.ms.data.regs.get .a1 = x + 8#32 ∧
        st.ms.data.regs.get .a2 = y + 8#32 ∧ st.ms.data.regs.get .a4 = BitVec.ofNat 32 (cnt - 1) ∧
        st.ms.data.regs.get .t0 = c2 ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧ st.ms.data.regs.get .ra = rf0.get .ra ∧
        st.leak = tr0 ++ feAddIterLeak o x y taken)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x0008#32 0x70⟩, tr0⟩ := by
  have hbodyChk := checkStraightLineBlock_of_halfStream (h0 := 56) sharedField_fit' (by decide)
    (checkHalfInsnStream_append_left feAddLoop_stream_ok)
  have hbneFd := fetchDecode_of_halfStream_single (h0 := 80) sharedField_fit' (by decide)
    feAdd_sub_chks.1
  have h0Eq : ∀ p : BitVec 32, p + (0 : Int64).toBitVec.setWidth 32 = p :=
    fun p => BitVec.add_zero p
  have h4Eq : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  have hx0Mem : ∃ Rx, dm0 =⋆ Eq ((UInt32.ofBitVec x0).At (x + (0 : Int64).toBitVec.setWidth 32)) ⋆
      Rx := by
    rw [h0Eq]
    rcases hxF with ⟨h1, h2, _⟩ | ⟨Rx, hF⟩
    · rw [h1, h2]
      exact ⟨_, by ecancel⟩
    · rw [hF] at hmem
      exact ⟨_, by ecancel⟩
  have hy0Mem : ∃ Ry, dm0 =⋆ Eq ((UInt32.ofBitVec y0).At (y + (0 : Int64).toBitVec.setWidth 32)) ⋆
      Ry := by
    rw [h0Eq]
    rcases hyF with ⟨h1, h2, _⟩ | ⟨Ry, hF⟩
    · rw [h1, h2]
      exact ⟨_, by ecancel⟩
    · rw [hF] at hmem
      exact ⟨_, by ecancel⟩
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hbodyChk
    (Q := fun st =>
      st.ms.pc = pcAt 0x0008#32 0xa0 ∧
      (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec (feAddLimb x0 y0 cIn).1).At o) ⋆
        Eq ((UInt32.ofBitVec (feAddLimb x1 y1 (feAddLimb x0 y0 cIn).2).1).At (o + 4#32)) ⋆ F) ∧
      st.ms.data.regs.get .a0 = o + 8#32 ∧ st.ms.data.regs.get .a1 = x + 8#32 ∧
      st.ms.data.regs.get .a2 = y + 8#32 ∧ st.ms.data.regs.get .a4 = BitVec.ofNat 32 (cnt - 1) ∧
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
      rcases hxF with ⟨h1, _, h2⟩ | ⟨Rx, hF⟩
      · rw [h1, h2]
        exact ⟨_, by ecancel⟩
      · rw [hF] at hd1
        exact ⟨_, by ecancel⟩
    have hy1Mem : ∃ Ry, d1 =⋆ Eq ((UInt32.ofBitVec y1).At (y + (4 : Int64).toBitVec.setWidth 32)) ⋆
        Ry := by
      rw [h4Eq]
      rcases hyF with ⟨h1, _, h2⟩ | ⟨Ry, hF⟩
      · rw [h1, h2]
        exact ⟨_, by ecancel⟩
      · rw [hF] at hd1
        exact ⟨_, by ecancel⟩
    refine feAddLimb_sl (imm := 4) (F := Eq ((UInt32.ofBitVec (feAddLimb x0 y0 cIn).1).At o) ⋆ F)
      (by rw [hpr1 .a0 (by decide), ha0]) (by rw [hpr1 .a1 (by decide), ha1])
      (by rw [hpr1 .a2 (by decide), ha2]) ht0_1 (by rw [h4Eq]; ecancel) hx1Mem hy1Mem
      (by rw [h4Eq]; exact isAligned_w32_add hoAl 4 (by decide))
      (by rw [h4Eq]; exact isAligned_w32_add hxAl 4 (by decide))
      (by rw [h4Eq]; exact isAligned_w32_add hyAl 4 (by decide)) fun r2 d2 hd2 ht0_2 hpr2 => ?_
    rw [h4Eq] at hd2
    have hpr : ∀ r, (r ≠ .a3 ∧ r ≠ .a5 ∧ r ≠ .s0 ∧ r ≠ .t0) → r2.get r = rf0.get r :=
      fun r h => (hpr2 r h).trans (hpr1 r h)
    refine sl_addi (v := x + 8#32) (by rw [hpr .a1 (by decide), ha1]; rfl) fun r3 hr3 => ?_
    refine sl_addi (v := y + 8#32) (by rw [hr3]; rget_simp; rw [hpr .a2 (by decide), ha2]; rfl)
      fun r4 hr4 => ?_
    refine sl_addi (v := o + 8#32)
      (by rw [hr4, hr3]; rget_simp; rw [hpr .a0 (by decide), ha0]; rfl) fun r5 hr5 => ?_
    refine sl_addi (v := BitVec.ofNat 32 (cnt - 1))
      (by rw [hr5, hr4, hr3]; rget_simp; rw [hpr .a4 (by decide), ha4]
          exact bv32_add_neg1_int64 cnt hcnt.1) fun r6 hr6 => ?_
    refine execStraightLineCT_nil ⟨rfl, (by ecancel),
      (by rw [hr6, hr5]; rget_simp), (by rw [hr6, hr5, hr4, hr3]; rget_simp),
      (by rw [hr6, hr5, hr4]; rget_simp), (by rw [hr6]; rget_simp),
      (by rw [hr6, hr5, hr4, hr3]; rget_simp; exact ht0_2),
      (by rw [hr6, hr5, hr4, hr3]; rget_simp; exact hpr .sp (by decide)),
      (by rw [hr6, hr5, hr4, hr3]; rget_simp; exact hpr .ra (by decide)), ?_⟩
    rw [h0Eq x, h0Eq y, h0Eq o, h4Eq]
    simp only [feAddIterLeak, List.take, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨rfl, hdF, ha0F, ha1F, ha2F, ha4F, ht0F, hspF, hraF, htrF⟩
    refine byteStepCT_bne_step hbneFd (tgtOff := 0x70) (by decide) (by decide) ?_
    dsimp only
    rw [show (dF.regs.get .a4 != dF.regs.get .x0) = decide (cnt - 1 ≠ 0) by
      rw [ha4F, RegFile.get_x0]; cases hcz : decide (cnt - 1 ≠ 0)
      · rw [show cnt - 1 = 0 by simp at hcz; exact hcz]; rfl
      · have hnz : cnt - 1 ≠ 0 := by simp at hcz; exact hcz
        have := hcnt.1; have := hcnt.2
        exact bne_iff_ne.mpr (bv32_ofNat_ne_zero (by omega) (by omega))]
    refine .done _ ⟨rfl, hdF, ha0F, ha1F, ha2F, ha4F, ht0F, hspF, hraF, by
      dsimp only at htrF ⊢; rw [htrF]
      cases decide (cnt - 1 ≠ 0) <;>
        (simp only [feAddIterLeak, List.take, List.append_assoc, List.cons_append,
          List.nil_append]; rfl)⟩

private noncomputable def feAddLoopLeak (o x y : BitVec 32) : Nat → LeakTrace 32
  | 0 => feAddIterLeak o x y false
  | k + 1 => feAddIterLeak o x y true ++ feAddLoopLeak (o + 8#32) (x + 8#32) (y + 8#32) k

private theorem feAddLoop_ct (m : Nat) (hm : m < 4) :
    ∀ {o x y cIn : BitVec 32} {oldWs xs ys : List (BitVec 32)} {R : Mem 32 → Prop},
      isAligned .W32 o = true → isAligned .W32 x = true → isAligned .W32 y = true →
      oldWs.length = 2 * (m + 1) → xs.length = 2 * (m + 1) → ys.length = 2 * (m + 1) →
      ∀ (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32),
      rf0.get .a0 = o → rf0.get .a1 = x → rf0.get .a2 = y →
      rf0.get .a4 = BitVec.ofNat 32 (m + 1) → rf0.get .t0 = cIn →
      (dm0 =⋆ WordsAt o oldWs ⋆ R) →
      ((x = o ∧ xs = oldWs) ∨ ∃ Rx, R = WordsAt x xs ⋆ Rx) →
      ((y = o ∧ ys = oldWs) ∨ ∃ Ry, R = WordsAt y ys ⋆ Ry) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedFieldImg 0x0008#32)
        (fun st =>
          st.ms.pc = pcAt 0x0008#32 0xa2 ∧
          (st.ms.data.dmem =⋆ WordsAt o (feAdd8Words xs ys cIn).1 ⋆ R) ∧
          st.ms.data.regs.get .a0 = o + BitVec.ofNat 32 (8 * (m + 1)) ∧
          st.ms.data.regs.get .t0 = (feAdd8Words xs ys cIn).2 ∧
          st.ms.data.regs.get .sp = rf0.get .sp ∧ st.ms.data.regs.get .ra = rf0.get .ra ∧
          st.leak = tr0 ++ feAddLoopLeak o x y m)
        ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x0008#32 0x70⟩, tr0⟩ := by
  induction m with
  | zero =>
    intro o x y cIn oldWs xs ys R hoAl hxAl hyAl hoL hxL hyL rf0 dm0 csrs0 tr0
      ha0 ha1 ha2 ha4 ht0 hmem hxF hyF
    match oldWs, xs, ys, hoL, hxL, hyL with
    | [o0, o1], [x0, x1], [y0, y1], _, _, _ =>
      rw [wordsAt_cons2_fa] at hmem
      refine eventually_trans _ _ _ _
        (feAddIter_ct (x0 := x0) (x1 := x1) (y0 := y0) (y1 := y1)
          (F := WordsAt (o + 8#32) [] ⋆ R) hoAl hxAl hyAl ⟨by decide, by decide⟩
          rf0 dm0 csrs0 tr0 ha0 ha1 ha2 ha4 ht0 (by ecancel)
          (by
            rcases hxF with ⟨h1, h2⟩ | ⟨Rx, hR⟩
            · cases h2
              exact Or.inl ⟨h1, rfl, rfl⟩
            · right
              exact ⟨_, by rw [hR, wordsAt_cons2_fa]; ecancel⟩)
          (by
            rcases hyF with ⟨h1, h2⟩ | ⟨Ry, hR⟩
            · cases h2
              exact Or.inl ⟨h1, rfl, rfl⟩
            · right
              exact ⟨_, by rw [hR, wordsAt_cons2_fa]; ecancel⟩)) ?_
      rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hd1, ha0_1, _, _, _, ht0_1, hsp_1, hra_1, htr1⟩
      dsimp only at hpc1 hd1 ha0_1 ht0_1 hsp_1 hra_1 htr1
      exact .done _ ⟨hpc1, by simp only [feAdd8Words, wordsAt_cons2_fa]; ecancel,
        ha0_1, ht0_1, hsp_1, hra_1, htr1⟩
  | succ k ih =>
    intro o x y cIn oldWs xs ys R hoAl hxAl hyAl hoL hxL hyL rf0 dm0 csrs0 tr0
      ha0 ha1 ha2 ha4 ht0 hmem hxF hyF
    match oldWs, xs, ys, hoL, hxL, hyL with
    | o0 :: o1 :: oRest, x0 :: x1 :: xRest, y0 :: y1 :: yRest, hoL, hxL, hyL =>
      have hoRL : oRest.length = 2 * (k + 1) := by
        simp at hoL
        omega
      have hxRL : xRest.length = 2 * (k + 1) := by
        simp at hxL
        omega
      have hyRL : yRest.length = 2 * (k + 1) := by
        simp at hyL
        omega
      rw [wordsAt_cons2_fa] at hmem
      refine eventually_trans _ _ _ _
        (feAddIter_ct (x0 := x0) (x1 := x1) (y0 := y0) (y1 := y1)
          (F := WordsAt (o + 8#32) oRest ⋆ R) hoAl hxAl hyAl ⟨by omega, by omega⟩
          rf0 dm0 csrs0 tr0 ha0 ha1 ha2 ha4 ht0 (by ecancel)
          (by
            rcases hxF with ⟨h1, h2⟩ | ⟨Rx, hR⟩
            · cases h2
              exact Or.inl ⟨h1, rfl, rfl⟩
            · right
              exact ⟨_, by rw [hR, wordsAt_cons2_fa]; ecancel⟩)
          (by
            rcases hyF with ⟨h1, h2⟩ | ⟨Ry, hR⟩
            · cases h2
              exact Or.inl ⟨h1, rfl, rfl⟩
            · right
              exact ⟨_, by rw [hR, wordsAt_cons2_fa]; ecancel⟩)) ?_
      rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩
        ⟨hpc1, hd1, ha0_1, ha1_1, ha2_1, ha4_1, ht0_1, hsp_1, hra_1, htr1⟩
      dsimp only at hpc1 hd1 ha0_1 ha1_1 ha2_1 ha4_1 ht0_1 hsp_1 hra_1 htr1
      have htk : decide (k + 1 + 1 - 1 ≠ 0) = true := by simp
      rw [htk] at hpc1 htr1
      subst hpc1
      let p0 := feAddLimb x0 y0 cIn
      let p1 := feAddLimb x1 y1 p0.2
      refine eventually_trans _ _ _ _
        (ih (by omega) (isAligned_w32_add hoAl 8 (by decide))
          (isAligned_w32_add hxAl 8 (by decide)) (isAligned_w32_add hyAl 8 (by decide))
          hoRL hxRL hyRL rf1 dm1 cs1 tr1 ha0_1 ha1_1 ha2_1 (by simpa using ha4_1) ht0_1
          (R := u32 p0.1 o ⋆ u32 p1.1 (o + 4#32) ⋆ R) (by ecancel)
          (by
            rcases hxF with ⟨h1, h2⟩ | ⟨Rx, hR⟩
            · cases h2
              exact Or.inl ⟨congrArg (· + 8#32) h1, rfl⟩
            · right
              exact ⟨_, by rw [hR, wordsAt_cons2_fa]; ecancel⟩)
          (by
            rcases hyF with ⟨h1, h2⟩ | ⟨Ry, hR⟩
            · cases h2
              exact Or.inl ⟨congrArg (· + 8#32) h1, rfl⟩
            · right
              exact ⟨_, by rw [hR, wordsAt_cons2_fa]; ecancel⟩)) ?_
      rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨hpcF, hdF, ha0F, ht0F, hspF, hraF, htrF⟩
      have hstep : (feAdd8Words (x0 :: x1 :: xRest) (y0 :: y1 :: yRest) cIn).1 =
          p0.1 :: p1.1 :: (feAdd8Words xRest yRest p1.2).1 := rfl
      refine .done _ ⟨hpcF, by rw [hstep, wordsAt_cons2_fa]; ecancel,
        by
          rw [ha0F, BitVec.add_assoc, show (8#32 : BitVec 32) = BitVec.ofNat 32 8 from rfl,
            ← BitVec.ofNat_add, show 8 + 8 * (k + 1) = 8 * (k + 1 + 1) by omega],
        ht0F, hspF.trans hsp_1, hraF.trans hra_1,
        by rw [htrF, htr1, feAddLoopLeak, List.append_assoc]⟩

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
  have hinitChk := checkStraightLineBlock_of_halfStream (h0 := 54) sharedField_fit' (by decide)
    feAddInit_stream_ok
  have hpost1Chk := checkStraightLineBlock_of_halfStream (h0 := 81) sharedField_fit' (by decide)
    (checkHalfInsnStream_append_left (b1 := [(2, ⟨.ADDI .a0 .a0 (.int64 (-32))⟩)])
      feAddPost_stream_ok)
  have hjalLoad := fetchDecode_of_halfStream_single (h0 := 82) sharedField_fit' (by decide)
    feAdd_sub_chks.2.1
  have hpost2Chk := checkStraightLineBlock_of_halfStream (h0 := 84) sharedField_fit' (by decide)
    feAdd_sub_chks.2.2.1
  have hjFold := fetchDecode_of_halfStream_single (h0 := 90) sharedField_fit' (by decide)
    feAdd_sub_chks.2.2.2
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
      (by rw [hr2, hr1]; rget_simp; exact ha0), (by rw [hr2, hr1]; rget_simp; exact ha1),
      (by rw [hr2, hr1]; rget_simp; exact ha2), (by rw [hr2]; rget_simp),
      (by rw [hr2, hr1]; rget_simp), (by rw [hr2, hr1]; rget_simp),
      (by rw [hr2, hr1]; rget_simp; exact hra),
      by simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
  · rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩
      ⟨rfl, rfl, ha0_1, ha1_1, ha2_1, ha4_1, ht0_1, hsp_1, hra_1, htr1⟩
    refine eventually_trans _ _ _ _
      (feAddLoop_ct 3 (by decide) hoAl hxAl hyAl holdLen hxLen hyLen rf1 dm1 cs1 tr1
        ha0_1 ha1_1 ha2_1 ha4_1 ht0_1 hmem hxF0 hyF0) ?_
    rintro ⟨⟨⟨rf5, dm5, cs5⟩, pc5⟩, tr5⟩ ⟨rfl, hdm5, ha0_5, ht0_5, hsp_5, hra_5, htr5⟩
    let us := (feAdd8Words xs ys 0#32).1
    let c7 := (feAdd8Words xs ys 0#32).2
    have husL : us.length = 8 := (feAdd8Words_spec xs ys 0#32 hxLen hyLen (by decide)).1
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hpost1Chk
      (Q := fun st =>
        st.ms.pc = pcAt 0x0008#32 0xa4 ∧ st.ms.data.dmem = dm5 ∧ st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .t0 = c7 ∧ st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = ra ∧ st.leak = tr5 ++ [.fetch 0x00aa#32 2]) ?_) ?_
    · refine sl_addi (v := outPtr) (by
        rw [ha0_5, BitVec.add_assoc,
          show (BitVec.ofNat 32 (8 * (3 + 1)) + (-32 : Int64).toBitVec.setWidth 32) = 0#32 by
            decide, BitVec.add_zero]) fun r6 hr6 => ?_
      refine execStraightLineCT_nil ⟨rfl, rfl, (by rw [hr6]; rget_simp),
        (by rw [hr6]; rget_simp; exact ht0_5),
        (by rw [hr6]; rget_simp; exact hsp_5.trans hsp_1),
        (by rw [hr6]; rget_simp; exact hra_5.trans hra_1), rfl⟩
    · rintro ⟨⟨⟨rf6, dm6, cs6⟩, pc6⟩, tr6⟩ ⟨rfl, rfl, ha0_6, ht0_6, hsp_6, hra_6, htr6⟩
      refine byteStepCT_jal_step hjalLoad (tgtOff := 0x52) (by decide) (by decide) ?_
      refine eventually_trans _ _ _ _
        (lazyLoad8_ct hoAl (t2 := 0x00b0#32) (by decide) husL
          (rf6.set .t2 (0x0008#32 + BitVec.ofNat 32 (0xa4 + 4))) dm6 cs6 _
          (by rget_simp; exact ha0_6) (by rget_simp; decide) hdm5) ?_
      rintro ⟨⟨⟨rf7, dm7, cs7⟩, pc7⟩, tr7⟩
        ⟨hpc7, rfl, hs0, hs1, hgp, htp, h26, h27, ha1_7, ha2_7, ha0_7, hsp_7, hra_7, ht0_7, htr7⟩
      have hpc7' : pc7 = pcAt 0x0008#32 0xa8 := hpc7
      subst hpc7'
      rw [RegFile.get_set_of_ne _ (by decide)] at hsp_7 hra_7 ht0_7
      let u7 := us.getD 7 0#32
      let h7 : BitVec 32 := if (u7 + c7).ult c7 then 1#32 else 0#32
      let k7 := c7 + h7
      refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hpost2Chk
        (Q := fun st =>
          st.ms.pc = pcAt 0x0008#32 0xb4 ∧ st.ms.data.dmem = dm7 ∧
          st.ms.data.regs.get .s0 = us.getD 0 0#32 ∧ st.ms.data.regs.get .s1 = us.getD 1 0#32 ∧
          st.ms.data.regs.get .gp = us.getD 2 0#32 ∧ st.ms.data.regs.get .tp = us.getD 3 0#32 ∧
          st.ms.data.regs.get .x26 = us.getD 4 0#32 ∧ st.ms.data.regs.get .x27 = us.getD 5 0#32 ∧
          st.ms.data.regs.get .a1 = us.getD 6 0#32 ∧ st.ms.data.regs.get .a2 = u7 ∧
          st.ms.data.regs.get .a5 = k7 ∧ st.ms.data.regs.get .a0 = outPtr ∧
          st.ms.data.regs.get .sp = rf0.get .sp ∧ st.ms.data.regs.get .ra = ra ∧
          st.leak = tr7 ++ [.fetch 0x00b0#32 4, .fetch 0x00b4#32 4, .fetch 0x00b8#32 4]) ?_) ?_
      · refine sl_add (v := u7 + c7) (by rw [ha2_7, ht0_7, ht0_6]) fun r8 hr8 => ?_
        refine sl_sltu (v := h7) (by rw [hr8]; rget_simp; rw [ht0_7, ht0_6]) fun r9 hr9 => ?_
        refine sl_add (v := k7) (by rw [hr9, hr8]; rget_simp; rw [ht0_7, ht0_6]) fun r10 hr10 => ?_
        refine execStraightLineCT_nil ⟨rfl, rfl,
          (by rw [hr10, hr9, hr8]; rget_simp; exact hs0),
          (by rw [hr10, hr9, hr8]; rget_simp; exact hs1),
          (by rw [hr10, hr9, hr8]; rget_simp; exact hgp),
          (by rw [hr10, hr9, hr8]; rget_simp; exact htp),
          (by rw [hr10, hr9, hr8]; rget_simp; exact h26),
          (by rw [hr10, hr9, hr8]; rget_simp; exact h27),
          (by rw [hr10, hr9, hr8]; rget_simp; exact ha1_7),
          (by rw [hr10, hr9, hr8]; rget_simp; exact ha2_7), (by rw [hr10]; rget_simp),
          (by rw [hr10, hr9, hr8]; rget_simp; exact ha0_7),
          (by rw [hr10, hr9, hr8]; rget_simp; rw [hsp_7, hsp_6]),
          (by rw [hr10, hr9, hr8]; rget_simp; rw [hra_7, hra_6]),
          by simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
      · rintro ⟨⟨⟨rf8, dm8, cs8⟩, pc8⟩, tr8⟩
          ⟨rfl, rfl, hs0', hs1', hgp', htp', h26', h27', ha1', ha2', ha5', ha0', hsp', hra', htr8⟩
        refine byteStepCT_jal_step hjFold (tgtOff := 0x15c) (by decide) (by decide) ?_
        rw [RegFile.set_x0]
        refine eventually_trans _ _ _ _
          (lazyFoldAdd_ct hoAl hraEven (oldWs := us) husL rf8 dm8 cs8 _ ha0' hra' hdm5) ?_
        rintro stF ⟨hpcF, hmemF, ha0F, hspF, hraF, htrF⟩
        refine .done _ ⟨hpcF, ⟨lazyFoldAddWords (us.getD 0 0#32) (us.getD 1 0#32)
            (us.getD 2 0#32) (us.getD 3 0#32) (us.getD 4 0#32) (us.getD 5 0#32)
            (us.getD 6 0#32) u7 k7, rfl, feAdd_eq_feLazyAdd xs ys hxLen hyLen,
          by rwa [hs0', hs1', hgp', htp', h26', h27', ha1', ha2', ha5'] at hmemF⟩,
          ha0F, hsp' ▸ hspF, hraF, by
            dsimp only at htrF htr8 htr7 htr6 htr5 htr1 ⊢
            rw [htrF, htr8, htr7, htr6, htr5, htr1]
            simp only [feAddLeak, feAddLoopLeak, BitVec.add_assoc,
              show (8#32 : BitVec 32) + 8#32 = 16#32 from rfl,
              List.append_assoc, List.cons_append, List.nil_append]
            rfl⟩

/-! ## 4. Lifted `CoreIoExec` Contract for Core 2 and Core 3 -/

/-- Constant PC trace of `fe_add` (independent of all limb values and pointers!). -/
noncomputable def feAddPcs : List (BitVec 32) := fetchPcsOfLeak (feAddLeak 0#32 0#32 0#32 0#32)

theorem fetchPcsOfLeak_feAddLeak (o x y ra : BitVec 32) :
    fetchPcsOfLeak (feAddLeak o x y ra) = feAddPcs := by
  simp only [feAddPcs, feAddLeak, feAddIterLeak, lazyLoad8Leak, lazyFoldAddLeak, fetchPcsOfLeak,
    List.cons_append, List.nil_append]

private theorem pure_of_5 {xs a b c d e : List (BitVec 32)}
    (ha : ∀ pc ∈ a, BioFetchPureAt sharedFieldImg 0x0008#32 pc)
    (hb : ∀ pc ∈ b, BioFetchPureAt sharedFieldImg 0x0008#32 pc)
    (hc : ∀ pc ∈ c, BioFetchPureAt sharedFieldImg 0x0008#32 pc)
    (hd : ∀ pc ∈ d, BioFetchPureAt sharedFieldImg 0x0008#32 pc)
    (he : ∀ pc ∈ e, BioFetchPureAt sharedFieldImg 0x0008#32 pc)
    (hsub : xs.all (fun pc => pc ∈ a || pc ∈ b || pc ∈ c || pc ∈ d || pc ∈ e) = true) :
    ∀ pc ∈ xs, BioFetchPureAt sharedFieldImg 0x0008#32 pc := fun pc hm => by
  have h := (List.all_eq_true.mp hsub) pc hm
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (((h | h) | h) | h) | h
  · exact ha pc h
  · exact hb pc h
  · exact hc pc h
  · exact hd pc h
  · exact he pc h

theorem feAddLeak_fetchPure (outPtr xPtr yPtr ra : BitVec 32) :
    ∀ pc ∈ fetchPcsOfLeak (feAddLeak outPtr xPtr yPtr ra),
      BioFetchPureAt sharedFieldImg 0x0008#32 pc := by
  rw [fetchPcsOfLeak_feAddLeak]
  exact pure_of_5
    (bioFetchPureAt_of_halfStream (h0 := 54) sharedField_fit' (by decide) feAddInit_stream_ok)
    (bioFetchPureAt_of_halfStream (h0 := 56) sharedField_fit' (by decide) feAddLoop_stream_ok)
    (bioFetchPureAt_of_halfStream (h0 := 81) sharedField_fit' (by decide) feAddPost_stream_ok)
    (bioFetchPureAt_of_halfStream (h0 := 41) sharedField_fit' (by decide) lazyLoad8_stream_ok)
    (bioFetchPureAt_of_halfStream (h0 := 174) sharedField_fit' (by decide) lazyFoldAdd_stream_ok)
    (by decide +kernel)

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
  have hev := feAdd_ct hoAl hxAl hyAl hraEven holdLen ks₀.data.regs ks₀.data.dmem ks₀.data.csrs []
    ha0 ha1 ha2 hra hmem hxSlot hySlot
  have hks : (⟨⟨⟨ks₀.data.regs, ks₀.data.dmem, ks₀.data.csrs⟩, pcAt 0x0008#32 0x6c⟩, []⟩ :
      MachineStateCT 32) = ⟨ks₀, []⟩ := by
    cases ks₀ with | mk d pc => cases d; dsimp only at hpc₀; rw [hpc₀]
  rw [hks] at hev
  let P : MachineState 32 → LeakTrace 32 → Prop := fun ms L =>
    ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
    (∃ res : List (BitVec 32), res.length = 8 ∧
      evalWords32 res = feLazyAdd (evalWords32 xs) (evalWords32 ys) ∧
      (ms.data.dmem =⋆ WordsAt outPtr res ⋆ R)) ∧
    ms.data.regs.get .a0 = outPtr ∧ ms.data.regs.get .sp = ks₀.data.regs.get .sp ∧
    ms.data.regs.get .ra = ra ∧ L = feAddLeak outPtr xPtr yPtr ra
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
