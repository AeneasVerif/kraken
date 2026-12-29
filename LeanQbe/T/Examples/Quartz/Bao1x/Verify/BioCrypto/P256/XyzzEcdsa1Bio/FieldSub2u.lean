/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.FieldBasic
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Lazy P-256 Fused Subtraction `fe_sub_2u` (`P256.XyzzEcdsa1Bio.FieldSub2u`)

Exact alias-safe `XyzzRun` contract and mod-`p256` correctness for `fe_sub_2u` (`0x04a4`,
`235` steps): computes `out ≡ a - b - 2*c (mod p256)` (`out < 2^256`) in a single pass
followed by a tail jump to `.Llazy_fold_sub_fifo` (`0x045e`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

noncomputable def feSub2uInitSteps : List (Nat × XyzzFastOp) :=
  [ (2, .addi .x5 .x0 0#32), (2, .addi .x6 .x0 0#32), (2, .addi .x9 .x0 8#32) ]

noncomputable def feSub2uBodySteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x14 .x11 0#32), (2, .lw .x15 .x12 0#32)
  , (4, .sltu .x7 .x14 .x5), (4, .sub .x14 .x14 .x5)
  , (4, .sltu .x5 .x14 .x15), (4, .sub .x14 .x14 .x15)
  , (2, .add .x5 .x5 .x7), (2, .lw .x15 .x13 0#32)
  , (4, .srli .x7 .x15 31), (4, .slli .x15 .x15 1), (4, .or_ .x15 .x15 .x6)
  , (4, .sltu .x6 .x14 .x15), (4, .sub .x3 .x14 .x15)
  , (2, .fifoPush 0 .x3), (2, .add .x5 .x5 .x6), (2, .add .x6 .x0 .x7)
  , (2, .addi .x11 .x11 4#32), (2, .addi .x12 .x12 4#32), (2, .addi .x13 .x13 4#32)
  , (2, .addi .x9 .x9 0xffffffff#32) ]

noncomputable def feSub2uTailSteps : List (Nat × XyzzFastOp) :=
  [ (2, .add .x5 .x5 .x6), (4, .sltu .x14 .x3 .x5), (4, .add .x15 .x5 .x14) ]

private theorem feSub2uInit_chk : checkXyzzBlock 0x04a4 feSub2uInitSteps = true := by decide +kernel
private theorem feSub2uBody_chk : checkXyzzBlock 0x04aa feSub2uBodySteps = true := by decide +kernel
private theorem feSub2u_bne_chk :
    checkXyzzStep 0x04e4 2 (.bne .x9 .x0 0xffffffc6#32) = true := by decide +kernel
private theorem feSub2uTail_chk : checkXyzzBlock 0x04e6 feSub2uTailSteps = true := by decide +kernel
private theorem feSub2u_j_chk :
    checkXyzzStep 0x04f0 2 (.jal .x0 0xffffff6e#32) = true := by decide +kernel

/-- Exact PC trace of `fe_sub_2u` (`0x04a4`, `235` steps). -/
noncomputable def feSub2uPcs : List (BitVec 32) :=
  blockPcs 0x04a4 feSub2uInitSteps ++
  (List.range 8).flatMap (fun _ => blockPcs 0x04aa feSub2uBodySteps ++ [0x04e4#32]) ++
  blockPcs 0x04e6 feSub2uTailSteps ++ [0x04f0#32] ++ lazyFoldSubPcs

/-- Exact per-iteration CT observation list of `fe_sub_2u`. -/
noncomputable def feSub2uIterObs (a b c : BitVec 32) (i : Nat) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  [ { pc := 0x04aa#32
      memClass := classifyXyzzMemAccess (some (false, a + BitVec.ofNat 32 (4 * i), 4))
      status := some .stepped }
  , { pc := 0x04ac#32
      memClass := classifyXyzzMemAccess (some (false, b + BitVec.ofNat 32 (4 * i), 4))
      status := some .stepped }
  , ns 0x04ae#32, ns 0x04b2#32, ns 0x04b6#32, ns 0x04ba#32, ns 0x04be#32
  , { pc := 0x04c0#32
      memClass := classifyXyzzMemAccess (some (false, c + BitVec.ofNat 32 (4 * i), 4))
      status := some .stepped }
  , ns 0x04c2#32, ns 0x04c6#32, ns 0x04ca#32, ns 0x04ce#32, ns 0x04d2#32
  , ns 0x04d6#32, ns 0x04d8#32, ns 0x04da#32, ns 0x04dc#32, ns 0x04de#32
  , ns 0x04e0#32, ns 0x04e2#32, ns 0x04e4#32 ]

/-- Exact classified CT observation trace of `fe_sub_2u` (`0x04a4`). -/
noncomputable def feSub2uObs (dst a b c : BitVec 32) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  [ns 0x04a4#32, ns 0x04a6#32, ns 0x04a8#32] ++
  (List.range 8).flatMap (feSub2uIterObs a b c) ++
  [ns 0x04e6#32, ns 0x04e8#32, ns 0x04ec#32, ns 0x04f0#32] ++ lazyFoldSubObs dst

private theorem nat_two_mul_or_one (n : Nat) : (2 * n) ||| 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
    have h1 : Nat.testBit 1 (k + 1) = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have : 1 < 2 ^ (k + 1) := by
        have := Nat.le_self_pow (Nat.succ_ne_zero k) 2
        omega
      rw [Nat.div_eq_of_lt this]
      rfl
    rw [h1, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    rw [show (2 * n) / 2 = n by omega, show (2 * n + 1) / 2 = n by omega]

private theorem bv32_shl1_or_bit (u cin : BitVec 32) (hcin : cin.toNat ≤ 1) :
    ((u <<< 1) ||| cin).toNat + (u >>> 31).toNat * 2 ^ 32 = 2 * u.toNat + cin.toNat ∧
    (u >>> 31).toNat ≤ 1 := by
  have hsh : (u <<< 1).toNat = (u.toNat * 2) % 2 ^ 32 := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hcases : cin = 0#32 ∨ cin = 1#32 := by
    rcases (by omega : cin.toNat = 0 ∨ cin.toNat = 1) with h0 | h1
    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    · exact Or.inr (BitVec.eq_of_toNat_eq h1)
  have h1 : ((u <<< 1) ||| cin).toNat = (u.toNat * 2) % 2 ^ 32 + cin.toNat := by
    rcases hcases with rfl | rfl
    · simp [BitVec.or_zero, hsh]
    · rw [BitVec.toNat_or, hsh, show (1#32 : BitVec 32).toNat = 1 by decide]
      have hev : u.toNat * 2 % 2 ^ 32 = 2 * (u.toNat % 2 ^ 31) := by omega
      rw [hev, nat_two_mul_or_one]
  have hhi : (u >>> 31).toNat = u.toNat / 2 ^ 31 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hu := u.isLt
  rw [h1, hhi]
  constructor <;> omega

private noncomputable def feSub2uLoopAux :
    List (BitVec 32) → List (BitVec 32) → List (BitVec 32) → BitVec 32 → BitVec 32 →
    List (BitVec 32) × BitVec 32 × BitVec 32
  | a :: as, b :: bs, c :: cs, bin, ucin =>
    let br1 : BitVec 32 := if a < bin then 1#32 else 0#32
    let d1 := a - bin
    let br2 : BitVec 32 := if d1 < b then 1#32 else 0#32
    let d2 := d1 - b
    let b12 := br2 + br1
    let uhi := c >>> 31
    let u2 := (c <<< 1) ||| ucin
    let br3 : BitVec 32 := if d2 < u2 then 1#32 else 0#32
    let d := d2 - u2
    let res := feSub2uLoopAux as bs cs (b12 + br3) uhi
    (d :: res.1, res.2.1, res.2.2)
  | _, _, _, bin, ucin => ([], bin, ucin)

private theorem feSub2uLoopAux_spec :
    ∀ (as bs cs : List (BitVec 32)) (bin ucin : BitVec 32),
      as.length = bs.length → as.length = cs.length →
      bin.toNat ≤ 2 → ucin.toNat ≤ 1 →
      let r := feSub2uLoopAux as bs cs bin ucin
      r.1.length = as.length ∧ r.2.1.toNat ≤ 2 ∧ r.2.2.toNat ≤ 1 ∧
      xyzzWordsVal r.1 + xyzzWordsVal bs + 2 * xyzzWordsVal cs + bin.toNat + ucin.toNat =
        xyzzWordsVal as + (r.2.1.toNat + r.2.2.toNat) * 2 ^ (32 * as.length)
  | [], [], [], bin, ucin, _, _, hbin, hucin => by
    simp [feSub2uLoopAux, xyzzWordsVal, hbin, hucin]
  | a :: as, b :: bs, c :: cs, bin, ucin, hlab, hlac, hbin, hucin => by
    simp only [feSub2uLoopAux, List.length_cons] at hlab hlac ⊢
    let br1 : BitVec 32 := if a < bin then 1#32 else 0#32
    let d1 := a - bin
    let br2 : BitVec 32 := if d1 < b then 1#32 else 0#32
    let d2 := d1 - b
    let b12 := br2 + br1
    let uhi := c >>> 31
    let u2 := (c <<< 1) ||| ucin
    let br3 : BitVec 32 := if d2 < u2 then 1#32 else 0#32
    let d := d2 - u2
    have h1 := bv32_sub_borrow a bin
    have h2 := bv32_sub_borrow d1 b
    have h3 := bv32_sub_borrow d2 u2
    have hu := bv32_shl1_or_bit c ucin hucin
    have hbr1 : br1.toNat = if a < bin then 1 else 0 := by dsimp [br1]; split <;> rfl
    have hbr2 : br2.toNat = if d1 < b then 1 else 0 := by dsimp [br2]; split <;> rfl
    have hbr3 : br3.toNat = if d2 < u2 then 1 else 0 := by dsimp [br3]; split <;> rfl
    have h1' : d1.toNat + bin.toNat = a.toNat + br1.toNat * 2 ^ 32 := by rw [hbr1]; exact h1
    have h2' : d2.toNat + b.toNat = d1.toNat + br2.toNat * 2 ^ 32 := by rw [hbr2]; exact h2
    have h3' : d.toNat + u2.toNat = d2.toNat + br3.toNat * 2 ^ 32 := by rw [hbr3]; exact h3
    have hsum1 : d.toNat + b.toNat + 2 * c.toNat + bin.toNat + ucin.toNat =
        a.toNat + (br2.toNat + br1.toNat + br3.toNat + uhi.toNat) * 2 ^ 32 := by
      have hu' : u2.toNat + uhi.toNat * 2 ^ 32 = 2 * c.toNat + ucin.toNat := hu.1
      clear h1 h2 h3 hbr1 hbr2 hbr3 hu
      omega
    have hbOutLe : br2.toNat + br1.toNat + br3.toNat ≤ 2 := by
      have ha := a.isLt; have hb := b.isLt; have hd := d.isLt; have hc := c.isLt
      have hu' : u2.toNat + uhi.toNat * 2 ^ 32 = 2 * c.toNat + ucin.toNat := hu.1
      have hbr1L : br1.toNat ≤ 1 := by rw [hbr1]; split <;> omega
      have hbr2L : br2.toNat ≤ 1 := by rw [hbr2]; split <;> omega
      have hbr3L : br3.toNat ≤ 1 := by rw [hbr3]; split <;> omega
      have : d.toNat + b.toNat + u2.toNat + bin.toNat =
          a.toNat + (br2.toNat + br1.toNat + br3.toNat) * 2 ^ 32 := by
        clear h1 h2 h3 hbr1 hbr2 hbr3 hu hu'; omega
      have hu2 := u2.isLt
      omega
    have hbOutEq : (b12 + br3).toNat = br2.toNat + br1.toNat + br3.toNat := by
      have hbr1L : br1.toNat ≤ 1 := by rw [hbr1]; split <;> omega
      have hbr2L : br2.toNat ≤ 1 := by rw [hbr2]; split <;> omega
      have h12 : b12.toNat = br2.toNat + br1.toNat := by
        simp only [b12, BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      simp only [BitVec.toNat_add, h12]; exact Nat.mod_eq_of_lt (by omega)
    have ih := feSub2uLoopAux_spec as bs cs (b12 + br3) uhi (Nat.succ.inj hlab) (Nat.succ.inj hlac)
      (by omega) hu.2
    dsimp only at ih ⊢
    refine ⟨congrArg Nat.succ ih.1, ih.2.1, ih.2.2.1, ?_⟩
    simp only [xyzzWordsVal]
    rw [show 2 ^ (32 * (as.length + 1)) = 2 ^ 32 * 2 ^ (32 * as.length) by
      rw [show 32 * (as.length + 1) = 32 + 32 * as.length by omega, Nat.pow_add]]
    have ihEq := ih.2.2.2; rw [hbOutEq] at ihEq
    have h1z : (xyzzWordsVal (feSub2uLoopAux as bs cs (b12 + br3) uhi).1 : Int) +
        (xyzzWordsVal bs : Int) + 2 * (xyzzWordsVal cs : Int) +
        ((br2.toNat : Int) + (br1.toNat : Int) + (br3.toNat : Int)) + (uhi.toNat : Int) =
        (xyzzWordsVal as : Int) +
        (((feSub2uLoopAux as bs cs (b12 + br3) uhi).2.1.toNat : Int) +
         ((feSub2uLoopAux as bs cs (b12 + br3) uhi).2.2.toNat : Int)) *
          (2 ^ (32 * as.length) : Int) := by
      have h' : (xyzzWordsVal (feSub2uLoopAux as bs cs (b12 + br3) uhi).1 : Int) +
          (xyzzWordsVal bs : Int) + 2 * (xyzzWordsVal cs : Int) +
          ((br2.toNat + br1.toNat + br3.toNat : Nat) : Int) + (uhi.toNat : Int) =
          (xyzzWordsVal as : Int) +
          (((feSub2uLoopAux as bs cs (b12 + br3) uhi).2.1.toNat +
            (feSub2uLoopAux as bs cs (b12 + br3) uhi).2.2.toNat : Nat) : Int) *
            (2 ^ (32 * as.length) : Int) := by exact_mod_cast ihEq
      simpa only [Int.natCast_add] using h'
    have h2z : (d.toNat : Int) + (b.toNat : Int) + 2 * (c.toNat : Int) + (bin.toNat : Int) +
        (ucin.toNat : Int) =
        (a.toNat : Int) + ((br2.toNat : Int) + (br1.toNat : Int) + (br3.toNat : Int) +
          (uhi.toNat : Int)) * (2 ^ 32 : Int) := by
      have h' : (d.toNat : Int) + (b.toNat : Int) + 2 * (c.toNat : Int) + (bin.toNat : Int) +
          (ucin.toNat : Int) =
          (a.toNat : Int) + ((br2.toNat + br1.toNat + br3.toNat + uhi.toNat : Nat) : Int) *
            (2 ^ 32 : Int) := by exact_mod_cast hsum1
      simpa only [Int.natCast_add] using h'
    exact_mod_cast (show (d.toNat : Int) + (2 ^ 32 : Int) *
        (xyzzWordsVal (feSub2uLoopAux as bs cs (b12 + br3) uhi).1 : Int) +
        ((b.toNat : Int) + (2 ^ 32 : Int) * (xyzzWordsVal bs : Int)) +
        2 * ((c.toNat : Int) + (2 ^ 32 : Int) * (xyzzWordsVal cs : Int)) +
        (bin.toNat : Int) + (ucin.toNat : Int) =
        (a.toNat : Int) + (2 ^ 32 : Int) * (xyzzWordsVal as : Int) +
        (((feSub2uLoopAux as bs cs (b12 + br3) uhi).2.1.toNat : Int) +
         ((feSub2uLoopAux as bs cs (b12 + br3) uhi).2.2.toNat : Int)) *
          ((2 ^ 32 : Int) * (2 ^ (32 * as.length) : Int)) by grind)

private theorem feSub2uLoopAux_append (as bs cs : List (BitVec 32)) (a b c bin ucin : BitVec 32)
    (hlab : as.length = bs.length) (hlac : as.length = cs.length) :
    let r := feSub2uLoopAux as bs cs bin ucin
    let br1 : BitVec 32 := if a < r.2.1 then 1#32 else 0#32
    let d1 := a - r.2.1
    let br2 : BitVec 32 := if d1 < b then 1#32 else 0#32
    let d2 := d1 - b
    let u2 := (c <<< 1) ||| r.2.2
    let br3 : BitVec 32 := if d2 < u2 then 1#32 else 0#32
    let d := d2 - u2
    feSub2uLoopAux (as ++ [a]) (bs ++ [b]) (cs ++ [c]) bin ucin =
      (r.1 ++ [d], (br2 + br1) + br3, c >>> 31) := by
  induction as generalizing bs cs bin ucin with
  | nil =>
    cases bs with | cons _ _ => simp at hlab | nil =>
    cases cs with | cons _ _ => simp at hlac | nil => rfl
  | cons x xs ih =>
    cases bs with | nil => simp at hlab | cons y ys =>
    cases cs with | nil => simp at hlac | cons z zs =>
      simp only [List.cons_append, feSub2uLoopAux]
      let br1 : BitVec 32 := if x < bin then 1#32 else 0#32
      let d1 := x - bin
      let br2 : BitVec 32 := if d1 < y then 1#32 else 0#32
      let d2 := d1 - y
      let u2 := (z <<< 1) ||| ucin
      let br3 : BitVec 32 := if d2 < u2 then 1#32 else 0#32
      have h := ih ys zs ((br2 + br1) + br3) (z >>> 31) (Nat.succ.inj hlab) (Nat.succ.inj hlac)
      dsimp only at h ⊢
      rw [h]; rfl

private theorem feSub2u_loop_step {fs : XyzzFastState} {a b c bin ucin : BitVec 32}
    {acc : List (BitVec 32)} {i : Nat} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x04aa#32)
    (hx5 : fs.getR .x5 = bin) (hx6 : fs.getR .x6 = ucin)
    (hx9 : fs.getR .x9 = BitVec.ofNat 32 (8 - i))
    (hx11 : fs.getR .x11 = a + BitVec.ofNat 32 (4 * i))
    (hx12 : fs.getR .x12 = b + BitVec.ofNat 32 (4 * i))
    (hx13 : fs.getR .x13 = c + BitVec.ofNat 32 (4 * i))
    (hf0 : fs.f0.entries = acc) (haccLen : acc.length = i) (hi : i < 8)
    (haAl : a.toNat % 4 = 0) (haHi : a.toNat + 32 ≤ 0x1000)
    (hbAl : b.toNat % 4 = 0) (hbHi : b.toNat + 32 ≤ 0x1000)
    (hcAl : c.toNat % 4 = 0) (hcHi : c.toNat + 32 ≤ 0x1000)
    (hclks : clks.length = 21) :
    let aw := fs.mem (BitVec.ofNat 10 (a.toNat / 4 + i))
    let bw := fs.mem (BitVec.ofNat 10 (b.toNat / 4 + i))
    let cw := fs.mem (BitVec.ofNat 10 (c.toNat / 4 + i))
    let br1 : BitVec 32 := if aw < bin then 1#32 else 0#32
    let d1 := aw - bin
    let br2 : BitVec 32 := if d1 < bw then 1#32 else 0#32
    let d2 := d1 - bw
    let u2 := (cw <<< 1) ||| ucin
    let br3 : BitVec 32 := if d2 < u2 then 1#32 else 0#32
    let d := d2 - u2
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs 0x04aa feSub2uBodySteps ++
        [0x04e4#32]) (feSub2uIterObs a b c i) fs clks fs' ∧
      fs'.pc = (if i + 1 = 8 then 0x04e6#32 else 0x04aa#32) ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x10 = fs.getR .x10 ∧
      fs'.getR .x5 = (br2 + br1) + br3 ∧
      fs'.getR .x6 = cw >>> 31 ∧
      fs'.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) ∧
      fs'.getR .x11 = a + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.getR .x12 = b + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.getR .x13 = c + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.getR .x3 = d ∧
      fs'.f0.entries = acc ++ [d] ∧ F123Eq fs' fs ∧ fs'.mem = fs.mem := by
  let c20 := clks.take 20; let cb := clks[20]'(by omega)
  have hsp : clks = c20 ++ [cb] := by
    have h := (List.take_append_drop 20 clks).symm
    rwa [xyzz_drop_split1 clks 20 (by omega), List.drop_eq_nil_of_le (by omega),
      List.append_nil] at h
  have haEx := bv32_aligned_extract haAl (off := 4 * i) (by omega) (by omega)
  have hbEx := bv32_aligned_extract hbAl (off := 4 * i) (by omega) (by omega)
  have hcEx := bv32_aligned_extract hcAl (off := 4 * i) (by omega) (by omega)
  have h4i : 4 * i / 4 = i := by omega
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, f1, f2, f3⟩
  simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx5 hx6 hx9 hx11 hx12 hx13
  dsimp only at hpc hf0; subst pc0 r5 r6 r9 r11 r12 r13 f0e
  have hwr : ({ entries := acc, lastRead := f0l } : BioFifo).writable = true :=
    decide_eq_true (by simp only [bioFifoDepth]; omega)
  let fs0 : XyzzFastState :=
    ⟨0x04aa#32, ⟨r1, r2, r3, r4, bin, ucin, r7, r8, BitVec.ofNat 32 (8 - i), r10,
      a + BitVec.ofNat 32 (4 * i), b + BitVec.ofNat 32 (4 * i), c + BitVec.ofNat 32 (4 * i),
      r14, r15⟩, r26, r27, m0, ⟨acc, f0l⟩, f1, f2, f3⟩
  have hblk := xyzzRun_block_anyClks 0x04aa feSub2uBodySteps c20 fs0 rfl
    (by simp [c20, feSub2uBodySteps, hclks]) rfl feSub2uBody_chk (by
      simp only [fs0, blockReady0, blockReady, feSub2uBodySteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
        getFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, BitVec.add_zero]
      exact ⟨⟨haEx.1, haEx.2.1⟩, ⟨hbEx.1, hbEx.2.1⟩, trivial, trivial, trivial, trivial, trivial,
        ⟨hcEx.1, hcEx.2.1⟩, trivial, trivial, trivial, trivial, trivial, hwr, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial⟩)
  have hpc20 : (execXyzzBlock0 feSub2uBodySteps fs0).pc = 0x04e4#32 := by
    simp only [fs0, execXyzzBlock0, execXyzzBlock, feSub2uBodySteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set]
    decide
  have hbne := xyzzRun_step1 0x04e4 2 (.bne .x9 .x0 0xffffffc6#32) cb
    (execXyzzBlock0 feSub2uBodySteps fs0) hpc20 feSub2u_bne_chk (fun _ _ _ h => by cases h) trivial
  have hstep := hblk.trans hbne
  rw [← hsp] at hstep
  have hsub : 8 - i = (8 - (i + 1)) + 1 := by omega
  have hbnePc : (if (BitVec.ofNat 32 (8 - (i + 1)) != 0#32) = true
      then (0x04e4#32 + 0xffffffc6#32) &&& ~~~1#32 else (0x04e4#32 + 2#32) &&& ~~~1#32) =
      if i + 1 = 8 then 0x04e6#32 else 0x04aa#32 := by
    rw [show (0x04e4#32 + 0xffffffc6#32) &&& ~~~1#32 = 0x04aa#32 by decide,
      show (0x04e4#32 + 2#32) &&& ~~~1#32 = 0x04e6#32 by decide]
    by_cases hlast : i + 1 = 8
    · simp [hlast]
    · rw [bne_iff_ne.mpr (bv32_ofNat_ne_zero (by omega) (by omega))]; simp [hlast]
  have hobs : blockObs0 0x04aa feSub2uBodySteps fs0 ++
      [fastOpObs 0x04e4#32 (.bne .x9 .x0 0xffffffc6#32) (execXyzzBlock0 feSub2uBodySteps fs0)] =
      feSub2uIterObs a b c i := by
    simp only [fs0, feSub2uIterObs, blockObs0, blockObs, feSub2uBodySteps, List.length_cons,
      List.length_nil, List.replicate, fastOpObs, execXyzzOp, XyzzFastState.getR,
      XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set, BitVec.add_zero,
      List.cons_append, List.nil_append]
  rw [hobs] at hstep
  let aw := m0 (BitVec.ofNat 10 (a.toNat / 4 + i))
  let bw := m0 (BitVec.ofNat 10 (b.toNat / 4 + i))
  let cw := m0 (BitVec.ofNat 10 (c.toNat / 4 + i))
  let d := (aw - bin - bw) - ((cw <<< 1) ||| ucin)
  have hpres :
      let fs1 := execXyzzOp cb (.bne .x9 .x0 0xffffffc6#32) 2 (execXyzzBlock0 feSub2uBodySteps fs0)
      fs1.getR .x1 = r1 ∧ fs1.getR .x2 = r2 ∧ fs1.getR .x10 = r10 ∧
      fs1.getR .x5 = ((if aw - bin < bw then 1#32 else 0#32) + (if aw < bin then 1#32 else 0#32)) +
        (if aw - bin - bw < ((cw <<< 1) ||| ucin) then 1#32 else 0#32) ∧
      fs1.getR .x6 = cw >>> 31 ∧
      fs1.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) ∧
      fs1.getR .x11 = a + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs1.getR .x12 = b + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs1.getR .x13 = c + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs1.getR .x3 = d ∧ fs1.f0.entries = acc ++ [d] ∧ F123Eq fs1 fs0 ∧ fs1.mem = m0 := by
    simp only [fs0, aw, bw, cw, d, execXyzzBlock0, execXyzzBlock, feSub2uBodySteps,
      List.length_cons, List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR,
      XyzzFastState.setR, getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set,
      BioFifo.push, hwr, ↓reduceIte, BitVec.add_zero, BitVec.zero_add,
      haEx.2.2, hbEx.2.2, hcEx.2.2, h4i, hsub, bv32_sub1_ofNat, bv32_add4_ofNat, F123Eq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  refine ⟨_, hstep, ?_, hpres.1, hpres.2.1, hpres.2.2.1, hpres.2.2.2.1, hpres.2.2.2.2.1,
    hpres.2.2.2.2.2.1, hpres.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.2.1,
    hpres.2.2.2.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.2.2.2.2.1,
    hpres.2.2.2.2.2.2.2.2.2.2.2.2⟩
  dsimp only [execXyzzOp]; rw [hpc20]
  simp only [fs0, execXyzzBlock0, execXyzzBlock, feSub2uBodySteps, List.length_cons,
    List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
    getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, hsub, bv32_sub1_ofNat, hbnePc]

private theorem feSub2u_tail_step {fs : XyzzFastState} {b1 b2 w7 : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x04e6#32) (hx5 : fs.getR .x5 = b1) (hx6 : fs.getR .x6 = b2)
    (hx3 : fs.getR .x3 = w7) (hclks : clks.length = 4) :
    let bTot := b1 + b2
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs 0x04e6 feSub2uTailSteps ++ [0x04f0#32])
        ([0x04e6#32, 0x04e8#32, 0x04ec#32, 0x04f0#32].map fun p =>
          { pc := p, memClass := .none, status := some .stepped })
        fs clks fs' ∧
      fs'.pc = 0x045e#32 ∧ fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x10 = fs.getR .x10 ∧
      fs'.getR .x15 = bTot + (if w7 < bTot then 1#32 else 0#32) ∧
      fs'.f0 = fs.f0 ∧ F123Eq fs' fs ∧ fs'.mem = fs.mem := by
  let c3 := clks.take 3; let cJ := clks[3]'(by omega)
  have hsp : clks = c3 ++ [cJ] := by
    have h := (List.take_append_drop 3 clks).symm
    rwa [xyzz_drop_split1 clks 3 (by omega), List.drop_eq_nil_of_le (by omega),
      List.append_nil] at h
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, f0, f1, f2, f3⟩
  simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx5 hx6 hx3
  dsimp only at hpc; subst pc0 r5 r6 r3
  let fs0 : XyzzFastState :=
    ⟨0x04e6#32, ⟨r1, r2, w7, r4, b1, b2, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, f0, f1, f2, f3⟩
  have hTail := xyzzRun_block_anyClks 0x04e6 feSub2uTailSteps c3 fs0 rfl
    (by simp [c3, feSub2uTailSteps, hclks]) rfl feSub2uTail_chk
    (by simp [blockReady0, blockReady, feSub2uTailSteps, fastOpReady])
  have hTpc : (execXyzzBlock0 feSub2uTailSteps fs0).pc = 0x04f0#32 := by
    simp only [fs0, execXyzzBlock0, execXyzzBlock, feSub2uTailSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp]; decide
  have hJ := xyzzRun_step1 0x04f0 2 (.jal .x0 0xffffff6e#32) cJ
    (execXyzzBlock0 feSub2uTailSteps fs0) hTpc feSub2u_j_chk (fun _ _ _ h => by cases h) trivial
  have hstep := hTail.trans hJ; rw [← hsp] at hstep
  have hobs : blockObs0 0x04e6 feSub2uTailSteps fs0 ++
      [fastOpObs 0x04f0#32 (.jal .x0 0xffffff6e#32) (execXyzzBlock0 feSub2uTailSteps fs0)] =
      ([0x04e6#32, 0x04e8#32, 0x04ec#32, 0x04f0#32].map fun p =>
        { pc := p, memClass := .none, status := some .stepped }) := by
    simp only [fs0, blockObs0, blockObs, feSub2uTailSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
  rw [hobs] at hstep
  have hall :
      let fs1 := execXyzzOp cJ (.jal .x0 0xffffff6e#32) 2 (execXyzzBlock0 feSub2uTailSteps fs0)
      fs1.getR .x1 = r1 ∧ fs1.getR .x2 = r2 ∧ fs1.getR .x10 = r10 ∧
      fs1.f0 = f0 ∧ F123Eq fs1 fs0 ∧ fs1.mem = m0 := by
    simp only [fs0, execXyzzBlock0, execXyzzBlock, feSub2uTailSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, F123Eq]
    exact ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  refine ⟨_, hstep, ?_, hall.1, hall.2.1, hall.2.2.1, ?_, hall.2.2.2.1, hall.2.2.2.2.1,
    hall.2.2.2.2.2⟩
  · dsimp only [execXyzzOp]; rw [hTpc]; decide
  · simp only [fs0, execXyzzBlock0, execXyzzBlock, feSub2uTailSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set]
    split <;> simp [*]

/-- **Exact `fe_sub_2u` (`0x04a4`, `235` steps) Contract:** alias-safe `out ≡ a - b - 2*c (mod
p256)`.
-/
theorem xyzz_fe_sub_2u_spec {fs : XyzzFastState} {dst a b c ra : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x04a4#32)
    (hdst : fs.getR .x10 = dst) (ha : fs.getR .x11 = a) (hb : fs.getR .x12 = b)
    (hc : fs.getR .x13 = c) (hra : fs.getR .x1 = ra) (hf0 : fs.f0.entries = [])
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (haAl : a.toNat % 4 = 0) (haHi : a.toNat + 32 ≤ 0x1000)
    (hbAl : b.toNat % 4 = 0) (hbHi : b.toNat + 32 ≤ 0x1000)
    (hcAl : c.toNat % 4 = 0) (hcHi : c.toNat + 32 ≤ 0x1000)
    (hret : ValidRetPc ra) (hclks : clks.length = 235) :
    let aWs := fsReadWords fs (a.toNat / 4) 8
    let bWs := fsReadWords fs (b.toNat / 4) 8
    let cWs := fsReadWords fs (c.toNat / 4) 8
    ∃ (fs' : XyzzFastState) (outWs : List (BitVec 32)),
      XyzzRun feSub2uPcs (feSub2uObs dst a b c) fs clks fs' ∧
      outWs.length = 8 ∧
      (xyzzWordsVal outWs + xyzzWordsVal bWs + 2 * xyzzWordsVal cWs) % p256 =
        xyzzWordsVal aWs % p256 ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧
      fs'.mem = memWriteWords fs.mem (dst.toNat / 4) outWs := by
  intro aWs bWs cWs
  let cInit := clks.take 3; let cLp := (clks.drop 3).take 168
  let cTail := (clks.drop 171).take 4; let cFold := clks.drop 175
  have hSplit : clks = cInit ++ cLp ++ cTail ++ cFold := by
    calc clks
        = cInit ++ clks.drop 3 := (List.take_append_drop 3 clks).symm
      _ = cInit ++ cLp ++ clks.drop 171 := by
          rw [xyzz_drop_cut clks 3 168]; simp only [List.append_assoc]; rfl
      _ = _ := by rw [xyzz_drop_cut clks 171 4]; simp only [List.append_assoc]; rfl
  have hInit := xyzzRun_block_anyClks 0x04a4 feSub2uInitSteps cInit fs hpc
    (by simp [cInit, feSub2uInitSteps, hclks]) rfl feSub2uInit_chk
    (by simp [blockReady0, blockReady, feSub2uInitSteps, fastOpReady])
  let fs1 := execXyzzBlock0 feSub2uInitSteps fs
  have hfs1 : fs1.pc = 0x04aa#32 ∧ fs1.getR .x5 = 0#32 ∧ fs1.getR .x6 = 0#32 ∧
      fs1.getR .x9 = 8#32 ∧ fs1.getR .x11 = a + BitVec.ofNat 32 (4 * 0) ∧
      fs1.getR .x12 = b + BitVec.ofNat 32 (4 * 0) ∧
      fs1.getR .x13 = c + BitVec.ofNat 32 (4 * 0) ∧
      fs1.getR .x1 = ra ∧ fs1.getR .x2 = fs.getR .x2 ∧ fs1.getR .x10 = dst ∧
      fs1.f0.entries = [] ∧ F123Eq fs1 fs ∧ fs1.mem = fs.mem := by
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hdst ha hb hc hra
    dsimp only at hpc hf0; subst pc0
    simp only [fs1, execXyzzBlock0, execXyzzBlock, feSub2uInitSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hdst, ha, hb, hc, hra, hf0, F123Eq, BitVec.zero_add]
    exact ⟨by decide, trivial, trivial, trivial, (BitVec.add_zero a).symm,
      (BitVec.add_zero b).symm, (BitVec.add_zero c).symm, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial⟩, trivial⟩
  have hLpLen : cLp.length = 8 * 21 := by simp [cLp, hclks]
  have hLpInd : ∀ k ≤ 8,
      let r := feSub2uLoopAux (aWs.take k) (bWs.take k) (cWs.take k) 0#32 0#32
      ∃ fsK : XyzzFastState,
        XyzzRun ((List.range k).flatMap fun _ => blockPcs 0x04aa feSub2uBodySteps ++ [0x04e4#32])
          ((List.range k).flatMap (feSub2uIterObs a b c))
          fs1 ((List.range k).flatMap fun i => (cLp.drop (i * 21)).take 21) fsK ∧
        fsK.pc = (if k = 8 then 0x04e6#32 else 0x04aa#32) ∧
        fsK.getR .x1 = ra ∧ fsK.getR .x2 = fs.getR .x2 ∧ fsK.getR .x10 = dst ∧
        fsK.getR .x5 = r.2.1 ∧ fsK.getR .x6 = r.2.2 ∧
        fsK.getR .x9 = BitVec.ofNat 32 (8 - k) ∧
        fsK.getR .x11 = a + BitVec.ofNat 32 (4 * k) ∧
        fsK.getR .x12 = b + BitVec.ofNat 32 (4 * k) ∧
        fsK.getR .x13 = c + BitVec.ofNat 32 (4 * k) ∧
        (0 < k → fsK.getR .x3 = r.1.getD (k - 1) 0#32) ∧
        fsK.f0.entries = r.1 ∧ F123Eq fsK fs ∧ fsK.mem = fs.mem := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fs1, XyzzRun.refl fs1, hfs1.1, hfs1.2.2.2.2.2.2.2.1, hfs1.2.2.2.2.2.2.2.2.1,
        hfs1.2.2.2.2.2.2.2.2.2.1, hfs1.2.1, hfs1.2.2.1, hfs1.2.2.2.1, hfs1.2.2.2.2.1,
        hfs1.2.2.2.2.2.1, hfs1.2.2.2.2.2.2.1, fun h => absurd h (Nat.not_lt_zero 0),
        hfs1.2.2.2.2.2.2.2.2.2.2.1, hfs1.2.2.2.2.2.2.2.2.2.2.2.1, hfs1.2.2.2.2.2.2.2.2.2.2.2.2⟩
    | succ m ih =>
      obtain ⟨fsM, hrunM, hMpc, hMr1, hMr2, hMr10, hMr5, hMr6, hMr9, hMr11, hMr12, hMr13, _,
        hMf0, hMf123, hMm⟩ := ih (by omega)
      have haLen : (aWs.take m).length = m := by rw [List.length_take, fsReadWords_length]; omega
      have hbLen : (bWs.take m).length = m := by rw [List.length_take, fsReadWords_length]; omega
      have hcLen : (cWs.take m).length = m := by rw [List.length_take, fsReadWords_length]; omega
      have hrLen : (feSub2uLoopAux (aWs.take m) (bWs.take m) (cWs.take m) 0#32 0#32).1.length =
        m := by
        have := (feSub2uLoopAux_spec (aWs.take m) (bWs.take m) (cWs.take m) 0#32 0#32
          (by omega) (by omega) (by decide) (by decide)).1; omega
      obtain ⟨fsN, hstepN, hNpc, hNr1, hNr2, hNr10, hNr5, hNr6, hNr9, hNr11, hNr12, hNr13,
        hNr3, hNf0, hNf123, hNm⟩ :=
        feSub2u_loop_step (i := m) (clks := (cLp.drop (m * 21)).take 21)
          (by simpa [show m ≠ 8 by omega] using hMpc) hMr5 hMr6 hMr9 hMr11 hMr12 hMr13 hMf0
          hrLen (by omega) haAl haHi hbAl hbHi hcAl hcHi (chunk_length hLpLen (by omega))
      have haAt : fsM.mem (BitVec.ofNat 10 (a.toNat / 4 + m)) =
        aWs[m]'(by rw [fsReadWords_length]; omega) := by
        rw [hMm]; exact (fsReadWords_getElem fs (a.toNat / 4) 8 m (by omega)).symm
      have hbAt : fsM.mem (BitVec.ofNat 10 (b.toNat / 4 + m)) =
        bWs[m]'(by rw [fsReadWords_length]; omega) := by
        rw [hMm]; exact (fsReadWords_getElem fs (b.toNat / 4) 8 m (by omega)).symm
      have hcAt : fsM.mem (BitVec.ofNat 10 (c.toNat / 4 + m)) =
        cWs[m]'(by rw [fsReadWords_length]; omega) := by
        rw [hMm]; exact (fsReadWords_getElem fs (c.toNat / 4) 8 m (by omega)).symm
      have happ := feSub2uLoopAux_append (aWs.take m) (bWs.take m) (cWs.take m)
        (aWs[m]'(by rw [fsReadWords_length]; omega)) (bWs[m]'(by rw [fsReadWords_length]; omega))
        (cWs[m]'(by rw [fsReadWords_length]; omega)) 0#32 0#32 (by omega) (by omega)
      dsimp only at happ
      rw [List.take_succ_eq_append_getElem (by rw [fsReadWords_length]; omega),
        List.take_succ_eq_append_getElem (by rw [fsReadWords_length]; omega),
        List.take_succ_eq_append_getElem (by rw [fsReadWords_length]; omega), happ]
      rw [haAt, hbAt, hcAt] at hNr5 hNr3 hNf0
      rw [hcAt] at hNr6
      refine ⟨fsN, ?_, hNpc, hNr1.trans hMr1, hNr2.trans hMr2, hNr10.trans hMr10, hNr5, hNr6,
        hNr9, hNr11, hNr12, hNr13, fun _ => by rw [hNr3]; simp [List.getD_eq_getElem?_getD, hrLen],
        hNf0, ⟨hNf123.1.trans hMf123.1, hNf123.2.1.trans hMf123.2.1, hNf123.2.2.trans hMf123.2.2⟩,
        hNm.trans hMm⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
        List.flatMap_singleton, List.flatMap_append, List.flatMap_singleton]
      exact hrunM.trans hstepN
  obtain ⟨fs8, hLpRun, h8pc, h8r1, h8r2, h8r10, h8r5, h8r6, _, _, _, _, h8r3, h8f0, h8f123, h8m⟩ :=
    hLpInd 8 (Nat.le_refl 8)
  rw [flatMap_chunks_eq 8 21 cLp hLpLen] at hLpRun
  rw [List.take_of_length_le (Nat.le_of_eq (fsReadWords_length fs (a.toNat / 4) 8)),
    List.take_of_length_le (Nat.le_of_eq (fsReadWords_length fs (b.toNat / 4) 8)),
    List.take_of_length_le (Nat.le_of_eq (fsReadWords_length fs (c.toNat / 4) 8))]
    at h8r5 h8r6 h8r3 h8f0
  have hAux := feSub2uLoopAux_spec aWs bWs cWs 0#32 0#32
    (by simp [aWs, bWs, fsReadWords_length]) (by simp [aWs, cWs, fsReadWords_length])
    (by decide) (by decide)
  dsimp only at hAux
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hwsEq⟩ := list_eq_8 (by rw [hAux.1, fsReadWords_length])
  have hw7Eq : fs8.getR .x3 = w7 := by
    have h := h8r3 (by decide); rw [hwsEq] at h; simpa [List.getD_eq_getElem?_getD] using h
  rw [hwsEq] at h8f0
  obtain ⟨fsJ, hTailRun, hJpc, hJr1, hJr2, hJr10, hJx15, hJf0, hJf123, hJm⟩ :=
    feSub2u_tail_step (clks := cTail) (by simpa using h8pc) h8r5 h8r6 hw7Eq (by simp [cTail, hclks])
  let bTot :=
    (feSub2uLoopAux aWs bWs cWs 0#32 0#32).2.1 + (feSub2uLoopAux aWs bWs cWs 0#32 0#32).2.2
  obtain ⟨fs', hFoldRun, hpc', hr1', hr2', hr10', hf0', hf123', hm'⟩ :=
    xyzz_lazy_fold_sub_fifo_spec (fs := fsJ) (clks := cFold) hJpc (hJr10.trans h8r10) hJx15
      (hJr1.trans h8r1) ((congrArg BioFifo.entries hJf0).trans h8f0) hdAl hdLo hdHi hret
      (by simp [cFold, hclks])
  have hfull := ((hInit.trans hLpRun).trans hTailRun).trans hFoldRun
  rw [← hSplit] at hfull; rw [hJm, h8m] at hm'
  have hbTotNat : bTot.toNat =
      (feSub2uLoopAux aWs bWs cWs 0#32 0#32).2.1.toNat +
      (feSub2uLoopAux aWs bWs cWs 0#32 0#32).2.2.toNat := by
    simp only [bTot, BitVec.toNat_add]
    have := hAux.2.1; have := hAux.2.2.1; exact Nat.mod_eq_of_lt (by omega)
  have hbTotEq : BitVec.ofNat 32 bTot.toNat = bTot := by apply BitVec.eq_of_toNat_eq; simp
  have hmod := lazyFoldSub_mod_p256 (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4)
    (w5 := w5) (w6 := w6) (w7 := w7) (b8 := bTot.toNat)
    (A := xyzzWordsVal aWs) (S := xyzzWordsVal bWs + 2 * xyzzWordsVal cWs)
    (by have := hAux.2.1; have := hAux.2.2.1; omega) (by
      have h := hAux.2.2.2; rw [hwsEq, show aWs.length = 8 from fsReadWords_length ..] at h
      rw [hbTotNat]; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] at h; omega)
  dsimp only at hmod; rw [hbTotEq] at hmod
  refine ⟨fs', _, ?_, rfl, by simpa [Nat.add_assoc] using hmod, hpc', hr1',
    hr2'.trans (hJr2.trans h8r2), hr10', hf0',
    ⟨hf123'.1.trans (hJf123.1.trans h8f123.1), hf123'.2.1.trans (hJf123.2.1.trans h8f123.2.1),
     hf123'.2.2.trans (hJf123.2.2.trans h8f123.2.2)⟩, hm'⟩
  simpa [feSub2uPcs, feSub2uObs, blockPcs, blockObs0, blockObs, feSub2uInitSteps, fastOpObs]
    using hfull

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
