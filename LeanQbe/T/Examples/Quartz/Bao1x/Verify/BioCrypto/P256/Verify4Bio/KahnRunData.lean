/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.KahnRunDataBase

/-!
# Canonical 4-Core Run Data & Shamir Lockstep Builder (`P256.Verify4Bio.KahnRunData`)
-/

set_option autoImplicit false
set_option exponentiation.threshold 768

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

@[expose] public section

/-! ## 2. Core 3 Phase-1 Bundles & Unified Shamir Lockstep Builder -/

noncomputable def MegaDblBundle.toC3 (x1 z1 : L32) (b : MegaDblBundle) : C3P1Cmd :=
  .dbl b.d0 b.d1 x1 (z1.drop 3)

noncomputable def MegaMaddBundle.toC3 (x1 y1 z1 : L32) (b : MegaMaddBundle) : C3P1Cmd :=
  if words32Nat b.s1.h = 0 then
    if words32Nat b.s1.rW = 0 then
      .maddDbl 2#32 (z1.drop 3) b.s1.z1z1 (b.s1.z13.drop 3) b.y2 b.dblB.d0 b.dblB.d1 x1 (z1.drop 3)
    else
      .maddInf 2#32 2#32 (z1.drop 3) b.s1.z1z1 (b.s1.z13.drop 3) b.y2
  else
    .maddCont 2#32 (z1.drop 3) b.s1.z1z1 (b.s1.z13.drop 3) b.y2
      (b.s1.h.drop 3) b.s1.hh (y1.drop 3) b.s2.hhh (b.s1.h.drop 3) z1

theorem MegaDblBundle.toC3_valid {x1 y1 z1 : L32} (hx : x1.length = 8) (hz : z1.length = 8) :
    (mkMegaDbl x1 y1 z1).toC3 x1 z1 |>.valid := by
  refine ⟨natToWords32_length .., natToWords32_length .., hx, by simp [hz]⟩

private theorem MegaMaddBundle.toC3_valid_of_lens {x1 y1 z1 : L32} {b : MegaMaddBundle}
    (hx1 : x1.length = 8) (hy1 : y1.length = 8) (hz1 : z1.length = 8) (hy2 : b.y2.length = 8)
    (hz1z1L : b.s1.z1z1.length = 8) (hz13L : b.s1.z13.length = 8)
    (hhL : b.s1.h.length = 8) (hhhL : b.s1.hh.length = 8) (hhhhL : b.s2.hhh.length = 8)
    (hd0L : b.dblB.d0.length = 8) (hd1L : b.dblB.d1.length = 8) :
    (b.toC3 x1 y1 z1).valid := by
  unfold MegaMaddBundle.toC3
  by_cases hh : words32Nat b.s1.h = 0
  · rw [ite_eq_left hh]
    by_cases hr : words32Nat b.s1.rW = 0
    · rw [ite_eq_left hr]
      exact ⟨by decide, by decide, by simp [hz1], hz1z1L, by simp [hz13L], hy2,
        hd0L, hd1L, hx1, by simp [hz1]⟩
    · rw [ite_eq_right hr]
      exact ⟨by decide, by decide, by decide, by decide, by simp [hz1], hz1z1L, by simp [hz13L],
        hy2⟩
  · rw [ite_eq_right hh]
    exact ⟨by decide, by decide, by simp [hz1], hz1z1L, by simp [hz13L], hy2,
      by simp [hhL], hhhL, by simp [hy1], hhhhL, by simp [hhL], hz1⟩

private theorem mkMegaMadd_projs (entry : W32) (x2 y2 x1 y1 z1 : L32) :
    (mkMegaMadd entry x2 y2 x1 y1 z1).y2 = y2 ∧
    (mkMegaMadd entry x2 y2 x1 y1 z1).s1 = mkMaddS1 x2 y2 x1 y1 z1 ∧
    (mkMegaMadd entry x2 y2 x1 y1 z1).s2 = mkMaddS2 x1 y1 (mkMaddS1 x2 y2 x1 y1 z1) ∧
    (mkMegaMadd entry x2 y2 x1 y1 z1).dblB = mkMegaDbl x1 y1 z1 :=
  (fun (s1 : MaddS1) (s2 : MaddS2) (dblB : MegaDblBundle) =>
    show (mkMegaMaddS3 entry x2 y2 x1 y1 z1 s1 s2 dblB).y2 = y2 ∧
      (mkMegaMaddS3 entry x2 y2 x1 y1 z1 s1 s2 dblB).s1 = s1 ∧
      (mkMegaMaddS3 entry x2 y2 x1 y1 z1 s1 s2 dblB).s2 = s2 ∧
      (mkMegaMaddS3 entry x2 y2 x1 y1 z1 s1 s2 dblB).dblB = dblB from ⟨rfl, rfl, rfl, rfl⟩)
    (mkMaddS1 x2 y2 x1 y1 z1) (mkMaddS2 x1 y1 (mkMaddS1 x2 y2 x1 y1 z1)) (mkMegaDbl x1 y1 z1)

private theorem mkMaddS1_lens' (x2 y2 x1 y1 z1 : L32) :
    (mkMaddS1 x2 y2 x1 y1 z1).z1z1.length = 8 ∧
    (mkMaddS1 x2 y2 x1 y1 z1).z13.length = 8 ∧
    (mkMaddS1 x2 y2 x1 y1 z1).h.length = 8 ∧
    (mkMaddS1 x2 y2 x1 y1 z1).hh.length = 8 := by
  unfold mkMaddS1; extract_lets z1z1 u2 h hh z13 s2 rW
  exact ⟨natToWords32_length .., natToWords32_length .., natToWords32_length ..,
    natToWords32_length ..⟩

private theorem mkMaddS2_hhh_len' (x1 y1 : L32) (s1 : MaddS1) :
    (mkMaddS2 x1 y1 s1).hhh.length = 8 := by
  unfold mkMaddS2; extract_lets hhh t2 v x3a x3b x3
  exact natToWords32_length ..

private theorem mkMegaDbl_d0d1_len' (x1 y1 z1 : L32) :
    (mkMegaDbl x1 y1 z1).d0.length = 8 ∧ (mkMegaDbl x1 y1 z1).d1.length = 8 := by
  unfold mkMegaDbl; extract_lets zsq dFull a1 a a2sq d0 d1 d d2 d3 y0 y0h x3 dxFull y3 z3
  exact ⟨natToWords32_length .., natToWords32_length ..⟩

theorem MegaMaddBundle.toC3_valid {entry : W32} {x2 y2 x1 y1 z1 : L32}
    {b : MegaMaddBundle} (hb : b = mkMegaMadd entry x2 y2 x1 y1 z1)
    (hx1 : x1.length = 8) (hy1 : y1.length = 8) (hz1 : z1.length = 8) (hy2 : y2.length = 8) :
    (b.toC3 x1 y1 z1).valid :=
  let hp := mkMegaMadd_projs entry x2 y2 x1 y1 z1
  let h1 := mkMaddS1_lens' x2 y2 x1 y1 z1
  let h2 := mkMaddS2_hhh_len' x1 y1 (mkMaddS1 x2 y2 x1 y1 z1)
  let h3 := mkMegaDbl_d0d1_len' x1 y1 z1
  let hy2Eq : b.y2 = y2 := (congrArg MegaMaddBundle.y2 hb).trans hp.1
  let hs1Eq : b.s1 = mkMaddS1 x2 y2 x1 y1 z1 := (congrArg MegaMaddBundle.s1 hb).trans hp.2.1
  let hs2Eq : b.s2 = mkMaddS2 x1 y1 (mkMaddS1 x2 y2 x1 y1 z1) :=
    (congrArg MegaMaddBundle.s2 hb).trans hp.2.2.1
  let hdblEq : b.dblB = mkMegaDbl x1 y1 z1 := (congrArg MegaMaddBundle.dblB hb).trans hp.2.2.2
  MegaMaddBundle.toC3_valid_of_lens (b := b) hx1 hy1 hz1
    (Eq.mp (congrArg (fun l : L32 => l.length = 8) hy2Eq.symm) hy2)
    (Eq.mp (congrArg (fun s : MaddS1 => s.z1z1.length = 8) hs1Eq.symm) h1.1)
    (Eq.mp (congrArg (fun s : MaddS1 => s.z13.length = 8) hs1Eq.symm) h1.2.1)
    (Eq.mp (congrArg (fun s : MaddS1 => s.h.length = 8) hs1Eq.symm) h1.2.2.1)
    (Eq.mp (congrArg (fun s : MaddS1 => s.hh.length = 8) hs1Eq.symm) h1.2.2.2)
    (Eq.mp (congrArg (fun s : MaddS2 => s.hhh.length = 8) hs2Eq.symm) h2)
    (Eq.mp (congrArg (fun d : MegaDblBundle => d.d0.length = 8) hdblEq.symm) h3.1)
    (Eq.mp (congrArg (fun d : MegaDblBundle => d.d1.length = 8) hdblEq.symm) h3.2)

/-- Flat atomic 4-core Phase-1 step trace shared across all 4 cores. -/
inductive MegaStepAtom where
  | load (entry : W32) (x2 y2 : L32)
  | dbl (x1 y1 z1 : L32) (b : MegaDblBundle)
  | madd (entry : W32) (x2 y2 x1 y1 z1 : L32) (b : MegaMaddBundle)

structure ShamirBuildOut where
  c0Cmds : List C0P1Cmd
  c1Steps : List C1MergeStep
  c1TailDbls : List C1DblData
  c2Cmds : List C2P1Cmd
  c3Cmds : List C3P1Cmd
  atoms : List MegaStepAtom
  outX : L32
  outY : L32
  outZ : L32
  outInf : Bool

noncomputable def megaBuildDbls (x1 y1 z1 : L32) :
    Nat → List C0P1Cmd × List C1DblData × List C2P1Cmd × List C3P1Cmd ×
      List MegaStepAtom × L32 × L32 × L32
  | 0 => ([], [], [], [], [], x1, y1, z1)
  | k + 1 =>
    let b := mkMegaDbl x1 y1 z1
    let (c0r, c1r, c2r, c3r, ar, fx, fy, fz) := megaBuildDbls b.x3 b.y3 b.z3 k
    (.dbl b.toC0 :: c0r, b.toC1 z1 :: c1r, .dbl b.x3 b.y3 :: c2r,
     b.toC3 x1 z1 :: c3r, .dbl x1 y1 z1 b :: ar, fx, fy, fz)

noncomputable def megaShamirBuild (tblXQ tblYQ : Fin 4 → L32) (r1 r2 : List WnafRec) :
    Nat → Nat → Nat → Bool → Nat → L32 → L32 → L32 → ShamirBuildOut
  | 0, _, _, isInf, curPos, x1, y1, z1 =>
    if isInf then
      ⟨[], [], [], [], [], [], x1, y1, z1, true⟩
    else
      let (c0t, c1t, c2t, c3t, at_, fx, fy, fz) := megaBuildDbls x1 y1 z1 curPos
      ⟨c0t, [], c1t, c2t, c3t, at_, fx, fy, fz, false⟩
  | f + 1, n1, n2, isInf, curPos, x1, y1, z1 =>
    match c1PickEntry r1 r2 n1 n2 with
    | none => ⟨[], [], [], [], [], [], x1, y1, z1, isInf⟩
    | some (hw, n1', n2') =>
      let entry := hw.zeroExtend 32
      let idx := c1IdxOfHw hw
      let tgtBit := c1BitOfHw hw
      let x2 := if h : idx < 20 then c1XTableWord tblXQ idx h else constRPWords
      let cmdL := ((entry &&& 0x3f#32) <<< 2) ||| 3#32
      let cmdM := ((entry &&& 0x3f#32) <<< 2) ||| 2#32
      let y2 :=
        if h : ((cmdL.ushiftRight 2) &&& 31#32).toNat < 20 then c2LoadYWords tblYQ cmdL h
        else constRPWords
      if isInf then
        let rest := megaShamirBuild tblXQ tblYQ r1 r2 f n1' n2' false tgtBit x2 y2 constRPWords
        ⟨.load cmdL x2 y2 constRPWords :: rest.c0Cmds,
         .load :: rest.c1Steps,
         rest.c1TailDbls,
         .load cmdL x2 :: rest.c2Cmds,
         rest.c3Cmds,
         .load entry x2 y2 :: rest.atoms,
         rest.outX, rest.outY, rest.outZ, rest.outInf⟩
      else
        let (c0d, c1d, c2d, c3d, ad, dx, dy, dz) := megaBuildDbls x1 y1 z1 (curPos - tgtBit)
        let b := mkMegaMadd entry x2 y2 dx dy dz
        let rest := megaShamirBuild tblXQ tblYQ r1 r2 f n1' n2' b.outInf tgtBit
          b.outX b.outY b.outZ
        ⟨c0d ++ [.madd cmdM b.toC0] ++ rest.c0Cmds,
         .madd c1d (b.toC1 dx dz) :: rest.c1Steps,
         rest.c1TailDbls,
         c2d ++ [b.toC2] ++ rest.c2Cmds,
         c3d ++ [b.toC3 dx dy dz] ++ rest.c3Cmds,
         ad ++ [.madd entry x2 y2 dx dy dz b] ++ rest.atoms,
         rest.outX, rest.outY, rest.outZ, rest.outInf⟩

/-! ## 3. Table Decoding & Lockstep Affine Group Correctness -/

private theorem testBit_eq_false_of_lt_pow {a b k : Nat} (ha : a < 2 ^ b) (hbk : b ≤ k) :
    a.testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hbk))

private theorem nat_shiftLeft_or_add' {a b k : Nat} (hb : b < 2 ^ k) :
    (a <<< k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hge : ¬ (k ≤ i) := by omega
    rw [decide_eq_false hge, Bool.false_and, Bool.false_or]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hdvd : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    rcases hdvd with ⟨q, hq⟩
    have hmul : a * 2 ^ k + b = b + (a * (2 * q)) * 2 ^ i := by
      rw [hq, Nat.pow_succ]; grind
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
    simp only [Nat.one_and_eq_mod_two]
    rw [Nat.mul_left_comm a 2 q, Nat.add_mul_mod_self_left]
  · have hge : k ≤ i := by omega
    rw [decide_eq_true hge, Bool.true_and, testBit_eq_false_of_lt_pow hb hge, Bool.or_false]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hdiv : (a * 2 ^ k + b) / 2 ^ i = a / 2 ^ (i - k) := by
      rw [show i = k + (i - k) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
        Nat.mul_comm a (2 ^ k), Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
        Nat.div_eq_of_lt hb, Nat.add_zero]
      simp [Nat.add_sub_cancel_left]
    rw [hdiv]

private theorem cmd_fields_fin64 :
    ∀ (x : Fin 64) (low : Fin 4),
      let cmd : W32 := ((BitVec.ofNat 32 x.val) <<< 2) ||| BitVec.ofNat 32 low.val
      ((cmd.ushiftRight 2) &&& 31#32).toNat = x.val % 32 ∧
      (((cmd.ushiftRight 7) &&& 1#32) != 0#32) = decide (32 ≤ x.val) ∧
      (cmd &&& 3#32) = BitVec.ofNat 32 low.val ∧
      (low.val ≠ 0 → cmd ≠ 0#32) := by
  intro ⟨x, hx⟩ ⟨l, hl⟩
  dsimp only
  have hcmd : (((BitVec.ofNat 32 x) <<< 2) ||| BitVec.ofNat 32 l).toNat = x * 4 + l := by
    have hor : ((x * 4) ||| l) = x * 4 + l := by
      have h := nat_shiftLeft_or_add' (a := x) (b := l) (k := 2) hl
      rw [Nat.shiftLeft_eq] at h; exact h
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
      show (2 : Nat) ^ 2 = 4 from rfl, Nat.mod_eq_of_lt (by omega), hor]
  have hsh2 : ((((BitVec.ofNat 32 x <<< 2) ||| BitVec.ofNat 32 l).ushiftRight 2)).toNat = x := by
    change ((((BitVec.ofNat 32 x <<< 2) ||| BitVec.ofNat 32 l) >>> 2)).toNat = x
    rw [BitVec.toNat_ushiftRight, hcmd, Nat.shiftRight_eq_div_pow]; omega
  have hsh7 : ((((BitVec.ofNat 32 x <<< 2) ||| BitVec.ofNat 32 l).ushiftRight 7)).toNat = x / 32 :=
    by
    change ((((BitVec.ofNat 32 x <<< 2) ||| BitVec.ofNat 32 l) >>> 7)).toNat = x / 32
    rw [BitVec.toNat_ushiftRight, hcmd, Nat.shiftRight_eq_div_pow]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [BitVec.toNat_and, hsh2, show (31#32 : W32).toNat = 2 ^ 5 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  · have ha1 : (((((BitVec.ofNat 32 x <<< 2) ||| BitVec.ofNat 32 l).ushiftRight 7) &&&
      1#32)).toNat =
        x / 32 := by
      rw [BitVec.toNat_and, hsh7, show (1#32 : W32).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]; omega
    by_cases h32 : 32 ≤ x
    · have h1 : x / 32 = 1 := by omega
      have hne : ((((BitVec.ofNat 32 x <<< 2) ||| BitVec.ofNat 32 l).ushiftRight 7) &&& 1#32) ≠
        0#32 := by
        intro hc; have := congrArg BitVec.toNat hc; rw [ha1, h1] at this; cases this
      rw [show ((((BitVec.ofNat 32 x <<< 2) ||| BitVec.ofNat 32 l).ushiftRight 7) &&& 1#32 !=
        0#32) = true by
        rw [bne_iff_ne]; exact hne]
      exact (decide_eq_true h32).symm
    · have h0 : x / 32 = 0 := by omega
      have heq : ((((BitVec.ofNat 32 x <<< 2) ||| BitVec.ofNat 32 l).ushiftRight 7) &&& 1#32) =
        0#32 :=
        BitVec.eq_of_toNat_eq (by rw [ha1, h0]; rfl)
      rw [heq]; exact (decide_eq_false h32).symm
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hcmd, show (3#32 : W32).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
    omega
  · intro hne hc
    have := congrArg BitVec.toNat hc
    rw [hcmd] at this
    change x * 4 + l = 0 at this; omega

theorem wnafRecHw_fields {base : Nat} {rec : WnafRec}
    (hbase : base = 0 ∨ base = 16)
    (hbp : rec.bitPos ≤ 256) (habs : rec.absVal < (if base = 0 then 32 else 8)) :
    let hw := wnafRecHw base rec
    let entry := hw.zeroExtend 32
    let cmdL := ((entry &&& 0x3f#32) <<< 2) ||| 3#32
    let cmdM := ((entry &&& 0x3f#32) <<< 2) ||| 2#32
    c1IdxOfHw hw = base + rec.absVal / 2 ∧
    c1IdxOfHw hw < 20 ∧
    c1BitOfHw hw = rec.bitPos ∧
    ((cmdL.ushiftRight 2) &&& 31#32).toNat = base + rec.absVal / 2 ∧
    ((cmdM.ushiftRight 2) &&& 31#32).toNat = base + rec.absVal / 2 ∧
    (((cmdL.ushiftRight 7) &&& 1#32) != 0#32) = rec.isNeg ∧
    (((cmdM.ushiftRight 7) &&& 1#32) != 0#32) = rec.isNeg ∧
    cmdL ≠ 0#32 ∧ (cmdL &&& 3#32) = 3#32 ∧
    cmdM ≠ 0#32 ∧ (cmdM &&& 3#32) = 2#32 := by
  have hslot : base + rec.absVal / 2 < 20 :=
    by rcases hbase with rfl | rfl <;> simp at habs <;> omega
  let idx : Nat := rec.absVal / 2 + base
  let lo : Nat := (if rec.isNeg then 32 else 0) + idx
  have hlo64 : lo < 64 := by dsimp only [lo, idx]; cases rec.isNeg <;> simp <;> omega
  have hlow : ((if rec.isNeg then 1 <<< 5 else 0) ||| idx) = lo := by
    dsimp only [lo]; cases rec.isNeg
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.zero_or]
    · simp only [↓reduceIte]
      have h := nat_shiftLeft_or_add' (a := 1) (b := idx) (k := 5) (by dsimp only [idx]; omega)
      simpa using h
  have hpack : ((rec.bitPos <<< 7) ||| (if rec.isNeg then 1 <<< 5 else 0) ||| (rec.absVal >>> 1) +
    base) =
      rec.bitPos * 128 + lo := by
    rw [Nat.or_assoc, show (rec.absVal >>> 1) + base = idx from by
      dsimp only [idx]; rw [Nat.shiftRight_eq_div_pow], hlow]
    have h := nat_shiftLeft_or_add' (a := rec.bitPos) (b := lo) (k := 7) (by omega)
    simpa using h
  have hhwN : (wnafRecHw base rec).toNat = rec.bitPos * 128 + lo := by
    unfold wnafRecHw; rw [BitVec.toNat_ofNat, hpack, Nat.mod_eq_of_lt (by omega)]
  have hzN : ((wnafRecHw base rec).zeroExtend 32).toNat = rec.bitPos * 128 + lo := by
    change ((wnafRecHw base rec).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth, hhwN, Nat.mod_eq_of_lt (by omega)]
  have hand63 : ((wnafRecHw base rec).zeroExtend 32 &&& 0x3f#32) = BitVec.ofNat 32 lo := by
    apply BitVec.eq_of_toNat_eq
    have hmul : rec.bitPos * 128 + lo = lo + (rec.bitPos * 2) * 64 := by omega
    rw [BitVec.toNat_and, hzN, show (0x3f#32 : W32).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (2 : Nat) ^ 6 = 64 from rfl,
      hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo64,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hand31 : c1IdxOfHw (wnafRecHw base rec) = base + rec.absVal / 2 := by
    unfold c1IdxOfHw
    rw [BitVec.toNat_and, hzN, show (31#32 : W32).toNat = 2 ^ 5 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (2 : Nat) ^ 5 = 32 from rfl]
    dsimp only [lo, idx]; cases rec.isNeg <;> simp <;> omega
  have hbit : c1BitOfHw (wnafRecHw base rec) = rec.bitPos := by
    unfold c1BitOfHw
    change ((((wnafRecHw base rec).zeroExtend 32) >>> 7)).toNat = rec.bitPos
    rw [BitVec.toNat_ushiftRight, hzN, Nat.shiftRight_eq_div_pow]; omega
  have hfL := cmd_fields_fin64 ⟨lo, hlo64⟩ ⟨3, by decide⟩
  have hfM := cmd_fields_fin64 ⟨lo, hlo64⟩ ⟨2, by decide⟩
  have hloMod : lo % 32 = base + rec.absVal / 2 :=
    by dsimp only [lo, idx]; cases rec.isNeg <;> simp <;> omega
  have hloNeg : decide (32 ≤ lo) = rec.isNeg := by
    by_cases hn : rec.isNeg = true
    · simp only [lo, idx, hn, ↓reduceIte]; exact decide_eq_true (by omega)
    · have hf : rec.isNeg = false := Bool.eq_false_iff.mpr hn
      simp only [lo, idx, hf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact decide_eq_false (by omega)
  dsimp only at hfL hfM ⊢
  refine ⟨hand31, hand31 ▸ hslot, hbit,
    by rw [hand63]; exact hfL.1.trans hloMod,
    by rw [hand63]; exact hfM.1.trans hloMod,
    by rw [hand63]; exact hfL.2.1.trans hloNeg,
    by rw [hand63]; exact hfM.2.1.trans hloNeg,
    by rw [hand63]; exact hfL.2.2.2 (by decide),
    by rw [hand63]; exact hfL.2.2.1,
    by rw [hand63]; exact hfM.2.2.2 (by decide),
    by rw [hand63]; exact hfM.2.2.1⟩

private theorem affAdd_pt_neg_eq {px py : Nat} (hp : (AffPt.pt px py).onCurve) :
    affNeg (.pt px py) = .pt px (fpSub 0 py) := by
  have hpy : py < p256 := hp.2.1
  unfold affNeg fpOpp fpSub
  dsimp only
  rw [Nat.mod_eq_of_lt hpy, show 0 % p256 = 0 from rfl, Nat.zero_add]

theorem tableWord_repr {tblXQ tblYQ : Fin 4 → L32} {Q : AffPt}
    (hQ : Q.onCurve)
    (htblQ : ∀ j : Fin 4, MontWord (tblXQ j) ∧ MontWord (tblYQ j) ∧ 1 ≤ words32Nat (tblYQ j) ∧
      AffPt.pt (wordToFp (tblXQ j)).val (wordToFp (tblYQ j)).val = affNMul (2 * j.val + 1) Q)
    {base : Nat} {rec : WnafRec}
    (hbase : base = 0 ∨ base = 16)
    (hbp : rec.bitPos ≤ 256) (hodd : rec.absVal % 2 = 1)
    (habs : rec.absVal < (if base = 0 then 32 else 8)) :
    let hw := wnafRecHw base rec
    let entry := hw.zeroExtend 32
    let idx := c1IdxOfHw hw
    let cmdL := ((entry &&& 0x3f#32) <<< 2) ||| 3#32
    let hidx : idx < 20 := (wnafRecHw_fields hbase hbp habs).2.1
    let hidxC : ((cmdL.ushiftRight 2) &&& 31#32).toNat < 20 :=
      (wnafRecHw_fields hbase hbp habs).2.2.2.1 ▸ (wnafRecHw_fields hbase hbp habs).1 ▸ hidx
    let x2 := c1XTableWord tblXQ idx hidx
    let y2 := c2LoadYWords tblYQ cmdL hidxC
    let P_base := if base = 0 then G_aff else Q
    MontWord x2 ∧ MontWord y2 ∧
    ∃ px py : Nat, px < p256 ∧ py < p256 ∧
      affZMul rec.signedVal P_base = .pt px py ∧
      (AffPt.pt px py).onCurve ∧
      wordToFp x2 = toFp px ∧ wordToFp y2 = toFp py := by
  have hf := wnafRecHw_fields hbase hbp habs
  have hG : G_aff.onCurve := ⟨by decide, by decide, by decide⟩
  have hkOdd : 2 * (rec.absVal / 2) + 1 = rec.absVal := by omega
  have hBasePt : ∀ (xw yw : L32) (P : AffPt),
      MontWord xw → MontWord yw → P.onCurve →
      AffPt.pt (wordToFp xw).val (wordToFp yw).val = affNMul rec.absVal P →
      let yOut := if rec.isNeg then natToWords32 8 (fpSub 0 (words32Nat yw)) else yw
      MontWord xw ∧ MontWord yOut ∧
      ∃ px py : Nat, px < p256 ∧ py < p256 ∧
        affZMul rec.signedVal P = .pt px py ∧
        (AffPt.pt px py).onCurve ∧
        wordToFp xw = toFp px ∧ wordToFp yOut = toFp py := by
    intro xw yw P hxw hyw hP hpt
    have hon : (AffPt.pt (wordToFp xw).val (wordToFp yw).val).onCurve :=
      hpt ▸ affNMul_onCurve hP rec.absVal
    cases hneg : rec.isNeg with
    | false =>
      refine ⟨hxw, hyw, (wordToFp xw).val, (wordToFp yw).val, (wordToFp xw).isLt,
        (wordToFp yw).isLt,
        ?_, hon, (Fin.ext (Nat.mod_eq_of_lt (wordToFp xw).isLt)).symm,
        (Fin.ext (Nat.mod_eq_of_lt (wordToFp yw).isLt)).symm⟩
      simp only [WnafRec.signedVal, hneg, Bool.false_eq_true, ↓reduceIte, affZMul]
      exact hpt.symm
    | true =>
      have hyOutW : MontWord (natToWords32 8 (fpSub 0 (words32Nat yw))) :=
        montWord_natToWords32 (fpSub_lt ..)
      have hyOutFp : wordToFp (natToWords32 8 (fpSub 0 (words32Nat yw))) = - wordToFp yw :=
        wordToFp_neg yw
      have hnegPt : affZMul rec.signedVal P = .pt (wordToFp xw).val (fpSub 0 (wordToFp yw).val) :=
        by
        simp only [WnafRec.signedVal, hneg, ↓reduceIte, affZMul]
        cases hval : rec.absVal with
        | zero => omega
        | succ m =>
          have hns : -(Int.ofNat (m + 1)) = Int.negSucc m := rfl
          change (match -(Int.ofNat (m + 1)) with
            | Int.ofNat n => affNMul n P
            | Int.negSucc n => affNeg (affNMul (n + 1) P)) = _
          rw [hns]; dsimp only; rw [← hval, ← hpt]
          exact affAdd_pt_neg_eq hon
      have hfpSub : toFp (fpSub 0 (wordToFp yw).val) = - wordToFp yw := by
        have h1 : toFp (fpSub 0 (wordToFp yw).val) = toFp 0 - toFp (wordToFp yw).val := toFp_sub 0 _
        have h2 : toFp (wordToFp yw).val = wordToFp yw :=
          Fin.ext (Nat.mod_eq_of_lt (wordToFp yw).isLt)
        rw [h1, h2, show toFp 0 = (0 : Fin p256) from rfl]; grobner
      refine ⟨hxw, hyOutW, (wordToFp xw).val, fpSub 0 (wordToFp yw).val,
        (wordToFp xw).isLt, fpSub_lt .., hnegPt, hnegPt ▸ affZMul_onCurve hP _,
        (Fin.ext (Nat.mod_eq_of_lt (wordToFp xw).isLt)).symm, hyOutFp.trans hfpSub.symm⟩
  dsimp only [c1XTableWord, c2LoadYWords]
  simp only [hf.2.2.2.2.2.1]
  rcases hbase with rfl | rfl
  · simp only [↓reduceIte]
    have hlt16 : c1IdxOfHw (wnafRecHw 0 rec) < 16 := by rw [hf.1]; simp at habs; omega
    have hlt16' : (((((wnafRecHw 0 rec).zeroExtend 32 &&& 0x3f#32) <<< 2 ||| 3#32).ushiftRight 2)
      &&& 31#32).toNat < 16 := by
      rw [hf.2.2.2.1]; simp at habs; omega
    rw [dite_eq_left hlt16, dite_eq_left hlt16']
    have hidxEq : (⟨c1IdxOfHw (wnafRecHw 0 rec), hlt16⟩ : Fin 16) =
        ⟨((((wnafRecHw 0 rec).zeroExtend 32 &&& 0x3f#32) <<< 2 ||| 3#32).ushiftRight 2 &&&
          31#32).toNat, hlt16'⟩ :=
      Fin.ext (hf.1.trans hf.2.2.2.1.symm)
    have hGeq := tblGAff_eq_affNMul ⟨c1IdxOfHw (wnafRecHw 0 rec), hlt16⟩
    unfold tblGAff at hGeq
    have hxf : (wordToFp (tblXGWords ⟨c1IdxOfHw (wnafRecHw 0 rec), hlt16⟩)).val =
        fromMont (words32Nat (tblXGWords ⟨c1IdxOfHw (wnafRecHw 0 rec), hlt16⟩)) :=
      Nat.mod_eq_of_lt (fromMont_lt _)
    have hyf : (wordToFp (tblYGWords ⟨c1IdxOfHw (wnafRecHw 0 rec), hlt16⟩)).val =
        fromMont (words32Nat (tblYGWords ⟨c1IdxOfHw (wnafRecHw 0 rec), hlt16⟩)) :=
      Nat.mod_eq_of_lt (fromMont_lt _)
    have h2k : 2 * c1IdxOfHw (wnafRecHw 0 rec) + 1 = rec.absVal := by rw [hf.1]; omega
    have hres := hBasePt _ _ G_aff
      ⟨by unfold tblXGWords rodataSlice; rw [List.length_map, List.length_range], tblXG_lt_p256 _⟩
      ⟨by unfold tblYGWords rodataSlice; rw [List.length_map, List.length_range], tblYG_lt_p256 _⟩
      hG (by rw [hxf, hyf, hGeq, h2k])
    rw [← hidxEq]; exact hres
  · simp only [show ¬ ((16 : Nat) = 0) by decide, ↓reduceIte]
    have hge16 : ¬ (c1IdxOfHw (wnafRecHw 16 rec) < 16) := by rw [hf.1]; omega
    have hge16' : ¬ (((((wnafRecHw 16 rec).zeroExtend 32 &&& 0x3f#32) <<< 2 ||| 3#32).ushiftRight 2)
      &&& 31#32).toNat < 16 := by
      rw [hf.2.2.2.1]; omega
    rw [dite_eq_right hge16, dite_eq_right hge16']
    have hidxEq : (⟨c1IdxOfHw (wnafRecHw 16 rec) - 16, by omega⟩ : Fin 4) =
        ⟨((((wnafRecHw 16 rec).zeroExtend 32 &&& 0x3f#32) <<< 2 ||| 3#32).ushiftRight 2 &&&
          31#32).toNat - 16, by omega⟩ :=
      Fin.ext (by dsimp only; rw [hf.1, hf.2.2.2.1])
    have hq := htblQ ⟨c1IdxOfHw (wnafRecHw 16 rec) - 16, by omega⟩
    have h2k : 2 * (c1IdxOfHw (wnafRecHw 16 rec) - 16) + 1 = rec.absVal := by rw [hf.1]; omega
    have hres := hBasePt _ _ Q hq.1 hq.2.1 hQ (by rw [hq.2.2.2, h2k])
    rw [← hidxEq]; exact hres

private theorem list_getD_eq_getElem {α : Type} (l : List α) (d : α) {i : Nat} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem wnafOrdered_getD_le {w minB : Nat} {l : List WnafRec}
    (ho : WnafOrdered w minB l) :
    ∀ (i j : Nat), i < j → j < l.length →
      (l.getD i ⟨0, false, 0⟩).bitPos < (l.getD j ⟨0, false, 0⟩).bitPos := by
  induction l generalizing minB with
  | nil => intro _ _ _ h; cases h
  | cons r tl ih =>
    intro i j hij hj
    cases j with
    | zero => cases hij
    | succ j' =>
      cases i with
      | zero =>
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        have hmem : tl.getD j' ⟨0, false, 0⟩ ∈ tl := by
          have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
          rw [list_getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
        have hmin : r.bitPos + w ≤ (tl.getD j' ⟨0, false, 0⟩).bitPos := by
          have hgo : ∀ (mb : Nat) (xs : List WnafRec), WnafOrdered w mb xs →
              ∀ x ∈ xs, mb ≤ x.bitPos := fun mb xs => by
            induction xs generalizing mb with
            | nil => intro _ _ hx; cases hx
            | cons a t iht =>
              intro ha x hx
              rcases List.mem_cons.mp hx with rfl | hxt
              · exact ha.1
              · have := iht (a.bitPos + w) ha.2.2.2 x hxt; have := ha.1; omega
          exact hgo (r.bitPos + w) tl ho.2.2.2 _ hmem
        have hw0 : 0 < w := by
          cases w with
          | zero =>
            have h1 := ho.2.1; have h2 := ho.2.2.1; simp at h2; omega
          | succ _ => exact Nat.zero_lt_succ _
        omega
      | succ i' =>
        simp only [List.getD_cons_succ]
        exact ih ho.2.2.2 i' j' (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)

private theorem wnafEval_take_succ (l : List WnafRec) {m : Nat} (hm : m < l.length) :
    wnafEval (l.take (m + 1)) =
      wnafEval (l.take m) + (l.getD m ⟨0, false, 0⟩).signedVal * (2 : Int) ^ (l.getD m ⟨0, false,
        0⟩).bitPos := by
  have htake : l.take (m + 1) = l.take m ++ [l.getD m ⟨0, false, 0⟩] := by
    rw [list_getD_eq_getElem _ _ hm]
    induction l generalizing m with
    | nil => cases hm
    | cons a tl ih =>
      cases m with
      | zero => rfl
      | succ j =>
        simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
        exact congrArg (a :: ·) (ih (Nat.lt_of_succ_lt_succ hm))
  have happ : ∀ a b : List WnafRec, wnafEval (a ++ b) = wnafEval a + wnafEval b := fun a b => by
    induction a with
    | nil => simp [wnafEval]
    | cons r tl ih => simp only [List.cons_append, wnafEval, ih]; omega
  rw [htake, happ, wnafEval, wnafEval, Int.add_zero]

private theorem affNMul_pow2_add' {A B : AffPt} (hA : A.onCurve) (hB : B.onCurve) (k : Nat) :
    affNMul (2 ^ k) (affAdd A B) = affAdd (affNMul (2 ^ k) A) (affNMul (2 ^ k) B) := by
  induction k with
  | zero => simp [affNMul, affAdd_inf_left]
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_comm, affNMul_two_mul (affAdd_onCurve hA hB),
      affNMul_two_mul hA, affNMul_two_mul hB, ih]
    have hAj := affNMul_onCurve hA (2 ^ j)
    have hBj := affNMul_onCurve hB (2 ^ j)
    rw [affAdd_assoc hAj hBj (affAdd_onCurve hAj hBj),
      ← affAdd_assoc hBj hAj hBj, affAdd_comm hBj hAj,
      affAdd_assoc hAj hBj hBj, ← affAdd_assoc hAj hAj (affAdd_onCurve hBj hBj)]

private theorem affNMul_pow2_zmul' {P : AffPt} (hP : P.onCurve) (z : Int) (k : Nat) :
    affNMul (2 ^ k) (affZMul z P) = affZMul (z * (2 : Int) ^ k) P := by
  induction k with
  | zero => simp [affNMul, affAdd_inf_left]
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_comm, affNMul_two_mul (affZMul_onCurve hP z), ih,
      ← affZMul_two_mul hP, Int.pow_succ]
    congr 1; grind

private theorem affNMul_pow2_dbl' {P : AffPt} (hP : P.onCurve) (k : Nat) :
    affNMul (2 ^ k) (affAdd P P) = affNMul (2 ^ (k + 1)) P := by
  induction k with
  | zero => simp [affNMul, affAdd_inf_left]
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_comm, affNMul_two_mul (affAdd_onCurve hP hP), ih,
      ← affNMul_two_mul hP]
    congr 1; rw [Nat.pow_succ, Nat.pow_succ]; grind

private theorem affNMul_pow2_mul' {P : AffPt} (hP : P.onCurve) (a b : Nat) :
    affNMul (2 ^ a) (affNMul (2 ^ b) P) = affNMul (2 ^ (a + b)) P := by
  induction a with
  | zero => simp [affNMul, affAdd_inf_left]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm, affNMul_two_mul (affNMul_onCurve hP _), ih,
      ← affNMul_two_mul hP, show k + 1 + b = (k + b) + 1 by omega, Nat.pow_succ, Nat.mul_comm]

private theorem affNMul_inf' (n : Nat) : affNMul n .inf = .inf := by
  induction n with
  | zero => rfl
  | succ k ih => simp [affNMul, ih, affAdd_inf_left]

theorem megaBuildDbls_spec {x1 y1 z1 : L32} {P : AffPt} (k : Nat)
    (hr : JacWordsRepr x1 y1 z1 false P) :
    let res := megaBuildDbls x1 y1 z1 k
    (∀ c ∈ res.1, c.valid) ∧
    res.2.1.length = k ∧
    (∀ d ∈ res.2.1, d.valid) ∧
    (∀ c ∈ res.2.2.1, c.valid) ∧
    (∀ c ∈ res.2.2.2.1, c.valid) ∧
    JacWordsRepr res.2.2.2.2.2.1 res.2.2.2.2.2.2.1 res.2.2.2.2.2.2.2 false (affNMul (2 ^ k) P) := by
  induction k generalizing x1 y1 z1 P with
  | zero =>
    refine ⟨(fun _ h => by cases h), rfl, (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h), ?_⟩
    simpa [megaBuildDbls, affNMul, affAdd_inf_left] using hr
  | succ j ih =>
    have hP : P.onCurve := by rcases hr with ⟨_, _, _, _, _, _, _, _, hon, _⟩; exact hon
    have hgo : ∀ (b : MegaDblBundle), b = mkMegaDbl x1 y1 z1 →
        let (c0r, c1r, c2r, c3r, _, fx, fy, fz) := megaBuildDbls b.x3 b.y3 b.z3 j
        (∀ c ∈ (C0P1Cmd.dbl b.toC0 :: c0r), c.valid) ∧
        (b.toC1 z1 :: c1r).length = j + 1 ∧
        (∀ d ∈ (b.toC1 z1 :: c1r), d.valid) ∧
        (∀ c ∈ (C2P1Cmd.dbl b.x3 b.y3 :: c2r), c.valid) ∧
        (∀ c ∈ (b.toC3 x1 z1 :: c3r), c.valid) ∧
        JacWordsRepr fx fy fz false (affNMul (2 ^ (j + 1)) P) := by
      intro b hb
      have hval : MontWord b.x3 ∧ MontWord b.y3 ∧ MontWord b.z3 ∧
          b.toC0.valid ∧ (b.toC1 z1).valid ∧
          (c0DblBodySpec x1 y1 z1 b.toC0).2 = (b.x3, b.y3, b.z3) ∧
          (c2DblBodySpec x1 y1 z1 b.x3 b.y3).2 = b.z3 := by
        rw [hb]; exact mkMegaDbl_valid hr.2.2.1.1
      have hrep : JacWordsRepr b.x3 b.y3 b.z3 false (affAdd P P) := by
        rw [hb]; exact mkMegaDbl_repr hr
      have hc3 : (b.toC3 x1 z1).valid := by
        rw [hb]; exact MegaDblBundle.toC3_valid hr.1.1 hr.2.2.1.1
      have hrest := ih hrep
      refine ⟨fun c hc => ?_, by simp [hrest.2.1], fun d hd => ?_, fun c hc => ?_, fun c hc => ?_,
        ?_⟩
      · rcases List.mem_cons.mp hc with rfl | htl
        · exact hval.2.2.2.1
        · exact hrest.1 c htl
      · rcases List.mem_cons.mp hd with rfl | htl
        · exact hval.2.2.2.2.1
        · exact hrest.2.2.1 d htl
      · rcases List.mem_cons.mp hc with rfl | htl
        · exact ⟨hval.1.1, hval.1.2, hval.2.1.1, hval.2.1.2⟩
        · exact hrest.2.2.2.1 c htl
      · rcases List.mem_cons.mp hc with rfl | htl
        · exact hc3
        · exact hrest.2.2.2.2.1 c htl
      · rw [← affNMul_pow2_dbl' hP j]; exact hrest.2.2.2.2.2
    exact hgo (mkMegaDbl x1 y1 z1) rfl

private theorem c0DblBodySpec_eq_bundle (x1 y1 z1 : L32) :
    let b := mkMegaDbl x1 y1 z1
    (c0DblBodySpec x1 y1 z1 b.toC0).2 = (b.x3, b.y3, b.z3) := by
  unfold c0DblBodySpec MegaDblBundle.toC0 mkMegaDbl
  generalize montMul = mm
  generalize fpAdd = fa
  generalize fpSub = fs
  rfl

private theorem megaBuildDbls_succ (x1 y1 z1 : L32) (j : Nat)
    (b : MegaDblBundle) (hb : b = mkMegaDbl x1 y1 z1) :
    megaBuildDbls x1 y1 z1 (j + 1) =
      let (c0r, c1r, c2r, c3r, ar, fx, fy, fz) := megaBuildDbls b.x3 b.y3 b.z3 j
      (.dbl b.toC0 :: c0r, b.toC1 z1 :: c1r, .dbl b.x3 b.y3 :: c2r,
       b.toC3 x1 z1 :: c3r, .dbl x1 y1 z1 b :: ar, fx, fy, fz) := by
  subst hb; rfl

theorem megaBuildDbls_c0Loop {x1 y1 z1 : L32} (k : Nat) (isInf : Bool) :
    let res := megaBuildDbls x1 y1 z1 k
    let loop := c0P1LoopSpec x1 y1 z1 isInf res.1
    loop.2.1 = res.2.2.2.2.2.1 ∧ loop.2.2.1 = res.2.2.2.2.2.2.1 ∧
    loop.2.2.2.1 = res.2.2.2.2.2.2.2 ∧ loop.2.2.2.2 = isInf := by
  induction k generalizing x1 y1 z1 with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ j ih =>
    have hgo : ∀ (b : MegaDblBundle), b = mkMegaDbl x1 y1 z1 →
        let res := megaBuildDbls x1 y1 z1 (j + 1)
        let loop := c0P1LoopSpec x1 y1 z1 isInf res.1
        loop.2.1 = res.2.2.2.2.2.1 ∧ loop.2.2.1 = res.2.2.2.2.2.2.1 ∧
        loop.2.2.2.1 = res.2.2.2.2.2.2.2 ∧ loop.2.2.2.2 = isInf := by
      intro b hb
      dsimp only
      rw [megaBuildDbls_succ x1 y1 z1 j b hb]
      dsimp only
      have hd : (c0DblBodySpec x1 y1 z1 b.toC0).2 = (b.x3, b.y3, b.z3) := by
        rw [hb]; exact c0DblBodySpec_eq_bundle x1 y1 z1
      simp only [c0P1LoopSpec]
      have hx : (c0DblBodySpec x1 y1 z1 b.toC0).2.1 = b.x3 := congrArg Prod.fst hd
      have hy : (c0DblBodySpec x1 y1 z1 b.toC0).2.2.1 = b.y3 := congrArg (fun t => t.2.1) hd
      have hz : (c0DblBodySpec x1 y1 z1 b.toC0).2.2.2 = b.z3 := congrArg (fun t => t.2.2) hd
      rw [hx, hy, hz]
      exact ih
    exact hgo (mkMegaDbl x1 y1 z1) rfl

private theorem c0P1LoopSpec_cons_dbl (x1 y1 z1 : L32) (isInf : Bool) (d : C0DblData)
    (tl : List C0P1Cmd) :
    (c0P1LoopSpec x1 y1 z1 isInf (.dbl d :: tl)).2 =
      let r := c0DblBodySpec x1 y1 z1 d
      (c0P1LoopSpec r.2.1 r.2.2.1 r.2.2.2 isInf tl).2 := by
  conv => lhs; unfold c0P1LoopSpec

private theorem c0P1LoopSpec_cons_madd (x1 y1 z1 : L32) (isInf : Bool) (cmd : W32) (m : C0MaddData)
    (tl : List C0P1Cmd) :
    (c0P1LoopSpec x1 y1 z1 isInf (.madd cmd m :: tl)).2 =
      let r := c0MaddBodySpec x1 y1 z1 isInf m
      (c0P1LoopSpec r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 tl).2 := by
  rw [c0P1LoopSpec.eq_4]

private theorem c0P1LoopSpec_singleton_madd (x1 y1 z1 : L32) (isInf : Bool) (cmd : W32)
    (m : C0MaddData) :
    (c0P1LoopSpec x1 y1 z1 isInf [.madd cmd m]).2 = (c0MaddBodySpec x1 y1 z1 isInf m).2 := by
  rw [c0P1LoopSpec_cons_madd]
  generalize c0MaddBodySpec x1 y1 z1 isInf m = r
  rcases r with ⟨_, x, y, z, i⟩
  rfl

private theorem mkMegaMadd_valid_eq {entry : W32} {x2 y2 x1 y1 z1 : L32}
    {b : MegaMaddBundle} (hb : b = mkMegaMadd entry x2 y2 x1 y1 z1)
    (hidx : (entry &&& 31#32).toNat < 20)
    (hx2 : MontWord x2) (hx1 : MontWord x1) (hz1 : MontWord z1) :
    (C0P1Cmd.madd b.cmd b.toC0).valid ∧ (b.toC1 x1 z1).valid ∧ b.toC2.valid ∧
    (c0MaddBodySpec x1 y1 z1 false b.toC0).2 = (b.outX, b.outY, b.outZ, b.outInf) := by
  subst hb
  exact mkMegaMadd_valid hidx hx2 hx1 hz1

private theorem c0P1LoopSpec_append_state (x1 y1 z1 : L32) (isInf : Bool) (a b : List C0P1Cmd) :
    (c0P1LoopSpec x1 y1 z1 isInf (a ++ b)).2 =
      let s1 := (c0P1LoopSpec x1 y1 z1 isInf a).2
      (c0P1LoopSpec s1.1 s1.2.1 s1.2.2.1 s1.2.2.2 b).2 := by
  induction a generalizing x1 y1 z1 isInf with
  | nil => rfl
  | cons cmd tl ih =>
    cases cmd with
    | load _ nx ny nz => exact ih nx ny nz false
    | dbl d =>
      rw [List.cons_append, c0P1LoopSpec_cons_dbl, c0P1LoopSpec_cons_dbl]
      generalize c0DblBodySpec x1 y1 z1 d = r
      exact ih r.2.1 r.2.2.1 r.2.2.2 isInf
    | madd cmd m =>
      rw [List.cons_append, c0P1LoopSpec_cons_madd, c0P1LoopSpec_cons_madd]
      generalize c0MaddBodySpec x1 y1 z1 isInf m = r
      exact ih r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2

private theorem megaShamirBuild_step_true (tblXQ tblYQ : Fin 4 → L32) (r1 r2 : List WnafRec)
    (f n1 n2 curPos : Nat) (x1 y1 z1 : L32)
    (hw : BitVec 16) (n1' n2' : Nat)
    (hpk : c1PickEntry r1 r2 n1 n2 = some (hw, n1', n2'))
    (hidxLt : c1IdxOfHw hw < 20)
    (hidxCLt : (((((hw.zeroExtend 32 &&& 0x3f#32) <<< 2) ||| 3#32).ushiftRight 2) &&& 31#32).toNat <
      20) :
    let entry := hw.zeroExtend 32
    let cmdL := ((entry &&& 0x3f#32) <<< 2) ||| 3#32
    let x2 := c1XTableWord tblXQ (c1IdxOfHw hw) hidxLt
    let y2 := c2LoadYWords tblYQ cmdL hidxCLt
    let rest := megaShamirBuild tblXQ tblYQ r1 r2 f n1' n2' false (c1BitOfHw hw) x2 y2 constRPWords
    megaShamirBuild tblXQ tblYQ r1 r2 (f + 1) n1 n2 true curPos x1 y1 z1 =
      ⟨.load cmdL x2 y2 constRPWords :: rest.c0Cmds,
       .load :: rest.c1Steps, rest.c1TailDbls,
       .load cmdL x2 :: rest.c2Cmds, rest.c3Cmds,
       .load entry x2 y2 :: rest.atoms,
       rest.outX, rest.outY, rest.outZ, rest.outInf⟩ := by
  dsimp only [megaShamirBuild]
  rw [hpk]
  dsimp only
  rw [dite_eq_left hidxLt, dite_eq_left hidxCLt]
  rfl

private theorem megaShamirBuild_step_false (tblXQ tblYQ : Fin 4 → L32) (r1 r2 : List WnafRec)
    (f n1 n2 curPos : Nat) (x1 y1 z1 : L32)
    (hw : BitVec 16) (n1' n2' : Nat)
    (hpk : c1PickEntry r1 r2 n1 n2 = some (hw, n1', n2'))
    (hidxLt : c1IdxOfHw hw < 20)
    (hidxCLt : (((((hw.zeroExtend 32 &&& 0x3f#32) <<< 2) ||| 3#32).ushiftRight 2) &&& 31#32).toNat <
      20)
    (b : MegaMaddBundle)
    (hb : b = mkMegaMadd (hw.zeroExtend 32) (c1XTableWord tblXQ (c1IdxOfHw hw) hidxLt)
      (c2LoadYWords tblYQ ((((hw.zeroExtend 32 &&& 0x3f#32) <<< 2) ||| 3#32)) hidxCLt)
      (megaBuildDbls x1 y1 z1 (curPos - c1BitOfHw hw)).2.2.2.2.2.1
      (megaBuildDbls x1 y1 z1 (curPos - c1BitOfHw hw)).2.2.2.2.2.2.1
      (megaBuildDbls x1 y1 z1 (curPos - c1BitOfHw hw)).2.2.2.2.2.2.2) :
    let dRes := megaBuildDbls x1 y1 z1 (curPos - c1BitOfHw hw)
    let entry := hw.zeroExtend 32
    let cmdM := ((entry &&& 0x3f#32) <<< 2) ||| 2#32
    let x2 := c1XTableWord tblXQ (c1IdxOfHw hw) hidxLt
    let y2 := c2LoadYWords tblYQ ((((entry &&& 0x3f#32) <<< 2) ||| 3#32)) hidxCLt
    let rest := megaShamirBuild tblXQ tblYQ r1 r2 f n1' n2' b.outInf (c1BitOfHw hw)
      b.outX b.outY b.outZ
    megaShamirBuild tblXQ tblYQ r1 r2 (f + 1) n1 n2 false curPos x1 y1 z1 =
      ⟨dRes.1 ++ [.madd cmdM b.toC0] ++ rest.c0Cmds,
       .madd dRes.2.1 (b.toC1 dRes.2.2.2.2.2.1 dRes.2.2.2.2.2.2.2) :: rest.c1Steps,
       rest.c1TailDbls,
       dRes.2.2.1 ++ [b.toC2] ++ rest.c2Cmds,
       dRes.2.2.2.1 ++ [b.toC3 dRes.2.2.2.2.2.1 dRes.2.2.2.2.2.2.1 dRes.2.2.2.2.2.2.2] ++
         rest.c3Cmds,
       dRes.2.2.2.2.1 ++ [.madd entry x2 y2 dRes.2.2.2.2.2.1 dRes.2.2.2.2.2.2.1
         dRes.2.2.2.2.2.2.2 b] ++ rest.atoms,
       rest.outX, rest.outY, rest.outZ, rest.outInf⟩ := by
  dsimp only [megaShamirBuild]
  rw [hpk]
  dsimp only
  rw [dite_eq_left hidxLt, dite_eq_left hidxCLt]
  subst hb
  rfl

theorem megaShamirBuild_spec {tblXQ tblYQ : Fin 4 → L32} {Q : AffPt}
    (hQ : Q.onCurve)
    (htblQ : ∀ j : Fin 4, MontWord (tblXQ j) ∧ MontWord (tblYQ j) ∧ 1 ≤ words32Nat (tblYQ j) ∧
      AffPt.pt (wordToFp (tblXQ j)).val (wordToFp (tblYQ j)).val = affNMul (2 * j.val + 1) Q)
    {r1 r2 : List WnafRec}
    (ho1 : WnafOrdered 6 0 r1) (hb1 : ∀ r ∈ r1, r.bitPos ≤ 256)
    (ho2 : WnafOrdered 4 0 r2) (hb2 : ∀ r ∈ r2, r.bitPos ≤ 256) :
    ∀ (f n1 n2 : Nat) (isInf : Bool) (curPos : Nat) (x1 y1 z1 : L32) (acc : AffPt),
      f = n1 + n2 → n1 ≤ r1.length → n2 ≤ r2.length →
      (isInf = false →
        (∀ i < n1, (r1.getD i ⟨0, false, 0⟩).bitPos ≤ curPos) ∧
        (∀ i < n2, (r2.getD i ⟨0, false, 0⟩).bitPos ≤ curPos)) →
      JacWordsRepr x1 y1 z1 isInf acc →
      let out := megaShamirBuild tblXQ tblYQ r1 r2 f n1 n2 isInf curPos x1 y1 z1
      let c0Loop := c0P1LoopSpec x1 y1 z1 isInf out.c0Cmds
      (∀ c ∈ out.c0Cmds, c.valid) ∧
      c1ShamirValid r1 r2 f n1 n2 isInf curPos out.c1Steps out.c1TailDbls ∧
      (∀ c ∈ out.c2Cmds, c.valid) ∧
      (isInf = true → ∀ c, out.c2Cmds.head? = some c → ∃ w nx, c = .load w nx) ∧
      (∀ c ∈ out.c3Cmds, c.valid) ∧
      c0Loop.2 = (out.outX, out.outY, out.outZ, out.outInf) ∧
      JacWordsRepr out.outX out.outY out.outZ out.outInf
        (affAdd (affAdd (affNMul (2 ^ curPos) acc) (affZMul (wnafEval (r1.take n1)) G_aff))
          (affZMul (wnafEval (r2.take n2)) Q)) := by
  have hG : G_aff.onCurve := ⟨by decide, by decide, by decide⟩
  have hrec1 : ∀ m, m < r1.length →
      let r := r1.getD m ⟨0, false, 0⟩
      r.bitPos ≤ 256 ∧ r.absVal % 2 = 1 ∧ r.absVal < 32 := fun m hm => by
    have hmem : r1.getD m ⟨0, false, 0⟩ ∈ r1 :=
      by rw [list_getD_eq_getElem _ _ hm]; exact List.getElem_mem hm
    have hodd : ∀ (mb : Nat) (l : List WnafRec), WnafOrdered 6 mb l →
        ∀ x ∈ l, x.absVal % 2 = 1 ∧ x.absVal < 32 := fun mb l => by
      induction l generalizing mb with
      | nil => intro _ _ hx; cases hx
      | cons a tl ih =>
        intro ha x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact ⟨ha.2.1, ha.2.2.1⟩
        · exact ih (a.bitPos + 6) ha.2.2.2 x hxt
    exact ⟨hb1 _ hmem, (hodd 0 r1 ho1 _ hmem).1, (hodd 0 r1 ho1 _ hmem).2⟩
  have hrec2 : ∀ m, m < r2.length →
      let r := r2.getD m ⟨0, false, 0⟩
      r.bitPos ≤ 256 ∧ r.absVal % 2 = 1 ∧ r.absVal < 8 := fun m hm => by
    have hmem : r2.getD m ⟨0, false, 0⟩ ∈ r2 :=
      by rw [list_getD_eq_getElem _ _ hm]; exact List.getElem_mem hm
    have hodd : ∀ (mb : Nat) (l : List WnafRec), WnafOrdered 4 mb l →
        ∀ x ∈ l, x.absVal % 2 = 1 ∧ x.absVal < 8 := fun mb l => by
      induction l generalizing mb with
      | nil => intro _ _ hx; cases hx
      | cons a tl ih =>
        intro ha x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact ⟨ha.2.1, ha.2.2.1⟩
        · exact ih (a.bitPos + 4) ha.2.2.2 x hxt
    exact ⟨hb2 _ hmem, (hodd 0 r2 ho2 _ hmem).1, (hodd 0 r2 ho2 _ hmem).2⟩
  intro f
  induction f with
  | zero =>
    intro n1 n2 isInf curPos x1 y1 z1 acc hf _ _ _ hrepr
    have hn1 : n1 = 0 := by omega
    have hn2 : n2 = 0 := by omega
    subst hn1 hn2
    cases isInf with
    | true =>
      dsimp only [megaShamirBuild, c0P1LoopSpec, c1ShamirValid]
      dsimp only [JacWordsRepr] at hrepr
      subst hrepr
      refine ⟨(fun _ h => by cases h), ⟨rfl, rfl, (fun _ h => by cases h)⟩,
        (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h), rfl, ?_⟩
      simp [JacWordsRepr, affNMul_inf', wnafEval, affZMul, affNMul, affAdd_inf_left]
    | false =>
      have hD := megaBuildDbls_spec curPos hrepr
      have hDL := megaBuildDbls_c0Loop (x1 := x1) (y1 := y1) (z1 := z1) curPos false
      dsimp only [megaShamirBuild, c1ShamirValid]
      refine ⟨hD.1, ⟨rfl, hD.2.1, hD.2.2.1⟩, hD.2.2.2.1, (fun h => by cases h),
        hD.2.2.2.2.1, Prod.ext hDL.1 (Prod.ext hDL.2.1 (Prod.ext hDL.2.2.1 hDL.2.2.2)), ?_⟩
      have htarget : affAdd (affAdd (affNMul (2 ^ curPos) acc) (affZMul (wnafEval (r1.take 0))
        G_aff))
          (affZMul (wnafEval (r2.take 0)) Q) = affNMul (2 ^ curPos) acc := by
        have hinfR : ∀ P : AffPt, affAdd P .inf = P := fun P => by cases P <;> rfl
        simp only [List.take_zero, wnafEval, affZMul, affNMul, hinfR]
      rw [htarget]; exact hD.2.2.2.2.2
  | succ f' ih =>
    intro n1 n2 isInf curPos x1 y1 z1 acc hf hn1 hn2 hcur hrepr
    have hpick : ∃ (base : Nat) (rec : WnafRec) (n1' n2' : Nat),
        (base = 0 ∨ base = 16) ∧
        c1PickEntry r1 r2 n1 n2 = some (wnafRecHw base rec, n1', n2') ∧
        f' = n1' + n2' ∧ n1' ≤ r1.length ∧ n2' ≤ r2.length ∧
        rec.bitPos ≤ 256 ∧ rec.absVal % 2 = 1 ∧ rec.absVal < (if base = 0 then 32 else 8) ∧
        (∀ i < n1', (r1.getD i ⟨0, false, 0⟩).bitPos ≤ rec.bitPos) ∧
        (∀ i < n2', (r2.getD i ⟨0, false, 0⟩).bitPos ≤ rec.bitPos) ∧
        (isInf = false → rec.bitPos ≤ curPos) ∧
        ((base = 0 ∧ n1 = n1' + 1 ∧ n2 = n2' ∧ rec = r1.getD n1' ⟨0, false, 0⟩) ∨
         (base = 16 ∧ n1 = n1' ∧ n2 = n2' + 1 ∧ rec = r2.getD n2' ⟨0, false, 0⟩)) := by
      cases n1 with
      | zero =>
        cases n2 with
        | zero => omega
        | succ m2 =>
          have hr2 := hrec2 m2 (by omega)
          refine ⟨16, r2.getD m2 ⟨0, false, 0⟩, 0, m2, Or.inr rfl, rfl, by omega, by omega,
            by omega,
            hr2.1, hr2.2.1,
            (by simp only [show ¬ ((16 : Nat) = 0) by decide, ↓reduceIte]; exact hr2.2.2),
            (fun _ h => by cases h),
            fun i hi => Nat.le_of_lt (wnafOrdered_getD_le ho2 i m2 hi (by omega)),
            fun hF => (hcur hF).2 m2 (Nat.lt_succ_self _), Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
      | succ m1 =>
        cases n2 with
        | zero =>
          have hr1 := hrec1 m1 (by omega)
          refine ⟨0, r1.getD m1 ⟨0, false, 0⟩, m1, 0, Or.inl rfl, rfl, by omega, by omega, by omega,
            hr1.1, hr1.2.1, by simp only [↓reduceIte]; exact hr1.2.2,
            fun i hi => Nat.le_of_lt (wnafOrdered_getD_le ho1 i m1 hi (by omega)),
            (fun _ h => by cases h),
            fun hF => (hcur hF).1 m1 (Nat.lt_succ_self _), Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
        | succ m2 =>
          by_cases hlt : (r1.getD m1 ⟨0, false, 0⟩).bitPos < (r2.getD m2 ⟨0, false, 0⟩).bitPos
          · have hr2 := hrec2 m2 (by omega)
            refine ⟨16, r2.getD m2 ⟨0, false, 0⟩, m1 + 1, m2, Or.inr rfl,
              by simp only [c1PickEntry, hlt, ↓reduceIte], by omega, by omega, by omega, hr2.1,
                hr2.2.1,
              by simp only [show ¬ ((16 : Nat) = 0) by decide, ↓reduceIte]; exact hr2.2.2,
              fun i hi => by
                by_cases him : i = m1
                · subst him; omega
                · exact Nat.le_trans
                    (Nat.le_of_lt (wnafOrdered_getD_le ho1 i m1 (by omega) (by omega))) (by omega),
              fun i hi => Nat.le_of_lt (wnafOrdered_getD_le ho2 i m2 hi (by omega)),
              fun hF => (hcur hF).2 m2 (Nat.lt_succ_self _), Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
          · have hr1 := hrec1 m1 (by omega)
            refine ⟨0, r1.getD m1 ⟨0, false, 0⟩, m1, m2 + 1, Or.inl rfl,
              by simp only [c1PickEntry, hlt, ↓reduceIte], by omega, by omega, by omega, hr1.1,
                hr1.2.1,
              by simp only [↓reduceIte]; exact hr1.2.2,
              fun i hi => Nat.le_of_lt (wnafOrdered_getD_le ho1 i m1 hi (by omega)),
              fun i hi => by
                by_cases him : i = m2
                · subst him; omega
                · exact Nat.le_trans
                    (Nat.le_of_lt (wnafOrdered_getD_le ho2 i m2 (by omega) (by omega))) (by omega),
              fun hF => (hcur hF).1 m1 (Nat.lt_succ_self _), Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    obtain ⟨base, rec, n1', n2', hbase, hpk, hf', hn1', hn2', hbp, hodd, habs,
      hcur1', hcur2', hleCur, hbranch⟩ := hpick
    have hwf := wnafRecHw_fields hbase hbp habs
    have htbl := tableWord_repr hQ htblQ hbase hbp hodd habs
    let hw := wnafRecHw base rec
    let entry := hw.zeroExtend 32
    let cmdL := ((entry &&& 0x3f#32) <<< 2) ||| 3#32
    let cmdM := ((entry &&& 0x3f#32) <<< 2) ||| 2#32
    have hidxLt : c1IdxOfHw hw < 20 := hwf.2.1
    have hidxCLt : ((cmdL.ushiftRight 2) &&& 31#32).toNat < 20 := hwf.2.2.2.1 ▸ hwf.1 ▸ hidxLt
    have hidxMLt : ((cmdM.ushiftRight 2) &&& 31#32).toNat < 20 := hwf.2.2.2.2.1 ▸ hwf.1 ▸ hidxLt
    let x2 := c1XTableWord tblXQ (c1IdxOfHw hw) hidxLt
    let y2 := c2LoadYWords tblYQ cmdL hidxCLt
    let P_base := if base = 0 then G_aff else Q
    have hPbase : P_base.onCurve := by rcases hbase with rfl | rfl <;> simp [P_base, hG, hQ]
    obtain ⟨hx2M, hy2M, px2, py2, hpx2, hpy2, hPt2, hon2, hfpX2, hfpY2⟩ := htbl
    have hsumStep : ∀ (A : AffPt), A.onCurve →
        affAdd (affAdd (affNMul (2 ^ rec.bitPos) (affAdd A (affZMul rec.signedVal P_base)))
          (affZMul (wnafEval (r1.take n1')) G_aff)) (affZMul (wnafEval (r2.take n2')) Q) =
        affAdd (affAdd (affNMul (2 ^ rec.bitPos) A)
          (affZMul (wnafEval (r1.take n1)) G_aff)) (affZMul (wnafEval (r2.take n2)) Q) := by
      intro A hA
      have hZ2 := affZMul_onCurve hPbase rec.signedVal
      rw [affNMul_pow2_add' hA hZ2 rec.bitPos, affNMul_pow2_zmul' hPbase rec.signedVal rec.bitPos]
      have hA' := affNMul_onCurve hA (2 ^ rec.bitPos)
      have hR1' := affZMul_onCurve hG (wnafEval (r1.take n1'))
      have hR2' := affZMul_onCurve hQ (wnafEval (r2.take n2'))
      rcases hbranch with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · simp only [↓reduceIte, P_base]
        rw [wnafEval_take_succ r1 (by omega), affZMul_add hG]
        have hTerm := affZMul_onCurve hG ((r1.getD n1' ⟨0, false,
          0⟩).signedVal * (2 : Int) ^ (r1.getD n1' ⟨0, false, 0⟩).bitPos)
        rw [affAdd_assoc hA' hTerm hR1', affAdd_comm hTerm hR1']
      · simp only [show ¬ ((16 : Nat) = 0) by decide, ↓reduceIte, P_base]
        rw [wnafEval_take_succ r2 (by omega), affZMul_add hQ]
        have hTerm := affZMul_onCurve hQ ((r2.getD n2' ⟨0, false,
          0⟩).signedVal * (2 : Int) ^ (r2.getD n2' ⟨0, false, 0⟩).bitPos)
        rw [affAdd_assoc hA' hTerm hR1', affAdd_comm hTerm hR1', ← affAdd_assoc hA' hR1' hTerm,
          affAdd_assoc (affAdd_onCurve hA' hR1') hTerm hR2', affAdd_comm hTerm hR2']
    cases isInf with
    | true =>
      dsimp only [JacWordsRepr] at hrepr
      subst hrepr
      have hreprLoad : JacWordsRepr x2 y2 constRPWords false (affZMul rec.signedVal P_base) := by
        refine ⟨hx2M, hy2M, constRP_valid, px2, py2, hpx2, hpy2, hPt2, hPt2.symm ▸ hon2, ?_, ?_, ?_⟩
        · rw [toFp_fromMont_constRP]; decide
        · rw [toFp_fromMont_constRP, hfpX2]; grobner
        · rw [toFp_fromMont_constRP, hfpY2]; grobner
      have hrest := ih n1' n2' false rec.bitPos x2 y2 constRPWords (affZMul rec.signedVal P_base)
        hf' hn1' hn2' (fun _ => ⟨hcur1', hcur2'⟩) hreprLoad
      have hstepT := megaShamirBuild_step_true tblXQ tblYQ r1 r2 f' n1 n2 curPos x1 y1 z1
        hw n1' n2' hpk hidxLt hidxCLt
      dsimp only at hstepT ⊢
      rw [hstepT, hwf.2.2.1]
      dsimp only [c1ShamirValid]
      rw [hpk]
      dsimp only
      rw [hwf.2.2.1]
      refine ⟨fun c hc => ?_, hrest.2.1, fun c hc => ?_, fun _ c hc => ?_, hrest.2.2.2.2.1, ?_, ?_⟩
      · rcases List.mem_cons.mp hc with rfl | htl
        · exact ⟨hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hx2M.1, hx2M.2, hy2M.1, hy2M.2,
            constRP_valid.1, constRP_valid.2⟩
        · exact hrest.1 c htl
      · rcases List.mem_cons.mp hc with rfl | htl
        · exact ⟨hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hidxCLt, hx2M.1, hx2M.2⟩
        · exact hrest.2.2.1 c htl
      · cases hc; exact ⟨cmdL, x2, rfl⟩
      · exact hrest.2.2.2.2.2.1
      · have hEq := hsumStep .inf trivial
        rw [affAdd_inf_left, affNMul_inf'] at hEq
        rw [affNMul_inf', ← hEq]; exact hrest.2.2.2.2.2.2
    | false =>
      have hAcc : acc.onCurve := by rcases hrepr with ⟨_, _, _, _, _, _, _, _, hon, _⟩; exact hon
      have hleC : rec.bitPos ≤ curPos := hleCur rfl
      have hD := megaBuildDbls_spec (curPos - rec.bitPos) hrepr
      have hDL := megaBuildDbls_c0Loop (x1 := x1) (y1 := y1) (z1 := z1) (curPos - rec.bitPos) false
      let dRes := megaBuildDbls x1 y1 z1 (curPos - rec.bitPos)
      let dx := dRes.2.2.2.2.2.1
      let dy := dRes.2.2.2.2.2.2.1
      let dz := dRes.2.2.2.2.2.2.2
      have hstep : ∀ (b : MegaMaddBundle),
          b = mkMegaMadd entry x2 y2 dx dy dz →
          let res := megaShamirBuild tblXQ tblYQ r1 r2 (f' + 1) n1 n2 false curPos x1 y1 z1
          (∀ c ∈ res.c0Cmds, c.valid) ∧
          c1ShamirValid r1 r2 (f' + 1) n1 n2 false curPos res.c1Steps res.c1TailDbls ∧
          (∀ c ∈ res.c2Cmds, c.valid) ∧
          (false = true → ∀ c, res.c2Cmds.head? = some c → ∃ w nx, c = .load w nx) ∧
          (∀ c ∈ res.c3Cmds, c.valid) ∧
          (c0P1LoopSpec x1 y1 z1 false res.c0Cmds).2 = (res.outX, res.outY, res.outZ, res.outInf) ∧
          JacWordsRepr res.outX res.outY res.outZ res.outInf
            (affAdd (affAdd (affNMul (2 ^ curPos) acc) (affZMul (wnafEval (r1.take n1)) G_aff))
              (affZMul (wnafEval (r2.take n2)) Q)) := by
        intro b hb
        have hstepEq := megaShamirBuild_step_false tblXQ tblYQ r1 r2 f' n1 n2 curPos x1 y1 z1
          hw n1' n2' hpk hidxLt hidxCLt b (by rw [hwf.2.2.1]; exact hb)
        dsimp only at hstepEq ⊢
        rw [hstepEq, hwf.2.2.1]
        dsimp only [c1ShamirValid]
        rw [hpk]
        dsimp only
        rw [hwf.2.2.1]
        have hMV := mkMegaMadd_valid_eq hb hidxLt hx2M hD.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.1
        have hMC3 := MegaMaddBundle.toC3_valid hb
          hD.2.2.2.2.2.1.1 hD.2.2.2.2.2.2.1.1 hD.2.2.2.2.2.2.2.1.1 hy2M.1
        have hMR := mkMegaMadd_repr hb hpx2 hpy2 hon2 hx2M hy2M hfpX2 hfpY2 hD.2.2.2.2.2
        have hrest := ih n1' n2' b.outInf rec.bitPos b.outX b.outY b.outZ
          (affAdd (affNMul (2 ^ (curPos - rec.bitPos)) acc) (.pt px2 py2))
          hf' hn1' hn2' (fun _ => ⟨hcur1', hcur2'⟩) hMR
        have hInfMatch : (match (b.toC1 dx dz).resp with | .inf => true | _ => false) = b.outInf :=
          by
          dsimp only [MegaMaddBundle.toC1, MegaMaddBundle.outInf]
          by_cases hh : words32Nat b.s1.h = 0
          · rw [ite_eq_left hh, ite_eq_left hh]
            by_cases hr : words32Nat b.s1.rW = 0
            · rw [ite_eq_left hr, ite_eq_left hr]
            · rw [ite_eq_right hr, ite_eq_right hr]
          · rw [ite_eq_right hh, ite_eq_right hh]
        have hC0Madd : (c0MaddBodySpec dx dy dz false b.toC0).2 = (b.outX, b.outY, b.outZ,
          b.outInf) :=
          hMV.2.2.2
        refine ⟨fun c hc => ?_, ⟨hleC, hD.2.1, hD.2.2.1, hMV.2.1, hInfMatch ▸ hrest.2.1⟩,
          fun c hc => ?_, (fun h => by cases h), fun c hc => ?_, ?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with (hc1 | rfl) | hc3
          · exact hD.1 c hc1
          · exact ⟨hwf.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2, hMV.1.2.2⟩
          · exact hrest.1 c hc3
        · simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with (hc1 | rfl) | hc3
          · exact hD.2.2.2.1 c hc1
          · exact hMV.2.2.1
          · exact hrest.2.2.1 c hc3
        · simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with (hc1 | rfl) | hc3
          · exact hD.2.2.2.2.1 c hc1
          · exact hMC3
          · exact hrest.2.2.2.2.1 c hc3
        · rw [c0P1LoopSpec_append_state]
          dsimp only
          rw [c0P1LoopSpec_append_state]
          dsimp only
          rw [hDL.1, hDL.2.1, hDL.2.2.1, hDL.2.2.2, c0P1LoopSpec_singleton_madd, hC0Madd]
          exact hrest.2.2.2.2.2.1
        · have hEq := hsumStep (affNMul (2 ^ (curPos - rec.bitPos)) acc) (affNMul_onCurve hAcc _)
          have hPow : affNMul (2 ^ rec.bitPos) (affNMul (2 ^ (curPos - rec.bitPos)) acc) =
              affNMul (2 ^ curPos) acc := by
            rw [affNMul_pow2_mul' hAcc, show rec.bitPos + (curPos - rec.bitPos) = curPos by omega]
          rw [hPow] at hEq
          rw [← hEq, hPt2]
          exact hrest.2.2.2.2.2.2
      exact hstep (mkMegaMadd entry x2 y2 dx dy dz) rfl

/-! ## 4. Complete 4-Core Run Bundle & Master Verdict Equivalence -/

structure MegaRunBundle where
  okRs : W32
  okBasic : W32
  okCurve : W32
  zMod : L32
  u1 : L32
  u2 : L32
  qxM : L32
  qyM : L32
  zFinal : L32
  dP : L32
  x7Q : L32
  y7Q : L32
  x5Q : L32
  y5Q : L32
  x3Q : L32
  y3Q : L32
  d0 : C0RunData
  d1 : C1RunData
  d2 : C2RunData
  d3 : C3RunData
  atoms : List MegaStepAtom
  outX : L32
  outY : L32
  outZ : L32
  outInf : Bool

noncomputable def mkOkRs (inp : MegaInput) : W32 :=
  let okS : W32 := if 1 ≤ words32Nat inp.sWs ∧ words32Nat inp.sWs < n256 then 1#32 else 0#32
  let okR : W32 := if 1 ≤ words32Nat inp.rWs ∧ words32Nat inp.rWs < n256 then 1#32 else 0#32
  okS &&& okR

noncomputable def mkOkBasic (inp : MegaInput) : W32 :=
  let okQx : W32 := if words32Nat inp.qxWs < p256 then 1#32 else 0#32
  let okQy : W32 := if words32Nat inp.qyWs < p256 then 1#32 else 0#32
  (okQx &&& okQy) &&& mkOkRs inp

noncomputable def mkQxSafe (inp : MegaInput) : L32 :=
  if mkOkBasic inp = 0#32 then constRPWords else inp.qxWs

noncomputable def mkQySafe (inp : MegaInput) : L32 :=
  if mkOkBasic inp = 0#32 then constRPWords else inp.qyWs

noncomputable def mkQxM (inp : MegaInput) : L32 :=
  natToWords32 8 (montMul (words32Nat (mkQxSafe inp)) (words32Nat constR2PWords))

noncomputable def mkQyM (inp : MegaInput) : L32 :=
  natToWords32 8 (montMul (words32Nat (mkQySafe inp)) (words32Nat constR2PWords))

noncomputable def mkOkCurve (inp : MegaInput) : W32 :=
  if mkOkBasic inp = 0#32 then 0#32
  else
    let rOn := c0BcProgSpec c0BcOncurve (c0OnBSlots (mkQxM inp) (mkQyM inp))
    if rOn.2 ⟨3, by decide⟩ = rOn.2 ⟨4, by decide⟩ then 1#32 else 0#32

noncomputable def mkZMod (inp : MegaInput) : L32 :=
  if words32Nat inp.zWs < n256 then inp.zWs else natToWords32 8 (words32Nat inp.zWs - n256)

noncomputable def mkU1 (inp : MegaInput) : L32 :=
  natToWords32 8 (ordMul (words32Nat (mkZMod inp)) (ordInvChain (words32Nat inp.sWs)))

noncomputable def mkU2 (inp : MegaInput) : L32 :=
  natToWords32 8 (ordMul (words32Nat inp.rWs) (ordInvChain (words32Nat inp.sWs)))

noncomputable def mkDP (inp : MegaInput) : L32 :=
  if mkOkBasic inp = 0#32 ∨ mkOkCurve inp = 0#32 then constRPWords
  else mkDPWords (c0Phase0CZFinal (mkQxM inp) (mkQyM inp))

noncomputable def mkP0C (inp : MegaInput) : P0CSlots :=
  mkP0CSlots (mkQxM inp) (mkQyM inp) (mkDP inp)
    (c0BcProgSpec c0BcOncurve (c0OnBSlots (mkQxM inp) (mkQyM inp))).2

noncomputable def mkTblXQ (inp : MegaInput) : Fin 4 → L32 := fun j =>
  match j.val with
  | 0 => mkQxM inp
  | 1 => (mkP0C inp).sN1 ⟨2, by decide⟩
  | 2 => (mkP0C inp).sN2 ⟨2, by decide⟩
  | _ => (mkP0C inp).sN3 ⟨2, by decide⟩

noncomputable def mkTblYQ (inp : MegaInput) : Fin 4 → L32 := fun j =>
  match j.val with
  | 0 => mkQyM inp
  | 1 => (mkP0C inp).sN1 ⟨3, by decide⟩
  | 2 => (mkP0C inp).sN2 ⟨3, by decide⟩
  | _ => (mkP0C inp).sN3 ⟨3, by decide⟩

noncomputable def mkShOut (inp : MegaInput) : ShamirBuildOut :=
  let r1 := wnafEnc 6 (words32Nat (mkU1 inp))
  let r2 := wnafEnc 4 (words32Nat (mkU2 inp))
  if mkOkBasic inp = 0#32 ∨ mkOkCurve inp = 0#32 then
    ⟨[], [], [], [], [], [], mkU1 inp, mkU2 inp, (mkP0C inp).sN1 ⟨2, by decide⟩, true⟩
  else
    megaShamirBuild (mkTblXQ inp) (mkTblYQ inp) r1 r2 (r1.length + r2.length)
      r1.length r2.length true 0 (mkU1 inp) (mkU2 inp) ((mkP0C inp).sN1 ⟨2, by decide⟩)

noncomputable def mkMegaRunBundle (inp : MegaInput) : MegaRunBundle :=
  let okRs := mkOkRs inp
  let okBasic := mkOkBasic inp
  let zMod := mkZMod inp
  let u1 := mkU1 inp
  let u2 := mkU2 inp
  let qxSafe := mkQxSafe inp
  let qySafe := mkQySafe inp
  let qxM := mkQxM inp
  let qyM := mkQyM inp
  let rOn := c0BcProgSpec c0BcOncurve (c0OnBSlots qxM qyM)
  let okCurve := mkOkCurve inp
  let zFinal := c0Phase0CZFinal qxM qyM
  let dP := mkDP inp
  let p0c := mkP0C inp
  let x7Q := p0c.sN3 ⟨2, by decide⟩; let y7Q := p0c.sN3 ⟨3, by decide⟩
  let x5Q := p0c.sN2 ⟨2, by decide⟩; let y5Q := p0c.sN2 ⟨3, by decide⟩
  let x3Q := p0c.sN1 ⟨2, by decide⟩; let y3Q := p0c.sN1 ⟨3, by decide⟩
  let shOut := mkShOut inp
  let p0Ops :=
    if okBasic = 0#32 then []
    else if okCurve = 0#32 then c1P0BOps qxSafe qySafe qxM qyM
    else c1P0BOps qxSafe qySafe qxM qyM ++ c1P0COps qxM qyM dP rOn.2
  let p2Ops :=
    if okBasic = 0#32 ∨ okCurve = 0#32 then []
    else c1P2Ops inp.rWs shOut.outX shOut.outZ shOut.outInf
  let d0 : C0RunData := ⟨inp.sWs, inp.rWs, inp.zWs, okBasic, qxSafe, qySafe, dP, u1, u2,
    shOut.c0Cmds⟩
  let d1 : C1RunData := ⟨okBasic, p0Ops, okCurve, u1, u2, shOut.c1Steps, shOut.c1TailDbls, p2Ops⟩
  let d2 : C2RunData :=
    ⟨inp.qxWs, inp.qyWs, okRs, inp.sWs, inp.rWs, zMod, u1, u2, okCurve,
     qyM, zFinal, dP, y7Q, y5Q, y3Q, shOut.c2Cmds⟩
  let d3 : C3RunData := ⟨okBasic, inp.sWs, inp.rWs, zMod, okCurve, zFinal, dP, shOut.c3Cmds⟩
  ⟨okRs, okBasic, okCurve, zMod, u1, u2, qxM, qyM, zFinal, dP,
   x7Q, y7Q, x5Q, y5Q, x3Q, y3Q, d0, d1, d2, d3, shOut.atoms,
   shOut.outX, shOut.outY, shOut.outZ, shOut.outInf⟩

theorem mkMegaRunBundle_okBasic_iff {inp : MegaInput} :
    let b := mkMegaRunBundle inp
    (b.okBasic = 0#32 ∨ b.okBasic = 1#32) ∧
    (b.okRs = 0#32 ∨ b.okRs = 1#32) ∧
    (b.okCurve = 0#32 ∨ b.okCurve = 1#32) ∧
    (b.okBasic ≠ 0#32 ↔
      1 ≤ words32Nat inp.rWs ∧ words32Nat inp.rWs < n256 ∧
      1 ≤ words32Nat inp.sWs ∧ words32Nat inp.sWs < n256 ∧
      words32Nat inp.qxWs < p256 ∧ words32Nat inp.qyWs < p256) := by
  have hC : mkOkCurve inp = 0#32 ∨ mkOkCurve inp = 1#32 := by
    unfold mkOkCurve
    by_cases h0 : mkOkBasic inp = 0#32
    · rw [ite_eq_left h0]; exact Or.inl rfl
    · rw [ite_eq_right h0]; dsimp only
      by_cases heq : (c0BcProgSpec c0BcOncurve (c0OnBSlots (mkQxM inp) (mkQyM inp))).2 ⟨3,
        by decide⟩ =
          (c0BcProgSpec c0BcOncurve (c0OnBSlots (mkQxM inp) (mkQyM inp))).2 ⟨4, by decide⟩
      · rw [ite_eq_left heq]; exact Or.inr rfl
      · rw [ite_eq_right heq]; exact Or.inl rfl
  have hB : (mkOkBasic inp = 0#32 ∨ mkOkBasic inp = 1#32) ∧
      (mkOkRs inp = 0#32 ∨ mkOkRs inp = 1#32) ∧
      (mkOkBasic inp ≠ 0#32 ↔
        1 ≤ words32Nat inp.rWs ∧ words32Nat inp.rWs < n256 ∧
        1 ≤ words32Nat inp.sWs ∧ words32Nat inp.sWs < n256 ∧
        words32Nat inp.qxWs < p256 ∧ words32Nat inp.qyWs < p256) := by
    unfold mkOkBasic mkOkRs
    by_cases hs : 1 ≤ words32Nat inp.sWs ∧ words32Nat inp.sWs < n256 <;>
    by_cases hr : 1 ≤ words32Nat inp.rWs ∧ words32Nat inp.rWs < n256 <;>
    by_cases hqx : words32Nat inp.qxWs < p256 <;>
    by_cases hqy : words32Nat inp.qyWs < p256
    all_goals (
      (try rw [ite_eq_left hs]); (try rw [ite_eq_right hs])
      (try rw [ite_eq_left hr]); (try rw [ite_eq_right hr])
      (try rw [ite_eq_left hqx]); (try rw [ite_eq_right hqx])
      (try rw [ite_eq_left hqy]); (try rw [ite_eq_right hqy])
      simp only [show (1#32 &&& 1#32 : W32) = 1#32 from rfl,
        show (1#32 &&& 0#32 : W32) = 0#32 from rfl,
        show (0#32 &&& 1#32 : W32) = 0#32 from rfl,
        show (0#32 &&& 0#32 : W32) = 0#32 from rfl]
      refine ⟨by decide, by decide, ?_⟩
      first
        | exact ⟨fun _ => ⟨hr.1, hr.2, hs.1, hs.2, hqx, hqy⟩, fun _ => by decide⟩
        | exact ⟨fun h => absurd rfl h, fun h => by omega⟩)
  exact ⟨hB.1, hB.2.1, hC, hB.2.2⟩

private theorem c0MaddBodySpec_z_len (x y z : L32) (inf : Bool) (m : C0MaddData)
    (hm : m.valid) (hz : z.length = 8) :
    (c0MaddBodySpec x y z inf m).2.2.2.1.length = 8 := by
  unfold c0MaddBodySpec
  extract_lets z1z1 u2 h hh preOps
  by_cases hH : words32Nat h = 0
  · rw [ite_eq_left hH]
    by_cases hR : words32Nat m.rW = 0
    · rw [ite_eq_left hR]; exact hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [ite_eq_right hR]; exact hz
  · rw [ite_eq_right hH]; exact hm.2.2.2.2.2.2.2.2.1

private theorem c0P1LoopSpec_z_len (cmds : List C0P1Cmd) (hcmds : ∀ c ∈ cmds, c.valid)
    (x y z : L32) (inf : Bool) (hz : z.length = 8) :
    (c0P1LoopSpec x y z inf cmds).2.2.2.1.length = 8 := by
  induction cmds generalizing x y z inf with
  | nil => exact hz
  | cons c rest ih =>
    have h1 := hcmds c List.mem_cons_self
    have h2 : ∀ a ∈ rest, a.valid := fun a ha => hcmds a (List.mem_cons_of_mem _ ha)
    cases c with
    | load _ nx ny nz => exact ih h2 nx ny nz false h1.2.2.2.2.2.2.1
    | dbl d =>
      have hcon : (c0P1LoopSpec x y z inf (.dbl d :: rest)).2.2.2.1 =
          let r := c0DblBodySpec x y z d
          (c0P1LoopSpec r.2.1 r.2.2.1 r.2.2.2 inf rest).2.2.2.1 :=
        congrArg (fun t => t.2.2.1) (c0P1LoopSpec_cons_dbl x y z inf d rest)
      rw [hcon]
      exact ih h2 _ _ d.z3 inf h1.2.2.2.2.2.2.2.2.1
    | madd cmd m =>
      have hcon : (c0P1LoopSpec x y z inf (.madd cmd m :: rest)).2.2.2.1 =
          let r := c0MaddBodySpec x y z inf m
          (c0P1LoopSpec r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 rest).2.2.2.1 :=
        congrArg (fun t => t.2.2.1) (c0P1LoopSpec_cons_madd x y z inf cmd m rest)
      rw [hcon]
      exact ih h2 _ _ _ _ (c0MaddBodySpec_z_len x y z inf m h1.2.2 hz)

private theorem wnafEnc_eval_and_bounds_eq {w u : Nat} {rs : List WnafRec}
    (hrs : rs = wnafEnc w u) (hw : 2 ≤ w) (hu : u < 2 ^ 256) :
    wnafEval rs = (u : Int) ∧ WnafOrdered w 0 rs ∧ (∀ r ∈ rs, r.bitPos ≤ 256) := by
  subst hrs
  have h := wnafEnc_eval_and_bounds hw hu
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem mkOkCurve_eq_ite (inp : MegaInput) (hB0 : mkOkBasic inp ≠ 0#32)
    (rOn : List BioIoOp × C0Slots)
    (hrOn : rOn = c0BcProgSpec c0BcOncurve (c0OnBSlots (mkQxM inp) (mkQyM inp))) :
    mkOkCurve inp = if rOn.2 ⟨3, by decide⟩ = rOn.2 ⟨4, by decide⟩ then 1#32 else 0#32 := by
  unfold mkOkCurve
  rw [ite_eq_right hB0]
  extract_lets rOn'
  have h : rOn' = rOn := hrOn.symm
  rw [h]

private theorem c0MainSpec_verdict_path1 (d : C0RunData) (hB0 : d.okBasic = 0#32) :
    (c0MainSpec d).2 = 0#32 := by
  unfold c0MainSpec
  rw [ite_eq_left hB0]

private theorem c0MainSpec_verdict_path2 (d : C0RunData) (qxM qyM : L32)
    (rOn : List BioIoOp × C0Slots) (hB0 : d.okBasic ≠ 0#32)
    (hqxM : qxM = natToWords32 8 (montMul (words32Nat d.qx) (words32Nat constR2PWords)))
    (hqyM : qyM = natToWords32 8 (montMul (words32Nat d.qy) (words32Nat constR2PWords)))
    (hrOn : rOn = c0BcProgSpec c0BcOncurve (c0OnBSlots qxM qyM))
    (hC : (if rOn.2 ⟨3, by decide⟩ = rOn.2 ⟨4, by decide⟩ then (1#32 : W32) else 0#32) = 0#32) :
    (c0MainSpec d).2 = 0#32 := by
  rw [c0MainSpec_eq_ok d hB0 qxM qyM rOn hqxM hqyM hrOn]
  unfold c0MainSpecOk
  extract_lets okS okR okRs zMod p0a okCurve p0b r0c rP1 rP2
  rw [ite_eq_left hC]

private theorem c0MainSpec_verdict_path3 (d : C0RunData) (qxM qyM : L32)
    (rOn : List BioIoOp × C0Slots) (hB0 : d.okBasic ≠ 0#32)
    (hqxM : qxM = natToWords32 8 (montMul (words32Nat d.qx) (words32Nat constR2PWords)))
    (hqyM : qyM = natToWords32 8 (montMul (words32Nat d.qy) (words32Nat constR2PWords)))
    (hrOn : rOn = c0BcProgSpec c0BcOncurve (c0OnBSlots qxM qyM))
    (hC : (if rOn.2 ⟨3, by decide⟩ = rOn.2 ⟨4, by decide⟩ then (1#32 : W32) else 0#32) ≠ 0#32)
    (x3Q : L32) (hx3Q : (c0Phase0CSpec qxM qyM d.dP d.u1 d.u2 rOn.2).2.2.2.2.2.2.1 = x3Q)
    (outX outY outZ : L32) (outInf : Bool)
    (hLoop : (c0P1LoopSpec d.u1 d.u2 x3Q true d.cmds).2 = (outX, outY, outZ, outInf)) :
    (c0MainSpec d).2 = (c0Phase2Spec d.r outX outZ outInf).2 := by
  rw [c0MainSpec_eq_ok d hB0 qxM qyM rOn hqxM hqyM hrOn]
  unfold c0MainSpecOk
  extract_lets okS okR okRs zMod p0a okCurve p0b r0c rP1 rP2
  rw [ite_eq_right hC]
  have h1 : r0c.2.2.2.2.2.2.1 = x3Q := hx3Q
  have h2 : rP1.2 = (outX, outY, outZ, outInf) := by
    change (c0P1LoopSpec d.u1 d.u2 r0c.2.2.2.2.2.2.1 true d.cmds).2 = _
    rw [h1]; exact hLoop
  change (c0Phase2Spec d.r rP1.2.1 rP1.2.2.2.1 rP1.2.2.2.2).2 = _
  rw [congrArg Prod.fst h2, congrArg (fun t => t.2.2.1) h2, congrArg (fun t => t.2.2.2) h2]

private theorem onCurve_ite_iff {a b : L32} {ok : Bool} (hiff : a = b ↔ ok = true) :
    (if a = b then (1#32 : W32) else 0#32) ≠ 0#32 ↔ ok = true := by
  by_cases h : a = b
  · rw [ite_eq_left h]; exact ⟨fun _ => hiff.mp h, fun _ => by decide⟩
  · rw [ite_eq_right h]; exact ⟨fun hc => absurd rfl hc, fun hc => absurd (hiff.mpr hc) h⟩

private theorem mkZMod_spec {inp : MegaInput} (hzL : inp.zWs.length = 8) :
    (mkZMod inp).length = 8 ∧ words32Nat (mkZMod inp) = words32Nat inp.zWs % n256 := by
  unfold mkZMod
  have hzLt := words32Nat_lt_pow256 hzL
  have h2n : 2 ^ 256 < 2 * n256 := by decide
  by_cases hlt : words32Nat inp.zWs < n256
  · rw [ite_eq_left hlt]; exact ⟨hzL, (Nat.mod_eq_of_lt hlt).symm⟩
  · rw [ite_eq_right hlt]
    refine ⟨natToWords32_length .., ?_⟩
    rw [words32Nat_natToWords32_of_lt (by have := n256_lt_p256; omega)]
    have hsub : words32Nat inp.zWs = (words32Nat inp.zWs - n256) + n256 := by omega
    have hmodSub : words32Nat inp.zWs % n256 = words32Nat inp.zWs - n256 := by
      have h1 : words32Nat inp.zWs % n256 = ((words32Nat inp.zWs - n256) + n256) % n256 :=
        congrArg (· % n256) hsub
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact hmodSub.symm

private theorem mkU12_valid (inp : MegaInput) :
    ((mkU1 inp).length = 8 ∧ words32Nat (mkU1 inp) < p256) ∧
    ((mkU2 inp).length = 8 ∧ words32Nat (mkU2 inp) < p256) := by
  have h1 : ordMul (words32Nat (mkZMod inp)) (ordInvChain (words32Nat inp.sWs)) < p256 :=
    Nat.lt_trans (Nat.mod_lt _ n256_pos) n256_lt_p256
  have h2 : ordMul (words32Nat inp.rWs) (ordInvChain (words32Nat inp.sWs)) < p256 :=
    Nat.lt_trans (Nat.mod_lt _ n256_pos) n256_lt_p256
  exact ⟨⟨natToWords32_length .., by unfold mkU1; rw [words32Nat_natToWords32_of_lt h1]; exact h1⟩,
    ⟨natToWords32_length .., by unfold mkU2; rw [words32Nat_natToWords32_of_lt h2]; exact h2⟩⟩

private theorem mkOnLen_and_p0cL (inp : MegaInput) :
    (∀ i : Fin 8, ((c0BcProgSpec c0BcOncurve (c0OnBSlots (mkQxM inp) (mkQyM inp))).2 i).length =
      8) ∧
    ((mkP0C inp).sZ2 ⟨4, by decide⟩).length = 8 ∧
    ((mkP0C inp).sN3 ⟨3, by decide⟩).length = 8 ∧
    ((mkP0C inp).sN2 ⟨3, by decide⟩).length = 8 ∧
    ((mkP0C inp).sN1 ⟨3, by decide⟩).length = 8 := by
  have hOnLen : ∀ i : Fin 8,
      ((c0BcProgSpec c0BcOncurve (c0OnBSlots (mkQxM inp) (mkQyM inp))).2 i).length = 8 := by
    refine krd_c0BcProgSpec_len c0BcOncurve _ (fun ⟨k, hk⟩ => ?_)
    match k, hk with
    | 0, _ | 1, _ => exact natToWords32_length ..
    | 2, _ => change constBMontWords.length = 8; decide
    | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => change constR2PWords.length = 8; decide
  have hL := mkP0CSlots_len (p := mkP0C inp) rfl (natToWords32_length ..) (natToWords32_length ..)
    hOnLen
  exact ⟨hOnLen, hL.2.2.2.2.1 _, hL.2.2.2.2.2.2.1 _, hL.2.2.2.2.2.2.2.2.1 _,
    hL.2.2.2.2.2.2.2.2.2.2 _⟩

private theorem mkMegaRunBundle_path1 {inp : MegaInput} (hv : inp.valid)
    (hB0 : mkOkBasic inp = 0#32) :
    let b := mkMegaRunBundle inp
    b.d0.valid ∧
    (b.d0.okBasic ≠ 0#32 → 1 ≤ words32Nat b.d0.r ∧ words32Nat b.d0.r < n256) ∧
    (∀ st0 : C1HelperState, b.d1.valid st0) ∧
    (∀ op ∈ b.d1.p2Ops, ∀ slot, op ≠ .ldOvl slot) ∧
    b.d2.valid ∧
    b.d3.valid ∧
    (c0MainSpec b.d0).2 = MegaExpectedWord inp.sWs inp.rWs inp.zWs inp.qxWs inp.qyWs := by
  rcases hv with ⟨hsL, hrL, hzL, hqxL, hqyL⟩
  obtain ⟨hB01, hRs01, hC01, hBIff⟩ := mkMegaRunBundle_okBasic_iff (inp := inp)
  have hMod := mkZMod_spec hzL
  obtain ⟨hu1V, hu2V⟩ := mkU12_valid inp
  obtain ⟨_, h0cL⟩ := mkOnLen_and_p0cL inp
  have hVerModel := megaVerifyModel_eq_ecdsaP256VerifyFixed
    (words32Nat_lt_pow256 hsL) (words32Nat_lt_pow256 hrL) (words32Nat_lt_pow256 hzL)
    (words32Nat_lt_pow256 hqxL) (words32Nat_lt_pow256 hqyL)
  have hNotB : ¬ (1 ≤ words32Nat inp.rWs ∧ words32Nat inp.rWs < n256 ∧
      1 ≤ words32Nat inp.sWs ∧ words32Nat inp.sWs < n256 ∧
      words32Nat inp.qxWs < p256 ∧ words32Nat inp.qyWs < p256) := fun h => hBIff.mpr h hB0
  have hVerFalse : ecdsaP256VerifyFixed
      (ecdsaP256EncodePubSec1 (words32Nat inp.qxWs) (words32Nat inp.qyWs))
      (ecdsaNatToBe32 (words32Nat inp.zWs))
      (ecdsaNatToBe32 (words32Nat inp.rWs) ++ ecdsaNatToBe32 (words32Nat inp.sWs)) = false := by
    rw [← hVerModel]; simp [decide_eq_false hNotB]
  have hC0Eq : mkOkCurve inp = 0#32 := by unfold mkOkCurve; rw [ite_eq_left hB0]
  have hqxS : mkQxSafe inp = constRPWords := by unfold mkQxSafe; rw [ite_eq_left hB0]
  have hqyS : mkQySafe inp = constRPWords := by unfold mkQySafe; rw [ite_eq_left hB0]
  have hdPEq : mkDP inp = constRPWords := by unfold mkDP; rw [ite_eq_left (Or.inl hB0)]
  let b := mkMegaRunBundle inp
  refine ⟨?_, fun h => absurd hB0 h, fun _ => ⟨hB01, fun h => absurd hB0 h⟩, ?_, ?_,
    fun h => absurd hB0 h, ?_⟩
  · refine ⟨hsL, hrL, hzL, hB01,
      by change (mkQxSafe inp).length = 8; rw [hqxS]; exact constRP_valid.1,
      by change words32Nat (mkQxSafe inp) < p256; rw [hqxS]; exact constRP_valid.2,
      by change (mkQySafe inp).length = 8; rw [hqyS]; exact constRP_valid.1,
      by change words32Nat (mkQySafe inp) < p256; rw [hqyS]; exact constRP_valid.2,
      by change (mkDP inp).length = 8; rw [hdPEq]; exact constRP_valid.1,
      by change words32Nat (mkDP inp) < p256; rw [hdPEq]; exact constRP_valid.2,
      hu1V.1, hu1V.2, hu2V.1, hu2V.2, ?_⟩
    have hCmds : b.d0.cmds = [] := by
      change (mkShOut inp).c0Cmds = []
      unfold mkShOut; rw [ite_eq_left (Or.inl hB0)]
    rw [hCmds]; intro _ h; cases h
  · have hp2 : b.d1.p2Ops = [] := by
      change (if mkOkBasic inp = 0#32 ∨ mkOkCurve inp = 0#32 then [] else _) = []
      rw [ite_eq_left (Or.inl hB0)]
    rw [hp2]; intro _ h; cases h
  · refine ⟨hqxL, hqyL, hRs01, hsL, hrL, hMod.1, hu1V.1, hu2V.1, hC01,
      natToWords32_length .., ?_,
      by change (mkDP inp).length = 8; rw [hdPEq]; exact constRP_valid.1,
      h0cL.2.1, h0cL.2.2.1, h0cL.2.2.2,
      fun h => absurd hC0Eq h⟩
    have hEq := c0Phase0CSpec_eq_mkP0CSlots (mkQxM inp) (mkQyM inp) (mkDP inp) (mkU1 inp) (mkU2 inp)
      (c0BcProgSpec c0BcOncurve (c0OnBSlots (mkQxM inp) (mkQyM inp))).2 (mkP0C inp) rfl
    rw [show b.d2.zFinal = c0Phase0CZFinal (mkQxM inp) (mkQyM inp) from rfl,
      ← c0Phase0C_zFinal_eq (mkQxM inp) (mkQyM inp) (mkDP inp) (mkU1 inp) (mkU2 inp)
        (c0BcProgSpec c0BcOncurve (c0OnBSlots (mkQxM inp) (mkQyM inp))).2,
      hEq.1]
    exact h0cL.1
  · rw [c0MainSpec_verdict_path1 b.d0 hB0]
    unfold MegaExpectedWord; rw [hVerFalse]; rfl

private theorem mkMegaRunBundle_path2 {inp : MegaInput} (hv : inp.valid)
    (hB0 : mkOkBasic inp ≠ 0#32) (hC0 : mkOkCurve inp = 0#32) :
    let b := mkMegaRunBundle inp
    b.d0.valid ∧
    (b.d0.okBasic ≠ 0#32 → 1 ≤ words32Nat b.d0.r ∧ words32Nat b.d0.r < n256) ∧
    (∀ st0 : C1HelperState, b.d1.valid st0) ∧
    (∀ op ∈ b.d1.p2Ops, ∀ slot, op ≠ .ldOvl slot) ∧
    b.d2.valid ∧
    b.d3.valid ∧
    (c0MainSpec b.d0).2 = MegaExpectedWord inp.sWs inp.rWs inp.zWs inp.qxWs inp.qyWs := by
  rcases hv with ⟨hsL, hrL, hzL, hqxL, hqyL⟩
  obtain ⟨hB01, hRs01, hC01, hBIff⟩ := mkMegaRunBundle_okBasic_iff (inp := inp)
  obtain ⟨hr1, hrN, hs1, hsN, hqxP, hqyP⟩ := hBIff.mp hB0
  have hMod := mkZMod_spec hzL
  obtain ⟨hu1V, hu2V⟩ := mkU12_valid inp
  obtain ⟨_, h0cL⟩ := mkOnLen_and_p0cL inp
  have hVerModel := megaVerifyModel_eq_ecdsaP256VerifyFixed
    (words32Nat_lt_pow256 hsL) (words32Nat_lt_pow256 hrL) (words32Nat_lt_pow256 hzL)
    (words32Nat_lt_pow256 hqxL) (words32Nat_lt_pow256 hqyL)
  have hqxSafe : mkQxSafe inp = inp.qxWs := by unfold mkQxSafe; rw [ite_eq_right hB0]
  have hqySafe : mkQySafe inp = inp.qyWs := by unfold mkQySafe; rw [ite_eq_right hB0]
  have hqxMEq : mkQxM inp = natToWords32 8
    (montMul (words32Nat inp.qxWs) (words32Nat constR2PWords)) := by
    unfold mkQxM; rw [hqxSafe]
  have hqyMEq : mkQyM inp = natToWords32 8
    (montMul (words32Nat inp.qyWs) (words32Nat constR2PWords)) := by
    unfold mkQyM; rw [hqySafe]
  have hOnSpec := c0_oncurve_spec (qx := inp.qxWs) (qy := inp.qyWs) ⟨hqxL, hqxP⟩ ⟨hqyL, hqyP⟩
  have hCurIff : mkOkCurve inp ≠ 0#32 ↔
    ecdsaP256OnCurveB (words32Nat inp.qxWs) (words32Nat inp.qyWs) = true := by
    unfold mkOkCurve; rw [ite_eq_right hB0]; dsimp only; rw [hqxMEq, hqyMEq]
    exact onCurve_ite_iff hOnSpec.2
  have hNotC : ecdsaP256OnCurveB (words32Nat inp.qxWs) (words32Nat inp.qyWs) = false :=
    Bool.eq_false_iff.mpr fun h => hCurIff.mpr h hC0
  have hVerFalse : ecdsaP256VerifyFixed
      (ecdsaP256EncodePubSec1 (words32Nat inp.qxWs) (words32Nat inp.qyWs))
      (ecdsaNatToBe32 (words32Nat inp.zWs))
      (ecdsaNatToBe32 (words32Nat inp.rWs) ++ ecdsaNatToBe32 (words32Nat inp.sWs)) = false := by
    rw [← hVerModel]; simp [hNotC]
  have hdPEq : mkDP inp = constRPWords := by unfold mkDP; rw [ite_eq_left (Or.inr hC0)]
  let b := mkMegaRunBundle inp
  refine ⟨?_, fun _ => ⟨hr1, hrN⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hsL, hrL, hzL, hB01,
      by change (mkQxSafe inp).length = 8; rw [hqxSafe]; exact hqxL,
      by change words32Nat (mkQxSafe inp) < p256; rw [hqxSafe]; exact hqxP,
      by change (mkQySafe inp).length = 8; rw [hqySafe]; exact hqyL,
      by change words32Nat (mkQySafe inp) < p256; rw [hqySafe]; exact hqyP,
      by change (mkDP inp).length = 8; rw [hdPEq]; exact constRP_valid.1,
      by change words32Nat (mkDP inp) < p256; rw [hdPEq]; exact constRP_valid.2,
      hu1V.1, hu1V.2, hu2V.1, hu2V.2, ?_⟩
    have hCmds : b.d0.cmds = [] := by
      change (mkShOut inp).c0Cmds = []
      unfold mkShOut; rw [ite_eq_left (Or.inr hC0)]
    rw [hCmds]; intro _ h; cases h
  · intro st0
    refine ⟨hB01, fun _ => ⟨?_, hC01, fun h => absurd hC0 h⟩⟩
    have hp0 : b.d1.p0Ops = c1P0BOps (mkQxSafe inp) (mkQySafe inp) (mkQxM inp) (mkQyM inp) := by
      change (if mkOkBasic inp = 0#32 then [] else if mkOkCurve inp =
        0#32 then c1P0BOps _ _ _ _ else _) = _
      rw [ite_eq_right hB0, ite_eq_left hC0]
    rw [hp0]
    exact c1P0BOps_valid (by rw [hqxSafe]; exact hqxL) (by rw [hqySafe]; exact hqyL)
      (natToWords32_length ..) (natToWords32_length ..)
  · have hp2 : b.d1.p2Ops = [] := by
      change (if mkOkBasic inp = 0#32 ∨ mkOkCurve inp = 0#32 then [] else _) = []
      rw [ite_eq_left (Or.inr hC0)]
    rw [hp2]; intro _ h; cases h
  · refine ⟨hqxL, hqyL, hRs01, hsL, hrL, hMod.1, hu1V.1, hu2V.1, hC01,
      natToWords32_length .., ?_,
      by change (mkDP inp).length = 8; rw [hdPEq]; exact constRP_valid.1,
      h0cL.2.1, h0cL.2.2.1, h0cL.2.2.2,
      fun h => absurd hC0 h⟩
    have hEq := c0Phase0CSpec_eq_mkP0CSlots (mkQxM inp) (mkQyM inp) (mkDP inp) (mkU1 inp) (mkU2 inp)
      (c0BcProgSpec c0BcOncurve (c0OnBSlots (mkQxM inp) (mkQyM inp))).2 (mkP0C inp) rfl
    rw [show b.d2.zFinal = c0Phase0CZFinal (mkQxM inp) (mkQyM inp) from rfl,
      ← c0Phase0C_zFinal_eq (mkQxM inp) (mkQyM inp) (mkDP inp) (mkU1 inp) (mkU2 inp)
        (c0BcProgSpec c0BcOncurve (c0OnBSlots (mkQxM inp) (mkQyM inp))).2,
      hEq.1]
    exact h0cL.1
  · intro _
    refine ⟨hsL, hs1, hsN, hrL, hrN, hMod.1, hMod.2 ▸ Nat.mod_lt _ n256_pos, fun h => absurd hC0 h⟩
  · obtain ⟨rOn, hrOn⟩ : ∃ x, x = c0BcProgSpec c0BcOncurve (c0OnBSlots (mkQxM inp) (mkQyM inp)) :=
      ⟨_, rfl⟩
    have hC0' : (if rOn.2 ⟨3, by decide⟩ = rOn.2 ⟨4, by decide⟩ then (1#32 : W32) else 0#32) =
      0#32 :=
      (mkOkCurve_eq_ite inp hB0 rOn hrOn).symm.trans hC0
    rw [c0MainSpec_verdict_path2 b.d0 (mkQxM inp) (mkQyM inp) rOn hB0 rfl rfl hrOn hC0']
    unfold MegaExpectedWord; rw [hVerFalse]; rfl

private theorem c0Phase0C_tbl_of_eq {qx qy qxM qyM dP u1 u2 : L32} {sInit : C0Slots}
    {p : P0CSlots}
    (hqxM : qxM = natToWords32 8 (montMul (words32Nat qx) (words32Nat constR2PWords)))
    (hqyM : qyM = natToWords32 8 (montMul (words32Nat qy) (words32Nat constR2PWords)))
    (h1 : (c0Phase0CSpec qxM qyM dP u1 u2 sInit).2.2.2.2.2.2.1 = p.sN1 ⟨2, by decide⟩)
    (h2 : (c0Phase0CSpec qxM qyM dP u1 u2 sInit).2.2.2.2.2.2.2 = p.sN1 ⟨3, by decide⟩)
    (h3 : (c0Phase0CSpec qxM qyM dP u1 u2 sInit).2.2.2.2.1 = p.sN2 ⟨2, by decide⟩)
    (h4 : (c0Phase0CSpec qxM qyM dP u1 u2 sInit).2.2.2.2.2.1 = p.sN2 ⟨3, by decide⟩)
    (h5 : (c0Phase0CSpec qxM qyM dP u1 u2 sInit).2.2.1 = p.sN3 ⟨2, by decide⟩)
    (h6 : (c0Phase0CSpec qxM qyM dP u1 u2 sInit).2.2.2.1 = p.sN3 ⟨3, by decide⟩)
    (hAll : let qxM' := natToWords32 8 (montMul (words32Nat qx) (words32Nat constR2PWords))
      let qyM' := natToWords32 8 (montMul (words32Nat qy) (words32Nat constR2PWords))
      let r0c := c0Phase0CSpec qxM' qyM' dP u1 u2 sInit
      let tblXQ : Fin 4 → L32 := fun j => match j.val with
        | 0 => qxM' | 1 => r0c.2.2.2.2.2.2.1 | 2 => r0c.2.2.2.2.1 | _ => r0c.2.2.1
      let tblYQ : Fin 4 → L32 := fun j => match j.val with
        | 0 => qyM' | 1 => r0c.2.2.2.2.2.2.2 | 2 => r0c.2.2.2.2.2.1 | _ => r0c.2.2.2.1
      ∀ j : Fin 4, MontWord (tblXQ j) ∧ MontWord (tblYQ j) ∧ 1 ≤ words32Nat (tblYQ j) ∧
        AffPt.pt (wordToFp (tblXQ j)).val (wordToFp (tblYQ j)).val =
          affNMul (2 * j.val + 1) (.pt (words32Nat qx) (words32Nat qy))) :
    ∀ j : Fin 4,
      let x := match j.val with
        | 0 => qxM | 1 => p.sN1 ⟨2, by decide⟩ | 2 => p.sN2 ⟨2, by decide⟩ | _ =>
            p.sN3 ⟨2, by decide⟩
      let y := match j.val with
        | 0 => qyM | 1 => p.sN1 ⟨3, by decide⟩ | 2 => p.sN2 ⟨3, by decide⟩ | _ =>
            p.sN3 ⟨3, by decide⟩
      MontWord x ∧ MontWord y ∧ 1 ≤ words32Nat y ∧
      AffPt.pt (wordToFp x).val (wordToFp y).val =
        affNMul (2 * j.val + 1) (.pt (words32Nat qx) (words32Nat qy)) := by
  subst hqxM hqyM
  intro ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact hAll ⟨0, by decide⟩
  | 1, _ => have h := hAll ⟨1, by decide⟩; dsimp only at h; rw [h1, h2] at h; exact h
  | 2, _ => have h := hAll ⟨2, by decide⟩; dsimp only at h; rw [h3, h4] at h; exact h
  | 3, _ => have h := hAll ⟨3, by decide⟩; dsimp only at h; rw [h5, h6] at h; exact h

private theorem mkMegaRunBundle_path3 {inp : MegaInput} (hv : inp.valid)
    (hB0 : mkOkBasic inp ≠ 0#32) (hC0 : mkOkCurve inp ≠ 0#32) :
    let b := mkMegaRunBundle inp
    b.d0.valid ∧
    (b.d0.okBasic ≠ 0#32 → 1 ≤ words32Nat b.d0.r ∧ words32Nat b.d0.r < n256) ∧
    (∀ st0 : C1HelperState, b.d1.valid st0) ∧
    (∀ op ∈ b.d1.p2Ops, ∀ slot, op ≠ .ldOvl slot) ∧
    b.d2.valid ∧
    b.d3.valid ∧
    (c0MainSpec b.d0).2 = MegaExpectedWord inp.sWs inp.rWs inp.zWs inp.qxWs inp.qyWs := by
  rcases hv with ⟨hsL, hrL, hzL, hqxL, hqyL⟩
  obtain ⟨hB01, hRs01, hC01, hBIff⟩ := mkMegaRunBundle_okBasic_iff (inp := inp)
  obtain ⟨hr1, hrN, hs1, hsN, hqxP, hqyP⟩ := hBIff.mp hB0
  have hMod := mkZMod_spec hzL
  obtain ⟨hu1V, hu2V⟩ := mkU12_valid inp
  obtain ⟨hOnLen, h0cL⟩ := mkOnLen_and_p0cL inp
  have hVerModel := megaVerifyModel_eq_ecdsaP256VerifyFixed
    (words32Nat_lt_pow256 hsL) (words32Nat_lt_pow256 hrL) (words32Nat_lt_pow256 hzL)
    (words32Nat_lt_pow256 hqxL) (words32Nat_lt_pow256 hqyL)
  have hqxSafe : mkQxSafe inp = inp.qxWs := by unfold mkQxSafe; rw [ite_eq_right hB0]
  have hqySafe : mkQySafe inp = inp.qyWs := by unfold mkQySafe; rw [ite_eq_right hB0]
  have hqxMEq : mkQxM inp = natToWords32 8
    (montMul (words32Nat inp.qxWs) (words32Nat constR2PWords)) := by
    unfold mkQxM; rw [hqxSafe]
  have hqyMEq : mkQyM inp = natToWords32 8
    (montMul (words32Nat inp.qyWs) (words32Nat constR2PWords)) := by
    unfold mkQyM; rw [hqySafe]
  have hOnSpec := c0_oncurve_spec (qx := inp.qxWs) (qy := inp.qyWs) ⟨hqxL, hqxP⟩ ⟨hqyL, hqyP⟩
  have hCurIff : mkOkCurve inp ≠ 0#32 ↔
    ecdsaP256OnCurveB (words32Nat inp.qxWs) (words32Nat inp.qyWs) = true := by
    unfold mkOkCurve; rw [ite_eq_right hB0]; dsimp only; rw [hqxMEq, hqyMEq]
    exact onCurve_ite_iff hOnSpec.2
  have hOnTrue : ecdsaP256OnCurveB (words32Nat inp.qxWs) (words32Nat inp.qyWs) = true :=
    hCurIff.mp hC0
  have hQOn : (AffPt.pt (words32Nat inp.qxWs) (words32Nat inp.qyWs)).onCurve := by
    unfold ecdsaP256OnCurveB at hOnTrue
    simp only [decide_eq_true_eq] at hOnTrue
    exact hOnTrue
  have h0cMath := c0Phase0C_math_spec ⟨hqxL, hqxP⟩ ⟨hqyL, hqyP⟩ hOnTrue
  obtain ⟨hzFM, hzF1, h0cTblFn⟩ := h0cMath
  have hzFEq : c0Phase0CZFinal (mkQxM inp) (mkQyM inp) = c0Phase0CZFinal
      (natToWords32 8 (montMul (words32Nat inp.qxWs) (words32Nat constR2PWords)))
      (natToWords32 8 (montMul (words32Nat inp.qyWs) (words32Nat constR2PWords))) := by
    rw [hqxMEq, hqyMEq]
  have hdPEq : mkDP inp = mkDPWords (c0Phase0CZFinal (mkQxM inp) (mkQyM inp)) := by
    unfold mkDP; rw [ite_eq_right (fun h => h.elim hB0 hC0)]
  have hdPSpec := mkDPWords_spec (z := c0Phase0CZFinal (mkQxM inp) (mkQyM inp))
    (by rw [hzFEq]; exact hzF1) (by rw [hzFEq]; exact hzFM.2)
  have htblQ := h0cTblFn (mkDP inp) (mkU1 inp) (mkU2 inp)
    (c0BcProgSpec c0BcOncurve (c0OnBSlots (mkQxM inp) (mkQyM inp))).2
    (by rw [hdPEq, ← hzFEq]; exact hdPSpec.2.2)
  have hP0cEq := c0Phase0CSpec_eq_mkP0CSlots (mkQxM inp) (mkQyM inp) (mkDP inp) (mkU1 inp)
    (mkU2 inp)
    (c0BcProgSpec c0BcOncurve (c0OnBSlots (mkQxM inp) (mkQyM inp))).2 (mkP0C inp) rfl
  have htblQ' : ∀ j : Fin 4,
      MontWord (mkTblXQ inp j) ∧ MontWord (mkTblYQ inp j) ∧ 1 ≤ words32Nat (mkTblYQ inp j) ∧
      AffPt.pt (wordToFp (mkTblXQ inp j)).val (wordToFp (mkTblYQ inp j)).val =
        affNMul (2 * j.val + 1) (.pt (words32Nat inp.qxWs) (words32Nat inp.qyWs)) :=
    c0Phase0C_tbl_of_eq hqxMEq hqyMEq hP0cEq.2.2.2.2.2.1 hP0cEq.2.2.2.2.2.2
      hP0cEq.2.2.2.1 hP0cEq.2.2.2.2.1 hP0cEq.2.1 hP0cEq.2.2.1 htblQ
  let tX : Fin 4 → L32 := mkTblXQ inp
  let tY : Fin 4 → L32 := mkTblYQ inp
  obtain ⟨r1, hr1Eq⟩ : ∃ x, x = wnafEnc 6 (words32Nat (mkU1 inp)) := ⟨_, rfl⟩
  obtain ⟨r2, hr2Eq⟩ : ∃ x, x = wnafEnc 4 (words32Nat (mkU2 inp)) := ⟨_, rfl⟩
  have hw1 := wnafEnc_eval_and_bounds_eq hr1Eq (by decide) (words32Nat_lt_pow256 hu1V.1)
  have hw2 := wnafEnc_eval_and_bounds_eq hr2Eq (by decide) (words32Nat_lt_pow256 hu2V.1)
  have hSh := megaShamirBuild_spec (tblXQ := tX) (tblYQ := tY) (r1 := r1) (r2 := r2)
    hQOn htblQ' hw1.2.1 hw1.2.2 hw2.2.1 hw2.2.2
    (r1.length + r2.length) r1.length r2.length true 0 (mkU1 inp) (mkU2 inp)
    ((mkP0C inp).sN1 ⟨2, by decide⟩) .inf
    rfl (Nat.le_refl _) (Nat.le_refl _) (fun h => by cases h) rfl
  have hnotBC : ¬ (mkOkBasic inp = 0#32 ∨ mkOkCurve inp = 0#32) := fun h => h.elim hB0 hC0
  have hShOutEq : mkShOut inp =
      megaShamirBuild tX tY r1 r2 (r1.length + r2.length) r1.length r2.length
        true 0 (mkU1 inp) (mkU2 inp) ((mkP0C inp).sN1 ⟨2, by decide⟩) := by
    unfold mkShOut; dsimp only; rw [← hr1Eq, ← hr2Eq]; exact ite_eq_right hnotBC
  rw [← hShOutEq] at hSh
  have hTargetAff :
      affAdd (affAdd (affNMul (2 ^ 0) .inf) (affZMul (wnafEval (r1.take r1.length)) G_aff))
        (affZMul (wnafEval (r2.take r2.length)) (.pt (words32Nat inp.qxWs) (words32Nat inp.qyWs))) =
      shamirMergeAff G_aff (.pt (words32Nat inp.qxWs) (words32Nat inp.qyWs))
        (wnafEnc 6 (ordMul (words32Nat inp.zWs % n256) (ordInvChain (words32Nat inp.sWs))))
        (wnafEnc 4 (ordMul (words32Nat inp.rWs) (ordInvChain (words32Nat inp.sWs)))) := by
    have hu1Eq : words32Nat (mkU1 inp) =
      ordMul (words32Nat inp.zWs % n256) (ordInvChain (words32Nat inp.sWs)) := by
      unfold mkU1
      have hlt : ordMul (words32Nat (mkZMod inp)) (ordInvChain (words32Nat inp.sWs)) < p256 :=
        Nat.lt_trans (Nat.mod_lt _ n256_pos) n256_lt_p256
      rw [words32Nat_natToWords32_of_lt hlt, hMod.2]
    have hu2Eq : words32Nat (mkU2 inp) =
      ordMul (words32Nat inp.rWs) (ordInvChain (words32Nat inp.sWs)) := by
      unfold mkU2
      have hlt : ordMul (words32Nat inp.rWs) (ordInvChain (words32Nat inp.sWs)) < p256 :=
        Nat.lt_trans (Nat.mod_lt _ n256_pos) n256_lt_p256
      exact words32Nat_natToWords32_of_lt hlt
    rw [List.take_length, List.take_length, hw1.1, hw2.1, affNMul_inf', affAdd_inf_left,
      hu1Eq, hu2Eq,
      shamirMergeAff_eq
        (u1 := ordMul (words32Nat inp.zWs % n256) (ordInvChain (words32Nat inp.sWs)))
        (u2 := ordMul (words32Nat inp.rWs) (ordInvChain (words32Nat inp.sWs)))
        (Nat.lt_trans (Nat.mod_lt _ n256_pos) n256_lt_pow256)
        (Nat.lt_trans (Nat.mod_lt _ n256_pos) n256_lt_pow256) hQOn]
    rfl
  have hOutRepr := hTargetAff ▸ hSh.2.2.2.2.2.2
  have hOutZLen : (mkShOut inp).outZ.length = 8 := by
    have hZEq0 : (c0P1LoopSpec (mkU1 inp) (mkU2 inp) ((mkP0C inp).sN1 ⟨2, by decide⟩) true
        (mkShOut inp).c0Cmds).2.2.2.1 = (mkShOut inp).outZ :=
      congrArg (fun x => x.2.2.1) hSh.2.2.2.2.2.1
    rw [← hZEq0]
    exact c0P1LoopSpec_z_len _ hSh.1 (mkU1 inp) (mkU2 inp) ((mkP0C inp).sN1 ⟨2, by decide⟩) true
      (by have h1 := (htblQ' ⟨1, by decide⟩).1.1; exact h1)
  let b := mkMegaRunBundle inp
  have hp0Eq : b.d1.p0Ops = c1P0BOps (mkQxSafe inp) (mkQySafe inp) (mkQxM inp) (mkQyM inp) ++
      c1P0COps (mkQxM inp) (mkQyM inp) (mkDP inp)
        (c0BcProgSpec c0BcOncurve (c0OnBSlots (mkQxM inp) (mkQyM inp))).2 := by
    change (if mkOkBasic inp = 0#32 then [] else if mkOkCurve inp = 0#32 then _ else _) = _
    rw [ite_eq_right hB0, ite_eq_right hC0]
  have hp2Eq : b.d1.p2Ops = c1P2Ops inp.rWs (mkShOut inp).outX (mkShOut inp).outZ
    (mkShOut inp).outInf := by
    change (if mkOkBasic inp = 0#32 ∨ mkOkCurve inp = 0#32 then [] else _) = _
    rw [ite_eq_right hnotBC]
  refine ⟨?_, fun _ => ⟨hr1, hrN⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hsL, hrL, hzL, hB01,
      by change (mkQxSafe inp).length = 8; rw [hqxSafe]; exact hqxL,
      by change words32Nat (mkQxSafe inp) < p256; rw [hqxSafe]; exact hqxP,
      by change (mkQySafe inp).length = 8; rw [hqySafe]; exact hqyL,
      by change words32Nat (mkQySafe inp) < p256; rw [hqySafe]; exact hqyP,
      by change (mkDP inp).length = 8; rw [hdPEq]; exact hdPSpec.1,
      by change words32Nat (mkDP inp) < p256; rw [hdPEq]; exact hdPSpec.2.1,
      hu1V.1, hu1V.2, hu2V.1, hu2V.2, hSh.1⟩
  · intro st0
    have hd1Eq : b.d1 = ⟨mkOkBasic inp, b.d1.p0Ops, mkOkCurve inp, mkU1 inp, mkU2 inp,
        (mkShOut inp).c1Steps, (mkShOut inp).c1TailDbls, b.d1.p2Ops⟩ := rfl
    rw [hd1Eq]
    refine ⟨hB01, fun _ => ⟨?_, hC01, fun _ => ?_⟩⟩
    · rw [hp0Eq]
      intro op hop
      rcases List.mem_append.mp hop with h1 | h2
      · exact c1P0BOps_valid (by rw [hqxSafe]; exact hqxL) (by rw [hqySafe]; exact hqyL)
          (natToWords32_length ..) (natToWords32_length ..) op h1
      · exact c1P0COps_valid (natToWords32_length ..) (natToWords32_length ..)
          (by rw [hdPEq]; exact hdPSpec.1) hOnLen op h2
    · have hstP0Tbl : (c1HelperLoopSpec st0 b.d1.p0Ops).2.tblXQ = tX := by
        rw [hp0Eq, c1HelperLoopSpec_eq_opsComm, c1HelperOpsComm_append,
          (c1P0COps_state_indep (mkQxM inp) (mkQyM inp) (mkDP inp) _ (mkP0C inp) rfl _ c1DummySt).2]
        funext ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      refine ⟨hu1V.1, hu2V.1, fun j => by rw [hstP0Tbl]; exact (htblQ' j).1.2, ?_, ?_⟩
      · dsimp only
        rw [← hr1Eq, ← hr2Eq]
        exact hSh.2.1
      · rw [hp2Eq]
        exact c1P2Ops_valid hrL hOutZLen
  · rw [hp2Eq]
    exact c1P2Ops_noOvl inp.rWs (mkShOut inp).outX (mkShOut inp).outZ (mkShOut inp).outInf
  · refine ⟨hqxL, hqyL, hRs01, hsL, hrL, hMod.1, hu1V.1, hu2V.1, hC01,
      natToWords32_length ..,
      by change (c0Phase0CZFinal (mkQxM inp) (mkQyM inp)).length = 8; rw [hzFEq]; exact hzFM.1,
      by change (mkDP inp).length = 8; rw [hdPEq]; exact hdPSpec.1,
      h0cL.2.1, h0cL.2.2.1, h0cL.2.2.2, fun _ => ?_⟩
    refine ⟨fun j => ?_, hSh.2.2.1, hSh.2.2.2.1 rfl⟩
    have htEq : b.d2.tblYQ j = tY j := by
      rcases j with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    rw [htEq]; exact ⟨(htblQ' j).2.2.1, (htblQ' j).2.1.2⟩
  · intro _
    refine ⟨hsL, hs1, hsN, hrL, hrN, hMod.1, hMod.2 ▸ Nat.mod_lt _ n256_pos, fun _ =>
      ⟨by change (c0Phase0CZFinal (mkQxM inp) (mkQyM inp)).length = 8; rw [hzFEq]; exact hzFM.1,
       by change 1 ≤ words32Nat (c0Phase0CZFinal (mkQxM inp) (mkQyM inp)); rw [hzFEq]; exact hzF1,
       by change words32Nat (c0Phase0CZFinal (mkQxM inp) (mkQyM inp)) <
         p256; rw [hzFEq]; exact hzFM.2,
       by change (mkDP inp).length = 8; rw [hdPEq]; exact hdPSpec.1,
       by change words32Nat (mkDP inp) < p256; rw [hdPEq]; exact hdPSpec.2.1,
       by change (words32Nat (mkDP inp) * words32Nat (c0Phase0CZFinal (mkQxM inp) (mkQyM inp))) %
         p256 = _; rw [hdPEq]; exact hdPSpec.2.2,
       hSh.2.2.2.2.1⟩⟩
  · obtain ⟨rOn, hrOn⟩ : ∃ x, x = c0BcProgSpec c0BcOncurve (c0OnBSlots (mkQxM inp) (mkQyM inp)) :=
      ⟨_, rfl⟩
    have hC0' : (if rOn.2 ⟨3, by decide⟩ = rOn.2 ⟨4, by decide⟩ then (1#32 : W32) else 0#32) ≠
      0#32 :=
      fun h => hC0 ((mkOkCurve_eq_ite inp hB0 rOn hrOn).trans h)
    have hx3QrOn : (c0Phase0CSpec (mkQxM inp) (mkQyM inp) b.d0.dP b.d0.u1 b.d0.u2
      rOn.2).2.2.2.2.2.2.1 =
        (mkP0C inp).sN1 ⟨2, by decide⟩ := by
      rw [hrOn]; exact hP0cEq.2.2.2.2.2.1
    rw [c0MainSpec_verdict_path3 b.d0 (mkQxM inp) (mkQyM inp) rOn hB0 rfl rfl hrOn hC0'
        ((mkP0C inp).sN1 ⟨2, by decide⟩) hx3QrOn _ _ _ _ hSh.2.2.2.2.2.1]
    change (c0Phase2Spec inp.rWs (mkShOut inp).outX (mkShOut inp).outZ (mkShOut inp).outInf).2 = _
    rw [c0Phase2_verdict_spec hrL hr1 hrN hOutRepr]
    unfold MegaExpectedWord
    rw [← hVerModel]
    have hokBTrue : decide (1 ≤ words32Nat inp.rWs ∧ words32Nat inp.rWs < n256 ∧
        1 ≤ words32Nat inp.sWs ∧ words32Nat inp.sWs < n256 ∧
        words32Nat inp.qxWs < p256 ∧ words32Nat inp.qyWs < p256) = true :=
      decide_eq_true ⟨hr1, hrN, hs1, hsN, hqxP, hqyP⟩
    simp only [hokBTrue, hOnTrue, Bool.and_self, ↓reduceIte]
    rfl

theorem mkMegaRunBundle_valid_and_verdict {inp : MegaInput} (hv : inp.valid) :
    let b := mkMegaRunBundle inp
    b.d0.valid ∧
    (b.d0.okBasic ≠ 0#32 → 1 ≤ words32Nat b.d0.r ∧ words32Nat b.d0.r < n256) ∧
    (∀ st0 : C1HelperState, b.d1.valid st0) ∧
    (∀ op ∈ b.d1.p2Ops, ∀ slot, op ≠ .ldOvl slot) ∧
    b.d2.valid ∧
    b.d3.valid ∧
    (c0MainSpec b.d0).2 = MegaExpectedWord inp.sWs inp.rWs inp.zWs inp.qxWs inp.qyWs := by
  by_cases hB0 : mkOkBasic inp = 0#32
  · exact mkMegaRunBundle_path1 hv hB0
  · by_cases hC0 : mkOkCurve inp = 0#32
    · exact mkMegaRunBundle_path2 hv hB0 hC0
    · exact mkMegaRunBundle_path3 hv hB0 hC0

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
