/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384Sec1Proof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384PtAddProof
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RV32IMAC Lifting for `verify_p384_prehash_der` Loop, Final Check & Epilogue (`P384VerifyLoop`)

Exact machine-code lifting directly over `P384SafeSteps` for the second half of
`verify_p384_prehash_der` (`0x6009_06ba..0x6009_07d0`, 2928 B = 732 words stack):
1. `verify_epilogue` (`0x6009_07a2..0x6009_07ce`) & `verify_err_7a0` (`0x6009_07a0`)
2. `verify_shamir_loop` (`0x6009_06ba..0x6009_0742`) matching `shamirLoopMont` over all 384 bits
3. `verify_final_check` (`0x6009_0742..0x6009_07ce`) matching
   `checkOptEq r (match jacToAffineMont ...)`
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 1. Pure Helpers: Bit-Loop Splitting, `fe12` Byte Equality & 302-Word Frame Split/Merge -/

/-- Tag word encoding `Option (Nat × Nat)` for `gq`: `0` for `none`, `1` for `some _`. -/
def gqTagOf (gqOpt : Option (Nat × Nat)) : BitVec 32 :=
  match gqOpt with
  | none => 0#32
  | some _ => 1#32

/-- One bit step of Shamir's trick (factored out so `shamir_bit_step` avoids dependent `match`). -/
def shamirStepPt (G Q : Nat × Nat) (gqOpt : Option (Nat × Nat))
    (b1 b2 : Nat) (acc : JacPt) : JacPt :=
  let d := ptDoubleMont acc
  if b1 = 1 ∧ b2 = 0 then ptAddMixedMont d G
  else if b1 = 0 ∧ b2 = 1 then ptAddMixedMont d Q
  else if b1 = 1 ∧ b2 = 1 then
    match gqOpt with
    | some p => ptAddMixedMont d p
    | none => d
  else d

/-- Process `k` bits of Shamir's trick starting at bit index `lo` (MSB-first: `lo+k-1` down to
`lo`). -/
def shamirBits (G Q : Nat × Nat) (gq : Option (Nat × Nat)) (u1 u2 lo : Nat) :
    Nat → JacPt → JacPt
  | 0, acc => acc
  | k + 1, acc =>
    shamirBits G Q gq u1 u2 lo k
      (shamirStepPt G Q gq ((u1 / 2 ^ (lo + k)) % 2) ((u2 / 2 ^ (lo + k)) % 2) acc)

private theorem shamirBits_zero (G Q : Nat × Nat) (gq : Option (Nat × Nat)) (u1 u2 lo : Nat)
    (acc : JacPt) : shamirBits G Q gq u1 u2 lo 0 acc = acc := rfl

private theorem shamirBits_succ (G Q : Nat × Nat) (gq : Option (Nat × Nat)) (u1 u2 lo k : Nat)
    (acc : JacPt) :
    shamirBits G Q gq u1 u2 lo (k + 1) acc =
      shamirBits G Q gq u1 u2 lo k
        (shamirStepPt G Q gq ((u1 / 2 ^ (lo + k)) % 2) ((u2 / 2 ^ (lo + k)) % 2) acc) := rfl

private theorem shamirLoopMont_zero (G Q : Nat × Nat) (gq : Option (Nat × Nat)) (u1 u2 : Nat)
    (acc : JacPt) : shamirLoopMont G Q gq u1 u2 0 acc = acc := rfl

theorem shamirLoopMont_split (G Q : Nat × Nat) (gq : Option (Nat × Nat)) (u1 u2 lo : Nat) :
    ∀ k acc,
      shamirLoopMont G Q gq u1 u2 (lo + k) acc =
        shamirLoopMont G Q gq u1 u2 lo (shamirBits G Q gq u1 u2 lo k acc)
  | 0, acc => rfl
  | k + 1, acc => by
    change shamirLoopMont G Q gq u1 u2 ((lo + k) + 1) acc =
      shamirLoopMont G Q gq u1 u2 lo (shamirBits G Q gq u1 u2 lo (k + 1) acc)
    dsimp only [shamirLoopMont, shamirBits, shamirStepPt]
    exact shamirLoopMont_split G Q gq u1 u2 lo k _

theorem shamirBits_canonical {G Q : Nat × Nat} {gq : Option (Nat × Nat)}
    (hG : G.1 < p384 ∧ G.2 < p384) (hQ : Q.1 < p384 ∧ Q.2 < p384)
    (hGQ : ∀ p, gq = some p → p.1 < p384 ∧ p.2 < p384)
    (u1 u2 lo : Nat) : ∀ k acc, acc.canonical → (shamirBits G Q gq u1 u2 lo k acc).canonical
  | 0, acc, hAcc => hAcc
  | k + 1, acc, _ => by
    apply shamirBits_canonical hG hQ hGQ u1 u2 lo k
    unfold shamirStepPt
    split
    · exact ptAddMixedMont_canonical hG
    · split
      · exact ptAddMixedMont_canonical hQ
      · split
        · cases h : gq with
          | none => exact ptDoubleMont_canonical acc
          | some p => exact ptAddMixedMont_canonical (hGQ p h)
        · exact ptDoubleMont_canonical acc

theorem fe12_bytes_eq_iff (a b : Fe12) :
    (∀ i < 48, wordsToBytes (fe12Words a) i = wordsToBytes (fe12Words b) i) ↔
      fe12Val a = fe12Val b := by
  constructor
  · intro h
    have hW : ∀ j < 12, fe12Words a j = fe12Words b j := by
      intro j hj
      rw [← bytesToWords_wordsToBytes (fe12Words a) j,
        ← bytesToWords_wordsToBytes (fe12Words b) j]
      unfold bytesToWords
      rw [h (4 * j) (by omega), h (4 * j + 1) (by omega),
        h (4 * j + 2) (by omega), h (4 * j + 3) (by omega)]
    have hEq : a = b := by
      funext j
      have hj := hW j.val j.isLt
      simpa [fe12Words, j.isLt] using hj
    rw [hEq]
  · intro h i _
    have hEq : a = b := by
      rw [← fe12OfNat_fe12Val a, ← fe12OfNat_fe12Val b, h]
    rw [hEq]

theorem jacSep_eq_words36 (base : BitVec 32) (x y z : Fe12)
    (hWrap : base.toNat + 144 ≤ 2 ^ 32) :
    jacSep base x y z =
      (P384Region.word base 36 (fun i =>
        if i < 12 then fe12Words x i
        else if i < 24 then fe12Words y (i - 12)
        else fe12Words z (i - 24))).asSep := by
  let ws : Nat → BitVec 32 := fun i =>
    if i < 12 then fe12Words x i
    else if i < 24 then fe12Words y (i - 12)
    else fe12Words z (i - 24)
  have h1 := wordRegion_split_add base 12 24 ws hWrap
  have h2 := wordRegion_split_add (base + 48#32) 12 12 (fun i => ws (12 + i))
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  rw [show (12 + 24 : Nat) = 36 from rfl, show BitVec.ofNat 32 (4 * 12) = 48#32 from rfl] at h1
  rw [show (12 + 12 : Nat) = 24 from rfl, show BitVec.ofNat 32 (4 * 12) = 48#32 from rfl,
    show (base + 48#32) + 48#32 = base + 96#32 by rw [BitVec.add_assoc]; rfl] at h2
  have hA : (P384Region.word base 12 ws).asSep = fe12Sep base x :=
    wordRegion_congr (fun i hi => by simp [ws, hi])
  have hB : (P384Region.word (base + 48#32) 12 (fun i => ws (12 + i))).asSep =
      fe12Sep (base + 48#32) y :=
    wordRegion_congr (fun i hi => by
      simp [ws, show ¬(12 + i < 12) by omega, show 12 + i < 24 by omega])
  have hC : (P384Region.word (base + 96#32) 12 (fun i => ws (12 + (12 + i)))).asSep =
      fe12Sep (base + 96#32) z :=
    wordRegion_congr (fun i _ => by
      simp [ws, show ¬(12 + (12 + i) < 12) by omega, show ¬(12 + (12 + i) < 24) by omega]
      congr 1
      omega)
  unfold jacSep
  rw [h1, h2, hA, hB, hC]

theorem words36_eq_jacSep (base : BitVec 32) (ws : Nat → BitVec 32)
    (hWrap : base.toNat + 144 ≤ 2 ^ 32) :
    (P384Region.word base 36 ws).asSep =
      jacSep base (wordsToFe12 ws) (wordsToFe12 (fun i => ws (12 + i)))
        (wordsToFe12 (fun i => ws (24 + i))) := by
  rw [jacSep_eq_words36 base _ _ _ hWrap]
  exact wordRegion_congr (fun i hi => by
    by_cases h1 : i < 12
    · simp [h1, fe12Words, wordsToFe12]
    · by_cases h2 : i < 24
      · simp [h1, h2, fe12Words, wordsToFe12, show i - 12 < 12 by omega,
          show 12 + (i - 12) = i by omega]
      · simp [h1, h2, fe12Words, wordsToFe12, show i - 24 < 12 by omega,
          show 24 + (i - 24) = i by omega])

theorem jacSep_split_optAff (base : BitVec 32) (x y z : Fe12)
    (hWrap : base.toNat + 144 ≤ 2 ^ 32) :
    ∃ (tag0 : BitVec 32) (ax0 ay0 : Fe12) (wRest : Nat → BitVec 32),
      jacSep base x y z =
        (P384Region.word base 1 (fun _ => tag0)).asSep ⋆
        (affSep (base + 4#32) ax0 ay0 ⋆
        (P384Region.word (base + 100#32) 11 wRest).asSep) := by
  let ws : Nat → BitVec 32 := fun i =>
    if i < 12 then fe12Words x i
    else if i < 24 then fe12Words y (i - 12)
    else fe12Words z (i - 24)
  refine ⟨ws 0, wordsToFe12 (fun i => ws (1 + i)), wordsToFe12 (fun i => ws (13 + i)),
    fun i => ws (25 + i), ?_⟩
  rw [jacSep_eq_words36 base x y z hWrap]
  have h1 := wordRegion_split_add base 1 35 ws hWrap
  have h2 := wordRegion_split_add (base + 4#32) 12 23 (fun i => ws (1 + i))
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  have h3 := wordRegion_split_add (base + 52#32) 12 11 (fun i => ws (13 + i))
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  rw [show (1 + 35 : Nat) = 36 from rfl, show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl] at h1
  rw [show (12 + 23 : Nat) = 35 from rfl, show BitVec.ofNat 32 (4 * 12) = 48#32 from rfl,
    show (base + 4#32) + 48#32 = base + 52#32 by rw [BitVec.add_assoc]; rfl] at h2
  rw [show (12 + 11 : Nat) = 23 from rfl, show BitVec.ofNat 32 (4 * 12) = 48#32 from rfl,
    show (base + 52#32) + 48#32 = base + 100#32 by rw [BitVec.add_assoc]; rfl] at h3
  have hA : (P384Region.word base 1 ws).asSep = (P384Region.word base 1 (fun _ => ws 0)).asSep :=
    wordRegion_congr (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      rfl)
  have hB : (P384Region.word (base + 52#32) 23 (fun i => ws (1 + (12 + i)))).asSep =
      (P384Region.word (base + 52#32) 23 (fun i => ws (13 + i))).asSep :=
    wordRegion_congr (fun i _ => by congr 1; omega)
  have hC : (P384Region.word (base + 100#32) 11 (fun i => ws (13 + (12 + i)))).asSep =
      (P384Region.word (base + 100#32) 11 (fun i => ws (25 + i))).asSep :=
    wordRegion_congr (fun i _ => by congr 1; omega)
  unfold affSep
  rw [h1, h2, hB, h3, hA, hC, wordRegion_eq_fe12Sep, wordRegion_eq_fe12Sep,
    show (base + 4#32) + 48#32 = base + 52#32 by rw [BitVec.add_assoc]; rfl]
  sep_perm

theorem jacSep_merge_optAff (base : BitVec 32) (tag : BitVec 32) (ax ay : Fe12)
    (wRest : Nat → BitVec 32) (hWrap : base.toNat + 144 ≤ 2 ^ 32) :
    ∃ x y z : Fe12,
      (P384Region.word base 1 (fun _ => tag)).asSep ⋆
      (affSep (base + 4#32) ax ay ⋆ (P384Region.word (base + 100#32) 11 wRest).asSep) =
        jacSep base x y z := by
  let ws : Nat → BitVec 32 := fun i =>
    if i = 0 then tag
    else if i < 13 then fe12Words ax (i - 1)
    else if i < 25 then fe12Words ay (i - 13)
    else wRest (i - 25)
  refine ⟨wordsToFe12 ws, wordsToFe12 (fun i => ws (12 + i)),
    wordsToFe12 (fun i => ws (24 + i)), ?_⟩
  rw [← words36_eq_jacSep base ws hWrap]
  have h1 := wordRegion_split_add base 1 35 ws hWrap
  have h2 := wordRegion_split_add (base + 4#32) 12 23 (fun i => ws (1 + i))
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  have h3 := wordRegion_split_add (base + 52#32) 12 11 (fun i => ws (13 + i))
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  rw [show (1 + 35 : Nat) = 36 from rfl, show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl] at h1
  rw [show (12 + 23 : Nat) = 35 from rfl, show BitVec.ofNat 32 (4 * 12) = 48#32 from rfl,
    show (base + 4#32) + 48#32 = base + 52#32 by rw [BitVec.add_assoc]; rfl] at h2
  rw [show (12 + 11 : Nat) = 23 from rfl, show BitVec.ofNat 32 (4 * 12) = 48#32 from rfl,
    show (base + 52#32) + 48#32 = base + 100#32 by rw [BitVec.add_assoc]; rfl] at h3
  have hA : (P384Region.word base 1 ws).asSep = (P384Region.word base 1 (fun _ => tag)).asSep :=
    wordRegion_congr (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      rfl)
  have hB : (P384Region.word (base + 4#32) 12 (fun i => ws (1 + i))).asSep =
      fe12Sep (base + 4#32) ax :=
    wordRegion_congr (fun i hi => by
      simp [ws, show 1 + i < 13 by omega])
  have hC0 : (P384Region.word (base + 52#32) 23 (fun i => ws (1 + (12 + i)))).asSep =
      (P384Region.word (base + 52#32) 23 (fun i => ws (13 + i))).asSep :=
    wordRegion_congr (fun i _ => by congr 1; omega)
  have hC : (P384Region.word (base + 52#32) 12 (fun i => ws (13 + i))).asSep =
      fe12Sep (base + 52#32) ay :=
    wordRegion_congr (fun i hi => by
      simp [ws, show ¬(13 + i < 13) by omega, show 13 + i < 25 by omega])
  have hD : (P384Region.word (base + 100#32) 11 (fun i => ws (13 + (12 + i)))).asSep =
      (P384Region.word (base + 100#32) 11 wRest).asSep :=
    wordRegion_congr (fun i _ => by
      simp [ws, show ¬(13 + (12 + i) < 13) by omega, show ¬(13 + (12 + i) < 25) by omega]
      congr 1
      omega)
  unfold affSep
  rw [h1, h2, hC0, h3, hA, hB, hC, hD,
    show (base + 4#32) + 48#32 = base + 52#32 by rw [BitVec.add_assoc]; rfl]
  sep_perm

theorem memcpy_jac_spec {st0 : MachineState 32} {ra dst src : BitVec 32}
    {oldX oldY oldZ x y z : Fe12} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_MEMCPY)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hA0 : st0.data.regs.get .a0 = dst) (hA1 : st0.data.regs.get .a1 = src)
    (hA2 : st0.data.regs.get .a2 = 144#32)
    (hWrapD : dst.toNat + 144 ≤ 2 ^ 32) (hWrapS : src.toNat + 144 ≤ 2 ^ 32)
    (hMem : st0.data.dmem =⋆ jacSep dst oldX oldY oldZ ⋆ (jacSep src x y z ⋆ frame)) :
    ∃ steps st1, P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      st1.data.regs.get .a0 = dst ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ jacSep dst x y z ⋆ (jacSep src x y z ⋆ frame) := by
  rw [jacSep_eq_words36 dst oldX oldY oldZ hWrapD, jacSep_eq_words36 src x y z hWrapS] at hMem
  obtain ⟨steps, st1, hSt, hPc1, hRa1, hA0_1, hAbi1, hMem1⟩ :=
    memcpy_words_spec (nWords := 36) hPc hRa hRaAl hA0 hA1 hA2 (by decide) hWrapD hWrapS hMem
  rw [← jacSep_eq_words36 dst x y z hWrapD, ← jacSep_eq_words36 src x y z hWrapS] at hMem1
  exact ⟨steps, st1, hSt, hPc1, hRa1, hA0_1, hAbi1, hMem1⟩

private theorem affSep_eq_words24 (base : BitVec 32) (x y : Fe12)
    (hWrap : base.toNat + 96 ≤ 2 ^ 32) :
    affSep base x y =
      (P384Region.word base 24 (fun i =>
        if i < 12 then fe12Words x i else fe12Words y (i - 12))).asSep := by
  let ws : Nat → BitVec 32 := fun i => if i < 12 then fe12Words x i else fe12Words y (i - 12)
  have h1 := wordRegion_split_add base 12 12 ws hWrap
  rw [show (12 + 12 : Nat) = 24 from rfl, show BitVec.ofNat 32 (4 * 12) = 48#32 from rfl] at h1
  have hA : (P384Region.word base 12 ws).asSep = fe12Sep base x :=
    wordRegion_congr (fun i hi => by simp [ws, hi])
  have hB : (P384Region.word (base + 48#32) 12 (fun i => ws (12 + i))).asSep =
      fe12Sep (base + 48#32) y :=
    wordRegion_congr (fun i _ => by simp [ws, show ¬(12 + i < 12) by omega])
  unfold affSep
  rw [h1, hA, hB]

private theorem fe12Arr_eq_words (base : BitVec 32) (n : Nat) (vals : Nat → Fe12)
    (hWrap : base.toNat + 4 * (12 * n) ≤ 2 ^ 32) :
    ∃ ws : Nat → BitVec 32, fe12Arr base n vals = (P384Region.word base (12 * n) ws).asSep := by
  let ws : Nat → BitVec 32 := fun i => fe12Words (vals (i / 12)) (i % 12)
  refine ⟨ws, ?_⟩
  rw [wordRegion_eq_fe12Arr base n ws (by omega)]
  have hV : (fun j => wordsToFe12 (fun i => ws (12 * j + i))) = vals := by
    funext j k
    have hk := k.isLt
    simp only [wordsToFe12, ws, show (12 * j + k.val) / 12 = j by omega,
      show (12 * j + k.val) % 12 = k.val by omega, fe12Words, hk, ↓reduceDIte]
  rw [hV]

private theorem wordRegion_merge_ex {base : BitVec 32} {n1 n2 : Nat}
    {w1 w2 : Nat → BitVec 32} (hWrap : base.toNat + 4 * (n1 + n2) ≤ 2 ^ 32) :
    ∃ ws : Nat → BitVec 32,
      (P384Region.word base n1 w1).asSep ⋆
        (P384Region.word (base + BitVec.ofNat 32 (4 * n1)) n2 w2).asSep =
      (P384Region.word base (n1 + n2) ws).asSep :=
  ⟨fun i => if i < n1 then w1 i else w2 (i - n1), wordRegion_merge_add base n1 n2 w1 w2 hWrap⟩

/-- Split the 302-word body of `verify_p384_prehash_der` (`spB + 0..1208`) into its typed slots. -/
theorem verifyBody302_split (spB : BitVec 32) (ws : Nat → BitVec 32)
    (hWrap : spB.toNat + 1208 ≤ 2 ^ 32) :
    ∃ (wPad0 : Nat → BitVec 32) (qX qY : Fe12) (vals : Nat → Fe12) (gqTag : BitVec 32)
      (gqX gqY accX accY accZ tmpX tmpY tmpZ rAffX rAffY xNorm rFe sFe : Fe12),
      (P384Region.word spB 302 ws).asSep =
        (P384Region.word spB 1 wPad0).asSep ⋆
        (affSep (spB + 4#32) qX qY ⋆
        (fe12Arr (spB + 100#32) 10 vals ⋆
        ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag)).asSep ⋆
        (affSep (spB + 584#32) gqX gqY ⋆
        (jacSep (spB + 680#32) accX accY accZ ⋆
        (jacSep (spB + 824#32) tmpX tmpY tmpZ ⋆
        (affSep (spB + 968#32) rAffX rAffY ⋆
        (fe12Sep (spB + 1064#32) xNorm ⋆
        affSep (spB + 1112#32) rFe sFe)))))))) := by
  have h1 := wordRegion_split_add spB 1 301 ws hWrap
  have h2 := wordRegion_split_add (spB + 4#32) 24 277 (fun i => ws (1 + i))
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  have h3 := wordRegion_split_add (spB + 100#32) 120 157 (fun i => ws (25 + i))
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  have h4 := wordRegion_split_add (spB + 580#32) 1 156 (fun i => ws (145 + i))
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  have h5 := wordRegion_split_add (spB + 584#32) 24 132 (fun i => ws (146 + i))
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  have h6 := wordRegion_split_add (spB + 680#32) 36 96 (fun i => ws (170 + i))
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  have h7 := wordRegion_split_add (spB + 824#32) 36 60 (fun i => ws (206 + i))
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  have h8 := wordRegion_split_add (spB + 968#32) 24 36 (fun i => ws (242 + i))
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  have h9 := wordRegion_split_add (spB + 1064#32) 12 24 (fun i => ws (266 + i))
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  have hArr10 := wordRegion_eq_fe12Arr (spB + 100#32) 10 (fun i => ws (25 + i))
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  have hAffQ : (P384Region.word (spB + 4#32) 24 (fun i => ws (1 + i))).asSep =
      affSep (spB + 4#32) (wordsToFe12 (fun i => ws (1 + i)))
        (wordsToFe12 (fun i => ws (13 + i))) := by
    rw [affSep_eq_words24 _ _ _ (by rw [bv32_add_toNat_of_le (by omega)]; omega)]
    exact wordRegion_congr (fun i hi => by
      by_cases h : i < 12
      · simp [h, fe12Words, wordsToFe12]
      · simp [h, fe12Words, wordsToFe12, show i - 12 < 12 by omega,
          show 13 + (i - 12) = 1 + i by omega])
  have hAffGQ : (P384Region.word (spB + 584#32) 24 (fun i => ws (146 + i))).asSep =
      affSep (spB + 584#32) (wordsToFe12 (fun i => ws (146 + i)))
        (wordsToFe12 (fun i => ws (158 + i))) := by
    rw [affSep_eq_words24 _ _ _ (by rw [bv32_add_toNat_of_le (by omega)]; omega)]
    exact wordRegion_congr (fun i hi => by
      by_cases h : i < 12
      · simp [h, fe12Words, wordsToFe12]
      · simp [h, fe12Words, wordsToFe12, show i - 12 < 12 by omega,
          show 158 + (i - 12) = 146 + i by omega])
  have hAffR : (P384Region.word (spB + 968#32) 24 (fun i => ws (242 + i))).asSep =
      affSep (spB + 968#32) (wordsToFe12 (fun i => ws (242 + i)))
        (wordsToFe12 (fun i => ws (254 + i))) := by
    rw [affSep_eq_words24 _ _ _ (by rw [bv32_add_toNat_of_le (by omega)]; omega)]
    exact wordRegion_congr (fun i hi => by
      by_cases h : i < 12
      · simp [h, fe12Words, wordsToFe12]
      · simp [h, fe12Words, wordsToFe12, show i - 12 < 12 by omega,
          show 254 + (i - 12) = 242 + i by omega])
  have hAffRS : (P384Region.word (spB + 1112#32) 24 (fun i => ws (278 + i))).asSep =
      affSep (spB + 1112#32) (wordsToFe12 (fun i => ws (278 + i)))
        (wordsToFe12 (fun i => ws (290 + i))) := by
    rw [affSep_eq_words24 _ _ _ (by rw [bv32_add_toNat_of_le (by omega)]; omega)]
    exact wordRegion_congr (fun i hi => by
      by_cases h : i < 12
      · simp [h, fe12Words, wordsToFe12]
      · simp [h, fe12Words, wordsToFe12, show i - 12 < 12 by omega,
          show 290 + (i - 12) = 278 + i by omega])
  have hJacAcc := words36_eq_jacSep (spB + 680#32) (fun i => ws (170 + i))
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  have hJacTmp := words36_eq_jacSep (spB + 824#32) (fun i => ws (206 + i))
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  have hGqTag : (P384Region.word (spB + 580#32) 1 (fun i => ws (145 + i))).asSep =
      (P384Region.word (spB + 580#32) 1 (fun _ => ws 145)).asSep :=
    wordRegion_congr (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      rfl)
  refine ⟨ws, wordsToFe12 (fun i => ws (1 + i)), wordsToFe12 (fun i => ws (13 + i)),
    fun j => wordsToFe12 (fun i => ws (25 + (12 * j + i))), ws 145,
    wordsToFe12 (fun i => ws (146 + i)), wordsToFe12 (fun i => ws (158 + i)),
    wordsToFe12 (fun i => ws (170 + i)), wordsToFe12 (fun i => ws (170 + (12 + i))),
    wordsToFe12 (fun i => ws (170 + (24 + i))),
    wordsToFe12 (fun i => ws (206 + i)), wordsToFe12 (fun i => ws (206 + (12 + i))),
    wordsToFe12 (fun i => ws (206 + (24 + i))),
    wordsToFe12 (fun i => ws (242 + i)), wordsToFe12 (fun i => ws (254 + i)),
    wordsToFe12 (fun i => ws (266 + i)),
    wordsToFe12 (fun i => ws (278 + i)), wordsToFe12 (fun i => ws (290 + i)), ?_⟩
  rw [show (302 : Nat) = 1 + 301 from rfl, h1, show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl]
  rw [show (301 : Nat) = 24 + 277 from rfl, h2,
    show (spB + 4#32) + BitVec.ofNat 32 (4 * 24) = spB + 100#32 by rw [BitVec.add_assoc]; rfl]
  rw [wordRegion_congr (base := spB + 100#32) (ws2 := fun i => ws (25 + i))
    (fun i _ => by congr 1; omega)]
  rw [show (277 : Nat) = 120 + 157 from rfl, h3,
    show (spB + 100#32) + BitVec.ofNat 32 (4 * 120) = spB + 580#32 by rw [BitVec.add_assoc]; rfl]
  rw [wordRegion_congr (base := spB + 580#32) (ws2 := fun i => ws (145 + i))
    (fun i _ => by congr 1; omega)]
  rw [show (157 : Nat) = 1 + 156 from rfl, h4,
    show (spB + 580#32) + BitVec.ofNat 32 (4 * 1) = spB + 584#32 by rw [BitVec.add_assoc]; rfl]
  rw [wordRegion_congr (base := spB + 584#32) (ws2 := fun i => ws (146 + i))
    (fun i _ => by congr 1; omega)]
  rw [show (156 : Nat) = 24 + 132 from rfl, h5,
    show (spB + 584#32) + BitVec.ofNat 32 (4 * 24) = spB + 680#32 by rw [BitVec.add_assoc]; rfl]
  rw [wordRegion_congr (base := spB + 680#32) (ws2 := fun i => ws (170 + i))
    (fun i _ => by congr 1; omega)]
  rw [show (132 : Nat) = 36 + 96 from rfl, h6,
    show (spB + 680#32) + BitVec.ofNat 32 (4 * 36) = spB + 824#32 by rw [BitVec.add_assoc]; rfl]
  rw [wordRegion_congr (base := spB + 824#32) (ws2 := fun i => ws (206 + i))
    (fun i _ => by congr 1; omega)]
  rw [show (96 : Nat) = 36 + 60 from rfl, h7,
    show (spB + 824#32) + BitVec.ofNat 32 (4 * 36) = spB + 968#32 by rw [BitVec.add_assoc]; rfl]
  rw [wordRegion_congr (base := spB + 968#32) (ws2 := fun i => ws (242 + i))
    (fun i _ => by congr 1; omega)]
  rw [show (60 : Nat) = 24 + 36 from rfl, h8,
    show (spB + 968#32) + BitVec.ofNat 32 (4 * 24) = spB + 1064#32 by rw [BitVec.add_assoc]; rfl]
  rw [wordRegion_congr (base := spB + 1064#32) (ws2 := fun i => ws (266 + i))
    (fun i _ => by congr 1; omega)]
  rw [show (36 : Nat) = 12 + 24 from rfl, h9,
    show (spB + 1064#32) + BitVec.ofNat 32 (4 * 12) = spB + 1112#32 by rw [BitVec.add_assoc]; rfl]
  rw [wordRegion_congr (base := spB + 1112#32) (ws2 := fun i => ws (278 + i))
    (fun i _ => by congr 1; omega)]
  rw [hAffQ, hArr10, hGqTag, hAffGQ, hJacAcc, hJacTmp, hAffR, wordRegion_eq_fe12Sep, hAffRS]

/-- Merge the typed slots of `verify_p384_prehash_der` (`spB + 0..1208`) back into 302 words. -/
theorem verifyBody302_merge (spB : BitVec 32)
    (wPad0 : Nat → BitVec 32) (qX qY : Fe12) (vals : Nat → Fe12) (gqTag : BitVec 32)
    (gqX gqY accX accY accZ tmpX tmpY tmpZ rAffX rAffY xNorm rFe sFe : Fe12)
    (hWrap : spB.toNat + 1208 ≤ 2 ^ 32) :
    ∃ wBody : Nat → BitVec 32,
      (P384Region.word spB 1 wPad0).asSep ⋆
      (affSep (spB + 4#32) qX qY ⋆
      (fe12Arr (spB + 100#32) 10 vals ⋆
      ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag)).asSep ⋆
      (affSep (spB + 584#32) gqX gqY ⋆
      (jacSep (spB + 680#32) accX accY accZ ⋆
      (jacSep (spB + 824#32) tmpX tmpY tmpZ ⋆
      (affSep (spB + 968#32) rAffX rAffY ⋆
      (fe12Sep (spB + 1064#32) xNorm ⋆
      affSep (spB + 1112#32) rFe sFe)))))))) =
        (P384Region.word spB 302 wBody).asSep := by
  have hQ := affSep_eq_words24 (spB + 4#32) qX qY (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  obtain ⟨wArr, hArr⟩ := fe12Arr_eq_words (spB + 100#32) 10 vals
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  have hGQ := affSep_eq_words24 (spB + 584#32) gqX gqY
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  have hAcc := jacSep_eq_words36 (spB + 680#32) accX accY accZ
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  have hTmp := jacSep_eq_words36 (spB + 824#32) tmpX tmpY tmpZ
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  have hRAff := affSep_eq_words24 (spB + 968#32) rAffX rAffY
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  have hRS := affSep_eq_words24 (spB + 1112#32) rFe sFe
    (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  rw [hQ, hArr, hGQ, hAcc, hTmp, hRAff, hRS]
  unfold fe12Sep
  obtain ⟨m9, hm9⟩ := wordRegion_merge_ex (base := spB + 1064#32) (n1 := 12) (n2 := 24)
    (w1 := fe12Words xNorm) (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  rw [show (spB + 1064#32) + BitVec.ofNat 32 (4 * 12) = spB + 1112#32
    by rw [BitVec.add_assoc]; rfl] at hm9
  obtain ⟨m8, hm8⟩ := wordRegion_merge_ex (base := spB + 968#32) (n1 := 24) (n2 := 36)
    (w2 := m9) (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  rw [show (spB + 968#32) + BitVec.ofNat 32 (4 * 24) = spB + 1064#32
    by rw [BitVec.add_assoc]; rfl] at hm8
  obtain ⟨m7, hm7⟩ := wordRegion_merge_ex (base := spB + 824#32) (n1 := 36) (n2 := 60)
    (w2 := m8) (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  rw [show (spB + 824#32) + BitVec.ofNat 32 (4 * 36) = spB + 968#32
    by rw [BitVec.add_assoc]; rfl] at hm7
  obtain ⟨m6, hm6⟩ := wordRegion_merge_ex (base := spB + 680#32) (n1 := 36) (n2 := 96)
    (w2 := m7) (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  rw [show (spB + 680#32) + BitVec.ofNat 32 (4 * 36) = spB + 824#32
    by rw [BitVec.add_assoc]; rfl] at hm6
  obtain ⟨m5, hm5⟩ := wordRegion_merge_ex (base := spB + 584#32) (n1 := 24) (n2 := 132)
    (w2 := m6) (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  rw [show (spB + 584#32) + BitVec.ofNat 32 (4 * 24) = spB + 680#32
    by rw [BitVec.add_assoc]; rfl] at hm5
  obtain ⟨m4, hm4⟩ := wordRegion_merge_ex (base := spB + 580#32) (n1 := 1) (n2 := 156)
    (w1 := fun _ => gqTag) (w2 := m5) (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  rw [show (spB + 580#32) + BitVec.ofNat 32 (4 * 1) = spB + 584#32
    by rw [BitVec.add_assoc]; rfl] at hm4
  obtain ⟨m3, hm3⟩ := wordRegion_merge_ex (base := spB + 100#32) (n1 := 120) (n2 := 157)
    (w1 := wArr) (w2 := m4) (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  rw [show (spB + 100#32) + BitVec.ofNat 32 (4 * 120) = spB + 580#32
    by rw [BitVec.add_assoc]; rfl] at hm3
  obtain ⟨m2, hm2⟩ := wordRegion_merge_ex (base := spB + 4#32) (n1 := 24) (n2 := 277)
    (w2 := m3) (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  rw [show (spB + 4#32) + BitVec.ofNat 32 (4 * 24) = spB + 100#32
    by rw [BitVec.add_assoc]; rfl] at hm2
  obtain ⟨m1, hm1⟩ := wordRegion_merge_ex (base := spB) (n1 := 1) (n2 := 301)
    (w1 := wPad0) (w2 := m2) hWrap
  rw [show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl] at hm1
  exact ⟨m1, by rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]⟩

/-! ## 2. Epilogue (`0x6009_07a2..0x6009_07ce`) & Error Exit (`0x6009_07a0`) -/

private noncomputable abbrev trVerEpi1 : List (BitVec 32 × Nat × Operation) :=
  [ (0x600907a2#32, 4, .ADDI .a1 .sp (.int64 1152)),
    (0x600907a6#32, 4, .LW .ra ⟨.a1, .int64 92⟩),
    (0x600907aa#32, 2, .LW .s0 ⟨.a1, .int64 88⟩),
    (0x600907ac#32, 2, .LW .s1 ⟨.a1, .int64 84⟩),
    (0x600907ae#32, 4, .LW .s2 ⟨.a1, .int64 80⟩),
    (0x600907b2#32, 4, .LW .s3 ⟨.a1, .int64 76⟩) ]

private noncomputable abbrev trVerEpi2 : List (BitVec 32 × Nat × Operation) :=
  [ (0x600907b6#32, 4, .LW .s4 ⟨.a1, .int64 72⟩),
    (0x600907ba#32, 4, .LW .s5 ⟨.a1, .int64 68⟩),
    (0x600907be#32, 4, .LW .s6 ⟨.a1, .int64 64⟩),
    (0x600907c2#32, 4, .LW .s7 ⟨.a1, .int64 60⟩),
    (0x600907c6#32, 4, .LW .s8 ⟨.a1, .int64 56⟩),
    (0x600907ca#32, 4, .ADDI .sp .sp (.int64 1248)) ]

private theorem chk_verEpi1 : p384CheckTrace trVerEpi1 := by decide +kernel
private theorem chk_verEpi2 : p384CheckTrace trVerEpi2 := by decide +kernel

/-- Exact lifting of `verify_p384_prehash_der` epilogue (`0x6009_07a2..0x6009_07ce`).
Preserves return value `a0 = retV`, restores `ra, s0..s8`, and restores `stackSep sp 732`. -/
theorem verify_epilogue {st0 stE : MachineState 32}
    {ra sp retV : BitVec 32} {wsCal wBody wSv : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 2928 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s8)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s7)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s6)
    (hSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s5)
    (hSv4 : wSv 4 = (p384CalleeOfRf st0.data.regs).s4)
    (hSv5 : wSv 5 = (p384CalleeOfRf st0.data.regs).s3)
    (hSv6 : wSv 6 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv7 : wSv 7 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv8 : wSv 8 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv9 : wSv 9 = ra)
    (hPcE : stE.pc = p384Pc64 0x600907a2#32)
    (hA0E : stE.data.regs.get .a0 = retV)
    (hSpE : stE.data.regs.get .sp = sp - 1248#32)
    (hGpE : stE.data.regs.get .gp = (p384CalleeOfRf st0.data.regs).gp)
    (hTpE : stE.data.regs.get .tp = (p384CalleeOfRf st0.data.regs).tp)
    (hS9E : stE.data.regs.get .s9 = (p384CalleeOfRf st0.data.regs).s9)
    (hS10E : stE.data.regs.get .s10 = (p384CalleeOfRf st0.data.regs).s10)
    (hS11E : stE.data.regs.get .s11 = (p384CalleeOfRf st0.data.regs).s11)
    (hMemE : stE.data.dmem =⋆ stackSep (sp - 1248#32) 420 wsCal ⋆
      ((P384Region.word (sp - 1248#32) 302 wBody).asSep ⋆
      ((P384Region.word ((sp - 1248#32) + 1208#32) 10 wSv).asSep ⋆ frame))) :
    ∃ n stF wsSp', P384SafeSteps n stE stF ∧
      stF.pc = p384Pc64 ra ∧
      stF.data.regs.get .ra = ra ∧
      stF.data.regs.get .a0 = retV ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 732 wsSp' ⋆ frame := by
  let spB : BitVec 32 := sp - 1248#32
  have hSpB : spB + 1248#32 = sp := BitVec.sub_add_cancel sp 1248#32
  have hSpBToNat : spB.toNat = sp.toNat - 1248 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 1248 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hSvAl : (spB + 1208#32).toNat % 4 = 0 := bv32_add_align4 hSpBAl (by decide) (by omega)
  have hSvWrap : (spB + 1208#32).toNat + 40 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hSvSub1208 : (spB + 1208#32) + (-1208#32 : BitVec 32) = spB := by
    rw [BitVec.add_assoc]
    simp
  have hSvSub56 : (spB + 1208#32) + (-56#32 : BitVec 32) = spB + 1152#32 := by
    rw [BitVec.add_assoc]
    rfl
  let frEpi : Mem 32 → Prop :=
    stackSep spB 420 wsCal ⋆ ((P384Region.word spB 302 wBody).asSep ⋆ frame)
  -- Trace 1: `a1 = sp + 1152; lw ra, s0..s3`
  let m1 : P384Mem := { P384Mem.empty with r0 := .word (spB + 1208#32) 10 wSv }
  let cr1 := (CryptoRegsV2.ofRegFile stE.data.regs).set .sp (.ptr 0 (spB + 1208#32) (-1208#32))
  have hM1 : (⟨0x600907a2#32, cr1, m1⟩ : P384SymState).Matches frEpi stE :=
    ⟨hPcE, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m1 stE.data.regs)
      .sp (.ptr 0 (spB + 1208#32) (-1208#32)) rfl (by rw [hSpE]; exact hSvSub1208.symm),
      p384Mem1_matches ⟨hSvAl, hSvWrap⟩ (by dsimp only [frEpi, spB]; fperm)⟩
  let c1Raw : P384Callee :=
    { p384CalleeOfRf stE.data.regs with
      sp := (spB + 1208#32) + (-1208#32),
      s0 := wSv 8, s1 := wSv 7, s2 := wSv 6, s3 := wSv 5 }
  obtain ⟨r1, wSv1, st1, hP1, hPc1, hAg1, hMem1, hOut1⟩ :=
    p384Trace_mem1_checkpoint chk_verEpi1 hM1
      (fun regs w => (w, (regs.get .ra).eval, (regs.get .a0).eval, (regs.get .a1).eval,
        p384CalleeOfSym regs))
      (wSv, wSv 9, stE.data.regs.X10, (spB + 1208#32) + (-56#32), c1Raw) rfl
  have hW1 : wSv1 = wSv := congrArg Prod.fst hOut1
  have hRa1 : st1.data.regs.get .ra = ra :=
    ((hAg1 .ra).1.trans (congrArg (fun q => q.2.1) hOut1)).trans hSv9
  have hA0_1 : st1.data.regs.get .a0 = retV :=
    ((hAg1 .a0).1.trans (congrArg (fun q => q.2.2.1) hOut1)).trans hA0E
  have hA1_1 : st1.data.regs.get .a1 = spB + 1152#32 :=
    ((hAg1 .a1).1.trans (congrArg (fun q => q.2.2.2.1) hOut1)).trans hSvSub56
  have hCal1 : p384CalleeOfRf st1.data.regs =
      { p384CalleeOfRf stE.data.regs with
        sp := spB, s0 := wSv 8, s1 := wSv 7, s2 := wSv 6, s3 := wSv 5 } := by
    have hEq : p384CalleeOfSym r1 = c1Raw := congrArg (fun q => q.2.2.2.2) hOut1
    rw [p384CalleeOfRf_eq_of_agree hAg1, hEq]
    dsimp only [c1Raw]
    rw [hSvSub1208]
  -- Trace 2: `lw s4..s8; addi sp, sp, 1248`
  let m2 : P384Mem := { P384Mem.empty with r0 := .word (spB + 1208#32) 10 wSv }
  let cr2 := (CryptoRegsV2.ofRegFile st1.data.regs).set .a1 (.ptr 0 (spB + 1208#32) (-56#32))
  have hM2 : (⟨0x600907b6#32, cr2, m2⟩ : P384SymState).Matches frEpi st1 :=
    ⟨hPc1, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m2 st1.data.regs)
      .a1 (.ptr 0 (spB + 1208#32) (-56#32)) rfl (by rw [hA1_1]; exact hSvSub56.symm),
      p384Mem1_matches ⟨hSvAl, hSvWrap⟩ (by rw [hW1] at hMem1; exact hMem1)⟩
  let c2Raw : P384Callee :=
    { p384CalleeOfRf st1.data.regs with
      sp := st1.data.regs.X2 + 1248#32,
      s4 := wSv 4, s5 := wSv 3, s6 := wSv 2, s7 := wSv 1, s8 := wSv 0 }
  obtain ⟨r2, wSv2, st2, hP2, hPc2, hAg2, hMem2, hOut2⟩ :=
    p384Trace_mem1_checkpoint chk_verEpi2 hM2
      (fun regs _ => ((regs.get .ra).eval, (regs.get .a0).eval, p384CalleeOfSym regs))
      (st1.data.regs.X1, st1.data.regs.X10, c2Raw) rfl
  have hRa2 : st2.data.regs.get .ra = ra :=
    ((hAg2 .ra).1.trans (congrArg Prod.fst hOut2)).trans hRa1
  have hA0_2 : st2.data.regs.get .a0 = retV :=
    ((hAg2 .a0).1.trans (congrArg (fun q => q.2.1) hOut2)).trans hA0_1
  have hCal2 : p384CalleeOfRf st2.data.regs = p384CalleeOfRf st0.data.regs := by
    have hEq : p384CalleeOfSym r2 = c2Raw := congrArg (fun q => q.2.2) hOut2
    rw [p384CalleeOfRf_eq_of_agree hAg2, hEq]
    dsimp only [c2Raw]
    have hSp1 : st1.data.regs.X2 = spB := congrArg P384Callee.sp hCal1
    rw [hCal1, hSp1, hSpB, hSv0, hSv1, hSv2, hSv3, hSv4, hSv5, hSv6, hSv7, hSv8]
    unfold p384CalleeOfRf
    dsimp only [p384CalleeOfRf] at hGpE hTpE hS9E hS10E hS11E ⊢
    rw [hSp, hGpE, hTpE, hS9E, hS10E, hS11E]
  have hRet := p384Step_ret_at 0x600907ce#32 2 hPc2 hRa2 hRaAl
  obtain ⟨w312, hM312⟩ := wordRegion_merge_ex (base := spB) (n1 := 302) (n2 := 10)
    (w1 := wBody) (w2 := wSv2) (by omega)
  rw [show BitVec.ofNat 32 (4 * 302) = 1208#32 from rfl] at hM312
  obtain ⟨wsSp', hMerged⟩ := stackSep_merge_exists (sp := sp) (nCal := 420) (nFrame := 312)
    (by omega) (dmem := st2.data.dmem) (frame := frame)
    (by
      rw [show BitVec.ofNat 32 (4 * 312) = 1248#32 from rfl]
      dsimp only [spB] at hM312 frEpi hMem2 ⊢
      rw [← hM312]
      fperm)
  rw [show (420 + 312 : Nat) = 732 from rfl] at hMerged
  exact ⟨_, ⟨st2.data, p384Pc64 ra⟩, wsSp', (hP1.trans hP2).trans hRet,
    rfl, hRa2, hA0_2, p384AbiPreserved_of_calleeEq hCal2, hMerged⟩

/-- Shared `Err` exit at `0x6009_07a0`: loads `a0 = 1#32` and runs `verify_epilogue`. -/
theorem verify_err_7a0 {st0 stE : MachineState 32}
    {ra sp : BitVec 32} {wsCal wBody wSv : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 2928 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s8)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s7)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s6)
    (hSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s5)
    (hSv4 : wSv 4 = (p384CalleeOfRf st0.data.regs).s4)
    (hSv5 : wSv 5 = (p384CalleeOfRf st0.data.regs).s3)
    (hSv6 : wSv 6 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv7 : wSv 7 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv8 : wSv 8 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv9 : wSv 9 = ra)
    (hPcE : stE.pc = p384Pc64 0x600907a0#32)
    (hSpE : stE.data.regs.get .sp = sp - 1248#32)
    (hGpE : stE.data.regs.get .gp = (p384CalleeOfRf st0.data.regs).gp)
    (hTpE : stE.data.regs.get .tp = (p384CalleeOfRf st0.data.regs).tp)
    (hS9E : stE.data.regs.get .s9 = (p384CalleeOfRf st0.data.regs).s9)
    (hS10E : stE.data.regs.get .s10 = (p384CalleeOfRf st0.data.regs).s10)
    (hS11E : stE.data.regs.get .s11 = (p384CalleeOfRf st0.data.regs).s11)
    (hMemE : stE.data.dmem =⋆ stackSep (sp - 1248#32) 420 wsCal ⋆
      ((P384Region.word (sp - 1248#32) 302 wBody).asSep ⋆
      ((P384Region.word ((sp - 1248#32) + 1208#32) 10 wSv).asSep ⋆ frame))) :
    ∃ n stF wsSp', P384SafeSteps n stE stF ∧
      stF.pc = p384Pc64 ra ∧
      stF.data.regs.get .ra = ra ∧
      stF.data.regs.get .a0 = 1#32 ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 732 wsSp' ⋆ frame := by
  obtain ⟨r1, st1, hP1, hPc1, hR1, hOut1, hDm1⟩ :=
    p384Trace_pure_checkpoint (tr := [(0x600907a0#32, 2, .ADDI .a0 .x0 (.int64 1))])
      (by decide +kernel) hPcE (fun r => ((r.get .a0).eval, p384CalleeOfSym r))
      (0#32 + 1#32, p384CalleeOfRf stE.data.regs) rfl
  have hCal1 : p384CalleeOfRf st1.data.regs = p384CalleeOfRf stE.data.regs := by
    have hEq := congrArg Prod.snd hOut1
    unfold p384CalleeOfRf
    rw [hR1 .sp, hR1 .gp, hR1 .tp, hR1 .s0, hR1 .s1, hR1 .s2, hR1 .s3, hR1 .s4, hR1 .s5,
        hR1 .s6, hR1 .s7, hR1 .s8, hR1 .s9, hR1 .s10, hR1 .s11]
    exact hEq
  obtain ⟨nE, stF, wsSp', hE, hPcF, hRaF, hA0F, hAbiF, hMemF⟩ :=
    verify_epilogue (retV := 1#32) hSp hSpAl hSpGe hRaAl
      hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hSv7 hSv8 hSv9
      hPc1 (by simpa using (hR1 .a0).trans (congrArg Prod.fst hOut1))
      ((congrArg P384Callee.sp hCal1).trans hSpE)
      ((congrArg P384Callee.gp hCal1).trans hGpE)
      ((congrArg P384Callee.tp hCal1).trans hTpE)
      ((congrArg P384Callee.s9 hCal1).trans hS9E)
      ((congrArg P384Callee.s10 hCal1).trans hS10E)
      ((congrArg P384Callee.s11 hCal1).trans hS11E)
      (by rw [hDm1]; exact hMemE)
  exact ⟨_, stF, wsSp', hP1.trans hE, hPcF, hRaF, hA0F, hAbiF, hMemF⟩

/-! ## 3. Shamir Dual-Scalar Loop (`0x6009_06ba..0x6009_0742`) -/

/-- Shared `pt_add(tmp, acc, pAff)` + `memcpy(acc, tmp, 144)` tail (`0x6009_0722..0x6009_073a`). -/
private theorem shamir_add_copy {st0 : MachineState 32} {spB pAff : BitVec 32}
    {accX accY accZ tmpX tmpY tmpZ aX aY : Fe12} {wsCal : Nat → BitVec 32}
    {frame : Mem 32 → Prop}
    (hSpBAl : spB.toNat % 4 = 0) (hSpBGe : 1680 ≤ spB.toNat) (hSpBWrap : spB.toNat + 1248 ≤ 2 ^ 32)
    (hAffAl : pAff.toNat % 4 = 0) (hAffWrap : pAff.toNat + 96 ≤ 2 ^ 32)
    (hAccXLt : fe12Val accX < p384) (hAccYLt : fe12Val accY < p384) (hAccZLt : fe12Val accZ < p384)
    (hAXLt : fe12Val aX < p384) (hAYLt : fe12Val aY < p384)
    (hPc : st0.pc = p384Pc64 0x60090722#32)
    (hSp : st0.data.regs.get .sp = spB)
    (hA0 : st0.data.regs.get .a0 = spB + 824#32)
    (hA1 : st0.data.regs.get .a1 = spB + 680#32)
    (hA2 : st0.data.regs.get .a2 = pAff)
    (hMem : st0.data.dmem =⋆ stackSep spB 420 wsCal ⋆
      (jacSep (spB + 680#32) accX accY accZ ⋆
      (jacSep (spB + 824#32) tmpX tmpY tmpZ ⋆
      (affSep pAff aX aY ⋆ (P384RodataSep ⋆ frame))))) :
    ∃ n st1 wsCal', P384SafeSteps n st0 st1 ∧
      st1.pc = p384Pc64 0x6009073a#32 ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      let res := ptAddMixedMont ⟨fe12Val accX, fe12Val accY, fe12Val accZ⟩ (fe12Val aX, fe12Val aY)
      st1.data.dmem =⋆ stackSep spB 420 wsCal' ⋆
        (jacSep (spB + 680#32) (fe12OfNat res.X) (fe12OfNat res.Y) (fe12OfNat res.Z) ⋆
        (jacSep (spB + 824#32) (fe12OfNat res.X) (fe12OfNat res.Y) (fe12OfNat res.Z) ⋆
        (affSep pAff aX aY ⋆ (P384RodataSep ⋆ frame)))) := by
  obtain ⟨stC1, hC1, hPc1, hRa1, hR1, hDm1⟩ :=
    p384Step_call_at 0x60090722#32 PC_PT_ADD 0 442 hPc
  have hAbiC1 : P384AbiPreserved st0.data.regs stC1.data.regs := p384AbiPreserved_of_ne_ra hR1
  obtain ⟨nAdd, st1, wsCal', hAdd, hPc2, _, hAbi1, hMem1⟩ :=
    pt_add_spec (wsSp := wsCal) (oldX := tmpX) (oldY := tmpY) (oldZ := tmpZ)
      (x := accX) (y := accY) (z := accZ) (qx := aX) (qy := aY) (frame := frame)
      hPc1 hRa1 (by decide) ((hAbiC1 .sp rfl).trans hSp) hSpBAl hSpBGe
      ((hR1 .a0 (by decide)).trans hA0)
      ((hR1 .a1 (by decide)).trans hA1)
      ((hR1 .a2 (by decide)).trans hA2)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      hAffAl hAffWrap hAccXLt hAccYLt hAccZLt hAXLt hAYLt
      (by rw [hDm1]; fperm)
  have hSp1 : st1.data.regs.X2 = spB := (hAbi1 .sp rfl).trans ((hAbiC1 .sp rfl).trans hSp)
  obtain ⟨stC2, hC2, hPc2c, hRa2c, hA0_2, hA1_2, hA2_2, hAbiC2, hDm2c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x6009072a#32, 2, .ADDI .a0 .sp (.int64 680)),
        (0x6009072c#32, 2, .ADDI .a1 .sp (.int64 824)),
        (0x6009072e#32, 4, .ADDI .a2 .x0 (.int64 144)) ])
      (by decide +kernel) hPc2 (pcCall := 0x60090732#32) (target := PC_MEMCPY)
      (hi := 1) (lo := -1744)
      (vA0 := st1.data.regs.X2 + 680#32) (vA1 := st1.data.regs.X2 + 824#32)
      (vA2 := 0#32 + 144#32) rfl
  obtain ⟨nCp, st2, hCp, hPc3, _, _, hAbi2, hMem2⟩ :=
    memcpy_jac_spec
      (frame := stackSep spB 420 wsCal' ⋆ (affSep pAff aX aY ⋆ (P384RodataSep ⋆ frame)))
      hPc2c hRa2c (by decide)
      (by simpa [hSp1] using hA0_2) (by simpa [hSp1] using hA1_2) (by simpa using hA2_2)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by rw [hDm2c]; fperm)
  exact ⟨_, st2, wsCal', ((hC1.trans hAdd).trans (hC2.trans hCp)), hPc3,
    (hAbiC1.trans hAbi1).trans (hAbiC2.trans hAbi2), by dsimp only; fperm⟩

/-- One bit iteration of Shamir's loop (`0x6009_06d6` -> `0x6009_073a` -> loop latch). -/
private theorem shamir_bit_step {st0 : MachineState 32} {spB : BitVec 32}
    {cBase : P384Callee} {u1Fe u2Fe qX qY gX gY gqX gqY : Fe12} {gqOpt : Option (Nat × Nat)}
    {accPt : JacPt} {tmpX tmpY tmpZ : Fe12} {wsCal : Nat → BitVec 32}
    {w b : Nat} {frame : Mem 32 → Prop}
    (hSpBAl : spB.toNat % 4 = 0) (hSpBGe : 1680 ≤ spB.toNat) (hSpBWrap : spB.toNat + 1248 ≤ 2 ^ 32)
    (hw : w < 12) (hb : b < 32)
    (hQ : fe12Val qX < p384 ∧ fe12Val qY < p384)
    (hG : fe12Val gX < p384 ∧ fe12Val gY < p384)
    (hGQ : match gqOpt with
      | none => True
      | some p => fe12Val gqX = p.1 ∧ fe12Val gqY = p.2 ∧ p.1 < p384 ∧ p.2 < p384)
    (hAccCan : accPt.canonical)
    (hPc : st0.pc = p384Pc64 0x600906d6#32)
    (hCal : p384CalleeOfRf st0.data.regs =
      { cBase with
        sp := spB, s0 := fe12Words u2Fe w, s1 := BitVec.ofNat 32 b,
        s2 := spB + 584#32, s3 := spB + 244#32, s4 := spB + 292#32,
        s5 := BitVec.ofNat 32 w,
        s6 := gqTagOf gqOpt,
        s7 := -1#32, s8 := fe12Words u1Fe w })
    (hMem : st0.data.dmem =⋆ stackSep spB 420 wsCal ⋆
      (affSep (spB + 4#32) qX qY ⋆
      (affSep (spB + 340#32) gX gY ⋆
      (affSep (spB + 584#32) gqX gqY ⋆
      (jacSep (spB + 680#32) (fe12OfNat accPt.X) (fe12OfNat accPt.Y) (fe12OfNat accPt.Z) ⋆
      (jacSep (spB + 824#32) tmpX tmpY tmpZ ⋆ (P384RodataSep ⋆ frame))))))) :
    let acc' := shamirStepPt (fe12Val gX, fe12Val gY) (fe12Val qX, fe12Val qY) gqOpt
      ((fe12Val u1Fe / 2 ^ (32 * w + b)) % 2) ((fe12Val u2Fe / 2 ^ (32 * w + b)) % 2) accPt
    ∃ n st1 wsCal' tmpX' tmpY' tmpZ', P384SafeSteps n st0 st1 ∧
      st1.pc = p384Pc64 (if b = 0 then 0x600906ba#32 else 0x600906d6#32) ∧
      p384CalleeOfRf st1.data.regs =
        { cBase with
          sp := spB, s0 := fe12Words u2Fe w,
          s1 := if b = 0 then -1#32 else BitVec.ofNat 32 (b - 1),
          s2 := spB + 584#32, s3 := spB + 244#32, s4 := spB + 292#32,
          s5 := BitVec.ofNat 32 w,
          s6 := gqTagOf gqOpt,
          s7 := -1#32, s8 := fe12Words u1Fe w } ∧
      st1.data.dmem =⋆ stackSep spB 420 wsCal' ⋆
        (affSep (spB + 4#32) qX qY ⋆
        (affSep (spB + 340#32) gX gY ⋆
        (affSep (spB + 584#32) gqX gqY ⋆
        (jacSep (spB + 680#32) (fe12OfNat acc'.X) (fe12OfNat acc'.Y) (fe12OfNat acc'.Z) ⋆
        (jacSep (spB + 824#32) tmpX' tmpY' tmpZ' ⋆ (P384RodataSep ⋆ frame)))))) := by
  have hSp0 : st0.data.regs.X2 = spB := congrArg P384Callee.sp hCal
  -- Step 1: `pt_double(spB + 824, spB + 680)`
  obtain ⟨st0c, hC1, hPc0c, hRa0c, hA0_1, hA1_1, hAbi0c, hDm0c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x600906d6#32, 2, .ADDI .a0 .sp (.int64 824)),
        (0x600906d8#32, 2, .ADDI .a1 .sp (.int64 680)) ])
      (by decide +kernel) hPc (pcCall := 0x600906da#32) (target := PC_PT_DOUBLE)
      (hi := 0) (lo := 1938)
      (vA0 := st0.data.regs.X2 + 824#32) (vA1 := st0.data.regs.X2 + 680#32) rfl
  have hStk1 := stackSep_borrow spB 152 268 wsCal (by omega)
  have hAXVal : fe12Val (fe12OfNat accPt.X) = accPt.X :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hAccCan.1 p384_lt_R384)
  have hAYVal : fe12Val (fe12OfNat accPt.Y) = accPt.Y :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hAccCan.2.1 p384_lt_R384)
  have hAZVal : fe12Val (fe12OfNat accPt.Z) = accPt.Z :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hAccCan.2.2 p384_lt_R384)
  obtain ⟨nD, st1, ws1a, hD, hPc1, _, hAbi1, hMem1⟩ :=
    pt_double_spec (wsSp := fun i => wsCal (152 + i))
      (oldX := tmpX) (oldY := tmpY) (oldZ := tmpZ)
      (x := fe12OfNat accPt.X) (y := fe12OfNat accPt.Y) (z := fe12OfNat accPt.Z)
      (frame := stackSep (spB - BitVec.ofNat 32 (4 * 268)) 152 wsCal ⋆
        (affSep (spB + 4#32) qX qY ⋆ (affSep (spB + 340#32) gX gY ⋆
        (affSep (spB + 584#32) gqX gqY ⋆ frame))))
      hPc0c hRa0c (by decide) ((hAbi0c .sp rfl).trans hSp0) hSpBAl (by omega)
      (by simpa [hSp0] using hA0_1) (by simpa [hSp0] using hA1_1)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by rw [hAXVal]; exact hAccCan.1) (by rw [hAYVal]; exact hAccCan.2.1)
      (by rw [hAZVal]; exact hAccCan.2.2)
      (by
        rw [hDm0c]
        rw [show (420 : Nat) = 152 + 268 from rfl, hStk1] at hMem
        fperm)
  rw [hAXVal, hAYVal, hAZVal] at hMem1
  let d := ptDoubleMont accPt
  have hDCan : d.canonical := ptDoubleMont_canonical accPt
  obtain ⟨ws1, hMem1'⟩ := stackSep_return (spB := spB) (nDrop := 152) (nUse := 268) (by omega)
    (dmem := st1.data.dmem)
    (frame := affSep (spB + 4#32) qX qY ⋆ (affSep (spB + 340#32) gX gY ⋆
      (affSep (spB + 584#32) gqX gqY ⋆
      (jacSep (spB + 680#32) (fe12OfNat accPt.X) (fe12OfNat accPt.Y) (fe12OfNat accPt.Z) ⋆
      (jacSep (spB + 824#32) (fe12OfNat d.X) (fe12OfNat d.Y) (fe12OfNat d.Z) ⋆
      (P384RodataSep ⋆ frame))))))
    (by fperm)
  rw [show (152 + 268 : Nat) = 420 from rfl] at hMem1'
  have hCal1 : p384CalleeOfRf st1.data.regs = p384CalleeOfRf st0.data.regs :=
    p384CalleeOfRf_eq_of_abi (hAbi0c.trans hAbi1)
  have hSp1 : st1.data.regs.X2 = spB := (congrArg P384Callee.sp hCal1).trans hSp0
  -- Step 2: `memcpy(spB + 680, spB + 824, 144)`
  obtain ⟨st1c, hC2, hPc1c, hRa1c, hA0_2, hA1_2, hA2_2, hAbi1c, hDm1c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x600906e2#32, 2, .ADDI .a0 .sp (.int64 680)),
        (0x600906e4#32, 2, .ADDI .a1 .sp (.int64 824)),
        (0x600906e6#32, 4, .ADDI .a2 .x0 (.int64 144)) ])
      (by decide +kernel) hPc1 (pcCall := 0x600906ea#32) (target := PC_MEMCPY)
      (hi := 1) (lo := -1672)
      (vA0 := st1.data.regs.X2 + 680#32) (vA1 := st1.data.regs.X2 + 824#32)
      (vA2 := 0#32 + 144#32) rfl
  obtain ⟨nCp, st2, hCp, hPc2, _, _, hAbi2, hMem2⟩ :=
    memcpy_jac_spec
      (frame := stackSep spB 420 ws1 ⋆ (affSep (spB + 4#32) qX qY ⋆
        (affSep (spB + 340#32) gX gY ⋆ (affSep (spB + 584#32) gqX gqY ⋆
        (P384RodataSep ⋆ frame)))))
      hPc1c hRa1c (by decide)
      (by simpa [hSp1] using hA0_2) (by simpa [hSp1] using hA1_2) (by simpa using hA2_2)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by rw [hDm1c]; fperm)
  have hCal2 : p384CalleeOfRf st2.data.regs = p384CalleeOfRf st0.data.regs :=
    (p384CalleeOfRf_eq_of_abi (hAbi1c.trans hAbi2)).trans hCal1
  -- Step 3: extract `b1 = (s8 >>> s1) & 1`, `b2 = (s0 >>> s1) & 1`
  obtain ⟨r3, st3, hP3, hPc3, hR3, hOut3, hDm3⟩ :=
    p384Trace_pure_checkpoint (tr :=
      [ (0x600906f2#32, 4, .SRL .a0 .s8 .s1),
        (0x600906f6#32, 4, .SRL .a1 .s0 .s1),
        (0x600906fa#32, 4, .ANDI .a2 .a0 (.int64 1)),
        (0x600906fe#32, 4, .ANDI .a0 .a1 (.int64 1)) ])
      (by decide +kernel) hPc2
      (fun r => ((r.get .a2).eval, (r.get .a0).eval, p384CalleeOfSym r))
      ((st2.data.regs.X24.ushiftRight (st2.data.regs.X9.toNat % 32)) &&& 1#32,
        (st2.data.regs.X8.ushiftRight (st2.data.regs.X9.toNat % 32)) &&& 1#32,
        p384CalleeOfRf st2.data.regs) rfl
  have hCal3 : p384CalleeOfRf st3.data.regs = p384CalleeOfRf st0.data.regs := by
    rw [← hCal2]
    have hEq := congrArg (fun q => q.2.2) hOut3
    unfold p384CalleeOfRf
    rw [hR3 .sp, hR3 .gp, hR3 .tp, hR3 .s0, hR3 .s1, hR3 .s2, hR3 .s3, hR3 .s4, hR3 .s5,
        hR3 .s6, hR3 .s7, hR3 .s8, hR3 .s9, hR3 .s10, hR3 .s11]
    exact hEq
  have hS8_2 : st2.data.regs.X24 = fe12Words u1Fe w := congrArg P384Callee.s8 (hCal2.trans hCal)
  have hS0_2 : st2.data.regs.X8 = fe12Words u2Fe w := congrArg P384Callee.s0 (hCal2.trans hCal)
  have hS1_2 : st2.data.regs.X9 = BitVec.ofNat 32 b := congrArg P384Callee.s1 (hCal2.trans hCal)
  have hA2_3 : st3.data.regs.get .a2 =
      ((fe12Words u1Fe w).ushiftRight ((BitVec.ofNat 32 b).toNat % 32)) &&& 1#32 := by
    have h := (hR3 .a2).trans (congrArg Prod.fst hOut3)
    simpa [hS8_2, hS1_2] using h
  have hA0_3 : st3.data.regs.get .a0 =
      ((fe12Words u2Fe w).ushiftRight ((BitVec.ofNat 32 b).toNat % 32)) &&& 1#32 := by
    have h := (hR3 .a0).trans (congrArg (fun q => q.2.1) hOut3)
    simpa [hS0_2, hS1_2] using h
  have hB1Eq : (fe12Val u1Fe / 2 ^ (32 * w + b)) % 2 = ((fe12Words u1Fe w).toNat / 2 ^ b) % 2 :=
    fe12Val_bit_eq u1Fe hw hb
  have hB2Eq : (fe12Val u2Fe / 2 ^ (32 * w + b)) % 2 = ((fe12Words u2Fe w).toNat / 2 ^ b) % 2 :=
    fe12Val_bit_eq u2Fe hw hb
  -- Helper for latch at `0x6009_073a`
  have hLatch : ∀ (stL : MachineState 32) (wsL : Nat → BitVec 32) (accF : JacPt)
      (tX tY tZ : Fe12),
      stL.pc = p384Pc64 0x6009073a#32 →
      p384CalleeOfRf stL.data.regs = p384CalleeOfRf st0.data.regs →
      (stL.data.dmem =⋆ stackSep spB 420 wsL ⋆
        (affSep (spB + 4#32) qX qY ⋆ (affSep (spB + 340#32) gX gY ⋆
        (affSep (spB + 584#32) gqX gqY ⋆
        (jacSep (spB + 680#32) (fe12OfNat accF.X) (fe12OfNat accF.Y) (fe12OfNat accF.Z) ⋆
        (jacSep (spB + 824#32) tX tY tZ ⋆ (P384RodataSep ⋆ frame))))))) →
      ∃ n stF, P384SafeSteps n stL stF ∧
        stF.pc = p384Pc64 (if b = 0 then 0x600906ba#32 else 0x600906d6#32) ∧
        p384CalleeOfRf stF.data.regs =
          { cBase with
            sp := spB, s0 := fe12Words u2Fe w,
            s1 := if b = 0 then -1#32 else BitVec.ofNat 32 (b - 1),
            s2 := spB + 584#32, s3 := spB + 244#32, s4 := spB + 292#32,
            s5 := BitVec.ofNat 32 w,
            s6 := gqTagOf gqOpt,
            s7 := -1#32, s8 := fe12Words u1Fe w } ∧
        stF.data.dmem = stL.data.dmem := by
    intro stL wsL accF tX tY tZ hPcL hCalL _
    let cLRaw : P384Callee :=
      { p384CalleeOfRf stL.data.regs with
        s1 := stL.data.regs.X9 + (-1 : Int64).toBitVec.setWidth 32 }
    obtain ⟨rL, stL1, hPL, hPcL1, hRL, hOutL, hDmL⟩ :=
      p384Trace_pure_checkpoint (tr := [(0x6009073a#32, 2, .ADDI .s1 .s1 (.int64 (-1)))])
        (by decide +kernel) hPcL (fun r => p384CalleeOfSym r) cLRaw rfl
    have hS1L : stL.data.regs.X9 = BitVec.ofNat 32 b := congrArg P384Callee.s1 (hCalL.trans hCal)
    have hNewS1 : BitVec.ofNat 32 b + (-1 : Int64).toBitVec.setWidth 32 =
        if b = 0 then -1#32 else BitVec.ofNat 32 (b - 1) := by
      by_cases hb0 : b = 0
      · subst hb0
        decide
      · simp only [hb0, ↓reduceIte]
        rw [show (-1 : Int64).toBitVec.setWidth 32 = -1#32 by decide]
        have hSub : b = (b - 1) + 1 := by omega
        rw [hSub, bv32_ofNat_sub_one (by omega)]
        rfl
    have hCalL1 : p384CalleeOfRf stL1.data.regs =
        { cBase with
          sp := spB, s0 := fe12Words u2Fe w,
          s1 := if b = 0 then -1#32 else BitVec.ofNat 32 (b - 1),
          s2 := spB + 584#32, s3 := spB + 244#32, s4 := spB + 292#32,
          s5 := BitVec.ofNat 32 w,
          s6 := gqTagOf gqOpt,
          s7 := -1#32, s8 := fe12Words u1Fe w } := by
      unfold p384CalleeOfRf
      rw [hRL .sp, hRL .gp, hRL .tp, hRL .s0, hRL .s1, hRL .s2, hRL .s3, hRL .s4, hRL .s5,
          hRL .s6, hRL .s7, hRL .s8, hRL .s9, hRL .s10, hRL .s11]
      change p384CalleeOfSym rL = _
      rw [hOutL]
      dsimp only [cLRaw]
      rw [hCalL, hCal, hS1L, hNewS1]
    have hBrL := p384Step_beq_at 0x6009073c#32 4 .s1 .s7 (-130) hPcL1
    have hS1L1 : stL1.data.regs.get .s1 = if b = 0 then -1#32 else BitVec.ofNat 32 (b - 1) :=
      congrArg P384Callee.s1 hCalL1
    have hS7L1 : stL1.data.regs.get .s7 = -1#32 := congrArg P384Callee.s7 hCalL1
    rw [hS1L1, hS7L1] at hBrL
    by_cases hb0 : b = 0
    · simp only [hb0, ↓reduceIte, beq_self_eq_true] at hBrL ⊢
      rw [show 0x6009073c#32 + (-130 : Int64).toBitVec.setWidth 32 =
        0x600906ba#32 by decide] at hBrL
      exact ⟨_, ⟨stL1.data, p384Pc64 0x600906ba#32⟩, hPL.trans hBrL, rfl,
        by simpa [hb0] using hCalL1, hDmL⟩
    · have hNeM1 : (BitVec.ofNat 32 (b - 1) == -1#32) = false := by
        rw [beq_eq_false_iff_ne]
        intro hEq
        have hN := congrArg BitVec.toNat hEq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hN
        change b - 1 = 4294967295 at hN
        omega
      simp only [hb0, ↓reduceIte, hNeM1, Bool.false_eq_true] at hBrL ⊢
      rw [show 0x6009073c#32 + BitVec.ofNat 32 4 = 0x60090740#32 by decide] at hBrL
      obtain ⟨stL2, hJmp, hPcL2, hRL2, hDmL2⟩ :=
        p384Step_j_at 0x60090740#32 0x600906d6#32 2 (-106)
          (show (⟨stL1.data, p384Pc64 0x60090740#32⟩ : MachineState 32).pc =
            p384Pc64 0x60090740#32 from rfl)
      exact ⟨_, stL2, (hPL.trans hBrL).trans hJmp, hPcL2,
        by rw [hRL2]; simpa [hb0] using hCalL1, hDmL2.trans hDmL⟩
  have hDXVal : fe12Val (fe12OfNat d.X) = d.X :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hDCan.1 p384_lt_R384)
  have hDYVal : fe12Val (fe12OfNat d.Y) = d.Y :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hDCan.2.1 p384_lt_R384)
  have hDZVal : fe12Val (fe12OfNat d.Z) = d.Z :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hDCan.2.2 p384_lt_R384)
  -- Dispatch on `(b1, b2)`
  have hBr1 := p384Step_beq_at 0x60090702#32 2 .a2 .x0 16 hPc3
  have hX0_3 : st3.data.regs.get .x0 = 0#32 := rfl
  rw [hA2_3, hX0_3, bv32_srl_and1_eq_zero _ hb, ← hB1Eq] at hBr1
  dsimp only [shamirStepPt]
  by_cases hb1 : (fe12Val u1Fe / 2 ^ (32 * w + b)) % 2 = 0
  · -- `b1 = 0`: branch to `0x6009_0712`
    simp only [hb1, beq_self_eq_true, ↓reduceIte] at hBr1
    rw [show 0x60090702#32 + (16 : Int64).toBitVec.setWidth 32 = 0x60090712#32 by decide] at hBr1
    have hBr2 := p384Step_beq_at 0x60090712#32 2 .a0 .x0 40
      (show (⟨st3.data, p384Pc64 0x60090712#32⟩ : MachineState 32).pc =
        p384Pc64 0x60090712#32 from rfl)
    rw [hA0_3, hX0_3, bv32_srl_and1_eq_zero _ hb, ← hB2Eq] at hBr2
    by_cases hb2 : (fe12Val u2Fe / 2 ^ (32 * w + b)) % 2 = 0
    · -- `(b1, b2) = (0, 0)`: jump to `0x6009_073a`
      simp only [hb1, hb2, beq_self_eq_true, show (0 : Nat) ≠ 1 by decide, false_and, and_false,
        ↓reduceIte] at hBr2 ⊢
      rw [show 0x60090712#32 + (40 : Int64).toBitVec.setWidth 32 = 0x6009073a#32 by decide] at hBr2
      obtain ⟨nL, stF, hL, hPcF, hCalF, hDmF⟩ :=
        hLatch ⟨st3.data, p384Pc64 0x6009073a#32⟩ ws1 d (fe12OfNat d.X) (fe12OfNat d.Y)
          (fe12OfNat d.Z) rfl hCal3 (by rw [hDm3]; fperm)
      exact ⟨_, stF, ws1, _, _, _,
        (((((hC1.trans hD).trans (hC2.trans hCp)).trans hP3).trans hBr1).trans hBr2).trans hL,
        hPcF, hCalF, by rw [hDmF, hDm3]; fperm⟩
    · -- `(b1, b2) = (0, 1)`: add `Q` (`spB + 4`)
      have hb2_1 : (fe12Val u2Fe / 2 ^ (32 * w + b)) % 2 = 1 := by omega
      simp only [hb1, hb2_1, show (1 == 0) = false by decide, Bool.false_eq_true,
        show (0 : Nat) ≠ 1 by decide, false_and, and_true, ↓reduceIte] at hBr2 ⊢
      rw [show 0x60090712#32 + BitVec.ofNat 32 2 = 0x60090714#32 by decide] at hBr2
      obtain ⟨r4, st4a, hP4a, hPc4a, hR4a, hOut4a, hDm4a⟩ :=
        p384Trace_pure_checkpoint (tr :=
          [ (0x60090714#32, 2, .ADDI .a0 .sp (.int64 824)),
            (0x60090716#32, 2, .ADDI .a1 .sp (.int64 680)),
            (0x60090718#32, 2, .ADDI .a2 .sp (.int64 4)) ])
          (by decide +kernel)
          (show (⟨st3.data, p384Pc64 0x60090714#32⟩ : MachineState 32).pc =
            p384Pc64 0x60090714#32 from rfl)
          (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
          (st3.data.regs.X2 + 824#32, st3.data.regs.X2 + 680#32, st3.data.regs.X2 + 4#32,
            p384CalleeOfRf st3.data.regs) rfl
      obtain ⟨st4, hJmp, hPc4, hR4, hDm4⟩ := p384Step_j_at 0x6009071a#32 0x60090722#32 2 8 hPc4a
      have hCal4 : p384CalleeOfRf st4.data.regs = p384CalleeOfRf st0.data.regs := by
        rw [hR4, ← hCal3]
        have hEq := congrArg (fun q => q.2.2.2) hOut4a
        unfold p384CalleeOfRf
        rw [hR4a .sp, hR4a .gp, hR4a .tp, hR4a .s0, hR4a .s1, hR4a .s2, hR4a .s3, hR4a .s4,
            hR4a .s5, hR4a .s6, hR4a .s7, hR4a .s8, hR4a .s9, hR4a .s10, hR4a .s11]
        exact hEq
      have hSp3 : st3.data.regs.X2 = spB := (congrArg P384Callee.sp hCal3).trans hSp0
      obtain ⟨nA, st5, ws5, hA, hPc5, hAbi5, hMem5⟩ :=
        shamir_add_copy (pAff := spB + 4#32) (aX := qX) (aY := qY)
          (frame := affSep (spB + 340#32) gX gY ⋆ (affSep (spB + 584#32) gqX gqY ⋆ frame))
          hSpBAl hSpBGe hSpBWrap (bv32_add_align4 hSpBAl (by decide) (by omega))
          (by rw [bv32_add_toNat_of_le (by omega)]; omega)
          (by rw [hDXVal]; exact hDCan.1) (by rw [hDYVal]; exact hDCan.2.1)
          (by rw [hDZVal]; exact hDCan.2.2) hQ.1 hQ.2 hPc4
          ((congrArg P384Callee.sp hCal4).trans hSp0)
          (by rw [hR4]; simpa [hSp3] using (hR4a .a0).trans (congrArg Prod.fst hOut4a))
          (by rw [hR4]; simpa [hSp3] using (hR4a .a1).trans (congrArg (fun q => q.2.1) hOut4a))
          (by rw [hR4]; simpa [hSp3] using (hR4a .a2).trans (congrArg (fun q => q.2.2.1) hOut4a))
          (by rw [hDm4, hDm4a, hDm3]; fperm)
      dsimp only at hMem5
      rw [hDXVal, hDYVal, hDZVal] at hMem5
      obtain ⟨nL, stF, hL, hPcF, hCalF, hDmF⟩ :=
        hLatch st5 ws5 (ptAddMixedMont d (fe12Val qX, fe12Val qY)) _ _ _ hPc5
          ((p384CalleeOfRf_eq_of_abi hAbi5).trans hCal4) (by fperm)
      exact ⟨_, stF, ws5, _, _, _,
        ((((((hC1.trans hD).trans (hC2.trans hCp)).trans hP3).trans hBr1).trans hBr2).trans
          ((hP4a.trans hJmp).trans hA)).trans hL,
        hPcF, hCalF, by rw [hDmF]; fperm⟩
  · -- `b1 = 1`: fall through to `0x6009_0704`
    have hb1_1 : (fe12Val u1Fe / 2 ^ (32 * w + b)) % 2 = 1 := by omega
    simp only [hb1_1, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at hBr1
    rw [show 0x60090702#32 + BitVec.ofNat 32 2 = 0x60090704#32 by decide] at hBr1
    have hBr2 := p384Step_beq_at 0x60090704#32 2 .a0 .x0 24
      (show (⟨st3.data, p384Pc64 0x60090704#32⟩ : MachineState 32).pc =
        p384Pc64 0x60090704#32 from rfl)
    rw [hA0_3, hX0_3, bv32_srl_and1_eq_zero _ hb, ← hB2Eq] at hBr2
    by_cases hb2 : (fe12Val u2Fe / 2 ^ (32 * w + b)) % 2 = 0
    · -- `(b1, b2) = (1, 0)`: jump to `0x6009_071c`, add `G` (`spB + 340`)
      simp only [hb1_1, hb2, beq_self_eq_true, and_self, ↓reduceIte] at hBr2 ⊢
      rw [show 0x60090704#32 + (24 : Int64).toBitVec.setWidth 32 = 0x6009071c#32 by decide] at hBr2
      obtain ⟨r4, st4, hP4, hPc4, hR4, hOut4, hDm4⟩ :=
        p384Trace_pure_checkpoint (tr :=
          [ (0x6009071c#32, 2, .ADDI .a0 .sp (.int64 824)),
            (0x6009071e#32, 2, .ADDI .a1 .sp (.int64 680)),
            (0x60090720#32, 2, .ADDI .a2 .sp (.int64 340)) ])
          (by decide +kernel)
          (show (⟨st3.data, p384Pc64 0x6009071c#32⟩ : MachineState 32).pc =
            p384Pc64 0x6009071c#32 from rfl)
          (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
          (st3.data.regs.X2 + 824#32, st3.data.regs.X2 + 680#32, st3.data.regs.X2 + 340#32,
            p384CalleeOfRf st3.data.regs) rfl
      have hCal4 : p384CalleeOfRf st4.data.regs = p384CalleeOfRf st0.data.regs := by
        rw [← hCal3]
        have hEq := congrArg (fun q => q.2.2.2) hOut4
        unfold p384CalleeOfRf
        rw [hR4 .sp, hR4 .gp, hR4 .tp, hR4 .s0, hR4 .s1, hR4 .s2, hR4 .s3, hR4 .s4, hR4 .s5,
            hR4 .s6, hR4 .s7, hR4 .s8, hR4 .s9, hR4 .s10, hR4 .s11]
        exact hEq
      have hSp3 : st3.data.regs.X2 = spB := (congrArg P384Callee.sp hCal3).trans hSp0
      obtain ⟨nA, st5, ws5, hA, hPc5, hAbi5, hMem5⟩ :=
        shamir_add_copy (pAff := spB + 340#32) (aX := gX) (aY := gY)
          (frame := affSep (spB + 4#32) qX qY ⋆ (affSep (spB + 584#32) gqX gqY ⋆ frame))
          hSpBAl hSpBGe hSpBWrap (bv32_add_align4 hSpBAl (by decide) (by omega))
          (by rw [bv32_add_toNat_of_le (by omega)]; omega)
          (by rw [hDXVal]; exact hDCan.1) (by rw [hDYVal]; exact hDCan.2.1)
          (by rw [hDZVal]; exact hDCan.2.2) hG.1 hG.2 hPc4
          ((congrArg P384Callee.sp hCal4).trans hSp0)
          (by simpa [hSp3] using (hR4 .a0).trans (congrArg Prod.fst hOut4))
          (by simpa [hSp3] using (hR4 .a1).trans (congrArg (fun q => q.2.1) hOut4))
          (by simpa [hSp3] using (hR4 .a2).trans (congrArg (fun q => q.2.2.1) hOut4))
          (by rw [hDm4, hDm3]; fperm)
      dsimp only at hMem5
      rw [hDXVal, hDYVal, hDZVal] at hMem5
      obtain ⟨nL, stF, hL, hPcF, hCalF, hDmF⟩ :=
        hLatch st5 ws5 (ptAddMixedMont d (fe12Val gX, fe12Val gY)) _ _ _ hPc5
          ((p384CalleeOfRf_eq_of_abi hAbi5).trans hCal4) (by fperm)
      exact ⟨_, stF, ws5, _, _, _,
        ((((((hC1.trans hD).trans (hC2.trans hCp)).trans hP3).trans hBr1).trans hBr2).trans
          (hP4.trans hA)).trans hL,
        hPcF, hCalF, by rw [hDmF]; fperm⟩
    · -- `(b1, b2) = (1, 1)`: check `s6 == 0` at `0x6009_0706`
      have hb2_1 : (fe12Val u2Fe / 2 ^ (32 * w + b)) % 2 = 1 := by omega
      simp only [hb1_1, hb2_1, show (1 == 0) = false by decide, Bool.false_eq_true,
        show (1 : Nat) ≠ 0 by decide, and_false, false_and, and_self, ↓reduceIte] at hBr2 ⊢
      rw [show 0x60090704#32 + BitVec.ofNat 32 2 = 0x60090706#32 by decide] at hBr2
      have hBrGq := p384Step_beq_at 0x60090706#32 4 .s6 .x0 52
        (show (⟨st3.data, p384Pc64 0x60090706#32⟩ : MachineState 32).pc =
          p384Pc64 0x60090706#32 from rfl)
      have hS6_3 : st3.data.regs.get .s6 = gqTagOf gqOpt :=
        congrArg P384Callee.s6 (hCal3.trans hCal)
      rw [hS6_3, hX0_3] at hBrGq
      cases gqOpt with
      | none =>
        simp only [gqTagOf, beq_self_eq_true, ↓reduceIte] at hBrGq ⊢
        rw [show 0x60090706#32 + (52 : Int64).toBitVec.setWidth 32 =
          0x6009073a#32 by decide] at hBrGq
        obtain ⟨nL, stF, hL, hPcF, hCalF, hDmF⟩ :=
          hLatch ⟨st3.data, p384Pc64 0x6009073a#32⟩ ws1 d (fe12OfNat d.X) (fe12OfNat d.Y)
            (fe12OfNat d.Z) rfl hCal3 (by rw [hDm3]; fperm)
        exact ⟨_, stF, ws1, _, _, _,
          ((((((hC1.trans hD).trans (hC2.trans hCp)).trans hP3).trans hBr1).trans hBr2).trans
            hBrGq).trans hL,
          hPcF, hCalF, by rw [hDmF, hDm3]; fperm⟩
      | some p =>
        rcases hGQ with ⟨hGqX, hGqY, hPxLt, hPyLt⟩
        simp only [gqTagOf, show (1#32 == 0#32) = false by decide, Bool.false_eq_true,
          ↓reduceIte] at hBrGq ⊢
        rw [show 0x60090706#32 + BitVec.ofNat 32 4 = 0x6009070a#32 by decide] at hBrGq
        obtain ⟨r4, st4a, hP4a, hPc4a, hR4a, hOut4a, hDm4a⟩ :=
          p384Trace_pure_checkpoint (tr :=
            [ (0x6009070a#32, 2, .ADDI .a0 .sp (.int64 824)),
              (0x6009070c#32, 2, .ADDI .a1 .sp (.int64 680)),
              (0x6009070e#32, 2, .ADD .a2 .x0 .s2) ])
            (by decide +kernel)
            (show (⟨st3.data, p384Pc64 0x6009070a#32⟩ : MachineState 32).pc =
              p384Pc64 0x6009070a#32 from rfl)
            (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
            (st3.data.regs.X2 + 824#32, st3.data.regs.X2 + 680#32, 0#32 + st3.data.regs.X18,
              p384CalleeOfRf st3.data.regs) rfl
        obtain ⟨st4, hJmp, hPc4, hR4, hDm4⟩ := p384Step_j_at 0x60090710#32 0x60090722#32 2 18 hPc4a
        have hCal4 : p384CalleeOfRf st4.data.regs = p384CalleeOfRf st0.data.regs := by
          rw [hR4, ← hCal3]
          have hEq := congrArg (fun q => q.2.2.2) hOut4a
          unfold p384CalleeOfRf
          rw [hR4a .sp, hR4a .gp, hR4a .tp, hR4a .s0, hR4a .s1, hR4a .s2, hR4a .s3, hR4a .s4,
              hR4a .s5, hR4a .s6, hR4a .s7, hR4a .s8, hR4a .s9, hR4a .s10, hR4a .s11]
          exact hEq
        have hSp3 : st3.data.regs.X2 = spB := (congrArg P384Callee.sp hCal3).trans hSp0
        have hS2_3 : st3.data.regs.X18 = spB + 584#32 := congrArg P384Callee.s2 (hCal3.trans hCal)
        obtain ⟨nA, st5, ws5, hA, hPc5, hAbi5, hMem5⟩ :=
          shamir_add_copy (pAff := spB + 584#32) (aX := gqX) (aY := gqY)
            (frame := affSep (spB + 4#32) qX qY ⋆ (affSep (spB + 340#32) gX gY ⋆ frame))
            hSpBAl hSpBGe hSpBWrap (bv32_add_align4 hSpBAl (by decide) (by omega))
            (by rw [bv32_add_toNat_of_le (by omega)]; omega)
            (by rw [hDXVal]; exact hDCan.1) (by rw [hDYVal]; exact hDCan.2.1)
            (by rw [hDZVal]; exact hDCan.2.2)
            (by rw [hGqX]; exact hPxLt) (by rw [hGqY]; exact hPyLt) hPc4
            ((congrArg P384Callee.sp hCal4).trans hSp0)
            (by rw [hR4]; simpa [hSp3] using (hR4a .a0).trans (congrArg Prod.fst hOut4a))
            (by rw [hR4]; simpa [hSp3] using (hR4a .a1).trans (congrArg (fun q => q.2.1) hOut4a))
            (by rw [hR4]; simpa [hS2_3] using (hR4a .a2).trans (congrArg (fun q => q.2.2.1) hOut4a))
            (by rw [hDm4, hDm4a, hDm3]; fperm)
        dsimp only at hMem5
        rw [hDXVal, hDYVal, hDZVal, hGqX, hGqY] at hMem5
        obtain ⟨nL, stF, hL, hPcF, hCalF, hDmF⟩ :=
          hLatch st5 ws5 (ptAddMixedMont d p) _ _ _ hPc5
            ((p384CalleeOfRf_eq_of_abi hAbi5).trans hCal4) (by fperm)
        exact ⟨_, stF, ws5, _, _, _,
          (((((((hC1.trans hD).trans (hC2.trans hCp)).trans hP3).trans hBr1).trans hBr2).trans
            hBrGq).trans ((hP4a.trans hJmp).trans hA)).trans hL,
          hPcF, hCalF, by rw [hDmF]; fperm⟩

/-- Full 384-bit Shamir dual-scalar multiplication loop (`0x6009_06ba..0x6009_0742`). -/
theorem verify_shamir_loop {st0 : MachineState 32} {spB : BitVec 32}
    {cBase : P384Callee} {u1Fe u2Fe qX qY gX gY gqX gqY : Fe12} {gqOpt : Option (Nat × Nat)}
    {tmpX tmpY tmpZ : Fe12} {wsCal : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hSpBAl : spB.toNat % 4 = 0) (hSpBGe : 1680 ≤ spB.toNat) (hSpBWrap : spB.toNat + 1248 ≤ 2 ^ 32)
    (hQ : fe12Val qX < p384 ∧ fe12Val qY < p384)
    (hG : fe12Val gX < p384 ∧ fe12Val gY < p384)
    (hGQ : match gqOpt with
      | none => True
      | some p => fe12Val gqX = p.1 ∧ fe12Val gqY = p.2 ∧ p.1 < p384 ∧ p.2 < p384)
    (hPc : st0.pc = p384Pc64 0x600906ba#32)
    (hCal : p384CalleeOfRf st0.data.regs =
      { cBase with
        sp := spB, s2 := spB + 584#32, s3 := spB + 244#32, s4 := spB + 292#32,
        s5 := 12#32,
        s6 := gqTagOf gqOpt,
        s7 := -1#32 })
    (hMem : st0.data.dmem =⋆ stackSep spB 420 wsCal ⋆
      (affSep (spB + 4#32) qX qY ⋆
      (fe12Sep (spB + 244#32) u1Fe ⋆
      (fe12Sep (spB + 292#32) u2Fe ⋆
      (affSep (spB + 340#32) gX gY ⋆
      (affSep (spB + 584#32) gqX gqY ⋆
      (jacSep (spB + 680#32) ZERO_FE ZERO_FE ZERO_FE ⋆
      (jacSep (spB + 824#32) tmpX tmpY tmpZ ⋆ (P384RodataSep ⋆ frame))))))))) :
    let accF := shamirLoopMont (fe12Val gX, fe12Val gY) (fe12Val qX, fe12Val qY) gqOpt
      (fe12Val u1Fe) (fe12Val u2Fe) 384 JacPt.inf
    ∃ n st1 wsCal' tmpX' tmpY' tmpZ', P384SafeSteps n st0 st1 ∧
      st1.pc = p384Pc64 0x60090742#32 ∧
      st1.data.regs.get .sp = spB ∧
      st1.data.regs.get .gp = cBase.gp ∧
      st1.data.regs.get .tp = cBase.tp ∧
      st1.data.regs.get .s9 = cBase.s9 ∧
      st1.data.regs.get .s10 = cBase.s10 ∧
      st1.data.regs.get .s11 = cBase.s11 ∧
      st1.data.dmem =⋆ stackSep spB 420 wsCal' ⋆
        (affSep (spB + 4#32) qX qY ⋆
        (fe12Sep (spB + 244#32) u1Fe ⋆
        (fe12Sep (spB + 292#32) u2Fe ⋆
        (affSep (spB + 340#32) gX gY ⋆
        (affSep (spB + 584#32) gqX gqY ⋆
        (jacSep (spB + 680#32) (fe12OfNat accF.X) (fe12OfNat accF.Y) (fe12OfNat accF.Z) ⋆
        (jacSep (spB + 824#32) tmpX' tmpY' tmpZ' ⋆ (P384RodataSep ⋆ frame)))))))) := by
  let G := (fe12Val gX, fe12Val gY)
  let Q := (fe12Val qX, fe12Val qY)
  let u1 := fe12Val u1Fe
  let u2 := fe12Val u2Fe
  have hGQCan : ∀ p, gqOpt = some p → p.1 < p384 ∧ p.2 < p384 := by
    intro p hp
    rw [hp] at hGQ
    exact ⟨hGQ.2.2.1, hGQ.2.2.2⟩
  let I : Nat → MachineState 32 → Prop := fun limbRem st =>
    limbRem ≤ 12 ∧
    st.pc = p384Pc64 0x600906ba#32 ∧
    ∃ s0v s1v s8v,
      p384CalleeOfRf st.data.regs =
        { cBase with
          sp := spB, s0 := s0v, s1 := s1v,
          s2 := spB + 584#32, s3 := spB + 244#32, s4 := spB + 292#32,
          s5 := BitVec.ofNat 32 limbRem,
          s6 := gqTagOf gqOpt,
          s7 := -1#32, s8 := s8v } ∧
    ∃ accCur wsC tX tY tZ,
      accCur.canonical ∧
      shamirLoopMont G Q gqOpt u1 u2 (32 * limbRem) accCur =
        shamirLoopMont G Q gqOpt u1 u2 384 JacPt.inf ∧
      st.data.dmem =⋆ stackSep spB 420 wsC ⋆
        (affSep (spB + 4#32) qX qY ⋆
        (fe12Sep (spB + 244#32) u1Fe ⋆
        (fe12Sep (spB + 292#32) u2Fe ⋆
        (affSep (spB + 340#32) gX gY ⋆
        (affSep (spB + 584#32) gqX gqY ⋆
        (jacSep (spB + 680#32) (fe12OfNat accCur.X) (fe12OfNat accCur.Y) (fe12OfNat accCur.Z) ⋆
        (jacSep (spB + 824#32) tX tY tZ ⋆ (P384RodataSep ⋆ frame))))))))
  have hZeroFe : fe12OfNat 0 = ZERO_FE := by
    rw [← fe12Val_ZERO, fe12OfNat_fe12Val]
  have hInit : I 12 st0 := by
    refine ⟨Nat.le_refl 12, hPc, cBase.s0, cBase.s1, cBase.s8, hCal,
      JacPt.inf, wsCal, tmpX, tmpY, tmpZ,
      ⟨p384_pos, p384_pos, p384_pos⟩, rfl, ?_⟩
    simpa [JacPt.inf, hZeroFe] using hMem
  have hOuterStep : ∀ w stW, I (w + 1) stW → ∃ n stN, P384SafeSteps n stW stN ∧ I w stN := by
    intro w stW ⟨hLe, hPcW, s0v, s1v, s8v, hCalW, accCur, wsC, tX, tY, tZ,
      hAccCan, hEqLoop, hMemW⟩
    -- Check `s5 == 0` at `0x6009_06ba`
    have hBrW := p384Step_beq_at 0x600906ba#32 4 .s5 .x0 136 hPcW
    have hS5W : stW.data.regs.get .s5 = BitVec.ofNat 32 (w + 1) := congrArg P384Callee.s5 hCalW
    have hX0W : stW.data.regs.get .x0 = 0#32 := rfl
    rw [hS5W, hX0W, bv32_ofNat_eq_zero_iff (by omega)] at hBrW
    simp only [show (w + 1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hBrW
    rw [show 0x600906ba#32 + BitVec.ofNat 32 4 = 0x600906be#32 by decide] at hBrW
    -- Compute `&u1[w]`, `&u2[w]` and decrement `s5` (`0x6009_06be..0x6009_06ca`)
    let cHRaw : P384Callee :=
      { p384CalleeOfRf stW.data.regs with
        s5 := stW.data.regs.X21 + (-1 : Int64).toBitVec.setWidth 32 }
    obtain ⟨rH, stH, hPH, hPcH, hRH, hOutH, hDmH⟩ :=
      p384Trace_pure_checkpoint (tr :=
        [ (0x600906be#32, 2, .ADDI .s5 .s5 (.int64 (-1))),
          (0x600906c0#32, 4, .SLLI .a0 .s5 2),
          (0x600906c4#32, 4, .ADD .a1 .s3 .a0),
          (0x600906c8#32, 2, .ADD .a0 .a0 .s4) ])
        (by decide +kernel)
        (show (⟨stW.data, p384Pc64 0x600906be#32⟩ : MachineState 32).pc =
          p384Pc64 0x600906be#32 from rfl)
        (fun r => ((r.get .a1).eval, (r.get .a0).eval, p384CalleeOfSym r))
        (stW.data.regs.X19 + ((stW.data.regs.X21 + (-1 : Int64).toBitVec.setWidth 32) <<< 2),
          ((stW.data.regs.X21 + (-1 : Int64).toBitVec.setWidth 32) <<< 2) + stW.data.regs.X20,
          cHRaw) rfl
    have hS5Dec : BitVec.ofNat 32 (w + 1) + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 w := by
      rw [show (-1 : Int64).toBitVec.setWidth 32 = -1#32 by decide]
      exact bv32_ofNat_sub_one (by omega)
    have hShl : BitVec.ofNat 32 w <<< 2 = BitVec.ofNat 32 (4 * w) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
      omega
    have hS5W' : stW.data.regs.X21 = BitVec.ofNat 32 (w + 1) := hS5W
    have hS3W' : stW.data.regs.X19 = spB + 244#32 := congrArg P384Callee.s3 hCalW
    have hS4W' : stW.data.regs.X20 = spB + 292#32 := congrArg P384Callee.s4 hCalW
    have hA1H : stH.data.regs.get .a1 = (spB + 244#32) + BitVec.ofNat 32 (4 * w) := by
      have h1 : (rH.get .a1).eval =
          stW.data.regs.X19 + ((stW.data.regs.X21 + (-1 : Int64).toBitVec.setWidth 32) <<< 2) :=
        congrArg Prod.fst hOutH
      rw [hRH .a1, h1, hS5W', hS3W', hS5Dec, hShl]
    have hA0H : stH.data.regs.get .a0 = (spB + 292#32) + BitVec.ofNat 32 (4 * w) := by
      have h1 : (rH.get .a0).eval =
          ((stW.data.regs.X21 + (-1 : Int64).toBitVec.setWidth 32) <<< 2) + stW.data.regs.X20 :=
        congrArg (fun q => q.2.1) hOutH
      rw [hRH .a0, h1, hS5W', hS4W', hS5Dec, hShl, BitVec.add_comm]
    have hCalH : p384CalleeOfRf stH.data.regs =
        { cBase with
          sp := spB, s0 := s0v, s1 := s1v,
          s2 := spB + 584#32, s3 := spB + 244#32, s4 := spB + 292#32,
          s5 := BitVec.ofNat 32 w,
          s6 := gqTagOf gqOpt,
          s7 := -1#32, s8 := s8v } := by
      have hEq : p384CalleeOfSym rH = cHRaw := congrArg (fun q => q.2.2) hOutH
      unfold p384CalleeOfRf
      rw [hRH .sp, hRH .gp, hRH .tp, hRH .s0, hRH .s1, hRH .s2, hRH .s3, hRH .s4, hRH .s5,
          hRH .s6, hRH .s7, hRH .s8, hRH .s9, hRH .s10, hRH .s11]
      change p384CalleeOfSym rH = _
      rw [hEq]
      dsimp only [cHRaw]
      rw [hCalW, hS5W', hS5Dec]
    -- Load `s8 = u1[w]` at `0x6009_06ca` and `s0 = u2[w]` at `0x6009_06ce`
    have hOffWAl : (4 * w) % 4 = 0 := by omega
    have hOffWMod : (4 * w) % 4294967296 = 4 * w := Nat.mod_eq_of_lt (by omega)
    have hOffWBnd : 4 * w + 4 ≤ 48 := by omega
    have hOffWDiv : (4 * w) / 4 = w := by omega
    let offW : BitVec 32 := BitVec.ofNat 32 (4 * w)
    let mU1 : P384Mem := { P384Mem.empty with r0 := .word (spB + 244#32) 12 (fe12Words u1Fe) }
    let crU1 := (CryptoRegsV2.ofRegFile stH.data.regs).set .a1 (.ptr 0 (spB + 244#32) offW)
    let frU1 : Mem 32 → Prop :=
      stackSep spB 420 wsC ⋆ (affSep (spB + 4#32) qX qY ⋆ (fe12Sep (spB + 292#32) u2Fe ⋆
      (affSep (spB + 340#32) gX gY ⋆ (affSep (spB + 584#32) gqX gqY ⋆
      (jacSep (spB + 680#32) (fe12OfNat accCur.X) (fe12OfNat accCur.Y) (fe12OfNat accCur.Z) ⋆
      (jacSep (spB + 824#32) tX tY tZ ⋆ (P384RodataSep ⋆ frame)))))))
    have hMU1 : (⟨0x600906ca#32, crU1, mU1⟩ : P384SymState).Matches frU1 stH :=
      ⟨hPcH, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mU1 stH.data.regs)
        .a1 (.ptr 0 (spB + 244#32) offW) rfl hA1H,
        p384Mem1_matches ⟨bv32_add_align4 hSpBAl (by decide) (by omega),
          by rw [bv32_add_toNat_of_le (by omega)]; omega⟩
          (by rw [hDmH]; dsimp only [frU1]; unfold fe12Sep at hMemW ⊢; fperm)⟩
    have hStepU1 : p384SymStep ⟨0x600906ca#32, crU1, mU1⟩ =
        some ⟨0x600906ce#32, crU1.set .s8 (.val (fe12Words u1Fe w)), mU1⟩ := by
      rw [p384SymStep_at 0x600906ca#32 4 (.LW .s8 ⟨.a1, .int64 0⟩)]
      simp [crU1, mU1, offW, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
        P384Mem.get, hOffWMod, hOffWAl, hOffWBnd, hOffWDiv]
    obtain ⟨stU1, hLw1, hMU1'⟩ := p384SymStep_sound hMU1 hStepU1
    have hMemU1 := p384Mem1_unmatch hMU1'.2.2
    have hA0U1 : stU1.data.regs.get .a0 = (spB + 292#32) + BitVec.ofNat 32 (4 * w) := by
      have h := (hMU1'.2.1 .a0).1
      simpa [crU1, CryptoRegsV2.get_set, p384Get_ofRegFile, RVal.eval, hA0H] using h
    let mU2 : P384Mem := { P384Mem.empty with r0 := .word (spB + 292#32) 12 (fe12Words u2Fe) }
    let crU2 := (CryptoRegsV2.ofRegFile stU1.data.regs).set .a0 (.ptr 0 (spB + 292#32) offW)
    let frU2 : Mem 32 → Prop :=
      stackSep spB 420 wsC ⋆ (affSep (spB + 4#32) qX qY ⋆ (fe12Sep (spB + 244#32) u1Fe ⋆
      (affSep (spB + 340#32) gX gY ⋆ (affSep (spB + 584#32) gqX gqY ⋆
      (jacSep (spB + 680#32) (fe12OfNat accCur.X) (fe12OfNat accCur.Y) (fe12OfNat accCur.Z) ⋆
      (jacSep (spB + 824#32) tX tY tZ ⋆ (P384RodataSep ⋆ frame)))))))
    have hMU2 : (⟨0x600906ce#32, crU2, mU2⟩ : P384SymState).Matches frU2 stU1 :=
      ⟨hMU1'.1, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mU2 stU1.data.regs)
        .a0 (.ptr 0 (spB + 292#32) offW) rfl hA0U1,
        p384Mem1_matches ⟨bv32_add_align4 hSpBAl (by decide) (by omega),
          by rw [bv32_add_toNat_of_le (by omega)]; omega⟩
          (by dsimp only [frU1, frU2] at hMemU1 ⊢; unfold fe12Sep at hMemU1 ⊢; fperm)⟩
    have hStepU2 : p384SymStep ⟨0x600906ce#32, crU2, mU2⟩ =
        some ⟨0x600906d0#32, crU2.set .s0 (.val (fe12Words u2Fe w)), mU2⟩ := by
      rw [p384SymStep_at 0x600906ce#32 2 (.LW .s0 ⟨.a0, .int64 0⟩)]
      simp [crU2, mU2, offW, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
        P384Mem.get, hOffWMod, hOffWAl, hOffWBnd, hOffWDiv]
    obtain ⟨stU2, hLw2, hMU2'⟩ := p384SymStep_sound hMU2 hStepU2
    have hMemU2 := p384Mem1_unmatch hMU2'.2.2
    -- `0x6009_06d0: li s1, 31; beq s1, s7, -24` (falls through to `0x6009_06d6`)
    let cU2Raw : P384Callee := { p384CalleeOfRf stU2.data.regs with s1 := 0#32 + 31#32 }
    obtain ⟨rI, stI, hPI, hPcI, hRI, hOutI, hDmI⟩ :=
      p384Trace_pure_checkpoint (tr := [(0x600906d0#32, 2, .ADDI .s1 .x0 (.int64 31))])
        (by decide +kernel) hMU2'.1 (fun r => p384CalleeOfSym r) cU2Raw rfl
    have hCalI : p384CalleeOfRf stI.data.regs =
        { cBase with
          sp := spB, s0 := fe12Words u2Fe w, s1 := 31#32,
          s2 := spB + 584#32, s3 := spB + 244#32, s4 := spB + 292#32,
          s5 := BitVec.ofNat 32 w,
          s6 := gqTagOf gqOpt,
          s7 := -1#32, s8 := fe12Words u1Fe w } := by
      have hU2Cal : p384CalleeOfRf stU2.data.regs =
          { cBase with
            sp := spB, s0 := fe12Words u2Fe w, s1 := s1v,
            s2 := spB + 584#32, s3 := spB + 244#32, s4 := spB + 292#32,
            s5 := BitVec.ofNat 32 w,
            s6 := gqTagOf gqOpt,
            s7 := -1#32, s8 := fe12Words u1Fe w } := by
        have hU1Cal : p384CalleeOfRf stU1.data.regs =
            { cBase with
              sp := spB, s0 := s0v, s1 := s1v,
              s2 := spB + 584#32, s3 := spB + 244#32, s4 := spB + 292#32,
              s5 := BitVec.ofNat 32 w,
              s6 := gqTagOf gqOpt,
              s7 := -1#32, s8 := fe12Words u1Fe w } := by
          rw [p384CalleeOfRf_eq_of_agree hMU1'.2.1]
          have h1 : p384CalleeOfSym (crU1.set .s8 (.val (fe12Words u1Fe w))) =
              { p384CalleeOfRf stH.data.regs with s8 := fe12Words u1Fe w } := by
            simp [p384CalleeOfSym, p384CalleeOfRf, crU1, CryptoRegsV2.get_set,
              p384Get_ofRegFile, RVal.eval]
          rw [h1]
          simp [hCalH]
        rw [p384CalleeOfRf_eq_of_agree hMU2'.2.1]
        have h2 : p384CalleeOfSym (crU2.set .s0 (.val (fe12Words u2Fe w))) =
            { p384CalleeOfRf stU1.data.regs with s0 := fe12Words u2Fe w } := by
          simp [p384CalleeOfSym, p384CalleeOfRf, crU2, CryptoRegsV2.get_set,
            p384Get_ofRegFile, RVal.eval]
        rw [h2]
        simp [hU1Cal]
      unfold p384CalleeOfRf
      rw [hRI .sp, hRI .gp, hRI .tp, hRI .s0, hRI .s1, hRI .s2, hRI .s3, hRI .s4, hRI .s5,
          hRI .s6, hRI .s7, hRI .s8, hRI .s9, hRI .s10, hRI .s11]
      change p384CalleeOfSym rI = _
      rw [hOutI]
      dsimp only [cU2Raw]
      rw [hU2Cal]
      simp [show (0#32 + 31#32 : BitVec 32) = 31#32 from rfl]
    have hBrIn := p384Step_beq_at 0x600906d2#32 4 .s1 .s7 (-24) hPcI
    have hS1I : stI.data.regs.get .s1 = 31#32 := congrArg P384Callee.s1 hCalI
    have hS7I : stI.data.regs.get .s7 = -1#32 := congrArg P384Callee.s7 hCalI
    rw [hS1I, hS7I] at hBrIn
    simp only [show (31#32 == -1#32) = false by decide, Bool.false_eq_true, ↓reduceIte] at hBrIn
    rw [show 0x600906d2#32 + BitVec.ofNat 32 4 = 0x600906d6#32 by decide] at hBrIn
    -- Inner loop induction over `kRem = 32` down to `0`
    let J : Nat → MachineState 32 → Prop := fun kRem st =>
      kRem ≤ 32 ∧
      st.pc = p384Pc64 (if kRem = 0 then 0x600906ba#32 else 0x600906d6#32) ∧
      p384CalleeOfRf st.data.regs =
        { cBase with
          sp := spB, s0 := fe12Words u2Fe w,
          s1 := if kRem = 0 then -1#32 else BitVec.ofNat 32 (kRem - 1),
          s2 := spB + 584#32, s3 := spB + 244#32, s4 := spB + 292#32,
          s5 := BitVec.ofNat 32 w,
          s6 := gqTagOf gqOpt,
          s7 := -1#32, s8 := fe12Words u1Fe w } ∧
      ∃ accK wsK tXK tYK tZK,
        accK.canonical ∧
        shamirBits G Q gqOpt u1 u2 (32 * w) kRem accK =
          shamirBits G Q gqOpt u1 u2 (32 * w) 32 accCur ∧
        st.data.dmem =⋆ stackSep spB 420 wsK ⋆
          (affSep (spB + 4#32) qX qY ⋆
          (fe12Sep (spB + 244#32) u1Fe ⋆
          (fe12Sep (spB + 292#32) u2Fe ⋆
          (affSep (spB + 340#32) gX gY ⋆
          (affSep (spB + 584#32) gqX gqY ⋆
          (jacSep (spB + 680#32) (fe12OfNat accK.X) (fe12OfNat accK.Y) (fe12OfNat accK.Z) ⋆
          (jacSep (spB + 824#32) tXK tYK tZK ⋆ (P384RodataSep ⋆ frame))))))))
    have hJInit : J 32 ⟨stI.data, p384Pc64 0x600906d6#32⟩ := by
      refine ⟨Nat.le_refl 32, rfl, hCalI, accCur, wsC, tX, tY, tZ, hAccCan, rfl, ?_⟩
      rw [hDmI]
      dsimp only [frU2] at hMemU2
      unfold fe12Sep at hMemU2 ⊢
      fperm
    have hInnerStep : ∀ b stB, J (b + 1) stB → ∃ n stN, P384SafeSteps n stB stN ∧ J b stN := by
      intro b stB ⟨hBLe, hPcB, hCalB, accK, wsK, tXK, tYK, tZK, hKCan, hKEq, hMemB⟩
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hPcB hCalB
      obtain ⟨nB, stN, wsN, tXN, tYN, tZN, hStB, hPcN, hCalN, hMemN⟩ :=
        shamir_bit_step (cBase := cBase) (u1Fe := u1Fe) (u2Fe := u2Fe) (qX := qX) (qY := qY)
          (gX := gX) (gY := gY) (gqX := gqX) (gqY := gqY) (gqOpt := gqOpt) (accPt := accK)
          (w := w) (b := b)
          (frame := fe12Sep (spB + 244#32) u1Fe ⋆ (fe12Sep (spB + 292#32) u2Fe ⋆ frame))
          hSpBAl hSpBGe hSpBWrap (by omega) (by omega) hQ hG hGQ hKCan hPcB hCalB (by fperm)
      refine ⟨nB, stN, hStB, by omega, hPcN, hCalN, _, wsN, tXN, tYN, tZN, ?_, ?_, by fperm⟩
      · have hCan1 := shamirBits_canonical (G := G) (Q := Q) hG hQ hGQCan u1 u2 (32 * w + b) 1
          accK hKCan
        simpa [shamirBits, G, Q, u1, u2] using hCan1
      · rw [← hKEq, shamirBits_succ]
    obtain ⟨nIn, stIn, hIn, ⟨_, hPcIn, hCalIn, accEnd, wsEnd, tXE, tYE, tZE,
      hEndCan, hEndEq, hMemIn⟩⟩ := p384Loop_ind J hInnerStep 32 _ hJInit
    simp only [↓reduceIte] at hPcIn hCalIn
    rw [shamirBits_zero] at hEndEq
    have hNextEq : shamirLoopMont G Q gqOpt u1 u2 (32 * w) accEnd =
        shamirLoopMont G Q gqOpt u1 u2 384 JacPt.inf := by
      rw [← hEqLoop, show 32 * (w + 1) = 32 * w + 32 by omega, shamirLoopMont_split, ← hEndEq]
    exact ⟨_, stIn, (((((hBrW.trans hPH).trans hLw1).trans hLw2).trans hPI).trans hBrIn).trans hIn,
      by omega, hPcIn, _, _, _, hCalIn, accEnd, wsEnd, tXE, tYE, tZE, hEndCan, hNextEq, hMemIn⟩
  obtain ⟨nOut, stOut, hOut, ⟨_, hPcOut, s0v, s1v, s8v, hCalOut, accEnd, wsEnd, tXE, tYE, tZE,
    _, hEndEq, hMemOut⟩⟩ := p384Loop_ind I hOuterStep 12 st0 hInit
  have hAccEnd : accEnd = shamirLoopMont G Q gqOpt u1 u2 384 JacPt.inf := by
    rw [Nat.mul_zero, shamirLoopMont_zero] at hEndEq
    exact hEndEq
  rw [hAccEnd] at hMemOut
  have hBrDone := p384Step_beq_at 0x600906ba#32 4 .s5 .x0 136 hPcOut
  have hS5Done : stOut.data.regs.get .s5 = 0#32 := congrArg P384Callee.s5 hCalOut
  have hX0Done : stOut.data.regs.get .x0 = 0#32 := rfl
  rw [hS5Done, hX0Done] at hBrDone
  simp only [beq_self_eq_true, ↓reduceIte] at hBrDone
  rw [show 0x600906ba#32 + (136 : Int64).toBitVec.setWidth 32 = 0x60090742#32 by decide] at hBrDone
  exact ⟨_, ⟨stOut.data, p384Pc64 0x60090742#32⟩, wsEnd, tXE, tYE, tZE, hOut.trans hBrDone,
    rfl, congrArg P384Callee.sp hCalOut, congrArg P384Callee.gp hCalOut,
    congrArg P384Callee.tp hCalOut, congrArg P384Callee.s9 hCalOut,
    congrArg P384Callee.s10 hCalOut, congrArg P384Callee.s11 hCalOut, hMemOut⟩

/-! ## 4. Final Affine Conversion, `mod n` Reduction & `r` Check (`0x6009_0742..0x6009_07ce`) -/

/-- Extract `x`-coordinate reduced mod `n384` from Montgomery affine point option. -/
def optAffXModN : Option (Nat × Nat) → Option Nat
  | none => none
  | some (xm, _) => some (reduceModNSpec (montMul xm 1))

private theorem verify_final_reduce_cmp {st0 st4 : MachineState 32}
    {ra sp : BitVec 32} {ws4 wPad0 wSv : Nat → BitVec 32}
    {qX qY gqX gqY tx1 ty1 tz1 sFe : Fe12} {vals : Nat → Fe12}
    {gqTag : BitVec 32} {accPt : JacPt} {rx ry rNat : Nat}
    {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 2928 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hRLt : rNat < n384)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s8)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s7)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s6)
    (hSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s5)
    (hSv4 : wSv 4 = (p384CalleeOfRf st0.data.regs).s4)
    (hSv5 : wSv 5 = (p384CalleeOfRf st0.data.regs).s3)
    (hSv6 : wSv 6 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv7 : wSv 7 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv8 : wSv 8 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv9 : wSv 9 = ra)
    (hPc4 : st4.pc = p384Pc64 0x6009077a#32)
    (hSp4 : st4.data.regs.get .sp = sp - 1248#32)
    (hGp4 : st4.data.regs.get .gp = (p384CalleeOfRf st0.data.regs).gp)
    (hTp4 : st4.data.regs.get .tp = (p384CalleeOfRf st0.data.regs).tp)
    (hS9_4 : st4.data.regs.get .s9 = (p384CalleeOfRf st0.data.regs).s9)
    (hS10_4 : st4.data.regs.get .s10 = (p384CalleeOfRf st0.data.regs).s10)
    (hS11_4 : st4.data.regs.get .s11 = (p384CalleeOfRf st0.data.regs).s11)
    (hMem4' : st4.data.dmem =⋆ stackSep (sp - 1248#32) 420 ws4 ⋆
      (fe12Sep ((sp - 1248#32) + 1064#32) (fe12OfNat (montMul rx 1)) ⋆
      (affSep ((sp - 1248#32) + 968#32) (fe12OfNat rx) (fe12OfNat ry) ⋆
      (jacSep ((sp - 1248#32) + 824#32) tx1 ty1 tz1 ⋆
      (jacSep ((sp - 1248#32) + 680#32)
        (fe12OfNat accPt.X) (fe12OfNat accPt.Y) (fe12OfNat accPt.Z) ⋆
      ((P384Region.word (sp - 1248#32) 1 wPad0).asSep ⋆
      (affSep ((sp - 1248#32) + 4#32) qX qY ⋆
      (fe12Arr ((sp - 1248#32) + 100#32) 10 vals ⋆
      ((P384Region.word ((sp - 1248#32) + 580#32) 1 (fun _ => gqTag)).asSep ⋆
      (affSep ((sp - 1248#32) + 584#32) gqX gqY ⋆
      (affSep ((sp - 1248#32) + 1112#32) (fe12OfNat rNat) sFe ⋆
      ((P384Region.word ((sp - 1248#32) + 1208#32) 10 wSv).asSep ⋆
      (P384RodataSep ⋆ frame))))))))))))) :
    let ok := checkOptEq rNat (some (reduceModNSpec (montMul rx 1)))
    ∃ n stF wsSp', P384SafeSteps n st4 stF ∧
      stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
      stF.data.regs.get .a0 = (if ok then 0#32 else 1#32) ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 732 wsSp' ⋆ (P384RodataSep ⋆ frame) := by
  let spB : BitVec 32 := sp - 1248#32
  have hSpBToNat : spB.toNat = sp.toNat - 1248 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 1248 ≤ 2 ^ 32 := by have := sp.isLt; omega
  let xNormNat := montMul rx 1
  let xNormFe : Fe12 := fe12OfNat xNormNat
  have hXNormVal : fe12Val xNormFe = xNormNat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans (montMul_lt _ _) p384_lt_R384)
  have hSp4' : st4.data.regs.X2 = spB := hSp4
  obtain ⟨st4c, hC4, hPc4c, hRa4c, hA0_5, hA1_5, hAbi4c, hDm4c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x6009077a#32, 2, .ADDI .a0 .sp (.int64 824)),
        (0x6009077c#32, 4, .ADDI .a1 .sp (.int64 1064)) ])
      (by decide +kernel) hPc4 (pcCall := 0x60090780#32) (target := PC_REDUCE_MOD_N)
      (hi := 0) (lo := -1900)
      (vA0 := st4.data.regs.X2 + 824#32) (vA1 := st4.data.regs.X2 + 1064#32) rfl
  have hStk4 := stackSep_borrow spB 384 36 ws4 (by omega)
  obtain ⟨nRed, st5, ws5a, hRed, hPc5, _, hAbi5, hMem5⟩ :=
    reduce_mod_n_spec (wsSp := fun i => ws4 (384 + i)) (old := tx1) (a := xNormFe)
      (frame := stackSep (spB - BitVec.ofNat 32 (4 * 36)) 384 ws4 ⋆
        (fe12Sep ((spB + 824#32) + 48#32) ty1 ⋆ (fe12Sep ((spB + 824#32) + 96#32) tz1 ⋆
        (affSep (spB + 968#32) (fe12OfNat rx) (fe12OfNat ry) ⋆
        (jacSep (spB + 680#32) (fe12OfNat accPt.X) (fe12OfNat accPt.Y) (fe12OfNat accPt.Z) ⋆
        ((P384Region.word spB 1 wPad0).asSep ⋆ (affSep (spB + 4#32) qX qY ⋆
        (fe12Arr (spB + 100#32) 10 vals ⋆
        ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag)).asSep ⋆
        (affSep (spB + 584#32) gqX gqY ⋆ (affSep (spB + 1112#32) (fe12OfNat rNat) sFe ⋆
        ((P384Region.word (spB + 1208#32) 10 wSv).asSep ⋆ frame))))))))))))
      hPc4c hRa4c (by decide) ((hAbi4c .sp rfl).trans hSp4') hSpBAl (by omega)
      (by simpa [hSp4'] using hA0_5) (by simpa [hSp4'] using hA1_5)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by
        rw [hDm4c]
        have hJacT : jacSep (spB + 824#32) tx1 ty1 tz1 =
            fe12Sep (spB + 824#32) tx1 ⋆ (fe12Sep ((spB + 824#32) + 48#32) ty1 ⋆
            fe12Sep ((spB + 824#32) + 96#32) tz1) := rfl
        rw [show (420 : Nat) = 384 + 36 from rfl, hStk4, hJacT] at hMem4'
        fperm)
  rw [hXNormVal] at hMem5
  let vNat := reduceModNSpec xNormNat
  let vFe : Fe12 := fe12OfNat vNat
  have hVLt : vNat < R384 := by
    dsimp only [vNat]
    have h1 : xNormNat < R384 := Nat.lt_trans (montMul_lt _ _) p384_lt_R384
    rw [reduceModNSpec_eq h1]
    exact Nat.lt_trans (Nat.mod_lt _ n384_pos) n384_lt_R384
  have hVVal : fe12Val vFe = vNat := fe12Val_fe12OfNat_of_lt hVLt
  have hRVal : fe12Val (fe12OfNat rNat) = rNat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hRLt n384_lt_R384)
  obtain ⟨ws5, hMem5'⟩ := stackSep_return (spB := spB) (nDrop := 384) (nUse := 36)
    (wsBot := ws4) (wsUse := ws5a) (by omega)
    (dmem := st5.data.dmem)
    (frame := fe12Sep (spB + 824#32) vFe ⋆ (fe12Sep (spB + 1112#32) (fe12OfNat rNat) ⋆
      (fe12Sep ((spB + 824#32) + 48#32) ty1 ⋆ (fe12Sep ((spB + 824#32) + 96#32) tz1 ⋆
      (fe12Sep ((spB + 1112#32) + 48#32) sFe ⋆ (fe12Sep (spB + 1064#32) xNormFe ⋆
      (affSep (spB + 968#32) (fe12OfNat rx) (fe12OfNat ry) ⋆
      (jacSep (spB + 680#32) (fe12OfNat accPt.X) (fe12OfNat accPt.Y) (fe12OfNat accPt.Z) ⋆
      ((P384Region.word spB 1 wPad0).asSep ⋆ (affSep (spB + 4#32) qX qY ⋆
      (fe12Arr (spB + 100#32) 10 vals ⋆
      ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag)).asSep ⋆
      (affSep (spB + 584#32) gqX gqY ⋆ ((P384Region.word (spB + 1208#32) 10 wSv).asSep ⋆
      (P384RodataSep ⋆ frame)))))))))))))))
    (by
      have hAffRS : affSep (spB + 1112#32) (fe12OfNat rNat) sFe =
          fe12Sep (spB + 1112#32) (fe12OfNat rNat) ⋆
          fe12Sep ((spB + 1112#32) + 48#32) sFe := rfl
      rw [hAffRS] at hMem5
      fperm)
  rw [show (384 + 36 : Nat) = 420 from rfl] at hMem5'
  have hAbi45 : P384AbiPreserved st4.data.regs st5.data.regs := hAbi4c.trans hAbi5
  have hSp5 : st5.data.regs.X2 = spB := (hAbi45 .sp rfl).trans hSp4'
  obtain ⟨st5c, hC5, hPc5c, hRa5c, hA0_6, hA1_6, hA2_6, hAbi5c, hDm5c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090788#32, 2, .ADDI .a0 .sp (.int64 824)),
        (0x6009078a#32, 4, .ADDI .a1 .sp (.int64 1112)),
        (0x6009078e#32, 4, .ADDI .a2 .x0 (.int64 48)) ])
      (by decide +kernel) hPc5 (pcCall := 0x60090792#32) (target := PC_MEMCMP)
      (hi := 1) (lo := -1870)
      (vA0 := st5.data.regs.X2 + 824#32) (vA1 := st5.data.regs.X2 + 1112#32)
      (vA2 := 0#32 + 48#32) rfl
  obtain ⟨nCmp, st6, hCmp, hPc6, _, hCmpIff, hAbi6, hMem6⟩ :=
    memcmp_spec (n := 48) (bsA := wordsToBytes (fe12Words vFe))
      (bsB := wordsToBytes (fe12Words (fe12OfNat rNat)))
      (frame := stackSep spB 420 ws5 ⋆
        (fe12Sep ((spB + 824#32) + 48#32) ty1 ⋆ (fe12Sep ((spB + 824#32) + 96#32) tz1 ⋆
        (fe12Sep ((spB + 1112#32) + 48#32) sFe ⋆ (fe12Sep (spB + 1064#32) xNormFe ⋆
        (affSep (spB + 968#32) (fe12OfNat rx) (fe12OfNat ry) ⋆
        (jacSep (spB + 680#32) (fe12OfNat accPt.X) (fe12OfNat accPt.Y) (fe12OfNat accPt.Z) ⋆
        ((P384Region.word spB 1 wPad0).asSep ⋆ (affSep (spB + 4#32) qX qY ⋆
        (fe12Arr (spB + 100#32) 10 vals ⋆
        ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag)).asSep ⋆
        (affSep (spB + 584#32) gqX gqY ⋆ ((P384Region.word (spB + 1208#32) 10 wSv).asSep ⋆
        (P384RodataSep ⋆ frame))))))))))))))
      hPc5c hRa5c (by decide)
      (by simpa [hSp5] using hA0_6) (by simpa [hSp5] using hA1_6) (by simpa using hA2_6)
      (by decide) (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by
        rw [hDm5c]
        have hB1 : fe12Sep (spB + 824#32) vFe =
            (P384Region.byte (spB + 824#32) 48 (wordsToBytes (fe12Words vFe))).asSep :=
          wordRegion_eq_byteRegion (spB + 824#32) 12 (fe12Words vFe)
        have hB2 : fe12Sep (spB + 1112#32) (fe12OfNat rNat) =
            (P384Region.byte (spB + 1112#32) 48
              (wordsToBytes (fe12Words (fe12OfNat rNat)))).asSep :=
          wordRegion_eq_byteRegion (spB + 1112#32) 12 (fe12Words (fe12OfNat rNat))
        rw [hB1, hB2] at hMem5'
        fperm)
  rw [fe12_bytes_eq_iff, hVVal, hRVal] at hCmpIff
  obtain ⟨r7, st7a, hP7a, hPc7a, hR7a, hOut7a, hDm7a⟩ :=
    p384Trace_pure_checkpoint (tr := [(0x6009079a#32, 4, .SLTU .a0 .x0 .a0)])
      (by decide +kernel) hPc6 (fun r => ((r.get .a0).eval, p384CalleeOfSym r))
      (if (0#32 : BitVec 32).ult st6.data.regs.X10 then 1#32 else 0#32,
        p384CalleeOfRf st6.data.regs) rfl
  obtain ⟨st7, hJmp, hPc7, hR7, hDm7⟩ := p384Step_j_at 0x6009079e#32 0x600907a2#32 2 4 hPc7a
  have hA0_7 : st7.data.regs.get .a0 =
      (if checkOptEq rNat (some vNat) then 0#32 else 1#32) := by
    have h1 : st7.data.regs.get .a0 =
        if (0#32 : BitVec 32).ult (st6.data.regs.get .a0) then 1#32 else 0#32 := by
      rw [hR7]
      exact (hR7a .a0).trans (congrArg Prod.fst hOut7a)
    rw [h1]
    unfold checkOptEq
    by_cases hEq : vNat = rNat
    · have h0 : st6.data.regs.get .a0 = 0#32 := hCmpIff.mpr hEq
      simp [hEq, h0]
    · have hNz : st6.data.regs.get .a0 ≠ 0#32 := fun h0 => hEq (hCmpIff.mp h0)
      have hUlt : (0#32 : BitVec 32).ult (st6.data.regs.get .a0) = true := by
        rw [BitVec.ult]
        have hPos : 0 < (st6.data.regs.get .a0).toNat :=
          Nat.pos_of_ne_zero fun hz => hNz (BitVec.eq_of_toNat_eq hz)
        simpa using hPos
      simp [hEq, hUlt]
  have hAbi47 : P384AbiPreserved st4.data.regs st7.data.regs := by
    refine hAbi45.trans ((hAbi5c.trans hAbi6).trans ?_)
    apply p384AbiPreserved_of_calleeEq
    rw [hR7]
    have hEq := congrArg Prod.snd hOut7a
    unfold p384CalleeOfRf
    rw [hR7a .sp, hR7a .gp, hR7a .tp, hR7a .s0, hR7a .s1, hR7a .s2, hR7a .s3, hR7a .s4,
        hR7a .s5, hR7a .s6, hR7a .s7, hR7a .s8, hR7a .s9, hR7a .s10, hR7a .s11]
    exact hEq
  obtain ⟨wBody, hBodyM⟩ := verifyBody302_merge spB wPad0 qX qY vals gqTag gqX gqY
    (fe12OfNat accPt.X) (fe12OfNat accPt.Y) (fe12OfNat accPt.Z) vFe ty1 tz1
    (fe12OfNat rx) (fe12OfNat ry) xNormFe (fe12OfNat rNat) sFe (by omega)
  obtain ⟨nE, stF, wsSp', hE, hPcF, hRaF, hA0F, hAbiF, hMemF⟩ :=
    verify_epilogue (stE := st7) (wBody := wBody) (frame := P384RodataSep ⋆ frame)
      hSp hSpAl hSpGe hRaAl hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hSv7 hSv8 hSv9
      hPc7 hA0_7
      ((hAbi47 .sp rfl).trans hSp4) ((hAbi47 .gp rfl).trans hGp4)
      ((hAbi47 .tp rfl).trans hTp4) ((hAbi47 .s9 rfl).trans hS9_4)
      ((hAbi47 .s10 rfl).trans hS10_4) ((hAbi47 .s11 rfl).trans hS11_4)
      (by
        rw [hDm7, hDm7a]
        have hB1 : (P384Region.byte (spB + 824#32) 48 (wordsToBytes (fe12Words vFe))).asSep =
            fe12Sep (spB + 824#32) vFe :=
          (wordRegion_eq_byteRegion (spB + 824#32) 12 (fe12Words vFe)).symm
        have hB2 : (P384Region.byte (spB + 1112#32) 48
            (wordsToBytes (fe12Words (fe12OfNat rNat)))).asSep =
            fe12Sep (spB + 1112#32) (fe12OfNat rNat) :=
          (wordRegion_eq_byteRegion (spB + 1112#32) 12 (fe12Words (fe12OfNat rNat))).symm
        have hJacT : jacSep (spB + 824#32) vFe ty1 tz1 =
            fe12Sep (spB + 824#32) vFe ⋆ (fe12Sep ((spB + 824#32) + 48#32) ty1 ⋆
            fe12Sep ((spB + 824#32) + 96#32) tz1) := rfl
        have hAffRS : affSep (spB + 1112#32) (fe12OfNat rNat) sFe =
            fe12Sep (spB + 1112#32) (fe12OfNat rNat) ⋆
            fe12Sep ((spB + 1112#32) + 48#32) sFe := rfl
        rw [hB1, hB2] at hMem6
        dsimp only [spB] at hBodyM hJacT hAffRS hMem6 ⊢
        rw [← hBodyM, hJacT, hAffRS]
        fperm)
  exact ⟨_, stF, wsSp',
    ((hC4.trans hRed).trans (hC5.trans hCmp)).trans ((hP7a.trans hJmp).trans hE),
    hPcF, hRaF, hA0F, hAbiF, hMemF⟩

/-- Exact RV32IMAC lifting from `0x6009_0742` (`jac_to_affine(acc)`) through return (`0x6009_07ce`).
Returns `a0 = 0#32` iff `jacToAffineMont accPt = some (xm, _)` and
`reduceModNSpec (montMul xm 1) = rNat`, else `1#32`! -/
theorem verify_final_check {st0 stF0 : MachineState 32}
    {ra sp : BitVec 32} {wsCal wPad0 wSv : Nat → BitVec 32}
    {qX qY gqX gqY tmpX tmpY tmpZ rAffX rAffY xNorm sFe : Fe12}
    {vals : Nat → Fe12} {gqTag : BitVec 32} {accPt : JacPt} {rNat : Nat}
    {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 2928 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0)
    (hAccCan : accPt.canonical) (hRLt : rNat < n384)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s8)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s7)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s6)
    (hSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s5)
    (hSv4 : wSv 4 = (p384CalleeOfRf st0.data.regs).s4)
    (hSv5 : wSv 5 = (p384CalleeOfRf st0.data.regs).s3)
    (hSv6 : wSv 6 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv7 : wSv 7 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv8 : wSv 8 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv9 : wSv 9 = ra)
    (hPcF0 : stF0.pc = p384Pc64 0x60090742#32)
    (hSpF0 : stF0.data.regs.get .sp = sp - 1248#32)
    (hGpF0 : stF0.data.regs.get .gp = (p384CalleeOfRf st0.data.regs).gp)
    (hTpF0 : stF0.data.regs.get .tp = (p384CalleeOfRf st0.data.regs).tp)
    (hS9F0 : stF0.data.regs.get .s9 = (p384CalleeOfRf st0.data.regs).s9)
    (hS10F0 : stF0.data.regs.get .s10 = (p384CalleeOfRf st0.data.regs).s10)
    (hS11F0 : stF0.data.regs.get .s11 = (p384CalleeOfRf st0.data.regs).s11)
    (hMemF0 : stF0.data.dmem =⋆ stackSep (sp - 1248#32) 420 wsCal ⋆
      ((P384Region.word (sp - 1248#32) 1 wPad0).asSep ⋆
      (affSep ((sp - 1248#32) + 4#32) qX qY ⋆
      (fe12Arr ((sp - 1248#32) + 100#32) 10 vals ⋆
      ((P384Region.word ((sp - 1248#32) + 580#32) 1 (fun _ => gqTag)).asSep ⋆
      (affSep ((sp - 1248#32) + 584#32) gqX gqY ⋆
      (jacSep ((sp - 1248#32) + 680#32)
        (fe12OfNat accPt.X) (fe12OfNat accPt.Y) (fe12OfNat accPt.Z) ⋆
      (jacSep ((sp - 1248#32) + 824#32) tmpX tmpY tmpZ ⋆
      (affSep ((sp - 1248#32) + 968#32) rAffX rAffY ⋆
      (fe12Sep ((sp - 1248#32) + 1064#32) xNorm ⋆
      (affSep ((sp - 1248#32) + 1112#32) (fe12OfNat rNat) sFe ⋆
      ((P384Region.word ((sp - 1248#32) + 1208#32) 10 wSv).asSep ⋆
      (P384RodataSep ⋆ frame))))))))))))) :
    let ok := checkOptEq rNat (optAffXModN (jacToAffineMont accPt))
    ∃ n stF wsSp', P384SafeSteps n stF0 stF ∧
      stF.pc = p384Pc64 ra ∧
      stF.data.regs.get .ra = ra ∧
      stF.data.regs.get .a0 = (if ok then 0#32 else 1#32) ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 732 wsSp' ⋆ (P384RodataSep ⋆ frame) := by
  let spB : BitVec 32 := sp - 1248#32
  have hSpBToNat : spB.toNat = sp.toNat - 1248 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 1248 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hSpF0' : stF0.data.regs.X2 = spB := hSpF0
  -- Call 1: `jac_to_affine(spB + 824, spB + 680)`
  obtain ⟨st0c, hC1, hPc0c, hRa0c, hA0_1, hA1_1, hAbi0c, hDm0c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x60090742#32, 2, .ADDI .a0 .sp (.int64 824)),
        (0x60090744#32, 2, .ADDI .a1 .sp (.int64 680)) ])
      (by decide +kernel) hPcF0 (pcCall := 0x60090746#32) (target := PC_JAC_TO_AFFINE)
      (hi := 0) (lo := -1740)
      (vA0 := stF0.data.regs.X2 + 824#32) (vA1 := stF0.data.regs.X2 + 680#32) rfl
  obtain ⟨tag0, ax0, ay0, wTmp11, hTmpSp⟩ :=
    jacSep_split_optAff (spB + 824#32) tmpX tmpY tmpZ
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
  rw [show (spB + 824#32) + 4#32 = spB + 828#32 by rw [BitVec.add_assoc]; rfl,
    show (spB + 824#32) + 100#32 = spB + 924#32 by rw [BitVec.add_assoc]; rfl] at hTmpSp
  have hAXVal : fe12Val (fe12OfNat accPt.X) = accPt.X :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hAccCan.1 p384_lt_R384)
  have hAYVal : fe12Val (fe12OfNat accPt.Y) = accPt.Y :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hAccCan.2.1 p384_lt_R384)
  have hAZVal : fe12Val (fe12OfNat accPt.Z) = accPt.Z :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hAccCan.2.2 p384_lt_R384)
  have hStk1 := stackSep_borrow spB 264 156 wsCal (by omega)
  let restTop : Mem 32 → Prop :=
    (P384Region.word spB 1 wPad0).asSep ⋆ (affSep (spB + 4#32) qX qY ⋆
    (fe12Arr (spB + 100#32) 10 vals ⋆ ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag)).asSep ⋆
    (affSep (spB + 584#32) gqX gqY ⋆ ((P384Region.word (spB + 924#32) 11 wTmp11).asSep ⋆
    (affSep (spB + 968#32) rAffX rAffY ⋆ (fe12Sep (spB + 1064#32) xNorm ⋆
    (affSep (spB + 1112#32) (fe12OfNat rNat) sFe ⋆
    ((P384Region.word (spB + 1208#32) 10 wSv).asSep ⋆ frame)))))))))
  have hSp0c : st0c.data.regs.get .sp = spB := (hAbi0c .sp rfl).trans hSpF0
  obtain ⟨nJ, st1, ws1a, hJ, hPc1, _, hAbi1, hRes1⟩ :=
    jac_to_affine_spec (wsSp := fun i => wsCal (264 + i))
      (oldTag := tag0) (oldX := ax0) (oldY := ay0)
      (x := fe12OfNat accPt.X) (y := fe12OfNat accPt.Y) (z := fe12OfNat accPt.Z)
      (frame := stackSep (spB - BitVec.ofNat 32 (4 * 156)) 264 wsCal ⋆ restTop)
      hPc0c hRa0c (by decide) hSp0c hSpBAl (by omega)
      (by simpa [hSpF0'] using hA0_1) (by simpa [hSpF0'] using hA1_1)
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (bv32_add_align4 hSpBAl (by decide) (by omega))
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by rw [hAXVal]; exact hAccCan.1) (by rw [hAYVal]; exact hAccCan.2.1)
      (by rw [hAZVal]; exact hAccCan.2.2)
      (by
        rw [hDm0c, show (spB + 824#32) + 4#32 = spB + 828#32 by rw [BitVec.add_assoc]; rfl]
        dsimp only [spB] at hStk1 hTmpSp restTop hMemF0 ⊢
        rw [show (420 : Nat) = 264 + 156 from rfl, hStk1, hTmpSp] at hMemF0
        fperm)
  rw [hAXVal, hAYVal, hAZVal,
    show (⟨accPt.X, accPt.Y, accPt.Z⟩ : JacPt) = accPt from rfl,
    show (spB + 824#32) + 4#32 = spB + 828#32 by rw [BitVec.add_assoc]; rfl] at hRes1
  have hAbiF1 : P384AbiPreserved stF0.data.regs st1.data.regs := hAbi0c.trans hAbi1
  dsimp only
  cases hAff : jacToAffineMont accPt with
  | none =>
    rw [hAff] at hRes1
    dsimp only at hRes1
    obtain ⟨ws1, hMem1⟩ := stackSep_return (spB := spB) (nDrop := 264) (nUse := 156)
      (wsBot := wsCal) (wsUse := ws1a) (by omega)
      (dmem := st1.data.dmem)
      (frame := (P384Region.word (spB + 824#32) 1 (fun _ => 0#32)).asSep ⋆
        (affSep (spB + 828#32) ax0 ay0 ⋆
        (jacSep (spB + 680#32) (fe12OfNat accPt.X) (fe12OfNat accPt.Y) (fe12OfNat accPt.Z) ⋆
        (P384RodataSep ⋆ restTop))))
      (by fperm)
    rw [show (264 + 156 : Nat) = 420 from rfl] at hMem1
    obtain ⟨st2, hLw, hPc2, hA0_2, hR2, hMem2⟩ :=
      p384Step_lw_off (pc := 0x6009074e#32) (base := spB) (sz := 4) (rd := .a0) (breg := .sp)
        (imm := 824) (w := 0#32)
        (frame := stackSep spB 420 ws1 ⋆ (affSep (spB + 828#32) ax0 ay0 ⋆
          (jacSep (spB + 680#32) (fe12OfNat accPt.X) (fe12OfNat accPt.Y) (fe12OfNat accPt.Z) ⋆
          (P384RodataSep ⋆ restTop))))
        (by decide) (by decide) (by decide +kernel) (by decide) hPc1
        ((hAbiF1 .sp rfl).trans hSpF0)
        (by change (spB + 824#32).toNat % 4 = 0;
            exact bv32_add_align4 hSpBAl (by decide) (by omega))
        (by change (spB + 824#32).toNat + 4 ≤ 2 ^ 32; rw [bv32_add_toNat_of_le (by omega)]; omega)
        (by fperm)
    have hBr := p384Step_beq_at 0x60090752#32 2 .a0 .x0 78 (by simpa using hPc2)
    have hX0_2 : st2.data.regs.get .x0 = 0#32 := rfl
    rw [hA0_2, hX0_2] at hBr
    simp only [beq_self_eq_true, ↓reduceIte] at hBr
    rw [show 0x60090752#32 + (78 : Int64).toBitVec.setWidth 32 = 0x600907a0#32 by decide] at hBr
    obtain ⟨tx1, ty1, tz1, hTmpM⟩ := jacSep_merge_optAff (spB + 824#32) 0#32 ax0 ay0 wTmp11
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
    rw [show (spB + 824#32) + 4#32 = spB + 828#32 by rw [BitVec.add_assoc]; rfl,
      show (spB + 824#32) + 100#32 = spB + 924#32 by rw [BitVec.add_assoc]; rfl] at hTmpM
    obtain ⟨wBody, hBodyM⟩ := verifyBody302_merge spB wPad0 qX qY vals gqTag gqX gqY
      (fe12OfNat accPt.X) (fe12OfNat accPt.Y) (fe12OfNat accPt.Z) tx1 ty1 tz1
      rAffX rAffY xNorm (fe12OfNat rNat) sFe (by omega)
    obtain ⟨nE, stF, wsSp', hE, hPcF, hRaF, hA0F, hAbiF, hMemF⟩ :=
      verify_err_7a0 (stE := ⟨st2.data, p384Pc64 0x600907a0#32⟩) (wBody := wBody)
        (frame := P384RodataSep ⋆ frame)
        hSp hSpAl hSpGe hRaAl hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hSv7 hSv8 hSv9 rfl
        ((hR2 .sp (by decide)).trans ((hAbiF1 .sp rfl).trans hSpF0))
        ((hR2 .gp (by decide)).trans ((hAbiF1 .gp rfl).trans hGpF0))
        ((hR2 .tp (by decide)).trans ((hAbiF1 .tp rfl).trans hTpF0))
        ((hR2 .s9 (by decide)).trans ((hAbiF1 .s9 rfl).trans hS9F0))
        ((hR2 .s10 (by decide)).trans ((hAbiF1 .s10 rfl).trans hS10F0))
        ((hR2 .s11 (by decide)).trans ((hAbiF1 .s11 rfl).trans hS11F0))
        (by
          dsimp only [spB] at hBodyM hTmpM restTop hMem2 ⊢
          rw [← hBodyM, ← hTmpM]
          fperm)
    exact ⟨_, stF, wsSp', (((hC1.trans hJ).trans hLw).trans hBr).trans hE,
      hPcF, hRaF, by simpa [optAffXModN, checkOptEq] using hA0F, hAbiF, hMemF⟩
  | some p =>
    rcases p with ⟨rx, ry⟩
    rw [hAff] at hRes1
    dsimp only at hRes1
    have hRxLt : rx < p384 := by
      unfold jacToAffineMont at hAff
      split at hAff
      · cases hAff
      · cases hAff
        exact montMul_lt _ _
    obtain ⟨ws1, hMem1⟩ := stackSep_return (spB := spB) (nDrop := 264) (nUse := 156)
      (wsBot := wsCal) (wsUse := ws1a) (by omega)
      (dmem := st1.data.dmem)
      (frame := (P384Region.word (spB + 824#32) 1 (fun _ => 1#32)).asSep ⋆
        (affSep (spB + 828#32) (fe12OfNat rx) (fe12OfNat ry) ⋆
        (jacSep (spB + 680#32) (fe12OfNat accPt.X) (fe12OfNat accPt.Y) (fe12OfNat accPt.Z) ⋆
        (P384RodataSep ⋆ restTop))))
      (by fperm)
    rw [show (264 + 156 : Nat) = 420 from rfl] at hMem1
    obtain ⟨st2, hLw, hPc2, hA0_2, hR2, hMem2⟩ :=
      p384Step_lw_off (pc := 0x6009074e#32) (base := spB) (sz := 4) (rd := .a0) (breg := .sp)
        (imm := 824) (w := 1#32)
        (frame := stackSep spB 420 ws1 ⋆ (affSep (spB + 828#32) (fe12OfNat rx) (fe12OfNat ry) ⋆
          (jacSep (spB + 680#32) (fe12OfNat accPt.X) (fe12OfNat accPt.Y) (fe12OfNat accPt.Z) ⋆
          (P384RodataSep ⋆ restTop))))
        (by decide) (by decide) (by decide +kernel) (by decide) hPc1
        ((hAbiF1 .sp rfl).trans hSpF0)
        (by change (spB + 824#32).toNat % 4 = 0;
            exact bv32_add_align4 hSpBAl (by decide) (by omega))
        (by change (spB + 824#32).toNat + 4 ≤ 2 ^ 32; rw [bv32_add_toNat_of_le (by omega)]; omega)
        (by fperm)
    have hBr := p384Step_beq_at 0x60090752#32 2 .a0 .x0 78 (by simpa using hPc2)
    have hX0_2 : st2.data.regs.get .x0 = 0#32 := rfl
    rw [hA0_2, hX0_2] at hBr
    simp only [show (1#32 == 0#32) = false by decide, Bool.false_eq_true, ↓reduceIte] at hBr
    rw [show 0x60090752#32 + BitVec.ofNat 32 2 = 0x60090754#32 by decide] at hBr
    have hAbiF2 : P384AbiPreserved stF0.data.regs st2.data.regs :=
      hAbiF1.trans (fun r hr => hR2 r (by cases r <;> simp_all [p384IsCalleeSaved]))
    have hSp2 : st2.data.regs.X2 = spB := (hAbiF2 .sp rfl).trans hSpF0
    -- Call 2: `memcpy(spB + 968, spB + 828, 96)` (`r_aff = (rx, ry)`)
    obtain ⟨st2c, hC2, hPc2c, hRa2c, hA0_3, hA1_3, hA2_3, hAbi2c, hDm2c⟩ :=
      p384Pure_then_call3 (tr :=
        [ (0x60090754#32, 2, .ADDI .a1 .sp (.int64 828)),
          (0x60090756#32, 2, .ADDI .a0 .sp (.int64 968)),
          (0x60090758#32, 4, .ADDI .a2 .x0 (.int64 96)) ])
        (by decide +kernel)
        (show (⟨st2.data, p384Pc64 0x60090754#32⟩ : MachineState 32).pc =
          p384Pc64 0x60090754#32 from rfl)
        (pcCall := 0x6009075c#32) (target := PC_MEMCPY) (hi := 1) (lo := -1786)
        (vA0 := st2.data.regs.X2 + 968#32) (vA1 := st2.data.regs.X2 + 828#32)
        (vA2 := 0#32 + 96#32) rfl
    obtain ⟨nCp, st3, hCp, hPc3, _, _, hAbi3, hMem3⟩ :=
      memcpy_aff_spec (oldX := rAffX) (oldY := rAffY) (x := fe12OfNat rx) (y := fe12OfNat ry)
        (frame := stackSep spB 420 ws1 ⋆ ((P384Region.word (spB + 824#32) 1 (fun _ => 1#32)).asSep ⋆
          (jacSep (spB + 680#32) (fe12OfNat accPt.X) (fe12OfNat accPt.Y) (fe12OfNat accPt.Z) ⋆
          ((P384Region.word spB 1 wPad0).asSep ⋆ (affSep (spB + 4#32) qX qY ⋆
          (fe12Arr (spB + 100#32) 10 vals ⋆
          ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag)).asSep ⋆
          (affSep (spB + 584#32) gqX gqY ⋆ ((P384Region.word (spB + 924#32) 11 wTmp11).asSep ⋆
          (fe12Sep (spB + 1064#32) xNorm ⋆ (affSep (spB + 1112#32) (fe12OfNat rNat) sFe ⋆
          ((P384Region.word (spB + 1208#32) 10 wSv).asSep ⋆ (P384RodataSep ⋆ frame)))))))))))))
        hPc2c hRa2c (by decide)
        (by simpa [hSp2] using hA0_3) (by simpa [hSp2] using hA1_3) (by simpa using hA2_3)
        (by rw [bv32_add_toNat_of_le (by omega)]; omega)
        (by rw [bv32_add_toNat_of_le (by omega)]; omega)
        (by rw [hDm2c]; dsimp only [restTop] at hMem2; fperm)
    have hAbiF3 : P384AbiPreserved stF0.data.regs st3.data.regs :=
      hAbiF2.trans (hAbi2c.trans hAbi3)
    have hSp3 : st3.data.regs.X2 = spB := (hAbiF3 .sp rfl).trans hSpF0
    -- Merge `spB + 824..968` back into `jacSep (spB + 824)` so `spB + 824..872` is `fe12Sep`
    obtain ⟨tx1, ty1, tz1, hTmpM1⟩ := jacSep_merge_optAff (spB + 824#32) 1#32 (fe12OfNat rx)
      (fe12OfNat ry) wTmp11 (by rw [bv32_add_toNat_of_le (by omega)]; omega)
    rw [show (spB + 824#32) + 4#32 = spB + 828#32 by rw [BitVec.add_assoc]; rfl,
      show (spB + 824#32) + 100#32 = spB + 924#32 by rw [BitVec.add_assoc]; rfl] at hTmpM1
    -- Call 3: `fe_mul(spB + 1064, spB + 968, RO_ONE)` -> `x_norm = montMul rx 1`
    obtain ⟨st3c, hC3, hPc3c, hRa3c, hA0_4, hA1_4, hA2_4, hAbi3c, hDm3c⟩ :=
      p384Pure_then_call3 (tr :=
        [ (0x60090764#32, 4, .LUI .a2 (.int64 393361)),
          (0x60090768#32, 4, .ADDI .a2 .a2 (.int64 532)),
          (0x6009076c#32, 4, .ADDI .a0 .sp (.int64 1064)),
          (0x60090770#32, 2, .ADDI .a1 .sp (.int64 968)) ])
        (by decide +kernel) hPc3 (pcCall := 0x60090772#32) (target := PC_FE_MUL)
        (hi := 0) (lo := 264)
        (vA0 := st3.data.regs.X2 + 1064#32) (vA1 := st3.data.regs.X2 + 968#32)
        (vA2 := RO_ONE) rfl
    obtain ⟨roRest, hRoPOne⟩ := rodata_pull_P_ONE
    have hStk3 := stackSep_borrow spB 364 56 ws1 (by omega)
    have hRxVal : fe12Val (fe12OfNat rx) = rx :=
      fe12Val_fe12OfNat_of_lt (Nat.lt_trans hRxLt p384_lt_R384)
    obtain ⟨nMul, st4, ws4a, hMul, hPc4, _, hAbi4, hMem4⟩ :=
      fe_mul_p_spec (wsSp := fun i => ws1 (364 + i)) (old := xNorm) (a := fe12OfNat rx)
        (b := ONE_FE)
        (frame := stackSep (spB - BitVec.ofNat 32 (4 * 56)) 364 ws1 ⋆
          (fe12Sep ((spB + 968#32) + 48#32) (fe12OfNat ry) ⋆
          (jacSep (spB + 824#32) tx1 ty1 tz1 ⋆
          (jacSep (spB + 680#32) (fe12OfNat accPt.X) (fe12OfNat accPt.Y) (fe12OfNat accPt.Z) ⋆
          ((P384Region.word spB 1 wPad0).asSep ⋆ (affSep (spB + 4#32) qX qY ⋆
          (fe12Arr (spB + 100#32) 10 vals ⋆
          ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag)).asSep ⋆
          (affSep (spB + 584#32) gqX gqY ⋆ (affSep (spB + 1112#32) (fe12OfNat rNat) sFe ⋆
          ((P384Region.word (spB + 1208#32) 10 wSv).asSep ⋆ (roRest ⋆ frame))))))))))))
        hPc3c hRa3c (by decide) ((hAbi3c .sp rfl).trans hSp3) hSpBAl (by omega)
        (by simpa [hSp3] using hA0_4) (by simpa [hSp3] using hA1_4) hA2_4
        (by rw [bv32_add_toNat_of_le (by omega)]; omega)
        (bv32_add_align4 hSpBAl (by decide) (by omega))
        (by rw [bv32_add_toNat_of_le (by omega)]; omega)
        (by decide) (by decide) (by rw [hRxVal]; exact hRxLt) (by rw [fe12Val_ONE]; decide)
        (by
          rw [hDm3c]
          rw [show (420 : Nat) = 364 + 56 from rfl, hStk3, hRoPOne] at hMem3
          have hM3' : st3.data.dmem =⋆ jacSep (spB + 824#32) tx1 ty1 tz1 ⋆
              (affSep (spB + 968#32) (fe12OfNat rx) (fe12OfNat ry) ⋆
              (stackSep (spB - BitVec.ofNat 32 (4 * 56)) 364 ws1 ⋆
              (stackSep spB 56 (fun i => ws1 (364 + i)) ⋆
              (jacSep (spB + 680#32) (fe12OfNat accPt.X) (fe12OfNat accPt.Y) (fe12OfNat accPt.Z) ⋆
              ((P384Region.word spB 1 wPad0).asSep ⋆ (affSep (spB + 4#32) qX qY ⋆
              (fe12Arr (spB + 100#32) 10 vals ⋆
              ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag)).asSep ⋆
              (affSep (spB + 584#32) gqX gqY ⋆ (fe12Sep (spB + 1064#32) xNorm ⋆
              (affSep (spB + 1112#32) (fe12OfNat rNat) sFe ⋆
              ((P384Region.word (spB + 1208#32) 10 wSv).asSep ⋆
              (fe12Sep RO_P P_FE ⋆ (fe12Sep RO_ONE ONE_FE ⋆ (roRest ⋆ frame))))))))))))))) := by
            rw [← hTmpM1]
            fperm
          have hAffR : affSep (spB + 968#32) (fe12OfNat rx) (fe12OfNat ry) =
              fe12Sep (spB + 968#32) (fe12OfNat rx) ⋆
              fe12Sep ((spB + 968#32) + 48#32) (fe12OfNat ry) := rfl
          rw [hAffR] at hM3'
          fperm)
    rw [hRxVal, fe12Val_ONE] at hMem4
    let xNormNat := montMul rx 1
    let xNormFe : Fe12 := fe12OfNat xNormNat
    have hXNormVal : fe12Val xNormFe = xNormNat :=
      fe12Val_fe12OfNat_of_lt (Nat.lt_trans (montMul_lt _ _) p384_lt_R384)
    obtain ⟨ws4, hMem4'⟩ := stackSep_return (spB := spB) (nDrop := 364) (nUse := 56)
      (wsBot := ws1) (wsUse := ws4a) (by omega)
      (dmem := st4.data.dmem)
      (frame := fe12Sep (spB + 1064#32) xNormFe ⋆
        (affSep (spB + 968#32) (fe12OfNat rx) (fe12OfNat ry) ⋆
        (jacSep (spB + 824#32) tx1 ty1 tz1 ⋆
        (jacSep (spB + 680#32) (fe12OfNat accPt.X) (fe12OfNat accPt.Y) (fe12OfNat accPt.Z) ⋆
        ((P384Region.word spB 1 wPad0).asSep ⋆ (affSep (spB + 4#32) qX qY ⋆
        (fe12Arr (spB + 100#32) 10 vals ⋆
        ((P384Region.word (spB + 580#32) 1 (fun _ => gqTag)).asSep ⋆
        (affSep (spB + 584#32) gqX gqY ⋆ (affSep (spB + 1112#32) (fe12OfNat rNat) sFe ⋆
        ((P384Region.word (spB + 1208#32) 10 wSv).asSep ⋆ (P384RodataSep ⋆ frame))))))))))))
      (by
        have hAffR : affSep (spB + 968#32) (fe12OfNat rx) (fe12OfNat ry) =
            fe12Sep (spB + 968#32) (fe12OfNat rx) ⋆
            fe12Sep ((spB + 968#32) + 48#32) (fe12OfNat ry) := rfl
        rw [hRoPOne, hAffR]
        fperm)
    rw [show (364 + 56 : Nat) = 420 from rfl] at hMem4'
    have hAbiF4 : P384AbiPreserved stF0.data.regs st4.data.regs :=
      hAbiF3.trans (hAbi3c.trans hAbi4)
    obtain ⟨nTail, stF, wsSp', hTail, hPcF, hRaF, hA0F, hAbiF, hMemF⟩ :=
      verify_final_reduce_cmp (st0 := st0) (st4 := st4) (ws4 := ws4) (tx1 := tx1) (ty1 := ty1)
        (tz1 := tz1) (rx := rx) (ry := ry) (rNat := rNat) (frame := frame)
        hSp hSpAl hSpGe hRaAl hRLt hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hSv7 hSv8 hSv9 hPc4
        ((hAbiF4 .sp rfl).trans hSpF0) ((hAbiF4 .gp rfl).trans hGpF0)
        ((hAbiF4 .tp rfl).trans hTpF0) ((hAbiF4 .s9 rfl).trans hS9F0)
        ((hAbiF4 .s10 rfl).trans hS10F0) ((hAbiF4 .s11 rfl).trans hS11F0)
        (by dsimp only [spB, xNormFe, xNormNat] at hMem4' ⊢; exact hMem4')
    exact ⟨_, stF, wsSp',
      (((((hC1.trans hJ).trans hLw).trans hBr).trans (hC2.trans hCp)).trans
        (hC3.trans hMul)).trans hTail,
      hPcF, hRaF, hA0F, hAbiF, hMemF⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
