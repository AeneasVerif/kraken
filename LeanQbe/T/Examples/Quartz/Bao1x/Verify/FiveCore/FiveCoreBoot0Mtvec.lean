/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0RealEnv

/-!
# Whole-ROM `mtvec` Preservation Theorem (`FiveCoreBoot0Mtvec`)

Proves `boot0StepsAvoids_preserves_mtvec`: any `Boot0StepsAvoids` trace on `bao1x-boot0.img`
that avoids the ONLY two `mtvec` CSR-write PCs in the entire `93,296`-byte ROM (`0x6000_0450` and
`0x6000_3684`) preserves `st.mach.data.csrs.mtvec` identically across arbitrarily many steps.

Built directly on `Boot0CfgStepCases.boot0Step_step_cases`, `decode16_classify`,
`decode32_classify`, and a pure-GMP 12-bank scan over `boot0Bank00..boot0Bank11`.
Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero overrides).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

private def mtSlotOk (off w : Nat) : Bool :=
  match Nat.beq (Nat.mod w 128) 0x73 with
  | false => true
  | true =>
    match Nat.beq (Nat.div w 0x100000) 0x305 with
    | false => true
    | true =>
      match Nat.beq off 0x0450 with
      | true => true
      | false => Nat.beq off 0x3684

private def mtAnd (a b : Bool) : Bool :=
  match a with
  | false => false
  | true => b

private theorem mtAnd_elim {a b : Bool} (h : mtAnd a b = true) : a = true ∧ b = true := by
  cases a
  · cases h
  · exact ⟨rfl, h⟩

private def mtCheck4 (off q : Nat) : Bool :=
  let q1 := Nat.div q 65536
  let q2 := Nat.div q1 65536
  mtAnd (mtSlotOk off (Nat.mod q 0x100000000))
    (mtAnd (mtSlotOk (Nat.add off 2) (Nat.mod q1 0x100000000))
      (mtAnd (mtSlotOk (Nat.add off 4) (Nat.mod q2 0x100000000))
        (mtSlotOk (Nat.add off 6) (Nat.mod (Nat.div q2 65536) 0x100000000))))

private def mtCheck16 (off q : Nat) : Bool :=
  let q1 := Nat.div q 0x10000000000000000
  let q2 := Nat.div q1 0x10000000000000000
  mtAnd (mtCheck4 off q)
    (mtAnd (mtCheck4 (Nat.add off 8) q1)
      (mtAnd (mtCheck4 (Nat.add off 16) q2)
        (mtCheck4 (Nat.add off 24) (Nat.div q2 0x10000000000000000))))

private noncomputable def mtGetRomChunk (cIdx : Nat) : Nat :=
  let b := match Nat.div cIdx 64 with
    | 0 => boot0Bank00 | 1 => boot0Bank01 | 2 => boot0Bank02 | 3 => boot0Bank03
    | 4 => boot0Bank04 | 5 => boot0Bank05 | 6 => boot0Bank06 | 7 => boot0Bank07
    | 8 => boot0Bank08 | 9 => boot0Bank09 | 10 => boot0Bank10 | 11 => boot0Bank11
    | _ => .zero
  treeGet3 b (Nat.mod cIdx 64)

private noncomputable def mtScanChunk (cIdx c0 c1 : Nat) : Bool :=
  let base := Nat.mul cIdx 128
  let c0_1 := Nat.div c0 cPow256
  let q0 := Nat.add (Nat.mod c0 cPow256) (Nat.mul (Nat.mod c0_1 65536) cPow256)
  let c0_2 := Nat.div c0_1 cPow256
  let q1 := Nat.add (Nat.mod c0_1 cPow256) (Nat.mul (Nat.mod c0_2 65536) cPow256)
  let c0_3 := Nat.div c0_2 cPow256
  let q2 := Nat.add (Nat.mod c0_2 cPow256) (Nat.mul (Nat.mod c0_3 65536) cPow256)
  let q3 := Nat.add (Nat.mod c0_3 cPow256) (Nat.mul (Nat.mod c1 65536) cPow256)
  mtAnd (mtCheck16 base q0)
    (mtAnd (mtCheck16 (Nat.add base 32) q1)
      (mtAnd (mtCheck16 (Nat.add base 64) q2)
        (mtCheck16 (Nat.add base 96) q3)))

private def mtIsLeaf : ChunkTree4 → Bool
  | .node4 _ _ _ _ => false
  | _ => true

private noncomputable def mtScanGroup4 (g : ChunkTree4) (ci : Nat) : Bool :=
  match g with
  | .zero => true
  | .leaf _ => false
  | .node4 l0 l1 l2 l3 =>
    match mtIsLeaf l0, mtIsLeaf l1, mtIsLeaf l2, mtIsLeaf l3 with
    | true, true, true, true =>
      let v0 := match l0 with | .leaf v => v | _ => 0
      let v1 := match l1 with | .leaf v => v | _ => 0
      let v2 := match l2 with | .leaf v => v | _ => 0
      let v3 := match l3 with | .leaf v => v | _ => 0
      mtAnd (mtScanChunk ci v0 v1)
        (mtAnd (mtScanChunk (Nat.add ci 1) v1 v2)
          (mtAnd (mtScanChunk (Nat.add ci 2) v2 v3)
            (mtScanChunk (Nat.add ci 3) v3 (mtGetRomChunk (Nat.add ci 4)))))
    | _, _, _, _ => false

private noncomputable def mtScanSub16 (t : ChunkTree4) (baseCIdx : Nat) : Bool :=
  match t with
  | .zero => true
  | .leaf _ => false
  | .node4 g0 g1 g2 g3 =>
    mtAnd (mtScanGroup4 g0 baseCIdx)
      (mtAnd (mtScanGroup4 g1 (Nat.add baseCIdx 4))
        (mtAnd (mtScanGroup4 g2 (Nat.add baseCIdx 8))
          (mtScanGroup4 g3 (Nat.add baseCIdx 12))))

private noncomputable def mtScanBank (bankTree : ChunkTree4) (bankIdx : Nat) : Bool :=
  match bankTree with
  | .zero => true
  | .leaf _ => false
  | .node4 s0 s1 s2 s3 =>
    let baseC := Nat.mul bankIdx 64
    mtAnd (mtScanSub16 s0 baseC)
      (mtAnd (mtScanSub16 s1 (Nat.add baseC 16))
        (mtAnd (mtScanSub16 s2 (Nat.add baseC 32))
          (mtScanSub16 s3 (Nat.add baseC 48))))

private theorem mtBank00_ok : mtScanBank boot0Bank00 0  = true := Eq.refl true
private theorem mtBank01_ok : mtScanBank boot0Bank01 1  = true := Eq.refl true
private theorem mtBank02_ok : mtScanBank boot0Bank02 2  = true := Eq.refl true
private theorem mtBank03_ok : mtScanBank boot0Bank03 3  = true := Eq.refl true
private theorem mtBank04_ok : mtScanBank boot0Bank04 4  = true := Eq.refl true
private theorem mtBank05_ok : mtScanBank boot0Bank05 5  = true := Eq.refl true
private theorem mtBank06_ok : mtScanBank boot0Bank06 6  = true := Eq.refl true
private theorem mtBank07_ok : mtScanBank boot0Bank07 7  = true := Eq.refl true
private theorem mtBank08_ok : mtScanBank boot0Bank08 8  = true := Eq.refl true
private theorem mtBank09_ok : mtScanBank boot0Bank09 9  = true := Eq.refl true
private theorem mtBank10_ok : mtScanBank boot0Bank10 10 = true := Eq.refl true
private theorem mtBank11_ok : mtScanBank boot0Bank11 11 = true := Eq.refl true

private theorem mt_get_zero (d i : Nat) : ChunkTree4.get d .zero i = 0 := by
  cases d <;> rfl

private def mtLeafVal : ChunkTree4 → Nat
  | .leaf v => v
  | _ => 0

private theorem mt_get_leaf0 (t : ChunkTree4) (hL : mtIsLeaf t = true) (j : Nat) :
    ChunkTree4.get 0 t j = mtLeafVal t := by
  cases t with
  | zero => rfl
  | leaf _ => rfl
  | node4 _ _ _ _ => cases hL

private theorem mt_get_node4 (d : Nat) (t0 t1 t2 t3 : ChunkTree4) (i : Nat) :
    ChunkTree4.get (d + 1) (.node4 t0 t1 t2 t3) i =
      let k := (i / 4 ^ d) % 4
      if k = 0 then t0.get d i
      else if k = 1 then t1.get d i
      else if k = 2 then t2.get d i
      else t3.get d i := by
  have hS : i >>> (2 * d) = i / 4 ^ d := by
    rw [Nat.shiftRight_eq_div_pow, show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
  have hA : (i >>> (2 * d)) &&& 3 = (i / 4 ^ d) % 4 := by
    rw [hS, Nat.and_two_pow_sub_one_eq_mod _ 2]
  change (let q := (i >>> (2 * d)) &&& 3
    if (q == 0) = true then t0.get d i
    else if (q == 1) = true then t1.get d i
    else if (q == 2) = true then t2.get d i
    else t3.get d i) = _
  dsimp only; rw [hA]
  have hLt : (i / 4 ^ d) % 4 < 4 := Nat.mod_lt _ (by decide)
  match (i / 4 ^ d) % 4, hLt with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem mt_get_mod64 : ∀ (d : Nat) (t : ChunkTree4) (i : Nat), d ≤ 3 →
    t.get d (i % 64) = t.get d i
  | _, .zero, _, _ => by rw [mt_get_zero, mt_get_zero]
  | _, .leaf _, _, _ => by cases ‹Nat› <;> rfl
  | 0, .node4 _ _ _ _, _, _ => rfl
  | d + 1, .node4 t0 t1 t2 t3, i, hd => by
    rw [mt_get_node4, mt_get_node4]
    have hMod : ((i % 64) / 4 ^ d) % 4 = (i / 4 ^ d) % 4 := by
      match d, hd with
      | 0, _ => simp
      | 1, _ => simp; omega
      | 2, _ => simp; omega
    dsimp only; rw [hMod]
    split
    · exact mt_get_mod64 d t0 i (by omega)
    · split
      · exact mt_get_mod64 d t1 i (by omega)
      · split
        · exact mt_get_mod64 d t2 i (by omega)
        · exact mt_get_mod64 d t3 i (by omega)

private theorem mt_leaf4_true {a b c d r : Bool}
    (h : (match a, b, c, d with | true, true, true, true => r | _, _, _, _ => false) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ r = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp at h ⊢; exact h

private theorem mt_match_true {b c : Bool}
    (h : mtAnd b c = true) : b = true ∧ c = true := mtAnd_elim h

private theorem mt_treeGet3_eq (b : ChunkTree4) (bankIdx : Nat) (hOk : mtScanBank b bankIdx = true)
    (j : Nat) : treeGet3 b (j % 64) = b.get 3 j := by
  rw [← mt_get_mod64 3 b j (by decide)]
  generalize j % 64 = k
  cases b with
  | zero => rfl
  | leaf _ => cases hOk
  | node4 s0 s1 s2 s3 =>
    unfold mtScanBank at hOk; dsimp only at hOk
    obtain ⟨hs0, hOk1⟩ := mt_match_true hOk
    obtain ⟨hs1, hOk2⟩ := mt_match_true hOk1
    obtain ⟨hs2, hs3⟩ := mt_match_true hOk2
    have hSub : ∀ s bc, mtScanSub16 s bc = true →
        (match s with
         | .zero => 0
         | .leaf v => v
         | .node4 b0 b1 b2 b3 =>
           let t2 := match Nat.mod (Nat.div k 4) 4 with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
           match t2 with
           | .zero => 0
           | .leaf v => v
           | .node4 c0 c1 c2 c3 =>
             match (match Nat.mod k 4 with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3) with
             | .leaf v => v | _ => 0) = s.get 2 k := by
      intro s bc hs
      cases s with
      | zero => rfl
      | leaf _ => cases hs
      | node4 g0 g1 g2 g3 =>
        unfold mtScanSub16 at hs; dsimp only at hs
        obtain ⟨hg0, hs1'⟩ := mt_match_true hs
        obtain ⟨hg1, hs2'⟩ := mt_match_true hs1'
        obtain ⟨hg2, hg3⟩ := mt_match_true hs2'
        have hGrp : ∀ g ci, mtScanGroup4 g ci = true →
            (match g with
             | .zero => 0
             | .leaf v => v
             | .node4 c0 c1 c2 c3 =>
               match (match Nat.mod k 4 with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3) with
               | .leaf v => v | _ => 0) = g.get 1 k := by
          intro g ci hg
          cases g with
          | zero => rfl
          | leaf _ => cases hg
          | node4 l0 l1 l2 l3 =>
            unfold mtScanGroup4 at hg; dsimp only at hg
            obtain ⟨hl0, hl1, hl2, hl3, _⟩ := mt_leaf4_true hg
            rw [mt_get_node4]; dsimp only
            have h0 : (k / 4 ^ 0) % 4 = k % 4 := by simp
            rw [h0]
            have hCases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
            change (match (match k % 4 with | 0 => l0 | 1 => l1 | 2 => l2 | _ => l3) with
              | .leaf v => v | _ => 0) = _
            rcases hCases with h | h | h | h
            · simp only [h, ↓reduceIte]
              simpa [mtLeafVal] using (mt_get_leaf0 l0 hl0 k).symm
            · simp only [h, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
              simpa [mtLeafVal] using (mt_get_leaf0 l1 hl1 k).symm
            · simp only [h, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
              simpa [mtLeafVal] using (mt_get_leaf0 l2 hl2 k).symm
            · simp only [h, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
                show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
              simpa [mtLeafVal] using (mt_get_leaf0 l3 hl3 k).symm
        rw [mt_get_node4]; dsimp only
        have h1 : (k / 4 ^ 1) % 4 = (k / 4) % 4 := rfl
        rw [h1]
        have hCases :
            (k / 4) % 4 = 0 ∨ (k / 4) % 4 = 1 ∨ (k / 4) % 4 = 2 ∨ (k / 4) % 4 = 3 := by omega
        have hMod : Nat.mod (Nat.div k 4) 4 = (k / 4) % 4 := rfl
        rw [hMod]
        rcases hCases with h | h | h | h
        · rw [h]; simp only [↓reduceIte]; exact hGrp g0 bc hg0
        · rw [h]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; exact hGrp g1 _ hg1
        · rw [h]; simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
          exact hGrp g2 _ hg2
        · rw [h]; simp only [show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
            show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
          exact hGrp g3 _ hg3
    unfold treeGet3; dsimp only
    rw [mt_get_node4]; dsimp only
    have h2 : (k / 4 ^ 2) % 4 = (k / 16) % 4 := rfl
    rw [h2]
    have hCases :
        (k / 16) % 4 = 0 ∨ (k / 16) % 4 = 1 ∨ (k / 16) % 4 = 2 ∨ (k / 16) % 4 = 3 := by omega
    have hMod : Nat.mod (Nat.div k 16) 4 = (k / 16) % 4 := rfl
    rw [hMod]
    rcases hCases with h | h | h | h
    · rw [h]; simp only [↓reduceIte]; exact hSub s0 _ hs0
    · rw [h]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; exact hSub s1 _ hs1
    · rw [h]; simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
      exact hSub s2 _ hs2
    · rw [h]; simp only [show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
        show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
      exact hSub s3 _ hs3

private theorem mt_chunkTree_bank_get (bankIdx cIdx : Nat)
    (hDiv : cIdx / 64 = bankIdx) (hB : bankIdx < 16) :
    (match bankIdx with
     | 0 => boot0Bank00 | 1 => boot0Bank01 | 2 => boot0Bank02 | 3 => boot0Bank03
     | 4 => boot0Bank04 | 5 => boot0Bank05 | 6 => boot0Bank06 | 7 => boot0Bank07
     | 8 => boot0Bank08 | 9 => boot0Bank09 | 10 => boot0Bank10 | 11 => boot0Bank11
     | _ => .zero).get 3 cIdx = boot0ChunkTree.get 5 cIdx := by
  unfold boot0ChunkTree
  rw [mt_get_node4]
  have hQ1 : (cIdx / 4 ^ 4) % 4 = bankIdx / 4 := by
    have : 4 ^ 4 = 256 := rfl; rw [this]; omega
  have hQ2 : (cIdx / 4 ^ 3) % 4 = bankIdx % 4 := by
    have : 4 ^ 3 = 64 := rfl; rw [this]; omega
  dsimp only; rw [hQ1]
  match bankIdx, hB with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ =>
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
      show (2 : Nat) ≠ 1 by decide]
    rw [mt_get_node4]; dsimp only; rw [hQ2]
    simp
  | 12, _ | 13, _ | 14, _ | 15, _ =>
    simp only [↓reduceIte, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
      show (3 : Nat) ≠ 2 by decide]
    rw [mt_get_node4]; dsimp only; rw [hQ2]
    simp [boot0Bank12, boot0Bank13, boot0Bank14, boot0Bank15]
  | _ + 16, h => omega

private theorem mtGetRomChunk_eq (cIdx : Nat) (hLt : cIdx < 1024) :
    mtGetRomChunk cIdx = boot0ChunkTree.get 5 cIdx := by
  unfold mtGetRomChunk
  have hB : cIdx / 64 < 16 := by omega
  change treeGet3 (match cIdx / 64 with
    | 0 => boot0Bank00 | 1 => boot0Bank01 | 2 => boot0Bank02 | 3 => boot0Bank03
    | 4 => boot0Bank04 | 5 => boot0Bank05 | 6 => boot0Bank06 | 7 => boot0Bank07
    | 8 => boot0Bank08 | 9 => boot0Bank09 | 10 => boot0Bank10 | 11 => boot0Bank11
    | _ => .zero) (cIdx % 64) = boot0ChunkTree.get 5 cIdx
  match hDiv : cIdx / 64, hB with
  | 0, _ =>
    change treeGet3 boot0Bank00 (cIdx % 64) = _
    rw [mt_treeGet3_eq _ 0 mtBank00_ok]; exact mt_chunkTree_bank_get 0 cIdx hDiv (by decide)
  | 1, _ =>
    change treeGet3 boot0Bank01 (cIdx % 64) = _
    rw [mt_treeGet3_eq _ 1 mtBank01_ok]; exact mt_chunkTree_bank_get 1 cIdx hDiv (by decide)
  | 2, _ =>
    change treeGet3 boot0Bank02 (cIdx % 64) = _
    rw [mt_treeGet3_eq _ 2 mtBank02_ok]; exact mt_chunkTree_bank_get 2 cIdx hDiv (by decide)
  | 3, _ =>
    change treeGet3 boot0Bank03 (cIdx % 64) = _
    rw [mt_treeGet3_eq _ 3 mtBank03_ok]; exact mt_chunkTree_bank_get 3 cIdx hDiv (by decide)
  | 4, _ =>
    change treeGet3 boot0Bank04 (cIdx % 64) = _
    rw [mt_treeGet3_eq _ 4 mtBank04_ok]; exact mt_chunkTree_bank_get 4 cIdx hDiv (by decide)
  | 5, _ =>
    change treeGet3 boot0Bank05 (cIdx % 64) = _
    rw [mt_treeGet3_eq _ 5 mtBank05_ok]; exact mt_chunkTree_bank_get 5 cIdx hDiv (by decide)
  | 6, _ =>
    change treeGet3 boot0Bank06 (cIdx % 64) = _
    rw [mt_treeGet3_eq _ 6 mtBank06_ok]; exact mt_chunkTree_bank_get 6 cIdx hDiv (by decide)
  | 7, _ =>
    change treeGet3 boot0Bank07 (cIdx % 64) = _
    rw [mt_treeGet3_eq _ 7 mtBank07_ok]; exact mt_chunkTree_bank_get 7 cIdx hDiv (by decide)
  | 8, _ =>
    change treeGet3 boot0Bank08 (cIdx % 64) = _
    rw [mt_treeGet3_eq _ 8 mtBank08_ok]; exact mt_chunkTree_bank_get 8 cIdx hDiv (by decide)
  | 9, _ =>
    change treeGet3 boot0Bank09 (cIdx % 64) = _
    rw [mt_treeGet3_eq _ 9 mtBank09_ok]; exact mt_chunkTree_bank_get 9 cIdx hDiv (by decide)
  | 10, _ =>
    change treeGet3 boot0Bank10 (cIdx % 64) = _
    rw [mt_treeGet3_eq _ 10 mtBank10_ok]; exact mt_chunkTree_bank_get 10 cIdx hDiv (by decide)
  | 11, _ =>
    change treeGet3 boot0Bank11 (cIdx % 64) = _
    rw [mt_treeGet3_eq _ 11 mtBank11_ok]; exact mt_chunkTree_bank_get 11 cIdx hDiv (by decide)
  | 12, _ =>
    change treeGet3 .zero (cIdx % 64) = _
    rw [← mt_chunkTree_bank_get 12 cIdx hDiv (by decide)]; rfl
  | 13, _ =>
    change treeGet3 .zero (cIdx % 64) = _
    rw [← mt_chunkTree_bank_get 13 cIdx hDiv (by decide)]; rfl
  | 14, _ =>
    change treeGet3 .zero (cIdx % 64) = _
    rw [← mt_chunkTree_bank_get 14 cIdx hDiv (by decide)]; rfl
  | 15, _ =>
    change treeGet3 .zero (cIdx % 64) = _
    rw [← mt_chunkTree_bank_get 15 cIdx hDiv (by decide)]; rfl
  | _ + 16, h => omega

private theorem mt_check16_zero (off : Nat) : mtCheck16 off 0 = true := rfl

private theorem mt_slotOk_of_mod128_zero (off w : Nat) (h : w % 128 = 0) :
    mtSlotOk off w = true := by
  unfold mtSlotOk; change (match Nat.beq (w % 128) 0x73 with | false => true | true => _) = true
  rw [h]

private theorem mt_check4_of_all (off q : Nat)
    (h : ∀ j < 4, ((q / 2 ^ (16 * j)) % 0x100000000) % 128 = 0) : mtCheck4 off q = true := by
  unfold mtCheck4
  have h0 : mtSlotOk off (q % 0x100000000) = true :=
    mt_slotOk_of_mod128_zero _ _ (by simpa using h 0 (by decide))
  have h1 : mtSlotOk (off + 2) ((q / 65536) % 0x100000000) = true :=
    mt_slotOk_of_mod128_zero _ _ (by simpa using h 1 (by decide))
  have h2 : mtSlotOk (off + 4) (((q / 65536) / 65536) % 0x100000000) = true := by
    rw [Nat.div_div_eq_div_mul]; exact mt_slotOk_of_mod128_zero _ _ (by simpa using h 2 (by decide))
  have h3 : mtSlotOk (off + 6) ((((q / 65536) / 65536) / 65536) % 0x100000000) = true := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    exact mt_slotOk_of_mod128_zero _ _ (by simpa using h 3 (by decide))
  change mtAnd (mtSlotOk off (q % 0x100000000))
    (mtAnd (mtSlotOk (off + 2) ((q / 65536) % 0x100000000))
      (mtAnd (mtSlotOk (off + 4) (((q / 65536) / 65536) % 0x100000000))
        (mtSlotOk (off + 6) ((((q / 65536) / 65536) / 65536) % 0x100000000)))) = true
  rw [h0, h1, h2, h3]; rfl

private theorem mt_div_pow_chain (q a b : Nat) : (q / 2 ^ a) / 2 ^ b = q / 2 ^ (a + b) := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem mt_check16_of_all (off q : Nat)
    (h : ∀ j < 16, ((q / 2 ^ (16 * j)) % 0x100000000) % 128 = 0) : mtCheck16 off q = true := by
  unfold mtCheck16
  have h64 : (0x10000000000000000 : Nat) = 2 ^ 64 := rfl
  have h0 : mtCheck4 off q = true := mt_check4_of_all off q (fun j hj => h j (by omega))
  have h1 : mtCheck4 (off + 8) (q / 0x10000000000000000) = true :=
    mt_check4_of_all _ _ (fun j hj => by
      rw [h64, mt_div_pow_chain, show 64 + 16 * j = 16 * (j + 4) by omega]
      exact h (j + 4) (by omega))
  have h2 : mtCheck4 (off + 16) ((q / 0x10000000000000000) / 0x10000000000000000) = true :=
    mt_check4_of_all _ _ (fun j hj => by
      rw [h64, mt_div_pow_chain, mt_div_pow_chain, show 64 + (64 + 16 * j) = 16 * (j + 8) by omega]
      exact h (j + 8) (by omega))
  have h3 :
      mtCheck4 (off + 24)
        (((q / 0x10000000000000000) / 0x10000000000000000) / 0x10000000000000000) = true :=
    mt_check4_of_all _ _ (fun j hj => by
      rw [h64, mt_div_pow_chain, mt_div_pow_chain, mt_div_pow_chain,
          show 64 + (64 + (64 + 16 * j)) = 16 * (j + 12) by omega]
      exact h (j + 12) (by omega))
  change mtAnd (mtCheck4 off q)
    (mtAnd (mtCheck4 (off + 8) (q / 0x10000000000000000))
      (mtAnd (mtCheck4 (off + 16) ((q / 0x10000000000000000) / 0x10000000000000000))
        (mtCheck4 (off + 24)
          (((q / 0x10000000000000000) / 0x10000000000000000) / 0x10000000000000000)))) = true
  rw [h0, h1, h2, h3]; rfl

private theorem mt_cPow256_eq : cPow256 = 2 ^ 256 := by
  have h64 : (2 : Nat) ^ 64 = 0x10000000000000000 := rfl
  have h128 : (2 : Nat) ^ 128 = 0x10000000000000000 * 0x10000000000000000 := by
    rw [show (128 : Nat) = 64 + 64 from rfl, Nat.pow_add, h64]
  rw [show (256 : Nat) = 128 + 128 from rfl, Nat.pow_add, h128]; rfl

private theorem mt_scanChunk_zero (ci c1 : Nat) : mtScanChunk ci 0 c1 = true := by
  unfold mtScanChunk; dsimp only
  have hZ1 : Nat.div 0 cPow256 = 0 := Nat.zero_div _
  have hZ2 : Nat.mod 0 cPow256 = 0 := Nat.zero_mod _
  have hZ3 : Nat.mod 0 65536 = 0 := rfl
  have hZ4 : Nat.mul 0 cPow256 = 0 := Nat.zero_mul _
  have hZ5 : Nat.add 0 0 = 0 := rfl
  rw [hZ1, hZ1, hZ1, hZ2, hZ3, hZ4, hZ5, mt_check16_zero, mt_check16_zero, mt_check16_zero]
  have hAnd : ∀ b, mtAnd true b = b := fun _ => rfl
  rw [hAnd, hAnd, hAnd]
  have hQ : Nat.add 0 (Nat.mul (Nat.mod c1 65536) cPow256) = (c1 % 65536) * cPow256 :=
    Nat.zero_add _
  rw [hQ]
  refine mt_check16_of_all _ _ (fun j hj => ?_)
  have hP : cPow256 = 2 ^ (16 * j) * (2 ^ (256 - 16 * j - 7) * 128) := by
    rw [show (128 : Nat) = 2 ^ 7 from rfl, ← Nat.pow_add, ← Nat.pow_add,
        show 16 * j + (256 - 16 * j - 7 + 7) = 256 by omega]; exact mt_cPow256_eq
  rw [hP, ← Nat.mul_assoc, Nat.mul_comm (c1 % 65536), Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
      Nat.mod_mod_of_dvd _ (⟨33554432, rfl⟩ : 128 ∣ 0x100000000)]
  exact Nat.dvd_iff_mod_eq_zero.mp ⟨(c1 % 65536) * 2 ^ (256 - 16 * j - 7), by
    rw [Nat.mul_comm 128, Nat.mul_assoc]⟩

private theorem mt_group4_elim (romGet : Nat → Nat)
    (hRom : ∀ c < 1024, mtGetRomChunk c = romGet c)
    (g : ChunkTree4) (ci i : Nat)
    (hOk : mtScanGroup4 g ci = true) (hLo : ci ≤ i) (hHi : i < ci + 4) (hCiLt : ci + 4 < 1024)
    (hSelf : ∀ k < 4, g.get 1 (ci + k) = romGet (ci + k))
    (hAligned : ci % 4 = 0) :
    mtScanChunk i (romGet i) (romGet (i + 1)) = true := by
  cases g with
  | zero =>
    have h0 := hSelf (i - ci) (by omega)
    rw [mt_get_zero, show ci + (i - ci) = i by omega] at h0
    rw [← h0]; exact mt_scanChunk_zero i _
  | leaf _ => cases hOk
  | node4 l0 l1 l2 l3 =>
    unfold mtScanGroup4 at hOk; dsimp only at hOk
    obtain ⟨hl0, hl1, hl2, hl3, hOk0⟩ := mt_leaf4_true hOk
    obtain ⟨hc0, hOk1⟩ := mt_match_true hOk0
    obtain ⟨hc1, hOk2⟩ := mt_match_true hOk1
    obtain ⟨hc2, hc3⟩ := mt_match_true hOk2
    have hv : ∀ k < 4, romGet (ci + k) =
        match (match k with | 0 => l0 | 1 => l1 | 2 => l2 | _ => l3) with
        | .leaf v => v | _ => 0 := fun k hk => by
      rw [← hSelf k hk, mt_get_node4]; dsimp only
      have hMod : ((ci + k) / 4 ^ 0) % 4 = k := by simp; omega
      rw [hMod]
      match k, hk with
      | 0, _ => simpa [mtLeafVal] using mt_get_leaf0 l0 hl0 _
      | 1, _ => simpa [mtLeafVal] using mt_get_leaf0 l1 hl1 _
      | 2, _ => simpa [mtLeafVal] using mt_get_leaf0 l2 hl2 _
      | 3, _ => simpa [mtLeafVal] using mt_get_leaf0 l3 hl3 _
    have hv0 : romGet ci = match l0 with | .leaf v => v | _ => 0 := by
      simpa [Nat.add_zero] using hv 0 (by decide)
    have hOff : i = ci ∨ i = ci + 1 ∨ i = ci + 2 ∨ i = ci + 3 := by omega
    rcases hOff with rfl | rfl | rfl | rfl
    · rw [hv0, hv 1 (by decide)]; exact hc0
    · rw [hv 1 (by decide), show ci + 1 + 1 = ci + 2 by omega, hv 2 (by decide)]; exact hc1
    · rw [hv 2 (by decide), show ci + 2 + 1 = ci + 3 by omega, hv 3 (by decide)]; exact hc2
    · rw [hv 3 (by decide), show ci + 3 + 1 = ci + 4 by omega, ← hRom (ci + 4) hCiLt]; exact hc3

private theorem mt_sub16_elim (romGet : Nat → Nat)
    (hRom : ∀ c < 1024, mtGetRomChunk c = romGet c)
    (t : ChunkTree4) (baseC i : Nat)
    (hOk : mtScanSub16 t baseC = true) (hLo : baseC ≤ i) (hHi : i < baseC + 16)
    (hBLt : baseC + 16 < 1024)
    (hSelf : ∀ k < 16, t.get 2 (baseC + k) = romGet (baseC + k))
    (hAligned : baseC % 16 = 0) :
    mtScanChunk i (romGet i) (romGet (i + 1)) = true := by
  cases t with
  | zero =>
    have h0 := hSelf (i - baseC) (by omega)
    rw [mt_get_zero, show baseC + (i - baseC) = i by omega] at h0
    rw [← h0]; exact mt_scanChunk_zero i _
  | leaf _ => cases hOk
  | node4 g0 g1 g2 g3 =>
    unfold mtScanSub16 at hOk; dsimp only at hOk
    obtain ⟨h0, hOk1⟩ := mt_match_true hOk
    obtain ⟨h1, hOk2⟩ := mt_match_true hOk1
    obtain ⟨h2, h3⟩ := mt_match_true hOk2
    have hSub : ∀ q < 4, ∀ k < 4,
        (match q with | 0 => g0 | 1 => g1 | 2 => g2 | _ => g3).get 1 (baseC + 4 * q + k) =
          romGet (baseC + 4 * q + k) := fun q hq k hk => by
      have hs := hSelf (4 * q + k) (by omega)
      rw [show baseC + (4 * q + k) = baseC + 4 * q + k by omega] at hs
      rw [← hs, mt_get_node4]; dsimp only
      have hMod : ((baseC + 4 * q + k) / 4 ^ 1) % 4 = q := by
        have : 4 ^ 1 = 4 := rfl; rw [this]; omega
      rw [hMod]
      match q, hq with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp
    by_cases c0 : i < baseC + 4
    · exact mt_group4_elim romGet hRom g0 baseC i h0 (by omega) c0 (by omega)
        (hSub 0 (by decide)) (by omega)
    by_cases c1 : i < baseC + 8
    · exact mt_group4_elim romGet hRom g1 (baseC + 4) i h1 (by omega) c1 (by omega)
        (hSub 1 (by decide)) (by omega)
    by_cases c2 : i < baseC + 12
    · exact mt_group4_elim romGet hRom g2 (baseC + 8) i h2 (by omega) c2 (by omega)
        (hSub 2 (by decide)) (by omega)
    exact mt_group4_elim romGet hRom g3 (baseC + 12) i h3 (by omega) (by omega) (by omega)
      (hSub 3 (by decide)) (by omega)

private theorem mt_bank_elim (romGet : Nat → Nat)
    (hRom : ∀ c < 1024, mtGetRomChunk c = romGet c)
    (b : ChunkTree4) (bankIdx i : Nat)
    (hOk : mtScanBank b bankIdx = true) (hLo : 64 * bankIdx ≤ i)
    (hHi : i < 64 * bankIdx + 64) (hBkLt : bankIdx < 12)
    (hSelf : ∀ k < 64, b.get 3 (64 * bankIdx + k) = romGet (64 * bankIdx + k)) :
    mtScanChunk i (romGet i) (romGet (i + 1)) = true := by
  cases b with
  | zero =>
    have h0 := hSelf (i - 64 * bankIdx) (by omega)
    rw [mt_get_zero, show 64 * bankIdx + (i - 64 * bankIdx) = i by omega] at h0
    rw [← h0]; exact mt_scanChunk_zero i _
  | leaf _ => cases hOk
  | node4 s0 s1 s2 s3 =>
    unfold mtScanBank at hOk; dsimp only at hOk
    have hMul : Nat.mul bankIdx 64 = 64 * bankIdx := Nat.mul_comm _ _
    rw [hMul] at hOk
    obtain ⟨h0, hOk1⟩ := mt_match_true hOk
    obtain ⟨h1, hOk2⟩ := mt_match_true hOk1
    obtain ⟨h2, h3⟩ := mt_match_true hOk2
    have hSub : ∀ q < 4, ∀ k < 16,
        (match q with | 0 => s0 | 1 => s1 | 2 => s2 | _ => s3).get 2 (64 * bankIdx + 16 * q + k) =
          romGet (64 * bankIdx + 16 * q + k) := fun q hq k hk => by
      have hs := hSelf (16 * q + k) (by omega)
      rw [show 64 * bankIdx + (16 * q + k) = 64 * bankIdx + 16 * q + k by omega] at hs
      rw [← hs, mt_get_node4]; dsimp only
      have hMod : ((64 * bankIdx + 16 * q + k) / 4 ^ 2) % 4 = q := by
        have : 4 ^ 2 = 16 := rfl; rw [this]; omega
      rw [hMod]
      match q, hq with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp
    by_cases c0 : i < 64 * bankIdx + 16
    · exact mt_sub16_elim romGet hRom s0 (64 * bankIdx) i h0 (by omega) c0 (by omega)
        (hSub 0 (by decide)) (by omega)
    by_cases c1 : i < 64 * bankIdx + 32
    · exact mt_sub16_elim romGet hRom s1 (64 * bankIdx + 16) i h1 (by omega) c1 (by omega)
        (hSub 1 (by decide)) (by omega)
    by_cases c2 : i < 64 * bankIdx + 48
    · exact mt_sub16_elim romGet hRom s2 (64 * bankIdx + 32) i h2 (by omega) c2 (by omega)
        (hSub 2 (by decide)) (by omega)
    exact mt_sub16_elim romGet hRom s3 (64 * bankIdx + 48) i h3 (by omega) (by omega) (by omega)
      (hSub 3 (by decide)) (by omega)

private theorem mt_scanChunk_all (cIdx : Nat) (hLt : cIdx < 768) :
    mtScanChunk cIdx (boot0ChunkTree.get 5 cIdx) (boot0ChunkTree.get 5 (cIdx + 1)) = true := by
  have hB : cIdx / 64 < 12 := by omega
  match hBk : cIdx / 64, hB with
  | 0, _ =>
    exact mt_bank_elim (boot0ChunkTree.get 5) mtGetRomChunk_eq boot0Bank00 0 cIdx mtBank00_ok
      (by omega) (by omega) (by decide)
      (fun k hk => mt_chunkTree_bank_get 0 (64 * 0 + k) (by omega) (by decide))
  | 1, _ =>
    exact mt_bank_elim (boot0ChunkTree.get 5) mtGetRomChunk_eq boot0Bank01 1 cIdx mtBank01_ok
      (by omega) (by omega) (by decide)
      (fun k hk => mt_chunkTree_bank_get 1 (64 * 1 + k) (by omega) (by decide))
  | 2, _ =>
    exact mt_bank_elim (boot0ChunkTree.get 5) mtGetRomChunk_eq boot0Bank02 2 cIdx mtBank02_ok
      (by omega) (by omega) (by decide)
      (fun k hk => mt_chunkTree_bank_get 2 (64 * 2 + k) (by omega) (by decide))
  | 3, _ =>
    exact mt_bank_elim (boot0ChunkTree.get 5) mtGetRomChunk_eq boot0Bank03 3 cIdx mtBank03_ok
      (by omega) (by omega) (by decide)
      (fun k hk => mt_chunkTree_bank_get 3 (64 * 3 + k) (by omega) (by decide))
  | 4, _ =>
    exact mt_bank_elim (boot0ChunkTree.get 5) mtGetRomChunk_eq boot0Bank04 4 cIdx mtBank04_ok
      (by omega) (by omega) (by decide)
      (fun k hk => mt_chunkTree_bank_get 4 (64 * 4 + k) (by omega) (by decide))
  | 5, _ =>
    exact mt_bank_elim (boot0ChunkTree.get 5) mtGetRomChunk_eq boot0Bank05 5 cIdx mtBank05_ok
      (by omega) (by omega) (by decide)
      (fun k hk => mt_chunkTree_bank_get 5 (64 * 5 + k) (by omega) (by decide))
  | 6, _ =>
    exact mt_bank_elim (boot0ChunkTree.get 5) mtGetRomChunk_eq boot0Bank06 6 cIdx mtBank06_ok
      (by omega) (by omega) (by decide)
      (fun k hk => mt_chunkTree_bank_get 6 (64 * 6 + k) (by omega) (by decide))
  | 7, _ =>
    exact mt_bank_elim (boot0ChunkTree.get 5) mtGetRomChunk_eq boot0Bank07 7 cIdx mtBank07_ok
      (by omega) (by omega) (by decide)
      (fun k hk => mt_chunkTree_bank_get 7 (64 * 7 + k) (by omega) (by decide))
  | 8, _ =>
    exact mt_bank_elim (boot0ChunkTree.get 5) mtGetRomChunk_eq boot0Bank08 8 cIdx mtBank08_ok
      (by omega) (by omega) (by decide)
      (fun k hk => mt_chunkTree_bank_get 8 (64 * 8 + k) (by omega) (by decide))
  | 9, _ =>
    exact mt_bank_elim (boot0ChunkTree.get 5) mtGetRomChunk_eq boot0Bank09 9 cIdx mtBank09_ok
      (by omega) (by omega) (by decide)
      (fun k hk => mt_chunkTree_bank_get 9 (64 * 9 + k) (by omega) (by decide))
  | 10, _ =>
    exact mt_bank_elim (boot0ChunkTree.get 5) mtGetRomChunk_eq boot0Bank10 10 cIdx mtBank10_ok
      (by omega) (by omega) (by decide)
      (fun k hk => mt_chunkTree_bank_get 10 (64 * 10 + k) (by omega) (by decide))
  | 11, _ =>
    exact mt_bank_elim (boot0ChunkTree.get 5) mtGetRomChunk_eq boot0Bank11 11 cIdx mtBank11_ok
      (by omega) (by omega) (by decide)
      (fun k hk => mt_chunkTree_bank_get 11 (64 * 11 + k) (by omega) (by decide))
  | _ + 12, h => omega

private theorem mt_check4_elim (off q j : Nat) (h : mtCheck4 off q = true) (hj : j < 4) :
    mtSlotOk (off + 2 * j) ((q / 2 ^ (16 * j)) % 0x100000000) = true := by
  unfold mtCheck4 at h; dsimp only at h
  obtain ⟨h0, h123⟩ := mt_match_true h
  obtain ⟨h1, h23⟩ := mt_match_true h123
  obtain ⟨h2, h3⟩ := mt_match_true h23
  match j, hj with
  | 0, _ => rw [Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.div_one]; exact h0
  | 1, _ =>
    rw [Nat.mul_one, show 2 ^ 16 = 65536 from rfl]
    exact (show mtSlotOk (off + 2) ((q / 65536) % 0x100000000) = true from h1)
  | 2, _ =>
    have h2' : mtSlotOk (off + 4) (((q / 65536) / 65536) % 0x100000000) = true := h2
    rw [Nat.div_div_eq_div_mul] at h2'; exact h2'
  | 3, _ =>
    have h3' : mtSlotOk (off + 6) ((((q / 65536) / 65536) / 65536) % 0x100000000) = true := h3
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul] at h3'; exact h3'

private theorem mt_check16_elim (off q j : Nat) (h : mtCheck16 off q = true) (hj : j < 16) :
    mtSlotOk (off + 2 * j) ((q / 2 ^ (16 * j)) % 0x100000000) = true := by
  unfold mtCheck16 at h; dsimp only at h
  have h64 : (0x10000000000000000 : Nat) = 2 ^ 64 := rfl
  obtain ⟨h0, h123⟩ := mt_match_true h
  obtain ⟨h1, h23⟩ := mt_match_true h123
  obtain ⟨h2, h3⟩ := mt_match_true h23
  by_cases c0 : j < 4
  · exact mt_check4_elim off q j h0 c0
  by_cases c1 : j < 8
  · have hm := mt_check4_elim (off + 8) (q / 0x10000000000000000) (j - 4) h1 (by omega)
    rw [show off + 8 + 2 * (j - 4) = off + 2 * j by omega, h64, mt_div_pow_chain,
        show 64 + 16 * (j - 4) = 16 * j by omega] at hm; exact hm
  by_cases c2 : j < 12
  · have hm := mt_check4_elim (off + 16)
      ((q / 0x10000000000000000) / 0x10000000000000000) (j - 8) h2 (by omega)
    rw [show off + 16 + 2 * (j - 8) = off + 2 * j by omega, h64, mt_div_pow_chain, mt_div_pow_chain,
        show 64 + (64 + 16 * (j - 8)) = 16 * j by omega] at hm; exact hm
  have hm := mt_check4_elim (off + 24)
    (((q / 0x10000000000000000) / 0x10000000000000000) / 0x10000000000000000) (j - 12) h3 (by omega)
  rw [show off + 24 + 2 * (j - 12) = off + 2 * j by omega, h64, mt_div_pow_chain, mt_div_pow_chain,
      mt_div_pow_chain, show 64 + (64 + (64 + 16 * (j - 12))) = 16 * j by omega] at hm
  exact hm

private theorem mt_byteAt_toNat (off : Nat) (h : off < bao1xBoot0Size) :
    (boot0ByteAt off).toNat = (boot0ChunkTree.get 5 (off / 128) / 2 ^ ((off % 128) * 8)) % 256 := by
  unfold boot0ByteAt; simp only [h, ↓reduceIte]
  rw [show off >>> 7 = off / 128 by rw [Nat.shiftRight_eq_div_pow],
      Nat.and_two_pow_sub_one_eq_mod off 7, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod _ 8]; simp

private theorem mt_combine_u8 (c s : Nat) :
    (c / 2 ^ s) % 256 + ((c / 2 ^ (s + 8)) % 256) * 256 = (c / 2 ^ s) % 65536 := by
  have hDiv : c / 2 ^ (s + 8) = (c / 2 ^ s) / 256 := by rw [Nat.pow_add, Nat.div_div_eq_div_mul]
  rw [hDiv]; generalize c / 2 ^ s = q
  have h1 : (q % 65536) % 256 = q % 256 := Nat.mod_mod_of_dvd q (by decide : 256 ∣ 65536)
  have h2 : (q % 65536) / 256 = (q / 256) % 256 := by
    have : (65536 : Nat) = 256 * 256 := rfl; rw [this, Nat.mod_mul_right_div_self]
  omega

private theorem mt_combine_u16 (c s : Nat) :
    (c / 2 ^ s) % 65536 + ((c / 2 ^ (s + 16)) % 65536) * 65536 = (c / 2 ^ s) % 0x100000000 := by
  have hDiv : c / 2 ^ (s + 16) = (c / 2 ^ s) / 65536 := by rw [Nat.pow_add, Nat.div_div_eq_div_mul]
  rw [hDiv]; generalize c / 2 ^ s = q
  have h1 : (q % 0x100000000) % 65536 = q % 65536 :=
    Nat.mod_mod_of_dvd q (by decide : 65536 ∣ 0x100000000)
  have h2 : (q % 0x100000000) / 65536 = (q / 65536) % 65536 := by
    have : (0x100000000 : Nat) = 65536 * 65536 := rfl; rw [this, Nat.mod_mul_right_div_self]
  omega

private theorem mt_u16At_toNat (off : Nat) (hOff : off + 2 ≤ bao1xBoot0Size) (hEven : off % 2 = 0) :
    (boot0U16At off).toNat =
      (boot0ChunkTree.get 5 (off / 128) / 2 ^ ((off % 128) * 8)) % 65536 := by
  unfold boot0U16At; rw [BitVec.toNat_append]
  have h0 := mt_byteAt_toNat off (by omega)
  have h1 := mt_byteAt_toNat (off + 1) (by omega)
  rw [show (off + 1) / 128 = off / 128 by omega,
      show (off + 1) % 128 = off % 128 + 1 by omega] at h1
  have hb : ∀ k, (boot0ByteAt k).toBitVec.toNat = (boot0ByteAt k).toNat := fun _ => rfl
  rw [hb, hb, h0, h1, or_shiftLeft_eq_add _ _ 8 (Nat.mod_lt _ (by decide)),
      show (off % 128 + 1) * 8 = (off % 128) * 8 + 8 by omega]
  exact mt_combine_u8 _ _

private theorem mt_q_window (a b j : Nat) (hj : j < 16) :
    (((a % cPow256 + (b % 65536) * cPow256) / 2 ^ (16 * j)) % 0x100000000) =
      if j < 15 then (a / 2 ^ (16 * j)) % 0x100000000
      else (a / 2 ^ 240) % 65536 + (b % 65536) * 65536 := by
  have hP256 : cPow256 = 2 ^ 256 := mt_cPow256_eq
  rw [hP256]
  have hSplit : (2 : Nat) ^ 256 = 2 ^ (16 * j) * 2 ^ (256 - 16 * j) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hDiv : (a % 2 ^ 256 + (b % 65536) * 2 ^ 256) / 2 ^ (16 * j) =
      (a % 2 ^ 256) / 2 ^ (16 * j) + (b % 65536) * 2 ^ (256 - 16 * j) := by
    rw [hSplit, show (b % 65536) * (2 ^ (16 * j) * 2 ^ (256 - 16 * j)) =
        (b % 65536) * 2 ^ (256 - 16 * j) * 2 ^ (16 * j) by
          rw [Nat.mul_comm (2 ^ (16 * j)), ← Nat.mul_assoc],
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
  rw [hDiv]
  by_cases h15 : j < 15
  · rw [ite_eq_left h15]
    have hDvd : 0x100000000 ∣ 2 ^ (256 - 16 * j) := by
      rw [show (0x100000000 : Nat) = 2 ^ 32 from rfl]
      exact Nat.pow_dvd_pow 2 (by omega)
    rcases hDvd with ⟨q, hq⟩
    rw [hq, show (b % 65536) * (0x100000000 * q) = (b % 65536 * q) * 0x100000000 by
          rw [Nat.mul_comm 0x100000000, ← Nat.mul_assoc],
        Nat.add_mul_mod_self_right]
    rw [hSplit, Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (by
          rw [show (0x100000000 : Nat) = 2 ^ 32 from rfl]
          exact Nat.pow_dvd_pow 2 (by omega))]
  · rw [ite_eq_right h15]
    have hj15 : j = 15 := by omega
    subst hj15
    have h16 : (2 : Nat) ^ (256 - 16 * 15) = 65536 := rfl
    have h240 : 16 * 15 = 240 := rfl
    rw [h16, h240]
    have hMod : (a % 2 ^ 256) / 2 ^ 240 = (a / 2 ^ 240) % 65536 := by
      have h256 : (2 : Nat) ^ 256 = 2 ^ 240 * 65536 := by
        rw [show (65536 : Nat) = 2 ^ 16 from rfl, ← Nat.pow_add]
      rw [h256, Nat.mod_mul_right_div_self]
    rw [hMod]
    exact Nat.mod_eq_of_lt (by
      have := Nat.mod_lt (a / 2 ^ 240) (by decide : 0 < 65536)
      have := Nat.mod_lt b (by decide : 0 < 65536); omega)

private theorem mt_eq_cong {f : Nat → Nat → Bool} {a1 a2 b1 b2 : Nat}
    (ha : a1 = a2) (hb : b1 = b2) (h : f a1 b1 = true) : f a2 b2 = true := ha ▸ hb ▸ h

private theorem mt_scanChunk_slotOk (off c0 c1 : Nat) (hEven : off % 2 = 0)
    (hC : mtScanChunk (off / 128) c0 c1 = true) :
    mtSlotOk off ((c0 / 2 ^ ((off % 128) * 8)) % 65536 +
      ((if off % 128 < 126 then c0 / 2 ^ (((off + 2) % 128) * 8) else c1) % 65536) * 65536) =
      true := by
  unfold mtScanChunk at hC; dsimp only at hC
  let base := (off / 128) * 128
  let c0_1 := c0 / cPow256
  let c0_2 := c0_1 / cPow256
  let c0_3 := c0_2 / cPow256
  have hP256 : cPow256 = 2 ^ 256 := mt_cPow256_eq
  obtain ⟨hq0', hC1⟩ := mt_match_true hC
  obtain ⟨hq1', hC2⟩ := mt_match_true hC1
  obtain ⟨hq2', hq3'⟩ := mt_match_true hC2
  have hq0 : mtCheck16 base (c0 % cPow256 + (c0_1 % 65536) * cPow256) = true :=
    mt_eq_cong (f := mtCheck16) rfl rfl hq0'
  have hq1 : mtCheck16 (base + 32) (c0_1 % cPow256 + (c0_2 % 65536) * cPow256) = true :=
    mt_eq_cong (f := mtCheck16) rfl rfl hq1'
  have hq2 : mtCheck16 (base + 64) (c0_2 % cPow256 + (c0_3 % 65536) * cPow256) = true :=
    mt_eq_cong (f := mtCheck16) rfl rfl hq2'
  have hq3 : mtCheck16 (base + 96) (c0_3 % cPow256 + (c1 % 65536) * cPow256) = true :=
    mt_eq_cong (f := mtCheck16) rfl rfl hq3'
  have hCombineSelf : ∀ (a : Nat),
      (a / 2 ^ 240) % 65536 + ((a / cPow256) % 65536) * 65536 = (a / 2 ^ 240) % 0x100000000 :=
    fun a => by rw [hP256, show (256 : Nat) = 240 + 16 from rfl]; exact mt_combine_u16 a 240
  by_cases b0 : off % 128 < 32
  · have hm := mt_check16_elim base (c0 % cPow256 + (c0_1 % 65536) * cPow256)
      ((off % 128) / 2) hq0 (by omega)
    rw [show base + 2 * ((off % 128) / 2) = off by omega, mt_q_window c0 c0_1 _ (by omega)] at hm
    rw [ite_eq_left (by omega : off % 128 < 126), show (off + 2) % 128 = off % 128 + 2 by omega,
        show (off % 128 + 2) * 8 = (off % 128) * 8 + 16 by omega, mt_combine_u16]
    by_cases b15 : (off % 128) / 2 < 15
    · rw [ite_eq_left b15, show 16 * ((off % 128) / 2) = (off % 128) * 8 by omega] at hm; exact hm
    · rw [ite_eq_right b15, hCombineSelf c0] at hm
      rw [show (off % 128) * 8 = 240 by omega]; exact hm
  by_cases b1 : off % 128 < 64
  · have hm := mt_check16_elim (base + 32) (c0_1 % cPow256 + (c0_2 % 65536) * cPow256)
      ((off % 128 - 32) / 2) hq1 (by omega)
    rw [show base + 32 + 2 * ((off % 128 - 32) / 2) = off by omega,
        mt_q_window c0_1 c0_2 _ (by omega)] at hm
    rw [ite_eq_left (by omega : off % 128 < 126), show (off + 2) % 128 = off % 128 + 2 by omega,
        show (off % 128 + 2) * 8 = (off % 128) * 8 + 16 by omega, mt_combine_u16]
    have hDiv1 : ∀ s, c0_1 / 2 ^ s = c0 / 2 ^ (256 + s) := fun s => by
      dsimp only [c0_1]; rw [hP256, mt_div_pow_chain]
    by_cases b15 : (off % 128 - 32) / 2 < 15
    · rw [ite_eq_left b15, hDiv1,
          show 256 + 16 * ((off % 128 - 32) / 2) = (off % 128) * 8 by omega] at hm; exact hm
    · rw [ite_eq_right b15, hCombineSelf c0_1, hDiv1] at hm
      rw [show (off % 128) * 8 = 256 + 240 by omega]; exact hm
  by_cases b2 : off % 128 < 96
  · have hm := mt_check16_elim (base + 64) (c0_2 % cPow256 + (c0_3 % 65536) * cPow256)
      ((off % 128 - 64) / 2) hq2 (by omega)
    rw [show base + 64 + 2 * ((off % 128 - 64) / 2) = off by omega,
        mt_q_window c0_2 c0_3 _ (by omega)] at hm
    rw [ite_eq_left (by omega : off % 128 < 126), show (off + 2) % 128 = off % 128 + 2 by omega,
        show (off % 128 + 2) * 8 = (off % 128) * 8 + 16 by omega, mt_combine_u16]
    have hDiv2 : ∀ s, c0_2 / 2 ^ s = c0 / 2 ^ (512 + s) := fun s => by
      dsimp only [c0_2, c0_1]; rw [hP256, mt_div_pow_chain, mt_div_pow_chain]; congr 2; omega
    by_cases b15 : (off % 128 - 64) / 2 < 15
    · rw [ite_eq_left b15, hDiv2,
          show 512 + 16 * ((off % 128 - 64) / 2) = (off % 128) * 8 by omega] at hm; exact hm
    · rw [ite_eq_right b15, hCombineSelf c0_2, hDiv2] at hm
      rw [show (off % 128) * 8 = 512 + 240 by omega]; exact hm
  · have hm := mt_check16_elim (base + 96) (c0_3 % cPow256 + (c1 % 65536) * cPow256)
      ((off % 128 - 96) / 2) hq3 (by omega)
    rw [show base + 96 + 2 * ((off % 128 - 96) / 2) = off by omega,
        mt_q_window c0_3 c1 _ (by omega)] at hm
    have hDiv3 : ∀ s, c0_3 / 2 ^ s = c0 / 2 ^ (768 + s) := fun s => by
      dsimp only [c0_3, c0_2, c0_1]
      rw [hP256, mt_div_pow_chain, mt_div_pow_chain, mt_div_pow_chain]; congr 2; omega
    by_cases b15 : (off % 128 - 96) / 2 < 15
    · rw [ite_eq_left b15, hDiv3,
          show 768 + 16 * ((off % 128 - 96) / 2) = (off % 128) * 8 by omega] at hm
      rw [ite_eq_left (by omega : off % 128 < 126), show (off + 2) % 128 = off % 128 + 2 by omega,
          show (off % 128 + 2) * 8 = (off % 128) * 8 + 16 by omega, mt_combine_u16]
      exact hm
    · rw [ite_eq_right b15, hDiv3] at hm
      rw [ite_eq_right (by omega : ¬(off % 128 < 126)), show (off % 128) * 8 = 768 + 240 by omega]
      exact hm

private theorem mt_u32At_slotOk (off : Nat) (hOff : off + 4 ≤ bao1xBoot0Size)
    (hEven : off % 2 = 0) : mtSlotOk off (boot0U32At off).toNat = true := by
  have h01 : (boot0U32At off).toNat =
      (boot0U16At off).toNat + (boot0U16At (off + 2)).toNat * 65536 := by
    unfold boot0U32At boot0U16At
    have hb : ∀ k, (boot0ByteAt k).toBitVec.toNat = (boot0ByteAt k).toNat := fun _ => rfl
    have hlt : ∀ k, (boot0ByteAt k).toNat < 256 := fun k => (boot0ByteAt k).toBitVec.isLt
    simp only [BitVec.toNat_append, hb]
    rw [or_shiftLeft_eq_add _ _ 8 (hlt off), or_shiftLeft_eq_add _ _ 8 (hlt (off + 2)),
        or_shiftLeft_eq_add _ _ 16 (by have := hlt off; have := hlt (off + 1); omega),
        or_shiftLeft_eq_add _ _ 24
          (by have := hlt off; have := hlt (off + 1); have := hlt (off + 2); omega),
        show off + 2 + 1 = off + 3 by omega]
    omega
  rw [h01, mt_u16At_toNat off (by omega) hEven, mt_u16At_toNat (off + 2) (by omega) (by omega)]
  have hSz : bao1xBoot0Size = 93296 := rfl
  have hRes := mt_scanChunk_slotOk off (boot0ChunkTree.get 5 (off / 128))
    (boot0ChunkTree.get 5 (off / 128 + 1)) hEven (mt_scanChunk_all (off / 128) (by omega))
  by_cases hB : off % 128 < 126
  · rw [ite_eq_left hB] at hRes
    rw [show (off + 2) / 128 = off / 128 by omega]; exact hRes
  · rw [ite_eq_right hB] at hRes
    rw [show (off + 2) / 128 = off / 128 + 1 by omega, show (off + 2) % 128 = 0 by omega,
        Nat.zero_mul, Nat.pow_zero, Nat.div_one]
    exact hRes

public section

/-- **Single-Step `CSRRW x0, mtvec, t0` at `0x6000_3684` Exact Update (`<= std3`):** -/
theorem boot0Step_csrrw_mtvec_3684 {env : MmioEnv 32} {s s' : MmioState 32}
    (hPc : s.mach.pc = pc64 0x6000_3684#32)
    (hStep : Boot0Step env s s') :
    s'.mach.data.csrs.mtvec = s.mach.data.regs.get .t0 := by
  have hDec : boot0FetchDecode 0x6000_3684#32 = some (4, ⟨.CSRRW .x0 .t0 0x305#12⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  obtain ⟨st1, hS1, _, _, _, hCsrs1, _, _⟩ := boot0Step_csrrw_ex hPc hDec (by decide)
  have hEq := MmioByteSteps.deterministic (.step hStep (.refl (cfg := bao1xCfg) s'))
    (.step hS1 (.refl (cfg := bao1xCfg) st1))
  rw [hEq, hCsrs1]; rfl

private theorem mt_slotOk_contra {off w : Nat} (hOk : mtSlotOk off w = true)
    (h1 : w % 128 = 0x73) (h2 : w / 0x100000 = 0x305) :
    off = 0x0450 ∨ off = 0x3684 := by
  unfold mtSlotOk at hOk
  change (match Nat.beq (w % 128) 0x73 with
    | false => true
    | true => match Nat.beq (w / 0x100000) 0x305 with
      | false => true
      | true => match Nat.beq off 0x0450 with
        | true => true
        | false => Nat.beq off 0x3684) = true at hOk
  rw [h1, h2] at hOk; dsimp only at hOk
  cases hE1 : Nat.beq off 0x0450 with
  | true => exact Or.inl (Nat.eq_of_beq_eq_true hE1)
  | false => rw [hE1] at hOk; exact Or.inr (Nat.eq_of_beq_eq_true hOk)

private theorem mt_fetchDecode_elim {pc : BitVec 32} {sz : Nat} {op : Operation}
    (hd : boot0FetchDecode pc = some (sz, ⟨op⟩)) :
    let off := pc.toNat - BOOT0_START.toNat
    BOOT0_START.toNat ≤ pc.toNat ∧ pc.toNat % 2 = 0 ∧
    ((off + 4 ≤ bao1xBoot0Size ∧ decode32 .RV32 (boot0U32At off) = some ⟨op⟩) ∨
     (off + 2 ≤ bao1xBoot0Size ∧ decode16 .RV32 (boot0U16At off) = some ⟨op⟩)) := by
  unfold boot0FetchDecode fetchDecodeFast at hd
  by_cases hRng :
      BOOT0_START.toNat ≤ pc.toNat ∧ pc.toNat < BOOT0_START.toNat + bao1xBoot0Size ∧
      pc.toNat % 2 = 0
  · rw [ite_eq_left hRng] at hd
    let off := pc.toNat - BOOT0_START.toNat
    by_cases h2 : off + 2 ≤ bao1xBoot0Size
    · rw [ite_eq_left h2] at hd
      by_cases h32 : ((boot0U16At off).extractLsb' 0 2 == 3#2) = true
      · rw [ite_eq_left h32] at hd
        by_cases h4 : off + 4 ≤ bao1xBoot0Size
        · rw [ite_eq_left h4] at hd
          obtain ⟨ins, hIns, hPair⟩ := Option.map_eq_some_iff.mp hd
          have hOp : ins = ⟨op⟩ := (Prod.mk.inj hPair).2
          subst hOp
          exact ⟨hRng.1, hRng.2.2, Or.inl ⟨h4, hIns⟩⟩
        · rw [ite_eq_right h4] at hd; cases hd
      · rw [ite_eq_right h32] at hd
        obtain ⟨ins, hIns, hPair⟩ := Option.map_eq_some_iff.mp hd
        have hOp : ins = ⟨op⟩ := (Prod.mk.inj hPair).2
        subst hOp
        exact ⟨hRng.1, hRng.2.2, Or.inr ⟨h2, hIns⟩⟩
    · rw [ite_eq_right h2] at hd; cases hd
  · rw [ite_eq_right hRng] at hd; cases hd

/-- **Single-Step Whole-ROM `mtvec` Preservation (`<= std3`):**
Every `Boot0Step` at any PC distinct from `0x6000_0450` and `0x6000_3684` preserves `mtvec`. -/
theorem boot0Step_preserves_mtvec {env : MmioEnv 32} {st st' : MmioState 32} {pc : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (hNe1 : pc ≠ 0x6000_0450#32)
    (hNe2 : pc ≠ 0x6000_3684#32)
    (hStep : Boot0Step env st st') :
    st'.mach.data.csrs.mtvec = st.mach.data.csrs.mtvec := by
  obtain ⟨_, hCases⟩ := boot0Step_step_cases hPc hStep
  rcases hCases with ⟨_, hMt⟩ | ⟨sz, op, hd, hPost⟩
  · exact hMt
  · unfold OpStepPost at hPost
    cases hCl : classifyOp op with
    | fallthroughNoMtvec => rw [hCl] at hPost; exact hPost.2
    | auipc _ _ => rw [hCl] at hPost; exact hPost.2.1
    | jal _ _ => rw [hCl] at hPost; exact hPost.2
    | jalr _ _ _ => rw [hCl] at hPost; exact hPost.2
    | branch _ => rw [hCl] at hPost; exact hPost.2
    | mret => rw [hCl] at hPost; exact hPost.2
    | trap => rw [hCl] at hPost; exact False.elim hPost
    | csrMtvec _ =>
      exfalso
      obtain ⟨hGe, hEv, hDec⟩ := mt_fetchDecode_elim hd
      rcases hDec with ⟨hSz4, hD32⟩ | ⟨_, hD16⟩
      · have hC32 := decode32_classify hD32; rw [hCl] at hC32
        have hOk := mt_u32At_slotOk (pc.toNat - BOOT0_START.toNat) hSz4 (by
          have : BOOT0_START.toNat = 0x6000_0000 := rfl; omega)
        rcases mt_slotOk_contra hOk hC32.1 hC32.2.2 with hEq | hEq
        · exact hNe1 (BitVec.eq_of_toNat_eq (by
            have : BOOT0_START.toNat = 0x6000_0000 := rfl
            have : (0x6000_0450#32 : BitVec 32).toNat = 0x6000_0450 := rfl; omega))
        · exact hNe2 (BitVec.eq_of_toNat_eq (by
            have : BOOT0_START.toNat = 0x6000_0000 := rfl
            have : (0x6000_3684#32 : BitVec 32).toNat = 0x6000_3684 := rfl; omega))
      · have hC16 := decode16_classify hD16; rw [hCl] at hC16; exact hC16

private theorem boot0StepsAvoids_preserves_mtvec_aux {env : MmioEnv bao1xCfg.bits}
    {P : BitVec 32 → Prop}
    (hAvoid : ∀ p, P p → p ≠ 0x6000_0450#32 ∧ p ≠ 0x6000_3684#32) :
    ∀ {n : Nat} {s0 s1 : MmioState bao1xCfg.bits},
      s0.mach.pc = pc64 (pc32 s0) →
      MmioByteSteps bao1xCfg bao1xBoot0Bytes BOOT0_START env n s0 s1 →
      (∀ j < n, ∀ sj,
        MmioByteSteps bao1xCfg bao1xBoot0Bytes BOOT0_START env j s0 sj → P (pc32 sj)) →
      s1.mach.pc = pc64 (pc32 s1) ∧ s1.mach.data.csrs.mtvec = s0.mach.data.csrs.mtvec
  | 0, s0, _, hC0, .refl _, _ => ⟨hC0, rfl⟩
  | n + 1, s0, s2, hC0, .step hOne hRest, hAv => by
    have hP0 := hAvoid (pc32 s0) (hAv 0 (Nat.zero_lt_succ n) s0 (.refl (cfg := bao1xCfg) s0))
    have hMt1 := boot0Step_preserves_mtvec hC0 hP0.1 hP0.2 hOne
    have hC1 := boot0Step_pc_is_pc64 hOne
    obtain ⟨hC2, hMt2⟩ := boot0StepsAvoids_preserves_mtvec_aux hAvoid hC1 hRest
      (fun j hj sj hSj => hAv (j + 1) (Nat.succ_lt_succ hj) sj (.step hOne hSj))
    exact ⟨hC2, hMt2.trans hMt1⟩

/-- **Multi-Step `Boot0StepsAvoids` `mtvec` Preservation (`<= std3`):** -/
theorem boot0StepsAvoids_preserves_mtvec {env : MmioEnv 32} {P : BitVec 32 → Prop}
    (hAvoid : ∀ p, P p → p ≠ 0x6000_0450#32 ∧ p ≠ 0x6000_3684#32)
    {n : Nat} {s0 s1 : MmioState 32}
    (hC0 : s0.mach.pc = pc64 (pc32 s0))
    (hAv : Boot0StepsAvoids env P n s0 s1) :
    s1.mach.pc = pc64 (pc32 s1) ∧ s1.mach.data.csrs.mtvec = s0.mach.data.csrs.mtvec :=
  boot0StepsAvoids_preserves_mtvec_aux hAvoid hC0 hAv.1 hAv.2

end -- public section

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.boot0StepsAvoids_preserves_mtvec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boot0StepsAvoids_preserves_mtvec

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
