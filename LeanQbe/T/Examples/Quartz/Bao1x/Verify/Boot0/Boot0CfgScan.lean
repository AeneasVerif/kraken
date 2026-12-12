/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Specs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CfgBitmaps

/-!
# Whole-Binary Kernel-Checked CFG Scanner & Soundness (`bao1x-boot0.img`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CfgScan`)

Pure-GMP structural bank scanner (`scanBank`, `bao1xBoot0_cfg_scan_b00..b10`) certifying all
`25,540` instructions across `[0x6000_0000, 0x6001_4004)` in `bao1x-boot0.img`, plus universal
per-offset elimination (`boot0_scan_all_slots`) and ROM-word soundness bridges (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

public section

@[expose] def immJ32Nat (w : Nat) : Nat :=
  let s := Nat.div w 0x80000000
  let raw :=
    Nat.add (Nat.add (Nat.mul s 0x100000) (Nat.mul (Nat.mod (Nat.div w 0x1000) 256) 0x1000))
             (Nat.add (Nat.mul (Nat.mod (Nat.div w 0x100000) 2) 0x800)
               (Nat.mul (Nat.mod (Nat.div w 0x200000) 1024) 2))
  match Nat.beq s 1 with | true => Nat.add raw 0xFFE00000 | false => raw

@[expose] def immB32Nat (w : Nat) : Nat :=
  let s := Nat.div w 0x80000000
  let raw := Nat.add (Nat.add (Nat.mul s 0x1000) (Nat.mul (Nat.mod (Nat.div w 128) 2) 0x800))
             (Nat.add (Nat.mul (Nat.mod (Nat.div w 0x2000000) 64) 32)
               (Nat.mul (Nat.mod (Nat.div w 256) 16) 2))
  match Nat.beq s 1 with | true => Nat.add raw 0xFFFFE000 | false => raw

@[expose] def immI32Nat (w : Nat) : Nat :=
  let raw := Nat.div w 0x100000
  match Nat.ble 2048 raw with | true => Nat.add raw 0xFFFFF000 | false => raw

@[expose] def cImmJ32Nat (h : Nat) : Nat :=
  let s := Nat.mod (Nat.div h 4096) 2
  let raw := Nat.add
    (Nat.add (Nat.add (Nat.mul s 2048) (Nat.mul (Nat.mod (Nat.div h 256) 2) 1024))
             (Nat.add (Nat.mul (Nat.mod (Nat.div h 512) 4) 256)
               (Nat.mul (Nat.mod (Nat.div h 64) 2) 128)))
    (Nat.add
      (Nat.add (Nat.mul (Nat.mod (Nat.div h 128) 2) 64) (Nat.mul (Nat.mod (Nat.div h 4) 2) 32))
             (Nat.add (Nat.mul (Nat.mod (Nat.div h 2048) 2) 16)
               (Nat.mul (Nat.mod (Nat.div h 8) 8) 2)))
  match Nat.beq s 1 with | true => Nat.add raw 0xFFFFF000 | false => raw

@[expose] def cImmB32Nat (h : Nat) : Nat :=
  let s := Nat.mod (Nat.div h 4096) 2
  let raw := Nat.add
    (Nat.add (Nat.mul s 256) (Nat.mul (Nat.mod (Nat.div h 32) 4) 64))
    (Nat.add (Nat.mul (Nat.mod (Nat.div h 4) 2) 32)
             (Nat.add (Nat.mul (Nat.mod (Nat.div h 1024) 4) 8)
               (Nat.mul (Nat.mod (Nat.div h 8) 4) 2)))
  match Nat.beq s 1 with | true => Nat.add raw 0xFFFFFE00 | false => raw

@[expose] def checkInsn32Slow (off w : Nat) (isEntry nxt4Ok : Bool) : Bool :=
  let op7 := Nat.mod w 128
  match Nat.beq op7 0x6f with
  | true =>
    let tgt := Nat.mod (Nat.add off (immJ32Nat w)) 0x100000000
    let rd := Nat.mod (Nat.div w 128) 32
    match inBoot0EntryOff tgt with
    | false => false
    | true => match Nat.beq rd 0 with | true => true | false => nxt4Ok
  | false => match Nat.beq op7 0x63 with
    | true =>
      let f3 := Nat.mod (Nat.div w 4096) 8
      match Nat.beq f3 2 with
      | true => false
      | false => match Nat.beq f3 3 with
        | true => false
        | false => match nxt4Ok with
          | false => false
          | true => inBoot0EntryOff (Nat.mod (Nat.add off (immB32Nat w)) 0x100000000)
    | false => match Nat.beq op7 0x67 with
      | true => match isEntry with
        | true => false
        | false =>
          let f3 := Nat.mod (Nat.div w 4096) 8
          let rd := Nat.mod (Nat.div w 128) 32
          let rs1 := Nat.mod (Nat.div w 32768) 32
          match Nat.beq f3 0 with
          | false => false
          | true => match Nat.ble 4 off with
            | false => false
            | true => match inBoot0CodeOff (Nat.sub off 4) with
              | false => false
              | true =>
                let pw := rawU32Fast (Nat.sub off 4)
                let tgt :=
                  Nat.mod
                  (Nat.add (Nat.add (Nat.sub off 4) (Nat.sub pw (Nat.mod pw 4096))) (immI32Nat w))
                  0x100000000
                let tgtAl := Nat.sub tgt (Nat.mod tgt 2)
                match Nat.beq (Nat.mod pw 128) 0x17 with
                | false => false
                | true => match Nat.beq (Nat.mod (Nat.div pw 128) 32) rs1 with
                  | false => false
                  | true => match inBoot0EntryOff tgtAl with
                    | false => false
                    | true => match Nat.beq rd 0 with | true => true | false => nxt4Ok
      | false => match Nat.beq op7 0x73 with
        | true =>
          let f3 := Nat.mod (Nat.div w 4096) 8
          match Nat.beq f3 0 with
          | true =>
            match Nat.beq w 0x30200073 with
            | true => Nat.beq off 0x2368
            | false => match Nat.beq w 0x10500073 with | true => nxt4Ok | false => false
          | false =>
            let csr := Nat.div w 0x100000
            match nxt4Ok with
            | false => false
            | true => match Nat.beq csr 0x305 with
              | false => true
              | true => match Nat.beq off 0x0450 with | true => true | false => Nat.beq off 0x3684
        | false => match Nat.beq op7 0x17 with
          | true =>
            match Nat.beq off 0x0448 with
            | true => true
            | false => match Nat.beq off 0x367c with
              | true => true
              | false =>
                let rd := Nat.mod (Nat.div w 128) 32
                let nxt := Nat.add off 4
                let nw := rawU32Fast nxt
                match Nat.beq rd 0 with
                | true => false
                | false => match inBoot0CodeOff nxt with
                  | false => false
                  | true => match Nat.beq (Nat.mod nw 128) 0x67 with
                    | false => false
                    | true => match Nat.beq (Nat.mod (Nat.div nw 4096) 8) 0 with
                      | false => false
                      | true => Nat.beq (Nat.mod (Nat.div nw 32768) 32) rd
          | false => match Nat.beq op7 0x13 with
            | true => match Nat.beq off 0x044c with | true => true | false => Nat.beq off 0x3680
            | false => false

@[expose] def checkInsn16Slow (off lo16 : Nat) (nxt2Ok : Bool) : Bool :=
  let q := Nat.mod lo16 4
  let f3 := Nat.div lo16 8192
  match Nat.beq q 1 with
  | true =>
    match Nat.beq f3 5 with
    | true => inBoot0EntryOff (Nat.mod (Nat.add off (cImmJ32Nat lo16)) 0x100000000)
    | false => match Nat.beq f3 1 with
      | true => match nxt2Ok with
        | false => false
        | true => inBoot0EntryOff (Nat.mod (Nat.add off (cImmJ32Nat lo16)) 0x100000000)
      | false => match nxt2Ok with
        | false => false
        | true => inBoot0EntryOff (Nat.mod (Nat.add off (cImmB32Nat lo16)) 0x100000000)
  | false =>
    let b12 := Nat.mod (Nat.div lo16 4096) 2
    let rs1 := Nat.mod (Nat.div lo16 128) 32
    match Nat.beq rs1 0 with
    | true => false
    | false => match Nat.beq b12 0 with
      | true =>
        match Nat.beq rs1 1 with
        | true => true
        | false => match Nat.beq off 0x6a68 with
          | true => Nat.beq rs1 5
          | false => match isJumpTableOff off with
            | true => true
            | false => isVtableJalrOff off
      | false =>
        match nxt2Ok with
        | false => false
        | true => isVtableJalrOff off

-- Ultra-fast slot checker: avoids extracting 32-bit `w` on all ~15,000 non-CF instructions!
@[expose] def checkSlot (off cur mCode mEnt : Nat) : Bool :=
  match Nat.beq (Nat.mod mCode 2) 1 with
  | false => Nat.beq (Nat.mod mEnt 2) 0
  | true =>
    let op7 := Nat.mod cur 128
    match Nat.mod op7 4 with
    | 3 =>
      match Nat.ble op7 0x62 with
      | true =>
        match Nat.beq (Nat.mod (Nat.div mEnt 4) 2) 1 with
        | true => true
        | false => checkInsn32Slow off (Nat.mod cur 0x100000000) (Nat.beq (Nat.mod mEnt 2) 1) false
      | false =>
        checkInsn32Slow off (Nat.mod cur 0x100000000) (Nat.beq (Nat.mod mEnt 2) 1)
          (Nat.beq (Nat.mod (Nat.div mEnt 4) 2) 1)
    | 0 => Nat.beq (Nat.mod (Nat.div mEnt 2) 2) 1
    | 1 =>
      let lo16 := Nat.mod cur 65536
      let f3 := Nat.div lo16 8192
      let nxt2 := Nat.beq (Nat.mod (Nat.div mEnt 2) 2) 1
      match Nat.ble f3 4 with
      | true => match Nat.beq f3 1 with | false => nxt2 | true => checkInsn16Slow off lo16 nxt2
      | false => checkInsn16Slow off lo16 nxt2
    | _ =>
      let lo16 := Nat.mod cur 65536
      let nxt2 := Nat.beq (Nat.mod (Nat.div mEnt 2) 2) 1
      match Nat.beq (Nat.div lo16 8192) 4 with
      | false => nxt2
      | true => match Nat.beq (Nat.mod (Nat.div lo16 4) 32) 0 with
        | false => nxt2
        | true => checkInsn16Slow off lo16 nxt2

private noncomputable def check8 (off cur mCode mEnt : Nat) : Bool :=
  match checkSlot off cur mCode mEnt with
  | false => false
  | true =>
    match checkSlot (Nat.add off 2) (Nat.div cur 65536) (Nat.div mCode 2) (Nat.div mEnt 2) with
    | false => false
    | true =>
      match checkSlot (Nat.add off 4) (Nat.div cur 0x100000000) (Nat.div mCode 4)
      (Nat.div mEnt 4) with
      | false => false
      | true =>
        match checkSlot (Nat.add off 6) (Nat.div cur 0x1000000000000) (Nat.div mCode 8)
        (Nat.div mEnt 8) with
        | false => false
        | true =>
          match checkSlot (Nat.add off 8) (Nat.div cur 0x10000000000000000) (Nat.div mCode 16)
          (Nat.div mEnt 16) with
          | false => false
          | true =>
            match checkSlot (Nat.add off 10) (Nat.div cur 0x100000000000000000000)
            (Nat.div mCode 32) (Nat.div mEnt 32) with
            | false => false
            | true =>
              match checkSlot (Nat.add off 12) (Nat.div cur 0x1000000000000000000000000)
              (Nat.div mCode 64) (Nat.div mEnt 64) with
              | false => false
              | true =>
                checkSlot (Nat.add off 14) (Nat.div cur 0x10000000000000000000000000000)
                (Nat.div mCode 128) (Nat.div mEnt 128)

private noncomputable def check16 (off cur mCode mEnt : Nat) : Bool :=
  match check8 off (Nat.mod cur 0x1000000000000000000000000000000000000) mCode mEnt with
  | false => false
  | true =>
    check8 (Nat.add off 16) (Nat.div cur 0x100000000000000000000000000000000) (Nat.div mCode 256)
    (Nat.div mEnt 256)

private noncomputable def scanLeafChunk (cIdx c0 c1 : Nat) (mCode mEnt : Nat) : Bool :=
  match Nat.ble 641 cIdx with
  | true => true
  | false =>
    match Nat.beq mCode 0 with
    | true => Nat.beq (Nat.mod mEnt 0x10000000000000000) 0
    | false =>
      let base := Nat.mul cIdx 128
      let c0_1 := Nat.div c0 cPow256
      let q0 := Nat.add (Nat.mod c0 cPow256) (Nat.mul (Nat.mod c0_1 65536) cPow256)
      let c0_2 := Nat.div c0_1 cPow256
      let q1 := Nat.add (Nat.mod c0_1 cPow256) (Nat.mul (Nat.mod c0_2 65536) cPow256)
      let c0_3 := Nat.div c0_2 cPow256
      let q2 := Nat.add (Nat.mod c0_2 cPow256) (Nat.mul (Nat.mod c0_3 65536) cPow256)
      let q3 := Nat.add c0_3 (Nat.mul (Nat.mod c1 65536) cPow256)
      match check16 base q0 (Nat.mod mCode 65536) (Nat.mod mEnt 0x40000) with
      | false => false
      | true =>
        match check16 (Nat.add base 32) q1 (Nat.mod (Nat.div mCode 65536) 65536)
        (Nat.mod (Nat.div mEnt 65536) 0x40000) with
        | false => false
        | true =>
          match check16 (Nat.add base 64) q2 (Nat.mod (Nat.div mCode 0x100000000) 65536)
          (Nat.mod (Nat.div mEnt 0x100000000) 0x40000) with
          | false => false
          | true =>
            check16 (Nat.add base 96) q3 (Nat.div mCode 0x1000000000000)
            (Nat.div mEnt 0x1000000000000)

private noncomputable def scanGroup4 (g : ChunkTree4) (ci : Nat) (mc me : Nat) : Bool :=
  match g with
  | .zero => Nat.beq mc 0 && Nat.beq (Nat.mod me cPow256) 0
  | .leaf _ => false
  | .node4 l0 l1 l2 l3 =>
    let v0 := match l0 with | .leaf v => v | _ => 0
    let v1 := match l1 with | .leaf v => v | _ => 0
    let v2 := match l2 with | .leaf v => v | _ => 0
    let v3 := match l3 with | .leaf v => v | _ => 0
    match scanLeafChunk ci v0 v1 (Nat.mod mc 0x10000000000000000)
      (Nat.mod me 0x40000000000000000) with
    | false => false
    | true =>
      match scanLeafChunk (Nat.add ci 1) v1 v2
      (Nat.mod (Nat.div mc 0x10000000000000000) 0x10000000000000000)
      (Nat.mod (Nat.div me 0x10000000000000000) 0x40000000000000000) with
      | false => false
      | true =>
        match scanLeafChunk (Nat.add ci 2) v2 v3
        (Nat.mod (Nat.div mc 0x100000000000000000000000000000000) 0x10000000000000000)
        (Nat.mod (Nat.div me 0x100000000000000000000000000000000) 0x40000000000000000) with
        | false => false
        | true =>
          scanLeafChunk (Nat.add ci 3) v3 (getRomChunk (Nat.add ci 4))
          (Nat.div mc 0x1000000000000000000000000000000000000000000000000)
          (Nat.div me 0x1000000000000000000000000000000000000000000000000)

private noncomputable def scanSub16 (t : ChunkTree4) (baseCIdx : Nat) (mCode1024 mEnt1026 : Nat) :
    Bool :=
  match t with
  | .zero => Nat.beq mCode1024 0 && Nat.beq (Nat.mod mEnt1026 pow2_1024) 0
  | .leaf _ => false
  | .node4 g0 g1 g2 g3 =>
    match scanGroup4 g0 baseCIdx (Nat.mod mCode1024 cPow256) (Nat.mod mEnt1026 pow2_258) with
    | false => false
    | true =>
      match scanGroup4 g1 (Nat.add baseCIdx 4) (Nat.mod (Nat.div mCode1024 cPow256) cPow256)
      (Nat.mod (Nat.div mEnt1026 cPow256) pow2_258) with
      | false => false
      | true =>
        match scanGroup4 g2 (Nat.add baseCIdx 8) (Nat.mod (Nat.div mCode1024 cPow512) cPow256)
        (Nat.mod (Nat.div mEnt1026 cPow512) pow2_258) with
        | false => false
        | true =>
          scanGroup4 g3 (Nat.add baseCIdx 12) (Nat.div mCode1024 pow2_768)
          (Nat.div mEnt1026 pow2_768)

private noncomputable def scanBank (bankTree : ChunkTree4) (bankIdx : Nat)
  (codeBank entryBank nextEntryBank : ChunkTree4) : Bool :=
  match bankTree with
  | .node4 s0 s1 s2 s3 =>
    let baseC := Nat.mul bankIdx 64
    let e0 := getLeaf1 entryBank 0
    let e1 := getLeaf1 entryBank 1
    let e2 := getLeaf1 entryBank 2
    let e3 := getLeaf1 entryBank 3
    let e4 := Nat.mod (getLeaf1 nextEntryBank 0) 4
    match scanSub16 s0 baseC (getLeaf1 codeBank 0)
      (Nat.add e0 (Nat.mul (Nat.mod e1 4) pow2_1024)) with
    | false => false
    | true =>
      match scanSub16 s1 (Nat.add baseC 16) (getLeaf1 codeBank 1)
      (Nat.add e1 (Nat.mul (Nat.mod e2 4) pow2_1024)) with
      | false => false
      | true =>
        match scanSub16 s2 (Nat.add baseC 32) (getLeaf1 codeBank 2)
        (Nat.add e2 (Nat.mul (Nat.mod e3 4) pow2_1024)) with
        | false => false
        | true =>
          scanSub16 s3 (Nat.add baseC 48) (getLeaf1 codeBank 3) (Nat.add e3 (Nat.mul e4 pow2_1024))
  | _ => false

private theorem bao1xBoot0_cfg_scan_b00 :
    scanBank boot0Bank00 0 boot0CodeBank00 boot0EntryBank00 boot0EntryBank01 = true := Eq.refl true
private theorem bao1xBoot0_cfg_scan_b01 :
    scanBank boot0Bank01 1 boot0CodeBank01 boot0EntryBank01 boot0EntryBank02 = true := Eq.refl true
private theorem bao1xBoot0_cfg_scan_b02 :
    scanBank boot0Bank02 2 boot0CodeBank02 boot0EntryBank02 boot0EntryBank03 = true := Eq.refl true
private theorem bao1xBoot0_cfg_scan_b03 :
    scanBank boot0Bank03 3 boot0CodeBank03 boot0EntryBank03 boot0EntryBank04 = true := Eq.refl true
private theorem bao1xBoot0_cfg_scan_b04 :
    scanBank boot0Bank04 4 boot0CodeBank04 boot0EntryBank04 boot0EntryBank05 = true := Eq.refl true
private theorem bao1xBoot0_cfg_scan_b05 :
    scanBank boot0Bank05 5 boot0CodeBank05 boot0EntryBank05 boot0EntryBank06 = true := Eq.refl true
private theorem bao1xBoot0_cfg_scan_b06 :
    scanBank boot0Bank06 6 boot0CodeBank06 boot0EntryBank06 boot0EntryBank07 = true := Eq.refl true
private theorem bao1xBoot0_cfg_scan_b07 :
    scanBank boot0Bank07 7 boot0CodeBank07 boot0EntryBank07 boot0EntryBank08 = true := Eq.refl true
private theorem bao1xBoot0_cfg_scan_b08 :
    scanBank boot0Bank08 8 boot0CodeBank08 boot0EntryBank08 boot0EntryBank09 = true := Eq.refl true
private theorem bao1xBoot0_cfg_scan_b09 :
    scanBank boot0Bank09 9 boot0CodeBank09 boot0EntryBank09 boot0EntryBank10 = true := Eq.refl true
private theorem bao1xBoot0_cfg_scan_b10 :
    scanBank boot0Bank10 10 boot0CodeBank10 boot0EntryBank10 .zero = true := Eq.refl true

/-! ## 2. Soundness Bridge from Whole-Binary Scanner to `boot0FetchDecode` & `Kraken.RISCV.stepB` -/

theorem inBoot0CodeOff_lt {off : Nat} (h : inBoot0CodeOff off = true) :
    off < 0x14004 ∧ off % 2 = 0 := by
  unfold inBoot0CodeOff at h
  cases hb : Nat.ble off 0x14003 with
  | false => rw [hb] at h; cases h
  | true =>
    rw [hb] at h
    cases hm : Nat.beq (Nat.mod off 2) 0 with
    | false => rw [hm] at h; cases h
    | true =>
      have h1 : off ≤ 0x14003 := Nat.le_of_ble_eq_true hb
      have h2 : off % 2 = 0 := Nat.eq_of_beq_eq_true hm
      exact ⟨by omega, h2⟩

theorem inBoot0EntryOff_lt {off : Nat} (h : inBoot0EntryOff off = true) :
    off < 0x14004 ∧ off % 2 = 0 := by
  unfold inBoot0EntryOff at h
  cases hb : Nat.ble off 0x14003 with
  | false => rw [hb] at h; cases h
  | true =>
    rw [hb] at h
    cases hm : Nat.beq (Nat.mod off 2) 0 with
    | false => rw [hm] at h; cases h
    | true =>
      have h1 : off ≤ 0x14003 := Nat.le_of_ble_eq_true hb
      have h2 : off % 2 = 0 := Nat.eq_of_beq_eq_true hm
      exact ⟨by omega, h2⟩

@[irreducible] private noncomputable def pow2 (n : Nat) : Nat := 2 ^ n
private theorem pow2_def (n : Nat) : pow2 n = 2 ^ n := by delta pow2; rfl

private theorem pow2_add (a b : Nat) : pow2 (a + b) = pow2 a * pow2 b := by
  simp only [pow2_def]; exact Nat.pow_add 2 a b

private theorem pow2_pos (n : Nat) : 0 < pow2 n := by
  rw [pow2_def]; exact Nat.two_pow_pos n

private theorem pow2_zero : pow2 0 = 1 := by rw [pow2_def]
private theorem pow2_1 : pow2 1 = 2 := by rw [pow2_def]
private theorem pow2_3 : pow2 3 = 8 := by rw [pow2_def]
private theorem pow2_16 : pow2 16 = 65536 := by rw [pow2_def]
private theorem pow2_32 : pow2 32 = 0x100000000 := by rw [pow2_def]
private theorem pow2_60 : pow2 60 = 0x1000000000000000 := by rw [pow2_def]
private theorem pow2_64 : pow2 64 = 0x10000000000000000 := by rw [pow2_def]
private theorem pow2_72 : pow2 72 = 0x1000000000000000000 := by rw [pow2_def]

theorem natDiv_eq (a b : Nat) : Nat.div a b = a / b := rfl
theorem natMod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
theorem natAdd_eq (a b : Nat) : Nat.add a b = a + b := rfl
theorem natMul_eq (a b : Nat) : Nat.mul a b = a * b := rfl

private theorem cPow256_eq : cPow256 = pow2 256 := by
  have h128 : (0x100000000000000000000000000000000 : Nat) = pow2 128 := by
    rw [show (128 : Nat) = 64 + 64 from rfl, pow2_add, pow2_64]
  rw [show (256 : Nat) = 128 + 128 from rfl, pow2_add, ← h128]; rfl

private theorem pow2_258_eq : pow2_258 = pow2 258 := by
  rw [show (258 : Nat) = 256 + 2 from rfl, pow2_add, ← cPow256_eq, pow2_def]; rfl

private theorem pow2_512_eq : cPow512 = pow2 512 := by
  rw [show (512 : Nat) = 256 + 256 from rfl, pow2_add, ← cPow256_eq]; rfl

private theorem pow2_768_eq : pow2_768 = pow2 768 := by
  rw [show (768 : Nat) = 512 + 256 from rfl, pow2_add, ← pow2_512_eq, ← cPow256_eq]; rfl

private theorem cPow1008_eq : cPow1008 = pow2 1008 := by
  have h240 : (0x1000000000000000000000000000000000000000000000000000000000000 : Nat) = pow2 240 :=
    by
    have h120 : (0x1000000000000000000000000000000 : Nat) = pow2 120 := by
      rw [show (120 : Nat) = 60 + 60 from rfl, pow2_add, pow2_60]
    rw [show (240 : Nat) = 120 + 120 from rfl, pow2_add, ← h120]
  rw [show (1008 : Nat) = 768 + 240 from rfl, pow2_add, ← pow2_768_eq, ← h240]; rfl

private theorem pow2_1024_eq : pow2_1024 = pow2 1024 := by
  rw [show (1024 : Nat) = 512 + 512 from rfl, pow2_add, ← pow2_512_eq]; rfl

private theorem div_pow2_div (x a b : Nat) : (x / pow2 a) / 2 ^ b = x / 2 ^ (a + b) := by
  rw [pow2_def, Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem shr1024_eq (x e : Nat) (he : e < 1024) : shr1024 x e = x / 2 ^ e := by
  delta shr1024
  change
    (match e / 256 with | 0 => x | 1 => x / cPow256 | 2 => x / cPow512 | _ => x / pow2_768) / 2 ^
    (e % 256) = x / 2 ^ e
  have hq : e / 256 = 0 ∨ e / 256 = 1 ∨ e / 256 = 2 ∨ e / 256 = 3 := by omega
  rcases hq with h0 | h1 | h2 | h3
  · rw [h0]; change x / 2 ^ (e % 256) = x / 2 ^ e; rw [show e % 256 = e by omega]
  · rw [h1]; change (x / cPow256) / 2 ^ (e % 256) = x / 2 ^ e
    rw [cPow256_eq, div_pow2_div, show 256 + e % 256 = e by omega]
  · rw [h2]; change (x / cPow512) / 2 ^ (e % 256) = x / 2 ^ e
    rw [pow2_512_eq, div_pow2_div, show 512 + e % 256 = e by omega]
  · rw [h3]; change (x / pow2_768) / 2 ^ (e % 256) = x / 2 ^ e
    rw [pow2_768_eq, div_pow2_div, show 768 + e % 256 = e by omega]

private theorem div_mod_pow_shift (x a b : Nat) :
    (x / 2 ^ a) / 2 ^ b = x / 2 ^ (a + b) := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem mod_pow_div_pow (x a b : Nat) :
    (x % 2 ^ (a + b)) / 2 ^ a = (x / 2 ^ a) % 2 ^ b := by
  rw [Nat.pow_add, Nat.mod_mul_right_div_self]

private theorem bit_of_add_hi (lo hi s k : Nat) (hk : k < s) :
    ((lo + hi * 2 ^ s) / 2 ^ k) % 2 = (lo / 2 ^ k) % 2 := by
  have hmul : hi * 2 ^ s = (hi * 2 ^ (s - k)) * 2 ^ k := by
    rw [Nat.mul_assoc, ← Nat.pow_add, show (s - k) + k = s by omega]
  rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
  have h2dvd : 2 ∣ 2 ^ (s - k) :=
    Nat.dvd_trans (by decide : 2 ∣ 2 ^ 1) (Nat.pow_dvd_pow 2 (by omega))
  rcases h2dvd with ⟨q, hq⟩
  rw [hq, Nat.mul_left_comm, Nat.add_mul_mod_self_left]

private theorem bit_of_add_hi_ge (lo hi s k : Nat) (hlo : lo < 2 ^ s) (hk : s ≤ k) :
    ((lo + hi * 2 ^ s) / 2 ^ k) % 2 = (hi / 2 ^ (k - s)) % 2 := by
  have hdiv : (lo + hi * 2 ^ s) / 2 ^ k = ((lo + hi * 2 ^ s) / 2 ^ s) / 2 ^ (k - s) := by
    rw [div_mod_pow_shift, show s + (k - s) = k by omega]
  rw [hdiv, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt hlo, Nat.zero_add]

private theorem bit_of_add_hi_pow2 (lo hi s k : Nat) (hk : k < s) :
    ((lo + hi * pow2 s) / 2 ^ k) % 2 = (lo / 2 ^ k) % 2 := by
  rw [pow2_def]; exact bit_of_add_hi lo hi s k hk

private theorem bit_of_add_hi_ge_pow2 (lo hi s k : Nat) (hlo : lo < pow2 s) (hk : s ≤ k) :
    ((lo + hi * pow2 s) / 2 ^ k) % 2 = (hi / 2 ^ (k - s)) % 2 := by
  rw [pow2_def] at hlo ⊢; exact bit_of_add_hi_ge lo hi s k hlo hk

private theorem chunkTree4_get_step (d : Nat) (c0 c1 c2 c3 : ChunkTree4) (idx : Nat) :
    ChunkTree4.get (d + 1) (.node4 c0 c1 c2 c3) idx =
      match (idx / 4 ^ d) % 4 with
      | 0 => ChunkTree4.get d c0 idx
      | 1 => ChunkTree4.get d c1 idx
      | 2 => ChunkTree4.get d c2 idx
      | _ => ChunkTree4.get d c3 idx := by
  have hq : ((idx >>> (2 * d)) &&& 3) = (idx / 4 ^ d) % 4 := by
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ (2 * d) = 4 ^ d by rw [Nat.pow_mul]]
    exact Nat.and_two_pow_sub_one_eq_mod (idx / 4 ^ d) 2
  change (let q := (idx >>> (2 * d)) &&& 3
    if q == 0 then c0.get d idx
    else if q == 1 then c1.get d idx
    else if q == 2 then c2.get d idx
    else c3.get d idx) = _
  dsimp only
  rw [hq]
  have hlt : (idx / 4 ^ d) % 4 < 4 := Nat.mod_lt _ (by decide)
  match (idx / 4 ^ d) % 4, hlt with
  | 0, _ => simp only [show (0 == 0) = true from rfl, ↓reduceIte]
  | 1, _ =>
    simp only
    [show (1 == 0) = false from rfl, show (1 == 1) = true from rfl, Bool.false_eq_true, ↓reduceIte]
  | 2, _ =>
    simp only
    [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl, show (2 == 2) = true from rfl,
    Bool.false_eq_true, ↓reduceIte]
  | 3, _ =>
    simp only
    [show (3 == 0) = false from rfl, show (3 == 1) = false from rfl, show (3 == 2) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]

/-- Depth-3 well-formedness predicate (every leaf at depth ≤ 3, matching `boot0Bank00..10`). -/
private def IsDepth3 : Nat → ChunkTree4 → Prop
  | _, .zero => True
  | _, .leaf _ => True
  | 0, .node4 _ _ _ _ => False
  | d + 1, .node4 a b c e => IsDepth3 d a ∧ IsDepth3 d b ∧ IsDepth3 d c ∧ IsDepth3 d e

private theorem treeGet3_eq_get (t : ChunkTree4) (ht : IsDepth3 3 t) (idx : Nat) :
    treeGet3 t idx = t.get 3 idx := by
  have hStep0 : ∀ (t3 : ChunkTree4), IsDepth3 0 t3 →
      (match t3 with | .leaf v => v | _ => 0) = t3.get 0 idx := by
    intro t3 ht3; cases t3 with | zero => rfl | leaf v => rfl | node4 _ _ _ _ => cases ht3
  have hStep1 : ∀ (t2 : ChunkTree4), IsDepth3 1 t2 →
      (match t2 with
      | .zero => 0
      | .leaf v => v
      | .node4 c0 c1 c2 c3 =>
        match (match idx % 4 with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3) with
        | .leaf v => v
        | _ => 0) = t2.get 1 idx := by
    intro t2 ht2
    cases t2 with
    | zero => rfl
    | leaf v => rfl
    | node4 c0 c1 c2 c3 =>
      rcases ht2 with ⟨hc0, hc1, hc2, hc3⟩
      rw [chunkTree4_get_step]; dsimp only; rw [Nat.div_one]
      have hq3 : idx % 4 < 4 := Nat.mod_lt _ (by decide)
      match idx % 4, hq3 with
      | 0, _ => exact hStep0 c0 hc0
      | 1, _ => exact hStep0 c1 hc1
      | 2, _ => exact hStep0 c2 hc2
      | 3, _ => exact hStep0 c3 hc3
  have hStep2 : ∀ (t1 : ChunkTree4), IsDepth3 2 t1 →
      (match t1 with
      | .zero => 0
      | .leaf v => v
      | .node4 b0 b1 b2 b3 =>
        let t2 := match (idx / 4) % 4 with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
        match t2 with
        | .zero => 0
        | .leaf v => v
        | .node4 c0 c1 c2 c3 =>
          match (match idx % 4 with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3) with
          | .leaf v => v
          | _ => 0) = t1.get 2 idx := by
    intro t1 ht1
    cases t1 with
    | zero => rfl
    | leaf v => rfl
    | node4 b0 b1 b2 b3 =>
      rcases ht1 with ⟨hb0, hb1, hb2, hb3⟩
      rw [chunkTree4_get_step]; dsimp only
      have hq2 : (idx / 4) % 4 < 4 := Nat.mod_lt _ (by decide)
      match (idx / 4) % 4, hq2 with
      | 0, _ => exact hStep1 b0 hb0
      | 1, _ => exact hStep1 b1 hb1
      | 2, _ => exact hStep1 b2 hb2
      | 3, _ => exact hStep1 b3 hb3
  cases t with
  | zero => rfl
  | leaf v => rfl
  | node4 a0 a1 a2 a3 =>
    rcases ht with ⟨ha0, ha1, ha2, ha3⟩
    rw [chunkTree4_get_step]; delta treeGet3
    change (let t1 := match (idx / 16) % 4 with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3
      match t1 with
      | .zero => 0
      | .leaf v => v
      | .node4 b0 b1 b2 b3 =>
        let t2 := match (idx / 4) % 4 with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
        match t2 with
        | .zero => 0
        | .leaf v => v
        | .node4 c0 c1 c2 c3 =>
          match (match idx % 4 with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3) with
          | .leaf v => v
          | _ => 0) = _
    dsimp only
    have hq1 : (idx / 16) % 4 < 4 := Nat.mod_lt _ (by decide)
    match (idx / 16) % 4, hq1 with
    | 0, _ => exact hStep2 a0 ha0
    | 1, _ => exact hStep2 a1 ha1
    | 2, _ => exact hStep2 a2 ha2
    | 3, _ => exact hStep2 a3 ha3

private noncomputable def isDepth3B : Nat → ChunkTree4 → Bool
  | _, .zero => true
  | _, .leaf _ => true
  | 0, .node4 _ _ _ _ => false
  | d + 1, .node4 a b c e => isDepth3B d a && isDepth3B d b && isDepth3B d c && isDepth3B d e

private theorem isDepth3_of_b : ∀ (d : Nat) (t : ChunkTree4), isDepth3B d t = true → IsDepth3 d t
  | 0, .zero, _ | _ + 1, .zero, _ | 0, .leaf _, _ | _ + 1, .leaf _, _ => trivial
  | 0, .node4 _ _ _ _, h => Bool.noConfusion h
  | d + 1, .node4 a b c e, h => by
    change (isDepth3B d a && isDepth3B d b && isDepth3B d c && isDepth3B d e) = true at h
    simp only [Bool.and_eq_true] at h
    exact ⟨isDepth3_of_b d a h.1.1.1, isDepth3_of_b d b h.1.1.2,
           isDepth3_of_b d c h.1.2, isDepth3_of_b d e h.2⟩

private theorem boot0Banks_depth3 :
    IsDepth3 3 boot0Bank00 ∧ IsDepth3 3 boot0Bank01 ∧ IsDepth3 3 boot0Bank02 ∧
    IsDepth3 3 boot0Bank03 ∧ IsDepth3 3 boot0Bank04 ∧ IsDepth3 3 boot0Bank05 ∧
    IsDepth3 3 boot0Bank06 ∧ IsDepth3 3 boot0Bank07 ∧ IsDepth3 3 boot0Bank08 ∧
    IsDepth3 3 boot0Bank09 ∧ IsDepth3 3 boot0Bank10 :=
  ⟨isDepth3_of_b 3 _ rfl, isDepth3_of_b 3 _ rfl, isDepth3_of_b 3 _ rfl, isDepth3_of_b 3 _ rfl,
   isDepth3_of_b 3 _ rfl, isDepth3_of_b 3 _ rfl, isDepth3_of_b 3 _ rfl, isDepth3_of_b 3 _ rfl,
   isDepth3_of_b 3 _ rfl, isDepth3_of_b 3 _ rfl, isDepth3_of_b 3 _ rfl⟩

private theorem getRomChunk_eq (cIdx : Nat) (hc : cIdx < 704) :
    getRomChunk cIdx = boot0ChunkTree.get 5 cIdx := by
  delta getRomChunk boot0ChunkTree
  rw [chunkTree4_get_step]
  have hmod : ∀ b : ChunkTree4, IsDepth3 3 b → treeGet3 b (cIdx % 64) = b.get 3 cIdx := by
    intro b hb
    rw [treeGet3_eq_get b hb]
    have hgen : ∀ (d : Nat) (t : ChunkTree4) (x y : Nat),
        IsDepth3 d t → x % 4 ^ d = y % 4 ^ d → t.get d x = t.get d y := by
      intro d; induction d with
      | zero =>
        intro t x y ht _
        cases t with | zero => rfl | leaf v => rfl | node4 _ _ _ _ => cases ht
      | succ d ih =>
        intro t x y ht hxy
        cases t with
        | zero => rfl
        | leaf v => rfl
        | node4 t0 t1 t2 t3 =>
          rcases ht with ⟨h0, h1, h2, h3⟩
          rw [chunkTree4_get_step, chunkTree4_get_step]
          have hpow : 4 ^ (d + 1) = 4 ^ d * 4 := Nat.pow_succ 4 d
          have hq : (x / 4 ^ d) % 4 = (y / 4 ^ d) % 4 := by
            have h1' : (x % (4 ^ d * 4)) / 4 ^ d = (y % (4 ^ d * 4)) / 4 ^ d := by
              rw [← hpow, hxy]
            simpa [Nat.mod_mul_right_div_self] using h1'
          have hrem : x % 4 ^ d = y % 4 ^ d := by
            have hdvd : 4 ^ d ∣ 4 ^ (d + 1) := Nat.pow_dvd_pow 4 (Nat.le_succ d)
            rw [← Nat.mod_mod_of_dvd x hdvd, hxy, Nat.mod_mod_of_dvd y hdvd]
          rw [hq]
          have hlt4 : (y / 4 ^ d) % 4 < 4 := Nat.mod_lt _ (by decide)
          match (y / 4 ^ d) % 4, hlt4 with
          | 0, _ => exact ih t0 x y h0 hrem
          | 1, _ => exact ih t1 x y h1 hrem
          | 2, _ => exact ih t2 x y h2 hrem
          | 3, _ => exact ih t3 x y h3 hrem
    exact hgen 3 b (cIdx % 64) cIdx hb (Nat.mod_mod _ _)
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩ := boot0Banks_depth3
  have hd : cIdx / 64 < 11 := by omega
  change treeGet3 (match cIdx / 64 with
    | 0 => boot0Bank00 | 1 => boot0Bank01 | 2 => boot0Bank02 | 3 => boot0Bank03
    | 4 => boot0Bank04 | 5 => boot0Bank05 | 6 => boot0Bank06 | 7 => boot0Bank07
    | 8 => boot0Bank08 | 9 => boot0Bank09 | 10 => boot0Bank10 | _ => .zero) (cIdx % 64) = _
  match hq : cIdx / 64, hd with
  | 0, _ =>
    rw [show (cIdx / 4 ^ 4) % 4 = 0 by omega];
      change treeGet3 boot0Bank00 _ =
      ChunkTree4.get 4 (.node4 boot0Bank00 boot0Bank01 boot0Bank02 boot0Bank03) cIdx
    rw [chunkTree4_get_step, show (cIdx / 4 ^ 3) % 4 = 0 by omega]; exact hmod _ hb0
  | 1, _ =>
    rw [show (cIdx / 4 ^ 4) % 4 = 0 by omega];
      change treeGet3 boot0Bank01 _ =
      ChunkTree4.get 4 (.node4 boot0Bank00 boot0Bank01 boot0Bank02 boot0Bank03) cIdx
    rw [chunkTree4_get_step, show (cIdx / 4 ^ 3) % 4 = 1 by omega]; exact hmod _ hb1
  | 2, _ =>
    rw [show (cIdx / 4 ^ 4) % 4 = 0 by omega];
      change treeGet3 boot0Bank02 _ =
      ChunkTree4.get 4 (.node4 boot0Bank00 boot0Bank01 boot0Bank02 boot0Bank03) cIdx
    rw [chunkTree4_get_step, show (cIdx / 4 ^ 3) % 4 = 2 by omega]; exact hmod _ hb2
  | 3, _ =>
    rw [show (cIdx / 4 ^ 4) % 4 = 0 by omega];
      change treeGet3 boot0Bank03 _ =
      ChunkTree4.get 4 (.node4 boot0Bank00 boot0Bank01 boot0Bank02 boot0Bank03) cIdx
    rw [chunkTree4_get_step, show (cIdx / 4 ^ 3) % 4 = 3 by omega]; exact hmod _ hb3
  | 4, _ =>
    rw [show (cIdx / 4 ^ 4) % 4 = 1 by omega];
      change treeGet3 boot0Bank04 _ =
      ChunkTree4.get 4 (.node4 boot0Bank04 boot0Bank05 boot0Bank06 boot0Bank07) cIdx
    rw [chunkTree4_get_step, show (cIdx / 4 ^ 3) % 4 = 0 by omega]; exact hmod _ hb4
  | 5, _ =>
    rw [show (cIdx / 4 ^ 4) % 4 = 1 by omega];
      change treeGet3 boot0Bank05 _ =
      ChunkTree4.get 4 (.node4 boot0Bank04 boot0Bank05 boot0Bank06 boot0Bank07) cIdx
    rw [chunkTree4_get_step, show (cIdx / 4 ^ 3) % 4 = 1 by omega]; exact hmod _ hb5
  | 6, _ =>
    rw [show (cIdx / 4 ^ 4) % 4 = 1 by omega];
      change treeGet3 boot0Bank06 _ =
      ChunkTree4.get 4 (.node4 boot0Bank04 boot0Bank05 boot0Bank06 boot0Bank07) cIdx
    rw [chunkTree4_get_step, show (cIdx / 4 ^ 3) % 4 = 2 by omega]; exact hmod _ hb6
  | 7, _ =>
    rw [show (cIdx / 4 ^ 4) % 4 = 1 by omega];
      change treeGet3 boot0Bank07 _ =
      ChunkTree4.get 4 (.node4 boot0Bank04 boot0Bank05 boot0Bank06 boot0Bank07) cIdx
    rw [chunkTree4_get_step, show (cIdx / 4 ^ 3) % 4 = 3 by omega]; exact hmod _ hb7
  | 8, _ =>
    rw [show (cIdx / 4 ^ 4) % 4 = 2 by omega];
      change treeGet3 boot0Bank08 _ =
      ChunkTree4.get 4 (.node4 boot0Bank08 boot0Bank09 boot0Bank10 boot0Bank11) cIdx
    rw [chunkTree4_get_step, show (cIdx / 4 ^ 3) % 4 = 0 by omega]; exact hmod _ hb8
  | 9, _ =>
    rw [show (cIdx / 4 ^ 4) % 4 = 2 by omega];
      change treeGet3 boot0Bank09 _ =
      ChunkTree4.get 4 (.node4 boot0Bank08 boot0Bank09 boot0Bank10 boot0Bank11) cIdx
    rw [chunkTree4_get_step, show (cIdx / 4 ^ 3) % 4 = 1 by omega]; exact hmod _ hb9
  | 10, _ =>
    rw [show (cIdx / 4 ^ 4) % 4 = 2 by omega];
      change treeGet3 boot0Bank10 _ =
      ChunkTree4.get 4 (.node4 boot0Bank08 boot0Bank09 boot0Bank10 boot0Bank11) cIdx
    rw [chunkTree4_get_step, show (cIdx / 4 ^ 3) % 4 = 2 by omega]; exact hmod _ hb10

private theorem boot0ByteAt_toNat (off : Nat) (h : off < bao1xBoot0Size) :
    (boot0ByteAt off).toNat = (boot0ChunkTree.get 5 (off / 128) / 2 ^ ((off % 128) * 8)) % 256 := by
  unfold boot0ByteAt
  simp only [h, ↓reduceIte]
  have h1 : off >>> 7 = off / 128 := by rw [Nat.shiftRight_eq_div_pow]
  have h2 : off &&& 127 = off % 128 := Nat.and_two_pow_sub_one_eq_mod off 7
  have h3 : (off % 128) <<< 3 = (off % 128) * 8 := Nat.shiftLeft_eq _ 3
  rw [h1, h2, h3, Nat.shiftRight_eq_div_pow]
  have h4 : (boot0ChunkTree.get 5 (off / 128) / 2 ^ ((off % 128) * 8)) &&& 255 =
      (boot0ChunkTree.get 5 (off / 128) / 2 ^ ((off % 128) * 8)) % 256 :=
    Nat.and_two_pow_sub_one_eq_mod _ 8
  rw [h4]
  simp

private theorem combine_u8_pair (c s : Nat) :
    (c / 2 ^ s) % 256 + ((c / 2 ^ (s + 8)) % 256) * 256 = (c / 2 ^ s) % 65536 := by
  rw [← div_mod_pow_shift c s 8]
  generalize c / 2 ^ s = q
  have h := Nat.div_add_mod (q % 65536) 256
  have h1 : (q % 65536) % 256 = q % 256 := Nat.mod_mod_of_dvd q (by decide : 256 ∣ 65536)
  have h2 : (q % 65536) / 256 = (q / 256) % 256 := by
    have : (65536 : Nat) = 256 * 256 := rfl
    rw [this, Nat.mod_mul_right_div_self]
  omega

theorem or_shiftLeft_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
    (b <<< k) ||| a = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : k ≤ i
  · have ha0 : a.testBit i = false := by
      unfold Nat.testBit
      rw [Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hi))]
      rfl
    have h1 : (a + b * 2 ^ k).testBit i = b.testBit (i - k) := by
      unfold Nat.testBit
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hdiv : (a + b * 2 ^ k) / 2 ^ i = ((a + b * 2 ^ k) / 2 ^ k) / 2 ^ (i - k) := by
        rw [div_mod_pow_shift, show k + (i - k) = i by omega]
      rw [hdiv, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]
    simp [hi, ha0, h1]
  · have h1 : (a + b * 2 ^ k).testBit i = a.testBit i := by
      unfold Nat.testBit
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hland : ∀ n, (1 &&& n) = n % 2 := fun n => by
        rw [Nat.and_comm]; exact Nat.and_two_pow_sub_one_eq_mod n 1
      rw [hland, hland, bit_of_add_hi a b k i (by omega)]
    simp [hi, h1]

private theorem boot0U16At_toNat (off : Nat) (hOff : off + 2 ≤ bao1xBoot0Size)
    (hEven : off % 2 = 0) :
    (boot0U16At off).toNat = (boot0ChunkTree.get 5 (off / 128) / pow2 ((off % 128) * 8)) % 65536 :=
      by
  unfold boot0U16At
  rw [BitVec.toNat_append]
  have h0 := boot0ByteAt_toNat off (by omega)
  have h1 := boot0ByteAt_toNat (off + 1) (by omega)
  have hDiv : (off + 1) / 128 = off / 128 := by omega
  have hMod : (off + 1) % 128 = off % 128 + 1 := by omega
  rw [hDiv, hMod] at h1
  have hb0 : (boot0ByteAt off).toBitVec.toNat = (boot0ByteAt off).toNat := rfl
  have hb1 : (boot0ByteAt (off + 1)).toBitVec.toNat = (boot0ByteAt (off + 1)).toNat := rfl
  rw [hb0, hb1, h0, h1]
  rw [or_shiftLeft_eq_add _ _ 8 (Nat.mod_lt _ (by decide))]
  have hExp : (off % 128 + 1) * 8 = (off % 128) * 8 + 8 := by omega
  rw [hExp, pow2_def]
  exact combine_u8_pair (boot0ChunkTree.get 5 (off / 128)) ((off % 128) * 8)

private theorem combine_u16_pair (c s : Nat) :
    (c / 2 ^ s) % 65536 + ((c / 2 ^ (s + 16)) % 65536) * 65536 = (c / 2 ^ s) % 0x100000000 := by
  rw [← div_mod_pow_shift c s 16]
  generalize c / 2 ^ s = q
  have h := Nat.div_add_mod (q % 0x100000000) 65536
  have h1 : (q % 0x100000000) % 65536 = q % 65536 :=
    Nat.mod_mod_of_dvd q (by decide : 65536 ∣ 0x100000000)
  have h2 : (q % 0x100000000) / 65536 = (q / 65536) % 65536 := by
    have : (0x100000000 : Nat) = 65536 * 65536 := rfl
    rw [this, Nat.mod_mul_right_div_self]
  omega

theorem boot0U32At_toNat (off : Nat) (hOff : off < 0x14004) (hEven : off % 2 = 0) :
    (boot0U32At off).toNat = rawU32Fast off := by
  have hSz : off + 4 ≤ bao1xBoot0Size := by unfold bao1xBoot0Size; omega
  have h01 : (boot0U32At off).toNat = (boot0U16At off).toNat +
    (boot0U16At (off + 2)).toNat * 65536 := by
    unfold boot0U32At boot0U16At
    have hb : ∀ k, (boot0ByteAt k).toBitVec.toNat = (boot0ByteAt k).toNat := fun _ => rfl
    have hlt : ∀ k, (boot0ByteAt k).toNat < 256 := fun k => (boot0ByteAt k).toBitVec.isLt
    simp only [BitVec.toNat_append, hb]
    have h12 : (boot0ByteAt (off + 1)).toNat <<< 8 ||| (boot0ByteAt off).toNat =
        (boot0ByteAt off).toNat + (boot0ByteAt (off + 1)).toNat * 256 :=
      or_shiftLeft_eq_add _ _ 8 (hlt off)
    have h34 : (boot0ByteAt (off + 3)).toNat <<< 8 ||| (boot0ByteAt (off + 2)).toNat =
        (boot0ByteAt (off + 2)).toNat + (boot0ByteAt (off + 3)).toNat * 256 :=
      or_shiftLeft_eq_add _ _ 8 (hlt (off + 2))
    rw [h12, h34]
    have h23 : (boot0ByteAt (off + 2)).toNat <<< 16 |||
        ((boot0ByteAt off).toNat + (boot0ByteAt (off + 1)).toNat * 256) =
        ((boot0ByteAt off).toNat + (boot0ByteAt (off + 1)).toNat * 256) +
        (boot0ByteAt (off + 2)).toNat * 65536 :=
      or_shiftLeft_eq_add _ _ 16 (by have := hlt off; have := hlt (off + 1); omega)
    rw [h23]
    have h4 : (boot0ByteAt (off + 3)).toNat <<< 24 |||
        (((boot0ByteAt off).toNat + (boot0ByteAt (off + 1)).toNat * 256) +
         (boot0ByteAt (off + 2)).toNat * 65536) =
        (((boot0ByteAt off).toNat + (boot0ByteAt (off + 1)).toNat * 256) +
         (boot0ByteAt (off + 2)).toNat * 65536) + (boot0ByteAt (off + 3)).toNat * 16777216 :=
      or_shiftLeft_eq_add _ _ 24
        (by have := hlt off; have := hlt (off + 1); have := hlt (off + 2); omega)
    rw [h4]; omega
  rw [h01, boot0U16At_toNat off (by omega) hEven, boot0U16At_toNat (off + 2) (by omega) (by omega)]
  delta rawU32Fast
  have hcLt : off / 128 < 704 := by omega
  have hc1Lt : off / 128 + 1 < 704 := by omega
  change _ = match Nat.ble (off % 128) 124 with
    | true => (shr1024 (getRomChunk (off / 128)) ((off % 128) * 8)) % 0x100000000
    | false =>
      (getRomChunk (off / 128) / cPow1008) % 0x10000 +
      (getRomChunk (off / 128 + 1) % 0x10000) * 0x10000
  by_cases hb : off % 128 ≤ 124
  · rw [show Nat.ble (off % 128) 124 = true from Nat.ble_eq_true_of_le hb]
    dsimp only
    rw [getRomChunk_eq _ hcLt, shr1024_eq _ _ (by omega)]
    have hDiv : (off + 2) / 128 = off / 128 := by omega
    have hMod : (off + 2) % 128 = off % 128 + 2 := by omega
    rw [hDiv, hMod, show (off % 128 + 2) * 8 = (off % 128) * 8 + 16 by omega, pow2_def, pow2_def]
    exact combine_u16_pair _ _
  · have hEq : off % 128 = 126 := by omega
    rw [show Nat.ble (off % 128) 124 = false from by rw [hEq]; rfl]
    dsimp only
    rw [getRomChunk_eq _ hcLt, getRomChunk_eq _ hc1Lt, cPow1008_eq]
    have hDiv : (off + 2) / 128 = off / 128 + 1 := by omega
    have hMod : (off + 2) % 128 = 0 := by omega
    rw [hDiv, hMod, hEq, show (126 : Nat) * 8 = 1008 from rfl, show (0 : Nat) * 8 = 0 from rfl,
      pow2_zero, Nat.div_one]

/-! ### Scanner Elimination (`bao1xBoot0_cfg_scan_b00..b10` → Universal Per-Offset Property) -/

private def allLeavesLt1024 : ChunkTree4 → Bool
  | .zero => true
  | .leaf v => Nat.ble (Nat.add v 1) pow2_1024
  | .node4 a b c d =>
    match allLeavesLt1024 a with
    | false => false
    | true => match allLeavesLt1024 b with
      | false => false
      | true => match allLeavesLt1024 c with
        | false => false
        | true => allLeavesLt1024 d

private theorem boot0_leaves_lt1024 :
    (allLeavesLt1024 boot0Bank00 && allLeavesLt1024 boot0Bank01 && allLeavesLt1024 boot0Bank02 &&
     allLeavesLt1024 boot0Bank03 && allLeavesLt1024 boot0Bank04 && allLeavesLt1024 boot0Bank05 &&
     allLeavesLt1024 boot0Bank06 && allLeavesLt1024 boot0Bank07 && allLeavesLt1024 boot0Bank08 &&
     allLeavesLt1024 boot0Bank09 && allLeavesLt1024 boot0Bank10 &&
     allLeavesLt1024 boot0EntryBank00 && allLeavesLt1024 boot0EntryBank01 && allLeavesLt1024
       boot0EntryBank02 &&
     allLeavesLt1024 boot0EntryBank03 && allLeavesLt1024 boot0EntryBank04 && allLeavesLt1024
       boot0EntryBank05 &&
     allLeavesLt1024 boot0EntryBank06 && allLeavesLt1024 boot0EntryBank07 && allLeavesLt1024
       boot0EntryBank08 &&
     allLeavesLt1024 boot0EntryBank09 && allLeavesLt1024 boot0EntryBank10) = true := Eq.refl true

private theorem lt_pow2_of_allLeavesLt1024_leaf {v : Nat}
    (h : allLeavesLt1024 (.leaf v) = true) : v < pow2 1024 := by
  unfold allLeavesLt1024 at h
  have hle : v + 1 ≤ pow2_1024 := Nat.le_of_ble_eq_true h
  rw [pow2_1024_eq] at hle; omega

private theorem getLeaf1_lt_pow2 {t : ChunkTree4} (ht : allLeavesLt1024 t = true) (q : Nat) :
    getLeaf1 t q < pow2 1024 := by
  have hPos : 0 < pow2 1024 := pow2_pos 1024
  cases t with
  | zero => exact hPos
  | leaf v => exact lt_pow2_of_allLeavesLt1024_leaf ht
  | node4 c0 c1 c2 c3 =>
    unfold allLeavesLt1024 at ht
    cases h0 : allLeavesLt1024 c0 with
    | false => rw [h0] at ht; cases ht
    | true =>
      rw [h0] at ht
      cases h1 : allLeavesLt1024 c1 with
      | false => rw [h1] at ht; cases ht
      | true =>
        rw [h1] at ht
        cases h2 : allLeavesLt1024 c2 with
        | false => rw [h2] at ht; cases ht
        | true =>
          rw [h2] at ht
          delta getLeaf1
          have hleaf : ∀ x : ChunkTree4, allLeavesLt1024 x = true →
              (match x with | .leaf v => v | _ => 0) < pow2 1024 := by
            intro x hx;
              cases x with | leaf v => exact lt_pow2_of_allLeavesLt1024_leaf hx | _ => exact hPos
          cases q with
          | zero => exact hleaf c0 h0
          | succ q => cases q with
            | zero => exact hleaf c1 h1
            | succ q => cases q with
              | zero => exact hleaf c2 h2
              | succ _ => exact hleaf c3 ht

private theorem checkSlot_congr {off cur1 cur2 mCode1 mCode2 mEnt1 mEnt2 : Nat}
    (hCur : cur1 % 0x100000000 = cur2 % 0x100000000)
    (hCode : mCode1 % 2 = mCode2 % 2)
    (hEnt : mEnt1 % 8 = mEnt2 % 8) :
    checkSlot off cur1 mCode1 mEnt1 = checkSlot off cur2 mCode2 mEnt2 := by
  have h128 : cur1 % 128 = cur2 % 128 := by
    rw [← Nat.mod_mod_of_dvd cur1 (by decide : 128 ∣ 0x100000000), hCur,
        Nat.mod_mod_of_dvd cur2 (by decide : 128 ∣ 0x100000000)]
  have h65536 : cur1 % 65536 = cur2 % 65536 := by
    rw [← Nat.mod_mod_of_dvd cur1 (by decide : 65536 ∣ 0x100000000), hCur,
        Nat.mod_mod_of_dvd cur2 (by decide : 65536 ∣ 0x100000000)]
  have hE0 : mEnt1 % 2 = mEnt2 % 2 := by omega
  have hE1 : (mEnt1 / 2) % 2 = (mEnt2 / 2) % 2 := by omega
  have hE2 : (mEnt1 / 4) % 2 = (mEnt2 / 4) % 2 := by omega
  delta checkSlot
  simp only [natDiv_eq, natMod_eq]
  rw [hCode, h128, h65536, hCur, hE0, hE1, hE2]

private theorem bool_match_and_true {b1 b2 : Bool}
    (h : (match b1 with | false => false | true => b2) = true) : b1 = true ∧ b2 = true := by
  cases b1 with
  | false => cases h
  | true => exact ⟨rfl, h⟩

private theorem check8_elim {off cur mCode mEnt : Nat}
    (h : check8 off cur mCode mEnt = true) :
    ∀ j < 8, checkSlot (off + 2 * j) (cur / 2 ^ (16 * j)) (mCode / 2 ^ j) (mEnt / 2 ^ j) = true :=
      by
  delta check8 at h
  obtain ⟨h0, h⟩ := bool_match_and_true h
  obtain ⟨h1, h⟩ := bool_match_and_true h
  obtain ⟨h2, h⟩ := bool_match_and_true h
  obtain ⟨h3, h⟩ := bool_match_and_true h
  obtain ⟨h4, h⟩ := bool_match_and_true h
  obtain ⟨h5, h⟩ := bool_match_and_true h
  obtain ⟨h6, h7⟩ := bool_match_and_true h
  simp only [natDiv_eq, natAdd_eq] at h0 h1 h2 h3 h4 h5 h6 h7
  intro j hj
  match j, hj with
  | 0, _ => simpa using h0
  | 1, _ => simpa using h1
  | 2, _ => simpa using h2
  | 3, _ => simpa using h3
  | 4, _ => simpa using h4
  | 5, _ => simpa using h5
  | 6, _ => simpa using h6
  | 7, _ => simpa using h7

private theorem check16_elim {off cur mCode mEnt : Nat}
    (h : check16 off cur mCode mEnt = true) :
    ∀ j < 16, checkSlot (off + 2 * j) (cur / 2 ^ (16 * j)) (mCode / 2 ^ j) (mEnt / 2 ^ j) = true :=
      by
  delta check16 at h
  obtain ⟨hLo, hHi⟩ := bool_match_and_true h
  simp only [natDiv_eq, natMod_eq, natAdd_eq] at hLo hHi
  intro j hj
  by_cases h8 : j < 8
  · have hs := check8_elim hLo j h8
    rw [← hs]
    refine checkSlot_congr ?_ rfl rfl
    have h144 : (0x1000000000000000000000000000000000000 : Nat) = 2 ^ 144 := by
      rw [← pow2_def, show (144 : Nat) = 72 + 72 from rfl, pow2_add, pow2_72]
    have hsplit : (144 : Nat) = 16 * j + (144 - 16 * j) := by omega
    have hge32 : 32 ≤ 144 - 16 * j := by omega
    rw [h144, hsplit, mod_pow_div_pow]
    exact (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hge32)).symm
  · have hj' : j - 8 < 8 := by omega
    have hs := check8_elim hHi (j - 8) hj'
    have hOff : off + 16 + 2 * (j - 8) = off + 2 * j := by omega
    have h128 : (0x100000000000000000000000000000000 : Nat) = 2 ^ 128 := by
      rw [← pow2_def, show (128 : Nat) = 64 + 64 from rfl, pow2_add, pow2_64]
    have hCur : (cur / 2 ^ 128) / 2 ^ (16 * (j - 8)) = cur / 2 ^ (16 * j) := by
      rw [div_mod_pow_shift, show 128 + 16 * (j - 8) = 16 * j by omega]
    have hMC : (mCode / 2 ^ 8) / 2 ^ (j - 8) = mCode / 2 ^ j := by
      rw [div_mod_pow_shift, show 8 + (j - 8) = j by omega]
    have hME : (mEnt / 2 ^ 8) / 2 ^ (j - 8) = mEnt / 2 ^ j := by
      rw [div_mod_pow_shift, show 8 + (j - 8) = j by omega]
    rw [hOff, h128, hCur, show (256 : Nat) = 2 ^ 8 from rfl, hMC, hME] at hs
    exact hs

private theorem div_pow2_eq (x a : Nat) : x / pow2 a = x / 2 ^ a := by rw [pow2_def]
private theorem mod_pow2_eq (x a : Nat) : x % pow2 a = x % 2 ^ a := by rw [pow2_def]
private theorem mul_pow2_eq (x a : Nat) : x * pow2 a = x * 2 ^ a := by rw [pow2_def]

private theorem add_mul_div_pow2 (a b k : Nat) :
    (a + b * pow2 k) / pow2 k = a / pow2 k + b :=
  Nat.add_mul_div_right a b (pow2_pos k)

private theorem mod_pow2_div_mod_pow2 (x a b c : Nat) (h : b + c ≤ a) :
    ((x % pow2 a) / pow2 b) % pow2 c = (x / pow2 b) % pow2 c := by
  have hsp : a = b + (a - b) := by omega
  rw [mod_pow2_eq, div_pow2_eq, div_pow2_eq, mod_pow2_eq, mod_pow2_eq, hsp, mod_pow_div_pow]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : c ≤ a - b))

private theorem mod_pow_div_mod_pow (x a b c : Nat) (h : b + c ≤ a) :
    ((x % 2 ^ a) / 2 ^ b) % 2 ^ c = (x / 2 ^ b) % 2 ^ c := by
  simpa only [pow2_def] using mod_pow2_div_mod_pow2 x a b c h

private theorem combine_mod_pow2 (x a b : Nat) :
    x % pow2 a + ((x / pow2 a) % pow2 b) * pow2 a = x % pow2 (a + b) := by
  rw [pow2_add, mod_pow2_eq, mod_pow2_eq, div_pow2_eq, mul_pow2_eq, pow2_def, pow2_def]
  have hdiv := Nat.div_add_mod (x % (2 ^ a * 2 ^ b)) (2 ^ a)
  have h1 : (x % (2 ^ a * 2 ^ b)) % 2 ^ a = x % 2 ^ a :=
    Nat.mod_mod_of_dvd x (Nat.dvd_mul_right _ _)
  have h2 : (x % (2 ^ a * 2 ^ b)) / 2 ^ a = (x / 2 ^ a) % 2 ^ b :=
    Nat.mod_mul_right_div_self x (2 ^ a) (2 ^ b)
  rw [h1, h2] at hdiv
  rw [Nat.mul_comm] at hdiv
  omega

private theorem scanLeafChunk_elim {cIdx c0 c1 mCode mEnt : Nat}
    (hcIdx : cIdx < 641)
    (hc0 : c0 = getRomChunk cIdx) (hc1 : c1 = getRomChunk (cIdx + 1))
    (hc0Lt : c0 < pow2 1024)
    (h : scanLeafChunk cIdx c0 c1 mCode mEnt = true) :
    ∀ j < 64,
      checkSlot (cIdx * 128 + 2 * j) (rawU32Fast (cIdx * 128 + 2 * j))
        (mCode / 2 ^ j) (mEnt / 2 ^ j) = true := by
  delta scanLeafChunk at h
  rw [show Nat.ble 641 cIdx = false from by
    cases hb : Nat.ble 641 cIdx with
    | false => rfl
    | true =>
      have := Nat.le_of_ble_eq_true hb
      omega] at h
  dsimp only at h
  cases hm0 : Nat.beq mCode 0 with
  | true =>
    rw [hm0] at h
    have hmc0 : mCode = 0 := Nat.eq_of_beq_eq_true hm0
    have hme0 : mEnt % 0x10000000000000000 = 0 := Nat.eq_of_beq_eq_true h
    intro j hj
    subst hmc0
    have hdiv0 : (0 : Nat) / 2 ^ j = 0 := Nat.zero_div _
    have hmeBit : (mEnt / 2 ^ j) % 2 = 0 := by
      have h1 := mod_pow_div_mod_pow mEnt 64 j 1 (by omega)
      rw [show (2 ^ 64 : Nat) = 0x10000000000000000 from rfl, hme0, Nat.zero_div] at h1
      simpa using h1.symm
    unfold checkSlot; rw [hdiv0]; change Nat.beq ((mEnt / 2 ^ j) % 2) 0 = true
    rw [hmeBit]; rfl
  | false =>
    rw [hm0] at h; dsimp only at h
    obtain ⟨hq0, h⟩ := bool_match_and_true h
    obtain ⟨hq1, h⟩ := bool_match_and_true h
    obtain ⟨hq2, hq3⟩ := bool_match_and_true h
    simp only [natDiv_eq, natMod_eq, natAdd_eq, natMul_eq] at hq0 hq1 hq2 hq3
    intro j hj
    have hRawEq : ∀ (k : Nat), k < 64 →
        rawU32Fast (cIdx * 128 + 2 * k) =
          ((c0 + (c1 % 65536) * pow2 1024) / pow2 (16 * k)) % 0x100000000 := by
      intro k hk
      unfold rawU32Fast
      have hDiv : (cIdx * 128 + 2 * k) / 128 = cIdx := by omega
      have hMod : (cIdx * 128 + 2 * k) % 128 = 2 * k := by omega
      simp only [natDiv_eq, natMod_eq, natAdd_eq, natMul_eq]
      rw [hDiv, hMod, ← hc0, ← hc1]
      by_cases h62 : 2 * k ≤ 124
      · rw [show Nat.ble (2 * k) 124 = true from Nat.ble_eq_true_of_le h62]
        dsimp only
        rw [shr1024_eq c0 (2 * k * 8) (by omega), show 2 * k * 8 = 16 * k by omega]
        have hmul : (c1 % 65536) * pow2 1024 =
          ((c1 % 65536) * pow2 (1024 - 16 * k)) * pow2 (16 * k) := by
          rw [Nat.mul_assoc, ← pow2_add, show (1024 - 16 * k) + 16 * k = 1024 by omega]
        rw [hmul, add_mul_div_pow2, div_pow2_eq]
        have hdvd : (0x100000000 : Nat) ∣ pow2 (1024 - 16 * k) := by
          rw [← pow2_32, pow2_def, pow2_def];
            exact Nat.pow_dvd_pow 2 (by omega : 32 ≤ 1024 - 16 * k)
        rcases hdvd with ⟨q, hq⟩
        rw [hq, Nat.mul_left_comm, Nat.add_mul_mod_self_left]
      · have hk63 : k = 63 := by omega
        subst hk63
        rw [show Nat.ble (2 * 63) 124 = false from rfl]
        dsimp only
        rw [cPow1008_eq, show (16 * 63 : Nat) = 1008 from rfl]
        have hmul : (c1 % 65536) * pow2 1024 = ((c1 % 65536) * pow2 16) * pow2 1008 := by
          rw [Nat.mul_assoc, ← pow2_add]
        rw [hmul, add_mul_div_pow2]
        have hloLt : c0 / pow2 1008 < 65536 := by
          have h1024 : pow2 1024 = pow2 1008 * 65536 := by
            rw [show (1024 : Nat) = 1008 + 16 from rfl, pow2_add, pow2_16]
          rw [h1024] at hc0Lt
          exact Nat.div_lt_of_lt_mul hc0Lt
        have hmodLo : (c0 / pow2 1008) % 65536 = c0 / pow2 1008 := Nat.mod_eq_of_lt hloLt
        have htotLt : c0 / pow2 1008 + c1 % 65536 * 65536 < 0x100000000 := by
          have := Nat.mod_lt c1 (by decide : 0 < 65536); omega
        rw [pow2_16, hmodLo, Nat.mod_eq_of_lt htotLt]
    have hCheckQ : ∀ (qi qVal mcQ meQ : Nat),
        qi < 4 → j / 16 = qi →
        qVal % pow2 272 = ((c0 + (c1 % 65536) * pow2 1024) / pow2 (256 * qi)) % pow2 272 →
        mcQ % 65536 = (mCode / 2 ^ (16 * qi)) % 65536 →
        meQ % 0x40000 = (mEnt / 2 ^ (16 * qi)) % 0x40000 →
        check16 (cIdx * 128 + 32 * qi) qVal mcQ meQ = true →
        checkSlot (cIdx * 128 + 2 * j) (rawU32Fast (cIdx * 128 + 2 * j)) (mCode / 2 ^ j)
          (mEnt / 2 ^ j) = true := by
      intro qi qVal mcQ meQ hqi hjq hqEq hmcQ hmeQ hck
      have hr : j % 16 < 16 := Nat.mod_lt j (by decide)
      have hs := check16_elim hck (j % 16) hr
      have hOffEq : cIdx * 128 + 32 * qi + 2 * (j % 16) = cIdx * 128 + 2 * j := by omega
      rw [hOffEq] at hs
      have hCongr : checkSlot (cIdx * 128 + 2 * j) (rawU32Fast (cIdx * 128 + 2 * j)) (mCode / 2 ^ j)
        (mEnt / 2 ^ j) =
          checkSlot (cIdx * 128 + 2 * j) (qVal / 2 ^ (16 * (j % 16))) (mcQ / 2 ^ (j % 16))
            (meQ / 2 ^ (j % 16)) := by
        refine checkSlot_congr ?_ ?_ ?_
        · rw [hRawEq j hj, Nat.mod_mod]
          have hA := mod_pow2_div_mod_pow2 qVal 272 (16 * (j % 16)) 32 (by omega)
          have hB :=
            mod_pow2_div_mod_pow2 ((c0 + (c1 % 65536) * pow2 1024) / pow2 (256 * qi)) 272
            (16 * (j % 16)) 32 (by omega)
          have hSh : ((c0 + (c1 % 65536) * pow2 1024) / pow2 (256 * qi)) / pow2 (16 * (j % 16)) =
              (c0 + (c1 % 65536) * pow2 1024) / pow2 (16 * j) := by
            rw [div_pow2_eq, div_pow2_eq, div_pow2_eq, div_mod_pow_shift,
              show 256 * qi + 16 * (j % 16) = 16 * j by omega]
          have hEq : (qVal / pow2 (16 * (j % 16))) % pow2 32 =
              (((c0 + (c1 % 65536) * pow2 1024) / pow2 (16 * j)) % pow2 32) := by
            rw [← hA, hqEq, hB, hSh]
          rw [pow2_32, div_pow2_eq] at hEq; exact hEq.symm
        · have h1 := mod_pow_div_mod_pow mcQ 16 (j % 16) 1 (by omega)
          have h2 := mod_pow_div_mod_pow (mCode / 2 ^ (16 * qi)) 16 (j % 16) 1 (by omega)
          have h3 : (mCode / 2 ^ (16 * qi)) / 2 ^ (j % 16) = mCode / 2 ^ j := by
            rw [div_mod_pow_shift, show 16 * qi + j % 16 = j by omega]
          have hEq : (mcQ / 2 ^ (j % 16)) % 2 ^ 1 = (mCode / 2 ^ j) % 2 ^ 1 := by
            rw [← h1, show (2 ^ 16 : Nat) = 65536 from rfl, hmcQ,
              ← show (2 ^ 16 : Nat) = 65536 from rfl, h2, h3]
          exact hEq.symm
        · have h1 := mod_pow_div_mod_pow meQ 18 (j % 16) 3 (by omega)
          have h2 := mod_pow_div_mod_pow (mEnt / 2 ^ (16 * qi)) 18 (j % 16) 3 (by omega)
          have h3 : (mEnt / 2 ^ (16 * qi)) / 2 ^ (j % 16) = mEnt / 2 ^ j := by
            rw [div_mod_pow_shift, show 16 * qi + j % 16 = j by omega]
          have hEq : (meQ / 2 ^ (j % 16)) % 2 ^ 3 = (mEnt / 2 ^ j) % 2 ^ 3 := by
            rw [← h1, show (2 ^ 18 : Nat) = 0x40000 from rfl, hmeQ,
              ← show (2 ^ 18 : Nat) = 0x40000 from rfl, h2, h3]
          exact hEq.symm
      exact hCongr.trans hs
    have hShiftC0 : ∀ (i : Nat), i ≤ 3 →
        (c0 + (c1 % 65536) * pow2 1024) / pow2 (256 * i) =
          c0 / pow2 (256 * i) + (c1 % 65536) * pow2 (1024 - 256 * i) := by
      intro i hi
      have hmul : (c1 % 65536) * pow2 1024 =
        ((c1 % 65536) * pow2 (1024 - 256 * i)) * pow2 (256 * i) := by
        rw [Nat.mul_assoc, ← pow2_add, show (1024 - 256 * i) + 256 * i = 1024 by omega]
      rw [hmul, add_mul_div_pow2]
    have hDropHi : ∀ (a b k : Nat), 272 ≤ k → (a + b * pow2 k) % pow2 272 = a % pow2 272 := by
      intro a b k hk
      have hdvd : pow2 272 ∣ pow2 k := by
        have hsp : k = 272 + (k - 272) := by omega
        exact ⟨pow2 (k - 272), by rw [← pow2_add, ← hsp]⟩
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Nat.mul_left_comm, Nat.add_mul_mod_self_left]
    have hDivStep : ∀ (x a b : Nat), (x / pow2 a) / pow2 b = x / pow2 (a + b) := fun x a b => by
      rw [div_pow2_eq, div_pow2_eq, div_pow2_eq, div_mod_pow_shift]
    have hqJ : j / 16 < 4 := by omega
    match hji : j / 16, hqJ with
    | 0, _ =>
      refine hCheckQ 0 _ _ _ (by decide) hji ?_
        (by rw [show 16 * 0 = 0 from rfl, Nat.pow_zero, Nat.div_one, Nat.mod_mod])
        (by rw [show 16 * 0 = 0 from rfl, Nat.pow_zero, Nat.div_one, Nat.mod_mod])
          (by simpa using hq0)
      rw [cPow256_eq, ← pow2_16, combine_mod_pow2 c0 256 16,
          show (256 + 16 : Nat) = 272 from rfl, Nat.mod_mod,
          pow2_16, hShiftC0 0 (by decide), hDropHi _ _ 1024 (by decide), pow2_zero, Nat.div_one]
    | 1, _ =>
      refine hCheckQ 1 _ _ _ (by decide) hji ?_
        (by rw [Nat.mod_mod, show (2 ^ (16 * 1) : Nat) = 65536 from rfl])
        (by rw [Nat.mod_mod, show (2 ^ (16 * 1) : Nat) = 65536 from rfl]) (by simpa using hq1)
      rw [cPow256_eq, ← pow2_16, combine_mod_pow2 (c0 / pow2 256) 256 16,
          show (256 + 16 : Nat) = 272 from rfl, Nat.mod_mod,
          pow2_16, hShiftC0 1 (by decide), hDropHi _ _ 768 (by decide)]
    | 2, _ =>
      refine hCheckQ 2 _ _ _ (by decide) hji ?_
        (by rw [Nat.mod_mod, show (2 ^ (16 * 2) : Nat) = 0x100000000 from rfl])
        (by rw [Nat.mod_mod, show (2 ^ (16 * 2) : Nat) = 0x100000000 from rfl]) (by simpa using hq2)
      rw [cPow256_eq, hDivStep, show (256 + 256 : Nat) = 512 from rfl,
          ← pow2_16, combine_mod_pow2 (c0 / pow2 512) 256 16,
          show (256 + 16 : Nat) = 272 from rfl, Nat.mod_mod,
          pow2_16, hShiftC0 2 (by decide), hDropHi _ _ 512 (by decide)]
    | 3, _ =>
      refine hCheckQ 3 _ _ _ (by decide) hji ?_
        (by rw [show (2 ^ (16 * 3) : Nat) = 0x1000000000000 from rfl])
        (by rw [show (2 ^ (16 * 3) : Nat) = 0x1000000000000 from rfl]) (by simpa using hq3)
      rw [cPow256_eq, hDivStep, hDivStep, show (256 + 256 + 256 : Nat) = 768 from rfl,
          hShiftC0 3 (by decide)]

private theorem scanGroup4_elim {g : ChunkTree4} {ci mc me : Nat}
    (hDepth : IsDepth3 1 g)
    (hLt : allLeavesLt1024 g = true)
    (_hCi : ci + 4 ≤ 644)
    (hChunks : ∀ k < 4, g.get 1 k = getRomChunk (ci + k))
    (h : scanGroup4 g ci mc me = true) :
    ∀ k < 4, ci + k < 641 →
      ∀ j < 64,
        checkSlot ((ci + k) * 128 + 2 * j) (rawU32Fast ((ci + k) * 128 + 2 * j))
          (mc / 2 ^ (64 * k + j)) (me / 2 ^ (64 * k + j)) = true := by
  cases g with
  | leaf _ => delta scanGroup4 at h; cases h
  | zero =>
    delta scanGroup4 at h
    obtain ⟨hmc0, hme0⟩ := Bool.and_eq_true _ _ |>.mp h
    have hmc : mc = 0 := Nat.eq_of_beq_eq_true hmc0
    have hme : me % pow2 256 = 0 := by rw [← cPow256_eq]; exact Nat.eq_of_beq_eq_true hme0
    intro k hk _ j hj
    subst hmc
    have hdiv0 : (0 : Nat) / 2 ^ (64 * k + j) = 0 := Nat.zero_div _
    have hmeBit : (me / 2 ^ (64 * k + j)) % 2 = 0 := by
      have h1 := mod_pow2_div_mod_pow2 me 256 (64 * k + j) 1 (by omega)
      rw [hme, Nat.zero_div] at h1
      simpa [div_pow2_eq, mod_pow2_eq] using h1.symm
    delta checkSlot; rw [hdiv0]; change Nat.beq ((me / 2 ^ (64 * k + j)) % 2) 0 = true
    rw [hmeBit]; rfl
  | node4 l0 l1 l2 l3 =>
    rcases hDepth with ⟨hd0, hd1, hd2, hd3⟩
    unfold allLeavesLt1024 at hLt
    obtain ⟨hl0, hLt⟩ := bool_match_and_true hLt
    obtain ⟨hl1, hLt⟩ := bool_match_and_true hLt
    obtain ⟨hl2, hl3⟩ := bool_match_and_true hLt
    delta scanGroup4 at h; dsimp only at h
    obtain ⟨hs0, h⟩ := bool_match_and_true h
    obtain ⟨hs1, h⟩ := bool_match_and_true h
    obtain ⟨hs2, hs3⟩ := bool_match_and_true h
    simp only [natDiv_eq, natMod_eq, natAdd_eq] at hs0 hs1 hs2 hs3
    have hc0 := hChunks 0 (by decide); rw [chunkTree4_get_step] at hc0;
      simp only [Nat.pow_zero, Nat.div_one, Nat.zero_mod, Nat.add_zero] at hc0
    have hc1 := hChunks 1 (by decide); rw [chunkTree4_get_step] at hc1;
      simp only [Nat.pow_zero, Nat.div_one, show (1 : Nat) % 4 = 1 from rfl] at hc1
    have hc2 := hChunks 2 (by decide); rw [chunkTree4_get_step] at hc2;
      simp only [Nat.pow_zero, Nat.div_one, show (2 : Nat) % 4 = 2 from rfl] at hc2
    have hc3 := hChunks 3 (by decide); rw [chunkTree4_get_step] at hc3;
      simp only [Nat.pow_zero, Nat.div_one, show (3 : Nat) % 4 = 3 from rfl] at hc3
    have hModDropMC : ∀ (k j : Nat), j < 64 →
        ((mc / 2 ^ (64 * k)) % 0x10000000000000000 / 2 ^ j) % 2 = (mc / 2 ^ (64 * k + j)) % 2 := by
      intro k j hj
      have h1 := mod_pow_div_mod_pow (mc / 2 ^ (64 * k)) 64 j 1 (by omega)
      rw [div_mod_pow_shift] at h1; exact h1
    have hModDropME : ∀ (k j : Nat), j < 64 →
        ((me / 2 ^ (64 * k)) % 0x40000000000000000 / 2 ^ j) % 8 = (me / 2 ^ (64 * k + j)) % 8 := by
      intro k j hj
      have h1 := mod_pow_div_mod_pow (me / 2 ^ (64 * k)) 66 j 3 (by omega)
      rw [div_mod_pow_shift] at h1; exact h1
    intro k hk hlt641 j hj
    match k, hk with
    | 0, _ =>
      have h0 : checkSlot (ci * 128 + 2 * j) (rawU32Fast (ci * 128 + 2 * j))
          (mc % 0x10000000000000000 / 2 ^ j) (me % 0x40000000000000000 / 2 ^ j) = true := by
        cases l0 <;> first | exact False.elim hd0 |
          (cases l1 <;> first | exact False.elim hd1 |
            exact scanLeafChunk_elim hlt641 hc0 hc1
              (by first | exact pow2_pos 1024 | exact lt_pow2_of_allLeavesLt1024_leaf hl0) hs0 j hj)
      rw [← h0];
        exact checkSlot_congr rfl (by simpa using (hModDropMC 0 j hj).symm)
        (by simpa using (hModDropME 0 j hj).symm)
    | 1, _ =>
      have h1 : checkSlot ((ci + 1) * 128 + 2 * j) (rawU32Fast ((ci + 1) * 128 + 2 * j))
          ((mc / 0x10000000000000000) % 0x10000000000000000 / 2 ^ j)
          ((me / 0x10000000000000000) % 0x40000000000000000 / 2 ^ j) = true := by
        cases l1 <;> first | exact False.elim hd1 |
          (cases l2 <;> first | exact False.elim hd2 |
            exact scanLeafChunk_elim hlt641 hc1 hc2
              (by first | exact pow2_pos 1024 | exact lt_pow2_of_allLeavesLt1024_leaf hl1) hs1 j hj)
      rw [← h1];
        exact checkSlot_congr rfl
        (by simpa [show (0x10000000000000000 : Nat) = 2 ^ 64 from rfl] using
        (hModDropMC 1 j hj).symm)
        (by simpa [show (0x10000000000000000 : Nat) = 2 ^ 64 from rfl] using
          (hModDropME 1 j hj).symm)
    | 2, _ =>
      have h2 : checkSlot ((ci + 2) * 128 + 2 * j) (rawU32Fast ((ci + 2) * 128 + 2 * j))
          ((mc / 0x100000000000000000000000000000000) % 0x10000000000000000 / 2 ^ j)
          ((me / 0x100000000000000000000000000000000) % 0x40000000000000000 / 2 ^ j) = true := by
        cases l2 <;> first | exact False.elim hd2 |
          (cases l3 <;> first | exact False.elim hd3 |
            exact scanLeafChunk_elim hlt641 hc2 hc3
              (by first | exact pow2_pos 1024 | exact lt_pow2_of_allLeavesLt1024_leaf hl2) hs2 j hj)
      have h128 : (0x100000000000000000000000000000000 : Nat) = 2 ^ 128 := by
        rw [← pow2_def, show (128 : Nat) = 64 + 64 from rfl, pow2_add, pow2_64]
      exact (checkSlot_congr rfl (by simpa [h128] using (hModDropMC 2 j hj).symm)
        (by simpa [h128] using (hModDropME 2 j hj).symm)).trans h2
    | 3, _ =>
      have h3 : checkSlot ((ci + 3) * 128 + 2 * j) (rawU32Fast ((ci + 3) * 128 + 2 * j))
          ((mc / 0x1000000000000000000000000000000000000000000000000) / 2 ^ j)
          ((me / 0x1000000000000000000000000000000000000000000000000) / 2 ^ j) = true := by
        cases l3 <;> first | exact False.elim hd3 |
          exact scanLeafChunk_elim hlt641 hc3 (by rw [Nat.add_assoc])
            (by first | exact pow2_pos 1024 | exact lt_pow2_of_allLeavesLt1024_leaf hl3) hs3 j hj
      have h192 : (0x1000000000000000000000000000000000000000000000000 : Nat) = 2 ^ 192 := by
        rw [← pow2_def, show (192 : Nat) = 128 + 64 from rfl, pow2_add,
          show (128 : Nat) = 64 + 64 from rfl, pow2_add, pow2_64]
      exact (checkSlot_congr rfl (by rw [h192, div_mod_pow_shift])
        (by rw [h192, div_mod_pow_shift])).trans h3

private theorem scanSub16_elim {t : ChunkTree4} {baseCIdx mc me : Nat}
    (hDepth : IsDepth3 2 t)
    (hLt : allLeavesLt1024 t = true)
    (hBase : baseCIdx + 16 ≤ 656)
    (hChunks : ∀ k < 16, t.get 2 k = getRomChunk (baseCIdx + k))
    (h : scanSub16 t baseCIdx mc me = true) :
    ∀ k < 16, baseCIdx + k < 641 →
      ∀ j < 64,
        checkSlot ((baseCIdx + k) * 128 + 2 * j) (rawU32Fast ((baseCIdx + k) * 128 + 2 * j))
          (mc / 2 ^ (64 * k + j)) (me / 2 ^ (64 * k + j)) = true := by
  cases t with
  | leaf _ => unfold scanSub16 at h; cases h
  | zero =>
    unfold scanSub16 at h
    obtain ⟨hmc0, hme0⟩ := Bool.and_eq_true _ _ |>.mp h
    have hmc : mc = 0 := Nat.eq_of_beq_eq_true hmc0
    have hme : me % pow2 1024 = 0 := by rw [← pow2_1024_eq]; exact Nat.eq_of_beq_eq_true hme0
    intro k hk _ j hj
    subst hmc
    have hdiv0 : (0 : Nat) / 2 ^ (64 * k + j) = 0 := Nat.zero_div _
    have hmeBit : (me / 2 ^ (64 * k + j)) % 2 = 0 := by
      have h1 := mod_pow2_div_mod_pow2 me 1024 (64 * k + j) 1 (by omega)
      rw [hme, Nat.zero_div] at h1
      simpa [div_pow2_eq, mod_pow2_eq] using h1.symm
    delta checkSlot; rw [hdiv0]; change Nat.beq ((me / 2 ^ (64 * k + j)) % 2) 0 = true
    rw [hmeBit]; rfl
  | node4 g0 g1 g2 g3 =>
    rcases hDepth with ⟨hd0, hd1, hd2, hd3⟩
    unfold allLeavesLt1024 at hLt
    obtain ⟨hl0, hLt⟩ := bool_match_and_true hLt
    obtain ⟨hl1, hLt⟩ := bool_match_and_true hLt
    obtain ⟨hl2, hl3⟩ := bool_match_and_true hLt
    delta scanSub16 at h; dsimp only at h
    obtain ⟨hs0, h⟩ := bool_match_and_true h
    obtain ⟨hs1, h⟩ := bool_match_and_true h
    obtain ⟨hs2, hs3⟩ := bool_match_and_true h
    simp only [natDiv_eq, natMod_eq, natAdd_eq] at hs0 hs1 hs2 hs3
    have hModDropMC : ∀ (qi r j : Nat), r < 4 → j < 64 →
        ((mc / pow2 (256 * qi)) % pow2 256 / 2 ^ (64 * r + j)) % 2 =
          (mc / 2 ^ (64 * (4 * qi + r) + j)) % 2 := by
      intro qi r j hr hj
      have h1 := mod_pow2_div_mod_pow2 (mc / pow2 (256 * qi)) 256 (64 * r + j) 1 (by omega)
      have h2 : ((mc / pow2 (256 * qi)) / pow2 (64 * r + j)) % 2 =
        (mc / 2 ^ (64 * (4 * qi + r) + j)) % 2 := by
        rw [div_pow2_eq, div_pow2_eq, div_mod_pow_shift,
          show 256 * qi + (64 * r + j) = 64 * (4 * qi + r) + j by omega]
      rw [div_pow2_eq, pow2_1] at h1
      exact h1.trans h2
    have hModDropME : ∀ (qi r j : Nat), r < 4 → j < 64 →
        ((me / pow2 (256 * qi)) % pow2 258 / 2 ^ (64 * r + j)) % 8 =
          (me / 2 ^ (64 * (4 * qi + r) + j)) % 8 := by
      intro qi r j hr hj
      have h1 := mod_pow2_div_mod_pow2 (me / pow2 (256 * qi)) 258 (64 * r + j) 3 (by omega)
      have h2 : ((me / pow2 (256 * qi)) / pow2 (64 * r + j)) % 8 =
        (me / 2 ^ (64 * (4 * qi + r) + j)) % 8 := by
        rw [div_pow2_eq, div_pow2_eq, div_mod_pow_shift,
          show 256 * qi + (64 * r + j) = 64 * (4 * qi + r) + j by omega]
      rw [div_pow2_eq, pow2_3] at h1
      exact h1.trans h2
    have hChSub : ∀ (qi r : Nat) (g : ChunkTree4), qi < 4 → r < 4 →
        (match qi with | 0 => g0 | 1 => g1 | 2 => g2 | _ => g3) = g →
        g.get 1 r = getRomChunk (baseCIdx + 4 * qi + r) := by
      intro qi r g hqi hr hg
      have hc := hChunks (4 * qi + r) (by omega)
      rw [chunkTree4_get_step, show ((4 * qi + r) / 4 ^ 1) % 4 = qi by omega] at hc
      have hhc : g.get 1 (4 * qi + r) = getRomChunk (baseCIdx + 4 * qi + r) := by
        rw [Nat.add_assoc]
        match qi, hqi with
        | 0, _ => subst hg; exact hc
        | 1, _ => subst hg; exact hc
        | 2, _ => subst hg; exact hc
        | 3, _ => subst hg; exact hc
      have hmod1 : g.get 1 r = g.get 1 (4 * qi + r) := by
        cases g with
        | zero => rfl
        | leaf _ => rfl
        | node4 a0 a1 a2 a3 =>
          rw [chunkTree4_get_step, chunkTree4_get_step]
          have hrem : (r / 4 ^ 0) % 4 = ((4 * qi + r) / 4 ^ 0) % 4 := by omega
          rw [hrem]
          have hlt4 : ((4 * qi + r) / 4 ^ 0) % 4 < 4 := Nat.mod_lt _ (by decide)
          have h0 : ∀ x : ChunkTree4, x.get 0 r = x.get 0 (4 * qi + r) := fun x => by
            cases x <;> rfl
          match ((4 * qi + r) / 4 ^ 0) % 4, hlt4 with
          | 0, _ => exact h0 a0 | 1, _ => exact h0 a1 | 2, _ => exact h0 a2 | 3, _ => exact h0 a3
      rw [hmod1, hhc]
    intro k hk hlt641 j hj
    have hq4 : k / 4 < 4 := by omega
    match hkq : k / 4, hq4 with
    | 0, _ =>
      have hr : k % 4 < 4 := Nat.mod_lt k (by decide)
      have h0 :=
        scanGroup4_elim hd0 hl0 (by omega)
        (fun r hr => by simpa using hChSub 0 r g0 (by decide) hr rfl) hs0 (k % 4) hr (by omega) j hj
      have hkEq : k % 4 = k := by omega
      rw [hkEq, cPow256_eq, pow2_258_eq] at h0
      have hMC := hModDropMC 0 k j (by omega) hj;
        rw [show 256 * 0 = 0 from rfl, pow2_zero, Nat.div_one] at hMC
      have hME := hModDropME 0 k j (by omega) hj;
        rw [show 256 * 0 = 0 from rfl, pow2_zero, Nat.div_one] at hME
      exact (checkSlot_congr rfl (by simpa using hMC.symm) (by simpa using hME.symm)).trans h0
    | 1, _ =>
      have hr : k % 4 < 4 := Nat.mod_lt k (by decide)
      have h1 :=
        scanGroup4_elim hd1 hl1 (by omega) (fun r hr => hChSub 1 r g1 (by decide) hr rfl) hs1
        (k % 4) hr (by omega) j hj
      have hkEq : baseCIdx + 4 + k % 4 = baseCIdx + k := by omega
      rw [hkEq, cPow256_eq, pow2_258_eq] at h1
      rw [← h1];
        exact checkSlot_congr rfl
        (by simpa [show 4 * 1 + k % 4 = k by omega] using (hModDropMC 1 (k % 4) j hr hj).symm)
        (by simpa [show 4 * 1 + k % 4 = k by omega] using (hModDropME 1 (k % 4) j hr hj).symm)
    | 2, _ =>
      have hr : k % 4 < 4 := Nat.mod_lt k (by decide)
      have h2 :=
        scanGroup4_elim hd2 hl2 (by omega) (fun r hr => hChSub 2 r g2 (by decide) hr rfl) hs2
        (k % 4) hr (by omega) j hj
      have hkEq : baseCIdx + 8 + k % 4 = baseCIdx + k := by omega
      rw [hkEq, pow2_512_eq, cPow256_eq, pow2_258_eq] at h2
      rw [← h2];
        exact checkSlot_congr rfl
        (by simpa [show 4 * 2 + k % 4 = k by omega] using (hModDropMC 2 (k % 4) j hr hj).symm)
        (by simpa [show 4 * 2 + k % 4 = k by omega] using (hModDropME 2 (k % 4) j hr hj).symm)
    | 3, _ =>
      have hr : k % 4 < 4 := Nat.mod_lt k (by decide)
      have h3 :=
        scanGroup4_elim hd3 hl3 (by omega) (fun r hr => hChSub 3 r g3 (by decide) hr rfl) hs3
        (k % 4) hr (by omega) j hj
      have hkEq : baseCIdx + 12 + k % 4 = baseCIdx + k := by omega
      rw [hkEq, pow2_768_eq] at h3
      have hDiv768 : ∀ x a, (x / pow2 768) / 2 ^ a = x / 2 ^ (768 + a) := fun x a =>
        div_pow2_div x 768 a
      exact (checkSlot_congr rfl
        (by rw [hDiv768, show 768 + (64 * (k % 4) + j) = 64 * k + j by omega])
        (by rw [hDiv768, show 768 + (64 * (k % 4) + j) = 64 * k + j by omega])).trans h3

private theorem getEntryLeaf_bank10_tail :
    getEntryLeaf 40 = 2 ∧ getEntryLeaf 41 = 0 ∧ getEntryLeaf 42 = 0 ∧
    getEntryLeaf 43 = 0 ∧ getEntryLeaf 44 = 0 := by decide

private theorem bank_off_eq (b q k j d : Nat) :
    (b * 4 + q) * 2048 + 2 * (64 * k + j) + 2 * d = ((b * 64 + 16 * q + k) * 128 + 2 * j) + 2 * d :=
      by
  omega

private theorem scanBank_elim {bankTree codeBank entryBank nextEntryBank : ChunkTree4}
  {bankIdx : Nat}
    (hB : bankIdx < 11)
    (hDepth : IsDepth3 3 bankTree)
    (hLt : allLeavesLt1024 bankTree = true)
    (hEntLt : allLeavesLt1024 entryBank = true)
    (hBankChunks : ∀ k < 64, bankTree.get 3 k = getRomChunk (bankIdx * 64 + k))
    (hCodeEq : ∀ q < 4, getLeaf1 codeBank q = getCodeLeaf (bankIdx * 4 + q))
    (hEntEq : ∀ q < 4, getLeaf1 entryBank q = getEntryLeaf (bankIdx * 4 + q))
    (hNextEntEq : getLeaf1 nextEntryBank 0 = getEntryLeaf (bankIdx * 4 + 4))
    (h : scanBank bankTree bankIdx codeBank entryBank nextEntryBank = true) :
    ∀ off, bankIdx * 8192 ≤ off → off < (bankIdx + 1) * 8192 → off < 0x14004 → off % 2 = 0 →
      checkSlot off (rawU32Fast off)
        (if inBoot0CodeOff off then 1 else 0)
        ((if inBoot0EntryOff off then 1 else 0) +
         (if inBoot0EntryOff (off + 2) then 2 else 0) +
         (if inBoot0EntryOff (off + 4) then 4 else 0)) = true := by
  cases bankTree with
  | zero | leaf _ => delta scanBank at h; cases h
  | node4 s0 s1 s2 s3 =>
    rcases hDepth with ⟨hd0, hd1, hd2, hd3⟩
    unfold allLeavesLt1024 at hLt
    obtain ⟨hl0, hLt⟩ := bool_match_and_true hLt
    obtain ⟨hl1, hLt⟩ := bool_match_and_true hLt
    obtain ⟨hl2, hl3⟩ := bool_match_and_true hLt
    delta scanBank at h; dsimp only at h
    obtain ⟨hs0, h⟩ := bool_match_and_true h
    obtain ⟨hs1, h⟩ := bool_match_and_true h
    obtain ⟨hs2, hs3⟩ := bool_match_and_true h
    simp only [natMod_eq, natAdd_eq, natMul_eq] at hs0 hs1 hs2 hs3
    -- Helper: connect `(eCur + (eNext % 4) * pow2 1024) / 2 ^ (h + d) % 2` to `inBoot0EntryOff`
    have hEntBit : ∀ (q : Nat) (hIdx : Nat) (d : Nat),
        q < 4 → hIdx < 1024 → d < 3 →
        (((getEntryLeaf (bankIdx * 4 + q) + (getEntryLeaf (bankIdx * 4 + q + 1) % 4) * pow2 1024) /
          2 ^ (hIdx + d)) % 2) =
          if inBoot0EntryOff ((bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d) then 1 else 0 := by
      intro q hIdx d hq hh hd
      obtain ⟨he40, he41, he42, he43, he44⟩ := getEntryLeaf_bank10_tail
      have heLt : getEntryLeaf (bankIdx * 4 + q) < pow2 1024 := by
        rw [← hEntEq q hq]; exact getLeaf1_lt_pow2 hEntLt q
      have hOffEven : ((bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d) % 2 = 0 := by omega
      by_cases h1024 : hIdx + d < 1024
      · have hL : ((bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d) / 2048 = bankIdx * 4 + q := by omega
        have hR : (((bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d) / 2) % 1024 = hIdx + d := by omega
        rw [bit_of_add_hi_pow2 _ _ 1024 (hIdx + d) h1024]
        unfold inBoot0EntryOff
        by_cases hBound : (bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d ≤ 0x14003
        · rw [show Nat.ble ((bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d) 0x14003 =
          true from Nat.ble_eq_true_of_le hBound]
          simp only [natDiv_eq, natMod_eq, hOffEven, show Nat.beq 0 0 = true from rfl, hL, hR]
          rw [shr1024_eq _ _ h1024]
          have hlt2 : (getEntryLeaf (bankIdx * 4 + q) / 2 ^ (hIdx + d)) % 2 < 2 :=
            Nat.mod_lt _ (by decide)
          match (getEntryLeaf (bankIdx * 4 + q) / 2 ^ (hIdx + d)) % 2, hlt2 with
          | 0, _ => rfl | 1, _ => rfl
        · have hB10 : bankIdx = 10 := by omega
          subst hB10
          rw [show Nat.ble ((10 * 4 + q) * 2048 + 2 * hIdx + 2 * d) 0x14003 = false from by
            cases hb : Nat.ble ((10 * 4 + q) * 2048 + 2 * hIdx + 2 * d) 0x14003 with
            | false => rfl | true => have := Nat.le_of_ble_eq_true hb; omega]
          have hqCase : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
          rcases hqCase with rfl | rfl | rfl | rfl
          · have hge2 : 2 ≤ hIdx + d := by omega
            rw [show 10 * 4 + 0 = 40 from rfl, he40]
            have hZero : 2 / 2 ^ (hIdx + d) = 0 :=
              Nat.div_eq_of_lt
                (Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hge2))
            rw [hZero]; rfl
          · rw [show 10 * 4 + 1 = 41 from rfl, he41, Nat.zero_div]; rfl
          · rw [show 10 * 4 + 2 = 42 from rfl, he42, Nat.zero_div]; rfl
          · rw [show 10 * 4 + 3 = 43 from rfl, he43, Nat.zero_div]; rfl
      · have hge : 1024 ≤ hIdx + d := by omega
        have hSub : hIdx + d - 1024 < 2 := by omega
        have hL : ((bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d) / 2048 = bankIdx * 4 + q + 1 :=
          by omega
        have hR : (((bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d) / 2) % 1024 = hIdx + d - 1024 :=
          by omega
        rw [bit_of_add_hi_ge_pow2 _ _ 1024 (hIdx + d) heLt hge]
        have hMod4 : ((getEntryLeaf (bankIdx * 4 + q + 1) % 4) / 2 ^ (hIdx + d - 1024)) % 2 =
            (getEntryLeaf (bankIdx * 4 + q + 1) / 2 ^ (hIdx + d - 1024)) % 2 :=
          mod_pow_div_mod_pow _ 2 (hIdx + d - 1024) 1 (by omega)
        rw [hMod4]
        unfold inBoot0EntryOff
        have hBound : (bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d ≤ 0x14003 ∨
          bankIdx = 10 := by omega
        rcases hBound with hb | rfl
        · rw [show Nat.ble ((bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d) 0x14003 =
          true from Nat.ble_eq_true_of_le hb]
          simp only [natDiv_eq, natMod_eq, hOffEven, show Nat.beq 0 0 = true from rfl, hL, hR]
          rw [shr1024_eq _ _ (by omega)]
          have hlt2 : (getEntryLeaf (bankIdx * 4 + q + 1) / 2 ^ (hIdx + d - 1024)) % 2 < 2 :=
            Nat.mod_lt _ (by decide)
          match (getEntryLeaf (bankIdx * 4 + q + 1) / 2 ^ (hIdx + d - 1024)) % 2, hlt2 with
          | 0, _ => rfl | 1, _ => rfl
        · have hZeroLeaf : getEntryLeaf (10 * 4 + q + 1) = 0 := by
            have hqCase : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
            rcases hqCase with rfl | rfl | rfl | rfl
            · exact he41
            · exact he42
            · exact he43
            · exact he44
          rw [hZeroLeaf, Nat.zero_div, Nat.zero_mod,
              show Nat.ble ((10 * 4 + q) * 2048 + 2 * hIdx + 2 * d) 0x14003 = false from by
                cases hb : Nat.ble ((10 * 4 + q) * 2048 + 2 * hIdx + 2 * d) 0x14003 with
                | false => rfl | true => have := Nat.le_of_ble_eq_true hb; omega]
          rfl
    have hSubCh : ∀ (qi k : Nat) (s : ChunkTree4), qi < 4 → k < 16 →
        (match qi with | 0 => s0 | 1 => s1 | 2 => s2 | _ => s3) = s →
        s.get 2 k = getRomChunk (bankIdx * 64 + 16 * qi + k) := by
      intro qi k s hqi hk hs
      have hc := hBankChunks (16 * qi + k) (by omega)
      rw [chunkTree4_get_step, show ((16 * qi + k) / 4 ^ 2) % 4 = qi by omega] at hc
      have hhc : s.get 2 (16 * qi + k) = getRomChunk (bankIdx * 64 + 16 * qi + k) := by
        rw [Nat.add_assoc]
        match qi, hqi with
        | 0, _ => subst hs; exact hc
        | 1, _ => subst hs; exact hc
        | 2, _ => subst hs; exact hc
        | 3, _ => subst hs; exact hc
      have hmod2 : s.get 2 k = s.get 2 (16 * qi + k) := by
        have hgen : ∀ (d : Nat) (t : ChunkTree4) (x y : Nat), x % 4 ^ d = y % 4 ^ d →
          t.get d x = t.get d y := by
          intro d; induction d with
          | zero => intro t x y _; cases t <;> rfl
          | succ d ih =>
            intro t x y hxy
            cases t with
            | zero => rfl | leaf _ => rfl
            | node4 a0 a1 a2 a3 =>
              rw [chunkTree4_get_step, chunkTree4_get_step]
              have hq' : (x / 4 ^ d) % 4 = (y / 4 ^ d) % 4 := by
                have h1' : (x % (4 ^ d * 4)) / 4 ^ d = (y % (4 ^ d * 4)) / 4 ^ d :=
                  by rw [← Nat.pow_succ, hxy]
                simpa [Nat.mod_mul_right_div_self] using h1'
              have hr' : x % 4 ^ d = y % 4 ^ d := by
                have hdvd : 4 ^ d ∣ 4 ^ (d + 1) := Nat.pow_dvd_pow 4 (Nat.le_succ d)
                rw [← Nat.mod_mod_of_dvd x hdvd, hxy, Nat.mod_mod_of_dvd y hdvd]
              rw [hq']
              have hlt4 : (y / 4 ^ d) % 4 < 4 := Nat.mod_lt _ (by decide)
              match (y / 4 ^ d) % 4, hlt4 with
              | 0, _ => exact ih a0 x y hr' | 1, _ => exact ih a1 x y hr'
              | 2, _ => exact ih a2 x y hr' | 3, _ => exact ih a3 x y hr'
        exact hgen 2 s k (16 * qi + k) (by omega)
      rw [hmod2, hhc]
    intro off hLo hHi hLtMax hEven
    let q := (off - bankIdx * 8192) / 2048
    let k := ((off - bankIdx * 8192) % 2048) / 128
    let j := (off % 128) / 2
    have hqLt : q < 4 := by omega
    have hkLt : k < 16 := by omega
    have hjLt : j < 64 := by omega
    have hOffEq : (bankIdx * 64 + 16 * q + k) * 128 + 2 * j = off := by omega
    have hIdxEq : 64 * k + j = (off / 2) % 1024 := by omega
    have hLeafEq : off / 2048 = bankIdx * 4 + q := by omega
    have hCodeBit : (getCodeLeaf (bankIdx * 4 + q) / 2 ^ (64 * k + j)) % 2 =
        if inBoot0CodeOff off then 1 else 0 := by
      unfold inBoot0CodeOff
      rw [show Nat.ble off 0x14003 = true from Nat.ble_eq_true_of_le (by omega)]
      simp only [natDiv_eq, natMod_eq, hEven, show Nat.beq 0 0 = true from rfl, hLeafEq, ← hIdxEq]
      rw [shr1024_eq _ _ (by omega)]
      have hlt2 : (getCodeLeaf (bankIdx * 4 + q) / 2 ^ (64 * k + j)) % 2 < 2 :=
        Nat.mod_lt _ (by decide)
      match (getCodeLeaf (bankIdx * 4 + q) / 2 ^ (64 * k + j)) % 2, hlt2 with
      | 0, _ => rfl | 1, _ => rfl
    have hFinish : ∀ (mc me : Nat),
        mc = getCodeLeaf (bankIdx * 4 + q) →
        me = getEntryLeaf (bankIdx * 4 + q) + (getEntryLeaf (bankIdx * 4 + q + 1) % 4) * pow2 1024 →
        checkSlot ((bankIdx * 64 + 16 * q + k) * 128 + 2 * j)
          (rawU32Fast ((bankIdx * 64 + 16 * q + k) * 128 + 2 * j))
          (mc / 2 ^ (64 * k + j)) (me / 2 ^ (64 * k + j)) = true →
        checkSlot off (rawU32Fast off) (if inBoot0CodeOff off then 1 else 0)
          ((if inBoot0EntryOff off then 1 else 0) + (if inBoot0EntryOff (off + 2) then 2 else 0) +
            (if inBoot0EntryOff (off + 4) then 4 else 0)) = true := by
      intro mc me hmc hme hck
      rw [hOffEq] at hck
      have hCongr :
          checkSlot off (rawU32Fast off) (if inBoot0CodeOff off then 1 else 0)
            ((if inBoot0EntryOff off then 1 else 0) + (if inBoot0EntryOff (off + 2) then 2 else 0) +
              (if inBoot0EntryOff (off + 4) then 4 else 0)) =
          checkSlot off (rawU32Fast off) (mc / 2 ^ (64 * k + j)) (me / 2 ^ (64 * k + j)) := by
        refine checkSlot_congr rfl ?_ ?_
        · rw [hmc, hCodeBit]; cases inBoot0CodeOff off <;> rfl
        · rw [hme]
          have hb0 := hEntBit q (64 * k + j) 0 hqLt (by omega) (by decide)
          have hb1 := hEntBit q (64 * k + j) 1 hqLt (by omega) (by decide)
          have hb2 := hEntBit q (64 * k + j) 2 hqLt (by omega) (by decide)
          have ho0 : (bankIdx * 4 + q) * 2048 + 2 * (64 * k + j) + 2 * 0 = off := by
            rw [bank_off_eq, hOffEq, Nat.mul_zero, Nat.add_zero]
          have ho1 : (bankIdx * 4 + q) * 2048 + 2 * (64 * k + j) + 2 * 1 = off + 2 := by
            rw [bank_off_eq, hOffEq]
          have ho2 : (bankIdx * 4 + q) * 2048 + 2 * (64 * k + j) + 2 * 2 = off + 4 := by
            rw [bank_off_eq, hOffEq]
          rw [ho0] at hb0; rw [ho1] at hb1; rw [ho2] at hb2
          generalize
            (getEntryLeaf (bankIdx * 4 + q) + getEntryLeaf (bankIdx * 4 + q + 1) % 4 * pow2 1024) =
            M at hb0 hb1 hb2 ⊢
          have hM1 : (M / 2 ^ (64 * k + j) / 2) % 2 = (M / 2 ^ (64 * k + j + 1)) % 2 := by
            rw [show (2 : Nat) = 2 ^ 1 from rfl, div_mod_pow_shift]
          have hM2 : (M / 2 ^ (64 * k + j) / 4) % 2 = (M / 2 ^ (64 * k + j + 2)) % 2 := by
            rw [show (4 : Nat) = 2 ^ 2 from rfl, div_mod_pow_shift]
          rw [Nat.add_zero] at hb0
          generalize M / 2 ^ (64 * k + j) = X at hM1 hM2 hb0 ⊢
          have hb0' : X % 2 = if inBoot0EntryOff off then 1 else 0 := hb0
          have hb1' : (X / 2) % 2 = if inBoot0EntryOff (off + 2) then 1 else 0 := hM1.trans hb1
          have hb2' : (X / 4) % 2 = if inBoot0EntryOff (off + 4) then 1 else 0 := hM2.trans hb2
          have hEq8 : X % 8 = (X % 2) + 2 * ((X / 2) % 2) + 4 * ((X / 4) % 2) := by omega
          rw [hEq8, hb0', hb1', hb2']
          cases inBoot0EntryOff off <;> cases inBoot0EntryOff (off + 2) <;> cases inBoot0EntryOff
            (off + 4) <;> rfl
      exact hCongr.trans hck
    match hqv : q, hqLt with
    | 0, _ =>
      have h0 :=
        scanSub16_elim hd0 hl0 (by omega)
        (fun k hk => by simpa using hSubCh 0 k s0 (by decide) hk rfl) hs0 k hkLt (by omega) j hjLt
      refine hFinish _ _ (hCodeEq 0 (by decide)) ?_ (by simpa [hqv] using h0)
      rw [hEntEq 0 (by decide), hEntEq 1 (by decide), pow2_1024_eq]
    | 1, _ =>
      have h1 :=
        scanSub16_elim hd1 hl1 (by omega) (fun k hk => hSubCh 1 k s1 (by decide) hk rfl) hs1 k hkLt
        (by omega) j hjLt
      refine hFinish _ _ (hCodeEq 1 (by decide)) ?_ (by simpa [hqv] using h1)
      rw [hEntEq 1 (by decide), hEntEq 2 (by decide), pow2_1024_eq]
    | 2, _ =>
      have h2 :=
        scanSub16_elim hd2 hl2 (by omega) (fun k hk => hSubCh 2 k s2 (by decide) hk rfl) hs2 k hkLt
        (by omega) j hjLt
      refine hFinish _ _ (hCodeEq 2 (by decide)) ?_ (by simpa [hqv] using h2)
      rw [hEntEq 2 (by decide), hEntEq 3 (by decide), pow2_1024_eq]
    | 3, _ =>
      have h3 :=
        scanSub16_elim hd3 hl3 (by omega) (fun k hk => hSubCh 3 k s3 (by decide) hk rfl) hs3 k hkLt
        (by omega) j hjLt
      refine hFinish _ _ (hCodeEq 3 (by decide)) ?_ (by simpa [hqv] using h3)
      rw [hEntEq 3 (by decide), hNextEntEq, pow2_1024_eq]

/-- **Universal Whole-Binary Scanner Theorem (`boot0_scan_all_slots`):**
For EVERY 2-byte aligned offset `off < 0x14004` (`[0x6000_0000, 0x6001_4004)`), `checkSlot`
succeeds on the exact bytes of `bao1x-boot0.img`! -/
theorem boot0_scan_all_slots (off : Nat) (hLt : off < 0x14004) (hEven : off % 2 = 0) :
    checkSlot off (rawU32Fast off)
      (if inBoot0CodeOff off then 1 else 0)
      ((if inBoot0EntryOff off then 1 else 0) +
       (if inBoot0EntryOff (off + 2) then 2 else 0) +
       (if inBoot0EntryOff (off + 4) then 4 else 0)) = true := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10⟩ := boot0Banks_depth3
  have hL := boot0_leaves_lt1024
  simp only [Bool.and_eq_true] at hL
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlb0, hlb1⟩, hlb2⟩, hlb3⟩, hlb4⟩, hlb5⟩, hlb6⟩, hlb7⟩, hlb8⟩, hlb9⟩,
    hlb10⟩,
    hle0⟩, hle1⟩, hle2⟩, hle3⟩, hle4⟩, hle5⟩, hle6⟩, hle7⟩, hle8⟩, hle9⟩, hle10⟩ := hL
  have hRomB : ∀ (b k : Nat) (t : ChunkTree4), b < 11 → k < 64 → IsDepth3 3 t →
      (match b with
        | 0 => boot0Bank00 | 1 => boot0Bank01 | 2 => boot0Bank02 | 3 => boot0Bank03
        | 4 => boot0Bank04 | 5 => boot0Bank05 | 6 => boot0Bank06 | 7 => boot0Bank07
        | 8 => boot0Bank08 | 9 => boot0Bank09 | 10 => boot0Bank10 | _ => .zero) = t →
      t.get 3 k = getRomChunk (b * 64 + k) := by
    intro b k t hb hk ht hteq
    delta getRomChunk
    simp only
      [natDiv_eq, natMod_eq, show (b * 64 + k) / 64 = b by omega,
      show (b * 64 + k) % 64 = k by omega]
    match b, hb with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ =>
      subst hteq; exact (treeGet3_eq_get _ ht k).symm
  have hCodeB : ∀ (b q : Nat) (t : ChunkTree4), b < 11 → q < 4 →
      (match b with
        | 0 => boot0CodeBank00 | 1 => boot0CodeBank01 | 2 => boot0CodeBank02 | 3 => boot0CodeBank03
        | 4 => boot0CodeBank04 | 5 => boot0CodeBank05 | 6 => boot0CodeBank06 | 7 => boot0CodeBank07
        | 8 => boot0CodeBank08 | 9 => boot0CodeBank09 | 10 => boot0CodeBank10 | _ => .zero) = t →
      getLeaf1 t q = getCodeLeaf (b * 4 + q) := by
    intro b q t hb hq hteq
    delta getCodeLeaf
    simp only
      [natDiv_eq, natMod_eq, show (b * 4 + q) / 4 = b by omega, show (b * 4 + q) % 4 = q by omega]
    match b, hb with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ =>
      subst hteq; rfl
  have hEntB : ∀ (b q : Nat) (t : ChunkTree4), b < 11 → q < 4 →
      (match b with
        | 0 => boot0EntryBank00 | 1 => boot0EntryBank01 | 2 => boot0EntryBank02 | 3 =>
          boot0EntryBank03
        | 4 => boot0EntryBank04 | 5 => boot0EntryBank05 | 6 => boot0EntryBank06 | 7 =>
          boot0EntryBank07
        | 8 => boot0EntryBank08 | 9 => boot0EntryBank09 | 10 => boot0EntryBank10 | _ => .zero) = t →
      getLeaf1 t q = getEntryLeaf (b * 4 + q) := by
    intro b q t hb hq hteq
    delta getEntryLeaf
    simp only
      [natDiv_eq, natMod_eq, show (b * 4 + q) / 4 = b by omega, show (b * 4 + q) % 4 = q by omega]
    match b, hb with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ =>
      subst hteq; rfl
  have hbk : off / 8192 < 11 := by omega
  match hbv : off / 8192, hbk with
  | 0, _ =>
    exact scanBank_elim (by decide) hd0 hlb0 hle0
      (fun k hk => hRomB 0 k _ (by decide) hk hd0 rfl)
      (fun q hq => hCodeB 0 q _ (by decide) hq rfl)
      (fun q hq => hEntB 0 q _ (by decide) hq rfl)
      (hEntB 1 0 _ (by decide) (by decide) rfl)
      bao1xBoot0_cfg_scan_b00 off (by omega) (by omega) hLt hEven
  | 1, _ =>
    exact scanBank_elim (by decide) hd1 hlb1 hle1
      (fun k hk => hRomB 1 k _ (by decide) hk hd1 rfl)
      (fun q hq => hCodeB 1 q _ (by decide) hq rfl)
      (fun q hq => hEntB 1 q _ (by decide) hq rfl)
      (hEntB 2 0 _ (by decide) (by decide) rfl)
      bao1xBoot0_cfg_scan_b01 off (by omega) (by omega) hLt hEven
  | 2, _ =>
    exact scanBank_elim (by decide) hd2 hlb2 hle2
      (fun k hk => hRomB 2 k _ (by decide) hk hd2 rfl)
      (fun q hq => hCodeB 2 q _ (by decide) hq rfl)
      (fun q hq => hEntB 2 q _ (by decide) hq rfl)
      (hEntB 3 0 _ (by decide) (by decide) rfl)
      bao1xBoot0_cfg_scan_b02 off (by omega) (by omega) hLt hEven
  | 3, _ =>
    exact scanBank_elim (by decide) hd3 hlb3 hle3
      (fun k hk => hRomB 3 k _ (by decide) hk hd3 rfl)
      (fun q hq => hCodeB 3 q _ (by decide) hq rfl)
      (fun q hq => hEntB 3 q _ (by decide) hq rfl)
      (hEntB 4 0 _ (by decide) (by decide) rfl)
      bao1xBoot0_cfg_scan_b03 off (by omega) (by omega) hLt hEven
  | 4, _ =>
    exact scanBank_elim (by decide) hd4 hlb4 hle4
      (fun k hk => hRomB 4 k _ (by decide) hk hd4 rfl)
      (fun q hq => hCodeB 4 q _ (by decide) hq rfl)
      (fun q hq => hEntB 4 q _ (by decide) hq rfl)
      (hEntB 5 0 _ (by decide) (by decide) rfl)
      bao1xBoot0_cfg_scan_b04 off (by omega) (by omega) hLt hEven
  | 5, _ =>
    exact scanBank_elim (by decide) hd5 hlb5 hle5
      (fun k hk => hRomB 5 k _ (by decide) hk hd5 rfl)
      (fun q hq => hCodeB 5 q _ (by decide) hq rfl)
      (fun q hq => hEntB 5 q _ (by decide) hq rfl)
      (hEntB 6 0 _ (by decide) (by decide) rfl)
      bao1xBoot0_cfg_scan_b05 off (by omega) (by omega) hLt hEven
  | 6, _ =>
    exact scanBank_elim (by decide) hd6 hlb6 hle6
      (fun k hk => hRomB 6 k _ (by decide) hk hd6 rfl)
      (fun q hq => hCodeB 6 q _ (by decide) hq rfl)
      (fun q hq => hEntB 6 q _ (by decide) hq rfl)
      (hEntB 7 0 _ (by decide) (by decide) rfl)
      bao1xBoot0_cfg_scan_b06 off (by omega) (by omega) hLt hEven
  | 7, _ =>
    exact scanBank_elim (by decide) hd7 hlb7 hle7
      (fun k hk => hRomB 7 k _ (by decide) hk hd7 rfl)
      (fun q hq => hCodeB 7 q _ (by decide) hq rfl)
      (fun q hq => hEntB 7 q _ (by decide) hq rfl)
      (hEntB 8 0 _ (by decide) (by decide) rfl)
      bao1xBoot0_cfg_scan_b07 off (by omega) (by omega) hLt hEven
  | 8, _ =>
    exact scanBank_elim (by decide) hd8 hlb8 hle8
      (fun k hk => hRomB 8 k _ (by decide) hk hd8 rfl)
      (fun q hq => hCodeB 8 q _ (by decide) hq rfl)
      (fun q hq => hEntB 8 q _ (by decide) hq rfl)
      (hEntB 9 0 _ (by decide) (by decide) rfl)
      bao1xBoot0_cfg_scan_b08 off (by omega) (by omega) hLt hEven
  | 9, _ =>
    exact scanBank_elim (by decide) hd9 hlb9 hle9
      (fun k hk => hRomB 9 k _ (by decide) hk hd9 rfl)
      (fun q hq => hCodeB 9 q _ (by decide) hq rfl)
      (fun q hq => hEntB 9 q _ (by decide) hq rfl)
      (hEntB 10 0 _ (by decide) (by decide) rfl)
      bao1xBoot0_cfg_scan_b09 off (by omega) (by omega) hLt hEven
  | 10, _ =>
    exact scanBank_elim (by decide) hd10 hlb10 hle10
      (fun k hk => hRomB 10 k _ (by decide) hk hd10 rfl)
      (fun q hq => hCodeB 10 q _ (by decide) hq rfl)
      (fun q hq => hEntB 10 q _ (by decide) hq rfl)
      rfl bao1xBoot0_cfg_scan_b10 off (by omega) (by omega) hLt hEven

/-! ### Immediate & Decoder Soundness Bridge (`checkSlot` → `boot0FetchDecode` → `Boot0Step`) -/


private theorem inBoot0CodeOff_of_entry {off : Nat} (h : inBoot0EntryOff off = true) :
    inBoot0CodeOff off = true := by
  obtain ⟨hlt, hev⟩ := inBoot0EntryOff_lt h
  have hs := boot0_scan_all_slots off hlt hev
  cases hc : inBoot0CodeOff off with
  | true => rfl
  | false =>
    rw [hc, h] at hs
    delta checkSlot at hs
    simp only [natMod_eq] at hs
    have h0 : Nat.beq (((1 + if inBoot0EntryOff (off + 2) = true then 2 else 0) +
        if inBoot0EntryOff (off + 4) = true then 4 else 0) % 2) 0 = true := hs
    have hMod := Nat.eq_of_beq_eq_true h0
    cases hb2 : inBoot0EntryOff (off + 2) <;> cases hb4 : inBoot0EntryOff (off + 4) <;>
      simp [hb2, hb4] at hMod

theorem inBoot0CodePc_of_entry {pc : BitVec 32} (h : inBoot0EntryPc pc = true) :
    inBoot0CodePc pc = true := by
  unfold inBoot0EntryPc at h
  obtain ⟨hLo, hOff⟩ := Bool.and_eq_true _ _ |>.mp h
  unfold inBoot0CodePc
  rw [hLo, inBoot0CodeOff_of_entry hOff]; rfl

theorem inBoot0Rom_of_codePc {pc : BitVec 32} (h : inBoot0CodePc pc = true) :
    InBoot0Rom pc := by
  unfold inBoot0CodePc at h
  obtain ⟨hLoB, hOff⟩ := Bool.and_eq_true _ _ |>.mp h
  have hLo : BOOT0_START.toNat ≤ pc.toNat := Nat.le_of_ble_eq_true hLoB
  obtain ⟨hLt, _⟩ := inBoot0CodeOff_lt hOff
  unfold InBoot0Rom
  have hB : BOOT0_START.toNat = 0x60000000 := rfl
  have hS : bao1xBoot0Size = 93296 := rfl
  omega

theorem inBoot0EntryPc_of_off {off : Nat} (h : inBoot0EntryOff off = true) :
    inBoot0EntryPc (BOOT0_START + BitVec.ofNat 32 off) = true := by
  obtain ⟨hlt, _⟩ := inBoot0EntryOff_lt h
  have hAdd : (BOOT0_START + BitVec.ofNat 32 off).toNat = BOOT0_START.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hB : BOOT0_START.toNat = 0x60000000 := rfl
    rw [hB, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold inBoot0EntryPc
  rw [hAdd, Nat.ble_eq_true_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, h]; rfl

theorem inBoot0CodePc_of_off {off : Nat} (h : inBoot0CodeOff off = true) :
    inBoot0CodePc (BOOT0_START + BitVec.ofNat 32 off) = true := by
  obtain ⟨hlt, _⟩ := inBoot0CodeOff_lt h
  have hAdd : (BOOT0_START + BitVec.ofNat 32 off).toNat = BOOT0_START.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hB : BOOT0_START.toNat = 0x60000000 := rfl
    rw [hB, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold inBoot0CodePc
  rw [hAdd, Nat.ble_eq_true_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, h]; rfl


theorem natSub_eq (a b : Nat) : Nat.sub a b = a - b := rfl

theorem rawU32Fast_mod65536 (off : Nat) (hLt : off < 0x14004) (hEven : off % 2 = 0) :
    rawU32Fast off % 65536 = (boot0U16At off).toNat := by
  rw [← boot0U32At_toNat off hLt hEven]
  unfold boot0U32At boot0U16At
  have hb : ∀ k, (boot0ByteAt k).toBitVec.toNat = (boot0ByteAt k).toNat := fun _ => rfl
  have hlt : ∀ k, (boot0ByteAt k).toNat < 256 := fun k => (boot0ByteAt k).toBitVec.isLt
  simp only [BitVec.toNat_append, hb, Nat.reduceAdd]
  rw [or_shiftLeft_eq_add _ _ 8 (hlt off),
      or_shiftLeft_eq_add _ _ 16 (by have := hlt off; have := hlt (off + 1); omega),
      or_shiftLeft_eq_add _ _ 24
        (by have := hlt off; have := hlt (off + 1); have := hlt (off + 2); omega)]
  have h0 := hlt off; have h1 := hlt (off + 1)
  have h2 := hlt (off + 2); have h3 := hlt (off + 3)
  omega

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.boot0_scan_all_slots'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms boot0_scan_all_slots

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
