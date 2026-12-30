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
    | true => exact ⟨Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hb), Nat.eq_of_beq_eq_true hm⟩

theorem inBoot0EntryOff_lt {off : Nat} (h : inBoot0EntryOff off = true) :
    off < 0x14004 ∧ off % 2 = 0 := by
  unfold inBoot0EntryOff at h
  cases hb : Nat.ble off 0x14003 with
  | false => rw [hb] at h; cases h
  | true =>
    rw [hb] at h
    cases hm : Nat.beq (Nat.mod off 2) 0 with
    | false => rw [hm] at h; cases h
    | true => exact ⟨Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hb), Nat.eq_of_beq_eq_true hm⟩

@[irreducible] private noncomputable def pow2 (n : Nat) : Nat := 2 ^ n
private theorem pow2_def (n : Nat) : pow2 n = 2 ^ n := by delta pow2; rfl
private theorem pow2_add (a b : Nat) : pow2 (a + b) = pow2 a * pow2 b := by
  rw [pow2_def, pow2_def, pow2_def]; exact Nat.pow_add 2 a b
private theorem pow2_pos (n : Nat) : 0 < pow2 n := by rw [pow2_def]; exact Nat.two_pow_pos n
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
  have h240 :
      (0x1000000000000000000000000000000000000000000000000000000000000 : Nat) = pow2 240 := by
    have h120 : (0x1000000000000000000000000000000 : Nat) = pow2 120 := by
      rw [show (120 : Nat) = 60 + 60 from rfl, pow2_add, pow2_60]
    rw [show (240 : Nat) = 120 + 120 from rfl, pow2_add, ← h120]
  rw [show (1008 : Nat) = 768 + 240 from rfl, pow2_add, ← pow2_768_eq, ← h240]; rfl

private theorem pow2_1024_eq : pow2_1024 = pow2 1024 := by
  rw [show (1024 : Nat) = 512 + 512 from rfl, pow2_add, ← pow2_512_eq]; rfl

private theorem nat_lt2_cases {n : Nat} (h : n < 2) : n = 0 ∨ n = 1 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    cases n with
    | zero => exact Or.inr rfl
    | succ n =>
      exact absurd h (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))))

private theorem nat_lt4_cases {n : Nat} (h : n < 4) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    cases n with
    | zero => exact Or.inr (Or.inl rfl)
    | succ n =>
      cases n with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ n =>
        cases n with
        | zero => exact Or.inr (Or.inr (Or.inr rfl))
        | succ n =>
          exact absurd h (Nat.not_lt.mpr (Nat.add_le_add_right (Nat.zero_le n) 4))

private theorem nat_ble_false_of_lt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_gt h)

private theorem nat_div_lt_of_lt_mul {a b c : Nat} (h : a < b * c) : a / c < b :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm b c ▸ h)

private theorem nat_mul_add_div {a b c : Nat} (hc : 0 < c) (hb : b < c) :
    (a * c + b) / c = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem nat_mul_add_mod {a b c : Nat} (hb : b < c) : (a * c + b) % c = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

private theorem nat_add_small_div {x k m : Nat} (hm : 0 < m) (hk : x % m + k < m) :
    (x + k) / m = x / m := by
  have hx : x + k = (x / m) * m + (x % m + k) := by
    rw [← Nat.add_assoc, Nat.mul_comm, Nat.div_add_mod]
  rw [hx, nat_mul_add_div hm hk]

private theorem nat_add_small_mod {x k m : Nat} (hk : x % m + k < m) :
    (x + k) % m = x % m + k := by
  have hx : x + k = (x / m) * m + (x % m + k) := by
    rw [← Nat.add_assoc, Nat.mul_comm, Nat.div_add_mod]
  rw [hx, nat_mul_add_mod hk]

private theorem nat_mul_lt_mul_of_lt_left {a b c : Nat} (ha : 0 < a) (h : b < c) :
    a * b < a * c := Nat.mul_lt_mul_of_pos_left h ha

private theorem div_pow2_div (x a b : Nat) : (x / pow2 a) / 2 ^ b = x / 2 ^ (a + b) := by
  rw [pow2_def, Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem shr1024_eq (x e : Nat) (he : e < 1024) : shr1024 x e = x / 2 ^ e := by
  delta shr1024
  change
    (match e / 256 with | 0 => x | 1 => x / cPow256 | 2 => x / cPow512 | _ => x / pow2_768) /
      2 ^ (e % 256) = x / 2 ^ e
  have hdm := Nat.div_add_mod e 256
  have hq : e / 256 < 4 := nat_div_lt_of_lt_mul he
  rcases nat_lt4_cases hq with h0 | h1 | h2 | h3
  · rw [h0]; change x / 2 ^ (e % 256) = x / 2 ^ e
    rw [h0, Nat.mul_zero, Nat.zero_add] at hdm; rw [hdm]
  · rw [h1]; change (x / cPow256) / 2 ^ (e % 256) = x / 2 ^ e
    rw [cPow256_eq, div_pow2_div]; rw [h1, Nat.mul_one] at hdm; rw [hdm]
  · rw [h2]; change (x / cPow512) / 2 ^ (e % 256) = x / 2 ^ e
    rw [pow2_512_eq, div_pow2_div]; rw [h2] at hdm; rw [hdm]
  · rw [h3]; change (x / pow2_768) / 2 ^ (e % 256) = x / 2 ^ e
    rw [pow2_768_eq, div_pow2_div]; rw [h3] at hdm; rw [hdm]

private theorem div_mod_pow_shift (x a b : Nat) :
    (x / 2 ^ a) / 2 ^ b = x / 2 ^ (a + b) := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem mod_pow_div_pow (x a b : Nat) :
    (x % 2 ^ (a + b)) / 2 ^ a = (x / 2 ^ a) % 2 ^ b := by
  rw [Nat.pow_add, Nat.mod_mul_right_div_self]

private theorem bit_of_add_hi (lo hi s k : Nat) (hk : k < s) :
    ((lo + hi * 2 ^ s) / 2 ^ k) % 2 = (lo / 2 ^ k) % 2 := by
  have hmul : hi * 2 ^ s = (hi * 2 ^ (s - k)) * 2 ^ k := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hk)]
  rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
  have h2dvd : 2 ∣ 2 ^ (s - k) :=
    Nat.dvd_trans (by decide : 2 ∣ 2 ^ 1) (Nat.pow_dvd_pow 2 (Nat.sub_pos_of_lt hk))
  rcases h2dvd with ⟨q, hq⟩
  rw [hq, Nat.mul_left_comm, Nat.add_mul_mod_self_left]

private theorem bit_of_add_hi_ge (lo hi s k : Nat) (hlo : lo < 2 ^ s) (hk : s ≤ k) :
    ((lo + hi * 2 ^ s) / 2 ^ k) % 2 = (hi / 2 ^ (k - s)) % 2 := by
  have hdiv : (lo + hi * 2 ^ s) / 2 ^ k = ((lo + hi * 2 ^ s) / 2 ^ s) / 2 ^ (k - s) := by
    rw [div_mod_pow_shift, Nat.add_sub_of_le hk]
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
  rcases nat_lt4_cases (Nat.mod_lt (idx / 4 ^ d) (by decide : 0 < 4)) with h | h | h | h <;>
    (rw [h]; rfl)

private theorem chunkTree4_get_mod_eq (d : Nat) (t : ChunkTree4) (x y : Nat)
    (hxy : x % 4 ^ d = y % 4 ^ d) : t.get d x = t.get d y := by
  induction d generalizing t with
  | zero => cases t <;> rfl
  | succ d ih =>
    cases t with
    | zero => rfl
    | leaf _ => rfl
    | node4 t0 t1 t2 t3 =>
      rw [chunkTree4_get_step, chunkTree4_get_step]
      have hq : (x / 4 ^ d) % 4 = (y / 4 ^ d) % 4 := by
        rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← Nat.pow_succ, hxy]
      have hrem : x % 4 ^ d = y % 4 ^ d := by
        have hdvd : 4 ^ d ∣ 4 ^ (d + 1) := Nat.pow_dvd_pow 4 (Nat.le_succ d)
        rw [← Nat.mod_mod_of_dvd x hdvd, hxy, Nat.mod_mod_of_dvd y hdvd]
      rw [hq]
      rcases nat_lt4_cases (Nat.mod_lt (y / 4 ^ d) (by decide : 0 < 4)) with h | h | h | h <;>
        (rw [h]; exact ih _ hrem)

private noncomputable def isDepth3B : Nat → ChunkTree4 → Bool
  | _, .zero => true
  | _, .leaf _ => true
  | 0, .node4 _ _ _ _ => false
  | d + 1, .node4 a b c e => isDepth3B d a && isDepth3B d b && isDepth3B d c && isDepth3B d e

private theorem isDepth3B_node4 {d : Nat} {a b c e : ChunkTree4}
    (h : isDepth3B (d + 1) (.node4 a b c e) = true) :
    isDepth3B d a = true ∧ isDepth3B d b = true ∧ isDepth3B d c = true ∧ isDepth3B d e = true := by
  change (isDepth3B d a && isDepth3B d b && isDepth3B d c && isDepth3B d e) = true at h
  have ⟨h123, h4⟩ := Bool.and_eq_true _ _ |>.mp h
  have ⟨h12, h3⟩ := Bool.and_eq_true _ _ |>.mp h123
  have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h12
  exact ⟨h1, h2, h3, h4⟩

private theorem treeGet3_eq_get (t : ChunkTree4) (ht : isDepth3B 3 t = true) (idx : Nat) :
    treeGet3 t idx = t.get 3 idx := by
  have hStep0 : ∀ (t3 : ChunkTree4), isDepth3B 0 t3 = true →
      (match t3 with | .leaf v => v | _ => 0) = t3.get 0 idx := by
    intro t3 ht3; cases t3 with | zero => rfl | leaf v => rfl | node4 _ _ _ _ => cases ht3
  have hStep1 : ∀ (t2 : ChunkTree4), isDepth3B 1 t2 = true →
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
      rcases isDepth3B_node4 ht2 with ⟨hc0, hc1, hc2, hc3⟩
      rw [chunkTree4_get_step]; dsimp only; rw [Nat.div_one]
      rcases nat_lt4_cases (Nat.mod_lt idx (by decide : 0 < 4)) with h | h | h | h <;>
        (rw [h]; first | exact hStep0 c0 hc0 | exact hStep0 c1 hc1
                       | exact hStep0 c2 hc2 | exact hStep0 c3 hc3)
  have hStep2 : ∀ (t1 : ChunkTree4), isDepth3B 2 t1 = true →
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
      rcases isDepth3B_node4 ht1 with ⟨hb0, hb1, hb2, hb3⟩
      rw [chunkTree4_get_step]; dsimp only
      rcases nat_lt4_cases (Nat.mod_lt (idx / 4) (by decide : 0 < 4)) with h | h | h | h <;>
        (rw [h]; first | exact hStep1 b0 hb0 | exact hStep1 b1 hb1
                       | exact hStep1 b2 hb2 | exact hStep1 b3 hb3)
  cases t with
  | zero => rfl
  | leaf v => rfl
  | node4 a0 a1 a2 a3 =>
    rcases isDepth3B_node4 ht with ⟨ha0, ha1, ha2, ha3⟩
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
    rcases nat_lt4_cases (Nat.mod_lt (idx / 16) (by decide : 0 < 4)) with h | h | h | h <;>
      (rw [h]; first | exact hStep2 a0 ha0 | exact hStep2 a1 ha1
                     | exact hStep2 a2 ha2 | exact hStep2 a3 ha3)

private theorem boot0Banks_depth3 :
    isDepth3B 3 boot0Bank00 = true ∧ isDepth3B 3 boot0Bank01 = true ∧
    isDepth3B 3 boot0Bank02 = true ∧ isDepth3B 3 boot0Bank03 = true ∧
    isDepth3B 3 boot0Bank04 = true ∧ isDepth3B 3 boot0Bank05 = true ∧
    isDepth3B 3 boot0Bank06 = true ∧ isDepth3B 3 boot0Bank07 = true ∧
    isDepth3B 3 boot0Bank08 = true ∧ isDepth3B 3 boot0Bank09 = true ∧
    isDepth3B 3 boot0Bank10 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem getRomChunk_eq (cIdx : Nat) (hc : cIdx < 704) :
    getRomChunk cIdx = boot0ChunkTree.get 5 cIdx := by
  delta getRomChunk boot0ChunkTree
  rw [chunkTree4_get_step]
  have hmod : ∀ b : ChunkTree4, isDepth3B 3 b = true → treeGet3 b (cIdx % 64) = b.get 3 cIdx :=
    fun b hb =>
      (treeGet3_eq_get b hb (cIdx % 64)).trans
        (chunkTree4_get_mod_eq 3 b (cIdx % 64) cIdx (Nat.mod_mod _ _))
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩ := boot0Banks_depth3
  have hd : cIdx / 64 < 11 := nat_div_lt_of_lt_mul hc
  have hdiv4 : cIdx / 4 ^ 4 = (cIdx / 64) / 4 := by
    rw [show (4 ^ 4 : Nat) = 64 * 4 from rfl, ← Nat.div_div_eq_div_mul]
  have hdiv3 : cIdx / 4 ^ 3 = cIdx / 64 := rfl
  change treeGet3 (match cIdx / 64 with
    | 0 => boot0Bank00 | 1 => boot0Bank01 | 2 => boot0Bank02 | 3 => boot0Bank03
    | 4 => boot0Bank04 | 5 => boot0Bank05 | 6 => boot0Bank06 | 7 => boot0Bank07
    | 8 => boot0Bank08 | 9 => boot0Bank09 | 10 => boot0Bank10 | _ => .zero) (cIdx % 64) = _
  rw [hdiv4]
  generalize hq : cIdx / 64 = q at hd ⊢
  have hq' : cIdx / 4 ^ 3 = q := hdiv3.trans hq
  cases q with
  | zero => rw [show (0 / 4) % 4 = 0 from rfl, chunkTree4_get_step, hq']; exact hmod _ hb0
  | succ q => cases q with
  | zero => rw [show (1 / 4) % 4 = 0 from rfl, chunkTree4_get_step, hq']; exact hmod _ hb1
  | succ q => cases q with
  | zero => rw [show (2 / 4) % 4 = 0 from rfl, chunkTree4_get_step, hq']; exact hmod _ hb2
  | succ q => cases q with
  | zero => rw [show (3 / 4) % 4 = 0 from rfl, chunkTree4_get_step, hq']; exact hmod _ hb3
  | succ q => cases q with
  | zero =>
    rw [show (4 / 4) % 4 = 1 from rfl]
    change treeGet3 boot0Bank04 _ =
      ChunkTree4.get 4 (.node4 boot0Bank04 boot0Bank05 boot0Bank06 boot0Bank07) cIdx
    rw [chunkTree4_get_step, hq']; exact hmod _ hb4
  | succ q => cases q with
  | zero =>
    rw [show (5 / 4) % 4 = 1 from rfl]
    change treeGet3 boot0Bank05 _ =
      ChunkTree4.get 4 (.node4 boot0Bank04 boot0Bank05 boot0Bank06 boot0Bank07) cIdx
    rw [chunkTree4_get_step, hq']; exact hmod _ hb5
  | succ q => cases q with
  | zero =>
    rw [show (6 / 4) % 4 = 1 from rfl]
    change treeGet3 boot0Bank06 _ =
      ChunkTree4.get 4 (.node4 boot0Bank04 boot0Bank05 boot0Bank06 boot0Bank07) cIdx
    rw [chunkTree4_get_step, hq']; exact hmod _ hb6
  | succ q => cases q with
  | zero =>
    rw [show (7 / 4) % 4 = 1 from rfl]
    change treeGet3 boot0Bank07 _ =
      ChunkTree4.get 4 (.node4 boot0Bank04 boot0Bank05 boot0Bank06 boot0Bank07) cIdx
    rw [chunkTree4_get_step, hq']; exact hmod _ hb7
  | succ q => cases q with
  | zero =>
    rw [show (8 / 4) % 4 = 2 from rfl]
    change treeGet3 boot0Bank08 _ =
      ChunkTree4.get 4 (.node4 boot0Bank08 boot0Bank09 boot0Bank10 boot0Bank11) cIdx
    rw [chunkTree4_get_step, hq']; exact hmod _ hb8
  | succ q => cases q with
  | zero =>
    rw [show (9 / 4) % 4 = 2 from rfl]
    change treeGet3 boot0Bank09 _ =
      ChunkTree4.get 4 (.node4 boot0Bank08 boot0Bank09 boot0Bank10 boot0Bank11) cIdx
    rw [chunkTree4_get_step, hq']; exact hmod _ hb9
  | succ q => cases q with
  | zero =>
    rw [show (10 / 4) % 4 = 2 from rfl]
    change treeGet3 boot0Bank10 _ =
      ChunkTree4.get 4 (.node4 boot0Bank08 boot0Bank09 boot0Bank10 boot0Bank11) cIdx
    rw [chunkTree4_get_step, hq']; exact hmod _ hb10
  | succ q => exact absurd hd (Nat.not_lt.mpr (Nat.add_le_add_right (Nat.zero_le q) 11))

private theorem boot0ByteAt_toNat (off : Nat) (h : off < bao1xBoot0Size) :
    (boot0ByteAt off).toNat = (boot0ChunkTree.get 5 (off / 128) / 2 ^ ((off % 128) * 8)) % 256 := by
  unfold boot0ByteAt
  simp only [h, ↓reduceIte]
  have h1 : off >>> 7 = off / 128 := Nat.shiftRight_eq_div_pow off 7
  have h2 : off &&& 127 = off % 128 := Nat.and_two_pow_sub_one_eq_mod off 7
  have h3 : (off % 128) <<< 3 = (off % 128) * 8 := Nat.shiftLeft_eq _ 3
  rw [h1, h2, h3, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 8]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 256))

private theorem combine_u8_pair (c s : Nat) :
    (c / 2 ^ s) % 256 + ((c / 2 ^ (s + 8)) % 256) * 256 = (c / 2 ^ s) % 65536 := by
  rw [← div_mod_pow_shift c s 8]
  generalize c / 2 ^ s = q
  have h := Nat.div_add_mod (q % 65536) 256
  have h1 : (q % 65536) % 256 = q % 256 := Nat.mod_mod_of_dvd q (by decide : 256 ∣ 65536)
  have h2 : (q % 65536) / 256 = (q / 256) % 256 := Nat.mod_mul_right_div_self q 256 256
  rw [h1, h2, Nat.mul_comm, Nat.add_comm] at h
  exact h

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
        rw [div_mod_pow_shift, Nat.add_sub_of_le hi]
      rw [hdiv, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [h1, ha0, Bool.or_false, decide_eq_true hi, Bool.true_and]
  · have hlt : i < k := Nat.lt_of_not_ge hi
    have h1 : (a + b * 2 ^ k).testBit i = a.testBit i := by
      unfold Nat.testBit
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hland : ∀ n, (1 &&& n) = n % 2 := fun n => by
        rw [Nat.and_comm]; exact Nat.and_two_pow_sub_one_eq_mod n 1
      rw [hland, hland, bit_of_add_hi a b k i hlt]
    rw [h1, decide_eq_false hi, Bool.false_and, Bool.false_or]

private theorem boot0U16At_toNat (off : Nat) (hOff : off + 2 ≤ bao1xBoot0Size)
    (hEven : off % 2 = 0) :
    (boot0U16At off).toNat =
      (boot0ChunkTree.get 5 (off / 128) / pow2 ((off % 128) * 8)) % 65536 := by
  unfold boot0U16At
  rw [BitVec.toNat_append]
  have h0 := boot0ByteAt_toNat off (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hOff)
  have h1 := boot0ByteAt_toNat (off + 1)
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) off) hOff)
  have hMod127 : off % 128 + 1 < 128 := by
    have hlt := Nat.mod_lt off (by decide : 0 < 128)
    have hev128 : (off % 128) % 2 = 0 := (Nat.mod_mod_of_dvd off (by decide : 2 ∣ 128)).trans hEven
    have hne : off % 128 ≠ 127 := fun heq => by rw [heq] at hev128; exact Nat.noConfusion hev128
    exact Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hlt) (fun h => hne (Nat.succ.inj h))
  have hDiv : (off + 1) / 128 = off / 128 := nat_add_small_div (by decide) hMod127
  have hMod : (off + 1) % 128 = off % 128 + 1 := nat_add_small_mod hMod127
  rw [hDiv, hMod] at h1
  have hb0 : (boot0ByteAt off).toBitVec.toNat = (boot0ByteAt off).toNat := rfl
  have hb1 : (boot0ByteAt (off + 1)).toBitVec.toNat = (boot0ByteAt (off + 1)).toNat := rfl
  rw [hb0, hb1, h0, h1, or_shiftLeft_eq_add _ _ 8 (Nat.mod_lt _ (by decide)),
      Nat.add_mul, Nat.one_mul, pow2_def]
  exact combine_u8_pair (boot0ChunkTree.get 5 (off / 128)) ((off % 128) * 8)

private theorem combine_u16_pair (c s : Nat) :
    (c / 2 ^ s) % 65536 + ((c / 2 ^ (s + 16)) % 65536) * 65536 = (c / 2 ^ s) % 0x100000000 := by
  rw [← div_mod_pow_shift c s 16]
  generalize c / 2 ^ s = q
  have h := Nat.div_add_mod (q % 0x100000000) 65536
  have h1 : (q % 0x100000000) % 65536 = q % 65536 :=
    Nat.mod_mod_of_dvd q (by decide : 65536 ∣ 0x100000000)
  have h2 : (q % 0x100000000) / 65536 = (q / 65536) % 65536 :=
    Nat.mod_mul_right_div_self q 65536 65536
  rw [h1, h2, Nat.mul_comm, Nat.add_comm] at h
  exact h

private theorem byte_pair_lt_65536 {a b : Nat} (ha : a < 256) (hb : b < 256) :
    a + b * 256 < 65536 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha _)
    (by
      have hle : b ≤ 255 := Nat.le_of_lt_succ hb
      have hm := Nat.mul_le_mul_right 256 hle
      exact Nat.le_trans (Nat.add_le_add_left hm 256) (by decide : 256 + 255 * 256 ≤ 65536))

private theorem byte_triple_lt_16M {a b c : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    a + b * 256 + c * 65536 < 16777216 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right (byte_pair_lt_65536 ha hb) _)
    (by
      have hle : c ≤ 255 := Nat.le_of_lt_succ hc
      have hm := Nat.mul_le_mul_right 65536 hle
      exact Nat.le_trans (Nat.add_le_add_left hm 65536)
        (by decide : 65536 + 255 * 65536 ≤ 16777216))

theorem boot0U32At_toNat (off : Nat) (hOff : off < 0x14004) (hEven : off % 2 = 0) :
    (boot0U32At off).toNat = rawU32Fast off := by
  have hSz : off + 4 ≤ bao1xBoot0Size :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt hOff) 4) (by decide : 0x14004 + 4 ≤ 93296)
  have h01 : (boot0U32At off).toNat =
      (boot0U16At off).toNat + (boot0U16At (off + 2)).toNat * 65536 := by
    unfold boot0U32At boot0U16At
    have hb : ∀ k, (boot0ByteAt k).toBitVec.toNat = (boot0ByteAt k).toNat := fun _ => rfl
    have hlt : ∀ k, (boot0ByteAt k).toNat < 256 := fun k => (boot0ByteAt k).toBitVec.isLt
    simp only [BitVec.toNat_append, hb]
    rw [or_shiftLeft_eq_add _ _ 8 (hlt off),
        or_shiftLeft_eq_add _ _ 8 (hlt (off + 2)),
        or_shiftLeft_eq_add _ _ 16 (byte_pair_lt_65536 (hlt off) (hlt (off + 1))),
        or_shiftLeft_eq_add _ _ 24 (byte_triple_lt_16M (hlt off) (hlt (off + 1)) (hlt (off + 2)))]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hOff2Le : off + 2 ≤ bao1xBoot0Size :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 4) off) hSz
  have hOff4Le : off + 2 + 2 ≤ bao1xBoot0Size := by rw [Nat.add_assoc]; exact hSz
  have hEv2 : (off + 2) % 2 = 0 := by rw [Nat.add_mod, hEven]
  rw [h01, boot0U16At_toNat off hOff2Le hEven, boot0U16At_toNat (off + 2) hOff4Le hEv2]
  delta rawU32Fast
  have hcLt : off / 128 < 704 :=
    nat_div_lt_of_lt_mul (Nat.lt_trans hOff (by decide : 0x14004 < 704 * 128))
  have hc1Lt : off / 128 + 1 < 704 :=
    Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.le_of_lt_succ
      (nat_div_lt_of_lt_mul (Nat.lt_trans hOff (by decide : 0x14004 < 641 * 128)))))
      (by decide : 641 < 704)
  change _ = match Nat.ble (off % 128) 124 with
    | true => (shr1024 (getRomChunk (off / 128)) ((off % 128) * 8)) % 0x100000000
    | false =>
      (getRomChunk (off / 128) / cPow1008) % 0x10000 +
      (getRomChunk (off / 128 + 1) % 0x10000) * 0x10000
  by_cases hb : off % 128 ≤ 124
  · rw [Nat.ble_eq_true_of_le hb]
    dsimp only
    have hExpLt : (off % 128) * 8 < 1024 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hb) (by decide : 124 * 8 < 1024)
    rw [getRomChunk_eq _ hcLt, shr1024_eq _ _ hExpLt]
    have hMod2 : off % 128 + 2 < 128 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right hb 2) (by decide : 124 + 2 < 128)
    rw [nat_add_small_div (by decide) hMod2, nat_add_small_mod hMod2,
        Nat.add_mul, pow2_def, pow2_def]
    exact combine_u16_pair _ _
  · have hGe125 : 125 ≤ off % 128 := Nat.lt_of_not_ge hb
    have hLt128 : off % 128 < 128 := Nat.mod_lt off (by decide)
    have hEv128 : (off % 128) % 2 = 0 :=
      (Nat.mod_mod_of_dvd off (by decide : 2 ∣ 128)).trans hEven
    have hEq : off % 128 = 126 := by
      have hsub : off % 128 - 125 < 3 := Nat.sub_lt_left_of_lt_add hGe125 hLt128
      have h125 : off % 128 = 125 + (off % 128 - 125) := (Nat.add_sub_of_le hGe125).symm
      rcases nat_lt4_cases (Nat.lt_trans hsub (by decide : 3 < 4)) with h | h | h | h
      · rw [h] at h125; rw [h125] at hEv128; exact absurd hEv128 (by decide)
      · rw [h] at h125; exact h125
      · rw [h] at h125; rw [h125] at hEv128; exact absurd hEv128 (by decide)
      · rw [h] at hsub; exact absurd hsub (by decide)
    rw [show Nat.ble (off % 128) 124 = false from by rw [hEq]; rfl]
    dsimp only
    rw [getRomChunk_eq _ hcLt, getRomChunk_eq _ hc1Lt, cPow1008_eq]
    have hDecomp : off + 2 = (off / 128 + 1) * 128 + 0 := by
      have hdm := Nat.div_add_mod off 128
      rw [hEq] at hdm
      rw [Nat.add_zero, Nat.add_mul, Nat.one_mul, Nat.mul_comm (off / 128) 128,
          show (128 : Nat) = 126 + 2 from rfl, ← Nat.add_assoc, hdm]
    have hDiv : (off + 2) / 128 = off / 128 + 1 := by
      rw [hDecomp, nat_mul_add_div (by decide) (by decide)]
    have hMod : (off + 2) % 128 = 0 := by
      rw [hDecomp, nat_mul_add_mod (by decide)]
    rw [hDiv, hMod, hEq, show (126 : Nat) * 8 = 1008 from rfl, show (0 : Nat) * 8 = 0 from rfl,
      pow2_zero, Nat.div_one]

/-! ### Scanner Elimination (`bao1xBoot0_cfg_scan_b00..b10` → Universal Per-Offset Property) -/

private noncomputable def allLeavesLt1024 : ChunkTree4 → Bool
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
  rw [pow2_1024_eq] at hle; exact hle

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
            intro x hx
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
  have hE0 : mEnt1 % 2 = mEnt2 % 2 := by
    rw [← Nat.mod_mod_of_dvd mEnt1 (by decide : 2 ∣ 8), hEnt,
        Nat.mod_mod_of_dvd mEnt2 (by decide : 2 ∣ 8)]
  have hE1 : (mEnt1 / 2) % 2 = (mEnt2 / 2) % 2 := by
    have h2 : (mEnt1 % 8) / 2 = (mEnt2 % 8) / 2 := congrArg (· / 2) hEnt
    rw [show (8 : Nat) = 2 * 4 from rfl, Nat.mod_mul_right_div_self,
        Nat.mod_mul_right_div_self] at h2
    rw [← Nat.mod_mod_of_dvd (mEnt1 / 2) (by decide : 2 ∣ 4), h2,
        Nat.mod_mod_of_dvd (mEnt2 / 2) (by decide : 2 ∣ 4)]
  have hE2 : (mEnt1 / 4) % 2 = (mEnt2 / 4) % 2 := by
    have h4 : (mEnt1 % 8) / 4 = (mEnt2 % 8) / 4 := congrArg (· / 4) hEnt
    rw [show (8 : Nat) = 4 * 2 from rfl, Nat.mod_mul_right_div_self,
        Nat.mod_mul_right_div_self] at h4
    exact h4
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
  cases j with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.div_one, Nat.div_one, Nat.div_one]
    exact h0
  | succ j => cases j with
  | zero => exact h1
  | succ j => cases j with
  | zero => exact h2
  | succ j => cases j with
  | zero => exact h3
  | succ j => cases j with
  | zero => exact h4
  | succ j => cases j with
  | zero => exact h5
  | succ j => cases j with
  | zero => exact h6
  | succ j => cases j with
  | zero => exact h7
  | succ j => exact absurd hj (Nat.not_lt.mpr (Nat.add_le_add_right (Nat.zero_le j) 8))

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
    have hle7 : j ≤ 7 := Nat.le_of_lt_succ h8
    have h16j : 16 * j + 32 ≤ 144 :=
      Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 16 hle7) 32) (by decide)
    have hsplit : (144 : Nat) = 16 * j + (144 - 16 * j) :=
      (Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ 32) h16j)).symm
    have hge32 : 32 ≤ 144 - 16 * j := Nat.le_sub_of_add_le' h16j
    rw [h144, hsplit, mod_pow_div_pow]
    exact (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hge32)).symm
  · have hge8 : 8 ≤ j := Nat.le_of_not_lt h8
    have hj' : j - 8 < 8 := Nat.sub_lt_left_of_lt_add hge8 hj
    have hs := check8_elim hHi (j - 8) hj'
    have hOff : off + 16 + 2 * (j - 8) = off + 2 * j := by
      rw [Nat.add_assoc, show (16 : Nat) = 2 * 8 from rfl, ← Nat.mul_add, Nat.add_sub_of_le hge8]
    have h128 : (0x100000000000000000000000000000000 : Nat) = 2 ^ 128 := by
      rw [← pow2_def, show (128 : Nat) = 64 + 64 from rfl, pow2_add, pow2_64]
    have hCur : (cur / 2 ^ 128) / 2 ^ (16 * (j - 8)) = cur / 2 ^ (16 * j) := by
      rw [div_mod_pow_shift, show (128 : Nat) = 16 * 8 from rfl, ← Nat.mul_add,
          Nat.add_sub_of_le hge8]
    have hMC : (mCode / 2 ^ 8) / 2 ^ (j - 8) = mCode / 2 ^ j := by
      rw [div_mod_pow_shift, Nat.add_sub_of_le hge8]
    have hME : (mEnt / 2 ^ 8) / 2 ^ (j - 8) = mEnt / 2 ^ j := by
      rw [div_mod_pow_shift, Nat.add_sub_of_le hge8]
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
  have hsp : a = b + (a - b) := (Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right b c) h)).symm
  rw [mod_pow2_eq, div_pow2_eq, div_pow2_eq, mod_pow2_eq, mod_pow2_eq, hsp, mod_pow_div_pow]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_sub_of_add_le' h))

private theorem mod_pow_div_mod_pow (x a b c : Nat) (h : b + c ≤ a) :
    ((x % 2 ^ a) / 2 ^ b) % 2 ^ c = (x / 2 ^ b) % 2 ^ c := by
  rw [← mod_pow2_eq, ← div_pow2_eq, ← div_pow2_eq, ← mod_pow2_eq, ← mod_pow2_eq]
  exact mod_pow2_div_mod_pow2 x a b c h

private theorem combine_mod_pow2 (x a b : Nat) :
    x % pow2 a + ((x / pow2 a) % pow2 b) * pow2 a = x % pow2 (a + b) := by
  rw [pow2_add, mod_pow2_eq, mod_pow2_eq, div_pow2_eq, mul_pow2_eq, pow2_def, pow2_def]
  have hdiv := Nat.div_add_mod (x % (2 ^ a * 2 ^ b)) (2 ^ a)
  have h1 : (x % (2 ^ a * 2 ^ b)) % 2 ^ a = x % 2 ^ a :=
    Nat.mod_mod_of_dvd x (Nat.dvd_mul_right _ _)
  have h2 : (x % (2 ^ a * 2 ^ b)) / 2 ^ a = (x / 2 ^ a) % 2 ^ b :=
    Nat.mod_mul_right_div_self x (2 ^ a) (2 ^ b)
  rw [h1, h2, Nat.mul_comm, Nat.add_comm] at hdiv
  exact hdiv

private theorem scanLeafChunk_elim {cIdx c0 c1 mCode mEnt : Nat}
    (hcIdx : cIdx < 641)
    (hc0 : c0 = getRomChunk cIdx) (hc1 : c1 = getRomChunk (cIdx + 1))
    (hc0Lt : c0 < pow2 1024)
    (h : scanLeafChunk cIdx c0 c1 mCode mEnt = true) :
    ∀ j < 64,
      checkSlot (cIdx * 128 + 2 * j) (rawU32Fast (cIdx * 128 + 2 * j))
        (mCode / 2 ^ j) (mEnt / 2 ^ j) = true := by
  delta scanLeafChunk at h
  rw [nat_ble_false_of_lt hcIdx] at h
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
      have h1 := mod_pow_div_mod_pow mEnt 64 j 1 hj
      rw [show (2 ^ 64 : Nat) = 0x10000000000000000 from rfl, hme0, Nat.zero_div,
          Nat.zero_mod, Nat.pow_one] at h1
      exact h1.symm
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
      have h2kLt : 2 * k < 128 := nat_mul_lt_mul_of_lt_left (by decide) hk
      have hDiv : (cIdx * 128 + 2 * k) / 128 = cIdx := nat_mul_add_div (by decide) h2kLt
      have hMod : (cIdx * 128 + 2 * k) % 128 = 2 * k := nat_mul_add_mod h2kLt
      simp only [natDiv_eq, natMod_eq, natAdd_eq, natMul_eq]
      rw [hDiv, hMod, ← hc0, ← hc1]
      by_cases h62 : 2 * k ≤ 124
      · rw [Nat.ble_eq_true_of_le h62]
        dsimp only
        have h16k : 2 * k * 8 = 16 * k := by rw [Nat.mul_right_comm]
        have h16kLe : 16 * k + 32 ≤ 1024 := by
          rw [← h16k]
          exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right 8 h62) 32) (by decide)
        rw [shr1024_eq c0 (2 * k * 8) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 h62) (by decide)),
            h16k]
        have hmul : (c1 % 65536) * pow2 1024 =
            ((c1 % 65536) * pow2 (1024 - 16 * k)) * pow2 (16 * k) := by
          rw [Nat.mul_assoc, ← pow2_add,
              Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right _ 32) h16kLe)]
        rw [hmul, add_mul_div_pow2, div_pow2_eq]
        have hdvd : (0x100000000 : Nat) ∣ pow2 (1024 - 16 * k) := by
          rw [← pow2_32, pow2_def, pow2_def]
          exact Nat.pow_dvd_pow 2 (Nat.le_sub_of_add_le' h16kLe)
        rcases hdvd with ⟨q, hq⟩
        rw [hq, Nat.mul_left_comm, Nat.add_mul_mod_self_left]
      · have hk63 : k = 63 := by
          have h125 : 125 ≤ 2 * k := Nat.lt_of_not_ge h62
          have hgt62 : 62 < k :=
            Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le (by decide : 2 * 62 < 125) h125)
          exact Nat.le_antisymm (Nat.le_of_lt_succ hk) hgt62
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
        have htotLt : c0 / pow2 1008 + c1 % 65536 * 65536 < 0x100000000 :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_right hloLt _)
            (Nat.le_trans
              (Nat.add_le_add_left
                (Nat.mul_le_mul_right 65536 (Nat.le_of_lt_succ (Nat.mod_lt c1 (by decide)))) 65536)
              (by decide : 65536 + 65535 * 65536 ≤ 0x100000000))
        rw [pow2_16, hmodLo, Nat.mod_eq_of_lt htotLt]
    have hCheckQ : ∀ (qi qVal mcQ meQ : Nat),
        qi < 4 → j / 16 = qi →
        qVal % pow2 272 = ((c0 + (c1 % 65536) * pow2 1024) / pow2 (256 * qi)) % pow2 272 →
        mcQ % 65536 = (mCode / 2 ^ (16 * qi)) % 65536 →
        meQ % 0x40000 = (mEnt / 2 ^ (16 * qi)) % 0x40000 →
        check16 (cIdx * 128 + 32 * qi) qVal mcQ meQ = true →
        checkSlot (cIdx * 128 + 2 * j) (rawU32Fast (cIdx * 128 + 2 * j)) (mCode / 2 ^ j)
          (mEnt / 2 ^ j) = true := by
      intro qi qVal mcQ meQ _ hjq hqEq hmcQ hmeQ hck
      have hr : j % 16 < 16 := Nat.mod_lt j (by decide)
      have hjEq : 16 * qi + j % 16 = j := by rw [← hjq, Nat.div_add_mod]
      have hs := check16_elim hck (j % 16) hr
      have hOffEq : cIdx * 128 + 32 * qi + 2 * (j % 16) = cIdx * 128 + 2 * j := by
        rw [Nat.add_assoc, show 32 * qi = 2 * (16 * qi) from Nat.mul_assoc 2 16 qi,
            ← Nat.mul_add, hjEq]
      rw [hOffEq] at hs
      have h272 : 16 * (j % 16) + 32 ≤ 272 :=
        Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.le_of_lt_succ hr)) 32)
          (by decide)
      have h16jEq : 256 * qi + 16 * (j % 16) = 16 * j := by
        rw [show 256 * qi = 16 * (16 * qi) from Nat.mul_assoc 16 16 qi,
            ← Nat.mul_add, hjEq]
      have hCongr : checkSlot (cIdx * 128 + 2 * j) (rawU32Fast (cIdx * 128 + 2 * j)) (mCode / 2 ^ j)
        (mEnt / 2 ^ j) =
          checkSlot (cIdx * 128 + 2 * j) (qVal / 2 ^ (16 * (j % 16))) (mcQ / 2 ^ (j % 16))
            (meQ / 2 ^ (j % 16)) := by
        refine checkSlot_congr ?_ ?_ ?_
        · rw [hRawEq j hj, Nat.mod_mod]
          have hA := mod_pow2_div_mod_pow2 qVal 272 (16 * (j % 16)) 32 h272
          have hB := mod_pow2_div_mod_pow2
            ((c0 + (c1 % 65536) * pow2 1024) / pow2 (256 * qi)) 272 (16 * (j % 16)) 32 h272
          have hSh : ((c0 + (c1 % 65536) * pow2 1024) / pow2 (256 * qi)) / pow2 (16 * (j % 16)) =
              (c0 + (c1 % 65536) * pow2 1024) / pow2 (16 * j) := by
            rw [div_pow2_eq, div_pow2_eq, div_pow2_eq, div_mod_pow_shift, h16jEq]
          have hEq : (qVal / pow2 (16 * (j % 16))) % pow2 32 =
              (((c0 + (c1 % 65536) * pow2 1024) / pow2 (16 * j)) % pow2 32) := by
            rw [← hA, hqEq, hB, hSh]
          rw [pow2_32, div_pow2_eq] at hEq; exact hEq.symm
        · have h1 := mod_pow_div_mod_pow mcQ 16 (j % 16) 1 hr
          have h2 := mod_pow_div_mod_pow (mCode / 2 ^ (16 * qi)) 16 (j % 16) 1 hr
          have h3 : (mCode / 2 ^ (16 * qi)) / 2 ^ (j % 16) = mCode / 2 ^ j := by
            rw [div_mod_pow_shift, hjEq]
          have hEq : (mcQ / 2 ^ (j % 16)) % 2 ^ 1 = (mCode / 2 ^ j) % 2 ^ 1 := by
            rw [← h1, show (2 ^ 16 : Nat) = 65536 from rfl, hmcQ,
                ← show (2 ^ 16 : Nat) = 65536 from rfl, h2, h3]
          exact hEq.symm
        · have h1 := mod_pow_div_mod_pow meQ 18 (j % 16) 3
            (Nat.add_le_add_right (Nat.le_of_lt_succ hr) 3)
          have h2 := mod_pow_div_mod_pow (mEnt / 2 ^ (16 * qi)) 18 (j % 16) 3
            (Nat.add_le_add_right (Nat.le_of_lt_succ hr) 3)
          have h3 : (mEnt / 2 ^ (16 * qi)) / 2 ^ (j % 16) = mEnt / 2 ^ j := by
            rw [div_mod_pow_shift, hjEq]
          have hEq : (meQ / 2 ^ (j % 16)) % 2 ^ 3 = (mEnt / 2 ^ j) % 2 ^ 3 := by
            rw [← h1, show (2 ^ 18 : Nat) = 0x40000 from rfl, hmeQ,
                ← show (2 ^ 18 : Nat) = 0x40000 from rfl, h2, h3]
          exact hEq.symm
      exact hCongr.trans hs
    have hShiftC0 : ∀ (i : Nat), i ≤ 3 →
        (c0 + (c1 % 65536) * pow2 1024) / pow2 (256 * i) =
          c0 / pow2 (256 * i) + (c1 % 65536) * pow2 (1024 - 256 * i) := by
      intro i hi
      have hle : 256 * i ≤ 1024 :=
        Nat.le_trans (Nat.mul_le_mul_left 256 hi) (by decide : 256 * 3 ≤ 1024)
      have hmul : (c1 % 65536) * pow2 1024 =
          ((c1 % 65536) * pow2 (1024 - 256 * i)) * pow2 (256 * i) := by
        rw [Nat.mul_assoc, ← pow2_add, Nat.sub_add_cancel hle]
      rw [hmul, add_mul_div_pow2]
    have hDropHi : ∀ (a b k : Nat), 272 ≤ k → (a + b * pow2 k) % pow2 272 = a % pow2 272 := by
      intro a b k hk
      have hdvd : pow2 272 ∣ pow2 k :=
        ⟨pow2 (k - 272), by rw [← pow2_add, Nat.add_sub_of_le hk]⟩
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Nat.mul_left_comm, Nat.add_mul_mod_self_left]
    have hDivStep : ∀ (x a b : Nat), (x / pow2 a) / pow2 b = x / pow2 (a + b) := fun x a b => by
      rw [div_pow2_eq, div_pow2_eq, div_pow2_eq, div_mod_pow_shift]
    have hqJ : j / 16 < 4 := nat_div_lt_of_lt_mul hj
    rcases nat_lt4_cases hqJ with hji | hji | hji | hji
    · refine hCheckQ 0 _ _ _ (by decide) hji ?_
        (by rw [show 16 * 0 = 0 from rfl, Nat.pow_zero, Nat.div_one, Nat.mod_mod])
        (by rw [show 16 * 0 = 0 from rfl, Nat.pow_zero, Nat.div_one, Nat.mod_mod])
        (by rw [Nat.mul_zero, Nat.add_zero]; exact hq0)
      rw [cPow256_eq, ← pow2_16, combine_mod_pow2 c0 256 16,
          show (256 + 16 : Nat) = 272 from rfl, Nat.mod_mod,
          pow2_16, hShiftC0 0 (by decide), hDropHi _ _ 1024 (by decide), pow2_zero, Nat.div_one]
    · refine hCheckQ 1 _ _ _ (by decide) hji ?_
        (by rw [Nat.mod_mod, show (2 ^ (16 * 1) : Nat) = 65536 from rfl])
        (by rw [Nat.mod_mod, show (2 ^ (16 * 1) : Nat) = 65536 from rfl]) hq1
      rw [cPow256_eq, ← pow2_16, combine_mod_pow2 (c0 / pow2 256) 256 16,
          show (256 + 16 : Nat) = 272 from rfl, Nat.mod_mod,
          pow2_16, hShiftC0 1 (by decide), hDropHi _ _ 768 (by decide)]
    · refine hCheckQ 2 _ _ _ (by decide) hji ?_
        (by rw [Nat.mod_mod, show (2 ^ (16 * 2) : Nat) = 0x100000000 from rfl])
        (by rw [Nat.mod_mod, show (2 ^ (16 * 2) : Nat) = 0x100000000 from rfl]) hq2
      rw [cPow256_eq, hDivStep, show (256 + 256 : Nat) = 512 from rfl,
          ← pow2_16, combine_mod_pow2 (c0 / pow2 512) 256 16,
          show (256 + 16 : Nat) = 272 from rfl, Nat.mod_mod,
          pow2_16, hShiftC0 2 (by decide), hDropHi _ _ 512 (by decide)]
    · refine hCheckQ 3 _ _ _ (by decide) hji ?_
        (by rw [show (2 ^ (16 * 3) : Nat) = 0x1000000000000 from rfl])
        (by rw [show (2 ^ (16 * 3) : Nat) = 0x1000000000000 from rfl]) hq3
      rw [cPow256_eq, hDivStep, hDivStep, show (256 + 256 + 256 : Nat) = 768 from rfl,
          hShiftC0 3 (by decide)]

private theorem scanGroup4_elim {g : ChunkTree4} {ci mc me : Nat}
    (hDepth : isDepth3B 1 g = true)
    (hLt : allLeavesLt1024 g = true)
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
    have h256 : 64 * k + j + 1 ≤ 256 :=
      Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt hj) (64 * k))
        (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 64 (Nat.le_of_lt_succ hk)) 64)
          (by decide))
    have hmeBit : (me / 2 ^ (64 * k + j)) % 2 = 0 := by
      have h1 := mod_pow2_div_mod_pow2 me 256 (64 * k + j) 1 h256
      rw [hme, Nat.zero_div, Nat.zero_mod, div_pow2_eq, mod_pow2_eq, Nat.pow_one] at h1
      exact h1.symm
    delta checkSlot; rw [hdiv0]; change Nat.beq ((me / 2 ^ (64 * k + j)) % 2) 0 = true
    rw [hmeBit]; rfl
  | node4 l0 l1 l2 l3 =>
    rcases isDepth3B_node4 hDepth with ⟨hd0, hd1, hd2, hd3⟩
    unfold allLeavesLt1024 at hLt
    obtain ⟨hl0, hLt⟩ := bool_match_and_true hLt
    obtain ⟨hl1, hLt⟩ := bool_match_and_true hLt
    obtain ⟨hl2, hl3⟩ := bool_match_and_true hLt
    delta scanGroup4 at h; dsimp only at h
    obtain ⟨hs0, h⟩ := bool_match_and_true h
    obtain ⟨hs1, h⟩ := bool_match_and_true h
    obtain ⟨hs2, hs3⟩ := bool_match_and_true h
    simp only [natDiv_eq, natMod_eq, natAdd_eq] at hs0 hs1 hs2 hs3
    have hc0 := hChunks 0 (by decide); rw [chunkTree4_get_step] at hc0
    simp only [Nat.pow_zero, Nat.div_one, Nat.zero_mod, Nat.add_zero] at hc0
    have hc1 := hChunks 1 (by decide); rw [chunkTree4_get_step] at hc1
    simp only [Nat.pow_zero, Nat.div_one, show (1 : Nat) % 4 = 1 from rfl] at hc1
    have hc2 := hChunks 2 (by decide); rw [chunkTree4_get_step] at hc2
    simp only [Nat.pow_zero, Nat.div_one, show (2 : Nat) % 4 = 2 from rfl] at hc2
    have hc3 := hChunks 3 (by decide); rw [chunkTree4_get_step] at hc3
    simp only [Nat.pow_zero, Nat.div_one, show (3 : Nat) % 4 = 3 from rfl] at hc3
    have hModDropMC : ∀ (k j : Nat), j < 64 →
        ((mc / 2 ^ (64 * k)) % 0x10000000000000000 / 2 ^ j) % 2 = (mc / 2 ^ (64 * k + j)) % 2 := by
      intro k j hj
      have h1 := mod_pow_div_mod_pow (mc / 2 ^ (64 * k)) 64 j 1 hj
      rw [div_mod_pow_shift] at h1; exact h1
    have hModDropME : ∀ (k j : Nat), j < 64 →
        ((me / 2 ^ (64 * k)) % 0x40000000000000000 / 2 ^ j) % 8 = (me / 2 ^ (64 * k + j)) % 8 := by
      intro k j hj
      have h1 := mod_pow_div_mod_pow (me / 2 ^ (64 * k)) 66 j 3
        (Nat.add_le_add_right (Nat.le_of_lt_succ hj) 3)
      rw [div_mod_pow_shift] at h1; exact h1
    have hLeafPair : ∀ (la lb : ChunkTree4) (xa xb cIdx mC mE : Nat),
        isDepth3B 0 la = true → isDepth3B 0 lb = true → allLeavesLt1024 la = true →
        cIdx < 641 → la.get 0 xa = getRomChunk cIdx → lb.get 0 xb = getRomChunk (cIdx + 1) →
        scanLeafChunk cIdx (match la with | .leaf v => v | _ => 0)
          (match lb with | .leaf v => v | _ => 0) mC mE = true →
        ∀ j < 64, checkSlot (cIdx * 128 + 2 * j) (rawU32Fast (cIdx * 128 + 2 * j))
          (mC / 2 ^ j) (mE / 2 ^ j) = true := by
      intro la lb _ _ cIdx mC mE hda hdb hla hlt ha hb hsc
      cases la with
      | node4 _ _ _ _ => cases hda
      | zero =>
        cases lb with
        | node4 _ _ _ _ => cases hdb
        | zero => exact scanLeafChunk_elim hlt ha hb (pow2_pos 1024) hsc
        | leaf _ => exact scanLeafChunk_elim hlt ha hb (pow2_pos 1024) hsc
      | leaf _ =>
        cases lb with
        | node4 _ _ _ _ => cases hdb
        | zero => exact scanLeafChunk_elim hlt ha hb (lt_pow2_of_allLeavesLt1024_leaf hla) hsc
        | leaf _ => exact scanLeafChunk_elim hlt ha hb (lt_pow2_of_allLeavesLt1024_leaf hla) hsc
    intro k hk hlt641 j hj
    rcases nat_lt4_cases hk with rfl | rfl | rfl | rfl
    · have h0 := hLeafPair l0 l1 0 1 ci _ _ hd0 hd1 hl0 hlt641 hc0 hc1 hs0 j hj
      have hMC := (hModDropMC 0 j hj).symm
      rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.zero_add] at hMC
      have hME := (hModDropME 0 j hj).symm
      rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.zero_add] at hME
      rw [Nat.add_zero, Nat.mul_zero, Nat.zero_add]
      exact (checkSlot_congr rfl hMC hME).trans h0
    · have h1 := hLeafPair l1 l2 1 2 (ci + 1) _ _ hd1 hd2 hl1 hlt641 hc1 hc2 hs1 j hj
      have hMC := (hModDropMC 1 j hj).symm
      have hME := (hModDropME 1 j hj).symm
      rw [show (2 ^ (64 * 1) : Nat) = 0x10000000000000000 from rfl] at hMC hME
      exact (checkSlot_congr rfl hMC hME).trans h1
    · have h2 := hLeafPair l2 l3 2 3 (ci + 2) _ _ hd2 hd3 hl2 hlt641 hc2 hc3 hs2 j hj
      have h128 : (0x100000000000000000000000000000000 : Nat) = 2 ^ 128 := by
        rw [← pow2_def, show (128 : Nat) = 64 + 64 from rfl, pow2_add, pow2_64]
      have hMC := (hModDropMC 2 j hj).symm
      have hME := (hModDropME 2 j hj).symm
      rw [show (64 * 2 : Nat) = 128 from rfl, ← h128] at hMC hME
      exact (checkSlot_congr rfl hMC hME).trans h2
    · have h3 : checkSlot ((ci + 3) * 128 + 2 * j) (rawU32Fast ((ci + 3) * 128 + 2 * j))
          ((mc / 0x1000000000000000000000000000000000000000000000000) / 2 ^ j)
          ((me / 0x1000000000000000000000000000000000000000000000000) / 2 ^ j) = true := by
        cases l3 with
        | node4 _ _ _ _ => cases hd3
        | zero =>
          exact scanLeafChunk_elim hlt641 hc3 (by rw [Nat.add_assoc]) (pow2_pos 1024) hs3 j hj
        | leaf _ =>
          exact scanLeafChunk_elim hlt641 hc3 (by rw [Nat.add_assoc])
            (lt_pow2_of_allLeavesLt1024_leaf hl3) hs3 j hj
      have h192 : (0x1000000000000000000000000000000000000000000000000 : Nat) = 2 ^ 192 := by
        rw [← pow2_def, show (192 : Nat) = 128 + 64 from rfl, pow2_add,
            show (128 : Nat) = 64 + 64 from rfl, pow2_add, pow2_64]
      exact (checkSlot_congr rfl (by rw [h192, div_mod_pow_shift])
        (by rw [h192, div_mod_pow_shift])).trans h3

private theorem scanSub16_elim {t : ChunkTree4} {baseCIdx mc me : Nat}
    (hDepth : isDepth3B 2 t = true)
    (hLt : allLeavesLt1024 t = true)
    (_hBase : baseCIdx + 16 ≤ 656)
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
    have h1024 : 64 * k + j + 1 ≤ 1024 :=
      Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt hj) (64 * k))
        (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 64 (Nat.le_of_lt_succ hk)) 64)
          (by decide))
    have hmeBit : (me / 2 ^ (64 * k + j)) % 2 = 0 := by
      have h1 := mod_pow2_div_mod_pow2 me 1024 (64 * k + j) 1 h1024
      rw [hme, Nat.zero_div, Nat.zero_mod, div_pow2_eq, mod_pow2_eq, Nat.pow_one] at h1
      exact h1.symm
    delta checkSlot; rw [hdiv0]; change Nat.beq ((me / 2 ^ (64 * k + j)) % 2) 0 = true
    rw [hmeBit]; rfl
  | node4 g0 g1 g2 g3 =>
    rcases isDepth3B_node4 hDepth with ⟨hd0, hd1, hd2, hd3⟩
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
      have h256 : 64 * r + j + 1 ≤ 256 :=
        Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt hj) (64 * r))
          (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 64 (Nat.le_of_lt_succ hr)) 64)
            (by decide))
      have h1 := mod_pow2_div_mod_pow2 (mc / pow2 (256 * qi)) 256 (64 * r + j) 1 h256
      have hExp : 256 * qi + (64 * r + j) = 64 * (4 * qi + r) + j := by
        rw [Nat.mul_add, ← Nat.mul_assoc 64 4 qi, Nat.add_assoc]
      have h2 : ((mc / pow2 (256 * qi)) / pow2 (64 * r + j)) % 2 =
          (mc / 2 ^ (64 * (4 * qi + r) + j)) % 2 := by
        rw [div_pow2_eq, div_pow2_eq, div_mod_pow_shift, hExp]
      rw [div_pow2_eq, pow2_1] at h1
      exact h1.trans h2
    have hModDropME : ∀ (qi r j : Nat), r < 4 → j < 64 →
        ((me / pow2 (256 * qi)) % pow2 258 / 2 ^ (64 * r + j)) % 8 =
          (me / 2 ^ (64 * (4 * qi + r) + j)) % 8 := by
      intro qi r j hr hj
      have h258 : 64 * r + j + 3 ≤ 258 :=
        Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_of_lt_succ hj) 3) (64 * r))
          (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 64 (Nat.le_of_lt_succ hr)) 66)
            (by decide))
      have h1 := mod_pow2_div_mod_pow2 (me / pow2 (256 * qi)) 258 (64 * r + j) 3 h258
      have hExp : 256 * qi + (64 * r + j) = 64 * (4 * qi + r) + j := by
        rw [Nat.mul_add, ← Nat.mul_assoc 64 4 qi, Nat.add_assoc]
      have h2 : ((me / pow2 (256 * qi)) / pow2 (64 * r + j)) % 8 =
          (me / 2 ^ (64 * (4 * qi + r) + j)) % 8 := by
        rw [div_pow2_eq, div_pow2_eq, div_mod_pow_shift, hExp]
      rw [div_pow2_eq, pow2_3] at h1
      exact h1.trans h2
    have hChSub : ∀ (qi r : Nat) (g : ChunkTree4), qi < 4 → r < 4 →
        (match qi with | 0 => g0 | 1 => g1 | 2 => g2 | _ => g3) = g →
        g.get 1 r = getRomChunk (baseCIdx + 4 * qi + r) := by
      intro qi r g hqi hr hg
      have h4qir : 4 * qi + r < 16 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr (4 * qi))
          (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_of_lt_succ hqi)) 4)
            (by decide))
      have hc := hChunks (4 * qi + r) h4qir
      have hqEq : ((4 * qi + r) / 4 ^ 1) % 4 = qi := by
        rw [Nat.pow_one, Nat.mul_comm 4 qi, nat_mul_add_div (by decide) hr, Nat.mod_eq_of_lt hqi]
      rw [chunkTree4_get_step, hqEq] at hc
      have hhc : g.get 1 (4 * qi + r) = getRomChunk (baseCIdx + 4 * qi + r) := by
        rw [Nat.add_assoc]
        rcases nat_lt4_cases hqi with rfl | rfl | rfl | rfl <;> (subst hg; exact hc)
      have hmod1 : g.get 1 r = g.get 1 (4 * qi + r) :=
        chunkTree4_get_mod_eq 1 g r (4 * qi + r)
          (by rw [Nat.pow_one, Nat.mul_comm 4 qi, nat_mul_add_mod hr, Nat.mod_eq_of_lt hr])
      rw [hmod1, hhc]
    intro k hk hlt641 j hj
    have hr : k % 4 < 4 := Nat.mod_lt k (by decide)
    have hq4 : k / 4 < 4 := nat_div_lt_of_lt_mul hk
    have hdm : 4 * (k / 4) + k % 4 = k := Nat.div_add_mod k 4
    rcases nat_lt4_cases hq4 with hkq | hkq | hkq | hkq
    · rw [hkq, Nat.mul_zero, Nat.zero_add] at hdm
      have h0 := scanGroup4_elim hd0 hl0
        (fun r hr => by
          have hc := hChSub 0 r g0 (by decide) hr rfl
          rw [Nat.mul_zero, Nat.add_zero] at hc; exact hc)
        hs0 (k % 4) hr (hdm.symm ▸ hlt641) j hj
      rw [hdm, cPow256_eq, pow2_258_eq] at h0
      have hMC := (hModDropMC 0 k j (hdm ▸ hr) hj).symm
      rw [Nat.mul_zero, pow2_zero, Nat.div_one, Nat.zero_add] at hMC
      have hME := (hModDropME 0 k j (hdm ▸ hr) hj).symm
      rw [Nat.mul_zero, pow2_zero, Nat.div_one, Nat.zero_add] at hME
      exact (checkSlot_congr rfl hMC hME).trans h0
    · rw [hkq] at hdm
      have hkEq : baseCIdx + 4 + k % 4 = baseCIdx + k := by rw [Nat.add_assoc, hdm]
      have h1 := scanGroup4_elim hd1 hl1
        (fun r hr => hChSub 1 r g1 (by decide) hr rfl) hs1 (k % 4) hr (hkEq.symm ▸ hlt641) j hj
      rw [hkEq, cPow256_eq, pow2_258_eq] at h1
      have hMC := (hModDropMC 1 (k % 4) j hr hj).symm
      have hME := (hModDropME 1 (k % 4) j hr hj).symm
      rw [hdm] at hMC hME
      exact (checkSlot_congr rfl hMC hME).trans h1
    · rw [hkq] at hdm
      have hkEq : baseCIdx + 8 + k % 4 = baseCIdx + k := by rw [Nat.add_assoc, hdm]
      have h2 := scanGroup4_elim hd2 hl2
        (fun r hr => hChSub 2 r g2 (by decide) hr rfl) hs2 (k % 4) hr (hkEq.symm ▸ hlt641) j hj
      rw [hkEq, pow2_512_eq, cPow256_eq, pow2_258_eq] at h2
      have hMC := (hModDropMC 2 (k % 4) j hr hj).symm
      have hME := (hModDropME 2 (k % 4) j hr hj).symm
      rw [hdm] at hMC hME
      exact (checkSlot_congr rfl hMC hME).trans h2
    · rw [hkq] at hdm
      have hkEq : baseCIdx + 12 + k % 4 = baseCIdx + k := by rw [Nat.add_assoc, hdm]
      have h3 := scanGroup4_elim hd3 hl3
        (fun r hr => hChSub 3 r g3 (by decide) hr rfl) hs3 (k % 4) hr (hkEq.symm ▸ hlt641) j hj
      rw [hkEq, pow2_768_eq] at h3
      have hExp : 768 + (64 * (k % 4) + j) = 64 * k + j := by
        rw [← Nat.add_assoc, show (768 : Nat) = 64 * 12 from rfl, ← Nat.mul_add, hdm]
      exact (checkSlot_congr rfl (by rw [div_pow2_div, hExp])
        (by rw [div_pow2_div, hExp])).trans h3

private theorem getEntryLeaf_bank10_tail :
    getEntryLeaf 40 = 2 ∧ getEntryLeaf 41 = 0 ∧ getEntryLeaf 42 = 0 ∧
    getEntryLeaf 43 = 0 ∧ getEntryLeaf 44 = 0 := by decide

private theorem bank_off_eq (b q k j d : Nat) :
    (b * 4 + q) * 2048 + 2 * (64 * k + j) + 2 * d =
      ((b * 64 + 16 * q + k) * 128 + 2 * j) + 2 * d := by
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_add 2 (64 * k) j,
      Nat.mul_assoc b 4 2048, Nat.mul_assoc b 64 128,
      Nat.mul_comm 16 q, Nat.mul_assoc q 16 128,
      ← Nat.mul_assoc 2 64 k, Nat.mul_comm 128 k, ← Nat.add_assoc]

private theorem nat_mod8_bits (x : Nat) :
    x % 8 = (x % 2) + 2 * ((x / 2) % 2) + 4 * ((x / 4) % 2) := by
  have h1 : x % 8 = 2 * ((x % 8) / 2) + (x % 8) % 2 := (Nat.div_add_mod (x % 8) 2).symm
  have h1a : (x % 8) % 2 = x % 2 := Nat.mod_mod_of_dvd x (by decide : 2 ∣ 8)
  have h1b : (x % 8) / 2 = (x / 2) % 4 := Nat.mod_mul_right_div_self x 2 4
  have h2 : (x / 2) % 4 = 2 * (((x / 2) % 4) / 2) + ((x / 2) % 4) % 2 :=
    (Nat.div_add_mod ((x / 2) % 4) 2).symm
  have h2a : ((x / 2) % 4) % 2 = (x / 2) % 2 := Nat.mod_mod_of_dvd (x / 2) (by decide : 2 ∣ 4)
  have h2b : ((x / 2) % 4) / 2 = (x / 4) % 2 := by
    rw [Nat.mod_mul_right_div_self (x / 2) 2 2, Nat.div_div_eq_div_mul]
  rw [h1, h1a, h1b, h2, h2a, h2b, Nat.mul_add, ← Nat.mul_assoc 2 2, Nat.add_comm _ (x % 2),
      ← Nat.add_assoc, Nat.add_right_comm]

private theorem scanBank_elim {bankTree codeBank entryBank nextEntryBank : ChunkTree4}
    {bankIdx : Nat}
    (hB : bankIdx < 11)
    (hDepth : isDepth3B 3 bankTree = true)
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
    rcases isDepth3B_node4 hDepth with ⟨hd0, hd1, hd2, hd3⟩
    unfold allLeavesLt1024 at hLt
    obtain ⟨hl0, hLt⟩ := bool_match_and_true hLt
    obtain ⟨hl1, hLt⟩ := bool_match_and_true hLt
    obtain ⟨hl2, hl3⟩ := bool_match_and_true hLt
    delta scanBank at h; dsimp only at h
    obtain ⟨hs0, h⟩ := bool_match_and_true h
    obtain ⟨hs1, h⟩ := bool_match_and_true h
    obtain ⟨hs2, hs3⟩ := bool_match_and_true h
    simp only [natMod_eq, natAdd_eq, natMul_eq] at hs0 hs1 hs2 hs3
    have hEntBit : ∀ (q : Nat) (hIdx : Nat) (d : Nat),
        q < 4 → hIdx < 1024 → d < 3 →
        (((getEntryLeaf (bankIdx * 4 + q) + (getEntryLeaf (bankIdx * 4 + q + 1) % 4) * pow2 1024) /
          2 ^ (hIdx + d)) % 2) =
          if inBoot0EntryOff ((bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d) then 1 else 0 := by
      intro q hIdx d hq hh hd
      obtain ⟨he40, he41, he42, he43, he44⟩ := getEntryLeaf_bank10_tail
      have heLt : getEntryLeaf (bankIdx * 4 + q) < pow2 1024 := by
        rw [← hEntEq q hq]; exact getLeaf1_lt_pow2 hEntLt q
      have hOffForm : (bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d =
          (bankIdx * 4 + q) * 2048 + 2 * (hIdx + d) := by
        rw [Nat.add_assoc, ← Nat.mul_add]
      have hOffEven : ((bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d) % 2 = 0 := by
        rw [hOffForm, show (2048 : Nat) = 1024 * 2 from rfl, ← Nat.mul_assoc,
            Nat.add_mod, Nat.mul_mod_left, Nat.mul_mod_right]
      by_cases h1024 : hIdx + d < 1024
      · have h2lt : 2 * (hIdx + d) < 2048 := nat_mul_lt_mul_of_lt_left (by decide) h1024
        have hL : ((bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d) / 2048 = bankIdx * 4 + q := by
          rw [hOffForm, nat_mul_add_div (by decide) h2lt]
        have hR : (((bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d) / 2) % 1024 = hIdx + d := by
          rw [hOffForm, show (bankIdx * 4 + q) * 2048 = (bankIdx * 4 + q) * 1024 * 2 from by
                rw [Nat.mul_assoc],
              Nat.mul_comm 2 (hIdx + d), ← Nat.add_mul, Nat.mul_div_cancel _ (by decide : 0 < 2),
              nat_mul_add_mod h1024]
        rw [bit_of_add_hi_pow2 _ _ 1024 (hIdx + d) h1024]
        unfold inBoot0EntryOff
        by_cases hBound : (bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d ≤ 0x14003
        · rw [Nat.ble_eq_true_of_le hBound]
          simp only [natDiv_eq, natMod_eq, hOffEven, show Nat.beq 0 0 = true from rfl, hL, hR]
          rw [shr1024_eq _ _ h1024]
          rcases nat_lt2_cases (Nat.mod_lt (getEntryLeaf (bankIdx * 4 + q) / 2 ^ (hIdx + d))
              (by decide : 0 < 2)) with hm | hm <;> (rw [hm]; rfl)
        · have hGt : 0x14003 < (bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d :=
            Nat.lt_of_not_ge hBound
          have hB10 : bankIdx = 10 := by
            have hle10 : bankIdx ≤ 10 := Nat.le_of_lt_succ hB
            cases Nat.lt_or_eq_of_le hle10 with
            | inr heq => exact heq
            | inl hlt10 =>
              have hle9 : bankIdx ≤ 9 := Nat.le_of_lt_succ hlt10
              have hqLe3 : q ≤ 3 := Nat.le_of_lt_succ hq
              have hMax : (bankIdx * 4 + q) * 2048 + 2 * (hIdx + d) ≤ 0x14003 :=
                Nat.le_trans
                  (Nat.add_le_add
                    (Nat.mul_le_mul_right 2048
                      (Nat.add_le_add (Nat.mul_le_mul_right 4 hle9) hqLe3))
                    (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ h1024)))
                  (by decide : (9 * 4 + 3) * 2048 + 2 * 1023 ≤ 0x14003)
              rw [hOffForm] at hGt
              exact absurd hGt (Nat.not_lt.mpr hMax)
          subst hB10
          rw [nat_ble_false_of_lt hGt]
          rcases nat_lt4_cases hq with rfl | rfl | rfl | rfl
          · have hge2 : 2 ≤ hIdx + d := by
              rw [hOffForm] at hGt
              have h4 : 4 ≤ 2 * (hIdx + d) :=
                Nat.le_of_add_le_add_left (a := (10 * 4 + 0) * 2048)
                  (Nat.le_trans (by decide : (10 * 4 + 0) * 2048 + 4 ≤ 0x14004) hGt)
              exact Nat.le_of_mul_le_mul_left h4 (by decide : 0 < 2)
            rw [show 10 * 4 + 0 = 40 from rfl, he40]
            have hZero : 2 / 2 ^ (hIdx + d) = 0 :=
              Nat.div_eq_of_lt
                (Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hge2))
            rw [hZero]; rfl
          · rw [show 10 * 4 + 1 = 41 from rfl, he41, Nat.zero_div]; rfl
          · rw [show 10 * 4 + 2 = 42 from rfl, he42, Nat.zero_div]; rfl
          · rw [show 10 * 4 + 3 = 43 from rfl, he43, Nat.zero_div]; rfl
      · have hge : 1024 ≤ hIdx + d := Nat.le_of_not_lt h1024
        have hSub : hIdx + d - 1024 < 2 := by
          have hlt1026 : hIdx + d < 1026 :=
            Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt_succ hh) (Nat.le_of_lt_succ hd))
              (by decide : 1023 + 2 < 1026)
          exact Nat.sub_lt_left_of_lt_add hge hlt1026
        have hOffForm2 : (bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d =
            (bankIdx * 4 + q + 1) * 2048 + 2 * (hIdx + d - 1024) := by
          rw [hOffForm, Nat.add_mul (bankIdx * 4 + q) 1 2048, Nat.one_mul, Nat.add_assoc,
              show (2048 : Nat) = 2 * 1024 from rfl, ← Nat.mul_add, Nat.add_sub_of_le hge]
        have h2SubLt : 2 * (hIdx + d - 1024) < 2048 :=
          Nat.lt_trans (nat_mul_lt_mul_of_lt_left (by decide) hSub) (by decide)
        have hL : ((bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d) / 2048 = bankIdx * 4 + q + 1 := by
          rw [hOffForm2, nat_mul_add_div (by decide) h2SubLt]
        have hR : (((bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d) / 2) % 1024 = hIdx + d - 1024 := by
          rw [hOffForm2,
              show (bankIdx * 4 + q + 1) * 2048 = (bankIdx * 4 + q + 1) * 1024 * 2 from by
                rw [Nat.mul_assoc],
              Nat.mul_comm 2 (hIdx + d - 1024), ← Nat.add_mul,
              Nat.mul_div_cancel _ (by decide : 0 < 2),
              nat_mul_add_mod (Nat.lt_trans hSub (by decide : 2 < 1024))]
        rw [bit_of_add_hi_ge_pow2 _ _ 1024 (hIdx + d) heLt hge]
        have hMod4 : ((getEntryLeaf (bankIdx * 4 + q + 1) % 4) / 2 ^ (hIdx + d - 1024)) % 2 =
            (getEntryLeaf (bankIdx * 4 + q + 1) / 2 ^ (hIdx + d - 1024)) % 2 :=
          mod_pow_div_mod_pow _ 2 (hIdx + d - 1024) 1 hSub
        rw [hMod4]
        unfold inBoot0EntryOff
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hB) with
        | inl hlt10 =>
          have hle9 : bankIdx ≤ 9 := Nat.le_of_lt_succ hlt10
          have hqLe3 : q ≤ 3 := Nat.le_of_lt_succ hq
          have hb : (bankIdx * 4 + q) * 2048 + 2 * hIdx + 2 * d ≤ 0x14003 := by
            rw [hOffForm2]
            exact Nat.le_trans
              (Nat.add_le_add
                (Nat.mul_le_mul_right 2048
                  (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right 4 hle9) hqLe3) 1))
                (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hSub)))
              (by decide : (9 * 4 + 3 + 1) * 2048 + 2 * 1 ≤ 0x14003)
          rw [Nat.ble_eq_true_of_le hb]
          simp only [natDiv_eq, natMod_eq, hOffEven, show Nat.beq 0 0 = true from rfl, hL, hR]
          rw [shr1024_eq _ _ (Nat.lt_trans hSub (by decide : 2 < 1024))]
          rcases nat_lt2_cases (Nat.mod_lt
              (getEntryLeaf (bankIdx * 4 + q + 1) / 2 ^ (hIdx + d - 1024))
              (by decide : 0 < 2)) with hm | hm <;> (rw [hm]; rfl)
        | inr hB10 =>
          subst hB10
          have hZeroLeaf : getEntryLeaf (10 * 4 + q + 1) = 0 := by
            rcases nat_lt4_cases hq with rfl | rfl | rfl | rfl
            · exact he41
            · exact he42
            · exact he43
            · exact he44
          have hGt : 0x14003 < (10 * 4 + q) * 2048 + 2 * hIdx + 2 * d := by
            rw [hOffForm2]
            exact Nat.lt_of_lt_of_le (by decide : 0x14003 < (10 * 4 + 0 + 1) * 2048)
              (Nat.le_trans
                (Nat.mul_le_mul_right 2048
                  (Nat.add_le_add_right (Nat.add_le_add_left (Nat.zero_le q) 40) 1))
                (Nat.le_add_right _ _))
          rw [hZeroLeaf, Nat.zero_div, Nat.zero_mod, nat_ble_false_of_lt hGt]
          rfl
    have hSubCh : ∀ (qi k : Nat) (s : ChunkTree4), qi < 4 → k < 16 →
        (match qi with | 0 => s0 | 1 => s1 | 2 => s2 | _ => s3) = s →
        s.get 2 k = getRomChunk (bankIdx * 64 + 16 * qi + k) := by
      intro qi k s hqi hk hs
      have h16qk : 16 * qi + k < 64 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (16 * qi))
          (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.le_of_lt_succ hqi)) 16)
            (by decide))
      have hc := hBankChunks (16 * qi + k) h16qk
      have hqEq : ((16 * qi + k) / 4 ^ 2) % 4 = qi := by
        rw [show (4 ^ 2 : Nat) = 16 from rfl, Nat.mul_comm 16 qi,
            nat_mul_add_div (by decide) hk, Nat.mod_eq_of_lt hqi]
      rw [chunkTree4_get_step, hqEq] at hc
      have hhc : s.get 2 (16 * qi + k) = getRomChunk (bankIdx * 64 + 16 * qi + k) := by
        rw [Nat.add_assoc]
        rcases nat_lt4_cases hqi with rfl | rfl | rfl | rfl <;> (subst hs; exact hc)
      have hmod2 : s.get 2 k = s.get 2 (16 * qi + k) :=
        chunkTree4_get_mod_eq 2 s k (16 * qi + k)
          (by rw [show (4 ^ 2 : Nat) = 16 from rfl, Nat.mul_comm 16 qi, nat_mul_add_mod hk,
                  Nat.mod_eq_of_lt hk])
      rw [hmod2, hhc]
    intro off hLo hHi hLtMax hEven
    let remOff := off - bankIdx * 8192
    have hRemLt : remOff < 8192 := by
      have hHi' : off < bankIdx * 8192 + 8192 := by
        rw [Nat.add_mul, Nat.one_mul] at hHi; exact hHi
      exact Nat.sub_lt_left_of_lt_add hLo hHi'
    have hOffDecomp : bankIdx * 8192 + remOff = off := Nat.add_sub_of_le hLo
    let q := remOff / 2048
    let k := (remOff % 2048) / 128
    let j := (off % 128) / 2
    have hqLt : q < 4 := nat_div_lt_of_lt_mul hRemLt
    have hkLt : k < 16 := nat_div_lt_of_lt_mul (Nat.mod_lt remOff (by decide : 0 < 2048))
    have hjLt : j < 64 := nat_div_lt_of_lt_mul (Nat.mod_lt off (by decide : 0 < 128))
    have hRemMod128 : remOff % 128 = off % 128 := by
      have h1 : (bankIdx * 8192 + remOff) % 128 = remOff % 128 := by
        rw [show (8192 : Nat) = 64 * 128 from rfl, ← Nat.mul_assoc, Nat.mul_add_mod_self_right]
      rw [hOffDecomp] at h1; exact h1.symm
    have hOffMod2_128 : 2 * j = off % 128 := by
      have hdm := Nat.div_add_mod (off % 128) 2
      have hEv128 : (off % 128) % 2 = 0 :=
        (Nat.mod_mod_of_dvd off (by decide : 2 ∣ 128)).trans hEven
      rw [hEv128, Nat.add_zero] at hdm; exact hdm
    have hRemDecomp : q * 2048 + k * 128 + 2 * j = remOff := by
      have h1 : (remOff % 2048) % 128 = remOff % 128 :=
        Nat.mod_mod_of_dvd remOff (by decide : 128 ∣ 2048)
      have h2 : k * 128 + remOff % 128 = remOff % 2048 := by
        rw [← h1, Nat.mul_comm]; exact Nat.div_add_mod (remOff % 2048) 128
      rw [hOffMod2_128, ← hRemMod128, Nat.add_assoc, h2, Nat.mul_comm]
      exact Nat.div_add_mod remOff 2048
    have hOffEq : (bankIdx * 64 + 16 * q + k) * 128 + 2 * j = off := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc bankIdx 64 128,
          Nat.mul_comm 16 q, Nat.mul_assoc q 16 128,
          show (64 * 128 : Nat) = 8192 from rfl, show (16 * 128 : Nat) = 2048 from rfl,
          Nat.add_assoc (bankIdx * 8192), Nat.add_assoc (bankIdx * 8192),
          hRemDecomp, hOffDecomp]
    have h64kjLt : 64 * k + j < 1024 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLt (64 * k))
        (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 64 (Nat.le_of_lt_succ hkLt)) 64)
          (by decide))
    have hOffBQ : (bankIdx * 4 + q) * 2048 + 2 * (64 * k + j) = off := by
      have h1 := bank_off_eq bankIdx q k j 0
      rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero] at h1
      exact h1.trans hOffEq
    have hLeafEq : off / 2048 = bankIdx * 4 + q := by
      rw [← hOffBQ]
      exact nat_mul_add_div (c := 2048) (by decide)
        (nat_mul_lt_mul_of_lt_left (a := 2) (by decide) h64kjLt)
    have hIdxEq : 64 * k + j = (off / 2) % 1024 := by
      rw [← hOffBQ, show (bankIdx * 4 + q) * 2048 = (bankIdx * 4 + q) * 1024 * 2 from by
            rw [Nat.mul_assoc],
          Nat.mul_comm 2 (64 * k + j), ← Nat.add_mul, Nat.mul_div_cancel _ (by decide : 0 < 2),
          nat_mul_add_mod h64kjLt]
    have hCodeBit : (getCodeLeaf (bankIdx * 4 + q) / 2 ^ (64 * k + j)) % 2 =
        if inBoot0CodeOff off then 1 else 0 := by
      unfold inBoot0CodeOff
      rw [Nat.ble_eq_true_of_le (Nat.le_of_lt_succ hLtMax)]
      simp only [natDiv_eq, natMod_eq, hEven, show Nat.beq 0 0 = true from rfl, hLeafEq, ← hIdxEq]
      rw [shr1024_eq _ _ h64kjLt]
      rcases nat_lt2_cases (Nat.mod_lt (getCodeLeaf (bankIdx * 4 + q) / 2 ^ (64 * k + j))
          (by decide : 0 < 2)) with hm | hm <;> (rw [hm]; rfl)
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
          have hb0 := hEntBit q (64 * k + j) 0 hqLt h64kjLt (by decide)
          have hb1 := hEntBit q (64 * k + j) 1 hqLt h64kjLt (by decide)
          have hb2 := hEntBit q (64 * k + j) 2 hqLt h64kjLt (by decide)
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
          rw [nat_mod8_bits X, hb0', hb1', hb2']
          cases inBoot0EntryOff off <;> cases inBoot0EntryOff (off + 2) <;>
            cases inBoot0EntryOff (off + 4) <;> rfl
      exact hCongr.trans hck
    have hChunkLt641 : bankIdx * 64 + 16 * q + k < 641 := by
      have hMul : (bankIdx * 64 + 16 * q + k) * 128 < 641 * 128 :=
        Nat.lt_of_le_of_lt (hOffEq ▸ Nat.le_add_right _ (2 * j))
          (Nat.lt_trans hLtMax (by decide : 0x14004 < 641 * 128))
      exact Nat.lt_of_mul_lt_mul_right hMul
    have hBase16 : bankIdx * 64 + 16 * q + 16 ≤ 656 := by
      have hle640 : bankIdx * 64 + 16 * q ≤ 640 :=
        Nat.le_trans (Nat.le_add_right _ k) (Nat.le_of_lt_succ hChunkLt641)
      exact Nat.add_le_add_right hle640 16
    rcases nat_lt4_cases hqLt with hqv | hqv | hqv | hqv
    · rw [hqv, Nat.mul_zero, Nat.add_zero] at hChunkLt641 hBase16
      have h0 := scanSub16_elim hd0 hl0 hBase16
        (fun k hk => by
          have hc := hSubCh 0 k s0 (by decide) hk rfl
          rw [Nat.mul_zero, Nat.add_zero] at hc; exact hc)
        hs0 k hkLt hChunkLt641 j hjLt
      refine hFinish (getLeaf1 codeBank 0)
        (getLeaf1 entryBank 0 + getLeaf1 entryBank 1 % 4 * pow2_1024)
        (by rw [hqv]; exact hCodeEq 0 (by decide))
        (by rw [hqv, hEntEq 0 (by decide), hEntEq 1 (by decide), pow2_1024_eq])
        (by rw [hqv, Nat.mul_zero, Nat.add_zero]; exact h0)
    · rw [hqv] at hChunkLt641 hBase16
      have h1 := scanSub16_elim hd1 hl1 hBase16
        (fun k hk => hSubCh 1 k s1 (by decide) hk rfl) hs1 k hkLt hChunkLt641 j hjLt
      refine hFinish (getLeaf1 codeBank 1)
        (getLeaf1 entryBank 1 + getLeaf1 entryBank 2 % 4 * pow2_1024)
        (by rw [hqv]; exact hCodeEq 1 (by decide))
        (by rw [hqv, hEntEq 1 (by decide), hEntEq 2 (by decide), pow2_1024_eq])
        (by rw [hqv]; exact h1)
    · rw [hqv] at hChunkLt641 hBase16
      have h2 := scanSub16_elim hd2 hl2 hBase16
        (fun k hk => hSubCh 2 k s2 (by decide) hk rfl) hs2 k hkLt hChunkLt641 j hjLt
      refine hFinish (getLeaf1 codeBank 2)
        (getLeaf1 entryBank 2 + getLeaf1 entryBank 3 % 4 * pow2_1024)
        (by rw [hqv]; exact hCodeEq 2 (by decide))
        (by rw [hqv, hEntEq 2 (by decide), hEntEq 3 (by decide), pow2_1024_eq])
        (by rw [hqv]; exact h2)
    · rw [hqv] at hChunkLt641 hBase16
      have h3 := scanSub16_elim hd3 hl3 hBase16
        (fun k hk => hSubCh 3 k s3 (by decide) hk rfl) hs3 k hkLt hChunkLt641 j hjLt
      refine hFinish (getLeaf1 codeBank 3)
        (getLeaf1 entryBank 3 + getLeaf1 nextEntryBank 0 % 4 * pow2_1024)
        (by rw [hqv]; exact hCodeEq 3 (by decide))
        (by rw [hqv, hEntEq 3 (by decide), hNextEntEq, pow2_1024_eq])
        (by rw [hqv]; exact h3)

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
  have hRom : ∀ (b k : Nat) (t : ChunkTree4), k < 64 → isDepth3B 3 t = true →
      getRomChunk (b * 64 + k) = treeGet3 t k → t.get 3 k = getRomChunk (b * 64 + k) :=
    fun _ k t _ ht heq => (treeGet3_eq_get t ht k).symm.trans heq.symm
  have hRomStep : ∀ (b k : Nat), k < 64 →
      getRomChunk (b * 64 + k) =
        treeGet3 (match b with
          | 0 => boot0Bank00 | 1 => boot0Bank01 | 2 => boot0Bank02 | 3 => boot0Bank03
          | 4 => boot0Bank04 | 5 => boot0Bank05 | 6 => boot0Bank06 | 7 => boot0Bank07
          | 8 => boot0Bank08 | 9 => boot0Bank09 | 10 => boot0Bank10 | _ => .zero) k := by
    intro b k hk
    delta getRomChunk
    simp only [natDiv_eq, natMod_eq, nat_mul_add_div (by decide : 0 < 64) hk, nat_mul_add_mod hk]
    rfl
  have hCodeStep : ∀ (b q : Nat), q < 4 →
      getCodeLeaf (b * 4 + q) =
        getLeaf1 (match b with
          | 0 => boot0CodeBank00 | 1 => boot0CodeBank01 | 2 => boot0CodeBank02
          | 3 => boot0CodeBank03 | 4 => boot0CodeBank04 | 5 => boot0CodeBank05
          | 6 => boot0CodeBank06 | 7 => boot0CodeBank07 | 8 => boot0CodeBank08
          | 9 => boot0CodeBank09 | 10 => boot0CodeBank10 | _ => .zero) q := by
    intro b q hq
    delta getCodeLeaf
    simp only [natDiv_eq, natMod_eq, nat_mul_add_div (by decide : 0 < 4) hq, nat_mul_add_mod hq]
    rfl
  have hEntStep : ∀ (b q : Nat), q < 4 →
      getEntryLeaf (b * 4 + q) =
        getLeaf1 (match b with
          | 0 => boot0EntryBank00 | 1 => boot0EntryBank01 | 2 => boot0EntryBank02
          | 3 => boot0EntryBank03 | 4 => boot0EntryBank04 | 5 => boot0EntryBank05
          | 6 => boot0EntryBank06 | 7 => boot0EntryBank07 | 8 => boot0EntryBank08
          | 9 => boot0EntryBank09 | 10 => boot0EntryBank10 | _ => .zero) q := by
    intro b q hq
    delta getEntryLeaf
    simp only [natDiv_eq, natMod_eq, nat_mul_add_div (by decide : 0 < 4) hq, nat_mul_add_mod hq]
    rfl
  have hLo : (off / 8192) * 8192 ≤ off := Nat.div_mul_le_self off 8192
  have hHi : off < (off / 8192 + 1) * 8192 := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.lt_div_mul_add (by decide : 0 < 8192)
  have hbk : off / 8192 < 11 :=
    nat_div_lt_of_lt_mul (Nat.lt_trans hLt (by decide : 0x14004 < 11 * 8192))
  generalize hbv : off / 8192 = b at hLo hHi hbk
  cases b with
  | zero =>
    exact scanBank_elim (by decide) hd0 hlb0 hle0
      (fun k hk => hRom 0 k _ hk hd0 (hRomStep 0 k hk))
      (fun q hq => (hCodeStep 0 q hq).symm)
      (fun q hq => (hEntStep 0 q hq).symm)
      (hEntStep 1 0 (by decide)).symm bao1xBoot0_cfg_scan_b00 off hLo hHi hLt hEven
  | succ b => cases b with
  | zero =>
    exact scanBank_elim (by decide) hd1 hlb1 hle1
      (fun k hk => hRom 1 k _ hk hd1 (hRomStep 1 k hk))
      (fun q hq => (hCodeStep 1 q hq).symm)
      (fun q hq => (hEntStep 1 q hq).symm)
      (hEntStep 2 0 (by decide)).symm bao1xBoot0_cfg_scan_b01 off hLo hHi hLt hEven
  | succ b => cases b with
  | zero =>
    exact scanBank_elim (by decide) hd2 hlb2 hle2
      (fun k hk => hRom 2 k _ hk hd2 (hRomStep 2 k hk))
      (fun q hq => (hCodeStep 2 q hq).symm)
      (fun q hq => (hEntStep 2 q hq).symm)
      (hEntStep 3 0 (by decide)).symm bao1xBoot0_cfg_scan_b02 off hLo hHi hLt hEven
  | succ b => cases b with
  | zero =>
    exact scanBank_elim (by decide) hd3 hlb3 hle3
      (fun k hk => hRom 3 k _ hk hd3 (hRomStep 3 k hk))
      (fun q hq => (hCodeStep 3 q hq).symm)
      (fun q hq => (hEntStep 3 q hq).symm)
      (hEntStep 4 0 (by decide)).symm bao1xBoot0_cfg_scan_b03 off hLo hHi hLt hEven
  | succ b => cases b with
  | zero =>
    exact scanBank_elim (by decide) hd4 hlb4 hle4
      (fun k hk => hRom 4 k _ hk hd4 (hRomStep 4 k hk))
      (fun q hq => (hCodeStep 4 q hq).symm)
      (fun q hq => (hEntStep 4 q hq).symm)
      (hEntStep 5 0 (by decide)).symm bao1xBoot0_cfg_scan_b04 off hLo hHi hLt hEven
  | succ b => cases b with
  | zero =>
    exact scanBank_elim (by decide) hd5 hlb5 hle5
      (fun k hk => hRom 5 k _ hk hd5 (hRomStep 5 k hk))
      (fun q hq => (hCodeStep 5 q hq).symm)
      (fun q hq => (hEntStep 5 q hq).symm)
      (hEntStep 6 0 (by decide)).symm bao1xBoot0_cfg_scan_b05 off hLo hHi hLt hEven
  | succ b => cases b with
  | zero =>
    exact scanBank_elim (by decide) hd6 hlb6 hle6
      (fun k hk => hRom 6 k _ hk hd6 (hRomStep 6 k hk))
      (fun q hq => (hCodeStep 6 q hq).symm)
      (fun q hq => (hEntStep 6 q hq).symm)
      (hEntStep 7 0 (by decide)).symm bao1xBoot0_cfg_scan_b06 off hLo hHi hLt hEven
  | succ b => cases b with
  | zero =>
    exact scanBank_elim (by decide) hd7 hlb7 hle7
      (fun k hk => hRom 7 k _ hk hd7 (hRomStep 7 k hk))
      (fun q hq => (hCodeStep 7 q hq).symm)
      (fun q hq => (hEntStep 7 q hq).symm)
      (hEntStep 8 0 (by decide)).symm bao1xBoot0_cfg_scan_b07 off hLo hHi hLt hEven
  | succ b => cases b with
  | zero =>
    exact scanBank_elim (by decide) hd8 hlb8 hle8
      (fun k hk => hRom 8 k _ hk hd8 (hRomStep 8 k hk))
      (fun q hq => (hCodeStep 8 q hq).symm)
      (fun q hq => (hEntStep 8 q hq).symm)
      (hEntStep 9 0 (by decide)).symm bao1xBoot0_cfg_scan_b08 off hLo hHi hLt hEven
  | succ b => cases b with
  | zero =>
    exact scanBank_elim (by decide) hd9 hlb9 hle9
      (fun k hk => hRom 9 k _ hk hd9 (hRomStep 9 k hk))
      (fun q hq => (hCodeStep 9 q hq).symm)
      (fun q hq => (hEntStep 9 q hq).symm)
      (hEntStep 10 0 (by decide)).symm bao1xBoot0_cfg_scan_b09 off hLo hHi hLt hEven
  | succ b => cases b with
  | zero =>
    exact scanBank_elim (by decide) hd10 hlb10 hle10
      (fun k hk => hRom 10 k _ hk hd10 (hRomStep 10 k hk))
      (fun q hq => (hCodeStep 10 q hq).symm)
      (fun q hq => (hEntStep 10 q hq).symm)
      rfl bao1xBoot0_cfg_scan_b10 off hLo hHi hLt hEven
  | succ b => exact absurd hbk (Nat.not_lt.mpr (Nat.add_le_add_right (Nat.zero_le b) 11))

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
      (rw [hb2, hb4] at hMod; exact Nat.noConfusion hMod)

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
  refine ⟨hLo, ?_⟩
  rw [← Nat.add_sub_of_le hLo, hB, hS]
  exact Nat.add_lt_add_left (Nat.lt_trans hLt (by decide : 0x14004 < 93296)) 0x60000000

private theorem boot0_start_add_toNat {off : Nat} (hlt : off < 0x14004) :
    (BOOT0_START + BitVec.ofNat 32 off).toNat = BOOT0_START.toNat + off := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hB : BOOT0_START.toNat = 0x60000000 := rfl
  have h1 : off < 2 ^ 32 := Nat.lt_trans hlt (by decide : 0x14004 < 2 ^ 32)
  have h2 : 0x60000000 + off < 2 ^ 32 :=
    Nat.lt_trans (Nat.add_lt_add_left hlt 0x60000000) (by decide : 0x60000000 + 0x14004 < 2 ^ 32)
  rw [hB, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

theorem inBoot0EntryPc_of_off {off : Nat} (h : inBoot0EntryOff off = true) :
    inBoot0EntryPc (BOOT0_START + BitVec.ofNat 32 off) = true := by
  obtain ⟨hlt, _⟩ := inBoot0EntryOff_lt h
  unfold inBoot0EntryPc
  rw [boot0_start_add_toNat hlt, Nat.ble_eq_true_of_le (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, h]; rfl

theorem inBoot0CodePc_of_off {off : Nat} (h : inBoot0CodeOff off = true) :
    inBoot0CodePc (BOOT0_START + BitVec.ofNat 32 off) = true := by
  obtain ⟨hlt, _⟩ := inBoot0CodeOff_lt h
  unfold inBoot0CodePc
  rw [boot0_start_add_toNat hlt, Nat.ble_eq_true_of_le (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, h]; rfl

theorem natSub_eq (a b : Nat) : Nat.sub a b = a - b := rfl

theorem rawU32Fast_mod65536 (off : Nat) (hLt : off < 0x14004) (hEven : off % 2 = 0) :
    rawU32Fast off % 65536 = (boot0U16At off).toNat := by
  rw [← boot0U32At_toNat off hLt hEven]
  unfold boot0U32At boot0U16At
  have hb : ∀ k, (boot0ByteAt k).toBitVec.toNat = (boot0ByteAt k).toNat := fun _ => rfl
  have hlt : ∀ k, (boot0ByteAt k).toNat < 256 := fun k => (boot0ByteAt k).toBitVec.isLt
  simp only [BitVec.toNat_append, hb, Nat.reduceAdd]
  rw [or_shiftLeft_eq_add _ _ 8 (hlt off),
      or_shiftLeft_eq_add _ _ 16 (byte_pair_lt_65536 (hlt off) (hlt (off + 1))),
      or_shiftLeft_eq_add _ _ 24 (byte_triple_lt_16M (hlt off) (hlt (off + 1)) (hlt (off + 2)))]
  rw [Nat.add_assoc _ (_ * 65536) (_ * 16777216),
      show (16777216 : Nat) = 256 * 65536 from rfl, ← Nat.mul_assoc, ← Nat.add_mul,
      Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (byte_pair_lt_65536 (hlt off) (hlt (off + 1)))]

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.boot0_scan_all_slots'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms boot0_scan_all_slots

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
