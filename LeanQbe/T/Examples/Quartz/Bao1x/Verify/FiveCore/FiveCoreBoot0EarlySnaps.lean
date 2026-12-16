/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0FastRx
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0WordTree4
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared O(log N) Chunk-Tree Snapshots & Adapters (`FiveCoreBoot0EarlySnaps`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`, zero `maxRecDepth` overrides):
1. `FChunks α`: balanced binary tree of small lists (`≤ 8` elements per leaf) giving `O(log N)`
   kernel stack depth for `fCachePopTree`, `mkFSnapTree`, `fSnapCheckTree`, and bounds checks.
2. `katBurst0Words`, `earlyEnv`, `earlyFMmio`, `earlyAvoidAll`, and the 8 concrete Early-Init
   boundary snapshots (`0x6000_0000 → 0x6000_44b4`).
3. Reusable O(1) `FStateMatches` loop/CSR adapters (`f_csrrw_mtvec`, `f_csr_irq_write`,
   `f_csrrs_read_mim`, `f_delay3_*`, `f_clk_2fa0_zero_lo`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

/-- Balanced binary tree of small lists (`O(log N)` kernel reduction depth, zero `maxRecDepth`!). -/
inductive FChunks (α : Type) where
  | leaf (xs : List α)
  | node (l r : FChunks α)

def fFoldListT {α γ : Type} (f : Tree4 γ → α → Tree4 γ) : Tree4 γ → List α → Tree4 γ
  | acc, [] => acc
  | acc, x :: xs =>
    match f acc x with
    | .leaf v => fFoldListT f (.leaf v) xs
    | .node c0 c1 c2 c3 => fFoldListT f (.node c0 c1 c2 c3) xs

def fFoldTreeT {α γ : Type} (f : Tree4 γ → α → Tree4 γ) : Tree4 γ → FChunks α → Tree4 γ
  | acc, .leaf xs => fFoldListT f acc xs
  | acc, .node l r =>
    match fFoldTreeT f acc l with
    | .leaf v => fFoldTreeT f (.leaf v) r
    | .node c0 c1 c2 c3 => fFoldTreeT f (.node c0 c1 c2 c3) r

def fFoldListR : FR32 → List (Nat × Nat) → FR32
  | acc, [] => acc
  | acc, p :: xs =>
    match acc.set p.1 p.2 with
    | ⟨lo, hi⟩ => fFoldListR ⟨lo, hi⟩ xs

def fFoldTreeR : FR32 → FChunks (Nat × Nat) → FR32
  | acc, .leaf xs => fFoldListR acc xs
  | acc, .node l r =>
    match fFoldTreeR acc l with
    | ⟨lo, hi⟩ => fFoldTreeR ⟨lo, hi⟩ r

def FChunks.all {α : Type} (p : α → Bool) : FChunks α → Bool
  | .leaf xs => xs.all p
  | .node l r => l.all p && r.all p

/-- Populate an `FCache` strictly from a balanced `FChunks (Nat × Nat)` tree (`O(log N)` depth). -/
def fCachePopTree (avoidB : BitVec 32 → Bool) (t : FChunks (Nat × Nat)) (c : FCache) : FCache :=
  fFoldTreeT (fun acc p => fCachePopRange avoidB p.1 p.2 acc) c t

/-- Build a concrete `FState` snapshot strictly from balanced `FChunks` trees (`O(log N)` depth). -/
def mkFSnapTree (pc dt : Nat) (regs lo hi : FChunks (Nat × Nat)) : FState :=
  { pc := pc
  , dt := dt
  , regs := fFoldTreeR FR32.empty regs
  , sramLo := fFoldTreeT (fun t p => t.set 7 p.1 p.2) (.leaf FUnk) lo
  , sramHi := fFoldTreeT (fun t p => t.set 6 p.1 p.2) (.leaf FUnk) hi }

/-- Boolean check that `s` agrees with every entry of `mkFSnapTree pc dt regs lo hi`. -/
def fSnapCheckTree (pc dt : Nat) (regs lo hi : FChunks (Nat × Nat)) (s : FState) : Bool :=
  (s.pc == pc) && (s.dt == dt) &&
  regs.all (fun p => s.regs.get p.1 == p.2) &&
  lo.all (fun p => s.sramLo.get 7 p.1 == p.2) &&
  hi.all (fun p => s.sramHi.get 6 p.1 == p.2)

/-- Exact 16-word COMBOHASH SHA-512 KAT digest (Burst 0, ticks `1663027..1663161`). -/
def katBurst0Words : List (BitVec 32) :=
  [ 0x0700_0000#32, 0xf1c9_d4a8#32, 0xa8d8_6a1f#32, 0x3aa7_1ad7#32,
    0x39ac_c753#32, 0xa7f7_9820#32, 0xd559_b131#32, 0xd0d7_8605#32,
    0x2174_518e#32, 0xaa2e_bb8d#32, 0x1699_957c#32, 0xe146_675e#32,
    0x9a0b_4199#32, 0x4048_e786#32, 0x23fa_2a05#32, 0x8961_97e4#32 ]

def katBurst0Nats : List Nat := katBurst0Words.map BitVec.toNat

/-- Base early-init environment (base peripherals + Burst 0 KAT SHA-512 digest window). -/
def earlyEnv : MmioEnv 32 := withWordsFrom 0 fiveCoreBaseEnv katBurst0Words

/-- Fast `Nat` MMIO oracle matching `earlyEnv`. -/
def earlyFMmio : Nat → Nat → Nat → Nat := fiveCoreFMmio 0 (some katBurst0Nats)

/-- Avoids all 4 single-visit `early_init` `Classical.choose` target PCs. -/
def earlyAvoidAll (p : BitVec 32) : Bool :=
  (p != 0x6000_2c18#32) && (p != 0x6000_3344#32) &&
  (p != 0x6000_3eb4#32) && (p != 0x6000_44b4#32)

/-- Avoids all single-visit `early_init` target PCs except `exceptPc`. -/
def earlyAvoidExcept (exceptPc p : BitVec 32) : Bool :=
  (p == exceptPc) || earlyAvoidAll p

/-- Concrete `FState` right after `sram_zero` (`pc = 0x6000_0416`, `tick = 1572870`). -/
def earlyInitAfterSramZeroF : FState :=
  let r := ((FR32.empty.set 10 0x6120_0000).set 5 0x6120_0000).set 7 0x6120_0000
  ⟨0x6000_0416, 1572870, r, .leaf 0, .leaf 0⟩

def earlyClkRegs : FChunks (Nat × Nat) :=
  .node
  (.node
    (.leaf [
        (1, 0x60002e56), (2, 0x611ff9cc), (5, 0x00003f7f),
        (6, 0x40040000), (7, 0x0000000c), (8, 0x00000022)])
    (.leaf [
        (9, 0x61000000), (10, 0x00000001), (11, 0x00000000),
        (12, 0x00000053), (13, 0x00003311), (14, 0x00000029), (15, 0x61005000)]))
  (.node
    (.leaf [
        (16, 0x40042000), (17, 0x00001f3f), (18, 0x611ffd04),
        (19, 0x40053000), (21, 0x00000000), (22, 0xe001c000)])
    (.leaf [
        (23, 0x603db000), (24, 0x0000ffff), (25, 0x0000fc00),
        (26, 0x00000f1f), (28, 0x0000000e), (29, 0x00040000), (31, 0x611ffc7c)]))
def earlyClkLo : FChunks (Nat × Nat) :=
  .leaf [(1, 0x00000000), (2, 0x00000000), (8, 0x00000000)]
def earlyClkHi : FChunks (Nat × Nat) :=
  .node
  (.node
    (.leaf [
        (3772, 0x00000000), (3874, 0x00000000),
        (3876, 0x00000000), (3878, 0x00000000), (3880, 0x00000000)])
    (.leaf [
        (3882, 0x00000000), (3884, 0x00000000),
        (3886, 0x00000000), (3888, 0x00000000), (3890, 0x00000000)]))
  (.node
    (.leaf [
        (3892, 0x00000000), (3894, 0x00000000),
        (3896, 0x00000000), (3898, 0x00000000), (3900, 0x00000000)])
    (.leaf [
        (3902, 0x00000000), (3904, 0x00000000),
        (4020, 0x00000000), (4027, 0x00000000), (4028, 0x00000000)]))
def earlyClkSnap : FState :=
  mkFSnapTree 0x60003344 1628562 earlyClkRegs earlyClkLo earlyClkHi

def earlyMidB2Regs : FChunks (Nat × Nat) :=
  .node
  (.node
    (.leaf [
        (1, 0x171e424b), (2, 0x611ff70c), (5, 0xa6f36dc9),
        (6, 0x536b29b2), (7, 0x6e926401), (8, 0x648a4f45), (9, 0x08042ae7)])
    (.leaf [
        (10, 0xd11ee700), (11, 0xd21ee7a3), (12, 0x939c6299),
        (13, 0x000000b3), (14, 0xfa43289f), (15, 0x6e926401), (16, 0x071e424b)]))
  (.node
    (.leaf [
        (17, 0xd31ee793), (18, 0x671e424b), (19, 0x08042ae7),
        (20, 0xa6f36dc9), (21, 0x536b29b2), (22, 0x371e424b), (23, 0x64b38978)])
    (.leaf [
        (24, 0x08042ae7), (25, 0xd01ee7c3), (26, 0x169f7897), (27, 0xfa43289f),
        (28, 0xa6f36dc9), (29, 0x169f7897), (30, 0x6e926401), (31, 0x536b29b2)]))
def earlyMidB2Lo : FChunks (Nat × Nat) :=
  .leaf [(1, 0x00000000), (2, 0x00000000), (8, 0x00000000)]
def earlyMidB2Hi : FChunks (Nat × Nat) :=
  .node
  (.node
    (.node
      (.node
        (.node
          (.leaf [
              (3523, 0x00000002), (3524, 0x611ff9ec),
              (3535, 0xa6f36dc9), (3536, 0x169f7897), (3537, 0xa6f36dc9)])
          (.leaf [
              (3538, 0x169f7897), (3539, 0x671e424b), (3540, 0x169f7897),
              (3541, 0x8fc096a0), (3544, 0x6e926401), (3545, 0xd01ee7c3)]))
        (.node
          (.leaf [
              (3546, 0x6e926401), (3547, 0xd31ee793),
              (3548, 0x6e926401), (3554, 0xd21ee7a3), (3557, 0x00000003)])
          (.leaf [
              (3558, 0x839c6299), (3559, 0xfa43289f), (3560, 0xa6f36dc9),
              (3561, 0xfa43289f), (3564, 0x3fbdd60d), (3567, 0x939c6299)])))
      (.node
        (.node
          (.leaf [
              (3568, 0x83bb8d52), (3569, 0x3d93fd89),
              (3570, 0xe39c6299), (3571, 0x65e4dd21), (3572, 0x3d93fd89)])
          (.leaf [
              (3573, 0x97a85b0d), (3574, 0xc1a40db8), (3575, 0x955469eb),
              (3576, 0x3fbcd60d), (3577, 0x97a85b0d), (3578, 0xc1a40db8)]))
        (.node
          (.leaf [
              (3579, 0x955469eb), (3580, 0x3fbbd60d),
              (3581, 0x897864b3), (3582, 0x96a08fc0), (3583, 0x4f45648a)])
          (.leaf [
              (3584, 0x65e4dd21), (3585, 0x83bb8d52), (3586, 0x3d93fd89),
              (3587, 0xb39c6299), (3588, 0x955469eb), (3589, 0x3fbed60d)]))))
    (.node
      (.node
        (.node
          (.leaf [
              (3590, 0x65e4dd21), (3591, 0x83bb8d52),
              (3592, 0x97a85b0d), (3593, 0x97a85b0d), (3594, 0xc1a40db8)])
          (.leaf [
              (3595, 0xc1a40db8), (3601, 0x955469eb), (3686, 0x32f4d195),
              (3687, 0x31e37718), (3688, 0x30ca1aa6), (3689, 0x1f6f598f)]))
        (.node
          (.leaf [
              (3690, 0x603db000), (3691, 0xe001c000),
              (3692, 0x00000000), (3693, 0x1d3e628e), (3694, 0x40053000)])
          (.leaf [
              (3695, 0x1c25001c), (3696, 0x1e57ff3f), (3697, 0x1b0da7e9),
              (3698, 0x6000353c), (3702, 0x00000f1f), (3703, 0x0000fc00)])))
      (.node
        (.node
          (.leaf [
              (3707, 0x00000000), (3708, 0x00000000),
              (3709, 0x00000000), (3710, 0x00000000), (3711, 0x00000000)])
          (.leaf [
              (3712, 0x00000000), (3713, 0x00000000), (3714, 0x00000000),
              (3715, 0x00000000), (3716, 0x00000000), (3717, 0x00000000)]))
        (.node
          (.leaf [
              (3718, 0x00000000), (3719, 0x00000000), (3720, 0x00000000),
              (3721, 0x00000000), (3722, 0x00000000), (3723, 0x00000000)])
          (.leaf [
              (3724, 0x00000000), (3725, 0x00000000), (3726, 0x00000000),
              (3727, 0x00000000), (3728, 0x00000000), (3729, 0x00000000)])))))
  (.node
    (.node
      (.node
        (.node
          (.leaf [
              (3730, 0x00000000), (3731, 0x00000000),
              (3732, 0x00000000), (3733, 0x00000000), (3734, 0x00000000)])
          (.leaf [
              (3735, 0x00000000), (3736, 0x00000000), (3737, 0x00000000),
              (3738, 0x00000000), (3739, 0x00000000), (3740, 0x00000000)]))
        (.node
          (.leaf [
              (3741, 0x00000000), (3742, 0x00000000),
              (3743, 0x00000000), (3744, 0x00000000), (3745, 0x00000000)])
          (.leaf [
              (3746, 0x00000000), (3747, 0x00000000), (3748, 0x00000000),
              (3749, 0x00000000), (3750, 0x00000000), (3751, 0x00000000)])))
      (.node
        (.node
          (.leaf [
              (3752, 0x00000000), (3753, 0x00000000),
              (3754, 0x00000000), (3755, 0x00000000), (3756, 0x00000000)])
          (.leaf [
              (3757, 0x00000000), (3758, 0x00000000), (3759, 0x00000000),
              (3760, 0x00000000), (3761, 0x00000000), (3762, 0x00000000)]))
        (.node
          (.leaf [
              (3763, 0x00000000), (3764, 0x00000000), (3765, 0x00000000),
              (3766, 0x00000000), (3767, 0x00000000), (3768, 0x00000000)])
          (.leaf [
              (3769, 0x00000000), (3770, 0x00000000), (3772, 0x00000000),
              (3773, 0x1b0da7e9), (3774, 0x1c25001c), (3775, 0x1d3e628e)]))))
    (.node
      (.node
        (.node
          (.leaf [
              (3776, 0x1e57ff3f), (3777, 0x1f6f598f),
              (3778, 0x30ca1aa6), (3779, 0x31e37718), (3780, 0x32f4d195)])
          (.leaf [
              (3781, 0x00000000), (3782, 0x00000000), (3783, 0x00000000),
              (3784, 0x00000000), (3987, 0x00000000), (3988, 0x1b0da7e9)]))
        (.node
          (.leaf [
              (3989, 0x00000000), (3990, 0x1c25001c),
              (3991, 0x00000000), (3992, 0x1d3e628e), (3993, 0x00000000)])
          (.leaf [
              (3994, 0x1e57ff3f), (3995, 0x00000000), (3996, 0x1f6f598f),
              (3997, 0x00000000), (3998, 0x30ca1aa6), (3999, 0x00000000)])))
      (.node
        (.node
          (.leaf [
              (4000, 0x31e37718), (4001, 0x00000000),
              (4002, 0x32f4d195), (4003, 0x00000001), (4004, 0x340c3205)])
          (.leaf [
              (4005, 0x00000001), (4006, 0x35258f71), (4007, 0x00000001),
              (4008, 0x363ee9e2), (4009, 0x00000001), (4010, 0x37564a54)]))
        (.node
          (.leaf [
              (4011, 0x00000001), (4012, 0x386fa43a), (4013, 0x00000001),
              (4014, 0x398701cb), (4015, 0x00000001), (4016, 0x3a98635b)])
          (.leaf [
              (4017, 0x00000001), (4018, 0x3bb1fce2), (4019, 0x4002e000),
              (4020, 0x00010020), (4027, 0x00000000), (4028, 0x00000000)])))))
def earlyMidB2Snap : FState :=
  mkFSnapTree 0x600087ae 1634796 earlyMidB2Regs earlyMidB2Lo earlyMidB2Hi

def earlyB2Regs : FChunks (Nat × Nat) :=
  .node
  (.node
    (.leaf [
        (1, 0x60003564), (2, 0x611ff9cc), (5, 0x611ff894),
        (6, 0x60013df4), (7, 0x611ff8d4), (8, 0x40040000), (9, 0x611ffd0c)])
    (.leaf [
        (10, 0x00000000), (11, 0x5dd94a9c), (12, 0x5d000000),
        (13, 0x00139753), (14, 0x611ffe44), (15, 0x00000000), (16, 0x00000000)]))
  (.node
    (.leaf [
        (17, 0x00000138), (18, 0xd94a9cef), (19, 0x40053000),
        (20, 0x1397535d), (21, 0x00000000), (22, 0xe001c000), (23, 0x603db000)])
    (.leaf [
        (24, 0x1f6f598f), (25, 0x30ca1aa6), (26, 0x31e37718), (27, 0x32f4d195),
        (28, 0x6d97abd8), (29, 0x30ca1aa6), (30, 0x31e37718), (31, 0x611ffe44)]))
def earlyB2Lo : FChunks (Nat × Nat) :=
  .leaf [(1, 0x00000000), (2, 0x00000000), (8, 0x00000000)]
def earlyB2Hi : FChunks (Nat × Nat) :=
  .node
  (.node
    (.node
      (.node
        (.leaf [
            (3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c),
            (3702, 0x00000f1f), (3703, 0x0000fc00), (3873, 0x00000000), (3874, 0x1b0da7e9)])
        (.leaf [
            (3875, 0x00000000), (3876, 0x1c25001c), (3877, 0x00000000), (3878, 0x1d3e628e),
            (3879, 0x00000000), (3880, 0x1e57ff3f), (3881, 0x00000000), (3882, 0x1f6f598f)]))
      (.node
        (.leaf [
            (3883, 0x00000000), (3884, 0x30ca1aa6), (3885, 0x00000000),
            (3886, 0x31e37718), (3887, 0x00000000), (3888, 0x32f4d195), (3889, 0x00000001)])
        (.leaf [
            (3890, 0x340c3205), (3891, 0x00000001), (3892, 0x35258f71), (3893, 0x00000001),
            (3894, 0x363ee9e2), (3895, 0x00000001), (3896, 0x37564a54), (3897, 0x00000001)])))
    (.node
      (.node
        (.leaf [
            (3898, 0x386fa43a), (3899, 0x00000001), (3900, 0x398701cb),
            (3901, 0x00000001), (3902, 0x3a98635b), (3903, 0x00000001), (3904, 0x3bb1fce2)])
        (.leaf [
            (3905, 0x4002e000), (3906, 0x00010020), (3907, 0xd94a9cef), (3908, 0x1397535d),
            (3909, 0x67492b6b), (3910, 0x7dcfb498), (3911, 0xc1627527), (3912, 0xfd6b3db8)]))
      (.node
        (.leaf [
            (3913, 0x9fe4b3ff), (3914, 0x0664a4ff), (3915, 0x6a528e7d), (3916, 0x3f28ca33),
            (3917, 0x166cfef1), (3918, 0xb66f2aef), (3919, 0xb8b55c6f), (3920, 0x4ae2aa33)])
        (.leaf [
            (3921, 0x9744d1a2), (3922, 0x9b6f1c29), (3923, 0xaa24c2a1), (3924, 0xdafdef1c),
            (3925, 0xdd19ef4a), (3926, 0x1af96af5), (3927, 0xf8e82ae2), (3928, 0xcbd197a4)]))))
  (.node
    (.node
      (.node
        (.leaf [
            (3929, 0x83e44ad3), (3930, 0xad464e5a), (3931, 0xc73b619a),
            (3932, 0xa9e956cf), (3933, 0x1a65baf7), (3934, 0xf7eeaf82), (3935, 0x20f52ebe)])
        (.leaf [
            (3936, 0xa40ff8a9), (3937, 0x02c29592), (3938, 0x4761dffb), (3939, 0x2445c3e1),
            (3940, 0xdb97110a), (3941, 0xe141610c), (3942, 0xd18d94ca), (3943, 0x3986c4c5)]))
      (.node
        (.leaf [
            (3944, 0xa0469df5), (3945, 0xb503d75d), (3946, 0xec90f1d2),
            (3947, 0xa43b8d07), (3948, 0x2c660f6a), (3949, 0xce32fb96), (3950, 0x749b54c2)])
        (.leaf [
            (3951, 0x08299456), (3952, 0xf35c3168), (3953, 0x1c95687a), (3954, 0x8b03a1e4),
            (3955, 0x83bbaf9c), (3956, 0x77d349ac), (3957, 0x18c9716a), (3958, 0xfb64c257)])))
    (.node
      (.node
        (.leaf [
            (3959, 0x01df10d4), (3960, 0x2a53994a), (3961, 0x87b3afa8),
            (3962, 0xe1f9d160), (3963, 0xfe2fd7e6), (3964, 0xa2501ebb), (3965, 0xb049e0da)])
        (.leaf [
            (3966, 0x31ba84cc), (3967, 0x97f0e00b), (3968, 0x38546b07), (3969, 0x6d97abd8),
            (3970, 0x365fe60f), (3971, 0x00000002), (3972, 0x00000000), (3973, 0x1b0da7e9)]))
      (.node
        (.leaf [
            (3974, 0x1c25001c), (3975, 0x1d3e628e), (3976, 0x1e57ff3f), (3977, 0x1f6f598f),
            (3978, 0x30ca1aa6), (3979, 0x31e37718), (3980, 0x32f4d195), (3981, 0x00000004)])
        (.leaf [
            (3982, 0x00000000), (3983, 0x00000000), (3984, 0x00000000), (3985, 0x5dd94a9c),
            (3986, 0x00139753), (3994, 0x1e57ff3f), (4027, 0x00000000), (4028, 0x00000000)]))))
def earlyB2Snap : FState :=
  mkFSnapTree 0x60003674 1641030 earlyB2Regs earlyB2Lo earlyB2Hi

def earlyB5Regs : FChunks (Nat × Nat) :=
  .node
  (.node
    (.leaf [
        (1, 0x60003820), (2, 0x611ff9cc), (5, 0x600022ce),
        (6, 0x60013df4), (7, 0x611ff8d4), (8, 0x40040000), (9, 0x611ffd0c)])
    (.leaf [
        (10, 0x00000001), (11, 0x00055730), (12, 0x00055000),
        (13, 0x00040000), (14, 0x61046000), (15, 0xe001c000), (16, 0x00000000)]))
  (.node
    (.leaf [
        (17, 0x00000138), (18, 0x535dd94a), (19, 0x40053000),
        (20, 0x1397535d), (21, 0x00000000), (22, 0xe001c000), (23, 0x603db000)])
    (.leaf [
        (24, 0x1f6f598f), (25, 0x30ca1aa6), (26, 0x31e37718), (27, 0x32f4d195),
        (28, 0x6d97abd8), (29, 0x30ca1aa6), (30, 0x31e37718), (31, 0x611ffe44)]))
def earlyB5Lo : FChunks (Nat × Nat) :=
  .leaf [
    (1, 0x00000000), (2, 0x00000000), (3, 0x00000000), (5, 0x61006000),
    (6, 0x61006000), (7, 0x61046000), (6144, 0x00040000), (6145, 0x00000000)]
def earlyB5Hi : FChunks (Nat × Nat) :=
  .node
  (.node
    (.node
      (.node
        (.leaf [
            (3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c),
            (3702, 0x00000f1f), (3703, 0x0000fc00), (3873, 0x00000000), (3874, 0x1b0da7e9)])
        (.leaf [
            (3875, 0x00000000), (3876, 0x1c25001c), (3877, 0x00000000), (3878, 0x1d3e628e),
            (3879, 0x00000000), (3880, 0x1e57ff3f), (3881, 0x00000000), (3882, 0x1f6f598f)]))
      (.node
        (.leaf [
            (3883, 0x00000000), (3884, 0x30ca1aa6), (3885, 0x00000000),
            (3886, 0x31e37718), (3887, 0x00000000), (3888, 0x32f4d195), (3889, 0x00000001)])
        (.leaf [
            (3890, 0x340c3205), (3891, 0x00000001), (3892, 0x35258f71), (3893, 0x00000001),
            (3894, 0x363ee9e2), (3895, 0x00000001), (3896, 0x37564a54), (3897, 0x00000001)])))
    (.node
      (.node
        (.leaf [
            (3898, 0x386fa43a), (3899, 0x00000001), (3900, 0x398701cb),
            (3901, 0x00000001), (3902, 0x3a98635b), (3903, 0x00000001), (3904, 0x3bb1fce2)])
        (.leaf [
            (3905, 0x4002e000), (3906, 0x00010020), (3907, 0xd94a9cef), (3908, 0x1397535d),
            (3909, 0x67492b6b), (3910, 0x7dcfb498), (3911, 0xc1627527), (3912, 0xfd6b3db8)]))
      (.node
        (.leaf [
            (3913, 0x9fe4b3ff), (3914, 0x0664a4ff), (3915, 0x6a528e7d), (3916, 0x3f28ca33),
            (3917, 0x166cfef1), (3918, 0xb66f2aef), (3919, 0xb8b55c6f), (3920, 0x4ae2aa33)])
        (.leaf [
            (3921, 0x9744d1a2), (3922, 0x9b6f1c29), (3923, 0xaa24c2a1), (3924, 0xdafdef1c),
            (3925, 0xdd19ef4a), (3926, 0x1af96af5), (3927, 0xf8e82ae2), (3928, 0xcbd197a4)]))))
  (.node
    (.node
      (.node
        (.leaf [
            (3929, 0x83e44ad3), (3930, 0xad464e5a), (3931, 0xc73b619a),
            (3932, 0xa9e956cf), (3933, 0x1a65baf7), (3934, 0xf7eeaf82), (3935, 0x20f52ebe)])
        (.leaf [
            (3936, 0xa40ff8a9), (3937, 0x02c29592), (3938, 0x4761dffb), (3939, 0x2445c3e1),
            (3940, 0xdb97110a), (3941, 0xe141610c), (3942, 0xd18d94ca), (3943, 0x3986c4c5)]))
      (.node
        (.leaf [
            (3944, 0xa0469df5), (3945, 0xb503d75d), (3946, 0xec90f1d2),
            (3947, 0xa43b8d07), (3948, 0x2c660f6a), (3949, 0xce32fb96), (3950, 0x749b54c2)])
        (.leaf [
            (3951, 0x08299456), (3952, 0xf35c3168), (3953, 0x1c95687a), (3954, 0x8b03a1e4),
            (3955, 0x83bbaf9c), (3956, 0x77d349ac), (3957, 0x18c9716a), (3958, 0xfb64c257)])))
    (.node
      (.node
        (.leaf [
            (3959, 0x01df10d4), (3960, 0x2a53994a), (3961, 0x87b3afa8),
            (3962, 0xe1f9d160), (3963, 0xfe2fd7e6), (3964, 0xa2501ebb), (3965, 0xb049e0da)])
        (.leaf [
            (3966, 0x31ba84cc), (3967, 0x97f0e00b), (3968, 0x38546b07), (3969, 0x6d97abd8),
            (3970, 0x365fe60f), (3971, 0x00000002), (3972, 0x00000000), (3973, 0x1b0da7e9)]))
      (.node
        (.leaf [
            (3974, 0x1c25001c), (3975, 0x1d3e628e), (3976, 0x1e57ff3f), (3977, 0x1f6f598f),
            (3978, 0x30ca1aa6), (3979, 0x31e37718), (3980, 0x32f4d195), (3981, 0x00000004)])
        (.leaf [
            (3982, 0x00000000), (3983, 0x00000000), (3984, 0x00000000), (3985, 0x97535dd9),
            (3986, 0x00000013), (3994, 0x1e57ff3f), (4027, 0x00000000), (4028, 0x00000000)]))))
def earlyB5Snap : FState :=
  mkFSnapTree 0x60003b16 1642147 earlyB5Regs earlyB5Lo earlyB5Hi

def earlyMidH1Regs : FChunks (Nat × Nat) :=
  .node
  (.node
    (.leaf [
        (1, 0x00000000), (2, 0x611ff9cc), (5, 0x60014a74),
        (6, 0x60014aac), (7, 0x60014a24), (8, 0x600145c4), (9, 0x60014aec)])
    (.leaf [
        (10, 0x60014764), (11, 0x00000000), (12, 0x600148ac),
        (13, 0x600145c4), (14, 0x40020268), (15, 0x60014a24), (16, 0x60014ac4)]))
  (.node
    (.leaf [
        (17, 0x60014aac), (18, 0x60014a74), (19, 0x00000000),
        (20, 0x60014ac4), (21, 0x600145c4), (22, 0x60014aec), (23, 0x603db000)])
    (.leaf [
        (24, 0x60014b8c), (25, 0x00000000), (26, 0x40020268), (27, 0x00000000),
        (28, 0x60014764), (29, 0x00000000), (30, 0x600145c4), (31, 0x600148ac)]))
def earlyMidH1Lo : FChunks (Nat × Nat) :=
  .leaf [
    (1, 0x00000000), (2, 0x00000000), (3, 0x00000000), (5, 0x61006000),
    (6, 0x61006000), (7, 0x61046000), (6144, 0x00040000), (6145, 0x00000000)]
def earlyMidH1Hi : FChunks (Nat × Nat) :=
  .node
  (.node
    (.node
      (.node
        (.leaf [
            (3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c),
            (3702, 0x00000f1f), (3703, 0x0000fc00), (3704, 0x40022800), (3705, 0x00000000)])
        (.leaf [
            (3873, 0x00000000), (3874, 0x1b0da7e9), (3875, 0x00000000), (3876, 0x1c25001c),
            (3877, 0x00000000), (3878, 0x1d3e628e), (3879, 0x00000000), (3880, 0x1e57ff3f)]))
      (.node
        (.leaf [
            (3881, 0x00000000), (3882, 0x1f6f598f), (3883, 0x00000000), (3884, 0x30ca1aa6),
            (3885, 0x00000000), (3886, 0x31e37718), (3887, 0x00000000), (3888, 0x32f4d195)])
        (.leaf [
            (3889, 0x00000001), (3890, 0x340c3205), (3891, 0x00000001), (3892, 0x35258f71),
            (3893, 0x00000001), (3894, 0x363ee9e2), (3895, 0x00000001), (3896, 0x37564a54)])))
    (.node
      (.node
        (.leaf [
            (3897, 0x00000001), (3898, 0x386fa43a), (3899, 0x00000001),
            (3900, 0x398701cb), (3901, 0x00000001), (3902, 0x3a98635b), (3903, 0x00000001)])
        (.leaf [
            (3904, 0x3bb1fce2), (3905, 0x4002e000), (3906, 0x00010020), (3907, 0xd94a9cef),
            (3908, 0x1397535d), (3909, 0x67492b6b), (3910, 0x7dcfb498), (3911, 0xc1627527)]))
      (.node
        (.leaf [
            (3912, 0xfd6b3db8), (3913, 0x9fe4b3ff), (3914, 0x0664a4ff), (3915, 0x6a528e7d),
            (3916, 0x3f28ca33), (3917, 0x166cfef1), (3918, 0xb66f2aef), (3919, 0xb8b55c6f)])
        (.leaf [
            (3920, 0x4ae2aa33), (3921, 0x9744d1a2), (3922, 0x9b6f1c29), (3923, 0xaa24c2a1),
            (3924, 0xdafdef1c), (3925, 0xdd19ef4a), (3926, 0x1af96af5), (3927, 0xf8e82ae2)]))))
  (.node
    (.node
      (.node
        (.leaf [
            (3928, 0xcbd197a4), (3929, 0x83e44ad3), (3930, 0xad464e5a),
            (3931, 0xc73b619a), (3932, 0xa9e956cf), (3933, 0x1a65baf7), (3934, 0xf7eeaf82)])
        (.leaf [
            (3935, 0x20f52ebe), (3936, 0xa40ff8a9), (3937, 0x02c29592), (3938, 0x4761dffb),
            (3939, 0x2445c3e1), (3940, 0xdb97110a), (3941, 0xe141610c), (3942, 0xd18d94ca)]))
      (.node
        (.leaf [
            (3943, 0x3986c4c5), (3944, 0xa0469df5), (3945, 0xb503d75d), (3946, 0xec90f1d2),
            (3947, 0xa43b8d07), (3948, 0x2c660f6a), (3949, 0xce32fb96), (3950, 0x749b54c2)])
        (.leaf [
            (3951, 0x08299456), (3952, 0xf35c3168), (3953, 0x1c95687a), (3954, 0x8b03a1e4),
            (3955, 0x83bbaf9c), (3956, 0x77d349ac), (3957, 0x18c9716a), (3958, 0xfb64c257)])))
    (.node
      (.node
        (.leaf [
            (3959, 0x01df10d4), (3960, 0x2a53994a), (3961, 0x87b3afa8),
            (3962, 0xe1f9d160), (3963, 0xfe2fd7e6), (3964, 0xa2501ebb), (3965, 0xb049e0da)])
        (.leaf [
            (3966, 0x31ba84cc), (3967, 0x97f0e00b), (3968, 0x38546b07), (3969, 0x6d97abd8),
            (3970, 0x365fe60f), (3971, 0x00000002), (3972, 0x00000000), (3973, 0x1b0da7e9)]))
      (.node
        (.leaf [
            (3974, 0x1c25001c), (3975, 0x1d3e628e), (3976, 0x1e57ff3f), (3977, 0x1f6f598f),
            (3978, 0x30ca1aa6), (3979, 0x31e37718), (3980, 0x32f4d195), (3981, 0x00000004)])
        (.leaf [
            (3982, 0x00000000), (3983, 0x00000000), (3984, 0x00000000), (3985, 0x97535dd9),
            (3986, 0x00000013), (3994, 0x1e57ff3f), (4027, 0x00000000), (4028, 0x00000000)]))))
def earlyMidH1Snap : FState :=
  mkFSnapTree 0x60003e60 1648785 earlyMidH1Regs earlyMidH1Lo earlyMidH1Hi

def earlyMidH2Regs : FChunks (Nat × Nat) :=
  .node
  (.node
    (.leaf [
        (1, 0x00000000), (2, 0x611ff9cc), (5, 0x60014a78),
        (6, 0x60014aac), (7, 0x00000000), (8, 0x00000000), (9, 0x40022800)])
    (.leaf [
        (10, 0x00000000), (11, 0x00000000), (12, 0x00000000),
        (13, 0x00000000), (14, 0x400204b4), (15, 0x00000000), (16, 0x60014ac4)]))
  (.node
    (.leaf [
        (17, 0x60014aac), (18, 0x60014a78), (19, 0x00000000),
        (20, 0x60014ac4), (21, 0x00000000), (22, 0x60014aec), (23, 0x603db000)])
    (.leaf [
        (24, 0x60014b8c), (25, 0x00000000), (26, 0x400204b4), (27, 0x00000000),
        (28, 0x00000000), (29, 0x00000000), (30, 0x00000000), (31, 0x00000000)]))
def earlyMidH2Lo : FChunks (Nat × Nat) :=
  .leaf [
    (1, 0x00000000), (2, 0x00000000), (3, 0x00000000), (5, 0x61006000),
    (6, 0x61006000), (7, 0x61046000), (6144, 0x00040000), (6145, 0x00000000)]
def earlyMidH2Hi : FChunks (Nat × Nat) :=
  .node
  (.node
    (.node
      (.node
        (.leaf [
            (3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c),
            (3702, 0x00000f1f), (3703, 0x0000fc00), (3704, 0x40022800), (3705, 0x00000000)])
        (.leaf [
            (3873, 0x00000000), (3874, 0x1b0da7e9), (3875, 0x00000000), (3876, 0x1c25001c),
            (3877, 0x00000000), (3878, 0x1d3e628e), (3879, 0x00000000), (3880, 0x1e57ff3f)]))
      (.node
        (.leaf [
            (3881, 0x00000000), (3882, 0x1f6f598f), (3883, 0x00000000), (3884, 0x30ca1aa6),
            (3885, 0x00000000), (3886, 0x31e37718), (3887, 0x00000000), (3888, 0x32f4d195)])
        (.leaf [
            (3889, 0x00000001), (3890, 0x340c3205), (3891, 0x00000001), (3892, 0x35258f71),
            (3893, 0x00000001), (3894, 0x363ee9e2), (3895, 0x00000001), (3896, 0x37564a54)])))
    (.node
      (.node
        (.leaf [
            (3897, 0x00000001), (3898, 0x386fa43a), (3899, 0x00000001),
            (3900, 0x398701cb), (3901, 0x00000001), (3902, 0x3a98635b), (3903, 0x00000001)])
        (.leaf [
            (3904, 0x3bb1fce2), (3905, 0x4002e000), (3906, 0x00010020), (3907, 0xd94a9cef),
            (3908, 0x1397535d), (3909, 0x67492b6b), (3910, 0x7dcfb498), (3911, 0xc1627527)]))
      (.node
        (.leaf [
            (3912, 0xfd6b3db8), (3913, 0x9fe4b3ff), (3914, 0x0664a4ff), (3915, 0x6a528e7d),
            (3916, 0x3f28ca33), (3917, 0x166cfef1), (3918, 0xb66f2aef), (3919, 0xb8b55c6f)])
        (.leaf [
            (3920, 0x4ae2aa33), (3921, 0x9744d1a2), (3922, 0x9b6f1c29), (3923, 0xaa24c2a1),
            (3924, 0xdafdef1c), (3925, 0xdd19ef4a), (3926, 0x1af96af5), (3927, 0xf8e82ae2)]))))
  (.node
    (.node
      (.node
        (.leaf [
            (3928, 0xcbd197a4), (3929, 0x83e44ad3), (3930, 0xad464e5a),
            (3931, 0xc73b619a), (3932, 0xa9e956cf), (3933, 0x1a65baf7), (3934, 0xf7eeaf82)])
        (.leaf [
            (3935, 0x20f52ebe), (3936, 0xa40ff8a9), (3937, 0x02c29592), (3938, 0x4761dffb),
            (3939, 0x2445c3e1), (3940, 0xdb97110a), (3941, 0xe141610c), (3942, 0xd18d94ca)]))
      (.node
        (.leaf [
            (3943, 0x3986c4c5), (3944, 0xa0469df5), (3945, 0xb503d75d), (3946, 0xec90f1d2),
            (3947, 0xa43b8d07), (3948, 0x2c660f6a), (3949, 0xce32fb96), (3950, 0x749b54c2)])
        (.leaf [
            (3951, 0x08299456), (3952, 0xf35c3168), (3953, 0x1c95687a), (3954, 0x8b03a1e4),
            (3955, 0x83bbaf9c), (3956, 0x77d349ac), (3957, 0x18c9716a), (3958, 0xfb64c257)])))
    (.node
      (.node
        (.leaf [
            (3959, 0x01df10d4), (3960, 0x2a53994a), (3961, 0x87b3afa8),
            (3962, 0xe1f9d160), (3963, 0xfe2fd7e6), (3964, 0xa2501ebb), (3965, 0xb049e0da)])
        (.leaf [
            (3966, 0x31ba84cc), (3967, 0x97f0e00b), (3968, 0x38546b07), (3969, 0x6d97abd8),
            (3970, 0x365fe60f), (3971, 0x00000002), (3972, 0x00000000), (3973, 0x1b0da7e9)]))
      (.node
        (.leaf [
            (3974, 0x1c25001c), (3975, 0x1d3e628e), (3976, 0x1e57ff3f), (3977, 0x1f6f598f),
            (3978, 0x30ca1aa6), (3979, 0x31e37718), (3980, 0x32f4d195), (3981, 0x00000004)])
        (.leaf [
            (3982, 0x00000000), (3983, 0x00000000), (3984, 0x00000000), (3985, 0x97535dd9),
            (3986, 0x00000013), (3994, 0x1e57ff3f), (4027, 0x00000000), (4028, 0x00000000)]))))
def earlyMidH2Snap : FState :=
  mkFSnapTree 0x60003d44 1655423 earlyMidH2Regs earlyMidH2Lo earlyMidH2Hi

def earlyHashRegs : FChunks (Nat × Nat) :=
  .node
  (.node
    (.leaf [
        (1, 0x00000000), (2, 0x611ff9cc), (5, 0x00000000),
        (6, 0x00000000), (7, 0x00000000), (8, 0x00000000), (9, 0x40022800)])
    (.leaf [
        (10, 0x4002b000), (11, 0x00000001), (12, 0x00000000),
        (13, 0x00000000), (14, 0x400206b0), (15, 0x00000000), (16, 0x00000000)]))
  (.node
    (.leaf [
        (17, 0x00000000), (18, 0x00000000), (19, 0x00000000),
        (20, 0x00000000), (21, 0x00000000), (22, 0x00000000), (23, 0x603db000)])
    (.leaf [
        (24, 0x60014c74), (25, 0x00000000), (26, 0x400206b0), (27, 0x00000000),
        (28, 0x00000000), (29, 0x00000000), (30, 0x00000000), (31, 0x00000000)]))
def earlyHashLo : FChunks (Nat × Nat) :=
  .leaf [
    (1, 0x00000000), (2, 0x00000000), (3, 0x00000000), (5, 0x61006000),
    (6, 0x61006000), (7, 0x61046000), (6144, 0x00040000), (6145, 0x00000000)]
def earlyHashHi : FChunks (Nat × Nat) :=
  .node
  (.node
    (.node
      (.node
        (.leaf [
            (3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c),
            (3702, 0x00000f1f), (3703, 0x0000fc00), (3873, 0x00000000), (3874, 0x1b0da7e9)])
        (.leaf [
            (3875, 0x00000000), (3876, 0x1c25001c), (3877, 0x00000000), (3878, 0x1d3e628e),
            (3879, 0x00000000), (3880, 0x1e57ff3f), (3881, 0x00000000), (3882, 0x1f6f598f)]))
      (.node
        (.leaf [
            (3883, 0x00000000), (3884, 0x30ca1aa6), (3885, 0x00000000),
            (3886, 0x31e37718), (3887, 0x00000000), (3888, 0x32f4d195), (3889, 0x00000001)])
        (.leaf [
            (3890, 0x340c3205), (3891, 0x00000001), (3892, 0x35258f71), (3893, 0x00000001),
            (3894, 0x363ee9e2), (3895, 0x00000001), (3896, 0x37564a54), (3897, 0x00000001)])))
    (.node
      (.node
        (.leaf [
            (3898, 0x386fa43a), (3899, 0x00000001), (3900, 0x398701cb),
            (3901, 0x00000001), (3902, 0x3a98635b), (3903, 0x00000001), (3904, 0x3bb1fce2)])
        (.leaf [
            (3905, 0x4002e000), (3906, 0x00010020), (3907, 0xd94a9cef), (3908, 0x1397535d),
            (3909, 0x67492b6b), (3910, 0x7dcfb498), (3911, 0xc1627527), (3912, 0xfd6b3db8)]))
      (.node
        (.leaf [
            (3913, 0x9fe4b3ff), (3914, 0x0664a4ff), (3915, 0x6a528e7d), (3916, 0x3f28ca33),
            (3917, 0x166cfef1), (3918, 0xb66f2aef), (3919, 0xb8b55c6f), (3920, 0x4ae2aa33)])
        (.leaf [
            (3921, 0x9744d1a2), (3922, 0x9b6f1c29), (3923, 0xaa24c2a1), (3924, 0xdafdef1c),
            (3925, 0xdd19ef4a), (3926, 0x1af96af5), (3927, 0xf8e82ae2), (3928, 0xcbd197a4)]))))
  (.node
    (.node
      (.node
        (.leaf [
            (3929, 0x83e44ad3), (3930, 0xad464e5a), (3931, 0xc73b619a),
            (3932, 0xa9e956cf), (3933, 0x1a65baf7), (3934, 0xf7eeaf82), (3935, 0x20f52ebe)])
        (.leaf [
            (3936, 0xa40ff8a9), (3937, 0x02c29592), (3938, 0x4761dffb), (3939, 0x2445c3e1),
            (3940, 0xdb97110a), (3941, 0xe141610c), (3942, 0xd18d94ca), (3943, 0x3986c4c5)]))
      (.node
        (.leaf [
            (3944, 0xa0469df5), (3945, 0xb503d75d), (3946, 0xec90f1d2),
            (3947, 0xa43b8d07), (3948, 0x2c660f6a), (3949, 0xce32fb96), (3950, 0x749b54c2)])
        (.leaf [
            (3951, 0x08299456), (3952, 0xf35c3168), (3953, 0x1c95687a), (3954, 0x8b03a1e4),
            (3955, 0x83bbaf9c), (3956, 0x77d349ac), (3957, 0x18c9716a), (3958, 0xfb64c257)])))
    (.node
      (.node
        (.leaf [
            (3959, 0x01df10d4), (3960, 0x2a53994a), (3961, 0x87b3afa8),
            (3962, 0xe1f9d160), (3963, 0xfe2fd7e6), (3964, 0xa2501ebb), (3965, 0xb049e0da)])
        (.leaf [
            (3966, 0x31ba84cc), (3967, 0x97f0e00b), (3968, 0x38546b07), (3969, 0x6d97abd8),
            (3970, 0x365fe60f), (3971, 0x00000002), (3972, 0x00000000), (3973, 0x1b0da7e9)]))
      (.node
        (.leaf [
            (3974, 0x1c25001c), (3975, 0x1d3e628e), (3976, 0x1e57ff3f), (3977, 0x1f6f598f),
            (3978, 0x30ca1aa6), (3979, 0x31e37718), (3980, 0x32f4d195), (3981, 0x00000004)])
        (.leaf [
            (3982, 0x00000000), (3983, 0x00000000), (3984, 0x00000000), (3985, 0x97535dd9),
            (3986, 0x00000013), (3994, 0x1e57ff3f), (4027, 0x00000000), (4028, 0x00000000)]))))
def earlyHashSnap : FState :=
  mkFSnapTree 0x60003eb4 1662062 earlyHashRegs earlyHashLo earlyHashHi

def earlyEndFRegs : FChunks (Nat × Nat) :=
  .node
  (.node
    (.leaf [
        (1, 0x60004374), (2, 0x611ff9cc), (5, 0x00000000),
        (6, 0x60013df4), (7, 0x00000000), (8, 0x00139753), (9, 0x00008961)])
    (.leaf [
        (10, 0x5a5a5a5a), (11, 0x40052000), (12, 0xa5a5a5a5),
        (13, 0x611ffbb4), (14, 0x611ffbb4), (15, 0x00000000), (16, 0x00000000)]))
  (.node
    (.leaf [
        (17, 0x000001c8), (18, 0x00000000), (19, 0x611ffa0c),
        (20, 0x00000025), (21, 0x00000000), (22, 0x28010000), (23, 0x603db000)])
    (.leaf [
        (24, 0x0000fc00), (25, 0x40040000), (26, 0x00000f1f), (27, 0x00000000),
        (28, 0x611ffa31), (29, 0x00000000), (30, 0x28000000), (31, 0x611ffbb4)]))
def earlyEndFLo : FChunks (Nat × Nat) :=
  .leaf [
    (1, 0x00000001), (2, 0x00000000), (3, 0x00000000), (5, 0x61006000),
    (6, 0x61006000), (7, 0x61046000), (6144, 0x00040000), (6145, 0x00000000)]
def earlyEndFHi : FChunks (Nat × Nat) :=
  .node
  (.node
    (.node
      (.leaf [
          (3548, 0xb0380bf5), (3581, 0x67df33da),
          (3582, 0xa876ac9c), (3703, 0x0000fc00), (3743, 0x67492b6b)])
      (.leaf [
          (3744, 0x7dcfb498), (3745, 0xc1627527),
          (3746, 0xfd6b3db8), (3747, 0x9fe4b3ff), (3748, 0x0664a4ff)]))
    (.node
      (.leaf [
          (3749, 0x6a528e7d), (3750, 0x3f28ca33),
          (3751, 0x166cfef1), (3752, 0xb66f2aef), (3753, 0xb8b55c6f)])
      (.leaf [
          (3754, 0x4ae2aa33), (3755, 0x9744d1a2),
          (3756, 0x9b6f1c29), (3757, 0xaa24c2a1), (3758, 0xdafdef1c)])))
  (.node
    (.node
      (.leaf [
          (3759, 0xdd19ef4a), (3760, 0x1af96af5),
          (3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3)])
      (.leaf [
          (3764, 0xad464e5a), (3765, 0xc73b619a),
          (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82)]))
    (.node
      (.leaf [
          (3769, 0x20f52ebe), (3770, 0xa40ff8a9),
          (3771, 0x02c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1)])
      (.leaf [
          (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca),
          (3805, 0x00000002), (3819, 0x00139753), (3820, 0x00000000)])))
def earlyEndFSnap : FState :=
  mkFSnapTree 0x600044b4 1666159 earlyEndFRegs earlyEndFLo earlyEndFHi

end -- @[expose] public section

/-! ## Soundness of `fCachePopTree`, `fSnapCheckTree`, & Loop/CSR Adapters (`<= std3`) -/

private def esValToOpt (v : Nat) : Option (BitVec 32) :=
  if v < FUnk then some (BitVec.ofNat 32 v) else none

private def esTreeMap {α β : Type} (f : α → β) : Tree4 α → Tree4 β
  | .leaf v => .leaf (f v)
  | .node c0 c1 c2 c3 =>
    .node (esTreeMap f c0) (esTreeMap f c1) (esTreeMap f c2) (esTreeMap f c3)

private theorem esTreeMap_get {α β : Type} (f : α → β) :
    ∀ (d : Nat) (t : Tree4 α) (i : Nat), (esTreeMap f t).get d i = f (t.get d i)
  | _, .leaf _, _ => by simp [esTreeMap, Tree4.get]
  | 0, .node c0 _ _ _, _ => esTreeMap_get f 0 c0 0
  | d + 1, .node c0 c1 c2 c3, i => by
    dsimp only [esTreeMap, Tree4.get]
    split
    · exact esTreeMap_get f d c0 _
    · split
      · exact esTreeMap_get f d c1 _
      · split
        · exact esTreeMap_get f d c2 _
        · exact esTreeMap_get f d c3 _

private theorem es_fr32_empty_get (i : Nat) :
    FR32.empty.get i = if i = 0 then 0 else FUnk := by
  by_cases h0 : i = 0
  · subst h0; rfl
  · have h0b : (i == 0) = false := beq_false_of_ne h0
    dsimp only [FR32.empty, FR32.get]; simp only [h0, h0b, Bool.false_eq_true, ↓reduceIte]
    have hq4 : ∀ k : Nat, (FQ4.mk FUnk FUnk FUnk FUnk).get k = FUnk := fun k => by
      match k with | 0 | 1 | 2 | _ + 3 => rfl
    by_cases hlt : i < 16
    · simp only [hlt, ↓reduceIte, FB16.get]
      split; exact hq4 _; split; exact hq4 _; split; exact hq4 _; exact hq4 _
    · simp only [hlt, ↓reduceIte, FB16.get]
      split; exact hq4 _; split; exact hq4 _; split; exact hq4 _; exact hq4 _

private def esToRx (fs : FState) : RxState :=
  { pc := BitVec.ofNat 32 fs.pc
  , dt := fs.dt
  , regs := Tree4.ofFn 3 (fun i => esValToOpt (fs.regs.get i))
  , sramLo := esTreeMap esValToOpt fs.sramLo
  , sramHi := esTreeMap esValToOpt fs.sramHi }

private theorem esToRx_reg_get (fr : FR32) (r : Reg) :
    RxRegs.get (Tree4.ofFn 3 (fun i => esValToOpt (fr.get i))) r =
      esValToOpt (fr.get r.toFin.val) := by
  unfold RxRegs.get
  by_cases h0 : r.toFin.val = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]; rfl
  · have h0b : (r.toFin.val == 0) = false := beq_false_of_ne h0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte]
    exact Tree4.get_ofFn 3 _ r.toFin.val (by have := r.toFin.isLt; omega)

private theorem esToRx_matches {t0 : Nat} {fs : FState} {st : MmioState 32}
    (hM : FStateMatches t0 fs st) : RxStateMatches t0 (esToRx fs) st := by
  rcases hM with ⟨_, hPc, hDt, hR, hLo, hHi⟩
  refine ⟨hPc, hDt, ?_, ?_, ?_⟩
  · intro r v hv; dsimp only [esToRx] at hv; rw [esToRx_reg_get] at hv; unfold esValToOpt at hv
    split at hv
    · rename_i hlt; have hEq := Option.some.inj hv; subst hEq; exact hR r hlt
    · cases hv
  · intro i v hi hv; dsimp only [esToRx] at hv; rw [esTreeMap_get] at hv; unfold esValToOpt at hv
    split at hv
    · rename_i hlt; have hEq := Option.some.inj hv; subst hEq
      have hNat : (BitVec.ofNat 32 (fs.sramLo.get 7 i)).toNat = fs.sramLo.get 7 i :=
        Nat.mod_eq_of_lt hlt
      rw [hNat]; exact hLo i hi hlt
    · cases hv
  · intro i v hi hv; dsimp only [esToRx] at hv; rw [esTreeMap_get] at hv; unfold esValToOpt at hv
    split at hv
    · rename_i hlt; have hEq := Option.some.inj hv; subst hEq
      have hNat : (BitVec.ofNat 32 (fs.sramHi.get 6 i)).toNat = fs.sramHi.get 6 i :=
        Nat.mod_eq_of_lt hlt
      rw [hNat]; exact hHi i hi hlt
    · cases hv

private theorem es_from_rx_same_mem {t0 pc' dt' : Nat} {fs : FState} {st' : MmioState 32}
    (hPcLt : pc' < FUnk)
    (hM : RxStateMatches t0 { esToRx fs with pc := BitVec.ofNat 32 pc', dt := dt' } st') :
    FStateMatches t0 { fs with pc := pc', dt := dt' } st' := by
  refine ⟨hPcLt, hM.1, hM.2.1, ?_, ?_, ?_⟩
  · intro r hlt
    have h1 : (esToRx fs).regs.get r = some (BitVec.ofNat 32 (fs.regs.get r.toFin.val)) := by
      dsimp only [esToRx]; rw [esToRx_reg_get]; unfold esValToOpt; rw [ite_eq_left hlt]
    exact hM.2.2.1 r _ h1
  · intro i hi hlt
    have h1 : (esToRx fs).sramLo.get 7 i = some (BitVec.ofNat 32 (fs.sramLo.get 7 i)) := by
      dsimp only [esToRx]; rw [esTreeMap_get]; unfold esValToOpt; rw [ite_eq_left hlt]
    have hL := hM.2.2.2.1 i _ hi h1
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hL
  · intro i hi hlt
    have h1 : (esToRx fs).sramHi.get 6 i = some (BitVec.ofNat 32 (fs.sramHi.get 6 i)) := by
      dsimp only [esToRx]; rw [esTreeMap_get]; unfold esValToOpt; rw [ite_eq_left hlt]
    have hL := hM.2.2.2.2 i _ hi h1
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hL

private theorem es_from_rx_reg_upd {t0 pc' dt' v' : Nat} {rd : Reg} {fs : FState}
    {st' : MmioState 32} (hPcLt : pc' < FUnk) (_hVLt : v' < FUnk)
    (hM : RxStateMatches t0
      { esToRx fs with pc := BitVec.ofNat 32 pc', dt := dt',
                       regs := (esToRx fs).regs.set rd (some (BitVec.ofNat 32 v')) } st') :
    FStateMatches t0 { fs with pc := pc', dt := dt', regs := fs.regs.set rd.toFin.val v' } st' := by
  refine ⟨hPcLt, hM.1, hM.2.1, ?_, ?_, ?_⟩
  · intro r hlt
    rw [fr32_get_set fs.regs rd.toFin.val r.toFin.val v' rd.toFin.isLt r.toFin.isLt] at hlt ⊢
    by_cases hr0 : r.toFin.val = 0
    · have hrx : r = .x0 := Reg.toFin_inj.mp (Fin.ext hr0)
      subst hrx; simp only [hr0, ↓reduceIte]; exact regFile_get_x0 _
    · simp only [hr0, ↓reduceIte] at hlt ⊢
      have h0b : (r.toFin.val == 0) = false := beq_false_of_ne hr0
      by_cases he : r.toFin.val = rd.toFin.val
      · have hEq : r = rd := Reg.toFin_inj.mp (Fin.ext he)
        subst hEq; simp only [↓reduceIte]
        have hG : ((esToRx fs).regs.set r (some (BitVec.ofNat 32 v'))).get r =
            some (BitVec.ofNat 32 v') := by
          unfold RxRegs.get RxRegs.set; simp only [h0b, Bool.false_eq_true, ↓reduceIte,
            Tree4.get_set_same]
        exact hM.2.2.1 r _ hG
      · simp only [he, ↓reduceIte] at hlt ⊢
        have hG : ((esToRx fs).regs.set rd (some (BitVec.ofNat 32 v'))).get r =
            some (BitVec.ofNat 32 (fs.regs.get r.toFin.val)) := by
          unfold RxRegs.get RxRegs.set; simp only [h0b, Bool.false_eq_true, ↓reduceIte]
          by_cases hrd0 : rd.toFin.val = 0
          · have hrd0b : (rd.toFin.val == 0) = true := beq_iff_eq.mpr hrd0
            simp only [hrd0b, ↓reduceIte]
            have h1 := esToRx_reg_get fs.regs r; unfold RxRegs.get at h1
            simp only [h0b, Bool.false_eq_true, ↓reduceIte] at h1
            dsimp only [esToRx]; rw [h1]; unfold esValToOpt; rw [ite_eq_left hlt]
          · have hrd0b : (rd.toFin.val == 0) = false := beq_false_of_ne hrd0
            simp only [hrd0b, Bool.false_eq_true, ↓reduceIte]
            rw [Tree4.get_set_ne 3 _ rd.toFin.val r.toFin.val _
              (by have := rd.toFin.isLt; omega) (by have := r.toFin.isLt; omega) (Ne.symm he)]
            dsimp only [esToRx]
            rw [Tree4.get_ofFn 3 _ r.toFin.val (by have := r.toFin.isLt; omega)]
            unfold esValToOpt; rw [ite_eq_left hlt]
        exact hM.2.2.1 r _ hG
  · intro i hi hlt
    have h1 : (esToRx fs).sramLo.get 7 i = some (BitVec.ofNat 32 (fs.sramLo.get 7 i)) := by
      dsimp only [esToRx]; rw [esTreeMap_get]; unfold esValToOpt; rw [ite_eq_left hlt]
    have hL := hM.2.2.2.1 i _ hi h1
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hL
  · intro i hi hlt
    have h1 : (esToRx fs).sramHi.get 6 i = some (BitVec.ofNat 32 (fs.sramHi.get 6 i)) := by
      dsimp only [esToRx]; rw [esTreeMap_get]; unfold esValToOpt; rw [ite_eq_left hlt]
    have hL := hM.2.2.2.2 i _ hi h1
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hL

private theorem fFoldTreeT_eq {α γ : Type} (f : Tree4 γ → α → Tree4 γ) (P : Tree4 γ → Prop)
    (hStep : ∀ acc x, P acc → P (f acc x)) :
    ∀ (t : FChunks α) (acc : Tree4 γ), P acc → P (fFoldTreeT f acc t) := by
  have hList : ∀ (xs : List α) (acc : Tree4 γ), P acc → P (fFoldListT f acc xs) := by
    intro xs; induction xs with
    | nil => intro acc hA; exact hA
    | cons hd tl ih =>
      intro acc hA; unfold fFoldListT
      have h1 := hStep acc hd hA
      cases hEq : f acc hd with
      | leaf v => exact ih (.leaf v) (hEq ▸ h1)
      | node c0 c1 c2 c3 => exact ih (.node c0 c1 c2 c3) (hEq ▸ h1)
  intro t; induction t with
  | leaf xs => exact hList xs
  | node l r ihl ihr =>
    intro acc hA; unfold fFoldTreeT
    have h1 := ihl acc hA
    cases hEq : fFoldTreeT f acc l with
    | leaf v => exact ihr (.leaf v) (hEq ▸ h1)
    | node c0 c1 c2 c3 => exact ihr (.node c0 c1 c2 c3) (hEq ▸ h1)

public section

theorem fCachePopTree_valid (avoidB : BitVec 32 → Bool) (t : FChunks (Nat × Nat)) :
    ∀ c, FCacheValid avoidB c → FCacheValid avoidB (fCachePopTree avoidB t c) :=
  fun c hV => fFoldTreeT_eq (fun acc (p : Nat × Nat) => fCachePopRange avoidB p.1 p.2 acc)
    (FCacheValid avoidB)
      (fun acc (p : Nat × Nat) hA => fCachePopRange_valid avoidB p.1 p.2 acc hA) t c hV

theorem fSnapCheckTree_sound {t0 pc dt : Nat} {regs lo hi : FChunks (Nat × Nat)}
    {s : FState} {st : MmioState 32}
    (hRegBnd : regs.all (fun p => decide (p.1 < 32)) = true)
    (hLoBnd : lo.all (fun p => decide (p.1 < 4 ^ 7)) = true)
    (hHiBnd : hi.all (fun p => decide (p.1 < 4 ^ 6)) = true)
    (hM : FStateMatches t0 s st)
    (hChk : fSnapCheckTree pc dt regs lo hi s = true) :
    FStateMatches t0 (mkFSnapTree pc dt regs lo hi) st := by
  unfold fSnapCheckTree at hChk
  simp only [Bool.and_eq_true, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨hPc, hDt⟩, hRegs⟩, hLo⟩, hHi⟩
  have hFoldRList : ∀ (xs : List (Nat × Nat)) (acc : FR32),
      FRegsAgrees acc st.mach.data.regs →
      xs.all (fun p => decide (p.1 < 32)) = true →
      xs.all (fun p => s.regs.get p.1 == p.2) = true →
      FRegsAgrees (fFoldListR acc xs) st.mach.data.regs := by
    intro xs; induction xs with
    | nil => intro acc hA _ _; exact hA
    | cons hd tl ih =>
      intro acc hA hB hS
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hB hS
      unfold fFoldListR
      have hStep : FRegsAgrees (acc.set hd.1 hd.2) st.mach.data.regs := by
        intro r hlt
        rw [fr32_get_set acc hd.1 r.toFin.val hd.2 hB.1 r.toFin.isLt] at hlt ⊢
        by_cases hr0 : r.toFin.val = 0
        · have hrx : r = .x0 := Reg.toFin_inj.mp (Fin.ext hr0)
          subst hrx; simp only [hr0, ↓reduceIte]; exact regFile_get_x0 _
        · simp only [hr0, ↓reduceIte] at hlt ⊢
          by_cases he : r.toFin.val = hd.1
          · simp only [he, ↓reduceIte] at hlt ⊢
            have h1 := hM.2.2.2.1 r (by rw [he, hS.1]; exact hlt); rwa [he, hS.1] at h1
          · simp only [he, ↓reduceIte] at hlt ⊢; exact hA r hlt
      cases hEq : acc.set hd.1 hd.2 with
      | mk lo16 hi16 => exact ih ⟨lo16, hi16⟩ (hEq ▸ hStep) hB.2 hS.2
  have hFoldR : ∀ (t : FChunks (Nat × Nat)) (acc : FR32),
      FRegsAgrees acc st.mach.data.regs →
      t.all (fun p => decide (p.1 < 32)) = true →
      t.all (fun p => s.regs.get p.1 == p.2) = true →
      FRegsAgrees (fFoldTreeR acc t) st.mach.data.regs := by
    intro t; induction t with
    | leaf xs => exact hFoldRList xs
    | node l r ihl ihr =>
      intro acc hA hB hS
      simp only [FChunks.all, Bool.and_eq_true] at hB hS
      unfold fFoldTreeR; have h1 := ihl acc hA hB.1 hS.1
      cases hEq : fFoldTreeR acc l with
      | mk lo16 hi16 => exact ihr ⟨lo16, hi16⟩ (hEq ▸ h1) hB.2 hS.2
  have hFoldSList : ∀ (d : Nat) (base : BitVec 32) (tSrc : FSram) (xs : List (Nat × Nat))
      (acc : FSram),
      FSramAgrees d base tSrc st.mach.data.dmem →
      FSramAgrees d base acc st.mach.data.dmem →
      xs.all (fun p => decide (p.1 < 4 ^ d)) = true →
      xs.all (fun p => tSrc.get d p.1 == p.2) = true →
      FSramAgrees d base (fFoldListT (fun t p => t.set d p.1 p.2) acc xs) st.mach.data.dmem := by
    intro d base tSrc xs; induction xs with
    | nil => intro acc _ hA _ _; exact hA
    | cons hd tl ih =>
      intro acc hSrc hA hB hS
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hB hS
      unfold fFoldListT
      have hStep : FSramAgrees d base (acc.set d hd.1 hd.2) st.mach.data.dmem := by
        intro wIdx hw hlt
        by_cases he : wIdx = hd.1
        · subst he; rw [Tree4.get_set_same] at hlt ⊢
          have h1 := hSrc hd.1 hB.1 (by rw [hS.1]; exact hlt); rwa [hS.1] at h1
        · rw [Tree4.get_set_ne d acc hd.1 wIdx hd.2 hB.1 hw (Ne.symm he)] at hlt ⊢
          exact hA wIdx hw hlt
      cases hEq : acc.set d hd.1 hd.2 with
      | leaf v => exact ih (.leaf v) hSrc (hEq ▸ hStep) hB.2 hS.2
      | node c0 c1 c2 c3 => exact ih (.node c0 c1 c2 c3) hSrc (hEq ▸ hStep) hB.2 hS.2
  have hFoldS : ∀ (d : Nat) (base : BitVec 32) (tSrc : FSram) (t : FChunks (Nat × Nat))
      (acc : FSram),
      FSramAgrees d base tSrc st.mach.data.dmem →
      FSramAgrees d base acc st.mach.data.dmem →
      t.all (fun p => decide (p.1 < 4 ^ d)) = true →
      t.all (fun p => tSrc.get d p.1 == p.2) = true →
      FSramAgrees d base (fFoldTreeT (fun a p => a.set d p.1 p.2) acc t) st.mach.data.dmem := by
    intro d base tSrc t; induction t with
    | leaf xs => exact hFoldSList d base tSrc xs
    | node l r ihl ihr =>
      intro acc hSrc hA hB hS
      simp only [FChunks.all, Bool.and_eq_true] at hB hS
      unfold fFoldTreeT; have h1 := ihl acc hSrc hA hB.1 hS.1
      cases hEq : fFoldTreeT (fun a p => a.set d p.1 p.2) acc l with
      | leaf v => exact ihr (.leaf v) hSrc (hEq ▸ h1) hB.2 hS.2
      | node c0 c1 c2 c3 => exact ihr (.node c0 c1 c2 c3) hSrc (hEq ▸ h1) hB.2 hS.2
  have hEmptyR : FRegsAgrees FR32.empty st.mach.data.regs := by
    intro r hlt; rw [es_fr32_empty_get r.toFin.val] at hlt ⊢
    by_cases hr0 : r.toFin.val = 0
    · have hrx : r = .x0 := Reg.toFin_inj.mp (Fin.ext hr0)
      subst hrx; simp only [hr0, ↓reduceIte]; exact regFile_get_x0 _
    · simp only [hr0, ↓reduceIte] at hlt; omega
  have hEmptyS : ∀ d base, FSramAgrees d base (.leaf FUnk) st.mach.data.dmem := by
    intro d base i _ hlt; rw [vc_tree4_get_leaf] at hlt; omega
  refine ⟨by rw [← hPc]; exact hM.1, by dsimp only [mkFSnapTree]; rw [← hPc]; exact hM.2.1,
    by dsimp only [mkFSnapTree]; rw [← hDt]; exact hM.2.2.1,
    hFoldR regs FR32.empty hEmptyR hRegBnd hRegs,
    hFoldS 7 RX_SRAM_LO_BASE s.sramLo lo (.leaf FUnk) hM.2.2.2.2.1 (hEmptyS 7 _) hLoBnd hLo,
    hFoldS 6 RX_SRAM_HI_BASE s.sramHi hi (.leaf FUnk) hM.2.2.2.2.2 (hEmptyS 6 _) hHiBnd hHi⟩

theorem earlyEnv_agrees : RxEnvAgrees 0 earlyEnv (fMmioToRx earlyFMmio) :=
  fiveCoreFMmio_agrees_words 0 katBurst0Words (envNonDigestEq_refl _)

theorem boot0StepsAvoids_mono {env : MmioEnv 32} {P Q : BitVec 32 → Prop} {n : Nat}
    {s0 s1 : MmioState 32} (h : Boot0StepsAvoids env P n s0 s1) (hImp : ∀ p, P p → Q p) :
    Boot0StepsAvoids env Q n s0 s1 :=
  ⟨h.1, fun j hj sj hSj => hImp _ (h.2 j hj sj hSj)⟩

theorem early_step1_plus_av {env : MmioEnv 32} {n : Nat} {s0 s1 s2 : MmioState 32}
    (h1 : Boot0Steps env 1 s0 s1)
    (h2 : Boot0StepsAvoids env (fun p => earlyAvoidAll p = true) n s1 s2) :
    Boot0Steps env (1 + n) s0 s2 ∧
    ∀ j, 0 < j → j < 1 + n → ∀ sj, Boot0Steps env j s0 sj → earlyAvoidAll (pc32 sj) = true := by
  refine ⟨boot0Steps_trans h1 h2.1, fun j hj1 hjLt sj hSj => ?_⟩
  have hRem := boot0Steps_suffix_of_le h1 hSj (by omega)
  exact h2.2 (j - 1) (by omega) sj hRem

theorem early_trans_av {env : MmioEnv 32} {n1 n2 : Nat} {s0 s1 s2 : MmioState 32}
    (h1 : Boot0StepsAvoids env (fun p => earlyAvoidAll p = true) n1 s0 s1)
    (h2 : Boot0StepsAvoids env (fun p => earlyAvoidAll p = true) n2 s1 s2) :
    Boot0StepsAvoids env (fun p => earlyAvoidAll p = true) (n1 + n2) s0 s2 :=
  boot0StepsAvoids_trans h1 h2

theorem early_cast_av {env : MmioEnv 32} {P : BitVec 32 → Prop} {n m : Nat}
    {s0 s1 : MmioState 32} (hEq : n = m) (h : Boot0StepsAvoids env P n s0 s1) :
    Boot0StepsAvoids env P m s0 s1 := hEq ▸ h

theorem f_csrrw_mtvec (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop} {fs : FState} {st : MmioState 32} {rs1 : Reg}
    (hPcLt : fs.pc + 4 < FUnk)
    (hd : boot0FetchDecode (BitVec.ofNat 32 fs.pc) = some (4, ⟨.CSRRW .x0 rs1 0x305#12⟩))
    (hAv : avoidP (BitVec.ofNat 32 fs.pc))
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 fs st) :
    ∃ st', Boot0StepsAvoids env avoidP 1 st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      FStateMatches t0 { fs with pc := fs.pc + 4, dt := fs.dt + 1 } st' := by
  obtain ⟨st', hB, hInv', hNs', hNb', hIrq', hMRx'⟩ :=
    rx_csrrw_mtvec env hd hAv hInv (esToRx_matches hM)
  have hAdd : BitVec.ofNat 32 fs.pc + 4#32 = BitVec.ofNat 32 (fs.pc + 4) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.mod_eq_of_lt hM.1,
      Nat.mod_eq_of_lt hPcLt]
  rw [show (esToRx fs).pc + 4#32 = BitVec.ofNat 32 (fs.pc + 4) from hAdd] at hMRx'
  exact ⟨st', hB, hInv', hNs', hNb', hIrq', es_from_rx_same_mem hPcLt hMRx'⟩

theorem f_csr_irq_write (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop} {fs : FState} {st : MmioState 32} {op : Operation}
    (hPcLt : fs.pc + 4 < FUnk)
    (hOp : (∃ rs1, op = .CSRRW .x0 rs1 0xbc0#12) ∨
           (∃ rs1, op = .CSRRS .x0 rs1 0x300#12) ∨
           (∃ rs1, op = .CSRRS .x0 rs1 0x304#12))
    (hd : boot0FetchDecode (BitVec.ofNat 32 fs.pc) = some (4, ⟨op⟩))
    (hAv : avoidP (BitVec.ofNat 32 fs.pc))
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 fs st) :
    ∃ st', Boot0StepsAvoids env avoidP 1 st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      (∀ rs1, op = .CSRRW .x0 rs1 0xbc0#12 →
        st'.mach.data.csrs.mim = st.mach.data.regs.get rs1) ∧
      (∀ rs1, op = .CSRRS .x0 rs1 0x300#12 → st'.mach.data.csrs.mim = st.mach.data.csrs.mim) ∧
      (∀ rs1, op = .CSRRS .x0 rs1 0x304#12 → st'.mach.data.csrs.mim = st.mach.data.csrs.mim) ∧
      FStateMatches t0 { fs with pc := fs.pc + 4, dt := fs.dt + 1 } st' := by
  obtain ⟨st', hB, hInv', hNs', hNb', hM1, hM2, hM3, hMRx'⟩ :=
    rx_csr_irq_write env hOp hd hAv hInv (esToRx_matches hM)
  have hAdd : BitVec.ofNat 32 fs.pc + 4#32 = BitVec.ofNat 32 (fs.pc + 4) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.mod_eq_of_lt hM.1,
      Nat.mod_eq_of_lt hPcLt]
  rw [show (esToRx fs).pc + 4#32 = BitVec.ofNat 32 (fs.pc + 4) from hAdd] at hMRx'
  exact ⟨st', hB, hInv', hNs', hNb', hM1, hM2, hM3, es_from_rx_same_mem hPcLt hMRx'⟩

theorem f_csrrs_read_mim (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop} {fs : FState} {st : MmioState 32} {vMim : BitVec 32}
    (hPcLt : fs.pc + 4 < FUnk)
    (hd : boot0FetchDecode (BitVec.ofNat 32 fs.pc) = some (4, ⟨.CSRRS .a0 .x0 0xbc0#12⟩))
    (hMim : st.mach.data.csrs.mim = vMim)
    (hAv : avoidP (BitVec.ofNat 32 fs.pc))
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 fs st) :
    ∃ st', Boot0StepsAvoids env avoidP 1 st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      FStateMatches t0
        { fs with pc := fs.pc + 4, dt := fs.dt + 1,
                  regs := fs.regs.set 10 vMim.toNat } st' := by
  obtain ⟨st', hB, hInv', hNs', hNb', hIrq', hMRx'⟩ :=
    rx_csrrs_read_mim env hd hMim hAv hInv (esToRx_matches hM)
  have hAdd : BitVec.ofNat 32 fs.pc + 4#32 = BitVec.ofNat 32 (fs.pc + 4) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.mod_eq_of_lt hM.1,
      Nat.mod_eq_of_lt hPcLt]
  have hVM : BitVec.ofNat 32 vMim.toNat = vMim := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [show (esToRx fs).pc + 4#32 = BitVec.ofNat 32 (fs.pc + 4) from hAdd, ← hVM] at hMRx'
  exact ⟨st', hB, hInv', hNs', hNb', hIrq',
    es_from_rx_reg_upd (rd := .a0) hPcLt (BitVec.isLt _) hMRx'⟩

theorem f_delay3_jFirst_loop (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop}
    (pc0 pc1 pc2 pcExit : Nat) (sz0 sz1 sz2 : Nat)
    (op0 : Operation) (r : Reg) (immB : Int64) (k : Nat)
    (hPcExitLt : pcExit < FUnk)
    (hRne : r ≠ .x0) (hKpos : 0 < k) (hKlt : k < 2 ^ 32)
    (hOp0 : (∃ immJ : Int64, op0 = .JAL .x0 (.int64 immJ) ∧
              BitVec.ofNat 32 pc0 + immJ.toBitVec.setWidth 32 = BitVec.ofNat 32 pc1 ∧
              (BitVec.ofNat 32 pc1).toNat % 2 = 0) ∨
            (op0 = .ADDI .x0 .x0 (.int64 0) ∧
              BitVec.ofNat 32 pc0 + BitVec.ofNat 32 sz0 = BitVec.ofNat 32 pc1))
    (hS1 : BitVec.ofNat 32 pc1 + BitVec.ofNat 32 sz1 = BitVec.ofNat 32 pc2)
    (hBack : BitVec.ofNat 32 pc2 + immB.toBitVec.setWidth 32 = BitVec.ofNat 32 pc0)
    (hPc0Ev : (BitVec.ofNat 32 pc0).toNat % 2 = 0)
    (hS2 : BitVec.ofNat 32 pc2 + BitVec.ofNat 32 sz2 = BitVec.ofNat 32 pcExit)
    (hd0 : boot0FetchDecode (BitVec.ofNat 32 pc0) = some (sz0, ⟨op0⟩))
    (hd1 : boot0FetchDecode (BitVec.ofNat 32 pc1) = some (sz1, ⟨.ADDI r r (.int64 (-1))⟩))
    (hd2 : boot0FetchDecode (BitVec.ofNat 32 pc2) = some (sz2, ⟨.BNE r .x0 (.int64 immB)⟩))
    (hAv0 : avoidP (BitVec.ofNat 32 pc0)) (hAv1 : avoidP (BitVec.ofNat 32 pc1))
    (hAv2 : avoidP (BitVec.ofNat 32 pc2))
    {fs : FState} {st : MmioState 32}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 fs st)
    (hPc : fs.pc = pc0) (hR : fs.regs.get r.toFin.val = k) :
    ∃ st', Boot0StepsAvoids env avoidP (3 * k) st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      FStateMatches t0
        { fs with pc := pcExit, dt := fs.dt + 3 * k, regs := fs.regs.set r.toFin.val 0 } st' := by
  have hRxR : (esToRx fs).regs.get r = some (BitVec.ofNat 32 k) := by
    dsimp only [esToRx]; rw [esToRx_reg_get, hR]; unfold esValToOpt; rw [ite_eq_left hKlt]
  obtain ⟨st', hB, hInv', hNs', hNb', hIrq', hMRx'⟩ :=
    rx_delay3_jFirst_loop env (BitVec.ofNat 32 pc0) (BitVec.ofNat 32 pc1) (BitVec.ofNat 32 pc2)
      (BitVec.ofNat 32 pcExit) sz0 sz1 sz2 op0 r immB k hRne hKpos hKlt hOp0 hS1 hBack hPc0Ev hS2
      hd0 hd1 hd2 hAv0 hAv1 hAv2 hInv (esToRx_matches hM)
      (by dsimp only [esToRx]; rw [hPc]) hRxR
  exact ⟨st', hB, hInv', hNs', hNb', hIrq', es_from_rx_reg_upd hPcExitLt (by decide) hMRx'⟩

theorem f_delay3_decFirst_loop (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop}
    (pc0 pc1 pc2 pcExit : Nat) (immJ immB : Int64) (r : Reg) (k : Nat)
    (hPcExitLt : pcExit < FUnk)
    (hRne : r ≠ .x0) (hKpos : 0 < k) (hKlt : k < 2 ^ 32)
    (hS0 : BitVec.ofNat 32 pc0 + 2#32 = BitVec.ofNat 32 pc1)
    (hJ1 : BitVec.ofNat 32 pc1 + immJ.toBitVec.setWidth 32 = BitVec.ofNat 32 pc2)
    (hPc2Ev : (BitVec.ofNat 32 pc2).toNat % 2 = 0)
    (hBack : BitVec.ofNat 32 pc2 + immB.toBitVec.setWidth 32 = BitVec.ofNat 32 pc0)
    (hPc0Ev : (BitVec.ofNat 32 pc0).toNat % 2 = 0)
    (hS2 : BitVec.ofNat 32 pc2 + 2#32 = BitVec.ofNat 32 pcExit)
    (hd0 : boot0FetchDecode (BitVec.ofNat 32 pc0) = some (2, ⟨.ADDI r r (.int64 (-1))⟩))
    (hd1 : boot0FetchDecode (BitVec.ofNat 32 pc1) = some (2, ⟨.JAL .x0 (.int64 immJ)⟩))
    (hd2 : boot0FetchDecode (BitVec.ofNat 32 pc2) = some (2, ⟨.BNE r .x0 (.int64 immB)⟩))
    (hAv0 : avoidP (BitVec.ofNat 32 pc0)) (hAv1 : avoidP (BitVec.ofNat 32 pc1))
    (hAv2 : avoidP (BitVec.ofNat 32 pc2))
    {fs : FState} {st : MmioState 32}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 fs st)
    (hPc : fs.pc = pc0) (hR : fs.regs.get r.toFin.val = k) :
    ∃ st', Boot0StepsAvoids env avoidP (3 * k) st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      FStateMatches t0
        { fs with pc := pcExit, dt := fs.dt + 3 * k, regs := fs.regs.set r.toFin.val 0 } st' := by
  have hRxR : (esToRx fs).regs.get r = some (BitVec.ofNat 32 k) := by
    dsimp only [esToRx]; rw [esToRx_reg_get, hR]; unfold esValToOpt; rw [ite_eq_left hKlt]
  obtain ⟨st', hB, hInv', hNs', hNb', hIrq', hMRx'⟩ :=
    rx_delay3_decFirst_loop env (BitVec.ofNat 32 pc0) (BitVec.ofNat 32 pc1) (BitVec.ofNat 32 pc2)
      (BitVec.ofNat 32 pcExit) immJ immB r k hRne hKpos hKlt
      hS0 hJ1 hPc2Ev hBack hPc0Ev hS2 hd0 hd1 hd2 hAv0 hAv1 hAv2 hInv (esToRx_matches hM)
      (by dsimp only [esToRx]; rw [hPc]) hRxR
  exact ⟨st', hB, hInv', hNs', hNb', hIrq', es_from_rx_reg_upd hPcExitLt (by decide) hMRx'⟩

theorem f_clk_2fa0_zero_lo (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop}
    (hAv0 : avoidP 0x6000_2fa0#32) (hAv1 : avoidP 0x6000_2fa4#32) (hAv2 : avoidP 0x6000_2fa6#32)
    {fs : FState} {st : MmioState 32}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 fs st)
    (hLoZero : fs.sramLo = .leaf 0)
    (hPc : fs.pc = 0x6000_2fa0)
    (hA4 : fs.regs.get 14 = 0x6100_0000) (hA5 : fs.regs.get 15 = 0x6100_5000) :
    ∃ st', Boot0StepsAvoids env avoidP (3 * 5120) st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      FStateMatches t0
        { fs with pc := 0x6000_2faa, dt := fs.dt + 3 * 5120,
                  regs := fs.regs.set 14 0x6100_5000, sramLo := .leaf 0 } st' := by
  have hRxA4 : (esToRx fs).regs.get .a4 = some 0x6100_0000#32 := by
    dsimp only [esToRx]; rw [esToRx_reg_get]; change esValToOpt (fs.regs.get 14) = _
    rw [hA4]; rfl
  have hRxA5 : (esToRx fs).regs.get .a5 = some 0x6100_5000#32 := by
    dsimp only [esToRx]; rw [esToRx_reg_get]; change esValToOpt (fs.regs.get 15) = _
    rw [hA5]; rfl
  obtain ⟨st', hB, hInv', hNs', hNb', hIrq', hMRx'⟩ :=
    rx_clk_2fa0_loop_sound env hAv0 hAv1 hAv2 hInv (esToRx_matches hM)
      (by dsimp only [esToRx]; rw [hPc]) hRxA4 hRxA5
  have hLoAg : FSramAgrees 7 RX_SRAM_LO_BASE (.leaf 0) st'.mach.data.dmem := by
    intro i hi _
    rw [vc_tree4_get_leaf]
    have hGet : (rxSramSetRange 7 0 5120 (some 0#32) (esToRx fs).sramLo).get 7 i = some 0#32 := by
      rw [rxSramSetRange_get 7 0 5120 i (some 0#32) _ hi]
      split
      · rfl
      · dsimp only [esToRx]; rw [hLoZero]; rfl
    exact hMRx'.2.2.2.1 i 0#32 hi hGet
  have hM' := es_from_rx_reg_upd (rd := .a4) (pc' := 0x6000_2faa) (dt' := fs.dt + 3 * 5120)
    (v' := 0x6100_5000) (by decide) (by decide)
    ⟨hMRx'.1, hMRx'.2.1, hMRx'.2.2.1,
     (fun i w hi hw => by
        dsimp only [esToRx] at hw; rw [hLoZero] at hw; dsimp only [esTreeMap] at hw
        rw [vc_tree4_get_leaf] at hw; injection hw with he; subst he
        exact hLoAg i hi (by rw [vc_tree4_get_leaf]; decide)),
     hMRx'.2.2.2.2⟩
  exact ⟨st', hB, hInv', hNs', hNb', hIrq', hM'.1, hM'.2.1, hM'.2.2.1, hM'.2.2.2.1, hLoAg,
    hM'.2.2.2.2.2⟩

end -- public section

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fSnapCheckTree_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fSnapCheckTree_sound

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.f_clk_2fa0_zero_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms f_clk_2fa0_zero_lo

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
