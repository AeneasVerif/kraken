/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0EarlySnaps
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit

/-!
# Early-Init Segment 1 (`0x6000_0000 → stCu → stB1 → stClk → stMidB2`)

Strictly Tier-0 (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`,
zero `maxRecDepth` or `maxHeartbeats` overrides).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit (es_false)

private def es1IsLeaf0 : FSram → Bool
  | .leaf 0 => true
  | _ => false

private theorem es1IsLeaf0_eq {t : FSram} (h : es1IsLeaf0 t = true) : t = .leaf 0 := by
  cases t with
  | leaf v => cases v with | zero => rfl | succ _ => cases h
  | node _ _ _ _ => cases h

private theorem es1_chunk_step (x : BitVec 32) {c : FCache} (hC : FCacheValid earlyAvoidAll c)
    {n pc1 dt1 : Nat} {s0 : FState} {regs1 lo1 hi1 : FChunks (Nat × Nat)} {st0 : MmioState 32}
    (hInv0 : FiveCoreRealMemInv x st0.mach.data.dmem) (hM0 : FStateMatches 0 s0 st0)
    (hRun : (fRun c x earlyFMmio 14 n s0).map (fSnapCheckTree pc1 dt1 regs1 lo1 hi1) = some true)
    (hRb : regs1.all (fun p => decide (p.1 < 32)) = true)
    (hLb : lo1.all (fun p => decide (p.1 < 4 ^ 7)) = true)
    (hHb : hi1.all (fun p => decide (p.1 < 4 ^ 6)) = true) :
    ∃ st1, Boot0StepsAvoids earlyEnv (fun p => earlyAvoidAll p = true) n st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches 0 (mkFSnapTree pc1 dt1 regs1 lo1 hi1) st1 := by
  cases hF : fRun c x earlyFMmio 14 n s0 with
  | none => rw [hF] at hRun; cases hRun
  | some s1 =>
    rw [hF] at hRun; simp only [Option.map_some, Option.some.injEq] at hRun
    obtain ⟨st1, hB, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRun_sound earlyEnv 14 n hC earlyEnv_agrees hInv0 hM0 hF
    exact ⟨st1, hB, hInv1, hNs1, hNb1, fSnapCheckTree_sound hRb hLb hHb hM1 hRun⟩

private def seg1CuRegs : FChunks (Nat × Nat) :=
  .node
  (.leaf [
      (1, 0x60002c18), (2, 0x611ff9cc), (5, 0xe0002000), (6, 0x60013df4),
      (7, 0x0000000c), (10, 0x00000001), (11, 0x611ff9b8), (12, 0x00000000)])
  (.node
    (.leaf [(13, 0x00000000), (14, 0x00000000), (15, 0x00000003), (16, 0x611ff6c4)])
    (.leaf [
        (17, 0x60014644), (25, 0x0000fc00),
        (28, 0x0000000e), (29, 0x00040000), (31, 0x611ff9b0)]))
private def seg1CuHi : FChunks (Nat × Nat) :=
  .node
  (.node
    (.leaf [(3772, 0x00000000), (3872, 0x00000000), (3874, 0x00000000), (3876, 0x00000000),
          (3878, 0x00000000)])
    (.leaf [(3880, 0x00000000), (3882, 0x00000000), (3884, 0x00000000), (3886, 0x00000000),
          (3888, 0x00000000)]))
  (.node
    (.leaf [(3890, 0x00000000), (3892, 0x00000000), (3894, 0x00000000), (3896, 0x00000000),
          (3898, 0x00000000)])
    (.leaf [(3900, 0x00000000), (3902, 0x00000000), (3904, 0x00000000), (4020, 0x00000000),
          (4027, 0x00000000), (4028, 0x00000000)]))
private def seg1CuSnap : FState :=
  { pc := 0x60002c18, dt := 1574236, regs := fFoldTreeR FR32.empty seg1CuRegs,
    sramLo := .leaf 0, sramHi := fFoldTreeT (fun t p => t.set 6 p.1 p.2) (.leaf FUnk) seg1CuHi }
private def seg1B1s0Regs : FChunks (Nat × Nat) :=
  .node
  (.node
    (.leaf [
        (1, 0x60002e56), (2, 0x611ff9cc), (5, 0x00003f7f),
        (6, 0x40040000), (7, 0x0000000c), (8, 0x00000022)])
    (.leaf [
        (9, 0x61000000), (10, 0x611ffc84), (11, 0x00000000),
        (12, 0x00000053), (13, 0x00003311), (14, 0x00000029), (15, 0x61005000)]))
  (.node
    (.leaf [
        (16, 0x40042000), (17, 0x00001f3f), (18, 0x611ffd04),
        (19, 0x40053000), (21, 0x00000000), (22, 0xe001c000)])
    (.leaf [
        (23, 0x603db000), (24, 0x0000ffff), (25, 0x0000fc00),
        (26, 0x00000f1f), (28, 0x0000000e), (29, 0x00040000), (31, 0x611ffc7c)]))
private def seg1B1s0Hi : FChunks (Nat × Nat) :=
  .node
  (.node
    (.leaf [(3772, 0x00000000), (3874, 0x00000000), (3876, 0x00000000), (3878, 0x00000000),
          (3880, 0x00000000)])
    (.leaf [(3882, 0x00000000), (3884, 0x00000000), (3886, 0x00000000), (3888, 0x00000000),
          (3890, 0x00000000)]))
  (.node
    (.leaf [(3892, 0x00000000), (3894, 0x00000000), (3896, 0x00000000), (3898, 0x00000000),
          (3900, 0x00000000)])
    (.leaf [(3902, 0x00000000), (3904, 0x00000000), (4020, 0x00000000), (4027, 0x00000000),
          (4028, 0x00000000)]))
private def seg1B1s0Lo : FChunks (Nat × Nat) :=
  .leaf [(1, 0x00000000), (2, 0x00000000), (8, 0x00000000)]
private def seg1B1s0Snap : FState :=
  mkFSnapTree 0x60003346 1628563 seg1B1s0Regs seg1B1s0Lo seg1B1s0Hi
private def seg1B1s1Regs : FChunks (Nat × Nat) :=
  .node
  (.node
    (.leaf [
        (1, 0x6000346e), (2, 0x611ff9cc), (5, 0x00003f7f),
        (6, 0x60013df4), (7, 0x0000000c), (8, 0x00000000)])
    (.leaf [
        (9, 0x611fff54), (10, 0x611ffe4c), (11, 0x7183696f),
        (12, 0x00000048), (13, 0x611ffe84), (14, 0x00000000), (15, 0x611ffec4)]))
  (.node
    (.leaf [
        (16, 0x00000000), (17, 0x00000020), (18, 0x00000004),
        (19, 0x40053000), (20, 0x00000008), (21, 0x00000000), (22, 0xe001c000)])
    (.leaf [
        (23, 0x603db000), (24, 0x0000ffff), (25, 0x0000fc00),
        (26, 0x00000f1f), (28, 0x0000000e), (29, 0x00040000), (31, 0x611fff14)]))
private def seg1B1s1Hi : FChunks (Nat × Nat) :=
  .node
  (.node
    (.node
      (.leaf [(3772, 0x00000000), (3987, 0x00000000), (3988, 0x5b7aeac9), (3989, 0x00000000),
            (3990, 0x5c924559), (3991, 0x00000000)])
      (.leaf [(3992, 0x5daba7ac), (3993, 0x00000000), (3994, 0x5ec3023e), (3995, 0x00000000),
            (3996, 0x5fd49caf), (3997, 0x00000000), (3998, 0x706a0fde)]))
    (.node
      (.leaf [(3999, 0x00000000), (4000, 0x7183696f), (4001, 0x00000000), (4002, 0x7294c4ff),
            (4003, 0x00000000), (4004, 0x73ac278e)])
      (.leaf [(4005, 0x00000000), (4006, 0x74c5811c), (4007, 0x00000000), (4008, 0x75dd1cae),
            (4009, 0x00000001), (4010, 0x76f67e39), (4011, 0x00000001)])))
  (.node
    (.node
      (.leaf [(4012, 0x780fd9cd), (4013, 0x00000001), (4014, 0x79273b5d), (4015, 0x00000001),
            (4016, 0x7a3896f0), (4017, 0x00000001)])
      (.leaf [(4018, 0x7b51f062), (4019, 0x4002e000), (4020, 0x00010020), (4027, 0x00000000),
            (4028, 0x00000000), (4029, 0x00000000), (4030, 0x00000000)]))
    (.node
      (.leaf [(4031, 0x00000000), (4032, 0x00000000), (4033, 0x00000000), (4034, 0x00000000),
            (4035, 0x00000000), (4036, 0x00000000), (4045, 0x5b7aeac9)])
      (.leaf [(4046, 0x5c924559), (4047, 0x5daba7ac), (4048, 0x5ec3023e), (4049, 0x5fd49caf),
            (4050, 0x706a0fde), (4051, 0x7183696f), (4052, 0x7294c4ff)])))
private def seg1B1s1Lo : FChunks (Nat × Nat) :=
  .leaf [(1, 0x00000000), (2, 0x00000000), (8, 0x00000000)]
private def seg1B1s1Snap : FState :=
  mkFSnapTree 0x60007560 1632163 seg1B1s1Regs seg1B1s1Lo seg1B1s1Hi
private def seg1B1s2Regs : FChunks (Nat × Nat) :=
  .node
  (.node
    (.leaf [
        (1, 0x64b38978), (2, 0x611ff70c), (5, 0x8fc096a0),
        (6, 0x1c25001c), (7, 0x1b0da7e9), (8, 0x648a4f45), (9, 0x648a4f45)])
    (.leaf [
        (10, 0x64b38978), (11, 0x071e424b), (12, 0x30ca1aa6),
        (13, 0x204e7c7e), (14, 0x648a4f45), (15, 0x204f7c7e), (16, 0x204d7c7e)]))
  (.node
    (.leaf [
        (17, 0x1d3e628e), (18, 0x1c25001c), (19, 0x1d3e628e),
        (20, 0x648a4f45), (21, 0x8fc096a0), (22, 0x1b0da7e9), (23, 0x1e57ff3f)])
    (.leaf [
        (24, 0x1d3e628e), (25, 0x1d3e628e), (26, 0x1e57ff3f), (27, 0x8fc096a0),
        (28, 0x8fc096a0), (29, 0x204c7c7e), (30, 0x1e57ff3f), (31, 0x1c25001c)]))
private def seg1B1s2Hi : FChunks (Nat × Nat) :=
  .node
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3523, 0x00000002), (3524, 0x611ff9ec), (3533, 0x64b38978), (3534, 0x64b38978),
                (3536, 0x1e57ff3f)])
          (.leaf [(3538, 0x1c25001c), (3539, 0x1b0da7e9), (3541, 0x8fc096a0), (3542, 0x204d7c7e),
                (3543, 0x64b38978), (3544, 0x1b0da7e9)]))
        (.node
          (.leaf [(3545, 0x204f7c7e), (3546, 0x64b38978), (3547, 0x8fc096a0), (3548, 0x648a4f45),
                (3549, 0x8fc096a0)])
          (.leaf [(3550, 0x648a4f45), (3551, 0x8fc096a0), (3552, 0x204e7c7e), (3553, 0x1f6f598f),
                (3554, 0x30ca1aa6), (3555, 0x31e37718)])))
      (.node
        (.node
          (.leaf [(3556, 0x7c7e204e), (3557, 0x00000003), (3562, 0x648a4f45), (3564, 0x3fbdd60d),
                (3565, 0x32f4d195)])
          (.leaf [(3566, 0x1f6f598f), (3567, 0x32f4d195), (3569, 0x204c7c7e), (3581, 0x897864b3),
                (3582, 0x96a08fc0), (3583, 0x4f45648a)]))
        (.node
          (.leaf [(3584, 0x4f45648a), (3585, 0x897864b3), (3586, 0x96a08fc0), (3587, 0x7c7e204e),
                (3588, 0x30ca1aa6), (3589, 0x1f6f598f)])
          (.leaf [(3590, 0x4f45648a), (3591, 0x897864b3), (3592, 0x32f4d195), (3593, 0x32f4d195),
                (3594, 0x31e37718), (3595, 0x31e37718)]))))
    (.node
      (.node
        (.node
          (.leaf [(3596, 0x96a08fc0), (3597, 0x96a08fc0), (3598, 0x897864b3), (3599, 0x7c7e204e),
                (3600, 0x7c7e204e)])
          (.leaf [(3602, 0x31e37718), (3603, 0x4f45648a), (3604, 0x30ca1aa6), (3686, 0x32f4d195),
                (3687, 0x31e37718), (3688, 0x30ca1aa6)]))
        (.node
          (.leaf [(3689, 0x1f6f598f), (3690, 0x603db000), (3691, 0xe001c000), (3692, 0x00000000),
                (3693, 0x1d3e628e)])
          (.leaf [(3694, 0x40053000), (3695, 0x1c25001c), (3696, 0x1e57ff3f), (3697, 0x1b0da7e9),
                (3698, 0x6000353c), (3702, 0x00000f1f)])))
      (.node
        (.node
          (.leaf [(3703, 0x0000fc00), (3707, 0x00000000), (3708, 0x00000000), (3709, 0x00000000),
                (3710, 0x00000000)])
          (.leaf [(3711, 0x00000000), (3712, 0x00000000), (3713, 0x00000000), (3714, 0x00000000),
                (3715, 0x00000000), (3716, 0x00000000)]))
        (.node
          (.leaf [(3717, 0x00000000), (3718, 0x00000000), (3719, 0x00000000), (3720, 0x00000000),
                (3721, 0x00000000), (3722, 0x00000000)])
          (.leaf [(3723, 0x00000000), (3724, 0x00000000), (3725, 0x00000000), (3726, 0x00000000),
                (3727, 0x00000000), (3728, 0x00000000)])))))
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3729, 0x00000000), (3730, 0x00000000), (3731, 0x00000000), (3732, 0x00000000),
                (3733, 0x00000000)])
          (.leaf [(3734, 0x00000000), (3735, 0x00000000), (3736, 0x00000000), (3737, 0x00000000),
                (3738, 0x00000000), (3739, 0x00000000)]))
        (.node
          (.leaf [(3740, 0x00000000), (3741, 0x00000000), (3742, 0x00000000), (3743, 0x00000000),
                (3744, 0x00000000)])
          (.leaf [(3745, 0x00000000), (3746, 0x00000000), (3747, 0x00000000), (3748, 0x00000000),
                (3749, 0x00000000), (3750, 0x00000000)])))
      (.node
        (.node
          (.leaf [(3751, 0x00000000), (3752, 0x00000000), (3753, 0x00000000), (3754, 0x00000000),
                (3755, 0x00000000)])
          (.leaf [(3756, 0x00000000), (3757, 0x00000000), (3758, 0x00000000), (3759, 0x00000000),
                (3760, 0x00000000), (3761, 0x00000000)]))
        (.node
          (.leaf [(3762, 0x00000000), (3763, 0x00000000), (3764, 0x00000000), (3765, 0x00000000),
                (3766, 0x00000000), (3767, 0x00000000)])
          (.leaf [(3768, 0x00000000), (3769, 0x00000000), (3770, 0x00000000), (3772, 0x00000000),
                (3773, 0x1b0da7e9), (3774, 0x1c25001c)]))))
    (.node
      (.node
        (.node
          (.leaf [(3775, 0x1d3e628e), (3776, 0x1e57ff3f), (3777, 0x1f6f598f), (3778, 0x30ca1aa6),
                (3779, 0x31e37718)])
          (.leaf [(3780, 0x32f4d195), (3781, 0x00000000), (3782, 0x00000000), (3783, 0x00000000),
                (3784, 0x00000000), (3987, 0x00000000)]))
        (.node
          (.leaf [(3988, 0x1b0da7e9), (3989, 0x00000000), (3990, 0x1c25001c), (3991, 0x00000000),
                (3992, 0x1d3e628e), (3993, 0x00000000)])
          (.leaf [(3994, 0x1e57ff3f), (3995, 0x00000000), (3996, 0x1f6f598f), (3997, 0x00000000),
                (3998, 0x30ca1aa6), (3999, 0x00000000)])))
      (.node
        (.node
          (.leaf [(4000, 0x31e37718), (4001, 0x00000000), (4002, 0x32f4d195), (4003, 0x00000001),
                (4004, 0x340c3205)])
          (.leaf [(4005, 0x00000001), (4006, 0x35258f71), (4007, 0x00000001), (4008, 0x363ee9e2),
                (4009, 0x00000001), (4010, 0x37564a54)]))
        (.node
          (.leaf [(4011, 0x00000001), (4012, 0x386fa43a), (4013, 0x00000001), (4014, 0x398701cb),
                (4015, 0x00000001), (4016, 0x3a98635b)])
          (.leaf [(4017, 0x00000001), (4018, 0x3bb1fce2), (4019, 0x4002e000), (4020, 0x00010020),
                (4027, 0x00000000), (4028, 0x00000000)])))))
private def seg1B1s2Lo : FChunks (Nat × Nat) :=
  .leaf [(1, 0x00000000), (2, 0x00000000), (8, 0x00000000)]
private def seg1B1s2Snap : FState :=
  mkFSnapTree 0x60008524 1634565 seg1B1s2Regs seg1B1s2Lo seg1B1s2Hi

private def seg1CacheA1 : FCache :=
  fCachePopTree earlyAvoidAll (.node
  (.node
    (.node
      (.leaf [(0x60000416, 16), (0x6000044c, 3)])
      (.leaf [(0x60002bc2, 16), (0x60002c00, 7), (0x60007f3e, 16)]))
    (.node
      (.leaf [(0x60007f6c, 16), (0x60007f98, 16), (0x60007fce, 16)])
      (.leaf [(0x60008008, 16), (0x60008048, 16), (0x60008088, 16)])))
  (.node
    (.node
      (.leaf [(0x600080c6, 16), (0x600080f8, 16), (0x6000812c, 16)])
      (.leaf [(0x60008160, 16), (0x60008196, 16), (0x600081be, 16)]))
    (.node
      (.leaf [(0x600081f6, 3), (0x60013df4, 2), (0x60013e68, 8)])
      (.leaf [(0x60013e98, 16), (0x60013ece, 2), (0x60013eee, 3)])))) (.leaf none)
private def seg1CacheA2 : FCache :=
  fCachePopTree earlyAvoidAll (.node
  (.node
    (.node
      (.leaf [(0x60002c1a, 16), (0x60002c4e, 16), (0x60002c80, 11), (0x60002ca6, 2)])
      (.node
        (.leaf [(0x60002ccc, 1), (0x60002cde, 9)])
        (.leaf [(0x60002d06, 7), (0x60002d2c, 2), (0x60002d40, 9)])))
    (.node
      (.leaf [(0x60002d68, 7), (0x60002d8c, 2), (0x60002db0, 2), (0x60002dd6, 2)])
      (.node
        (.leaf [(0x60002e4c, 5), (0x60002e80, 1)])
        (.leaf [(0x60002ea2, 1), (0x60002f18, 16), (0x60002f52, 16)]))))
  (.node
    (.node
      (.leaf [(0x60002f8c, 7), (0x60002faa, 5), (0x60003004, 16), (0x6000303e, 16)])
      (.node
        (.leaf [(0x60003076, 16), (0x600030ac, 10)])
        (.leaf [(0x600030e8, 10), (0x60003124, 11), (0x60003162, 1)])))
    (.node
      (.node
        (.leaf [(0x6000317c, 6), (0x600031a8, 4)])
        (.leaf [(0x6000755a, 16), (0x60007582, 16), (0x600075b4, 8)]))
      (.node
        (.leaf [(0x60013df4, 2), (0x60013e68, 8)])
        (.leaf [(0x60013e98, 16), (0x60013ece, 2), (0x60013eee, 3)]))))) (.leaf none)
private def seg1CacheCu1 : FCache :=
  fCachePopRange (earlyAvoidExcept 0x6000_2c18#32) 0x6000_2c18 1 (.leaf none)
private def seg1CacheClk1 : FCache :=
  fCachePopRange (earlyAvoidExcept 0x6000_3344#32) 0x6000_3344 1 (.leaf none)
private def seg1CacheB1_0 : FCache :=
  fCachePopTree earlyAvoidAll (.node
  (.node
    (.node
      (.leaf [(0x60003346, 16), (0x6000337c, 16), (0x600033ac, 16)])
      (.leaf [(0x600033e8, 16), (0x6000341e, 16), (0x60003454, 16), (0x60003484, 1)]))
    (.node
      (.leaf [(0x6000755a, 16), (0x60007582, 16), (0x600075b4, 8)])
      (.leaf [(0x600075f0, 16), (0x60007614, 3), (0x60007624, 16), (0x60007690, 16)])))
  (.node
    (.node
      (.leaf [(0x600076c8, 7), (0x600076fa, 14), (0x6000772c, 16)])
      (.leaf [(0x6000775c, 3), (0x600077e6, 3), (0x600077fa, 10), (0x6000788c, 11)]))
    (.node
      (.leaf [(0x60013df4, 8), (0x60013e20, 14), (0x60013e5a, 1)])
      (.leaf [(0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2), (0x60013eee, 3)])))) (.leaf none)
private def seg1CacheB1_1 : FCache :=
  fCachePopTree earlyAvoidAll (.node
  (.node
    (.node
      (.leaf [(0x60003460, 16), (0x60003494, 16), (0x600034c6, 16)])
      (.leaf [(0x60003500, 16), (0x6000755a, 16), (0x60007582, 16), (0x600075b4, 8)]))
    (.node
      (.leaf [(0x60008200, 16), (0x6000823e, 16), (0x6000827c, 16), (0x600082b2, 16)])
      (.leaf [(0x600082d8, 16), (0x6000830a, 16), (0x6000832c, 16), (0x60008354, 16)])))
  (.node
    (.node
      (.leaf [(0x60008386, 16), (0x600083ae, 16), (0x600083e0, 16)])
      (.leaf [(0x6000840c, 16), (0x60008436, 16), (0x60008462, 16), (0x60008490, 16)]))
    (.node
      (.leaf [(0x600084c2, 16), (0x600084ea, 16), (0x60008514, 6), (0x60013df4, 8)])
      (.leaf [(0x60013e20, 14), (0x60013e5a, 1), (0x60013e68, 4), (0x60013ed4, 12)])))) (.leaf none)
private def seg1CacheB1_2 : FCache :=
  fCachePopTree earlyAvoidAll (.node
  (.node
    (.leaf [(0x60008524, 16), (0x60008558, 16), (0x6000858c, 16)])
    (.leaf [(0x600085c2, 16), (0x600085ee, 16), (0x6000861a, 16), (0x60008642, 16)]))
  (.node
    (.leaf [(0x6000866e, 16), (0x60008696, 16), (0x600086c4, 16), (0x600086f2, 16)])
    (.leaf [(0x6000871c, 16), (0x60008748, 16), (0x60008770, 16), (0x6000879c, 7)]))) (.leaf none)

private theorem seg1CacheA1_valid : FCacheValid earlyAvoidAll seg1CacheA1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private theorem seg1CacheA2_valid : FCacheValid earlyAvoidAll seg1CacheA2 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private theorem seg1CacheCu1_valid : FCacheValid (earlyAvoidExcept 0x6000_2c18#32) seg1CacheCu1 :=
  fCachePopRange_valid _ _ _ _ (fCacheEmpty_valid _)
private theorem seg1CacheClk1_valid : FCacheValid (earlyAvoidExcept 0x6000_3344#32) seg1CacheClk1 :=
  fCachePopRange_valid _ _ _ _ (fCacheEmpty_valid _)
private theorem seg1CacheB1_0_valid : FCacheValid earlyAvoidAll seg1CacheB1_0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private theorem seg1CacheB1_1_valid : FCacheValid earlyAvoidAll seg1CacheB1_1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private theorem seg1CacheB1_2_valid : FCacheValid earlyAvoidAll seg1CacheB1_2 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def seg1RunA1 (x : BitVec 32) : Option FState := do
  let s1 ← fRun seg1CacheA1 x earlyFMmio 10 32 earlyInitAfterSramZeroF
  if !(s1.pc == 0x6000_0450) then none
  let sCu ← fRun seg1CacheA1 x earlyFMmio 12 1333 { s1 with pc := 0x6000_0454, dt := s1.dt + 1 }
  if !(es1IsLeaf0 sCu.sramLo &&
       fSnapCheckTree 0x6000_2c18 1574236 seg1CuRegs (.leaf []) seg1CuHi sCu) then none
  some sCu

private theorem seg1RunA1_isSome (x : BitVec 32) : (seg1RunA1 x).isSome = true := rfl

private def seg1RunA2 (x : BitVec 32) : Option FState := do
  let sCu1 ← fRun seg1CacheCu1 x earlyFMmio 2 1 seg1CuSnap
  let sD1 ← fRun seg1CacheA2 x earlyFMmio 10 745 sCu1
  if !(sD1.pc == 0x6000_2ca0 && sD1.regs.get 10 == 1990) then none
  let sD1e : FState :=
    { sD1 with pc := 0x6000_2ca6, dt := sD1.dt + 3 * 1990, regs := sD1.regs.set 10 0 }
  let sD2 ← fRun seg1CacheA2 x earlyFMmio 10 157 sD1e
  if !(sD2.pc == 0x6000_2e5a && sD2.regs.get 10 == 2423) then none
  let sD2e : FState :=
    { sD2 with pc := 0x6000_2e80, dt := sD2.dt + 3 * 2423, regs := sD2.regs.set 10 0 }
  let sB1 ← fRun seg1CacheA2 x earlyFMmio 10 2 sD2e
  if !(sB1.pc == 0x6000_2f18 && sB1.regs.get 26 == 0x0f1f) then none
  let sC0 ← fRun seg1CacheA2 x earlyFMmio 10 38 sB1
  if !(sC0.pc == 0x6000_2fa0 && sC0.regs.get 14 == 0x6100_0000 &&
       sC0.regs.get 15 == 0x6100_5000 && es1IsLeaf0 sC0.sramLo) then none
  let sC0e : FState :=
    { sC0 with pc := 0x6000_2faa, dt := sC0.dt + 3 * 5120,
                regs := sC0.regs.set 14 0x6100_5000, sramLo := .leaf 0 }
  let sD3 ← fRun seg1CacheA2 x earlyFMmio 10 176 sC0e
  if !(sD3.pc == 0x6000_30d2 && sD3.regs.get 10 == 4096) then none
  let sD3e : FState :=
    { sD3 with pc := 0x6000_30e8, dt := sD3.dt + 3 * 4096, regs := sD3.regs.set 10 0 }
  let sD4 ← fRun seg1CacheA2 x earlyFMmio 10 21 sD3e
  if !(sD4.pc == 0x6000_314c && sD4.regs.get 10 == 4096) then none
  let sD4e : FState :=
    { sD4 with pc := 0x6000_3162, dt := sD4.dt + 3 * 4096, regs := sD4.regs.set 10 0 }
  let sClk ← fRun seg1CacheA2 x earlyFMmio 10 11 sD4e
  if !fSnapCheckTree 0x6000_3344 1628562 earlyClkRegs earlyClkLo earlyClkHi sClk then none
  some sClk

private theorem seg1RunA2_isSome (x : BitVec 32) : (seg1RunA2 x).isSome = true := rfl

private theorem seg1RunClk1_ok (x : BitVec 32) :
    (fRun seg1CacheClk1 x earlyFMmio 2 1 earlyClkSnap).map
      (fSnapCheckTree 0x60003346 1628563 seg1B1s0Regs seg1B1s0Lo seg1B1s0Hi) = some true := rfl

private theorem seg1RunB1_0_ok (x : BitVec 32) :
    (fRun seg1CacheB1_0 x earlyFMmio 14 3600 seg1B1s0Snap).map
      (fSnapCheckTree 0x60007560 1632163 seg1B1s1Regs seg1B1s1Lo seg1B1s1Hi) = some true := rfl

private theorem seg1RunB1_1_ok (x : BitVec 32) :
    (fRun seg1CacheB1_1 x earlyFMmio 14 2402 seg1B1s1Snap).map
      (fSnapCheckTree 0x60008524 1634565 seg1B1s2Regs seg1B1s2Lo seg1B1s2Hi) = some true := rfl

private theorem seg1RunB1_2_ok (x : BitVec 32) :
    (fRun seg1CacheB1_2 x earlyFMmio 14 231 seg1B1s2Snap).map
      (fSnapCheckTree 0x600087ae 1634796 earlyMidB2Regs earlyMidB2Lo earlyMidB2Hi) = some true :=
        rfl

private theorem fiveCoreRealBootDmem_sram_zero (x : BitVec 32) :
    ∀ a : BitVec 32, SRAM_BASE.toNat ≤ a.toNat → a.toNat < SRAM_TOP.toNat →
      (fiveCoreRealBootDmem x).get? a = some 0 := by
  intro a hLo hHi
  have hS0 : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hS1 : SRAM_TOP.toNat = 0x6120_0000 := by decide
  have hB1 : BOOT1_START.toNat = 0x6002_0000 := by decide
  have hSd : FIVE_CORE_SEED_ADDR.toNat = 0x6002_0500 := by decide
  have hOw : ONEWAY_START.toNat = 0x603d_a000 := by decide
  have h58 : (owcAddr OWC_BOOT0_ARB).toNat = 0x603d_a740 := by decide
  have h59 : (owcAddr OWC_BOOT1_ARB).toNat = 0x603d_a760 := by decide
  have h85 : (owcAddr OWC_DEVELOPER_MODE).toNat = 0x603d_aaa0 := by decide
  have hSz1 : vexStage1Bytes.size = 1056 := vexStage1_partition_and_rodata_exact.2.2.2.1
  unfold fiveCoreRealBootDmem fiveCoreConcreteDmem fiveCoreBoot0BaseDmem
  rw [LeanQbe.T.mem_storeInt_def, storeBytes_get?_outside (by rw [Int.toBytes_length]; decide)
    (fun j hj heq => by
      rw [Int.toBytes_length] at hj; have hN := congrArg BitVec.toNat heq
      rw [bv32_add_ofNat_toNat (by omega)] at hN; omega)]
  rw [LeanQbe.T.mem_storeInt_def, storeBytes_get?_outside (by rw [Int.toBytes_length]; decide)
    (fun j hj heq => by
      rw [Int.toBytes_length] at hj; have hN := congrArg BitVec.toNat heq
      rw [bv32_add_ofNat_toNat (by omega)] at hN; omega)]
  rw [LeanQbe.T.mem_storeInt_def, storeBytes_get?_outside (by rw [Int.toBytes_length]; decide)
    (fun j hj heq => by
      rw [Int.toBytes_length] at hj; have hN := congrArg BitVec.toNat heq
      rw [bv32_add_ofNat_toNat (by omega)] at hN; omega)]
  rw [LeanQbe.T.mem_storeInt_def, storeBytes_get?_outside (by rw [Int.toBytes_length]; decide)
    (fun j hj heq => by
      rw [Int.toBytes_length] at hj; have hN := congrArg BitVec.toNat heq
      rw [bv32_add_ofNat_toNat (by omega)] at hN; omega)]
  rw [storeBytes_get?_outside (by rw [List.length_replicate]; decide) (fun j hj heq => by
    rw [List.length_replicate] at hj; have hN := congrArg BitVec.toNat heq
    rw [bv32_add_ofNat_toNat (by omega)] at hN; omega)]
  rw [storeBytes_get?_outside (by rw [List.length_ofFn, hSz1]; decide) (fun j hj heq => by
    rw [List.length_ofFn, hSz1] at hj; have hN := congrArg BitVec.toNat heq
    rw [bv32_add_ofNat_toNat (by omega)] at hN; omega)]
  have hEqA : a = SRAM_BASE + BitVec.ofNat 32 (a.toNat - SRAM_BASE.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv32_add_ofNat_toNat (by omega), Nat.add_sub_of_le hLo]
  rw [hEqA, storeBytes_get?_inside (by rw [List.length_replicate]; omega)
    (by rw [List.length_replicate]; omega), List.getElem_replicate]

private theorem seg1_rx6_rfl (x : BitVec 32) :
    (rxRunDirectFrame x (fun _ _ _ => none) earlyAvoidAll 0x6100_0000 0x6100_0000 0x6100_0000
        0x6100_0000 [] 6 ⟨0x6000_0000#32, 0, RxRegs.empty, .leaf none, .leaf none⟩
        ⟨0, 0, false, false⟩).map (fun p =>
      (p.1.pc == 0x6000_040c#32) && (p.1.regs.get .t0 == some 0x6100_0000#32) &&
      (p.1.regs.get .t2 == some 0x6120_0000#32) && (p.1.regs.get .a0 == some 0x6120_0000#32) &&
      (p.2.digCnt == 0)) = some true := rfl

private theorem seg1_to_sZ (x : BitVec 32) :
    ∃ stZ : MmioState 32,
      Boot0StepsAvoids earlyEnv (fun p => earlyAvoidAll p = true) 1572870
        (fiveCoreRealBootEntryState x) stZ ∧
      FiveCoreRealMemInv x stZ.mach.data.dmem ∧
      NonSramEq (fiveCoreRealBootEntryState x).mach.data.dmem stZ.mach.data.dmem ∧
      Boot0NoBioMmio (fiveCoreRealBootEntryState x) stZ ∧
      FStateMatches 0 earlyInitAfterSramZeroF stZ := by
  let st0 := fiveCoreRealBootEntryState x
  have hInv0 : FiveCoreRealMemInv x st0.mach.data.dmem := (fiveCoreRealBootDmem_inv x).1
  have hR6Dec := seg1_rx6_rfl x
  cases hR6 : rxRunDirectFrame x (fun _ _ _ => none) earlyAvoidAll 0x6100_0000 0x6100_0000
      0x6100_0000 0x6100_0000 [] 6
      ⟨0x6000_0000#32, 0, RxRegs.empty, .leaf none, .leaf none⟩ ⟨0, 0, false, false⟩ with
  | none => rw [hR6] at hR6Dec; cases hR6Dec
  | some p6 =>
    rcases p6 with ⟨s6, acc6⟩
    rw [hR6] at hR6Dec
    simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at hR6Dec
    rcases hR6Dec with ⟨⟨⟨⟨h6Pc, h6T0⟩, h6T2⟩, h6A0⟩, h6Dig0⟩
    let envD := withDigestFrom 0 earlyEnv []
    have hM0 : RxStateMatches 0 ⟨0x6000_0000#32, 0, RxRegs.empty, .leaf none, .leaf none⟩ st0 :=
      ⟨rfl, rfl, rxRegs_empty_agrees _,
       (fun _ _ _ h => by rw [vc_tree4_get_leaf] at h; cases h),
       (fun _ _ _ h => by rw [vc_tree4_get_leaf] at h; cases h)⟩
    obtain ⟨st6, pfx6, hB6D, hInv6, hNs6, hNb6, _, hM6, hMem6, _, hLog6, _, hDig6, _, _, _⟩ :=
      rxRunDirectFrame_sound envD (by decide) (by decide) 6 (fun _ _ _ _ h => by cases h)
        (withDigestFrom_envDigestFrom 0 earlyEnv []) hInv0 hM0 hR6
    have hB6 : Boot0StepsAvoids earlyEnv (fun p => earlyAvoidAll p = true) 6 st0 st6 :=
      cw_boot0StepsAvoids_of_withDigestFrom_zero hB6D hLog6 (by dsimp only at hDig6; omega)
    have hZ6 : ∀ a : BitVec 32, SRAM_BASE.toNat ≤ a.toNat → a.toNat < SRAM_TOP.toNat →
        st6.mach.data.dmem.get? a = some 0 := fun a h1 h2 => by
      rw [hMem6 a (by omega)]; exact fiveCoreRealBootDmem_sram_zero x a h1 h2
    obtain ⟨stZ, hBZ, hPcZ, hInvZ, hNsZ, hNbZ, _, hTkZ, hA0Z, hT0Z, hT2Z, hZZ⟩ :=
      rx_sram_zero_loop_sound earlyEnv (avoidP := fun p => earlyAvoidAll p = true)
        (by decide) (by decide) (by decide) 0x80000 st6 (Nat.le_refl _) (by decide)
        (h6Pc ▸ hM6.1) hInv6 hZ6 (hM6.2.2.1 .t0 _ h6T0) (hM6.2.2.1 .t2 _ h6T2)
          (hM6.2.2.1 .a0 _ h6A0)
    have hTk6 : st6.tick = 6 := by
      simpa [st0, fiveCoreRealBootEntryState] using boot0Steps_tick_eq hB6.1
    have hLo0 := rxSram_zero_agrees (d := 7) (base := RX_SRAM_LO_BASE) ⟨by decide, by decide⟩ hZZ
    have hHi0 := rxSram_zero_agrees (d := 6) (base := RX_SRAM_HI_BASE) ⟨by decide, by decide⟩ hZZ
    refine ⟨stZ, early_cast_av (by decide) (early_trans_av hB6 hBZ), hInvZ,
      nonSramEq_trans hNs6 hNsZ, boot0NoBioMmio_trans_steps hB6.1 hBZ.1 hNb6 hNbZ,
      by decide, hPcZ, by dsimp only [earlyInitAfterSramZeroF]; omega, ?_, ?_, ?_⟩
    · intro r hlt
      cases r <;> (try exact absurd hlt (by decide))
      · exact regFile_get_x0 _
      · exact hT0Z
      · exact hT2Z
      · exact hA0Z
    · intro i hi _; exact hLo0 i 0#32 hi (by rw [vc_tree4_get_leaf])
    · intro i hi _; exact hHi0 i 0#32 hi (by rw [vc_tree4_get_leaf])


private theorem seg1_peel_A1 (x : BitVec 32) {stZ : MmioState 32}
    (hInvZ : FiveCoreRealMemInv x stZ.mach.data.dmem)
    (hMZ : FStateMatches 0 earlyInitAfterSramZeroF stZ) :
    ∃ stCu : MmioState 32,
      Boot0StepsAvoids earlyEnv (fun p => earlyAvoidAll p = true) 1366 stZ stCu ∧
      stCu.mach.pc = pc64 0x6000_2c18#32 ∧ FiveCoreRealMemInv x stCu.mach.data.dmem ∧
      NonSramEq stZ.mach.data.dmem stCu.mach.data.dmem ∧ Boot0NoBioMmio stZ stCu ∧
      FStateMatches 0 seg1CuSnap stCu := by
  have hSome := seg1RunA1_isSome x
  unfold seg1RunA1 at hSome; dsimp only [Bind.bind, Option.bind] at hSome
  cases h1 : fRun seg1CacheA1 x earlyFMmio 10 32 earlyInitAfterSramZeroF with
  | none => rw [h1] at hSome; cases hSome
  | some s1 =>
    rw [h1] at hSome; dsimp only at hSome
    by_cases c1 : (s1.pc == 0x6000_0450) = true
    · simp only [c1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hSome
      have h1Pc : s1.pc = 0x6000_0450 := beq_iff_eq.mp c1
      obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
        fRun_sound earlyEnv 10 32 seg1CacheA1_valid earlyEnv_agrees hInvZ hMZ h1
      have hdCsr0 : boot0FetchDecode (BitVec.ofNat 32 s1.pc) = some (4,
        ⟨.CSRRW .x0 .t0 0x305#12⟩) := by
        rw [h1Pc]; exact boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
      obtain ⟨st2, hB2, hInv2, hNs2, hNb2, _, hM2⟩ :=
        f_csrrw_mtvec earlyEnv (avoidP := fun p => earlyAvoidAll p = true)
          (by rw [h1Pc]; decide) hdCsr0 (by rw [h1Pc]; decide) hInv1 hM1
      rw [h1Pc] at hM2
      cases hCu : fRun seg1CacheA1 x earlyFMmio 12 1333
        { s1 with
          pc := 0x6000_0454,
          dt := s1.dt + 1 } with
      | none => rw [hCu] at hSome; cases hSome
      | some sCu =>
        rw [hCu] at hSome; dsimp only at hSome
        by_cases cCu : (es1IsLeaf0 sCu.sramLo &&
            fSnapCheckTree 0x6000_2c18 1574236 seg1CuRegs (.leaf []) seg1CuHi sCu) = true
        · simp only [Bool.and_eq_true] at cCu
          obtain ⟨stCu, hBCu, hInvCu, hNsCu, hNbCu, _, hMCu⟩ :=
            fRun_sound earlyEnv 12 1333 seg1CacheA1_valid earlyEnv_agrees hInv2 hM2 hCu
          have hSnap := fSnapCheckTree_sound (by decide) (by decide) (by decide) hMCu cCu.2
          have hLo0 : FSramAgrees 7 RX_SRAM_LO_BASE (.leaf 0) stCu.mach.data.dmem :=
            es1IsLeaf0_eq cCu.1 ▸ hMCu.2.2.2.2.1
          have hCuM : FStateMatches 0 seg1CuSnap stCu :=
            ⟨hSnap.1, hSnap.2.1, hSnap.2.2.1, hSnap.2.2.2.1, hLo0, hSnap.2.2.2.2.2⟩
          exact ⟨stCu,
            early_cast_av (m := 1366) (by decide) (early_trans_av (early_trans_av hB1 hB2) hBCu),
            hCuM.2.1, hInvCu, nonSramEq_trans hNs1 (nonSramEq_trans hNs2 hNsCu),
            boot0NoBioMmio_trans_steps hB1.1 (boot0Steps_trans hB2.1 hBCu.1) hNb1
              (boot0NoBioMmio_trans_steps hB2.1 hBCu.1 hNb2 hNbCu), hCuM⟩
        · rw [es_false cCu] at hSome; simp at hSome
    · rw [es_false c1] at hSome; simp at hSome

private theorem seg1_peel_A2 (x : BitVec 32) {stCu : MmioState 32}
    (hInvCu : FiveCoreRealMemInv x stCu.mach.data.dmem)
    (hMCu : FStateMatches 0 seg1CuSnap stCu) :
    ∃ (stB1 stClk : MmioState 32),
      Boot0Steps earlyEnv 14144 stCu stB1 ∧
      (∀ j, 0 < j → j < 14144 → ∀ sj,
        Boot0Steps earlyEnv j stCu sj → earlyAvoidAll (pc32 sj) = true) ∧
      Boot0StepsAvoids earlyEnv (fun p => earlyAvoidAll p = true) 40182 stB1 stClk ∧
      stB1.mach.pc = pc64 0x6000_2f18#32 ∧ stB1.mach.data.regs.get .s10 = 0x0f1f#32 ∧
      FiveCoreRealMemInv x stB1.mach.data.dmem ∧
      stClk.mach.pc = pc64 0x6000_3344#32 ∧ FiveCoreRealMemInv x stClk.mach.data.dmem ∧
      NonSramEq stCu.mach.data.dmem stClk.mach.data.dmem ∧
      Boot0NoBioMmio stCu stClk ∧ FStateMatches 0 earlyClkSnap stClk := by
  have hSome := seg1RunA2_isSome x
  unfold seg1RunA2 at hSome; dsimp only [Bind.bind, Option.bind] at hSome
  cases hCu1 : fRun seg1CacheCu1 x earlyFMmio 2 1 seg1CuSnap with
  | none => rw [hCu1] at hSome; cases hSome
  | some sCu1 =>
    rw [hCu1] at hSome; dsimp only at hSome
    obtain ⟨stCu1, hBCu1, hInvCu1, hNsCu1, hNbCu1, _, hMCu1⟩ :=
      fRun_sound earlyEnv 2 1 seg1CacheCu1_valid earlyEnv_agrees hInvCu hMCu hCu1
    cases hD1 : fRun seg1CacheA2 x earlyFMmio 10 745 sCu1 with
    | none => rw [hD1] at hSome; cases hSome
    | some sD1 =>
      rw [hD1] at hSome; dsimp only at hSome
      by_cases cD1 : (sD1.pc == 0x6000_2ca0 && sD1.regs.get 10 == 1990) = true
      · simp only [cD1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hSome
        simp only [Bool.and_eq_true, beq_iff_eq] at cD1
        obtain ⟨stD1, hBD1, hInvD1, hNsD1, hNbD1, _, hMD1⟩ :=
          fRun_sound earlyEnv 10 745 seg1CacheA2_valid earlyEnv_agrees hInvCu1 hMCu1 hD1
        obtain ⟨stD1e, hBD1e, hInvD1e, hNsD1e, hNbD1e, _, hMD1e⟩ :=
          f_delay3_jFirst_loop earlyEnv (avoidP := fun p => earlyAvoidAll p = true)
            0x6000_2ca0 0x6000_2ca2 0x6000_2ca4 0x6000_2ca6 2 2 2
            (.ADDI .x0 .x0 (.int64 0)) .a0 (-4) 1990 (by decide)
            (by decide) (by decide) (by decide) (Or.inr ⟨rfl, by decide⟩)
            (by decide) (by decide) (by decide) (by decide)
            (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
            (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
            (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
            (by decide) (by decide) (by decide) hInvD1 hMD1 cD1.1 cD1.2
        cases hD2 : fRun seg1CacheA2 x earlyFMmio 10 157 _ with
        | none => rw [hD2] at hSome; cases hSome
        | some sD2 =>
          rw [hD2] at hSome; dsimp only at hSome
          by_cases cD2 : (sD2.pc == 0x6000_2e5a && sD2.regs.get 10 == 2423) = true
          · simp only [cD2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hSome
            simp only [Bool.and_eq_true, beq_iff_eq] at cD2
            obtain ⟨stD2, hBD2, hInvD2, hNsD2, hNbD2, _, hMD2⟩ :=
              fRun_sound earlyEnv 10 157 seg1CacheA2_valid earlyEnv_agrees hInvD1e hMD1e hD2
            obtain ⟨stD2e, hBD2e, hInvD2e, hNsD2e, hNbD2e, _, hMD2e⟩ :=
              f_delay3_jFirst_loop earlyEnv (avoidP := fun p => earlyAvoidAll p = true)
                0x6000_2e5a 0x6000_2e7c 0x6000_2e7e 0x6000_2e80 2 2 2
                (.JAL .x0 (.int64 34)) .a0 (-36) 2423 (by decide)
                (by decide) (by decide) (by decide) (Or.inl ⟨34, rfl, by decide, by decide⟩)
                (by decide) (by decide) (by decide) (by decide)
                (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
                (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
                (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
                (by decide) (by decide) (by decide) hInvD2 hMD2 cD2.1 cD2.2
            cases hB1x : fRun seg1CacheA2 x earlyFMmio 10 2 _ with
            | none => rw [hB1x] at hSome; cases hSome
            | some sB1 =>
              rw [hB1x] at hSome; dsimp only at hSome
              by_cases cB1 : (sB1.pc == 0x6000_2f18 && sB1.regs.get 26 == 0x0f1f) = true
              · simp only [cB1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hSome
                simp only [Bool.and_eq_true, beq_iff_eq] at cB1
                obtain ⟨stB1, hBB1, hInvB1, hNsB1, hNbB1, _, hMB1⟩ :=
                  fRun_sound earlyEnv 10 2 seg1CacheA2_valid earlyEnv_agrees hInvD2e hMD2e hB1x
                cases hC0 : fRun seg1CacheA2 x earlyFMmio 10 38 sB1 with
                | none => rw [hC0] at hSome; cases hSome
                | some sC0 =>
                  rw [hC0] at hSome; dsimp only at hSome
                  by_cases cC0 : (sC0.pc == 0x6000_2fa0 && sC0.regs.get 14 == 0x6100_0000 &&
                      sC0.regs.get 15 == 0x6100_5000 && es1IsLeaf0 sC0.sramLo) = true
                  · simp only [cC0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hSome
                    simp only [Bool.and_eq_true, beq_iff_eq] at cC0
                    obtain ⟨stC0, hBC0, hInvC0, hNsC0, hNbC0, _, hMC0⟩ :=
                      fRun_sound earlyEnv 10 38 seg1CacheA2_valid earlyEnv_agrees hInvB1 hMB1 hC0
                    obtain ⟨stC0e, hBC0e, hInvC0e, hNsC0e, hNbC0e, _, hMC0e⟩ :=
                      f_clk_2fa0_zero_lo earlyEnv (avoidP := fun p => earlyAvoidAll p = true)
                        (by decide) (by decide) (by decide) hInvC0 hMC0
                        (es1IsLeaf0_eq cC0.2) cC0.1.1.1 cC0.1.1.2 cC0.1.2
                    cases hD3 : fRun seg1CacheA2 x earlyFMmio 10 176 _ with
                    | none => rw [hD3] at hSome; cases hSome
                    | some sD3 =>
                      rw [hD3] at hSome; dsimp only at hSome
                      by_cases cD3 : (sD3.pc == 0x6000_30d2 && sD3.regs.get 10 == 4096) = true
                      · simp only [cD3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hSome
                        simp only [Bool.and_eq_true, beq_iff_eq] at cD3
                        obtain ⟨stD3, hBD3, hInvD3, hNsD3, hNbD3, _, hMD3⟩ :=
                          fRun_sound earlyEnv 10 176 seg1CacheA2_valid earlyEnv_agrees hInvC0e hMC0e
                            hD3
                        obtain ⟨stD3e, hBD3e, hInvD3e, hNsD3e, hNbD3e, _, hMD3e⟩ :=
                          f_delay3_decFirst_loop earlyEnv (avoidP := fun p => earlyAvoidAll p =
                            true)
                            0x6000_30d2 0x6000_30d4 0x6000_30e6 0x6000_30e8
                            18 (-20) .a0 4096 (by decide) (by decide) (by decide) (by decide)
                            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                            (boot0FetchDecode_of_fast (by decide) (by decide) (by decide)
                              (by decide))
                            (boot0FetchDecode_of_fast (by decide) (by decide) (by decide)
                              (by decide))
                            (boot0FetchDecode_of_fast (by decide) (by decide) (by decide)
                              (by decide))
                            (by decide) (by decide) (by decide) hInvD3 hMD3 cD3.1 cD3.2
                        cases hD4 : fRun seg1CacheA2 x earlyFMmio 10 21 _ with
                        | none => rw [hD4] at hSome; cases hSome
                        | some sD4 =>
                          rw [hD4] at hSome; dsimp only at hSome
                          by_cases cD4 : (sD4.pc == 0x6000_314c && sD4.regs.get 10 == 4096) = true
                          · simp only [cD4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hSome
                            simp only [Bool.and_eq_true, beq_iff_eq] at cD4
                            obtain ⟨stD4, hBD4, hInvD4, hNsD4, hNbD4, _, hMD4⟩ :=
                              fRun_sound earlyEnv 10 21 seg1CacheA2_valid earlyEnv_agrees hInvD3e
                                hMD3e hD4
                            obtain ⟨stD4e, hBD4e, hInvD4e, hNsD4e, hNbD4e, _, hMD4e⟩ :=
                              f_delay3_decFirst_loop earlyEnv (avoidP := fun p => earlyAvoidAll p =
                                true)
                                0x6000_314c 0x6000_314e 0x6000_3160 0x6000_3162
                                18 (-20) .a0 4096 (by decide) (by decide) (by decide) (by decide)
                                (by decide) (by decide) (by decide) (by decide) (by decide)
                                  (by decide)
                                (boot0FetchDecode_of_fast (by decide) (by decide) (by decide)
                                  (by decide))
                                (boot0FetchDecode_of_fast (by decide) (by decide) (by decide)
                                  (by decide))
                                (boot0FetchDecode_of_fast (by decide) (by decide) (by decide)
                                  (by decide))
                                (by decide) (by decide) (by decide) hInvD4 hMD4 cD4.1 cD4.2
                            cases hClk : fRun seg1CacheA2 x earlyFMmio 10 11 _ with
                            | none => rw [hClk] at hSome; cases hSome
                            | some sClk =>
                              rw [hClk] at hSome; dsimp only at hSome
                              by_cases cClk : fSnapCheckTree 0x6000_3344 1628562 earlyClkRegs
                                earlyClkLo earlyClkHi sClk = true
                              · obtain ⟨stClk, hBClk, hInvClk, hNsClk, hNbClk, _, hMClk⟩ :=
                                  fRun_sound earlyEnv 10 11 seg1CacheA2_valid earlyEnv_agrees
                                    hInvD4e hMD4e hClk
                                have hSnapClk :=
                                  fSnapCheckTree_sound (by decide) (by decide)
                                  (by decide) hMClk cClk
                                have hCu1ToB1 := early_cast_av (m := 14143) (by decide)
                                  (early_trans_av
                                    (early_trans_av
                                    (early_trans_av (early_trans_av hBD1 hBD1e) hBD2) hBD2e) hBB1)
                                obtain ⟨hCuToB1, hCuToB1Av⟩ := early_step1_plus_av hBCu1.1 hCu1ToB1
                                have hB1ToClk := early_cast_av (m := 40182) (by decide)
                                  (early_trans_av
                                    (early_trans_av
                                    (early_trans_av
                                    (early_trans_av
                                    (early_trans_av (early_trans_av hBC0 hBC0e) hBD3) hBD3e) hBD4)
                                    hBD4e) hBClk)
                                have hNs1 : NonSramEq stCu.mach.data.dmem stB1.mach.data.dmem :=
                                  nonSramEq_trans hNsCu1
                                    (nonSramEq_trans hNsD1 (nonSramEq_trans hNsD1e
                                    (nonSramEq_trans hNsD2 (nonSramEq_trans hNsD2e hNsB1))))
                                have hNs2 : NonSramEq stB1.mach.data.dmem stClk.mach.data.dmem :=
                                  nonSramEq_trans hNsC0
                                    (nonSramEq_trans hNsC0e (nonSramEq_trans hNsD3
                                    (nonSramEq_trans hNsD3e
                                      (nonSramEq_trans hNsD4 (nonSramEq_trans hNsD4e hNsClk)))))
                                have hNbA : Boot0NoBioMmio stCu stB1 :=
                                  boot0NoBioMmio_trans_steps hBCu1.1 hCu1ToB1.1 hNbCu1
                                    (boot0NoBioMmio_trans_steps hBD1.1
                                      (boot0Steps_trans hBD1e.1
                                      (boot0Steps_trans hBD2.1 (boot0Steps_trans hBD2e.1 hBB1.1)))
                                      hNbD1
                                    (boot0NoBioMmio_trans_steps hBD1e.1
                                      (boot0Steps_trans hBD2.1 (boot0Steps_trans hBD2e.1 hBB1.1))
                                      hNbD1e
                                    (boot0NoBioMmio_trans_steps hBD2.1
                                      (boot0Steps_trans hBD2e.1 hBB1.1) hNbD2
                                    (boot0NoBioMmio_trans_steps hBD2e.1 hBB1.1 hNbD2e hNbB1))))
                                have hNbB : Boot0NoBioMmio stB1 stClk :=
                                  boot0NoBioMmio_trans_steps hBC0.1
                                    (boot0Steps_trans hBC0e.1
                                    (boot0Steps_trans hBD3.1
                                    (boot0Steps_trans hBD3e.1
                                    (boot0Steps_trans hBD4.1 (boot0Steps_trans hBD4e.1 hBClk.1)))))
                                    hNbC0
                                    (boot0NoBioMmio_trans_steps hBC0e.1
                                      (boot0Steps_trans hBD3.1
                                      (boot0Steps_trans hBD3e.1
                                      (boot0Steps_trans hBD4.1 (boot0Steps_trans hBD4e.1 hBClk.1))))
                                      hNbC0e
                                    (boot0NoBioMmio_trans_steps hBD3.1
                                      (boot0Steps_trans hBD3e.1
                                      (boot0Steps_trans hBD4.1 (boot0Steps_trans hBD4e.1 hBClk.1)))
                                      hNbD3
                                    (boot0NoBioMmio_trans_steps hBD3e.1
                                      (boot0Steps_trans hBD4.1 (boot0Steps_trans hBD4e.1 hBClk.1))
                                      hNbD3e
                                    (boot0NoBioMmio_trans_steps hBD4.1
                                      (boot0Steps_trans hBD4e.1 hBClk.1) hNbD4
                                    (boot0NoBioMmio_trans_steps hBD4e.1 hBClk.1 hNbD4e hNbClk)))))
                                exact ⟨stB1, stClk, hCuToB1, hCuToB1Av, hB1ToClk,
                                  cB1.1 ▸ hMB1.2.1, fStateMatches_reg hMB1 .s10 (by decide) cB1.2,
                                    hInvB1,
                                  hSnapClk.2.1, hInvClk, nonSramEq_trans hNs1 hNs2,
                                  boot0NoBioMmio_trans_steps hCuToB1 hB1ToClk.1 hNbA hNbB, hSnapClk⟩
                              · rw [es_false cClk] at hSome; simp at hSome
                          · rw [es_false cD4] at hSome; simp at hSome
                      · rw [es_false cD3] at hSome; simp at hSome
                  · rw [es_false cC0] at hSome; simp at hSome
              · rw [es_false cB1] at hSome; simp at hSome
          · rw [es_false cD2] at hSome; simp at hSome
      · rw [es_false cD1] at hSome; simp at hSome

public theorem early_seg1_trace (x : BitVec 32) :
    ∃ (stCu stB1 stClk stMidB2 : MmioState 32),
      Boot0StepsAvoids earlyEnv (fun p => earlyAvoidAll p = true) 1574236
        (fiveCoreRealBootEntryState x) stCu ∧
      Boot0Steps earlyEnv 14144 stCu stB1 ∧
      (∀ j, 0 < j → j < 14144 → ∀ sj,
        Boot0Steps earlyEnv j stCu sj → earlyAvoidAll (pc32 sj) = true) ∧
      Boot0StepsAvoids earlyEnv (fun p => earlyAvoidAll p = true) 40182 stB1 stClk ∧
      Boot0Steps earlyEnv 6234 stClk stMidB2 ∧
      (∀ j, 0 < j → j < 6234 → ∀ sj,
        Boot0Steps earlyEnv j stClk sj → earlyAvoidAll (pc32 sj) = true) ∧
      stCu.mach.pc = pc64 0x6000_2c18#32 ∧ stB1.mach.pc = pc64 0x6000_2f18#32 ∧
      stB1.mach.data.regs.get .s10 = 0x0f1f#32 ∧ FiveCoreRealMemInv x stB1.mach.data.dmem ∧
      stClk.mach.pc = pc64 0x6000_3344#32 ∧ FiveCoreRealMemInv x stMidB2.mach.data.dmem ∧
      NonSramEq (fiveCoreRealBootEntryState x).mach.data.dmem stMidB2.mach.data.dmem ∧
      Boot0NoBioMmio (fiveCoreRealBootEntryState x) stMidB2 ∧
      FStateMatches 0 earlyMidB2Snap stMidB2 := by
  obtain ⟨stZ, h0Z, hInvZ, hNsZ, hNbZ, hMZ⟩ := seg1_to_sZ x
  obtain ⟨stCu, hZCu, hPcCu, hInvCu, hNsCu, hNbCu, hMCu⟩ := seg1_peel_A1 x hInvZ hMZ
  obtain ⟨stB1, stClk, hCuB1, hCuB1Av, hB1Clk, hPcB1, hS10B1, hInvB1, hPcClk, hInvClk, hNsClk,
    hNbClk, hMClk⟩ := seg1_peel_A2 x hInvCu hMCu
  have hC1 := seg1RunClk1_ok x
  cases hF0 : fRun seg1CacheClk1 x earlyFMmio 2 1 earlyClkSnap with
  | none => rw [hF0] at hC1; cases hC1
  | some s0 =>
    rw [hF0] at hC1; simp only [Option.map_some, Option.some.injEq] at hC1
    obtain ⟨st0, hB0, hInv0, hNs0, hNb0, _, hM0⟩ :=
      fRun_sound earlyEnv 2 1 seg1CacheClk1_valid earlyEnv_agrees hInvClk hMClk hF0
    have hMS0 := fSnapCheckTree_sound (by decide) (by decide) (by decide) hM0 hC1
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, hMS1⟩ :=
      es1_chunk_step x seg1CacheB1_0_valid hInv0 hMS0 (seg1RunB1_0_ok x) (by decide) (by decide)
        (by decide)
    obtain ⟨st2, hB2, hInv2, hNs2, hNb2, hMS2⟩ :=
      es1_chunk_step x seg1CacheB1_1_valid hInv1 hMS1 (seg1RunB1_1_ok x) (by decide) (by decide)
        (by decide)
    obtain ⟨stMid, hB3, hInvMid, hNs3, hNb3, hMMid⟩ :=
      es1_chunk_step x seg1CacheB1_2_valid hInv2 hMS2 (seg1RunB1_2_ok x) (by decide) (by decide)
        (by decide)
    have hB1All :=
      early_cast_av (m := 6233) (by decide) (early_trans_av (early_trans_av hB1 hB2) hB3)
    obtain ⟨hClkMid, hClkMidAv⟩ := early_step1_plus_av hB0.1 hB1All
    have h0Cu := early_cast_av (m := 1574236) (by decide) (early_trans_av h0Z hZCu)
    have hCuClk := boot0Steps_trans hCuB1 hB1Clk.1
    have hNbB1All : Boot0NoBioMmio stClk stMid :=
      boot0NoBioMmio_trans_steps hB0.1 hB1All.1 hNb0
        (boot0NoBioMmio_trans_steps hB1.1 (boot0Steps_trans hB2.1 hB3.1) hNb1
          (boot0NoBioMmio_trans_steps hB2.1 hB3.1 hNb2 hNb3))
    exact ⟨stCu, stB1, stClk, stMid, h0Cu, hCuB1, hCuB1Av, hB1Clk, hClkMid, hClkMidAv,
      hPcCu, hPcB1, hS10B1, hInvB1, hPcClk, hInvMid,
      nonSramEq_trans hNsZ (nonSramEq_trans hNsCu (nonSramEq_trans hNsClk
        (nonSramEq_trans hNs0 (nonSramEq_trans hNs1 (nonSramEq_trans hNs2 hNs3))))),
      boot0NoBioMmio_trans_steps h0Z.1
        (boot0Steps_trans hZCu.1 (boot0Steps_trans hCuClk hClkMid)) hNbZ
        (boot0NoBioMmio_trans_steps hZCu.1 (boot0Steps_trans hCuClk hClkMid) hNbCu
          (boot0NoBioMmio_trans_steps hCuClk hClkMid hNbClk hNbB1All)),
      hMMid⟩

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.early_seg1_trace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms early_seg1_trace

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
