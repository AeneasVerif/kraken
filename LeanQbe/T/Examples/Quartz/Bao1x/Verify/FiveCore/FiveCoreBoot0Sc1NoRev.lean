/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Sc1Pre
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0ValCommon
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Phase 2 `Sc1Mid` Unconditional No-Revisit & Safe-PC Closures (`FiveCoreBoot0Sc1NoRev`)

Discharges the final Phase 2 obligations so `FiveCoreBoot0Sc1Mid` exports BOTH unconditional
`stPostSt.mach.data.regs.get .a0 = 0#32` AND full `Boot0StepsAvoids envSc1 ValSafePc` (preserving
`mtvec = 0x6000_22cc#32` across all of Phase 2):
1. `sc1_decomp_noRev`: closes `DECOMP_sc1` `hNoRev` via `val_decomp_noRev_core` →
   `Boot0StepsAvoids isCryptoPcB`.
2. `sc1_vk_safe`: runs `1 + 856` steps of `val_copy_vk(sc1)` under `ValSafePc`.
3. `sc1_verify_st_a0_zero`: proves `VERIFY_ST` `a0 = 0#32` unconditionally (`a0 ≠ 0 → 1,637 steps
   → DECOMP(1) (+ val_decomp_noRev_core) → 1,560 steps → SW OPT2 := 4 → p2_noRev_of_opt2_hit`).

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero overrides).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

private def sc1AvRegs : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x611ff42c), (8, 0x0), (9, 0x6cfef1), (18, 0x611ffc84), (19, 0x611ffa74),
      (20, 0x3f)])
    (.leaf [(21, 0x60000000), (22, 0x7c), (23, 0xe0), (24, 0x611ff9ec), (25, 0x1), (26, 0x603da000),
      (27, 0x600000bc)]))
private def sc1AvLo : FChunks (Nat × Nat) :=
  (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000), (6144, 0x40000),
    (6145, 0x0)])
private def sc1AvHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3344, 0xff00), (3345, 0x600000bc), (3346, 0x60000084), (3347, 0x3d9f7c),
            (3348, 0x16bec)])
          (.leaf [(3349, 0x40020600), (3350, 0x60000000), (3352, 0x9b0027f5), (3353, 0x374ab72f),
            (3354, 0x519097ba), (3355, 0x154661f1)]))
        (.node
          (.leaf [(3356, 0xccbd8b38), (3357, 0x4b70f93d), (3358, 0xed50ea4a), (3359, 0x7a762f3c),
            (3360, 0x355dd800), (3361, 0x3545e513)])
          (.leaf [(3362, 0xdd97b475), (3363, 0x3924104e), (3364, 0xc4a6b488), (3365, 0x9b56f243),
            (3366, 0x10f90e09), (3367, 0x7ed99f0)])))
      (.node
        (.node
          (.leaf [(3368, 0x25), (3369, 0xe81006e3), (3370, 0x591162a1), (3371, 0xc21efe60),
            (3372, 0x9c52e623)])
          (.leaf [(3373, 0x806e4b9f), (3374, 0x5ecb0d20), (3375, 0x8a1c325c), (3376, 0xbfb1e2f1),
            (3377, 0x1000005), (3378, 0x7)]))
        (.node
          (.leaf [(3388, 0x1), (3389, 0x1), (3439, 0x0), (3440, 0x0), (3548, 0xb0380bf5),
            (3581, 0x67df33da)])
          (.leaf [(3582, 0xa876ac9c), (3669, 0x985f7aa8), (3670, 0x51fbabda), (3671, 0xe5c2c32f),
            (3672, 0xeb3b9b74), (3673, 0xd2882319)]))))
    (.node
      (.node
        (.node
          (.leaf [(3674, 0xdda76001), (3675, 0x9dfb8858), (3676, 0x3a5209a4), (3686, 0x0),
            (3687, 0x611ffbc0)])
          (.leaf [(3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000), (3691, 0x3f), (3692, 0x2),
            (3693, 0x611ffef5)]))
        (.node
          (.leaf [(3694, 0x60014128), (3695, 0x611ffc94), (3696, 0x0), (3697, 0x0),
            (3698, 0x60005578), (3705, 0x1)])
          (.leaf [(3752, 0xb66f2aef), (3753, 0xb8b55c6f), (3754, 0x4ae2aa33), (3755, 0x9744d1a2),
            (3756, 0x9b6f1c29), (3757, 0xaa24c2a1)])))
      (.node
        (.node
          (.leaf [(3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2),
            (3762, 0xcbd197a4), (3763, 0x83e44ad3)])
          (.leaf [(3764, 0xad464e5a), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7),
            (3768, 0xf7eeaf82), (3769, 0x20f52ebe)]))
        (.node
          (.leaf [(3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1),
            (3774, 0xdb97110a), (3775, 0xe141610c)])
          (.leaf [(3776, 0xd18d94ca), (3805, 0xb), (3819, 0x166cfef1), (3820, 0x0), (4046, 0x2),
            (4047, 0x611ffbc0)])))))
private def sc1AvSnap : FState :=
  mkFSnapTree 0x6000ad70 0 sc1AvRegs sc1AvLo sc1AvHi

private def sc1PostDecRegs : FChunks (Nat × Nat) := sc1AvRegs
private def sc1PostDecLo : FChunks (Nat × Nat) := sc1AvLo
private def sc1PostDecHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3344, 0xff00), (3345, 0x600000bc), (3346, 0x60000084), (3347, 0x3d9f7c),
            (3348, 0x16bec)])
          (.leaf [(3349, 0x40020600), (3350, 0x60000000), (3352, 0x9b0027f5), (3353, 0x374ab72f),
            (3354, 0x519097ba), (3355, 0x154661f1)]))
        (.node
          (.leaf [(3356, 0xccbd8b38), (3357, 0x4b70f93d), (3358, 0xed50ea4a), (3359, 0x7a762f3c),
            (3360, 0x355dd800), (3361, 0x3545e513)])
          (.leaf [(3362, 0xdd97b475), (3363, 0x3924104e), (3364, 0xc4a6b488), (3365, 0x9b56f243),
            (3366, 0x10f90e09), (3367, 0x7ed99f0)])))
      (.node
        (.node
          (.leaf [(3368, 0x25), (3369, 0xe81006e3), (3370, 0x591162a1), (3371, 0xc21efe60),
            (3372, 0x9c52e623), (3373, 0x806e4b9f)])
          (.leaf [(3374, 0x5ecb0d20), (3375, 0x8a1c325c), (3376, 0xbfb1e2f1), (3377, 0x1000005),
            (3378, 0x7), (3388, 0x1)]))
        (.node
          (.leaf [(3389, 0x1), (3439, 0x0), (3440, 0x0), (3548, 0xb0380bf5), (3581, 0x67df33da),
            (3582, 0xa876ac9c)])
          (.leaf [(3669, 0x985f7aa8), (3670, 0x51fbabda), (3671, 0xe5c2c32f), (3672, 0xeb3b9b74),
            (3673, 0xd2882319), (3674, 0xdda76001)]))))
    (.node
      (.node
        (.node
          (.leaf [(3675, 0x9dfb8858), (3676, 0x3a5209a4), (3686, 0x0), (3687, 0x611ffbc0),
            (3688, 0x7)])
          (.leaf [(3689, 0x60014e78), (3690, 0x603db000), (3691, 0x3f), (3692, 0x2),
            (3693, 0x611ffef5), (3694, 0x60014128)]))
        (.node
          (.leaf [(3695, 0x611ffc94), (3696, 0x0), (3697, 0x0), (3698, 0x60005578), (3705, 0x1),
            (3752, 0xb66f2aef)])
          (.leaf [(3753, 0xb8b55c6f), (3754, 0x4ae2aa33), (3755, 0x9744d1a2), (3756, 0x9b6f1c29),
            (3757, 0xaa24c2a1), (3758, 0xdafdef1c)])))
      (.node
        (.node
          (.leaf [(3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4),
            (3763, 0x83e44ad3), (3764, 0xad464e5a)])
          (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82),
            (3769, 0x20f52ebe), (3770, 0xa40ff8a9)]))
        (.node
          (.leaf [(3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a),
            (3775, 0xe141610c), (3776, 0xd18d94ca)])
          (.leaf [(3805, 0xb), (3819, 0x166cfef1), (3820, 0x0), (4046, 0x2), (4047, 0x611ffbc0),
            (3599, 0x1)])))))
private def sc1PostDecSnap : FState :=
  mkFSnapTree 0x6000ad70 0 sc1PostDecRegs sc1PostDecLo sc1PostDecHi

private def sc1Tag0Cache : FCache :=
  fCachePopTree valNoRetAvoid
    (.node
      (.node
        (.node
          (.leaf [(0x60000488, 16), (0x600004b4, 3), (0x60000606, 5), (0x60000682, 2)])
          (.leaf [(0x60000698, 16), (0x600006ca, 9), (0x6000207e, 16), (0x600020a6, 6),
            (0x600021d2, 16)]))
        (.node
          (.leaf [(0x600021fa, 2), (0x60005578, 4), (0x6000a7fa, 15), (0x6000ad74, 1),
            (0x6000ae12, 12)])
          (.leaf [(0x6000bb1e, 7), (0x6000c3cc, 16), (0x6000c3f2, 5), (0x6000c4ce, 12),
            (0x6000c506, 4)])))
      (.node
        (.node
          (.leaf [(0x6000d508, 16), (0x6000d540, 15), (0x6000db72, 11), (0x6001392e, 12),
            (0x6001398a, 8)])
          (.leaf [(0x600139c8, 16), (0x600139f0, 3), (0x60013a0e, 16), (0x60013a3c, 4),
            (0x60013a5a, 9)]))
        (.node
          (.leaf [(0x60013a7c, 16), (0x60013aa2, 6), (0x60013ac2, 4), (0x60013ade, 5),
            (0x60013af0, 3)])
          (.leaf [(0x60013df4, 2), (0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 1),
            (0x60013ede, 9)]))))
    (.leaf none)
private theorem sc1Tag0Cache_valid : FCacheValid valNoRetAvoid sc1Tag0Cache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def sc1MidCache : FCache :=
  fCachePopTree valNoRetAvoid
    (.node
      (.node
        (.leaf [(0x6000ad78, 16), (0x6000adae, 16), (0x6000addc, 16), (0x6000ae06, 15),
          (0x6001392e, 12)])
        (.leaf [(0x6001398a, 8), (0x600139c8, 16), (0x600139f0, 3), (0x60013a0e, 16),
          (0x60013a3c, 4)]))
      (.node
        (.leaf [(0x60013a5a, 9), (0x60013a7c, 16), (0x60013aa2, 6), (0x60013ac2, 4),
          (0x60013ade, 5)])
        (.leaf [(0x60013af0, 3), (0x60013df4, 2), (0x60013e68, 8), (0x60013e98, 16),
          (0x60013ece, 2), (0x60013ede, 9)])))
    (.leaf none)
private theorem sc1MidCache_valid : FCacheValid valNoRetAvoid sc1MidCache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def sc1TailCache : FCache :=
  fCachePopTree valNoRetAvoid
    (.node
      (.node
        (.node
          (.leaf [(0x60000488, 16), (0x600004b4, 3), (0x60000606, 5), (0x60000682, 2),
            (0x60000698, 16)])
          (.leaf [(0x600006ca, 9), (0x6000207e, 16), (0x600020a6, 6), (0x600021d2, 16),
            (0x600021fa, 2)]))
        (.node
          (.leaf [(0x60005578, 4), (0x6000750c, 16), (0x6000752e, 1), (0x6000a7fa, 15),
            (0x6000ae36, 16)])
          (.leaf [(0x6000ae64, 16), (0x6000ae9a, 4), (0x6000aef0, 9), (0x6000af2a, 3),
            (0x6000af50, 12)])))
      (.node
        (.node
          (.leaf [(0x6000bb1e, 7), (0x6000c3cc, 16), (0x6000c3f2, 5), (0x6000c4ce, 12),
            (0x6000c506, 4)])
          (.leaf [(0x6000d508, 16), (0x6000d540, 15), (0x6000db72, 11), (0x6001392e, 12),
            (0x60013af8, 13)]))
        (.node
          (.leaf [(0x60013b32, 16), (0x60013b64, 8), (0x60013bea, 16), (0x60013c10, 1),
            (0x60013c2a, 10)])
          (.leaf [(0x60013df4, 2), (0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2),
            (0x60013eee, 3)]))))
    (.leaf none)
private theorem sc1TailCache_valid : FCacheValid valNoRetAvoid sc1TailCache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def sc1Vk0Cache : FCache :=
  fCachePopTree (p2AvoidExcept 0x6000_ad70#32)
    (.leaf [(0x6000ad70, 1)])
    (.leaf none)
private theorem sc1Vk0Cache_valid : FCacheValid (p2AvoidExcept 0x6000_ad70#32) sc1Vk0Cache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def sc1Vk1Cache : FCache :=
  fCachePopTree p2AvoidAll
    (.node
      (.node
        (.leaf [(0x6000750c, 16), (0x6000752e, 1), (0x6000ad74, 16), (0x6000adaa, 16),
          (0x6000adda, 16), (0x6000ae02, 16), (0x6000ae36, 16)])
        (.leaf [(0x6000ae64, 16), (0x6001392e, 12), (0x6001398a, 8), (0x600139c8, 16),
          (0x600139f0, 3), (0x60013a0e, 16), (0x60013a3c, 4), (0x60013a5a, 9)]))
      (.node
        (.leaf [(0x60013a7c, 16), (0x60013aa2, 6), (0x60013ac2, 4), (0x60013ade, 5),
          (0x60013af0, 16), (0x60013b32, 16), (0x60013b64, 8)])
        (.leaf [(0x60013bea, 16), (0x60013c10, 1), (0x60013c2a, 10), (0x60013df4, 2),
          (0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2), (0x60013ede, 9)])))
    (.leaf none)
private theorem sc1Vk1Cache_valid : FCacheValid p2AvoidAll sc1Vk1Cache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

@[expose] public section

def vstPostURegs : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x611ff42c), (8, 0x0), (9, 0x41c694), (18, 0x611ffc84), (19, 0x611ffa74),
      (20, 0x3f)])
    (.leaf [(21, 0x60000000), (22, 0x7c), (23, 0xe0), (24, 0x611ff9ec), (25, 0x1), (26, 0x603da000),
      (27, 0x61006028)]))
def vstPostULo : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(2, 0x0), (3, 0x4c), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000), (6144, 0x28)])
      (.leaf [(6145, 0x61006074), (6148, 0x806e4b9f), (6154, 0xe81006e3), (6155, 0x591162a1),
        (6156, 0xc21efe60), (6157, 0x9c52e623), (6158, 0x806e4b9f)]))
    (.node
      (.leaf [(6159, 0x5ecb0d20), (6160, 0x8a1c325c), (6161, 0xbfb1e2f1), (6162, 0x1000005),
        (6163, 0x54b8a407), (6164, 0x747d82fe), (6165, 0x488257cf)])
      (.leaf [(6166, 0xee3bdb59), (6167, 0x774b5b4a), (6168, 0x24888e78), (6169, 0x3b0afa30),
        (6170, 0xc69427b5), (6173, 0x3ff8c), (6174, 0x0)])))
def vstPostUHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3344, 0xff00), (3581, 0x67df336c), (3368, 0x25), (3345, 0x600000bc)])
          (.leaf [(3346, 0x60000084), (3347, 0x3d9f7c), (3348, 0x16bec), (3349, 0x40020600),
            (3350, 0x60000000)]))
        (.node
          (.leaf [(3388, 0x1), (3389, 0x1), (3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8)])
          (.leaf [(3443, 0xe5c2c32f), (3445, 0xd2882319), (3447, 0x9dfb8858), (3525, 0x9b0027f5),
            (3526, 0x374ab72f)])))
      (.node
        (.node
          (.leaf [(3527, 0x519097ba), (3528, 0x154661f1), (3529, 0xccbd8b38), (3530, 0x4b70f93d),
            (3531, 0xed50ea4a)])
          (.leaf [(3532, 0x7a762f3c), (3533, 0x355dd800), (3534, 0x3545e513), (3535, 0xdd97b475),
            (3536, 0x3924104e)]))
        (.node
          (.leaf [(3537, 0xc4a6b488), (3538, 0x9b56f243), (3539, 0x10f90e09), (3540, 0x7ed99f0),
            (3669, 0x4a)])
          (.leaf [(3670, 0x61006028), (3686, 0x0), (3687, 0x611ffbc0), (3688, 0x7),
            (3689, 0x60014e78)]))))
    (.node
      (.node
        (.node
          (.leaf [(3690, 0x603db000), (3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5),
            (3694, 0x60014128)])
          (.leaf [(3695, 0x611ffc94), (3696, 0x0), (3697, 0x0), (3698, 0x60005578), (3705, 0x1)]))
        (.node
          (.leaf [(3752, 0xb66f2aef), (3753, 0xb8b55c6f), (3754, 0x4ae2aa33), (3755, 0x9744d1a2),
            (3756, 0x9b6f1c29)])
          (.leaf [(3757, 0xaa24c2a1), (3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5),
            (3761, 0xf8e82ae2)])))
      (.node
        (.node
          (.leaf [(3762, 0xcbd197a4), (3763, 0x83e44ad3), (3764, 0xad464e5a), (3765, 0xc73b619a),
            (3766, 0xa9e956cf)])
          (.leaf [(3767, 0x1a65baf7), (3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9),
            (3771, 0x2c29592)]))
        (.node
          (.leaf [(3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c),
            (3776, 0xd18d94ca)])
          (.leaf [(3805, 0xb), (3819, 0x0), (3820, 0x0), (4046, 0x2), (4047, 0x611ffbc0)])))))
def vstPostUSnap : FState :=
  mkFSnapTree 0x6000b5c4 0 vstPostURegs vstPostULo vstPostUHi

end -- @[expose] public section

private def vstDec1Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x6000ad70), (2, 0x611ff42c), (6, 0x60013df4), (8, 0x0), (9, 0x5c6fb6),
        (10, 0x611ff83c)])
      (.leaf [(11, 0x611ff954), (12, 0x0), (13, 0x611ff974), (14, 0x611ff974), (15, 0x8828314e),
        (16, 0x0)]))
    (.node
      (.leaf [(17, 0x20), (18, 0x611ffc84), (19, 0x611ffa74), (20, 0x3f), (21, 0x60000000),
        (22, 0x7c)])
      (.leaf [(23, 0x104), (24, 0x611ff9ec), (25, 0x2), (26, 0x603da000), (27, 0x600000e0),
        (31, 0x611ff974)])))
private def vstDec1Lo : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
        (6144, 0x40000)])
      (.leaf [(6145, 0x0), (6148, 0x806e4b9f), (6154, 0x4c), (6155, 0x0), (6156, 0xc21efe60),
        (6157, 0x9c52e623), (6158, 0x806e4b9f)]))
    (.node
      (.leaf [(6159, 0x5ecb0d20), (6160, 0x8a1c325c), (6161, 0xbfb1e2f1), (6162, 0x1000005),
        (6163, 0x54b8a407), (6164, 0x747d82fe), (6165, 0x488257cf)])
      (.leaf [(6166, 0xee3bdb59), (6167, 0x774b5b4a), (6168, 0x24888e78), (6169, 0x3b0afa30),
        (6170, 0xc69427b5), (6173, 0x3ff8c), (6174, 0x0)])))
private def vstDec1Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3321, 0x61006028), (3322, 0x61006000), (3323, 0x28), (3325, 0x611ff997),
            (3326, 0x6001532c), (3327, 0xe0000020)])
          (.leaf [(3328, 0x0), (3329, 0x611ff9ec), (3330, 0xe0), (3331, 0x7c), (3332, 0x60000000),
            (3333, 0x3f), (3334, 0x611ffa74)]))
        (.node
          (.leaf [(3335, 0x611ffc84), (3336, 0x41c694), (3337, 0x0), (3338, 0x0), (3344, 0xff00),
            (3345, 0x600000bc)])
          (.leaf [(3346, 0x60000084), (3347, 0x3d9f7c), (3348, 0x16bec), (3349, 0x40020600),
            (3350, 0x60000000), (3368, 0x25), (3388, 0x1)])))
      (.node
        (.node
          (.leaf [(3389, 0x1), (3439, 0x1), (3440, 0x0), (3441, 0x985f7aa8), (3443, 0xe5c2c32f),
            (3445, 0xd2882319)])
          (.leaf [(3447, 0x9dfb8858), (3525, 0x9b0027f5), (3526, 0x374ab72f), (3527, 0x519097ba),
            (3528, 0x154661f1), (3529, 0xccbd8b38), (3530, 0x4b70f93d)]))
        (.node
          (.leaf [(3531, 0xed50ea4a), (3532, 0x7a762f3c), (3533, 0x355dd800), (3534, 0x3545e513),
            (3535, 0xdd97b475), (3536, 0x3924104e), (3537, 0xc4a6b488)])
          (.leaf [(3538, 0x9b56f243), (3539, 0x10f90e09), (3540, 0x7ed99f0), (3581, 0x67df336c),
            (3599, 0x60015910), (3600, 0x1), (3601, 0x4)]))))
    (.node
      (.node
        (.node
          (.leaf [(3602, 0x0), (3603, 0x0), (3669, 0xc65d1379), (3670, 0xf7f4af67),
            (3671, 0x3b952d3), (3672, 0xbf8e7828)])
          (.leaf [(3673, 0x7886c792), (3674, 0x77b33821), (3675, 0x19150b37), (3676, 0x8828314e),
            (3686, 0x0), (3687, 0x611ffbc0), (3688, 0x7)]))
        (.node
          (.leaf [(3689, 0x60014e78), (3690, 0x603db000), (3691, 0x3f), (3692, 0x2),
            (3693, 0x611ffef5), (3694, 0x60014128), (3695, 0x611ffc94)])
          (.leaf [(3696, 0x0), (3697, 0x0), (3698, 0x60005578), (3705, 0x1), (3752, 0xb66f2aef),
            (3753, 0xb8b55c6f), (3754, 0x4ae2aa33)])))
      (.node
        (.node
          (.leaf [(3755, 0x9744d1a2), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1), (3758, 0xdafdef1c),
            (3759, 0xdd19ef4a), (3760, 0x1af96af5)])
          (.leaf [(3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3), (3764, 0xad464e5a),
            (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7)]))
        (.node
          (.leaf [(3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592),
            (3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a)])
          (.leaf [(3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0xd), (3819, 0xb55c6fb6),
            (3820, 0xb8), (4046, 0x2), (4047, 0x611ffbc0)])))))
private def vstDec1Snap : FState :=
  mkFSnapTree 0x60011232 0 vstDec1Regs vstDec1Lo vstDec1Hi

private def vstD1AvRegs : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x611ff42c), (8, 0x0), (9, 0x5c6fb6), (18, 0x611ffc84), (19, 0x611ffa74),
      (20, 0x3f)])
    (.leaf [(21, 0x60000000), (22, 0x7c), (23, 0x104), (24, 0x611ff9ec), (25, 0x2),
      (26, 0x603da000), (27, 0x600000e0)]))
private def vstD1AvLo : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
        (6144, 0x40000)])
      (.leaf [(6145, 0x0), (6148, 0x806e4b9f), (6154, 0x4c), (6155, 0x0), (6156, 0xc21efe60),
        (6157, 0x9c52e623), (6158, 0x806e4b9f)]))
    (.node
      (.leaf [(6159, 0x5ecb0d20), (6160, 0x8a1c325c), (6161, 0xbfb1e2f1), (6162, 0x1000005),
        (6163, 0x54b8a407), (6164, 0x747d82fe), (6165, 0x488257cf)])
      (.leaf [(6166, 0xee3bdb59), (6167, 0x774b5b4a), (6168, 0x24888e78), (6169, 0x3b0afa30),
        (6170, 0xc69427b5), (6173, 0x3ff8c), (6174, 0x0)])))
private def vstD1AvHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3344, 0xff00), (3345, 0x600000bc), (3346, 0x60000084), (3347, 0x3d9f7c),
            (3348, 0x16bec)])
          (.leaf [(3349, 0x40020600), (3350, 0x60000000), (3368, 0x25), (3388, 0x1), (3389, 0x1)]))
        (.node
          (.leaf [(3439, 0x1), (3440, 0x0), (3441, 0x985f7aa8), (3443, 0xe5c2c32f),
            (3445, 0xd2882319)])
          (.leaf [(3447, 0x9dfb8858), (3525, 0x9b0027f5), (3526, 0x374ab72f), (3527, 0x519097ba),
            (3528, 0x154661f1), (3529, 0xccbd8b38)])))
      (.node
        (.node
          (.leaf [(3530, 0x4b70f93d), (3531, 0xed50ea4a), (3532, 0x7a762f3c), (3533, 0x355dd800),
            (3534, 0x3545e513)])
          (.leaf [(3535, 0xdd97b475), (3536, 0x3924104e), (3537, 0xc4a6b488), (3538, 0x9b56f243),
            (3539, 0x10f90e09)]))
        (.node
          (.leaf [(3540, 0x7ed99f0), (3581, 0x67df336c), (3669, 0xc65d1379), (3670, 0xf7f4af67),
            (3671, 0x3b952d3)])
          (.leaf [(3672, 0xbf8e7828), (3673, 0x7886c792), (3674, 0x77b33821), (3675, 0x19150b37),
            (3676, 0x8828314e), (3686, 0x0)]))))
    (.node
      (.node
        (.node
          (.leaf [(3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000),
            (3691, 0x3f)])
          (.leaf [(3692, 0x2), (3693, 0x611ffef5), (3694, 0x60014128), (3695, 0x611ffc94),
            (3696, 0x0)]))
        (.node
          (.leaf [(3697, 0x0), (3698, 0x60005578), (3705, 0x1), (3752, 0xb66f2aef),
            (3753, 0xb8b55c6f)])
          (.leaf [(3754, 0x4ae2aa33), (3755, 0x9744d1a2), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1),
            (3758, 0xdafdef1c), (3759, 0xdd19ef4a)])))
      (.node
        (.node
          (.leaf [(3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3),
            (3764, 0xad464e5a)])
          (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82),
            (3769, 0x20f52ebe), (3770, 0xa40ff8a9)]))
        (.node
          (.leaf [(3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a),
            (3775, 0xe141610c)])
          (.leaf [(3776, 0xd18d94ca), (3805, 0xd), (3819, 0xb55c6fb6), (3820, 0xb8), (4046, 0x2),
            (4047, 0x611ffbc0)])))))
private def vstD1AvSnap : FState :=
  mkFSnapTree 0x6000ad70 0 vstD1AvRegs vstD1AvLo vstD1AvHi

private def vstD1PostRegs : FChunks (Nat × Nat) := vstD1AvRegs
private def vstD1PostLo : FChunks (Nat × Nat) := vstD1AvLo
private def vstD1PostHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3344, 0xff00), (3345, 0x600000bc), (3346, 0x60000084), (3347, 0x3d9f7c),
            (3348, 0x16bec)])
          (.leaf [(3349, 0x40020600), (3350, 0x60000000), (3368, 0x25), (3388, 0x1), (3389, 0x1)]))
        (.node
          (.leaf [(3439, 0x1), (3440, 0x0), (3441, 0x985f7aa8), (3443, 0xe5c2c32f),
            (3445, 0xd2882319)])
          (.leaf [(3447, 0x9dfb8858), (3525, 0x9b0027f5), (3526, 0x374ab72f), (3527, 0x519097ba),
            (3528, 0x154661f1), (3529, 0xccbd8b38)])))
      (.node
        (.node
          (.leaf [(3530, 0x4b70f93d), (3531, 0xed50ea4a), (3532, 0x7a762f3c), (3533, 0x355dd800),
            (3534, 0x3545e513)])
          (.leaf [(3535, 0xdd97b475), (3536, 0x3924104e), (3537, 0xc4a6b488), (3538, 0x9b56f243),
            (3539, 0x10f90e09), (3540, 0x7ed99f0)]))
        (.node
          (.leaf [(3581, 0x67df336c), (3669, 0xc65d1379), (3670, 0xf7f4af67), (3671, 0x3b952d3),
            (3672, 0xbf8e7828)])
          (.leaf [(3673, 0x7886c792), (3674, 0x77b33821), (3675, 0x19150b37), (3676, 0x8828314e),
            (3686, 0x0), (3687, 0x611ffbc0)]))))
    (.node
      (.node
        (.node
          (.leaf [(3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000), (3691, 0x3f), (3692, 0x2)])
          (.leaf [(3693, 0x611ffef5), (3694, 0x60014128), (3695, 0x611ffc94), (3696, 0x0),
            (3697, 0x0)]))
        (.node
          (.leaf [(3698, 0x60005578), (3705, 0x1), (3752, 0xb66f2aef), (3753, 0xb8b55c6f),
            (3754, 0x4ae2aa33)])
          (.leaf [(3755, 0x9744d1a2), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1), (3758, 0xdafdef1c),
            (3759, 0xdd19ef4a), (3760, 0x1af96af5)])))
      (.node
        (.node
          (.leaf [(3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3), (3764, 0xad464e5a),
            (3765, 0xc73b619a)])
          (.leaf [(3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82), (3769, 0x20f52ebe),
            (3770, 0xa40ff8a9), (3771, 0x2c29592)]))
        (.node
          (.leaf [(3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c),
            (3776, 0xd18d94ca)])
          (.leaf [(3805, 0xd), (3819, 0xb55c6fb6), (3820, 0xb8), (4046, 0x2), (4047, 0x611ffbc0),
            (3599, 0x1)])))))
private def vstD1PostSnap : FState :=
  mkFSnapTree 0x6000ad70 0 vstD1PostRegs vstD1PostLo vstD1PostHi

private def vstAf76Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x6000af70), (2, 0x611ff42c), (6, 0x60013df4), (8, 0x4002b000), (9, 0x611ff734)])
      (.leaf [(10, 0x4), (11, 0x611ff4a0), (12, 0x0), (13, 0x611ff754), (14, 0x611ff754),
        (16, 0x0)]))
    (.node
      (.leaf [(17, 0x20), (18, 0x611ffc84), (19, 0x611ffa74), (20, 0x611ff480), (21, 0x60000000),
        (22, 0x7c)])
      (.leaf [(23, 0x104), (24, 0x611ff9ec), (25, 0x2), (26, 0x603da000), (27, 0x60000000),
        (31, 0x611ff754)])))
private def vstAf76Lo : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
        (6144, 0x40000), (6145, 0x0)])
      (.leaf [(6146, 0x6c627570), (6147, 0x6b206369), (6148, 0x806e7965), (6149, 0x3ffec),
        (6150, 0x0), (6154, 0x4c), (6155, 0x0), (6156, 0xc21efe60)]))
    (.node
      (.leaf [(6157, 0x9c52e623), (6158, 0x806e4b9f), (6159, 0x5ecb0d20), (6160, 0x8a1c325c),
        (6161, 0xbfb1e2f1), (6162, 0x1000005), (6163, 0x54b8a407), (6164, 0x747d82fe)])
      (.leaf [(6165, 0x488257cf), (6166, 0xee3bdb59), (6167, 0x774b5b4a), (6168, 0x24888e78),
        (6169, 0x3b0afa30), (6170, 0xc69427b5), (6173, 0x3ff8c), (6174, 0x0)])))
private def vstAf76Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3328, 0x14), (3329, 0x1), (3330, 0x104), (3331, 0x7c), (3332, 0x60000000)])
          (.leaf [(3333, 0x1), (3334, 0x611ffa74), (3335, 0x611ffc84), (3337, 0x3b90000),
            (3338, 0xb55c6f), (3340, 0x3b952d3)]))
        (.node
          (.leaf [(3341, 0xf7f4af67), (3342, 0xc65d1379), (3344, 0xff00), (3345, 0x600000bc),
            (3346, 0x60000084), (3347, 0x3d9f7c)])
          (.leaf [(3348, 0x16bec), (3349, 0x40020600), (3350, 0x60000000), (3368, 0x25),
            (3388, 0x1), (3389, 0x1)])))
      (.node
        (.node
          (.leaf [(3439, 0x1), (3440, 0x0), (3441, 0xc65d1379), (3442, 0xf7f4af67),
            (3443, 0x3b952d3)])
          (.leaf [(3444, 0xbf8e7828), (3445, 0x7886c792), (3446, 0x77b33821), (3447, 0x19150b37),
            (3448, 0x8828314e), (3581, 0x67df336c)]))
        (.node
          (.leaf [(3583, 0xbf8e7828), (3584, 0x7886c792), (3585, 0x77b33821), (3586, 0x19150b37),
            (3587, 0x8828314e), (3599, 0x1)])
          (.leaf [(3669, 0xc65d1379), (3670, 0xf7f4af67), (3671, 0x3b952d3), (3672, 0xbf8e7828),
            (3673, 0x7886c792), (3674, 0x77b33821)]))))
    (.node
      (.node
        (.node
          (.leaf [(3675, 0x19150b37), (3676, 0x8828314e), (3686, 0x0), (3687, 0x611ffbc0),
            (3688, 0x7)])
          (.leaf [(3689, 0x60014e78), (3690, 0x603db000), (3691, 0x3f), (3692, 0x2),
            (3693, 0x611ffef5), (3694, 0x60014128)]))
        (.node
          (.leaf [(3695, 0x611ffc94), (3696, 0x0), (3697, 0x0), (3698, 0x60005578), (3705, 0x1),
            (3752, 0xb66f2aef)])
          (.leaf [(3753, 0xb8b55c6f), (3754, 0x4ae2aa33), (3755, 0x9744d1a2), (3756, 0x9b6f1c29),
            (3757, 0xaa24c2a1), (3758, 0xdafdef1c)])))
      (.node
        (.node
          (.leaf [(3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4),
            (3763, 0x83e44ad3)])
          (.leaf [(3764, 0xad464e5a), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7),
            (3768, 0xf7eeaf82), (3769, 0x20f52ebe)]))
        (.node
          (.leaf [(3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1),
            (3774, 0xdb97110a), (3775, 0xe141610c)])
          (.leaf [(3776, 0xd18d94ca), (3805, 0xd), (3819, 0xb8b55c6f), (3820, 0x0), (4046, 0x2),
            (4047, 0x611ffbc0)])))))
private def vstAf76Snap : FState :=
  mkFSnapTree 0x6000af76 0 vstAf76Regs vstAf76Lo vstAf76Hi

private def vstMc0Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60013d70), (2, 0x611ff3ec), (6, 0x60013df4), (8, 0x60000084), (9, 0x4002b000),
        (10, 0x40020400)])
      (.leaf [(11, 0x60000084), (12, 0x60000084), (13, 0x40020600), (14, 0x200), (15, 0x2d7),
        (16, 0x0)]))
    (.node
      (.leaf [(17, 0x200), (18, 0x60000084), (19, 0x40020400), (20, 0x200), (21, 0x1), (22, 0xb0)])
      (.leaf [(23, 0xf), (24, 0x5a), (25, 0x4), (26, 0x603da000), (27, 0x60000084),
        (31, 0x40020400)])))
private def vstMc0Lo : FChunks (Nat × Nat) := vstAf76Lo
private def vstMcHi (rem : Nat) : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3326, rem), (3328, 0x2), (3329, 0x611ff9ec), (3330, 0x104), (3331, 0x7c),
            (3332, 0x60000000), (3333, 0x0), (3334, 0x611ffa74)])
          (.leaf [(3335, 0x611ffc84), (3336, 0x0), (3337, 0x16bec), (3338, 0x6000b0b2),
            (3340, 0x3b952d3), (3341, 0xf7f4af67), (3342, 0xc65d1379), (3344, 0xff00)]))
        (.node
          (.leaf [(3345, 0x600000bc), (3346, 0x60000084), (3347, 0x3d9f7c), (3348, 0x16bec),
            (3349, 0x40020600), (3350, 0x60000000), (3368, 0x25), (3388, 0x1)])
          (.node
            (.leaf [(3389, 0x1), (3439, 0x1), (3440, 0x0), (3441, 0xc65d1379)])
            (.leaf [(3442, 0xf7f4af67), (3443, 0x3b952d3), (3444, 0xbf8e7828), (3445, 0x7886c792),
              (3446, 0x77b33821)]))))
      (.node
        (.node
          (.leaf [(3447, 0x19150b37), (3448, 0x8828314e), (3541, 0x40020600), (3542, 0x10),
            (3543, 0x2d7), (3544, 0x0), (3545, 0x0), (3546, 0x0)])
          (.leaf [(3547, 0x4002b000), (3549, 0x0), (3550, 0x0), (3551, 0x0), (3552, 0x0),
            (3553, 0x0), (3554, 0x0), (3555, 0x0)]))
        (.node
          (.leaf [(3556, 0x0), (3557, 0x0), (3558, 0x0), (3559, 0x0), (3560, 0x0), (3561, 0x0),
            (3562, 0x0), (3563, 0x0)])
          (.node
            (.leaf [(3564, 0x0), (3565, 0x0), (3566, 0x0), (3567, 0x0)])
            (.leaf [(3568, 0x0), (3569, 0x0), (3570, 0x0), (3571, 0x0), (3572, 0x0)])))))
    (.node
      (.node
        (.node
          (.leaf [(3573, 0x0), (3574, 0x0), (3575, 0x0), (3576, 0x0), (3577, 0x0), (3578, 0x0),
            (3579, 0x0), (3580, 0x0)])
          (.leaf [(3581, 0x67df3300), (3583, 0xbf8e7828), (3584, 0x7886c792), (3585, 0x77b33821),
            (3586, 0x19150b37), (3587, 0x8828314e), (3599, 0x1), (3669, 0xc65d1379)]))
        (.node
          (.leaf [(3670, 0xf7f4af67), (3671, 0x3b952d3), (3672, 0xbf8e7828), (3673, 0x7886c792),
            (3674, 0x77b33821), (3675, 0x19150b37), (3676, 0x8828314e), (3686, 0x0)])
          (.node
            (.leaf [(3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000)])
            (.leaf [(3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5), (3694, 0x60014128),
              (3695, 0x611ffc94)]))))
      (.node
        (.node
          (.leaf [(3696, 0x0), (3697, 0x0), (3698, 0x60005578), (3705, 0x1), (3752, 0xb66f2aef),
            (3753, 0xb8b55c6f), (3754, 0x4ae2aa33), (3755, 0x9744d1a2)])
          (.node
            (.leaf [(3756, 0x9b6f1c29), (3757, 0xaa24c2a1), (3758, 0xdafdef1c), (3759, 0xdd19ef4a)])
            (.leaf [(3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3),
              (3764, 0xad464e5a)])))
        (.node
          (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82),
            (3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb)])
          (.node
            (.leaf [(3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca)])
            (.leaf [(3805, 0xd), (3819, 0xb8b55c6f), (3820, 0x0), (4046, 0x2),
              (4047, 0x611ffbc0)]))))))
private def vstMc0Hi : FChunks (Nat × Nat) := vstMcHi 0x2d7
private def vstMc0Snap : FState :=
  mkFSnapTree 0x60013eb4 0 vstMc0Regs vstMc0Lo vstMc0Hi

private def vstMcRegs (addr : Nat) : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60013d70), (2, 0x611ff3ec), (6, 0x60013df4), (8, addr), (9, 0x4002b000),
        (10, 0x40020400)])
      (.leaf [(11, addr), (12, addr), (13, 0x40020600), (14, 0x200), (16, 0x0)]))
    (.node
      (.leaf [(17, 0x200), (18, addr), (19, 0x40020400), (20, 0x200), (21, 0x1), (22, 0xb0)])
      (.leaf [(23, 0xf), (24, 0x5a), (25, 0x4), (26, 0x603da000), (27, 0x60000084),
        (31, 0x40020400)])))
private def vstMc30Regs : FChunks (Nat × Nat) := vstMcRegs 0x60003c84
private def vstMc30Lo : FChunks (Nat × Nat) := vstAf76Lo
private def vstMc30Hi : FChunks (Nat × Nat) := vstMcHi 0x25f
private def vstMc30Snap : FState :=
  mkFSnapTree 0x60013eb4 0 vstMc30Regs vstMc30Lo vstMc30Hi

private def vstMc60Regs : FChunks (Nat × Nat) := vstMcRegs 0x60007884
private def vstMc60Lo : FChunks (Nat × Nat) := vstAf76Lo
private def vstMc60Hi : FChunks (Nat × Nat) := vstMcHi 0x1e7
private def vstMc60Snap : FState :=
  mkFSnapTree 0x60013eb4 0 vstMc60Regs vstMc60Lo vstMc60Hi

private def vstMc90Regs : FChunks (Nat × Nat) := vstMcRegs 0x6000b484
private def vstMc90Lo : FChunks (Nat × Nat) := vstAf76Lo
private def vstMc90Hi : FChunks (Nat × Nat) := vstMcHi 0x16f
private def vstMc90Snap : FState :=
  mkFSnapTree 0x60013eb4 0 vstMc90Regs vstMc90Lo vstMc90Hi

private def vstMc120Regs : FChunks (Nat × Nat) := vstMcRegs 0x6000f084
private def vstMc120Lo : FChunks (Nat × Nat) := vstAf76Lo
private def vstMc120Hi : FChunks (Nat × Nat) := vstMcHi 0xf7
private def vstMc120Snap : FState :=
  mkFSnapTree 0x60013eb4 0 vstMc120Regs vstMc120Lo vstMc120Hi

private def vstMc150Regs : FChunks (Nat × Nat) := vstMcRegs 0x60012c84
private def vstMc150Lo : FChunks (Nat × Nat) := vstAf76Lo
private def vstMc150Hi : FChunks (Nat × Nat) := vstMcHi 0x7f
private def vstMc150Snap : FState :=
  mkFSnapTree 0x60013eb4 0 vstMc150Regs vstMc150Lo vstMc150Hi

private def vstMc180Regs : FChunks (Nat × Nat) := vstMcRegs 0x60016884
private def vstMc180Lo : FChunks (Nat × Nat) := vstAf76Lo
private def vstMc180Hi : FChunks (Nat × Nat) := vstMcHi 0x7
private def vstMc180Snap : FState :=
  mkFSnapTree 0x60013eb4 0 vstMc180Regs vstMc180Lo vstMc180Hi

private def vstTailMidRegs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x6000b0c8), (2, 0x611ff42c), (6, 0x60013df4), (8, 0xb8b55c), (9, 0x611ff69c),
        (10, 0x0)])
      (.leaf [(11, 0x69), (12, 0xb8b55c), (13, 0x611ff7e0), (14, 0x611ff7e0), (15, 0x600151dd),
        (16, 0x0)]))
    (.node
      (.leaf [(17, 0x6c), (18, 0x611ffc84), (19, 0x611ffa74), (20, 0x611ff854), (21, 0x60000000),
        (22, 0x7c)])
      (.leaf [(23, 0x104), (24, 0x611ff9ec), (25, 0x2), (26, 0x603da000), (27, 0x60000000),
        (31, 0x611ff7e0)])))
private def vstTailMidLo : FChunks (Nat × Nat) := vstAf76Lo
private def vstTailMidHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3326, 0x3), (3328, 0x2), (3329, 0x611ff9ec), (3330, 0x104), (3331, 0x7c),
            (3332, 0x60000000), (3333, 0x0), (3334, 0x611ffa74)])
          (.leaf [(3335, 0x611ffc84), (3336, 0x0), (3337, 0x16bec), (3338, 0x16bec),
            (3340, 0x3b952d3), (3341, 0xf7f4af67), (3342, 0xc65d1379), (3344, 0xff00)]))
        (.node
          (.leaf [(3345, 0x600000bc), (3346, 0x60000084), (3347, 0x3d9f7c), (3348, 0x16bec),
            (3349, 0x40020600), (3350, 0x60000000), (3368, 0x25), (3388, 0x1)])
          (.node
            (.leaf [(3389, 0x1), (3439, 0x1), (3440, 0x0), (3441, 0xc65d1379)])
            (.leaf [(3442, 0xf7f4af67), (3443, 0x3b952d3), (3444, 0xbf8e7828), (3445, 0x7886c792),
              (3446, 0x77b33821)]))))
      (.node
        (.node
          (.leaf [(3447, 0x19150b37), (3448, 0x8828314e), (3541, 0x40020600), (3542, 0x10),
            (3543, 0x2d7), (3544, 0x0), (3545, 0x0), (3546, 0x0)])
          (.leaf [(3547, 0x4002b000), (3549, 0x6001516e), (3550, 0x6001517c), (3551, 0x60015189),
            (3552, 0x60015193), (3553, 0x6001519f), (3554, 0x600151ab), (3555, 0x600151b8)]))
        (.node
          (.leaf [(3556, 0x600151c2), (3557, 0x600151d1), (3558, 0x60014dcc), (3559, 0x600151dd),
            (3560, 0x600151ea), (3561, 0x600151f7), (3562, 0x60015209), (3563, 0x60015218)])
          (.node
            (.leaf [(3564, 0x60015224), (3565, 0x60015230), (3566, 0x6001523b), (3567, 0x60015245)])
            (.leaf [(3568, 0x60015250), (3569, 0x60015261), (3570, 0xb), (3571, 0x7),
              (3572, 0xd)])))))
    (.node
      (.node
        (.node
          (.leaf [(3573, 0x600152be), (3574, 0x60015bc8), (3575, 0x600151dd), (3576, 0x0),
            (3577, 0x0), (3578, 0x0), (3579, 0x0), (3580, 0x0)])
          (.leaf [(3581, 0x67df336c), (3583, 0xbf8e7828), (3584, 0x7886c792), (3585, 0x77b33821),
            (3586, 0x19150b37), (3587, 0x8828314e), (3599, 0x1), (3669, 0xc65d1379)]))
        (.node
          (.leaf [(3670, 0xf7f4af67), (3671, 0x3b952d3), (3672, 0xbf8e7828), (3673, 0x7886c792),
            (3674, 0x77b33821), (3675, 0x19150b37), (3676, 0x8828314e), (3686, 0x0)])
          (.node
            (.leaf [(3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000)])
            (.leaf [(3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5), (3694, 0x60014128),
              (3695, 0x611ffc94)]))))
      (.node
        (.node
          (.leaf [(3696, 0x0), (3697, 0x0), (3698, 0x60005578), (3705, 0x1), (3752, 0xb66f2aef),
            (3753, 0xb8b55c6f), (3754, 0x4ae2aa33), (3755, 0x9744d1a2)])
          (.node
            (.leaf [(3756, 0x9b6f1c29), (3757, 0xaa24c2a1), (3758, 0xdafdef1c), (3759, 0xdd19ef4a)])
            (.leaf [(3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3),
              (3764, 0xad464e5a)])))
        (.node
          (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82),
            (3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb)])
          (.node
            (.leaf [(3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca)])
            (.leaf [(3805, 0xd), (3819, 0xb8b55c), (3820, 0x0), (4046, 0x2),
              (4047, 0x611ffbc0)]))))))
private def vstTailMidSnap : FState :=
  mkFSnapTree 0x6000b18a 0 vstTailMidRegs vstTailMidLo vstTailMidHi

private def vstToD1Cache : FCache :=
  fCachePopTree valNoRetAvoid
    (.node
      (.node
        (.node
          (.leaf [(0x60007482, 9), (0x6000750c, 16), (0x6000752e, 1), (0x6000a9b4, 14),
            (0x6000aa0e, 9)])
          (.leaf [(0x6000aa48, 3), (0x6000aa6e, 16), (0x6000aa9e, 2), (0x6000aab4, 14),
            (0x6000aaec, 7)]))
        (.node
          (.leaf [(0x6000ab0e, 2), (0x6000ab22, 11), (0x6000ab4c, 7), (0x6000ab6e, 3),
            (0x6000ab96, 4)])
          (.leaf [(0x6000abec, 9), (0x6000ac26, 5), (0x6000ac52, 4), (0x6000aca8, 9),
            (0x6000ace2, 3)])))
      (.node
        (.node
          (.leaf [(0x6000ad3e, 13), (0x6000b5c8, 16), (0x6000b602, 2), (0x6000c3cc, 16),
            (0x6000c3f2, 5)])
          (.leaf [(0x6000c4ce, 2), (0x6000c524, 16), (0x6000c550, 12), (0x6001392e, 12),
            (0x60013af8, 13)]))
        (.node
          (.leaf [(0x60013b32, 10), (0x60013b8e, 5), (0x60013bcc, 16), (0x60013bfc, 10),
            (0x60013c2a, 10)])
          (.leaf [(0x60013df4, 2), (0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2),
            (0x60013eee, 3)]))))
    (.leaf none)
private theorem vstToD1Cache_valid : FCacheValid valNoRetAvoid vstToD1Cache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def vstD1Tag0Cache : FCache := sc1Tag0Cache
private theorem vstD1Tag0Cache_valid : FCacheValid valNoRetAvoid vstD1Tag0Cache :=
  sc1Tag0Cache_valid
private def vstD1MidCache : FCache := sc1MidCache
private theorem vstD1MidCache_valid : FCacheValid valNoRetAvoid vstD1MidCache :=
  sc1MidCache_valid
private def vstD1TailCache : FCache := sc1TailCache
private theorem vstD1TailCache_valid : FCacheValid valNoRetAvoid vstD1TailCache :=
  sc1TailCache_valid
private def vstD1Ret0Cache : FCache := sc1Vk0Cache
private theorem vstD1Ret0Cache_valid :
    FCacheValid (p2AvoidExcept 0x6000_ad70#32) vstD1Ret0Cache :=
  sc1Vk0Cache_valid

private def vstD1Af76Cache : FCache :=
  fCachePopTree valNoRetAvoid
    (.node
      (.node
        (.node
          (.leaf [(0x6000750c, 16), (0x6000752e, 1), (0x6000ad74, 16), (0x6000adaa, 16),
            (0x6000adda, 16)])
          (.leaf [(0x6000ae02, 16), (0x6000ae36, 16), (0x6000ae64, 16), (0x6000ae9a, 4),
            (0x6000aef0, 9)]))
        (.node
          (.leaf [(0x6000af2a, 3), (0x6000af50, 16), (0x6000af80, 12), (0x6000afca, 7),
            (0x6000aff6, 1)])
          (.leaf [(0x6000b060, 16), (0x6000b096, 8), (0x6001392e, 12), (0x6001398a, 8),
            (0x600139c8, 16), (0x600139f0, 3)])))
      (.node
        (.node
          (.leaf [(0x60013a0e, 16), (0x60013a3c, 4), (0x60013a5a, 9), (0x60013a7c, 16),
            (0x60013aa2, 6)])
          (.leaf [(0x60013ac2, 4), (0x60013ade, 5), (0x60013af0, 16), (0x60013b32, 16),
            (0x60013b64, 8), (0x60013bea, 16)]))
        (.node
          (.leaf [(0x60013c10, 1), (0x60013c2a, 10), (0x60013d22, 16), (0x60013d44, 15),
            (0x60013df4, 8)])
          (.leaf [(0x60013e20, 16), (0x60013e56, 3), (0x60013e68, 8), (0x60013e98, 16),
            (0x60013ece, 2), (0x60013ede, 9)]))))
    (.leaf none)
private theorem vstD1Af76Cache_valid : FCacheValid valNoRetAvoid vstD1Af76Cache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def vstMcGlueCache : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.leaf [(0x60013d54, 16), (0x60013d86, 12), (0x60013df4, 2)])
    (.leaf [(0x60013e68, 8), (0x60013e98, 8), (0x60013ec2, 5), (0x60013eee, 3)])) (.leaf none)
private theorem vstMcGlueCache_valid : FCacheValid p2AvoidAll vstMcGlueCache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def vstTailCache : FCache :=
  fCachePopTree valNoRetAvoid
    (.node
      (.node
        (.leaf [(0x60006d02, 16), (0x60006d24, 16), (0x60006d60, 16), (0x60006d96, 16),
          (0x60006dca, 16), (0x60006dfe, 8)])
        (.leaf [(0x60006eb6, 16), (0x60006eea, 16), (0x60006f24, 16), (0x60006f58, 14),
          (0x6000b0b2, 10), (0x6000b0f0, 6), (0x6000b150, 9)]))
      (.node
        (.leaf [(0x6000b18a, 4), (0x6000b1b2, 12), (0x60013d22, 16), (0x60013d44, 16),
          (0x60013d74, 16), (0x60013da6, 14)])
        (.leaf [(0x60013df4, 16), (0x60013e28, 12), (0x60013e5a, 1), (0x60013e68, 8),
          (0x60013e98, 16), (0x60013ece, 2), (0x60013eee, 3)])))
    (.leaf none)
private theorem vstTailCache_valid : FCacheValid valNoRetAvoid vstTailCache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private theorem sc1UartNz_ok (x : BitVec 32) :
    ((fRun valUartCache x (p2FMmio none) 5 16 (valUartInitNz 0x611f_f84c)).map fun s =>
      (s.pc == 0x6000_221c) && (s.regs.get 12 == 0x5001_f000)) = some true := rfl

private theorem sc1Av_chk :
    fPostCryptoCheck sc1PreEndFSnap sc1AvRegs sc1AvLo sc1AvHi
      0x611f_ea9c 0x611f_f42c 0x611f_f83c 0x611f_f8e0 [(2, 0x611f_f42c)] none = true := by decide
private theorem sc1PostDec_chk :
    fPostCryptoCheck sc1PreEndFSnap sc1PostDecRegs sc1PostDecLo sc1PostDecHi
      0x611f_ea9c 0x611f_f42c 0x611f_f83c 0x611f_f8e0
      [(2, 0x611f_f42c)] (some (3599, 1)) = true := by decide

private def fRunVia06a0 (cache : FCache) (x : BitVec 32) (f1 n1 f2 n2 : Nat)
    (s0 : FState) : Option FState := do
  let sa ← fRun cache x (p2FMmio none) f1 n1 s0
  if !(sa.pc == 0x6000_06a0 && sa.regs.get 10 == 0x603d_b000) then none
  fRun cache x (p2FMmio none) f2 n2 { sa with pc := 0x6000_06a4, dt := sa.dt + 1 }

private theorem sc1Tag0_ok (x : BitVec 32) : ((fRunVia06a0 sc1Tag0Cache x 9 200 9 165
    { sc1AvSnap with pc := 0x6000_ad74, dt := 0, regs := sc1AvSnap.regs.set 20 0 }).map fun s =>
  (s.pc == 0x6000_2202) && (s.regs.get 2 == 0x611f_f84c) && (s.regs.get 9 == 0x4004_2000) &&
  (s.regs.get 19 == 0x6100_0000) && (s.regs.get 20 == 1)) = some true := rfl
private def sc1MidRun (x : BitVec 32) : Option FState :=
  fRun sc1MidCache x (p2FMmio none) 10 477
    { sc1AvSnap with pc := 0x6000_ad78, dt := 0, regs := sc1AvSnap.regs.set 20 FUnk }
private theorem sc1Mid_ok (x : BitVec 32) : ((sc1MidRun x).map fun sMid =>
  (sMid.pc == 0x6000_ae36) &&
  ((fRunVia06a0 sc1TailCache x 6 31 9 165
      { sMid with dt := 0, regs := sMid.regs.set 20 0 }).map fun s =>
    (s.pc == 0x6000_2202) && (s.regs.get 2 == 0x611f_f84c) && (s.regs.get 9 == 0x4004_2000) &&
    (s.regs.get 19 == 0x6100_0000) && (s.regs.get 20 == 1)) == some true &&
  ((fRun sc1TailCache x (p2FMmio none) 12 1257
      { sMid with pc := 0x6000_ae3a, dt := 0, regs := sMid.regs.set 20 FUnk }).map fun s =>
    (s.pc == 0x6000_af76) && (s.regs.get 8 == 0x4002_b000) &&
    (s.regs.get 10 == 4)) == some true) = some true := rfl

private def sc1Vk0Run (x : BitVec 32) : Option FState :=
  fRun sc1Vk0Cache x (p2FMmio none) 2 1 sc1PostDecSnap
private theorem sc1Vk_ok (x : BitVec 32) :
    (((sc1Vk0Run x).bind fun s => fRun sc1Vk1Cache x (p2FMmio none) 11 856 s).map
      fun s => s.pc == 0x6000_ae9a) = some true := rfl

-- VERIFY_ST a0!=0 runs & checks
private def vstToD1Run (x : BitVec 32) : Option FState :=
  fRun vstToD1Cache x (p2FMmio none) 12 1637 { vstPostUSnap with pc := 0x6000_b5c8, dt := 0 }
private theorem vstToD1_ok (x : BitVec 32) :
    ((vstToD1Run x).map fun s =>
      fSnapCheckTree 0x6001_1232 1637 vstDec1Regs vstDec1Lo vstDec1Hi s) = some true := rfl
private theorem vstD1Pk1_chk :
    ((List.range 32).all fun i => fSramByte? 6 0x611f_c000 vstDec1Snap.sramHi (0x611f_f954 + i) ==
      some (UInt8.ofBitVec ((bao1xBoot0Pubkeys ⟨1, by decide⟩).pk.extractLsb' (8 * i) 8))) =
      true := by decide
private theorem vstD1Av_chk :
    fPostCryptoCheck vstDec1Snap vstD1AvRegs vstD1AvLo vstD1AvHi
      0x611f_ea9c 0x611f_f42c 0x611f_f83c 0x611f_f8e0 [(2, 0x611f_f42c)] none = true := by decide
private theorem vstD1Post_chk :
    fPostCryptoCheck vstDec1Snap vstD1PostRegs vstD1PostLo vstD1PostHi
      0x611f_ea9c 0x611f_f42c 0x611f_f83c 0x611f_f8e0
      [(2, 0x611f_f42c)] (some (3599, 1)) = true := by decide
private theorem vstD1Tag0_ok (x : BitVec 32) : ((fRunVia06a0 vstD1Tag0Cache x 9 200 9 165
    { vstD1AvSnap with pc := 0x6000_ad74, dt := 0, regs := vstD1AvSnap.regs.set 20 0 }).map fun s =>
  (s.pc == 0x6000_2202) && (s.regs.get 2 == 0x611f_f84c) && (s.regs.get 9 == 0x4004_2000) &&
  (s.regs.get 19 == 0x6100_0000) && (s.regs.get 20 == 1)) = some true := rfl
private def vstD1MidRun (x : BitVec 32) : Option FState :=
  fRun vstD1MidCache x (p2FMmio none) 10 477
    { vstD1AvSnap with pc := 0x6000_ad78, dt := 0, regs := vstD1AvSnap.regs.set 20 FUnk }
private theorem vstD1Mid_ok (x : BitVec 32) : ((vstD1MidRun x).map fun sMid =>
  (sMid.pc == 0x6000_ae36) &&
  ((fRunVia06a0 vstD1TailCache x 6 31 9 165
      { sMid with dt := 0, regs := sMid.regs.set 20 0 }).map fun s =>
    (s.pc == 0x6000_2202) && (s.regs.get 2 == 0x611f_f84c) && (s.regs.get 9 == 0x4004_2000) &&
    (s.regs.get 19 == 0x6100_0000) && (s.regs.get 20 == 1)) == some true &&
  ((fRun vstD1TailCache x (p2FMmio none) 12 1080
      { sMid with pc := 0x6000_ae3a, dt := 0, regs := sMid.regs.set 20 FUnk }).map fun s =>
    (s.pc == 0x6000_af76) && (s.regs.get 8 == 0x4002_b000) &&
    (s.regs.get 10 == 4)) == some true) = some true := rfl
private def vstD1Ret0Run (x : BitVec 32) : Option FState :=
  fRun vstD1Ret0Cache x (p2FMmio none) 2 1 vstD1PostSnap
private theorem vstD1Af76_ok (x : BitVec 32) :
    (((vstD1Ret0Run x).bind fun s => fRun vstD1Af76Cache x (p2FMmio none) 12 1559 s).map fun s =>
      fSnapCheckTree 0x6000_af76 1560 vstAf76Regs vstAf76Lo vstAf76Hi s) = some true := rfl
private def vstOpt1Run (x : BitVec 32) : Option (FState × List (BitVec 32 × BitVec 32)) :=
  fRunProt vstD1Af76Cache x (p2FMmio none) 0x611f_f5c4 0x611f_f684 true 2 1 vstAf76Snap []
private theorem vstOpt1_ok (x : BitVec 32) :
    ((vstOpt1Run x).map fun p => p.2 == [(HW_COMBOHASH_BASE + 0x14#32, 4#32)]) = some true := rfl
private theorem vstToMc_ok (x : BitVec 32) :
    (((vstOpt1Run x).bind fun p => fRun vstD1Af76Cache x (p2FMmio none) 9 214 p.1).map fun s =>
      fSnapCheckTree 0x6001_3eb4 215 vstMc0Regs vstMc0Lo vstMc0Hi s) = some true := rfl
private theorem vstMc30_ok (x : BitVec 32) :
    ((fSc1MemcpyIter vstMcGlueCache x (p2FMmio none) 0x611f_f5c4 0x611f_f684 30 vstMc0Snap).map
      fun s => fSnapCheckTree 0x6001_3eb4 20820 vstMc30Regs vstMc30Lo vstMc30Hi s) =
      some true := rfl
private theorem vstMc60_ok (x : BitVec 32) :
    ((fSc1MemcpyIter vstMcGlueCache x (p2FMmio none) 0x611f_f5c4 0x611f_f684 30 vstMc30Snap).map
      fun s => fSnapCheckTree 0x6001_3eb4 20820 vstMc60Regs vstMc60Lo vstMc60Hi s) =
      some true := rfl
private theorem vstMc90_ok (x : BitVec 32) :
    ((fSc1MemcpyIter vstMcGlueCache x (p2FMmio none) 0x611f_f5c4 0x611f_f684 30 vstMc60Snap).map
      fun s => fSnapCheckTree 0x6001_3eb4 20820 vstMc90Regs vstMc90Lo vstMc90Hi s) =
      some true := rfl
private theorem vstMc120_ok (x : BitVec 32) :
    ((fSc1MemcpyIter vstMcGlueCache x (p2FMmio none) 0x611f_f5c4 0x611f_f684 30 vstMc90Snap).map
      fun s => fSnapCheckTree 0x6001_3eb4 20820 vstMc120Regs vstMc120Lo vstMc120Hi s) =
      some true := rfl
private theorem vstMc150_ok (x : BitVec 32) :
    ((fSc1MemcpyIter vstMcGlueCache x (p2FMmio none) 0x611f_f5c4 0x611f_f684 30 vstMc120Snap).map
      fun s => fSnapCheckTree 0x6001_3eb4 20820 vstMc150Regs vstMc150Lo vstMc150Hi s) =
      some true := rfl
private theorem vstMc180_ok (x : BitVec 32) :
    ((fSc1MemcpyIter vstMcGlueCache x (p2FMmio none) 0x611f_f5c4 0x611f_f684 30 vstMc150Snap).map
      fun s => fSnapCheckTree 0x6001_3eb4 20820 vstMc180Regs vstMc180Lo vstMc180Hi s) =
      some true := rfl
private theorem vstTail1_ok (x : BitVec 32) :
    ((fRun vstTailCache x (p2FMmio none) 12 1416 vstMc180Snap).map fun s =>
      fSnapCheckTree 0x6000b18a 1416 vstTailMidRegs vstTailMidLo vstTailMidHi s) = some true := rfl
private theorem vstTail2_ok (x : BitVec 32) :
    ((fRun vstTailCache x (p2FMmio none) 12 1416 vstTailMidSnap).map fun s =>
      (s.pc == 0x6000_b1da) && (s.regs.get 8 == 0x4002_b000) &&
      (s.regs.get 10 == 4)) = some true := rfl

private theorem sc1_eval_req (env : MmioEnv 32) (s0 : MachineState 32) (t uCause : Nat)
    (log : List (MmioEvent 32))
    (req : Std.Rco (Kraken.AddressBound 32) → (Unit → Effects 32) → Effects 32)
    (a b : BitVec 32) (k : Unit → Effects 32)
    (hReq : req = Kraken.Effects.require_read_access ∨ req = Kraken.Effects.require_write_access) :
    evalEffectsMmio PrivMode.M env s0 t log (Kraken.require_access req a b k) uCause =
    evalEffectsMmio PrivMode.M env s0 t log (k ()) uCause := by
  unfold Kraken.require_access; dsimp only; split <;> (rcases hReq with rfl | rfl <;> rfl)

private theorem sc1_sw_noop_step (env : MmioEnv 32) {st : MmioState 32}
    (pc0 pc1 : BitVec 32) (rs2 rs1 : Reg) (imm : Int64) (base addr : BitVec 32)
    (hDec : boot0FetchDecode pc0 = some (4, ⟨.SW rs2 ⟨rs1, .int64 imm⟩⟩))
    (hPc0 : st.mach.pc = pc64 pc0)
    (hBase : st.mach.data.regs.get rs1 = base)
    (hVal : st.mach.data.regs.get rs2 = 0#32)
    (hAddr : base + imm.toBitVec.setWidth 32 = addr)
    (hAl : isAligned .W32 addr = true)
    (hLoad0 : Mem.loadInt st.mach.data.dmem addr 4 = some 0)
    (hStoreEq : Mem.storeInt st.mach.data.dmem addr 4 (0#32).toInt = st.mach.data.dmem)
    (hPcNxt : Int64.ofBitVec (BitVec.zeroExtend 64
      (BitVec.setWidth 32 (pc64 pc0).toBitVec + 4#32)) = pc64 pc1) :
    Boot0Step env st
      ⟨⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
        pc64 pc1⟩, st.mmioLog, st.tick + 1⟩ := by
  refine boot0Step_of_eval hPc0 hDec (fun uCause => ?_)
  unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
    MachineData.store
  dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]
  rw [hBase, hVal, hAddr, hAl]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [sc1_eval_req _ _ _ _ _ _ _ _ _ (Or.inr rfl), hLoad0]
  dsimp only [evalEffectsMmio, MemWidth.bytes]
  rw [BitVec.setWidth_eq, hStoreEq, hPcNxt]

private theorem sc1_step_06a0_noop (env : MmioEnv 32) {x : BitVec 32} {t0 : Nat}
    {s : FState} {st : MmioState 32}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 s st)
    (hPc : s.pc = 0x6000_06a0)
    (hA0 : s.regs.get 10 = 0x603d_b000) :
    ∃ st1 : MmioState 32,
      Boot0StepsAvoids env (fun p => valNoRetAvoid p = true) 1 st st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      FStateMatches t0 { s with pc := 0x6000_06a4, dt := s.dt + 1 } st1 := by
  have hDec : boot0FetchDecode 0x6000_06a0#32 = some (4, ⟨.SW .x0 ⟨.a0, .int64 (-1984)⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hPc0 : st.mach.pc = pc64 0x6000_06a0#32 := by rw [hM.2.1, hPc]
  have hA0Eq : st.mach.data.regs.get .a0 = 0x603d_b000#32 := by
    have h := hM.2.2.2.1 .a0 (by change s.regs.get 10 < FUnk; rw [hA0]; decide)
    change _ = BitVec.ofNat 32 (s.regs.get 10) at h; rw [hA0] at h; exact h
  have hAddr :
      (0x603d_b000#32 : BitVec 32) + ((-1984 : Int64).toBitVec.setWidth 32) = 0x603d_a840#32 := by
    decide
  have hGet0 : ∀ i < 4,
      st.mach.data.dmem.get? (0x603d_a840#32 + BitVec.ofNat 32 i) = some 0 := fun i hi => by
    have hOwc := hInv.2.2.2.1 (0x840 + i) (by omega)
    have hEqA :
        ONEWAY_START + BitVec.ofNat 32 (0x840 + i) = 0x603d_a840#32 + BitVec.ofNat 32 i := by
      rw [show (0x603d_a840#32 : BitVec 32) = ONEWAY_START + BitVec.ofNat 32 0x840 by decide,
          BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEqA] at hOwc
    have hz : realOwcByteAt (0x840 + i) = 0 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    rwa [hz] at hOwc
  have hLoad0 : Mem.loadInt st.mach.data.dmem 0x603d_a840#32 4 = some 0 := by
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
    simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil,
      List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
      hGet0 0 (by decide), hGet0 1 (by decide), hGet0 2 (by decide), hGet0 3 (by decide),
      id_eq, Option.bind_some, Option.map_some]
    rfl
  have hBaseN : (0x603d_a840#32 : BitVec 32).toNat = 0x603d_a840 := by decide
  have hStoreEq :
      Mem.storeInt st.mach.data.dmem 0x603d_a840#32 4 (0#32).toInt = st.mach.data.dmem := by
    apply Std.ExtHashMap.ext_getElem?; intro a
    change (Mem.storeInt st.mach.data.dmem 0x603d_a840#32 4 (0#32).toInt).get? a =
      st.mach.data.dmem.get? a
    rw [LeanQbe.T.mem_storeInt_def]
    have hBytes : Int.toBytes 4 (0#32).toInt = [0, 0, 0, 0] := by decide
    rw [hBytes]
    by_cases hIn : 0x603d_a840 ≤ a.toNat ∧ a.toNat < 0x603d_a844
    · have hA : a = 0x603d_a840#32 + BitVec.ofNat 32 (a.toNat - 0x603d_a840) := by
        apply BitVec.eq_of_toNat_eq
        rw [bv32_add_ofNat_toNat (by rw [hBaseN]; omega), hBaseN]; omega
      have hLen : ([0, 0, 0, 0] : List UInt8).length = 4 := rfl
      rw [hA, storeBytes_get?_inside (by decide) (by rw [hLen]; omega),
        hGet0 (a.toNat - 0x603d_a840) (by omega)]
      have hCase : a.toNat - 0x603d_a840 = 0 ∨ a.toNat - 0x603d_a840 = 1 ∨
          a.toNat - 0x603d_a840 = 2 ∨ a.toNat - 0x603d_a840 = 3 := by omega
      rcases hCase with h | h | h | h <;> simp [h]
    · exact storeBytes_get?_outside (by decide) fun idx hidx heq => by
        simp only [List.length_cons, List.length_nil] at hidx
        have hN := congrArg BitVec.toNat heq
        rw [bv32_add_ofNat_toNat (by rw [hBaseN]; omega), hBaseN] at hN; omega
  let d1 : MachineData 32 :=
    { st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
  let st1 : MmioState 32 := ⟨⟨d1, pc64 0x6000_06a4#32⟩, st.mmioLog, st.tick + 1⟩
  have hStep : Boot0Step env st st1 :=
    sc1_sw_noop_step env 0x6000_06a0#32 0x6000_06a4#32 .x0 .a0 (-1984) 0x603d_b000#32
      0x603d_a840#32 hDec hPc0 hA0Eq (regFile_get_x0 _) hAddr (by decide) hLoad0 hStoreEq
      (by decide)
  refine ⟨st1, ⟨.step hStep (.refl (cfg := bao1xCfg) _), fun j hj sj hSj => ?_⟩, hInv,
    ⟨show 0x6000_06a4 < FUnk by decide, rfl, by dsimp only [st1]; have := hM.2.2.1; omega,
      hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2⟩⟩
  cases j with
  | zero =>
    rw [MmioByteSteps.deterministic hSj (.refl (cfg := bao1xCfg) _)]
    unfold pc32; rw [hPc0, pc32_pc64]; decide
  | succ _ => omega

private theorem fRunVia06a0_sound (env : MmioEnv 32) {x : BitVec 32} {t0 f1 n1 f2 n2 : Nat}
    {cache : FCache} {s0 sEnd : FState} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hVal : FCacheValid valNoRetAvoid cache)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM : FStateMatches t0 s0 st0)
    (hRun : fRunVia06a0 cache x f1 n1 f2 n2 s0 = some sEnd) :
    ∃ stEnd, Boot0StepsAvoids env (fun p => valNoRetAvoid p = true) (n1 + 1 + n2) st0 stEnd ∧
      FiveCoreRealMemInv x stEnd.mach.data.dmem ∧ FStateMatches t0 sEnd stEnd := by
  unfold fRunVia06a0 at hRun
  cases h1 : fRun cache x (p2FMmio none) f1 n1 s0 with
  | none => rw [h1] at hRun; cases hRun
  | some sa =>
    rw [h1] at hRun; dsimp only [Bind.bind, Option.bind] at hRun
    cases hc : (sa.pc == 0x6000_06a0 && sa.regs.get 10 == 0x603d_b000) with
    | false => rw [hc] at hRun; cases hRun
    | true =>
      rw [hc] at hRun; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRun
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hEnv := p2FMmio_none_agrees env t0 hNd
      obtain ⟨sta, hBa, hInva, _, _, _, hMa⟩ := fRun_sound env f1 n1 hVal hEnv hInv hM h1
      obtain ⟨sta1, hBa1, hInva1, hMa1⟩ := sc1_step_06a0_noop env hInva hMa hc.1 hc.2
      obtain ⟨stEnd, hB2, hInv2, _, _, _, hM2⟩ := fRun_sound env f2 n2 hVal hEnv hInva1 hMa1 hRun
      exact ⟨stEnd, boot0StepsAvoids_trans (boot0StepsAvoids_trans hBa hBa1) hB2, hInv2, hM2⟩

private theorem sc1_decomp_noRev_core (env : MmioEnv 32) {x : BitVec 32} {stAv : MmioState 32}
    {sAv : FState} {fT0a nT0a fT0b nT0b fMid nMid fAezA nAezA fAezB nAezB fAenz nAenz : Nat}
    {cT0 cMid cTail : FCache}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x stAv.mach.data.dmem)
    (hMAv : FStateMatches stAv.tick sAv stAv)
    (hPcAv : sAv.pc = 0x6000_ad70)
    (hSp : sAv.regs.get 2 = 0x611f_f42c)
    (hCT0 : FCacheValid valNoRetAvoid cT0)
    (hCMid : FCacheValid valNoRetAvoid cMid)
    (hCTail : FCacheValid valNoRetAvoid cTail)
    (hT0Ok : ((fRunVia06a0 cT0 x fT0a nT0a fT0b nT0b
      { sAv with pc := 0x6000_ad74, dt := 0, regs := sAv.regs.set 20 0 }).map fun s =>
      (s.pc == 0x6000_2202) && (s.regs.get 2 == 0x611f_f84c) && (s.regs.get 9 == 0x4004_2000) &&
      (s.regs.get 19 == 0x6100_0000) && (s.regs.get 20 == 1)) = some true)
    (hMidOk : ∃ sMid, fRun cMid x (p2FMmio none) fMid nMid
      { sAv with pc := 0x6000_ad78, dt := 0, regs := sAv.regs.set 20 FUnk } = some sMid ∧
      sMid.pc = 0x6000_ae36 ∧
      ((fRunVia06a0 cTail x fAezA nAezA fAezB nAezB
        { sMid with dt := 0, regs := sMid.regs.set 20 0 }).map fun s =>
        (s.pc == 0x6000_2202) && (s.regs.get 2 == 0x611f_f84c) && (s.regs.get 9 == 0x4004_2000) &&
        (s.regs.get 19 == 0x6100_0000) && (s.regs.get 20 == 1)) = some true ∧
      ((fRun cTail x (p2FMmio none) fAenz nAenz
        { sMid with pc := 0x6000_ae3a, dt := 0, regs := sMid.regs.set 20 FUnk }).map fun s =>
        (s.pc == 0x6000_af76) && (s.regs.get 8 == 0x4002_b000) &&
        (s.regs.get 10 == 4)) = some true)
    (hUartNz : ((fRun valUartCache x (p2FMmio none) 5 16 (valUartInitNz 0x611f_f84c)).map fun s =>
      (s.pc == 0x6000_221c) && (s.regs.get 12 == 0x5001_f000)) = some true) :
    ∀ m ≥ 1, ∀ s2, Boot0Steps env m stAv s2 → s2.mach.pc = pc64 0x6000_ad70#32 →
      s2.mmioLog ≠ stAv.mmioLog := by
  have hDecLw : boot0FetchDecode 0x6000_ad70#32 = some (4, ⟨.LW .s4 ⟨.sp, .int64 1040⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDecBeq1 : boot0FetchDecode 0x6000_ad74#32 = some (4, ⟨.BEQ .s4 .x0 (.int64 158)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDecBeq2 : boot0FetchDecode 0x6000_ae36#32 = some (4, ⟨.BEQ .s4 .x0 (.int64 3304)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDecSw : boot0FetchDecode 0x6000_af76#32 = some (2, ⟨.SW .a0 ⟨.s0, .int64 20⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hSp' : sAv.regs.get Reg.sp.toFin.val = 0x611f_f42c := hSp
  have hI1040 : ((1040 : Int64).toBitVec.setWidth 32).toNat = 1040 := rfl
  obtain ⟨st1, v, hB1, _, hL1, hInv1, _, _, hRd1, hM1U, hM1Z⟩ :=
    p2_step_lw_sram_any env (avoidP := fun _ => True) 0x6000_ad70#32 .s4 .sp 1040
      hDecLw trivial hInv hMAv hPcAv (by rw [hSp']; decide)
      (by rw [hSp', hI1040]; decide) (by rw [hSp', hI1040]; decide)
  have hS4Idx : Reg.s4.toFin.val = 20 := by decide
  have hPc74 : ((0x6000_ad70#32 : BitVec 32).toNat + 4) % FUnk = 0x6000_ad74 := by decide
  have hS0ToNe : ∀ {m : Nat} {a b : MmioState 32},
      Boot0StepsAvoids env (fun p => valNoRetAvoid p = true) m a b →
      Boot0StepsAvoids env (fun p => p ≠ 0x6000_ad70#32) m a b := fun h =>
    ⟨h.1, fun j hj sj hSj => by
      have hp := h.2 j hj sj hSj; unfold valNoRetAvoid at hp
      simp only [Bool.and_eq_true, bne_iff_ne] at hp; exact hp.1.1.2⟩
  have hLogHit1 : ∀ (k : Nat) (stE : MmioState 32),
      Boot0StepsAvoids env (fun p => p ≠ 0x6000_ad70#32) k st1 stE →
      stE.mmioLog.length > stAv.mmioLog.length →
      ∀ m ≥ 1, ∀ s2, Boot0Steps env m stAv s2 → s2.mach.pc = pc64 0x6000_ad70#32 →
        s2.mmioLog ≠ stAv.mmioLog := by
    intro k stE hAv hLen m hm s2 hS2 hPc2 hLEq
    by_cases hLt : m - 1 < k
    · exact hAv.2 (m - 1) hLt s2 (boot0Steps_suffix_of_le hB1.1 hS2 (by omega))
        (by unfold pc32; rw [hPc2, pc32_pc64])
    · obtain ⟨p, hp⟩ := MmioByteSteps.log_extends
        (boot0Steps_suffix_of_le (boot0Steps_trans hB1.1 hAv.1) hS2 (by omega))
      have h1 := congrArg List.length (hLEq.symm.trans hp); rw [List.length_append] at h1; omega
  by_cases hv : v = 0#32
  · have hM1' : FStateMatches st1.tick
        { sAv with pc := 0x6000_ad74, dt := 0, regs := sAv.regs.set 20 0 } st1 := by
      have h1 := hM1Z hv
      exact ⟨show 0x6000_ad74 < FUnk by decide, by rw [h1.2.1, hPc74], (Nat.add_zero _).symm,
        by simpa only [hS4Idx] using h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2⟩
    cases hr0 : fRunVia06a0 cT0 x fT0a nT0a fT0b nT0b
        { sAv with pc := 0x6000_ad74, dt := 0, regs := sAv.regs.set 20 0 } with
    | none => rw [hr0] at hT0Ok; cases hT0Ok
    | some sU =>
      rw [hr0] at hT0Ok
      simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at hT0Ok
      obtain ⟨stU, hBU, hInvU, hMU⟩ := fRunVia06a0_sound env hNd hCT0 hInv1 hM1' hr0
      obtain ⟨nU, stHit, _, hBHit, hLU⟩ := val_uart_putc_hits_mmio env 0x611f_f84c hNd hInvU hMU
        hT0Ok.1.1.1.1 hT0Ok.1.1.1.2 (by decide) hT0Ok.1.1.2 hT0Ok.1.2 hT0Ok.2 hUartNz
      obtain ⟨pU, hpU⟩ := MmioByteSteps.log_extends hBU.1
      exact hLogHit1 _ stHit (boot0StepsAvoids_trans (hS0ToNe hBU) (hS0ToNe hBHit))
        (by rw [← hL1]; rw [hpU] at hLU; simp at hLU; omega)
  · have hM1U' : FStateMatches st1.tick
        { sAv with pc := 0x6000_ad74, dt := 0, regs := sAv.regs.set 20 FUnk } st1 :=
      ⟨show 0x6000_ad74 < FUnk by decide, by rw [hM1U.2.1, hPc74], (Nat.add_zero _).symm,
        by simpa only [hS4Idx] using hM1U.2.2.2.1, hM1U.2.2.2.2.1, hM1U.2.2.2.2.2⟩
    have hS4Ne : st1.mach.data.regs.get .s4 ≠ 0#32 := by rw [hRd1 (by decide)]; exact hv
    obtain ⟨stNe1, hBNe1, _, _, hL2, hInvNe1, _, _, hMNe10⟩ :=
      p2_step_beq_x0_ne env (avoidP := fun p => p ≠ 0x6000_ad70#32) 0x6000_ad74#32 .s4 158
        hDecBeq1 (by decide) hInv1 hM1U' rfl hS4Ne
    have hPc78 : ((0x6000_ad74#32 : BitVec 32).toNat + 4) % FUnk = 0x6000_ad78 := by decide
    have hMNe1 : FStateMatches stNe1.tick
        { sAv with pc := 0x6000_ad78, dt := 0, regs := sAv.regs.set 20 FUnk } stNe1 :=
      ⟨show 0x6000_ad78 < FUnk by decide, by rw [hMNe10.2.1, hPc78], (Nat.add_zero _).symm,
        hMNe10.2.2.2.1, hMNe10.2.2.2.2.1, hMNe10.2.2.2.2.2⟩
    rcases hMidOk with ⟨sMid, hrMid, hPcMid, hAezOk, hAenzOk⟩
    obtain ⟨stMid, hBMid, hInvMid, _, _, _, hMMid⟩ :=
      fRun_sound env fMid nMid hCMid (p2FMmio_none_agrees env stNe1.tick hNd) hInvNe1 hMNe1 hrMid
    obtain ⟨pMid, hpMid⟩ := MmioByteSteps.log_extends hBMid.1
    by_cases hv2 : stMid.mach.data.regs.get .s4 = 0#32
    · have hMMidZ : FStateMatches stMid.tick
          { sMid with dt := 0, regs := sMid.regs.set 20 0 } stMid := by
        refine ⟨hMMid.1, hMMid.2.1, (Nat.add_zero _).symm, fun r hlt => ?_,
          hMMid.2.2.2.2.1, hMMid.2.2.2.2.2⟩
        rw [fr32_get_set _ 20 r.toFin.val 0 (by decide) r.toFin.isLt] at hlt ⊢
        by_cases h0 : r.toFin.val = 0
        · have hrx : r = .x0 := Reg.toFin_inj.mp (Fin.ext h0)
          subst hrx; simp only [h0, ↓reduceIte]; exact regFile_get_x0 _
        · simp only [h0, ↓reduceIte] at hlt ⊢
          by_cases h20 : r.toFin.val = 20
          · have hrx : r = .s4 := Reg.toFin_inj.mp (Fin.ext h20)
            subst hrx; simp only [h20, ↓reduceIte]; exact hv2
          · simp only [h20, ↓reduceIte] at hlt ⊢; exact hMMid.2.2.2.1 r hlt
      cases hrAez : fRunVia06a0 cTail x fAezA nAezA fAezB nAezB
          { sMid with dt := 0, regs := sMid.regs.set 20 0 } with
      | none => rw [hrAez] at hAezOk; cases hAezOk
      | some sU =>
        rw [hrAez] at hAezOk
        simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at hAezOk
        obtain ⟨stU, hBU, hInvU, hMU⟩ := fRunVia06a0_sound env hNd hCTail hInvMid hMMidZ hrAez
        obtain ⟨nU, stHit, _, hBHit, hLU⟩ := val_uart_putc_hits_mmio env 0x611f_f84c hNd hInvU hMU
          hAezOk.1.1.1.1 hAezOk.1.1.1.2 (by decide) hAezOk.1.1.2 hAezOk.1.2 hAezOk.2 hUartNz
        have hBAll := boot0StepsAvoids_trans hBNe1
          (boot0StepsAvoids_trans (hS0ToNe hBMid)
            (boot0StepsAvoids_trans (hS0ToNe hBU) (hS0ToNe hBHit)))
        obtain ⟨pU, hpU⟩ := MmioByteSteps.log_extends hBU.1
        exact hLogHit1 _ stHit hBAll (by rw [hpU, hpMid, hL2, hL1] at hLU; simp at hLU; omega)
    · obtain ⟨stNe2, hBNe2, _, _, hL4, hInvNe2, _, _, hMNe20⟩ :=
        p2_step_beq_x0_ne env (avoidP := fun p => p ≠ 0x6000_ad70#32) 0x6000_ae36#32 .s4 3304
          hDecBeq2 (by decide) hInvMid hMMid hPcMid hv2
      have hPc3a : ((0x6000_ae36#32 : BitVec 32).toNat + 4) % FUnk = 0x6000_ae3a := by decide
      have hMNe2 : FStateMatches stNe2.tick
          { sMid with pc := 0x6000_ae3a, dt := 0, regs := sMid.regs.set 20 FUnk } stNe2 := by
        refine ⟨show 0x6000_ae3a < FUnk by decide, by rw [hMNe20.2.1, hPc3a],
          (Nat.add_zero _).symm, fun r hlt => ?_, hMNe20.2.2.2.2.1, hMNe20.2.2.2.2.2⟩
        rw [fr32_get_set _ 20 r.toFin.val FUnk (by decide) r.toFin.isLt] at hlt ⊢
        by_cases h0 : r.toFin.val = 0
        · have hrx : r = .x0 := Reg.toFin_inj.mp (Fin.ext h0)
          subst hrx; simp only [h0, ↓reduceIte]; exact regFile_get_x0 _
        · simp only [h0, ↓reduceIte] at hlt ⊢
          by_cases h20 : r.toFin.val = 20
          · simp only [h20, ↓reduceIte] at hlt; omega
          · simp only [h20, ↓reduceIte] at hlt ⊢; exact hMNe20.2.2.2.1 r hlt
      cases hrAenz : fRun cTail x (p2FMmio none) fAenz nAenz
          { sMid with pc := 0x6000_ae3a, dt := 0, regs := sMid.regs.set 20 FUnk } with
      | none => rw [hrAenz] at hAenzOk; cases hAenzOk
      | some sSw =>
        rw [hrAenz] at hAenzOk
        simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at hAenzOk
        obtain ⟨stSw, hBSw, hInvSw, _, _, _, hMSw⟩ :=
          fRun_sound env fAenz nAenz hCTail
            (p2FMmio_none_agrees env stNe2.tick hNd) hInvNe2 hMNe2 hrAenz
        have hI20 : ((20 : Int64).toBitVec.setWidth 32).toNat = 20 := rfl
        have hS0E : sSw.regs.get Reg.s0.toFin.val = 0x4002_b000 := hAenzOk.1.2
        have hA0E : sSw.regs.get Reg.a0.toFin.val = 4 := hAenzOk.2
        obtain ⟨stHit, hBHit, hLHit⟩ :=
          p2_step_mmio_sw_log env (avoidP := fun p => p ≠ 0x6000_ad70#32) 0x6000_af76#32
            .a0 .s0 20 hDecSw (by decide) hInvSw hMSw hAenzOk.1.1 (by rw [hS0E]; decide)
            (by rw [hA0E]; decide) (by rw [hS0E, hI20]; decide) (by rw [hS0E, hI20]; decide)
        have hBAll := boot0StepsAvoids_trans hBNe1 (boot0StepsAvoids_trans (hS0ToNe hBMid)
          (boot0StepsAvoids_trans hBNe2 (boot0StepsAvoids_trans (hS0ToNe hBSw) hBHit)))
        obtain ⟨pSw, hpSw⟩ := MmioByteSteps.log_extends hBSw.1
        exact hLogHit1 _ stHit hBAll (by rw [hLHit, hpSw, hL4, hpMid, hL2, hL1]; simp; omega)

private theorem vst_countOpt2_cons (t : List (MmioEvent 32)) :
    countOpt2Ifstart (MmioEvent.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 :: t) =
      countOpt2Ifstart t + 1 := by
  unfold countOpt2Ifstart
  rw [List.countP_cons, ite_eq_left (by decide)]

private theorem vst_countOpt2_pos_of_mem {l : List (MmioEvent 32)}
    (h : MmioEvent.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 ∈ l) :
    countOpt2Ifstart l ≥ 1 := by
  unfold countOpt2Ifstart
  exact List.countP_pos_iff.mpr ⟨_, h, by decide⟩

private theorem vst_mc30_step (env : MmioEnv 32) {x : BitVec 32} {st0 : MmioState 32}
    {sIn : FState} {rOut lOut hOut : FChunks (Nat × Nat)}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM : FStateMatches st0.tick sIn st0)
    (hReg : rOut.all (fun p => decide (p.1 < 32)) = true)
    (hLo : lOut.all (fun p => decide (p.1 < 4 ^ 7)) = true)
    (hHi : hOut.all (fun p => decide (p.1 < 4 ^ 6)) = true)
    (hOk : ((fSc1MemcpyIter vstMcGlueCache x (p2FMmio none) 0x611f_f5c4 0x611f_f684 30 sIn).map
      fun s => fSnapCheckTree 0x6001_3eb4 20820 rOut lOut hOut s) = some true) :
    ∃ st1, Boot0StepsAvoids env (fun p => p ≠ 0x6000_b5c4#32) 20820 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      FStateMatches st1.tick (mkFSnapTree 0x6001_3eb4 0 rOut lOut hOut) st1 := by
  cases hr : fSc1MemcpyIter vstMcGlueCache x (p2FMmio none) 0x611f_f5c4 0x611f_f684 30 sIn with
  | none => rw [hr] at hOk; cases hOk
  | some s1 =>
    rw [hr] at hOk; simp only [Option.map_some, Option.some.injEq] at hOk
    obtain ⟨st1, hB1, hInv1, _, _, _, hM1, _⟩ :=
      fSc1MemcpyIter_sound env vstMcGlueCache_valid (p2FMmio_none_agrees env st0.tick hNd)
        (by decide) (by decide) (by decide) (by decide) (by decide) 30 hInv hM hr
    have hM1' := fSnapCheckTree_sound hReg hLo hHi hM1 hOk
    refine ⟨st1, ⟨hB1.1, fun j hj sj hSj => ?_⟩, hInv1,
      ⟨hM1'.1, hM1'.2.1, (Nat.add_zero _).symm, hM1'.2.2.2.1, hM1'.2.2.2.2.1, hM1'.2.2.2.2.2⟩⟩
    have hAv := hB1.2 j hj sj hSj; unfold p2AvoidAll at hAv
    simp only [Bool.and_eq_true, bne_iff_ne] at hAv
    exact hAv.1.2

public section

/-- **1. Unconditional `DECOMP_sc1` `hNoRev` Closure (`<= std3`):** -/
theorem sc1_decomp_noRev (env : MmioEnv 32) {x : BitVec 32} {stDecomp stAv : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hM : FStateMatches 0 sc1PreEndFSnap stDecomp)
    (hPcAv : stAv.mach.pc = pc64 0x6000_ad70#32)
    (hLAv : stAv.mmioLog = stDecomp.mmioLog)
    (hSpAv : stAv.mach.data.regs.get .sp = 0x611f_f42c#32)
    (hCalAv : ∀ r ∈ rvCalleeSaved, stAv.mach.data.regs.get r = stDecomp.mach.data.regs.get r)
    (hMemAv : ∀ a : BitVec 32,
      (a.toNat < 0x611f_ea9c ∨ (0x611f_f42c ≤ a.toNat ∧ a.toNat < 0x611f_f83c) ∨
        0x611f_f8e0 ≤ a.toNat) →
      stAv.mach.data.dmem.get? a = stDecomp.mach.data.dmem.get? a)
    (hInvAv : FiveCoreRealMemInv x stAv.mach.data.dmem) :
    ∀ m ≥ 1, ∀ s2, Boot0Steps env m stAv s2 → s2.mach.pc = pc64 0x6000_ad70#32 →
      s2.mmioLog ≠ stDecomp.mmioLog := by
  have hMAv : FStateMatches stAv.tick sc1AvSnap stAv :=
    fPostCryptoCheck_sound (by decide) hPcAv hM hCalAv (fun a h1 h2 => hMemAv a (by omega))
      (fun q hq r hr => by
        simp only [List.mem_singleton] at hq; subst hq
        have : r = .sp := Reg.toFin_inj.mp (Fin.ext hr); subst this; exact hSpAv)
      (fun _ h => by cases h) sc1Av_chk
  have hMid := sc1Mid_ok x
  cases hRM : sc1MidRun x with
  | none => rw [hRM] at hMid; cases hMid
  | some sMid =>
    rw [hRM] at hMid
    simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at hMid
    have hNR := sc1_decomp_noRev_core env hNd hInvAv hMAv rfl (by decide)
      sc1Tag0Cache_valid sc1MidCache_valid sc1TailCache_valid (sc1Tag0_ok x)
      ⟨sMid, hRM, hMid.1.1, hMid.1.2, hMid.2⟩ (sc1UartNz_ok x)
    intro m hm s2 hS2 hPc2; rw [← hLAv]; exact hNR m hm s2 hS2 hPc2

/-- **2. `val_copy_vk(sc1)` `ValSafePc` Avoidance (`<= std3`):** -/
theorem sc1_vk_safe (env : MmioEnv 32) {x : BitVec 32} {stDecomp stVk0 stAfterVk : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hM : FStateMatches 0 sc1PreEndFSnap stDecomp)
    (hInvVk : FiveCoreRealMemInv x stVk0.mach.data.dmem)
    (hPcVk : stVk0.mach.pc = pc64 0x6000_ad70#32)
    (hSpVk : stVk0.mach.data.regs.get .sp = 0x611f_f42c#32)
    (hCalVk : ∀ r ∈ rvCalleeSaved, stVk0.mach.data.regs.get r = stDecomp.mach.data.regs.get r)
    (hMemVk : ∀ a : BitVec 32,
      (a.toNat < 0x611f_ea9c ∨ (0x611f_f42c ≤ a.toNat ∧ a.toNat < 0x611f_f83c) ∨
        0x611f_f8e0 ≤ a.toNat) →
      stVk0.mach.data.dmem.get? a = stDecomp.mach.data.dmem.get? a)
    (hTagVk : Mem.loadInt stVk0.mach.data.dmem 0x611f_f83c#32 4 = some 1)
    (hBVk : Boot0Steps env 857 stVk0 stAfterVk) :
    Boot0StepsAvoids env ValSafePc 857 stVk0 stAfterVk := by
  have hMVk0 : FStateMatches stVk0.tick sc1PostDecSnap stVk0 :=
    fPostCryptoCheck_sound (by decide) hPcVk hM hCalVk (fun a h1 h2 => hMemVk a (by omega))
      (fun q hq r hr => by
        simp only [List.mem_singleton] at hq; subst hq
        have : r = .sp := Reg.toFin_inj.mp (Fin.ext hr); subst this; exact hSpVk)
      (fun q hq => by
        rcases q with ⟨idx, val⟩; have hEq := Option.some.inj hq
        have hi : 3599 = idx := (Prod.mk.inj hEq).1
        have hv : 1 = val := (Prod.mk.inj hEq).2
        subst hi; subst hv; exact hTagVk)
      sc1PostDec_chk
  have hOk := sc1Vk_ok x
  cases h0 : sc1Vk0Run x with
  | none => rw [h0] at hOk; cases hOk
  | some s0 =>
    rw [h0, Option.bind_some] at hOk
    cases h1 : fRun sc1Vk1Cache x (p2FMmio none) 11 856 s0 with
    | none => rw [h1] at hOk; cases hOk
    | some s1 =>
      have hEnv := p2FMmio_none_agrees env stVk0.tick hNd
      obtain ⟨st1, hB0, hInv1, _, _, _, hM1⟩ :=
        fRun_sound env 2 1 sc1Vk0Cache_valid hEnv hInvVk hMVk0 h0
      obtain ⟨st2, hB1, _, _, _, _, _⟩ :=
        fRun_sound env 11 856 sc1Vk1Cache_valid hEnv hInv1 hM1 h1
      have hB0Safe : Boot0StepsAvoids env ValSafePc 1 stVk0 st1 :=
        ⟨hB0.1, fun j hj sj hSj => by
          have hAv := hB0.2 j hj sj hSj; unfold p2AvoidExcept at hAv
          simp only [Bool.or_eq_true, beq_iff_eq] at hAv
          rcases hAv with hEq | hP2
          · rw [hEq]; exact ⟨by decide, by decide, by decide⟩
          · exact valSafePc_of_p2AvoidAll hP2⟩
      have hBAll := boot0StepsAvoids_trans hB0Safe (valSafePc_of_boot0StepsAvoids_p2 hB1)
      have hEqS : st2 = stAfterVk := MmioByteSteps.deterministic hBAll.1 hBVk
      exact hEqS ▸ hBAll

/-- **3. Unconditional `VERIFY_ST` `a0 = 0#32` Closure (`<= std3`):** -/
theorem sc1_verify_st_a0_zero (env : MmioEnv 32) {x : BitVec 32}
    {stVerifySt stPostSt : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x stPostSt.mach.data.dmem)
    (hMPostU : FStateMatches stPostSt.tick vstPostUSnap stPostSt)
    (hLogExt : ∃ pfx0, stPostSt.mmioLog = pfx0 ++ stVerifySt.mmioLog)
    (hA0VSt : (∀ m ≥ 1, ∀ s2, Boot0Steps env m stPostSt s2 → s2.mach.pc = pc64 0x6000_b5c4#32 →
      ¬(∃ pfx, s2.mmioLog = pfx ++ stVerifySt.mmioLog ∧
        (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 16)))) →
      stPostSt.mach.data.regs.get .a0 = 0#32) :
    stPostSt.mach.data.regs.get .a0 = 0#32 := by
  by_cases hZ : stPostSt.mach.data.regs.get .a0 = 0#32
  · exact hZ
  · exfalso
    have hDecBeq : boot0FetchDecode 0x6000_b5c4#32 = some (4, ⟨.BEQ .a0 .x0 (.int64 1410)⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have hDecSw : boot0FetchDecode 0x6000_b1da#32 = some (2, ⟨.SW .a0 ⟨.s0, .int64 20⟩⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    obtain ⟨stNe, hBNe, _, _, hLNe, hInvNe, _, _, hMNe0⟩ :=
      p2_step_beq_x0_ne env (avoidP := fun _ => True) 0x6000_b5c4#32 .a0 1410 hDecBeq trivial
        hInv hMPostU rfl hZ
    have hMNe : FStateMatches stNe.tick { vstPostUSnap with pc := 0x6000_b5c8, dt := 0 } stNe :=
      ⟨by decide, by rw [hMNe0.2.1]; decide, (Nat.add_zero _).symm,
        hMNe0.2.2.2.1, hMNe0.2.2.2.2.1, hMNe0.2.2.2.2.2⟩
    have hOk1 := vstToD1_ok x
    cases hr1 : vstToD1Run x with
    | none => rw [hr1] at hOk1; cases hOk1
    | some s1 =>
      rw [hr1] at hOk1; simp only [Option.map_some, Option.some.injEq] at hOk1
      obtain ⟨stD1, hBD1, hInvD1, _, _, _, hMD10⟩ :=
        fRun_sound env 12 1637 vstToD1Cache_valid
          (p2FMmio_none_agrees env stNe.tick hNd) hInvNe hMNe hr1
      have hMD11 := fSnapCheckTree_sound (by decide) (by decide) (by decide) hMD10 hOk1
      have hMD1 : FStateMatches stD1.tick vstDec1Snap stD1 :=
        ⟨hMD11.1, hMD11.2.1, (Nat.add_zero _).symm,
          hMD11.2.2.2.1, hMD11.2.2.2.2.1, hMD11.2.2.2.2.2⟩
      have hPk1 := p2_memLoadPk32_of_fState ⟨1, by decide⟩ hMD1 vstD1Pk1_chk
      obtain ⟨nDec1, stD1Ret, _, _, hLD1, _, hInvD1Ret, _, hPcD1Ret, hSpD1Ret,
          hCalD1, hMemD1, hTagD1, _, _, hAvD1Fn⟩ :=
        fiveCore_decomp_exec env ⟨1, by decide⟩ stD1 hInvD1
          (by rw [hMD1.2.1]; decide) (hMD1.2.2.2.1 .sp (by decide)) (hMD1.2.2.2.1 .ra (by decide))
          (hMD1.2.2.2.1 .a0 (by decide)) (hMD1.2.2.2.1 .a1 (by decide)) hPk1
      have hBD1Av : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) nDec1 stD1 stD1Ret := by
        refine hAvD1Fn fun stAv hPcAv hLAv hSpAv hCalAv hMemAv hInvAv => ?_
        have hMAv : FStateMatches stAv.tick vstD1AvSnap stAv :=
          fPostCryptoCheck_sound (by decide) hPcAv hMD1 hCalAv (fun a h1 h2 => hMemAv a (by omega))
            (fun q hq r hr => by
              simp only [List.mem_singleton] at hq; subst hq
              have : r = .sp := Reg.toFin_inj.mp (Fin.ext hr); subst this; exact hSpAv)
            (fun _ h => by cases h) vstD1Av_chk
        have hMid := vstD1Mid_ok x
        cases hRM : vstD1MidRun x with
        | none => rw [hRM] at hMid; cases hMid
        | some sMid =>
          rw [hRM] at hMid
          simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at hMid
          have hNR := sc1_decomp_noRev_core env hNd hInvAv hMAv rfl (by decide)
            vstD1Tag0Cache_valid vstD1MidCache_valid vstD1TailCache_valid (vstD1Tag0_ok x)
            ⟨sMid, hRM, hMid.1.1, hMid.1.2, hMid.2⟩ (sc1UartNz_ok x)
          intro m hm sx hSx hPcX; rw [← hLAv]; exact hNR m hm sx hSx hPcX
      have hMD1Post : FStateMatches stD1Ret.tick vstD1PostSnap stD1Ret :=
        fPostCryptoCheck_sound (by decide) hPcD1Ret hMD1 hCalD1
          (fun a h1 h2 => hMemD1 a (by omega))
          (fun q hq r hr => by
            simp only [List.mem_singleton] at hq; subst hq
            have : r = .sp := Reg.toFin_inj.mp (Fin.ext hr); subst this; exact hSpD1Ret)
          (fun q hq => by
            rcases q with ⟨idx, val⟩; have hEq := Option.some.inj hq
            have hi : 3599 = idx := (Prod.mk.inj hEq).1
            have hv : 1 = val := (Prod.mk.inj hEq).2
            subst hi; subst hv; exact hTagD1)
          vstD1Post_chk
      have hOk2 := vstD1Af76_ok x
      cases hr20 : vstD1Ret0Run x with
      | none => rw [hr20] at hOk2; cases hOk2
      | some s20 =>
        rw [hr20, Option.bind_some] at hOk2
        cases hr21 : fRun vstD1Af76Cache x (p2FMmio none) 12 1559 s20 with
        | none => rw [hr21] at hOk2; cases hOk2
        | some s21 =>
          rw [hr21] at hOk2; simp only [Option.map_some, Option.some.injEq] at hOk2
          have hEnvR := p2FMmio_none_agrees env stD1Ret.tick hNd
          obtain ⟨stR0, hBR0, hInvR0, _, _, _, hMR0⟩ :=
            fRun_sound env 2 1 vstD1Ret0Cache_valid hEnvR hInvD1Ret hMD1Post hr20
          obtain ⟨stAf76, hBAf76, hInvAf76, _, _, _, hMAf760⟩ :=
            fRun_sound env 12 1559 vstD1Af76Cache_valid hEnvR hInvR0 hMR0 hr21
          have hMAf761 := fSnapCheckTree_sound (by decide) (by decide) (by decide) hMAf760 hOk2
          have hMAf76 : FStateMatches stAf76.tick vstAf76Snap stAf76 :=
            ⟨hMAf761.1, hMAf761.2.1, (Nat.add_zero _).symm,
              hMAf761.2.2.2.1, hMAf761.2.2.2.2.1, hMAf761.2.2.2.2.2⟩
          have hOpt1Ok := vstOpt1_ok x; have hToMcOk := vstToMc_ok x
          cases hrOpt1 : vstOpt1Run x with
          | none => rw [hrOpt1] at hOpt1Ok; cases hOpt1Ok
          | some pOpt1 =>
            rw [hrOpt1] at hOpt1Ok hToMcOk
            simp only [Option.map_some, Option.some.injEq, beq_iff_eq] at hOpt1Ok
            rw [Option.bind_some] at hToMcOk
            cases hrToMc : fRun vstD1Af76Cache x (p2FMmio none) 9 214 pOpt1.1 with
            | none => rw [hrToMc] at hToMcOk; cases hToMcOk
            | some sMc0 =>
              rw [hrToMc] at hToMcOk; simp only [Option.map_some, Option.some.injEq] at hToMcOk
              have hEnvA := p2FMmio_none_agrees env stAf76.tick hNd
              obtain ⟨stOpt1, pfxOpt1, evsOpt1, hBOpt1, hInvOpt1, _, _, _, hMOpt1, _,
                  hLogOpt1, hAccOpt1, hOrdOpt1⟩ :=
                fRunProt_sound env 2 1 vstD1Af76Cache_valid hEnvA hInvAf76 hMAf76 hrOpt1
              have hOpt1Ge1 : countOpt2Ifstart pfxOpt1 ≥ 1 := by
                have hEvEq : evsOpt1 = [(HW_COMBOHASH_BASE + 0x14#32, 4#32)] := by
                  have hRev := congrArg List.reverse hAccOpt1
                  rw [List.append_nil, List.reverse_reverse, hOpt1Ok] at hRev
                  exact hRev.symm
                rw [hEvEq] at hOrdOpt1; exact vst_countOpt2_pos_of_mem hOrdOpt1
              obtain ⟨stMc0, hBToMc, hInvMc0, _, _, _, hMMc00⟩ :=
                fRun_sound env 9 214 vstD1Af76Cache_valid hEnvA hInvOpt1 hMOpt1 hrToMc
              have hMMc01 :=
                fSnapCheckTree_sound (by decide) (by decide) (by decide) hMMc00 hToMcOk
              have hMMc0 : FStateMatches stMc0.tick vstMc0Snap stMc0 :=
                ⟨hMMc01.1, hMMc01.2.1, (Nat.add_zero _).symm,
                  hMMc01.2.2.2.1, hMMc01.2.2.2.2.1, hMMc01.2.2.2.2.2⟩
              obtain ⟨stMc30, hBMc30, hInvMc30, hMMc30⟩ :=
                vst_mc30_step env hNd hInvMc0 hMMc0
                  (by decide) (by decide) (by decide) (vstMc30_ok x)
              obtain ⟨stMc60, hBMc60, hInvMc60, hMMc60⟩ :=
                vst_mc30_step env hNd hInvMc30 hMMc30
                  (by decide) (by decide) (by decide) (vstMc60_ok x)
              obtain ⟨stMc90, hBMc90, hInvMc90, hMMc90⟩ :=
                vst_mc30_step env hNd hInvMc60 hMMc60
                  (by decide) (by decide) (by decide) (vstMc90_ok x)
              obtain ⟨stMc120, hBMc120, hInvMc120, hMMc120⟩ :=
                vst_mc30_step env hNd hInvMc90 hMMc90
                  (by decide) (by decide) (by decide) (vstMc120_ok x)
              obtain ⟨stMc150, hBMc150, hInvMc150, hMMc150⟩ :=
                vst_mc30_step env hNd hInvMc120 hMMc120
                  (by decide) (by decide) (by decide) (vstMc150_ok x)
              obtain ⟨stMc180, hBMc180, hInvMc180, hMMc180⟩ :=
                vst_mc30_step env hNd hInvMc150 hMMc150
                  (by decide) (by decide) (by decide) (vstMc180_ok x)
              have hT1Ok := vstTail1_ok x; have hT2Ok := vstTail2_ok x
              cases hrT1 : fRun vstTailCache x (p2FMmio none) 12 1416 vstMc180Snap with
              | none => rw [hrT1] at hT1Ok; cases hT1Ok
              | some sT1 =>
                rw [hrT1] at hT1Ok; simp only [Option.map_some, Option.some.injEq] at hT1Ok
                cases hrT2 : fRun vstTailCache x (p2FMmio none) 12 1416 vstTailMidSnap with
                | none => rw [hrT2] at hT2Ok; cases hT2Ok
                | some sT2 =>
                  rw [hrT2] at hT2Ok
                  simp only [Option.map_some, Option.some.injEq,
                    Bool.and_eq_true, beq_iff_eq] at hT2Ok
                  obtain ⟨stTMid, hBT1, hInvTMid, _, _, _, hMTMid0⟩ :=
                    fRun_sound env 12 1416 vstTailCache_valid
                      (p2FMmio_none_agrees env stMc180.tick hNd) hInvMc180 hMMc180 hrT1
                  have hMTMid1 :=
                    fSnapCheckTree_sound (by decide) (by decide) (by decide) hMTMid0 hT1Ok
                  have hMTMid : FStateMatches stTMid.tick vstTailMidSnap stTMid :=
                    ⟨hMTMid1.1, hMTMid1.2.1, (Nat.add_zero _).symm,
                      hMTMid1.2.2.2.1, hMTMid1.2.2.2.2.1, hMTMid1.2.2.2.2.2⟩
                  obtain ⟨stB1da, hBT2, hInvB1da, _, _, _, hMB1da⟩ :=
                    fRun_sound env 12 1416 vstTailCache_valid
                      (p2FMmio_none_agrees env stTMid.tick hNd) hInvTMid hMTMid hrT2
                  have hI20 : ((20 : Int64).toBitVec.setWidth 32).toNat = 20 := rfl
                  have hS0Eq : sT2.regs.get Reg.s0.toFin.val = 0x4002_b000 := hT2Ok.1.2
                  have hA0Eq : sT2.regs.get Reg.a0.toFin.val = 4 := hT2Ok.2
                  obtain ⟨stHit, hBHit, hLHit⟩ :=
                    p2_step_mmio_sw_log env (avoidP := fun p => p ≠ 0x6000_b5c4#32)
                      0x6000_b1da#32 .a0 .s0 20 hDecSw (by decide) hInvB1da hMB1da hT2Ok.1.1
                      (by rw [hS0Eq]; decide) (by rw [hA0Eq]; decide)
                      (by rw [hS0Eq, hI20]; decide) (by rw [hS0Eq, hI20]; decide)
                  have hToNe : ∀ {m : Nat} {a b : MmioState 32},
                      Boot0StepsAvoids env (fun p => valNoRetAvoid p = true) m a b →
                      Boot0StepsAvoids env (fun p => p ≠ 0x6000_b5c4#32) m a b := fun h =>
                    ⟨h.1, fun j hj sj hSj => by
                      have hAv := h.2 j hj sj hSj; unfold valNoRetAvoid at hAv
                      simp only [Bool.and_eq_true, bne_iff_ne] at hAv; exact hAv.1.2⟩
                  have hNeB5c4_2 :
                      Boot0StepsAvoids env (fun p => p ≠ 0x6000_b5c4#32) nDec1 stD1 stD1Ret :=
                    ⟨hBD1Av.1, fun j hj sj hSj => by
                      have hAv := hBD1Av.2 j hj sj hSj; intro hE; rw [hE] at hAv
                      revert hAv; decide⟩
                  have hNeB5c4_3 :
                      Boot0StepsAvoids env (fun p => p ≠ 0x6000_b5c4#32) 1 stD1Ret stR0 :=
                    ⟨hBR0.1, fun j hj sj hSj => by
                      have hAv := hBR0.2 j hj sj hSj; unfold p2AvoidExcept p2AvoidAll at hAv
                      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hAv
                      rcases hAv with hE | hP2
                      · rw [hE]; decide
                      · exact hP2.1.2⟩
                  have hBPreOpt1 := boot0StepsAvoids_trans (hToNe hBD1)
                    (boot0StepsAvoids_trans hNeB5c4_2
                      (boot0StepsAvoids_trans hNeB5c4_3 (hToNe hBAf76)))
                  have hBPostOpt1 := boot0StepsAvoids_trans (hToNe hBToMc)
                    (boot0StepsAvoids_trans hBMc30 (boot0StepsAvoids_trans hBMc60
                      (boot0StepsAvoids_trans hBMc90 (boot0StepsAvoids_trans hBMc120
                        (boot0StepsAvoids_trans hBMc150 (boot0StepsAvoids_trans hBMc180
                          (boot0StepsAvoids_trans (hToNe hBT1) (hToNe hBT2))))))))
                  have hBAv := boot0StepsAvoids_trans hBPreOpt1
                    (boot0StepsAvoids_trans (hToNe hBOpt1)
                      (boot0StepsAvoids_trans hBPostOpt1 hBHit))
                  obtain ⟨nRest, hBRest⟩ :
                      ∃ nRest, Boot0StepsAvoids env (fun p => p ≠ 0x6000_b5c4#32)
                        nRest stNe stHit := ⟨_, hBAv⟩
                  obtain ⟨pfx0, hLog0⟩ := hLogExt
                  obtain ⟨pfxPre, hLogPre⟩ :=
                    MmioByteSteps.log_extends (boot0Steps_trans hBNe.1 hBPreOpt1.1)
                  obtain ⟨pfxMid, hLogMid⟩ := MmioByteSteps.log_extends hBPostOpt1.1
                  have hOptHit : ∃ pfxH, stHit.mmioLog = pfxH ++ stVerifySt.mmioLog ∧
                      countOpt2Ifstart pfxH ≥ 2 := by
                    have hEvEq : MmioEvent.write
                        (BitVec.ofNat 32 ((sT2.regs.get Reg.s0.toFin.val +
                          ((20 : Int64).toBitVec.setWidth 32).toNat) % FUnk))
                        (BitVec.ofNat 32 (sT2.regs.get Reg.a0.toFin.val)) 32 =
                        MmioEvent.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 := by
                      rw [hS0Eq, hA0Eq, hI20]; decide
                    refine ⟨MmioEvent.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 ::
                      (pfxMid ++ pfxOpt1 ++ pfxPre ++ pfx0), ?_, ?_⟩
                    · rw [hLHit, hEvEq, hLogMid, hLogOpt1, hLogPre, hLog0]
                      simp only [List.cons_append, List.append_assoc]
                    · rw [vst_countOpt2_cons, countOpt2Ifstart_append,
                        countOpt2Ifstart_append, countOpt2Ifstart_append]; omega
                  have hNoRev : ∀ m ≥ 1, ∀ s2, Boot0Steps env m stPostSt s2 →
                      s2.mach.pc = pc64 0x6000_b5c4#32 →
                      ¬(∃ pfx, s2.mmioLog = pfx ++ stVerifySt.mmioLog ∧
                        (pfx = [] ∨
                          (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 16))) := by
                    intro m hm s2 hS2 hPc2 hBad
                    by_cases hLt : m < 1 + nRest
                    · exact hBRest.2 (m - 1) (by omega) s2
                        (boot0Steps_suffix_of_le hBNe.1 hS2 (by omega))
                        (by unfold pc32; rw [hPc2, pc32_pc64])
                    · obtain ⟨pSfx, hpSfx⟩ := MmioByteSteps.log_extends
                        (boot0Steps_suffix_of_le (boot0Steps_trans hBNe.1 hBRest.1) hS2 (by omega))
                      rcases hOptHit with ⟨pfxH, hpH, hGe2⟩
                      rcases hBad with ⟨pfx, hpPfx, hOr⟩
                      have hEqL : pfx = pSfx ++ pfxH := by
                        have h1 :
                            pfx ++ stVerifySt.mmioLog = (pSfx ++ pfxH) ++ stVerifySt.mmioLog := by
                          rw [← hpPfx, hpSfx, hpH, List.append_assoc]
                        exact List.append_cancel_right h1
                      rw [hEqL] at hOr
                      rcases hOr with hNil | ⟨hOpt1, _⟩
                      · have h0 : countOpt2Ifstart [] = 0 := rfl
                        have hC := congrArg countOpt2Ifstart hNil
                        rw [countOpt2Ifstart_append, h0] at hC; omega
                      · rw [countOpt2Ifstart_append] at hOpt1; omega
                  exact hZ (hA0VSt hNoRev)

end -- public section

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.sc1_verify_st_a0_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sc1_verify_st_a0_zero

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
