/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Sc1Pre
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Sc1NoRev
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Sc1Erase1
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Phase 2 Part 2: `DECOMP_sc1 → val_copy_vk → Sc1Memcpy → VERIFY_ST`
(`FiveCoreBoot0Sc1Mid`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`, zero `maxRecDepth`/`maxHeartbeats`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

private def mPostDecRegs : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x611ff42c), (8, 0x0), (9, 0x6cfef1), (18, 0x611ffc84), (19, 0x611ffa74),
      (20, 0x3f)])
    (.leaf [(21, 0x60000000), (22, 0x7c), (23, 0xe0), (24, 0x611ff9ec), (25, 0x1), (26, 0x603da000),
      (27, 0x600000bc)]))
private def mPostDecLo : FChunks (Nat × Nat) :=
  (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000), (6144, 0x40000),
    (6145, 0x0)])
private def mPostDecHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3344, 0xff00), (3345, 0x600000bc), (3346, 0x60000084), (3347, 0x3d9f7c),
            (3348, 0x16bec)])
          (.leaf [(3349, 0x40020600), (3350, 0x60000000), (3352, 0x9b0027f5), (3353, 0x374ab72f),
            (3354, 0x519097ba)]))
        (.node
          (.leaf [(3355, 0x154661f1), (3356, 0xccbd8b38), (3357, 0x4b70f93d), (3358, 0xed50ea4a),
            (3359, 0x7a762f3c)])
          (.leaf [(3360, 0x355dd800), (3361, 0x3545e513), (3362, 0xdd97b475), (3363, 0x3924104e),
            (3364, 0xc4a6b488), (3365, 0x9b56f243)])))
      (.node
        (.node
          (.leaf [(3366, 0x10f90e09), (3367, 0x7ed99f0), (3368, 0x25), (3369, 0xe81006e3),
            (3370, 0x591162a1)])
          (.leaf [(3371, 0xc21efe60), (3372, 0x9c52e623), (3373, 0x806e4b9f), (3374, 0x5ecb0d20),
            (3375, 0x8a1c325c), (3376, 0xbfb1e2f1)]))
        (.node
          (.leaf [(3377, 0x1000005), (3378, 0x7), (3388, 0x1), (3389, 0x1), (3439, 0x0)])
          (.leaf [(3440, 0x0), (3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c),
            (3599, 0x1), (3686, 0x0)]))))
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
          (.leaf [(3776, 0xd18d94ca), (3805, 0xb), (3819, 0x166cfef1), (3820, 0x0), (4046, 0x2),
            (4047, 0x611ffbc0)])))))
private def mPostDecSnap : FState :=
  mkFSnapTree 0x6000ad70 0 mPostDecRegs mPostDecLo mPostDecHi

private def mPostVkRegs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x6000ae78), (2, 0x611ff42c), (6, 0x6001352a), (8, 0x166cfef1), (10, 0x0)])
      (.leaf [(11, 0x166cfef1), (12, 0xe5c2c32f), (13, 0x0), (14, 0x14), (15, 0x61006014),
        (16, 0x61046000)]))
    (.node
      (.leaf [(17, 0x90), (18, 0x611ffc84), (19, 0x611ffa74), (20, 0x1), (21, 0x60000000),
        (22, 0x7c)])
      (.leaf [(23, 0xe0), (24, 0x611ff9ec), (25, 0x1), (26, 0x603da000), (27, 0x61006000),
        (31, 0x611ff684)])))
private def mPostVkLo : FChunks (Nat × Nat) := mPostDecLo
private def mPostVkHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3344, 0xff00), (3345, 0x600000bc), (3346, 0x60000084), (3347, 0x3d9f7c),
            (3348, 0x16bec)])
          (.leaf [(3349, 0x40020600), (3350, 0x60000000), (3352, 0x9b0027f5), (3353, 0x374ab72f),
            (3354, 0x519097ba)]))
        (.node
          (.leaf [(3355, 0x154661f1), (3356, 0xccbd8b38), (3357, 0x4b70f93d), (3358, 0xed50ea4a),
            (3359, 0x7a762f3c)])
          (.leaf [(3360, 0x355dd800), (3361, 0x3545e513), (3362, 0xdd97b475), (3363, 0x3924104e),
            (3364, 0xc4a6b488), (3365, 0x9b56f243)])))
      (.node
        (.node
          (.leaf [(3366, 0x10f90e09), (3367, 0x7ed99f0), (3368, 0x25), (3369, 0xe81006e3),
            (3370, 0x591162a1)])
          (.leaf [(3371, 0xc21efe60), (3372, 0x9c52e623), (3373, 0x806e4b9f), (3374, 0x5ecb0d20),
            (3375, 0x8a1c325c), (3376, 0xbfb1e2f1)]))
        (.node
          (.leaf [(3377, 0x1000005), (3378, 0x7), (3388, 0x1), (3389, 0x1), (3439, 0x0)])
          (.leaf [(3440, 0x0), (3441, 0x985f7aa8), (3443, 0xe5c2c32f), (3445, 0xd2882319),
            (3447, 0x9dfb8858), (3548, 0xb0380bf5)]))))
    (.node
      (.node
        (.node
          (.leaf [(3581, 0x67df33da), (3582, 0xa876ac9c), (3686, 0x0), (3687, 0x611ffbc0),
            (3688, 0x7)])
          (.leaf [(3689, 0x60014e78), (3690, 0x603db000), (3691, 0x3f), (3692, 0x2),
            (3693, 0x611ffef5), (3694, 0x60014128)]))
        (.node
          (.leaf [(3695, 0x611ffc94), (3696, 0x0), (3697, 0x0), (3698, 0x60005578), (3705, 0x1)])
          (.leaf [(3752, 0xb66f2aef), (3753, 0xb8b55c6f), (3754, 0x4ae2aa33), (3755, 0x9744d1a2),
            (3756, 0x9b6f1c29), (3757, 0xaa24c2a1)])))
      (.node
        (.node
          (.leaf [(3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2),
            (3762, 0xcbd197a4)])
          (.leaf [(3763, 0x83e44ad3), (3764, 0xad464e5a), (3765, 0xc73b619a), (3766, 0xa9e956cf),
            (3767, 0x1a65baf7), (3768, 0xf7eeaf82)]))
        (.node
          (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb),
            (3773, 0x2445c3e1)])
          (.leaf [(3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0xb),
            (4046, 0x2), (4047, 0x611ffbc0)])))))
private def mPostVkSnap : FState :=
  mkFSnapTree 0x6000ae9a 857 mPostVkRegs mPostVkLo mPostVkHi

private def mPreMcRegs : FChunks (Nat × Nat) :=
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
private def mPreMcLo : FChunks (Nat × Nat) := mPostDecLo
private def mMcHi (rem : Nat) : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3326, rem), (3328, 0x1), (3329, 0x611ff9ec), (3330, 0xe0), (3331, 0x7c),
            (3332, 0x60000000)])
          (.leaf [(3333, 0x0), (3334, 0x611ffa74), (3335, 0x611ffc84), (3336, 0x0), (3337, 0x16bec),
            (3338, 0x6000b0b2), (3344, 0xff00)]))
        (.node
          (.leaf [(3345, 0x600000bc), (3346, 0x60000084), (3347, 0x3d9f7c), (3348, 0x16bec),
            (3349, 0x40020600), (3350, 0x60000000), (3368, 0x25), (3369, 0xe81006e3),
            (3370, 0x591162a1), (3371, 0xc21efe60)])
          (.leaf [(3372, 0x9c52e623), (3373, 0x806e4b9f), (3374, 0x5ecb0d20), (3375, 0x8a1c325c),
            (3376, 0xbfb1e2f1), (3377, 0x1000005), (3378, 0x7)])))
      (.node
        (.node
          (.leaf [(3388, 0x1), (3389, 0x1), (3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8),
            (3443, 0xe5c2c32f), (3445, 0xd2882319)])
          (.leaf [(3447, 0x9dfb8858), (3525, 0x9b0027f5), (3526, 0x374ab72f), (3527, 0x519097ba),
            (3528, 0x154661f1), (3529, 0xccbd8b38), (3530, 0x4b70f93d)]))
        (.node
          (.leaf [(3531, 0xed50ea4a), (3532, 0x7a762f3c), (3533, 0x355dd800), (3534, 0x3545e513),
            (3535, 0xdd97b475), (3536, 0x3924104e), (3537, 0xc4a6b488)])
          (.leaf [(3538, 0x9b56f243), (3539, 0x10f90e09), (3540, 0x7ed99f0), (3541, 0x40020600),
            (3542, 0x10), (3543, 0x2d7), (3544, 0x0)]))))
    (.node
      (.node
        (.node
          (.leaf [(3545, 0x0), (3546, 0x0), (3547, 0x4002b000), (3548, 0xb0380bf5), (3576, 0x0),
            (3577, 0x0)])
          (.leaf [(3578, 0x0), (3579, 0x0), (3580, 0x0), (3581, 0x67df3300), (3582, 0xa876ac9c),
            (3686, 0x0), (3687, 0x611ffbc0)]))
        (.node
          (.leaf [(3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000), (3691, 0x3f), (3692, 0x2),
            (3693, 0x611ffef5), (3694, 0x60014128)])
          (.leaf [(3695, 0x611ffc94), (3696, 0x0), (3697, 0x0), (3698, 0x60005578), (3705, 0x1),
            (3752, 0xb66f2aef), (3753, 0xb8b55c6f)])))
      (.node
        (.node
          (.leaf [(3754, 0x4ae2aa33), (3755, 0x9744d1a2), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1),
            (3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5)])
          (.leaf [(3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3), (3764, 0xad464e5a),
            (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7)]))
        (.node
          (.leaf [(3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592),
            (3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a)])
          (.leaf [(3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0xb), (3819, 0x166cfe),
            (3820, 0x0), (4046, 0x2), (4047, 0x611ffbc0)])))))
private def mPreMcHi : FChunks (Nat × Nat) := mMcHi 0x2d7
private def mPreMcSnap : FState :=
  mkFSnapTree 0x60013eb4 1952 mPreMcRegs mPreMcLo mPreMcHi

private def mMcRegs (addr : Nat) : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60013d70), (2, 0x611ff3ec), (6, 0x60013df4), (8, addr), (9, 0x4002b000)])
      (.leaf [(10, 0x40020400), (11, addr), (12, addr), (13, 0x40020600), (14, 0x200), (16, 0x0)]))
    (.node
      (.leaf [(17, 0x200), (18, addr), (19, 0x40020400), (20, 0x200), (21, 0x1), (22, 0xb0)])
      (.leaf [(23, 0xf), (24, 0x5a), (25, 0x4), (26, 0x603da000), (27, 0x60000084),
        (31, 0x40020400)])))
private def mMc30Regs : FChunks (Nat × Nat) := mMcRegs 0x60003c84
private def mMc30Lo : FChunks (Nat × Nat) := mPostDecLo
private def mMc30Hi : FChunks (Nat × Nat) := mMcHi 0x25f
private def mMc30Snap : FState :=
  mkFSnapTree 0x60013eb4 22772 mMc30Regs mMc30Lo mMc30Hi

private def mMc60Regs : FChunks (Nat × Nat) := mMcRegs 0x60007884
private def mMc60Lo : FChunks (Nat × Nat) := mPostDecLo
private def mMc60Hi : FChunks (Nat × Nat) := mMcHi 0x1e7
private def mMc60Snap : FState :=
  mkFSnapTree 0x60013eb4 43592 mMc60Regs mMc60Lo mMc60Hi

private def mMc90Regs : FChunks (Nat × Nat) := mMcRegs 0x6000b484
private def mMc90Lo : FChunks (Nat × Nat) := mPostDecLo
private def mMc90Hi : FChunks (Nat × Nat) := mMcHi 0x16f
private def mMc90Snap : FState :=
  mkFSnapTree 0x60013eb4 64412 mMc90Regs mMc90Lo mMc90Hi

private def mMc120Regs : FChunks (Nat × Nat) := mMcRegs 0x6000f084
private def mMc120Lo : FChunks (Nat × Nat) := mPostDecLo
private def mMc120Hi : FChunks (Nat × Nat) := mMcHi 0xf7
private def mMc120Snap : FState :=
  mkFSnapTree 0x60013eb4 85232 mMc120Regs mMc120Lo mMc120Hi

private def mMc150Regs : FChunks (Nat × Nat) := mMcRegs 0x60012c84
private def mMc150Lo : FChunks (Nat × Nat) := mPostDecLo
private def mMc150Hi : FChunks (Nat × Nat) := mMcHi 0x7f
private def mMc150Snap : FState :=
  mkFSnapTree 0x60013eb4 106052 mMc150Regs mMc150Lo mMc150Hi

private def mMc180Regs : FChunks (Nat × Nat) := mMcRegs 0x60016884
private def mMc180Lo : FChunks (Nat × Nat) := mPostDecLo
private def mMc180Hi : FChunks (Nat × Nat) := mMcHi 0x7
private def mMc180Snap : FState :=
  mkFSnapTree 0x60013eb4 126872 mMc180Regs mMc180Lo mMc180Hi

private def mPostMcRegs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60013d70), (2, 0x611ff3ec), (6, 0x60013df4), (8, 0x60016a84), (9, 0x4002b000)])
      (.leaf [(10, 0x40020400), (11, 0x60016a84), (12, 0x60016c04), (13, 0x40020580), (14, 0x180),
        (16, 0x0)]))
    (.node
      (.leaf [(17, 0x180), (18, 0x60016a84), (19, 0x40020400), (20, 0x180), (21, 0x1), (22, 0xb0)])
      (.leaf [(23, 0xf), (24, 0x5a), (25, 0x3), (26, 0x603da000), (27, 0x60000084),
        (31, 0x40020580)])))
private def mPostMcLo : FChunks (Nat × Nat) := mPostDecLo
private def mPostMcHi : FChunks (Nat × Nat) := mMcHi 0x3
private def mPostMcSnap : FState :=
  mkFSnapTree 0x60013ec2 128045 mPostMcRegs mPostMcLo mPostMcHi

private def mPostB1Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x6000b1ec), (2, 0x611ff42c), (5, 0x0), (6, 0x60013df4), (7, 0x0),
        (8, 0x4002b000), (9, 0x611ff69c)])
      (.leaf [(10, 0x611ff69c), (11, 0x0), (12, 0x40), (13, 0x611ff6dc), (14, 0x611ff6c8),
        (15, 0x0), (16, 0x0)]))
    (.node
      (.leaf [(17, 0x40), (18, 0x611ffc84), (19, 0x611ffa74), (20, 0x611ff854), (21, 0x60000000),
        (22, 0x7c), (23, 0xe0)])
      (.leaf [(24, 0x611ff9ec), (25, 0x1), (26, 0x603da000), (27, 0x60000000), (28, 0x611ff8c8),
        (29, 0x0), (30, 0x60000000), (31, 0x611ff83c)])))
private def mPostB1Lo : FChunks (Nat × Nat) := mPostDecLo
private def mPostB1Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3344, 0xff00), (3581, 0x67df336c), (3345, 0x600000bc), (3346, 0x60000084),
            (3347, 0x3d9f7c), (3348, 0x16bec), (3349, 0x40020600), (3350, 0x60000000), (3368, 0x25),
            (3369, 0xe81006e3)])
          (.leaf [(3370, 0x591162a1), (3371, 0xc21efe60), (3372, 0x9c52e623), (3373, 0x806e4b9f),
            (3374, 0x5ecb0d20), (3375, 0x8a1c325c), (3376, 0xbfb1e2f1)]))
        (.node
          (.leaf [(3377, 0x1000005), (3378, 0x7), (3388, 0x1), (3389, 0x1), (3439, 0x0),
            (3440, 0x0), (3441, 0x985f7aa8)])
          (.leaf [(3443, 0xe5c2c32f), (3445, 0xd2882319), (3447, 0x9dfb8858), (3495, 0x0),
            (3496, 0x0), (3497, 0x0), (3498, 0x0)])))
      (.node
        (.node
          (.leaf [(3499, 0x0), (3500, 0x0), (3501, 0x0), (3502, 0x0), (3503, 0x0), (3504, 0x0),
            (3505, 0x0)])
          (.leaf [(3525, 0x9b0027f5), (3526, 0x374ab72f), (3527, 0x519097ba), (3528, 0x154661f1),
            (3529, 0xccbd8b38), (3530, 0x4b70f93d), (3531, 0xed50ea4a)]))
        (.node
          (.leaf [(3532, 0x7a762f3c), (3533, 0x355dd800), (3534, 0x3545e513), (3535, 0xdd97b475),
            (3536, 0x3924104e), (3537, 0xc4a6b488), (3538, 0x9b56f243)])
          (.leaf [(3539, 0x10f90e09), (3540, 0x7ed99f0), (3583, 0xd9f6f3e9), (3584, 0xed60f87f),
            (3585, 0x3746255f), (3586, 0x92aff450), (3587, 0x2f099e56)]))))
    (.node
      (.node
        (.node
          (.leaf [(3588, 0x5737ebf1), (3589, 0xabe021d2), (3590, 0x63aea1e7), (3591, 0x13edb88f),
            (3592, 0xcc2ab284), (3593, 0x1869967a)])
          (.leaf [(3594, 0xfa80f1a1), (3595, 0xec3b93c1), (3596, 0x80a8fcc7), (3597, 0xde88968c),
            (3598, 0xb1e0046), (3686, 0x0), (3687, 0x611ffbc0)]))
        (.node
          (.leaf [(3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000), (3691, 0x3f), (3692, 0x2),
            (3693, 0x611ffef5), (3694, 0x60014128)])
          (.leaf [(3695, 0x611ffc94), (3696, 0x0), (3697, 0x0), (3698, 0x60005578), (3705, 0x1),
            (3752, 0xb66f2aef), (3753, 0xb8b55c6f)])))
      (.node
        (.node
          (.leaf [(3754, 0x4ae2aa33), (3755, 0x9744d1a2), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1),
            (3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5)])
          (.leaf [(3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3), (3764, 0xad464e5a),
            (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7)]))
        (.node
          (.leaf [(3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592),
            (3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a)])
          (.leaf [(3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0xb), (3819, 0x166c), (3820, 0x0),
            (4046, 0x2), (4047, 0x611ffbc0)])))))
private def mPostB1Snap : FState :=
  mkFSnapTree 0x60013e42 130185 mPostB1Regs mPostB1Lo mPostB1Hi

private def mPreS3Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60006b5a), (2, 0x611ff3fc), (5, 0x0), (6, 0x60013df4), (7, 0x0),
        (8, 0x611ff4a4), (9, 0x0)])
      (.leaf [(10, 0x61006000), (11, 0x611ff4c8), (12, 0x0), (13, 0x61006024), (14, 0x7),
        (15, 0x1000005), (16, 0x0)]))
    (.node
      (.leaf [(17, 0x25), (18, 0x611ff4a4), (19, 0x25), (20, 0x3f), (21, 0x60000000), (22, 0x7c),
        (23, 0xe0)])
      (.leaf [(24, 0x611ff9ec), (25, 0x1), (26, 0x603da000), (27, 0x0), (28, 0x611ff8c8), (29, 0x0),
        (30, 0x60000000), (31, 0x61006024)])))
private def mPreS3Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x28), (5, 0x61006028), (6, 0x61006000), (7, 0x61046000),
      (6144, 0xe81006e3), (6145, 0x591162a1), (6146, 0xc21efe60)])
    (.leaf [(6147, 0x9c52e623), (6148, 0x806e4b9f), (6149, 0x5ecb0d20), (6150, 0x8a1c325c),
      (6151, 0xbfb1e2f1), (6152, 0x1000005), (6154, 0x3ffd8), (6155, 0x0)]))
private def mPreS3Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3330, 0x611ff954), (3581, 0x67df336c), (3368, 0x25), (3334, 0x611ffa74),
            (3335, 0x611ffc84), (3336, 0x41c694), (3337, 0x611ff908)])
          (.leaf [(3338, 0x6000b4e6), (3344, 0xff00), (3345, 0x600000bc), (3346, 0x60000084),
            (3347, 0x3d9f7c), (3348, 0x16bec), (3349, 0x40020600), (3350, 0x60000000), (3388, 0x1),
            (3389, 0x1)]))
        (.node
          (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8), (3443, 0xe5c2c32f),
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
          (.leaf [(3642, 0xfe54b8a4), (3643, 0xcf747d82), (3644, 0x59488257), (3645, 0x4aee3bdb),
            (3646, 0x78774b5b)])
          (.leaf [(3647, 0x3024888e), (3648, 0xb53b0afa), (3649, 0x41c69427), (3669, 0x25),
            (3670, 0x61006000), (3686, 0x0)]))))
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
          (.leaf [(3776, 0xd18d94ca), (3805, 0xb), (3819, 0x16), (3820, 0x0), (4046, 0x2),
            (4047, 0x611ffbc0)])))))
private def mS3MidRegs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60006b5a), (2, 0x611ff3fc), (5, 0x0), (6, 0x60013df4), (7, 0x0),
        (8, 0x611ff954), (9, 0x25)])
      (.leaf [(10, 0x6100604d), (11, 0x611ff8e8), (12, 0x20), (13, 0x6100604f), (14, 0x0),
        (15, 0x611ff8ea), (16, 0x3)]))
    (.node
      (.leaf [(17, 0x54), (18, 0x611ff8e8), (19, 0x20), (20, 0x3f), (21, 0x60000000), (22, 0x7c),
        (23, 0xe0)])
      (.leaf [(24, 0x611ff9ec), (25, 0x1), (26, 0x603da000), (27, 0x0), (28, 0x611ff8c8), (29, 0x0),
        (30, 0x60000000), (31, 0x61006050)])))
private def mS3MidLo : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(2, 0x0), (3, 0x4c), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000)])
      (.leaf [(6144, 0x28), (6145, 0x61006074), (6148, 0x806e4b9f), (6154, 0xe81006e3),
        (6155, 0x591162a1)]))
    (.node
      (.leaf [(6156, 0xc21efe60), (6157, 0x9c52e623), (6158, 0x806e4b9f), (6159, 0x5ecb0d20),
        (6160, 0x8a1c325c)])
      (.leaf [(6161, 0xbfb1e2f1), (6162, 0x1000005), (6163, 0x54b8a407), (6173, 0x3ff8c),
        (6174, 0x0)])))
private def mS3MidHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3327, 0x25), (3581, 0x67df336c), (3368, 0x25), (3328, 0x25), (3330, 0x611ff954),
            (3334, 0x611ffa74), (3335, 0x611ffc84)])
          (.leaf [(3336, 0x41c694), (3337, 0x611ff908), (3338, 0x6000b4f8), (3344, 0xff00),
            (3345, 0x600000bc), (3346, 0x60000084), (3347, 0x3d9f7c), (3348, 0x16bec),
            (3349, 0x40020600), (3350, 0x60000000), (3388, 0x1)]))
        (.node
          (.leaf [(3389, 0x1), (3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8), (3443, 0xe5c2c32f)])
          (.leaf [(3445, 0xd2882319), (3447, 0x9dfb8858), (3525, 0x9b0027f5), (3526, 0x374ab72f),
            (3527, 0x519097ba), (3528, 0x154661f1)])))
      (.node
        (.node
          (.leaf [(3529, 0xccbd8b38), (3530, 0x4b70f93d), (3531, 0xed50ea4a), (3532, 0x7a762f3c),
            (3533, 0x355dd800)])
          (.leaf [(3534, 0x3545e513), (3535, 0xdd97b475), (3536, 0x3924104e), (3537, 0xc4a6b488),
            (3538, 0x9b56f243), (3539, 0x10f90e09)]))
        (.node
          (.leaf [(3540, 0x7ed99f0), (3642, 0xfe54b8a4), (3643, 0xcf747d82), (3644, 0x59488257),
            (3645, 0x4aee3bdb)])
          (.leaf [(3646, 0x78774b5b), (3647, 0x3024888e), (3648, 0xb53b0afa), (3649, 0x41c69427),
            (3669, 0x4a), (3670, 0x61006028)]))))
    (.node
      (.node
        (.node
          (.leaf [(3686, 0x0), (3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78),
            (3690, 0x603db000)])
          (.leaf [(3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5), (3694, 0x60014128),
            (3695, 0x611ffc94), (3696, 0x0)]))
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
          (.leaf [(3776, 0xd18d94ca), (3805, 0xb), (3819, 0x16), (3820, 0x0), (4046, 0x2),
            (4047, 0x611ffbc0)])))))
@[expose] public def mVerifyStRegs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x6000b5c4), (2, 0x611ff42c), (5, 0xb53b0afa), (6, 0x61006068), (7, 0x611ff902),
        (8, 0x0), (9, 0x41c694)])
      (.leaf [(10, 0x611ff5c4), (11, 0x61006028), (12, 0x45), (13, 0x611ff714), (14, 0x41),
        (15, 0x8), (16, 0x18)]))
    (.node
      (.leaf [(17, 0x1d), (18, 0x611ffc84), (19, 0x611ffa74), (20, 0x3f), (21, 0x60000000),
        (22, 0x7c), (23, 0xe0)])
      (.leaf [(24, 0x611ff9ec), (25, 0x1), (26, 0x603da000), (27, 0x61006028), (28, 0x9400),
        (29, 0x2), (30, 0x611ff900), (31, 0x61006068)])))
@[expose] public def mVerifyStLo : FChunks (Nat × Nat) :=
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
@[expose] public def mVerifyStHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3344, 0xff00), (3581, 0x67df336c), (3368, 0x25), (3345, 0x600000bc),
            (3346, 0x60000084), (3347, 0x3d9f7c), (3348, 0x16bec), (3349, 0x40020600),
            (3350, 0x60000000), (3388, 0x1), (3389, 0x1)])
          (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8), (3443, 0xe5c2c32f),
            (3445, 0xd2882319)]))
        (.node
          (.leaf [(3447, 0x9dfb8858), (3525, 0x9b0027f5), (3526, 0x374ab72f), (3527, 0x519097ba)])
          (.leaf [(3528, 0x154661f1), (3529, 0xccbd8b38), (3530, 0x4b70f93d), (3531, 0xed50ea4a),
            (3532, 0x7a762f3c)])))
      (.node
        (.node
          (.leaf [(3533, 0x355dd800), (3534, 0x3545e513), (3535, 0xdd97b475), (3536, 0x3924104e)])
          (.leaf [(3537, 0xc4a6b488), (3538, 0x9b56f243), (3539, 0x10f90e09), (3540, 0x7ed99f0),
            (3669, 0x4a)]))
        (.node
          (.leaf [(3670, 0x61006028), (3686, 0x0), (3687, 0x611ffbc0), (3688, 0x7)])
          (.leaf [(3689, 0x60014e78), (3690, 0x603db000), (3691, 0x3f), (3692, 0x2),
            (3693, 0x611ffef5)]))))
    (.node
      (.node
        (.node
          (.leaf [(3694, 0x60014128), (3695, 0x611ffc94), (3696, 0x0), (3697, 0x0)])
          (.leaf [(3698, 0x60005578), (3705, 0x1), (3752, 0xb66f2aef), (3753, 0xb8b55c6f),
            (3754, 0x4ae2aa33)]))
        (.node
          (.leaf [(3755, 0x9744d1a2), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1), (3758, 0xdafdef1c)])
          (.leaf [(3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4),
            (3763, 0x83e44ad3)])))
      (.node
        (.node
          (.leaf [(3764, 0xad464e5a), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7)])
          (.leaf [(3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592),
            (3772, 0x4761dffb)]))
        (.node
          (.leaf [(3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca)])
          (.leaf [(3805, 0xb), (3819, 0x0), (3820, 0x0), (4046, 0x2), (4047, 0x611ffbc0)])))))
@[expose] public def mVerifyStSnap : FState :=
  mkFSnapTree 0x60013816 132335 mVerifyStRegs mVerifyStLo mVerifyStHi

private def mCacheVk0 : FCache :=
  fCachePopRange (p2AvoidExcept 0x6000_ad70#32) 0x6000_ad70 1 (.leaf none)
private theorem mCacheVk0_valid : FCacheValid (p2AvoidExcept 0x6000_ad70#32) mCacheVk0 :=
  fCachePopRange_valid _ _ _ _ (fCacheEmpty_valid _)

private def mCacheVk : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x6000750c, 16), (0x6000752e, 1), (0x6000ad70, 16)])
        (.leaf [(0x6000ada6, 16), (0x6000add8, 16), (0x6000ae00, 16), (0x6000ae34, 16)]))
      (.node
        (.leaf [(0x6000ae62, 16), (0x6000ae96, 1), (0x6001392e, 12), (0x6001398a, 8)])
        (.leaf [(0x600139c8, 16), (0x600139f0, 3), (0x60013a0e, 16), (0x60013a3c, 4)])))
    (.node
      (.node
        (.leaf [(0x60013a5a, 9), (0x60013a7c, 16), (0x60013aa2, 6), (0x60013ac2, 4)])
        (.leaf [(0x60013ade, 5), (0x60013af0, 16), (0x60013b32, 16), (0x60013b64, 8)]))
      (.node
        (.leaf [(0x60013bea, 16), (0x60013c10, 1), (0x60013c2a, 10), (0x60013df4, 2)])
        (.leaf [(0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2),
          (0x60013ede, 9)])))) (.leaf none)
private theorem mCacheVk_valid : FCacheValid (p2AvoidAll) mCacheVk :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def mCachePostA : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x6000ae9a, 4), (0x6000aef0, 9), (0x6000af2a, 3), (0x6000af50, 16)])
      (.leaf [(0x6000af80, 12), (0x6000afca, 7), (0x6000aff6, 1), (0x6000b060, 16),
        (0x6000b096, 8)]))
    (.node
      (.leaf [(0x60013d22, 16), (0x60013d44, 15), (0x60013df4, 8), (0x60013e20, 16)])
      (.leaf [(0x60013e56, 3), (0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2),
        (0x60013eee, 3)]))) (.leaf none)
private theorem mCachePostA_valid : FCacheValid (p2AvoidAll) mCachePostA :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def mCacheGlue54 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.leaf [(0x60013d54, 16), (0x60013d86, 12), (0x60013df4, 2)])
    (.leaf [(0x60013e68, 8), (0x60013e98, 8), (0x60013ec2, 5), (0x60013eee, 3)])) (.leaf none)
private theorem mCacheGlue54_valid : FCacheValid (p2AvoidAll) mCacheGlue54 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def mCacheGlue53 : FCache := mCacheGlue54
private theorem mCacheGlue53_valid : FCacheValid p2AvoidAll mCacheGlue53 :=
  mCacheGlue54_valid

private def mCacheB1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x60006d02, 16), (0x60006d24, 16), (0x60006d60, 16), (0x60006d96, 16),
        (0x60006dca, 16), (0x60006dfe, 8)])
      (.node
        (.leaf [(0x60006eb6, 16), (0x60006eea, 16), (0x60006f24, 16)])
        (.leaf [(0x60006f58, 14), (0x6000b0b2, 10), (0x6000b0f0, 6), (0x6000b150, 9)])))
    (.node
      (.node
        (.leaf [(0x6000b18a, 4), (0x6000b1b2, 16), (0x6000b1e4, 2)])
        (.leaf [(0x60013d22, 16), (0x60013d44, 16), (0x60013d74, 16), (0x60013da6, 14)]))
      (.node
        (.leaf [(0x60013df4, 16), (0x60013e28, 12), (0x60013e5a, 1)])
        (.leaf [(0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2),
          (0x60013eee, 3)])))) (.leaf none)
private theorem mCacheB1_valid : FCacheValid (p2AvoidAll) mCacheB1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def mCacheB2_0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60006b2c, 13), (0x60006b6c, 16), (0x60006b96, 6), (0x60006bba, 3)])
        (.leaf [(0x60006bca, 6), (0x60006bf4, 11), (0x60006c42, 3), (0x6000b1ec, 16)]))
      (.node
        (.leaf [(0x6000b224, 1), (0x6000b2ba, 9), (0x6000b2f4, 16), (0x6000b32a, 16)])
        (.leaf [(0x6000b35e, 16), (0x6000b390, 9), (0x6000b412, 16), (0x6000b448, 16)])))
    (.node
      (.node
        (.leaf [(0x6000b480, 8), (0x6000b4be, 12), (0x6001392e, 12), (0x6001398a, 6)])
        (.leaf [(0x600139c8, 16), (0x600139f0, 3), (0x60013a0e, 16), (0x60013a3c, 1)]))
      (.node
        (.leaf [(0x60013ccc, 16), (0x60013d00, 14), (0x60013df4, 16), (0x60013e28, 12)])
        (.leaf [(0x60013e5a, 1), (0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2),
          (0x60013eee, 3)])))) (.leaf none)
private theorem mCacheB2_0_valid : FCacheValid (p2AvoidAll) mCacheB2_0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def mCacheB2_1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x60006b4a, 6), (0x60006b7a, 2), (0x60006bda, 10), (0x60006c4c, 13)])
      (.leaf [(0x6001399a, 2), (0x60013a40, 3), (0x60013a5a, 9), (0x60013a7c, 16)]))
    (.node
      (.leaf [(0x60013aa2, 6), (0x60013ac2, 4), (0x60013ade, 5), (0x60013af0, 3)])
      (.leaf [(0x60013df4, 2), (0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 1),
        (0x60013ede, 2)]))) (.leaf none)
private theorem mCacheB2_1_valid : FCacheValid (p2AvoidAll) mCacheB2_1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def mCacheS3A1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x60006b2c, 13), (0x60006b5a, 16), (0x60006b7e, 15), (0x60006bba, 14),
        (0x60006bf4, 16), (0x60006c1c, 7)])
      (.leaf [(0x6000b4e6, 5), (0x6001392e, 12), (0x6001398a, 8), (0x600139c8, 16), (0x600139f0, 3),
        (0x60013a0e, 16)]))
    (.node
      (.leaf [(0x60013a3c, 4), (0x60013a5a, 9), (0x60013a7c, 16), (0x60013aa2, 6), (0x60013ac2, 4),
        (0x60013ade, 5)])
      (.leaf [(0x60013af0, 3), (0x60013df4, 2), (0x60013e68, 8), (0x60013e98, 16),
        (0x60013ece, 1), (0x60013ee8, 6)]))) (.leaf none)
private theorem mCacheS3A1_valid : FCacheValid (p2AvoidAll) mCacheS3A1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def mCacheS3A2 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x60006b4a, 6), (0x60006b7a, 2), (0x60006bda, 10), (0x60006c30, 7)])
      (.leaf [(0x60006c54, 11), (0x6001392e, 12), (0x60013af8, 13), (0x60013b32, 16)]))
    (.node
      (.leaf [(0x60013b64, 8), (0x60013bea, 7), (0x60013c0c, 3), (0x60013c2a, 10)])
      (.leaf [(0x60013df4, 2), (0x60013e68, 16), (0x60013e96, 1), (0x60013ee2, 8)]))) (.leaf none)
private theorem mCacheS3A2_valid : FCacheValid (p2AvoidAll) mCacheS3A2 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def mCacheS3B : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.leaf [(0x60006b5a, 9), (0x6000b4f8, 1), (0x6000b51a, 4), (0x6000b570, 9), (0x6000b5aa, 9),
      (0x60013e92, 9)])
    (.node
      (.leaf [(0x60013ede, 16), (0x60013f0a, 1), (0x60013f14, 16)])
      (.leaf [(0x60013f4e, 9), (0x60013f8e, 4), (0x60013fa6, 16), (0x60013fd8, 12)]))) (.leaf none)
private theorem mCacheS3B_valid : FCacheValid (p2AvoidAll) mCacheS3B :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def mVkRun (x : BitVec 32) : Option FState := do
  let s1 ← fRun mCacheVk0 x (p2FMmio none) 2 1 mPostDecSnap
  let s2 ← fRun mCacheVk x (p2FMmio none) 11 856 s1
  if !fSnapCheckTree 0x6000ae9a 857 mPostVkRegs mPostVkLo mPostVkHi s2 then none
  some s2

private theorem mVkRun_isSome (x : BitVec 32) : (mVkRun x).isSome = true := rfl

private theorem mVk_sound (env : MmioEnv 32) {x : BitVec 32} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches st0.tick mPostDecSnap st0) :
    ∃ st1, Boot0Steps env 857 st0 st1 ∧
      (∀ j, 0 < j → j < 857 → ∀ sj, Boot0Steps env j st0 sj → p2AvoidAll (pc32 sj) = true) ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches st0.tick mPostVkSnap st1 := by
  have hEnv := p2FMmio_none_agrees env st0.tick hNd
  have hRun := mVkRun_isSome x
  unfold mVkRun at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRun mCacheVk0 x (p2FMmio none) 2 1 mPostDecSnap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRun_sound env 2 1 mCacheVk0_valid hEnv hInv hM0 h1
    cases h2 : fRun mCacheVk x (p2FMmio none) 11 856 s1 with
    | none => rw [h2] at hRun; cases hRun
    | some s2 =>
      rw [h2] at hRun; dsimp only at hRun
      obtain ⟨st2, hB2, hInv2, hNs2, hNb2, _, hM2⟩ :=
        fRun_sound env 11 856 mCacheVk_valid hEnv hInv1 hM1 h2
      by_cases hC : fSnapCheckTree 0x6000ae9a 857 mPostVkRegs mPostVkLo mPostVkHi s2 = true
      · refine ⟨st2, boot0Steps_trans hB1.1 hB2.1, fun j hj1 hjLt sj hSj => ?_, hInv2,
          nonSramEq_trans hNs1 hNs2, boot0NoBioMmio_trans_steps hB1.1 hB2.1 hNb1 hNb2,
          fSnapCheckTree_sound (by decide) (by decide) (by decide) hM2 hC⟩
        exact hB2.2 (j - 1) (by omega) sj (boot0Steps_suffix_of_le hB1.1 hSj (by omega))
      · have hF : fSnapCheckTree 0x6000ae9a 857 mPostVkRegs mPostVkLo mPostVkHi s2 = false := by
          cases hc : fSnapCheckTree 0x6000ae9a 857 mPostVkRegs mPostVkLo mPostVkHi s2
          · rfl
          · exact absurd hc hC
        simp [hF] at hRun

private def mPostARun (x : BitVec 32) : Option FState := do
  let (s1, _) ← fRunProt mCachePostA x (p2FMmio none)
    0x611f_f5c4 0x611f_f684 false 12 1095 mPostVkSnap []
  if !fSnapCheckTree 0x60013eb4 1952 mPreMcRegs mPreMcLo mPreMcHi s1 then none
  some s1

private theorem mPostARun_isSome (x : BitVec 32) : (mPostARun x).isSome = true := rfl

private theorem mPostA_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 mPostVkSnap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1095 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 mPreMcSnap st1 ∧
      (∀ a : BitVec 32, 0x611f_f5c4 ≤ a.toNat → a.toNat < 0x611f_f684 →
        st1.mach.data.dmem.get? a = st0.mach.data.dmem.get? a) := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := mPostARun_isSome x
  unfold mPostARun at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunProt mCachePostA x (p2FMmio none)
      0x611f_f5c4 0x611f_f684 false 12 1095 mPostVkSnap [] with
  | none => rw [h1] at hRun; cases hRun
  | some p1 =>
    rcases p1 with ⟨s1, _⟩; rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, _, _, hB1, hInv1, hNs1, hNb1, _, hM1, hPr1, _, _, _⟩ :=
      fRunProt_sound env 12 1095 mCachePostA_valid hEnv hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60013eb4 1952 mPreMcRegs mPreMcLo mPreMcHi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC, hPr1⟩
    · have hF : fSnapCheckTree 0x60013eb4 1952 mPreMcRegs mPreMcLo mPreMcHi s1 = false := by
        cases hc : fSnapCheckTree 0x60013eb4 1952 mPreMcRegs mPreMcLo mPreMcHi s1
        · rfl
        · exact absurd hc hC
      simp [hF] at hRun

private theorem mMc30_ok (x : BitVec 32) :
    ((fSc1MemcpyIter mCacheGlue54 x (p2FMmio none) 0x611f_f5c4 0x611f_f684 30 mPreMcSnap).map
      fun s => fSnapCheckTree 0x60013eb4 22772 mMc30Regs mMc30Lo mMc30Hi s) = some true := rfl

private theorem mMc60_ok (x : BitVec 32) :
    ((fSc1MemcpyIter mCacheGlue54 x (p2FMmio none) 0x611f_f5c4 0x611f_f684 30 mMc30Snap).map
      fun s => fSnapCheckTree 0x60013eb4 43592 mMc60Regs mMc60Lo mMc60Hi s) = some true := rfl

private theorem mMc90_ok (x : BitVec 32) :
    ((fSc1MemcpyIter mCacheGlue54 x (p2FMmio none) 0x611f_f5c4 0x611f_f684 30 mMc60Snap).map
      fun s => fSnapCheckTree 0x60013eb4 64412 mMc90Regs mMc90Lo mMc90Hi s) = some true := rfl

private theorem mMc120_ok (x : BitVec 32) :
    ((fSc1MemcpyIter mCacheGlue54 x (p2FMmio none) 0x611f_f5c4 0x611f_f684 30 mMc90Snap).map
      fun s => fSnapCheckTree 0x60013eb4 85232 mMc120Regs mMc120Lo mMc120Hi s) = some true := rfl

private theorem mMc150_ok (x : BitVec 32) :
    ((fSc1MemcpyIter mCacheGlue54 x (p2FMmio none) 0x611f_f5c4 0x611f_f684 30 mMc120Snap).map
      fun s => fSnapCheckTree 0x60013eb4 106052 mMc150Regs mMc150Lo mMc150Hi s) = some true := rfl

private theorem mMc180_ok (x : BitVec 32) :
    ((fSc1MemcpyIter mCacheGlue54 x (p2FMmio none) 0x611f_f5c4 0x611f_f684 30 mMc150Snap).map
      fun s => fSnapCheckTree 0x60013eb4 126872 mMc180Regs mMc180Lo mMc180Hi s) = some true := rfl

private theorem mMc30_step (env : MmioEnv 32) {t0 dtOut : Nat} {x : BitVec 32}
    {st0 : MmioState 32} {sIn : FState} {rOut lOut hOut : FChunks (Nat × Nat)}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 sIn st0)
    (hReg : rOut.all (fun p => decide (p.1 < 32)) = true)
    (hLo : lOut.all (fun p => decide (p.1 < 4 ^ 7)) = true)
    (hHi : hOut.all (fun p => decide (p.1 < 4 ^ 6)) = true)
    (hOk : ((fSc1MemcpyIter mCacheGlue54 x (p2FMmio none) 0x611f_f5c4 0x611f_f684 30 sIn).map
      fun s => fSnapCheckTree 0x60013eb4 dtOut rOut lOut hOut s) = some true) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 20820 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 (mkFSnapTree 0x60013eb4 dtOut rOut lOut hOut) st1 ∧
      (∀ a : BitVec 32, 0x611f_f5c4 ≤ a.toNat → a.toNat < 0x611f_f684 →
        st1.mach.data.dmem.get? a = st0.mach.data.dmem.get? a) := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  cases h1 : fSc1MemcpyIter mCacheGlue54 x (p2FMmio none) 0x611f_f5c4 0x611f_f684 30 sIn with
  | none => rw [h1] at hOk; cases hOk
  | some s1 =>
    rw [h1] at hOk; simp only [Option.map_some, Option.some.injEq] at hOk
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1, hPr1⟩ :=
      fSc1MemcpyIter_sound env mCacheGlue54_valid hEnv (by decide) (by decide)
        (by decide) (by decide) (by decide) 30 hInv hM0 h1
    exact ⟨st1, hB1, hInv1, hNs1, hNb1, fSnapCheckTree_sound hReg hLo hHi hM1 hOk, hPr1⟩

private def mMcTailRun (x : BitVec 32) : Option FState := do
  let s1 : FState :=
    { mMc180Snap with
      pc := 0x6001_3ec2, dt := mMc180Snap.dt + 640,
      regs := ((mMc180Snap.regs.set 12 (0x60016884 + 512)).set 31 0x4002_0600).set 15 FUnk }
  let (s2, _) ← fRunProt mCacheGlue53 x (p2FMmio none)
    0x611f_f5c4 0x611f_f684 false 7 53 s1 []
  if !(s2.pc == 0x6001_3eb4 && s2.regs.get 12 == 0x60016a84 &&
      s2.regs.get 31 == 0x4002_0400 && s2.regs.get 13 == 0x4002_0580) then none
  let s3 : FState :=
    { s2 with
      pc := 0x6001_3ec2, dt := s2.dt + 480,
      regs := ((s2.regs.set 12 (0x60016a84 + 384)).set 31 0x4002_0580).set 15 FUnk }
  if !fSnapCheckTree 0x60013ec2 128045 mPostMcRegs mPostMcLo mPostMcHi s3 then none
  some s3

private theorem mMcTailRun_isSome (x : BitVec 32) : (mMcTailRun x).isSome = true := rfl

private theorem mMcTail_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 mMc180Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1173 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 mPostMcSnap st1 ∧
      (∀ a : BitVec 32, 0x611f_f5c4 ≤ a.toNat → a.toNat < 0x611f_f684 →
        st1.mach.data.dmem.get? a = st0.mach.data.dmem.get? a) := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hUnm : ∀ (n : Nat), n ≤ 128 → ∀ i < n,
      realUnmappedAddrB (BitVec.ofNat 32 (0x4002_0400 + 4 * i)) = true ∧
      isBioM0AddrB (BitVec.ofNat 32 (0x4002_0400 + 4 * i)) = false := fun n hn i hi => by
    have hN : (BitVec.ofNat 32 (0x4002_0400 + 4 * i)).toNat = 0x4002_0400 + 4 * i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x4002_0400 + 4 * i < 2 ^ 32)]
    exact ⟨by unfold realUnmappedAddrB; simp [hN]; omega, by unfold isBioM0AddrB; simp [hN]; omega⟩
  obtain ⟨st1, hB1, hDm1, hInv1, hNs1, hNb1, _, hM1⟩ :=
    f_memcpy_rom_to_mmio_pres env (avoidP := fun p => p2AvoidAll p = true)
      0x60016884 0x4002_0400 128 (by decide) (by decide) (by decide) (by decide) (by decide)
      (hUnm 128 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
      hInv hM0 rfl (by decide) (by decide) (by decide)
  have hRun := mMcTailRun_isSome x
  unfold mMcTailRun at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hG : fRunProt mCacheGlue53 x (p2FMmio none) 0x611f_f5c4 0x611f_f684 false 7 53
      { mMc180Snap with
        pc := 0x6001_3ec2, dt := mMc180Snap.dt + 640,
        regs := ((mMc180Snap.regs.set 12 (0x60016884 + 512)).set 31 0x4002_0600).set 15 FUnk }
      [] with
  | none => rw [hG] at hRun; cases hRun
  | some p2 =>
    rcases p2 with ⟨s2, _⟩; rw [hG] at hRun; dsimp only at hRun
    obtain ⟨st2, _, _, hB2, hInv2, hNs2, hNb2, _, hM2, hPr2, _, _, _⟩ :=
      fRunProt_sound env 7 53 mCacheGlue53_valid hEnv hInv1 hM1 hG
    split at hRun
    · cases hRun
    · rename_i hCond
      have hOk : (s2.pc == 0x6001_3eb4 && s2.regs.get 12 == 0x60016a84 &&
          s2.regs.get 31 == 0x4002_0400 && s2.regs.get 13 == 0x4002_0580) = true := by
        cases hc : (s2.pc == 0x6001_3eb4 && s2.regs.get 12 == 0x60016a84 &&
            s2.regs.get 31 == 0x4002_0400 && s2.regs.get 13 == 0x4002_0580)
        · exfalso; exact hCond (by simp [hc])
        · rfl
      simp only [Bool.and_eq_true, beq_iff_eq] at hOk
      obtain ⟨st3, hB3, hDm3, hInv3, hNs3, hNb3, _, hM3⟩ :=
        f_memcpy_rom_to_mmio_pres env (avoidP := fun p => p2AvoidAll p = true)
          0x60016a84 0x4002_0400 96 (by decide) (by decide) (by decide) (by decide) (by decide)
          (hUnm 96 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
          hInv2 hM2 hOk.1.1.1 hOk.1.1.2 hOk.1.2 hOk.2
      by_cases hC : fSnapCheckTree 0x60013ec2 128045 mPostMcRegs mPostMcLo mPostMcHi
          { s2 with
            pc := 0x6001_3ec2, dt := s2.dt + 480,
            regs := ((s2.regs.set 12 (0x60016a84 + 384)).set 31 0x4002_0580).set 15 FUnk } = true
      · exact ⟨st3, boot0StepsAvoids_trans (boot0StepsAvoids_trans hB1 hB2) hB3, hInv3,
          nonSramEq_trans hNs1 (nonSramEq_trans hNs2 hNs3),
          boot0NoBioMmio_trans_steps hB1.1 (boot0Steps_trans hB2.1 hB3.1) hNb1
            (boot0NoBioMmio_trans_steps hB2.1 hB3.1 hNb2 hNb3),
          fSnapCheckTree_sound (by decide) (by decide) (by decide) hM3 hC,
          fun a ha1 ha2 => by rw [hDm3, hPr2 a ha1 ha2, hDm1]⟩
      · have hF : fSnapCheckTree 0x60013ec2 128045 mPostMcRegs mPostMcLo mPostMcHi
            { s2 with
              pc := 0x6001_3ec2, dt := s2.dt + 480,
              regs := ((s2.regs.set 12 (0x60016a84 + 384)).set 31 0x4002_0580).set 15 FUnk } =
            false := by
          cases hc : fSnapCheckTree 0x60013ec2 128045 mPostMcRegs mPostMcLo mPostMcHi
            { s2 with
              pc := 0x6001_3ec2, dt := s2.dt + 480,
              regs := ((s2.regs.set 12 (0x60016a84 + 384)).set 31 0x4002_0580).set 15 FUnk }
          · rfl
          · exact absurd hc hC
        simp [hF] at hRun

private def mPostMcZeroSnap : FState :=
  mkFSnapTree 0x60013ec2 0 mPostMcRegs mPostMcLo mPostMcHi

private def mPostB1ZeroSnap : FState :=
  mkFSnapTree 0x60013e42 0 mPostB1Regs mPostB1Lo mPostB1Hi

private def mBurst1Run (x : BitVec 32) : Option FState := do
  let (s1, _) ← fRunProt mCacheB1 x (p2FMmio (some sc1Burst1Nats))
    0x611f_f5c4 0x611f_f684 false 13 2140 mPostMcZeroSnap []
  if !fSnapCheckTree 0x60013e42 2140 mPostB1Regs mPostB1Lo mPostB1Hi s1 then none
  some s1

private theorem mBurst1Run_isSome (x : BitVec 32) : (mBurst1Run x).isSome = true := rfl

private theorem mBurst1_sound (env0 : MmioEnv 32) {x : BitVec 32} {st0 : MmioState 32}
    (hNd0 : EnvNonDigestEq env0 fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches st0.tick mPostMcZeroSnap st0) :
    let env1 := withWordsFrom st0.tick env0 sc1Burst1Words
    ∃ st1, Boot0StepsAvoids env1 (fun p => p2AvoidAll p = true) 2140 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches st1.tick mPostB1ZeroSnap st1 ∧
      (∀ a : BitVec 32, 0x611f_f5c4 ≤ a.toNat → a.toNat < 0x611f_f684 →
        st1.mach.data.dmem.get? a = st0.mach.data.dmem.get? a) := by
  intro env1
  have hEnv := p2FMmio_withWordsFrom_agrees (t0 := st0.tick) (tStart := st0.tick)
    (env0 := env0) (ws := sc1Burst1Words) (Nat.le_refl _) hNd0
  have hRun := mBurst1Run_isSome x
  unfold mBurst1Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunProt mCacheB1 x (p2FMmio (some sc1Burst1Nats))
      0x611f_f5c4 0x611f_f684 false 13 2140 mPostMcZeroSnap [] with
  | none => rw [h1] at hRun; cases hRun
  | some p1 =>
    rcases p1 with ⟨s1, _⟩; rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, _, _, hB1, hInv1, hNs1, hNb1, _, hM1, hPr1, _, _, _⟩ :=
      fRunProt_sound env1 13 2140 mCacheB1_valid hEnv hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60013e42 2140 mPostB1Regs mPostB1Lo mPostB1Hi s1 = true
    · have hMS := fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC
      exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        ⟨hMS.1, hMS.2.1, (Nat.add_zero _).symm, hMS.2.2.2.1, hMS.2.2.2.2.1, hMS.2.2.2.2.2⟩, hPr1⟩
    · have hF : fSnapCheckTree 0x60013e42 2140 mPostB1Regs mPostB1Lo mPostB1Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60013e42 2140 mPostB1Regs mPostB1Lo mPostB1Hi s1
        · rfl
        · exact absurd hc hC
      simp [hF] at hRun

-- Dual-interval `fRunProt` helper (identifies two runs via `MmioByteSteps.deterministic`).
private theorem mRunProt2_sound (env : MmioEnv 32) {t0 pLo1 pHi1 pLo2 pHi2 : Nat} {x : BitVec 32}
    {cache : FCache} {fMmio : Nat → Nat → Nat → Nat}
    (fuel n : Nat) {s s1 s2 : FState} {acc1 acc2 : List (BitVec 32 × BitVec 32)}
    {st : MmioState 32}
    (hCache : FCacheValid p2AvoidAll cache) (hEnv : RxEnvAgrees t0 env (fMmioToRx fMmio))
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem) (hM : FStateMatches t0 s st)
    (h1 : fRunProt cache x fMmio pLo1 pHi1 false fuel n s [] = some (s1, acc1))
    (h2 : fRunProt cache x fMmio pLo2 pHi2 false fuel n s [] = some (s2, acc2)) :
    ∃ st', Boot0StepsAvoids env (fun p => p2AvoidAll p = true) n st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧ NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧ FStateMatches t0 s1 st' ∧
      (∀ a : BitVec 32, pLo1 ≤ a.toNat → a.toNat < pHi1 →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) ∧
      (∀ a : BitVec 32, pLo2 ≤ a.toNat → a.toNat < pHi2 →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) := by
  obtain ⟨st1, _, _, hB1, hInv1, hNs1, hNb1, _, hM1, hPr1, _, _, _⟩ :=
    fRunProt_sound env fuel n hCache hEnv hInv hM h1
  obtain ⟨st2, _, _, hB2, _, _, _, _, _, hPr2, _, _, _⟩ :=
    fRunProt_sound env fuel n hCache hEnv hInv hM h2
  have hEq : st1 = st2 := MmioByteSteps.deterministic hB1.1 hB2.1
  exact ⟨st1, hB1, hInv1, hNs1, hNb1, hM1, hPr1, hEq ▸ hPr2⟩

private def mPreS3ZeroSnap : FState :=
  mkFSnapTree 0x60013ee4 0 mPreS3Regs mPreS3Lo mPreS3Hi

private def mBurst2Run (x : BitVec 32) : Option FState := do
  -- 0..171: up to 0x6000_b220 (`SB x0, 688(sp)` -> 0x611f_f6dc)
  let (s1, _) ← fRunProt mCacheB2_0 x (p2FMmio (some sc1Burst2Nats))
    0x611f_f5c4 0x611f_f684 false 9 171 mPostB1ZeroSnap []
  if !(s1.pc == 0x6000_b220 && s1.regs.get 2 == 0x611f_f42c) then none
  let s2 : FState :=
    { s1 with pc := 0x6000_b224, dt := s1.dt + 1, sramHi := s1.sramHi.set 6 3511 FUnk }
  -- 172..638: 466 steps protecting [0x611f_f6dc, 0x611f_f6dd) AND [0x611f_f5c4, 0x611f_f684)
  let (s3, _) ← fRunProt mCacheB2_0 x (p2FMmio (some sc1Burst2Nats))
    0x611f_f6dc 0x611f_f6dd false 10 466 s2 []
  let (_, _)  ← fRunProt mCacheB2_0 x (p2FMmio (some sc1Burst2Nats))
    0x611f_f5c4 0x611f_f684 false 10 466 s2 []
  -- 638..639: 2-step LW/SW copy byte 0 (`0x611f_f6dc -> 0x611f_f894`)
  if !(s3.pc == 0x6001_3eb4 && s3.regs.get 12 == 0x611f_f6dc && s3.regs.get 31 == 0x611f_f894) then
    none
  let s4 : FState :=
    { s3 with
      pc := 0x6001_3eba, dt := s3.dt + 2,
      regs := s3.regs.set 15 FUnk, sramHi := s3.sramHi.set 6 3621 FUnk }
  -- 640..752: 112 steps protecting [0x611f_f894, 0x611f_f895) AND [0x611f_f5c4, 0x611f_f684)
  let (s5, _) ← fRunProt mCacheB2_0 x (p2FMmio (some sc1Burst2Nats))
    0x611f_f894 0x611f_f895 false 8 112 s4 []
  let (_, _)  ← fRunProt mCacheB2_0 x (p2FMmio (some sc1Burst2Nats))
    0x611f_f5c4 0x611f_f684 false 8 112 s4 []
  -- 752: LBU s0, 1128(sp) (`0x611f_f894`) = 0
  if !(s5.pc == 0x6000_b336 && s5.regs.get 2 == 0x611f_f42c) then none
  let s6 : FState := { s5 with pc := 0x6000_b33a, dt := s5.dt + 1, regs := s5.regs.set 8 0 }
  -- 753..1371 (618 steps) + 1371..1518 (147 steps)
  let (s7, _) ← fRunProt mCacheB2_0 x (p2FMmio (some sc1Burst2Nats))
    0x611f_f5c4 0x611f_f684 false 11 618 s6 []
  let (s8, _) ← fRunProt mCacheB2_1 x (p2FMmio (some sc1Burst2Nats))
    0x611f_f5c4 0x611f_f684 false 9 147 s7 []
  if !fSnapCheckTree 0x60013ee4 1518 mPreS3Regs mPreS3Lo mPreS3Hi s8 then none
  some s8

private theorem mBurst2Run_isSome (x : BitVec 32) : (mBurst2Run x).isSome = true := rfl

private theorem mBurst2_sound (env1 : MmioEnv 32) {x : BitVec 32} {st0 : MmioState 32}
    (hNd1 : EnvNonDigestEq env1 fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches st0.tick mPostB1ZeroSnap st0) :
    let env2 := withWordsFrom st0.tick env1 sc1Burst2Words
    ∃ st1, Boot0StepsAvoids env2 (fun p => p2AvoidAll p = true) 1518 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches st1.tick mPreS3ZeroSnap st1 ∧
      (∀ a : BitVec 32, 0x611f_f5c4 ≤ a.toNat → a.toNat < 0x611f_f684 →
        st1.mach.data.dmem.get? a = st0.mach.data.dmem.get? a) := by
  intro env2
  have hEnv := p2FMmio_withWordsFrom_agrees (t0 := st0.tick) (tStart := st0.tick)
    (env0 := env1) (ws := sc1Burst2Words) (Nat.le_refl _) hNd1
  have hDecB220 : boot0FetchDecode 0x6000_b220#32 = some (4, ⟨.SB .x0 ⟨.sp, .int64 688⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDecB336 : boot0FetchDecode 0x6000_b336#32 = some (4, ⟨.LBU .s0 ⟨.sp, .int64 1128⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hI688 : ((688 : Int64).toBitVec.setWidth 32).toNat = 688 := rfl
  have hI1128 : ((1128 : Int64).toBitVec.setWidth 32).toNat = 1128 := rfl
  have hRun := mBurst2Run_isSome x
  unfold mBurst2Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunProt mCacheB2_0 x (p2FMmio (some sc1Burst2Nats))
      0x611f_f5c4 0x611f_f684 false 9 171 mPostB1ZeroSnap [] with
  | none => rw [h1] at hRun; cases hRun
  | some p1 =>
    rcases p1 with ⟨s1, _⟩; rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, _, _, hB1, hInv1, hNs1, hNb1, _, hM1, hPr1, _, _, _⟩ :=
      fRunProt_sound env2 9 171 mCacheB2_0_valid hEnv hInv hM0 h1
    split at hRun
    · cases hRun
    · rename_i hC1
      have hOk1 : (s1.pc == 0x6000_b220 && s1.regs.get 2 == 0x611f_f42c) = true := by
        cases hc : (s1.pc == 0x6000_b220 && s1.regs.get 2 == 0x611f_f42c)
        · exfalso; exact hC1 (by simp [hc])
        · rfl
      simp only [Bool.and_eq_true, beq_iff_eq] at hOk1
      have hSp1 : s1.regs.get Reg.sp.toFin.val = 0x611f_f42c := hOk1.2
      have hX0_1 : s1.regs.get Reg.x0.toFin.val = 0 := rfl
      obtain ⟨st2, hB2, hInv2, hNs2, hNb2, _, hGet2, hNe2, hM2⟩ :=
        f_step_sb_sram_byte env2 (avoidP := fun p => p2AvoidAll p = true) 0x6000_b220#32
          .x0 .sp 688 hDecB220 (by decide) hInv1 hM1 hOk1.1 (by rw [hSp1]; decide)
          (by rw [hX0_1]; decide) (by rw [hSp1, hI688]; decide)
      have hM2' : FStateMatches st0.tick
          { s1 with
            pc := 0x6000_b224, dt := s1.dt + 1,
            sramHi := s1.sramHi.set 6 3511 FUnk } st2 := by
        simpa only [hSp1, hI688, show (0x611f_f42c + 688) % FUnk = 0x611f_f6dc by decide,
          show ¬(0x611f_f6dc < 0x6101_0000) by decide, show 0x611f_c000 ≤ 0x611f_f6dc by decide,
          ↓reduceIte, show ((0x6000_b220#32 : BitVec 32).toNat + 4) % FUnk = 0x6000_b224 by decide,
          show (0x611f_f6dc - 0x611f_c000) / 4 = 3511 by decide] using hM2
      cases h3a : fRunProt mCacheB2_0 x (p2FMmio (some sc1Burst2Nats)) 0x611f_f6dc 0x611f_f6dd
          false 10 466
          { s1 with pc := 0x6000_b224, dt := s1.dt + 1, sramHi := s1.sramHi.set 6 3511 FUnk }
          [] with
      | none => rw [h3a] at hRun; cases hRun
      | some p3a =>
        rcases p3a with ⟨s3, _⟩; rw [h3a] at hRun; dsimp only at hRun
        cases h3b : fRunProt mCacheB2_0 x (p2FMmio (some sc1Burst2Nats)) 0x611f_f5c4 0x611f_f684
            false 10 466
            { s1 with pc := 0x6000_b224, dt := s1.dt + 1, sramHi := s1.sramHi.set 6 3511 FUnk }
            [] with
        | none => rw [h3b] at hRun; cases hRun
        | some p3b =>
          rcases p3b with ⟨_, _⟩; rw [h3b] at hRun; dsimp only at hRun
          obtain ⟨st3, hB3, hInv3, hNs3, hNb3, hM3, hPr3a, hPr3b⟩ :=
            mRunProt2_sound env2 10 466 mCacheB2_0_valid hEnv hInv2 hM2' h3a h3b
          split at hRun
          · cases hRun
          · rename_i hC3
            have hOk3 : (s3.pc == 0x6001_3eb4 && s3.regs.get 12 == 0x611f_f6dc &&
                s3.regs.get 31 == 0x611f_f894) = true := by
              cases hc : (s3.pc == 0x6001_3eb4 && s3.regs.get 12 == 0x611f_f6dc &&
                  s3.regs.get 31 == 0x611f_f894)
              · exfalso; exact hC3 (by simp [hc])
              · rfl
            simp only [Bool.and_eq_true, beq_iff_eq] at hOk3
            have hB0_3 : st3.mach.data.dmem.get? 0x611f_f6dc#32 = some 0 := by
              rw [hPr3a 0x611f_f6dc#32 (by decide) (by decide)]
              rw [hSp1, hX0_1, hI688] at hGet2; exact hGet2
            obtain ⟨st4, hB4, hInv4, hNs4, hNb4, hB0_4, hPr4, hM4⟩ :=
              p2_step_lw_sw_copy_byte0 env2 hInv3 hM3 hOk3.1.1 hOk3.1.2 hOk3.2 hB0_3
            cases h5a : fRunProt mCacheB2_0 x (p2FMmio (some sc1Burst2Nats))
                0x611f_f894 0x611f_f895 false 8 112
                { s3 with
                  pc := 0x6001_3eba, dt := s3.dt + 2,
                  regs := s3.regs.set 15 FUnk, sramHi := s3.sramHi.set 6 3621 FUnk } [] with
            | none => rw [h5a] at hRun; cases hRun
            | some p5a =>
              rcases p5a with ⟨s5, _⟩; rw [h5a] at hRun; dsimp only at hRun
              cases h5b : fRunProt mCacheB2_0 x (p2FMmio (some sc1Burst2Nats))
                  0x611f_f5c4 0x611f_f684 false 8 112
                  { s3 with
                    pc := 0x6001_3eba, dt := s3.dt + 2,
                    regs := s3.regs.set 15 FUnk, sramHi := s3.sramHi.set 6 3621 FUnk } [] with
              | none => rw [h5b] at hRun; cases hRun
              | some p5b =>
                rcases p5b with ⟨_, _⟩; rw [h5b] at hRun; dsimp only at hRun
                obtain ⟨st5, hB5, hInv5, hNs5, hNb5, hM5, hPr5a, hPr5b⟩ :=
                  mRunProt2_sound env2 8 112 mCacheB2_0_valid hEnv hInv4 hM4 h5a h5b
                split at hRun
                · cases hRun
                · rename_i hC5
                  have hOk5 : (s5.pc == 0x6000_b336 && s5.regs.get 2 == 0x611f_f42c) = true := by
                    cases hc : (s5.pc == 0x6000_b336 && s5.regs.get 2 == 0x611f_f42c)
                    · exfalso; exact hC5 (by simp [hc])
                    · rfl
                  simp only [Bool.and_eq_true, beq_iff_eq] at hOk5
                  have hSp5 : s5.regs.get Reg.sp.toFin.val = 0x611f_f42c := hOk5.2
                  have hB0_5 : st5.mach.data.dmem.get? 0x611f_f894#32 = some 0 := by
                    rw [hPr5a 0x611f_f894#32 (by decide) (by decide)]; exact hB0_4
                  obtain ⟨st6, hB6, hDm6, hInv6, hNs6, hNb6, _, hM6⟩ :=
                    f_step_lbu_sram_byte env2 (avoidP := fun p => p2AvoidAll p = true)
                      0x6000_b336#32 .s0 .sp 1128 0 hDecB336 (by decide) hInv5 hM5 hOk5.1
                      (by rw [hSp5]; decide) (by rw [hSp5, hI1128]; exact hB0_5)
                  have hM6' : FStateMatches st0.tick
                      { s5 with
                        pc := 0x6000_b33a, dt := s5.dt + 1,
                        regs := s5.regs.set 8 0 } st6 := by
                    simpa only [
                      show ((0x6000_b336#32 : BitVec 32).toNat + 4) % FUnk = 0x6000_b33a by decide,
                      show Reg.s0.toFin.val = 8 by decide, show (0 : UInt8).toNat = 0 by decide]
                      using hM6
                  cases h7 : fRunProt mCacheB2_0 x (p2FMmio (some sc1Burst2Nats))
                      0x611f_f5c4 0x611f_f684 false 11 618
                      { s5 with
                        pc := 0x6000_b33a, dt := s5.dt + 1,
                        regs := s5.regs.set 8 0 } [] with
                  | none => rw [h7] at hRun; cases hRun
                  | some p7 =>
                    rcases p7 with ⟨s7, _⟩; rw [h7] at hRun; dsimp only at hRun
                    obtain ⟨st7, _, _, hB7, hInv7, hNs7, hNb7, _, hM7, hPr7, _, _, _⟩ :=
                      fRunProt_sound env2 11 618 mCacheB2_0_valid hEnv hInv6 hM6' h7
                    cases h8 : fRunProt mCacheB2_1 x (p2FMmio (some sc1Burst2Nats))
                        0x611f_f5c4 0x611f_f684 false 9 147 s7 [] with
                    | none => rw [h8] at hRun; cases hRun
                    | some p8 =>
                      rcases p8 with ⟨s8, _⟩; rw [h8] at hRun; dsimp only at hRun
                      obtain ⟨st8, _, _, hB8, hInv8, hNs8, hNb8, _, hM8, hPr8, _, _, _⟩ :=
                        fRunProt_sound env2 9 147 mCacheB2_1_valid hEnv hInv7 hM7 h8
                      by_cases hC8 :
                          fSnapCheckTree 0x60013ee4 1518 mPreS3Regs mPreS3Lo mPreS3Hi s8 = true
                      · have hMS := fSnapCheckTree_sound (by decide) (by decide) (by decide) hM8 hC8
                        have hB14 := boot0StepsAvoids_trans
                          (boot0StepsAvoids_trans (boot0StepsAvoids_trans hB1 hB2) hB3) hB4
                        have hB58 := boot0StepsAvoids_trans
                          (boot0StepsAvoids_trans (boot0StepsAvoids_trans hB5 hB6) hB7) hB8
                        have hNb14 := boot0NoBioMmio_trans_steps hB1.1
                          (boot0Steps_trans hB2.1 (boot0Steps_trans hB3.1 hB4.1)) hNb1
                          (boot0NoBioMmio_trans_steps hB2.1 (boot0Steps_trans hB3.1 hB4.1) hNb2
                            (boot0NoBioMmio_trans_steps hB3.1 hB4.1 hNb3 hNb4))
                        have hNb58 := boot0NoBioMmio_trans_steps hB5.1
                          (boot0Steps_trans hB6.1 (boot0Steps_trans hB7.1 hB8.1)) hNb5
                          (boot0NoBioMmio_trans_steps hB6.1 (boot0Steps_trans hB7.1 hB8.1) hNb6
                            (boot0NoBioMmio_trans_steps hB7.1 hB8.1 hNb7 hNb8))
                        refine ⟨st8, boot0StepsAvoids_trans hB14 hB58, hInv8,
                          nonSramEq_trans hNs1 (nonSramEq_trans hNs2 (nonSramEq_trans hNs3
                            (nonSramEq_trans hNs4 (nonSramEq_trans hNs5 (nonSramEq_trans hNs6
                              (nonSramEq_trans hNs7 hNs8)))))),
                          boot0NoBioMmio_trans_steps hB14.1 hB58.1 hNb14 hNb58,
                          ⟨hMS.1, hMS.2.1, (Nat.add_zero _).symm,
                            hMS.2.2.2.1, hMS.2.2.2.2.1, hMS.2.2.2.2.2⟩,
                          fun a ha1 ha2 => ?_⟩
                        have hNe2' : a ≠ BitVec.ofNat 32 ((s1.regs.get Reg.sp.toFin.val +
                            ((688 : Int64).toBitVec.setWidth 32).toNat) % FUnk) := by
                          rw [hSp1, hI688]; intro hEq; have hN := congrArg BitVec.toNat hEq
                          rw [show (BitVec.ofNat 32 ((0x611f_f42c + 688) % FUnk)).toNat =
                            0x611f_f6dc by decide] at hN; omega
                        rw [hPr8 a ha1 ha2, hPr7 a ha1 ha2, hDm6, hPr5b a ha1 ha2, hPr4 a ha1 ha2,
                            hPr3b a ha1 ha2, hNe2 a hNe2', hPr1 a ha1 ha2]
                      · have hF :
                            fSnapCheckTree 0x60013ee4 1518 mPreS3Regs mPreS3Lo mPreS3Hi s8 =
                            false := by
                          cases hc : fSnapCheckTree 0x60013ee4 1518 mPreS3Regs mPreS3Lo mPreS3Hi s8
                          · rfl
                          · exact absurd hc hC8
                        simp [hF] at hRun

-- Site 3A (2067518 -> 2067914, 396 steps): promotes lo[6163] & preserves MemHasVerifyingKey.
private def mS3MidZeroSnap : FState :=
  mkFSnapTree 0x60013e92 0 mS3MidRegs mS3MidLo mS3MidHi

@[expose] public def mVerifyStZeroSnap : FState :=
  mkFSnapTree 0x60013816 0 mVerifyStRegs mVerifyStLo mVerifyStHi

private def mSite3ARun (x : BitVec 32) : Option FState := do
  -- 2067518: SB a4=7 -> [0x6100_6024] (lo 6153)
  let s0 := mPreS3ZeroSnap
  if !(s0.pc == 0x6001_3ee4 && s0.regs.get 13 == 0x6100_6024 && s0.regs.get 14 == 7) then none
  let s1 : FState :=
    { s0 with pc := 0x6001_3ee8, dt := s0.dt + 1, sramLo := s0.sramLo.set 7 6153 FUnk }
  -- 2067519..2067773: 254 steps protecting [0x6100_6024, 0x6100_6025) & [0x611f_f5c4, 0x611f_f684)
  let (s2, _) ← fRunProt mCacheS3A1 x (p2FMmio none) 0x6100_6024 0x6100_6025 false 9 254 s1 []
  let (_, _)  ← fRunProt mCacheS3A1 x (p2FMmio none) 0x611f_f5c4 0x611f_f684 false 9 254 s1 []
  -- 2067773: LBU a4 <- [0x6100_6024] (= 7)
  if !(s2.pc == 0x6001_3ede && s2.regs.get 11 == 0x6100_6024) then none
  let s3 : FState :=
    { s2 with pc := 0x6001_3ee2, dt := s2.dt + 1, regs := s2.regs.set 14 7 }
  -- 2067774: 1 step (0x6001_3ee2)
  let (s4, _) ← fRunProt mCacheS3A2 x (p2FMmio none) 0x611f_f5c4 0x611f_f684 false 2 1 s3 []
  -- 2067775: SB a4=7 -> [0x6100_604c] (byte 0 of lo[6163])
  if !(s4.pc == 0x6001_3ee4 && s4.regs.get 13 == 0x6100_604c && s4.regs.get 14 == 7) then none
  let s5 : FState :=
    { s4 with pc := 0x6001_3ee8, dt := s4.dt + 1, sramLo := s4.sramLo.set 7 6163 FUnk }
  -- 2067776..2067901: 125 steps protecting [0x6100_604c, 0x6100_6050) & [0x611f_f5c4, 0x611f_f684)
  let (s6, _) ← fRunProt mCacheS3A2 x (p2FMmio none) 0x6100_604c 0x6100_6050 false 8 125 s5 []
  let (_, _)  ← fRunProt mCacheS3A2 x (p2FMmio none) 0x611f_f5c4 0x611f_f684 false 8 125 s5 []
  -- 2067901: SB a7=0xa4 -> [0x6100_604d]
  if !(s6.pc == 0x6001_3e8e && s6.regs.get 13 == 0x6100_604d && s6.regs.get 17 == 0xa4) then none
  let s7 : FState :=
    { s6 with pc := 0x6001_3e92, dt := s6.dt + 1, sramLo := s6.sramLo.set 7 6163 FUnk }
  let (s8, _) ← fRunProt mCacheS3A2 x (p2FMmio none) 0x6100_604c 0x6100_6050 false 4 5 s7 []
  let (_, _)  ← fRunProt mCacheS3A2 x (p2FMmio none) 0x611f_f5c4 0x611f_f684 false 4 5 s7 []
  -- 2067907: SB a7=0xb8 -> [0x6100_604e]
  if !(s8.pc == 0x6001_3e8e && s8.regs.get 13 == 0x6100_604e && s8.regs.get 17 == 0xb8) then none
  let s9 : FState :=
    { s8 with pc := 0x6001_3e92, dt := s8.dt + 1, sramLo := s8.sramLo.set 7 6163 FUnk }
  let (s10, _) ← fRunProt mCacheS3A2 x (p2FMmio none) 0x6100_604c 0x6100_6050 false 4 5 s9 []
  let (_, _)   ← fRunProt mCacheS3A2 x (p2FMmio none) 0x611f_f5c4 0x611f_f684 false 4 5 s9 []
  -- 2067913: SB a7=0x54 -> [0x6100_604f] -> promote lo[6163] := 0x54b8_a407!
  if !(s10.pc == 0x6001_3e8e && s10.regs.get 13 == 0x6100_604f && s10.regs.get 17 == 0x54) then none
  let s11 : FState :=
    { s10 with pc := 0x6001_3e92, dt := s10.dt + 1, sramLo := s10.sramLo.set 7 6163 0x54b8_a407 }
  if !fSnapCheckTree 0x60013e92 396 mS3MidRegs mS3MidLo mS3MidHi s11 then none
  some s11

private theorem mSite3ARun_isSome (x : BitVec 32) : (mSite3ARun x).isSome = true := rfl

private def mSite3BRun (x : BitVec 32) : Option FState := do
  -- 2067914..2068048: 134 steps protecting [0x611f_f5c4, 0x611f_f684)
  let (s12, _) ← fRunProt mCacheS3B x (p2FMmio none)
    0x611f_f5c4 0x611f_f684 false 9 134 mS3MidZeroSnap []
  -- 2068048: SB a4=0x41 -> [0x6100_606c] (byte 68 of sc1Msg!)
  if !(s12.pc == 0x6001_3ee4 && s12.regs.get 13 == 0x6100_606c && s12.regs.get 14 == 0x41) then
    none
  let s13 : FState :=
    { s12 with pc := 0x6001_3ee8, dt := s12.dt + 1, sramLo := s12.sramLo.set 7 6171 FUnk }
  -- 2068049..2068150: 101 steps protecting [0x6100_606c, 0x6100_606d) & [0x611f_f5c4, 0x611f_f684)
  let (s14, _) ← fRunProt mCacheS3B x (p2FMmio none) 0x6100_606c 0x6100_606d false 8 101 s13 []
  let (_, _)   ← fRunProt mCacheS3B x (p2FMmio none) 0x611f_f5c4 0x611f_f684 false 8 101 s13 []
  if !fSnapCheckTree 0x60013816 236 mVerifyStRegs mVerifyStLo mVerifyStHi s14 then none
  some s14

private theorem mSite3BRun_isSome (x : BitVec 32) : (mSite3BRun x).isSome = true := rfl

private theorem mSite3A_sound (env : MmioEnv 32) {x : BitVec 32} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches st0.tick mPreS3ZeroSnap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 396 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches st1.tick mS3MidZeroSnap st1 ∧
      (∀ a : BitVec 32, 0x611f_f5c4 ≤ a.toNat → a.toNat < 0x611f_f684 →
        st1.mach.data.dmem.get? a = st0.mach.data.dmem.get? a) := by
  have hEnv := p2FMmio_none_agrees env st0.tick hNd
  have hDecEe4 : boot0FetchDecode 0x6001_3ee4#32 = some (4, ⟨.SB .a4 ⟨.a3, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDecEde : boot0FetchDecode 0x6001_3ede#32 = some (4, ⟨.LBU .a4 ⟨.a1, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDecE8e : boot0FetchDecode 0x6001_3e8e#32 = some (4, ⟨.SB .a7 ⟨.a3, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hI0 : ((0 : Int64).toBitVec.setWidth 32).toNat = 0 := rfl
  have hRun := mSite3ARun_isSome x
  unfold mSite3ARun at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  have hS0Ok : (mPreS3ZeroSnap.pc == 0x6001_3ee4 &&
      mPreS3ZeroSnap.regs.get 13 == 0x6100_6024 && mPreS3ZeroSnap.regs.get 14 == 7) = true := by
    decide
  simp only [hS0Ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRun
  simp only [Bool.and_eq_true, beq_iff_eq] at hS0Ok
  have hA3_0 : mPreS3ZeroSnap.regs.get Reg.a3.toFin.val = 0x6100_6024 := hS0Ok.1.2
  have hA4_0 : mPreS3ZeroSnap.regs.get Reg.a4.toFin.val = 7 := hS0Ok.2
  obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hGet1, hNe1, hM1⟩ :=
    f_step_sb_sram_byte env (avoidP := fun p => p2AvoidAll p = true) 0x6001_3ee4#32 .a4 .a3 0
      hDecEe4 (by decide) hInv hM0 hS0Ok.1.1 (by rw [hA3_0]; decide)
      (by rw [hA4_0]; decide) (by rw [hA3_0, hI0]; decide)
  have hM1' : FStateMatches st0.tick
      { mPreS3ZeroSnap with
        pc := 0x6001_3ee8, dt := mPreS3ZeroSnap.dt + 1,
        sramLo := mPreS3ZeroSnap.sramLo.set 7 6153 FUnk } st1 := by
    simpa only [hA3_0, hI0, show (0x6100_6024 + 0) % FUnk = 0x6100_6024 by decide,
      show 0x6100_6024 < 0x6101_0000 by decide, show ¬(0x611f_c000 ≤ 0x6100_6024) by decide,
      ↓reduceIte, show ((0x6001_3ee4#32 : BitVec 32).toNat + 4) % FUnk = 0x6001_3ee8 by decide,
      show (0x6100_6024 - 0x6100_0000) / 4 = 6153 by decide] using hM1
  cases h2a : fRunProt mCacheS3A1 x (p2FMmio none) 0x6100_6024 0x6100_6025 false 9 254
      { mPreS3ZeroSnap with
        pc := 0x6001_3ee8, dt := mPreS3ZeroSnap.dt + 1,
        sramLo := mPreS3ZeroSnap.sramLo.set 7 6153 FUnk } [] with
  | none => rw [h2a] at hRun; cases hRun
  | some p2a =>
    rcases p2a with ⟨s2, _⟩; rw [h2a] at hRun; dsimp only at hRun
    cases h2b : fRunProt mCacheS3A1 x (p2FMmio none) 0x611f_f5c4 0x611f_f684 false 9 254
        { mPreS3ZeroSnap with
          pc := 0x6001_3ee8, dt := mPreS3ZeroSnap.dt + 1,
          sramLo := mPreS3ZeroSnap.sramLo.set 7 6153 FUnk } [] with
    | none => rw [h2b] at hRun; cases hRun
    | some p2b =>
      rcases p2b with ⟨_, _⟩; rw [h2b] at hRun; dsimp only at hRun
      obtain ⟨st2, hB2, hInv2, hNs2, hNb2, hM2, hPr2a, hPr2b⟩ :=
        mRunProt2_sound env 9 254 mCacheS3A1_valid hEnv hInv1 hM1' h2a h2b
      split at hRun
      · cases hRun
      · rename_i hC2
        have hOk2 : (s2.pc == 0x6001_3ede && s2.regs.get 11 == 0x6100_6024) = true := by
          cases hc : (s2.pc == 0x6001_3ede && s2.regs.get 11 == 0x6100_6024)
          · exfalso; exact hC2 (by simp [hc])
          · rfl
        simp only [Bool.and_eq_true, beq_iff_eq] at hOk2
        have hA1_2 : s2.regs.get Reg.a1.toFin.val = 0x6100_6024 := hOk2.2
        have hGet2 : st2.mach.data.dmem.get? 0x6100_6024#32 = some 7 := by
          rw [hPr2a 0x6100_6024#32 (by decide) (by decide)]
          rw [hA3_0, hA4_0, hI0] at hGet1; exact hGet1
        obtain ⟨st3, hB3, hDm3, hInv3, hNs3, hNb3, _, hM3⟩ :=
          f_step_lbu_sram_byte env (avoidP := fun p => p2AvoidAll p = true) 0x6001_3ede#32
            .a4 .a1 0 7 hDecEde (by decide) hInv2 hM2 hOk2.1
            (by rw [hA1_2]; decide) (by rw [hA1_2, hI0]; exact hGet2)
        have hM3' : FStateMatches st0.tick
            { s2 with pc := 0x6001_3ee2, dt := s2.dt + 1, regs := s2.regs.set 14 7 } st3 := by
          simpa only [show ((0x6001_3ede#32 : BitVec 32).toNat + 4) % FUnk = 0x6001_3ee2 by decide,
            show Reg.a4.toFin.val = 14 by decide, show (7 : UInt8).toNat = 7 by decide] using hM3
        cases h4 : fRunProt mCacheS3A2 x (p2FMmio none) 0x611f_f5c4 0x611f_f684 false 2 1
            { s2 with pc := 0x6001_3ee2, dt := s2.dt + 1, regs := s2.regs.set 14 7 } [] with
        | none => rw [h4] at hRun; cases hRun
        | some p4 =>
          rcases p4 with ⟨s4, _⟩; rw [h4] at hRun; dsimp only at hRun
          obtain ⟨st4, _, _, hB4, hInv4, hNs4, hNb4, _, hM4, hPr4, _, _, _⟩ :=
            fRunProt_sound env 2 1 mCacheS3A2_valid hEnv hInv3 hM3' h4
          split at hRun
          · cases hRun
          · rename_i hC4
            have hOk4 : (s4.pc == 0x6001_3ee4 && s4.regs.get 13 == 0x6100_604c &&
                s4.regs.get 14 == 7) = true := by
              cases hc : (s4.pc == 0x6001_3ee4 && s4.regs.get 13 == 0x6100_604c &&
                  s4.regs.get 14 == 7)
              · exfalso; exact hC4 (by simp [hc])
              · rfl
            simp only [Bool.and_eq_true, beq_iff_eq] at hOk4
            have hA3_4 : s4.regs.get Reg.a3.toFin.val = 0x6100_604c := hOk4.1.2
            have hA4_4 : s4.regs.get Reg.a4.toFin.val = 7 := hOk4.2
            obtain ⟨st5, hB5, hInv5, hNs5, hNb5, _, hGet5, hNe5, hM5⟩ :=
              f_step_sb_sram_byte env (avoidP := fun p => p2AvoidAll p = true) 0x6001_3ee4#32
                .a4 .a3 0 hDecEe4 (by decide) hInv4 hM4 hOk4.1.1
                (by rw [hA3_4]; decide) (by rw [hA4_4]; decide) (by rw [hA3_4, hI0]; decide)
            have hM5' : FStateMatches st0.tick
                { s4 with
                  pc := 0x6001_3ee8, dt := s4.dt + 1,
                  sramLo := s4.sramLo.set 7 6163 FUnk } st5 := by
              simpa only [hA3_4, hI0, show (0x6100_604c + 0) % FUnk = 0x6100_604c by decide,
                show 0x6100_604c < 0x6101_0000 by decide,
                show ¬(0x611f_c000 ≤ 0x6100_604c) by decide, ↓reduceIte,
                show ((0x6001_3ee4#32 : BitVec 32).toNat + 4) % FUnk = 0x6001_3ee8 by decide,
                show (0x6100_604c - 0x6100_0000) / 4 = 6163 by decide] using hM5
            cases h6a : fRunProt mCacheS3A2 x (p2FMmio none) 0x6100_604c 0x6100_6050 false 8 125
                { s4 with
                  pc := 0x6001_3ee8, dt := s4.dt + 1,
                  sramLo := s4.sramLo.set 7 6163 FUnk } [] with
            | none => rw [h6a] at hRun; cases hRun
            | some p6a =>
              rcases p6a with ⟨s6, _⟩; rw [h6a] at hRun; dsimp only at hRun
              cases h6b : fRunProt mCacheS3A2 x (p2FMmio none) 0x611f_f5c4 0x611f_f684 false 8 125
                  { s4 with
                    pc := 0x6001_3ee8, dt := s4.dt + 1,
                    sramLo := s4.sramLo.set 7 6163 FUnk } [] with
              | none => rw [h6b] at hRun; cases hRun
              | some p6b =>
                rcases p6b with ⟨_, _⟩; rw [h6b] at hRun; dsimp only at hRun
                obtain ⟨st6, hB6, hInv6, hNs6, hNb6, hM6, hPr6a, hPr6b⟩ :=
                  mRunProt2_sound env 8 125 mCacheS3A2_valid hEnv hInv5 hM5' h6a h6b
                split at hRun
                · cases hRun
                · rename_i hC6
                  have hOk6 : (s6.pc == 0x6001_3e8e && s6.regs.get 13 == 0x6100_604d &&
                      s6.regs.get 17 == 0xa4) = true := by
                    cases hc : (s6.pc == 0x6001_3e8e && s6.regs.get 13 == 0x6100_604d &&
                        s6.regs.get 17 == 0xa4)
                    · exfalso; exact hC6 (by simp [hc])
                    · rfl
                  simp only [Bool.and_eq_true, beq_iff_eq] at hOk6
                  have hA3_6 : s6.regs.get Reg.a3.toFin.val = 0x6100_604d := hOk6.1.2
                  have hA7_6 : s6.regs.get Reg.a7.toFin.val = 0xa4 := hOk6.2
                  obtain ⟨st7, hB7, hInv7, hNs7, hNb7, _, hGet7, hNe7, hM7⟩ :=
                    f_step_sb_sram_byte env (avoidP := fun p => p2AvoidAll p = true) 0x6001_3e8e#32
                      .a7 .a3 0 hDecE8e (by decide) hInv6 hM6 hOk6.1.1
                      (by rw [hA3_6]; decide) (by rw [hA7_6]; decide) (by rw [hA3_6, hI0]; decide)
                  have hM7' : FStateMatches st0.tick
                      { s6 with
                        pc := 0x6001_3e92, dt := s6.dt + 1,
                        sramLo := s6.sramLo.set 7 6163 FUnk } st7 := by
                    simpa only [hA3_6, hI0, show (0x6100_604d + 0) % FUnk = 0x6100_604d by decide,
                      show 0x6100_604d < 0x6101_0000 by decide,
                      show ¬(0x611f_c000 ≤ 0x6100_604d) by decide, ↓reduceIte,
                      show ((0x6001_3e8e#32 : BitVec 32).toNat + 4) % FUnk = 0x6001_3e92 by decide,
                      show (0x6100_604d - 0x6100_0000) / 4 = 6163 by decide] using hM7
                  cases h8a : fRunProt mCacheS3A2 x (p2FMmio none) 0x6100_604c 0x6100_6050 false 4 5
                      { s6 with
                        pc := 0x6001_3e92, dt := s6.dt + 1,
                        sramLo := s6.sramLo.set 7 6163 FUnk } [] with
                  | none => rw [h8a] at hRun; cases hRun
                  | some p8a =>
                    rcases p8a with ⟨s8, _⟩; rw [h8a] at hRun; dsimp only at hRun
                    cases h8b : fRunProt mCacheS3A2 x (p2FMmio none)
                        0x611f_f5c4 0x611f_f684 false 4 5
                        { s6 with
                          pc := 0x6001_3e92, dt := s6.dt + 1,
                          sramLo := s6.sramLo.set 7 6163 FUnk } [] with
                    | none => rw [h8b] at hRun; cases hRun
                    | some p8b =>
                      rcases p8b with ⟨_, _⟩; rw [h8b] at hRun; dsimp only at hRun
                      obtain ⟨st8, hB8, hInv8, hNs8, hNb8, hM8, hPr8a, hPr8b⟩ :=
                        mRunProt2_sound env 4 5 mCacheS3A2_valid hEnv hInv7 hM7' h8a h8b
                      split at hRun
                      · cases hRun
                      · rename_i hC8
                        have hOk8 : (s8.pc == 0x6001_3e8e && s8.regs.get 13 == 0x6100_604e &&
                            s8.regs.get 17 == 0xb8) = true := by
                          cases hc : (s8.pc == 0x6001_3e8e && s8.regs.get 13 == 0x6100_604e &&
                              s8.regs.get 17 == 0xb8)
                          · exfalso; exact hC8 (by simp [hc])
                          · rfl
                        simp only [Bool.and_eq_true, beq_iff_eq] at hOk8
                        have hA3_8 : s8.regs.get Reg.a3.toFin.val = 0x6100_604e := hOk8.1.2
                        have hA7_8 : s8.regs.get Reg.a7.toFin.val = 0xb8 := hOk8.2
                        obtain ⟨st9, hB9, hInv9, hNs9, hNb9, _, hGet9, hNe9, hM9⟩ :=
                          f_step_sb_sram_byte env (avoidP := fun p => p2AvoidAll p = true)
                            0x6001_3e8e#32 .a7 .a3 0 hDecE8e (by decide) hInv8 hM8 hOk8.1.1
                            (by rw [hA3_8]; decide) (by rw [hA7_8]; decide)
                            (by rw [hA3_8, hI0]; decide)
                        have hM9' : FStateMatches st0.tick
                            { s8 with
                              pc := 0x6001_3e92, dt := s8.dt + 1,
                              sramLo := s8.sramLo.set 7 6163 FUnk } st9 := by
                          simpa only [hA3_8, hI0,
                            show (0x6100_604e + 0) % FUnk = 0x6100_604e by decide,
                            show 0x6100_604e < 0x6101_0000 by decide,
                            show ¬(0x611f_c000 ≤ 0x6100_604e) by decide, ↓reduceIte,
                            show ((0x6001_3e8e#32 : BitVec 32).toNat + 4) % FUnk = 0x6001_3e92 by
                              decide,
                            show (0x6100_604e - 0x6100_0000) / 4 = 6163 by decide] using hM9
                        cases h10a : fRunProt mCacheS3A2 x (p2FMmio none)
                            0x6100_604c 0x6100_6050 false 4 5
                            { s8 with
                              pc := 0x6001_3e92, dt := s8.dt + 1,
                              sramLo := s8.sramLo.set 7 6163 FUnk } [] with
                        | none => rw [h10a] at hRun; cases hRun
                        | some p10a =>
                          rcases p10a with ⟨s10, _⟩; rw [h10a] at hRun; dsimp only at hRun
                          cases h10b : fRunProt mCacheS3A2 x (p2FMmio none)
                              0x611f_f5c4 0x611f_f684 false 4 5
                              { s8 with
                                pc := 0x6001_3e92, dt := s8.dt + 1,
                                sramLo := s8.sramLo.set 7 6163 FUnk } [] with
                          | none => rw [h10b] at hRun; cases hRun
                          | some p10b =>
                            rcases p10b with ⟨_, _⟩; rw [h10b] at hRun; dsimp only at hRun
                            obtain ⟨st10, hB10, hInv10, hNs10, hNb10, hM10, hPr10a, hPr10b⟩ :=
                              mRunProt2_sound env 4 5 mCacheS3A2_valid hEnv hInv9 hM9' h10a h10b
                            split at hRun
                            · cases hRun
                            · rename_i hC10
                              have hOk10 : (s10.pc == 0x6001_3e8e &&
                                  s10.regs.get 13 == 0x6100_604f &&
                                  s10.regs.get 17 == 0x54) = true := by
                                cases hc : (s10.pc == 0x6001_3e8e &&
                                    s10.regs.get 13 == 0x6100_604f && s10.regs.get 17 == 0x54)
                                · exfalso; exact hC10 (by simp [hc])
                                · rfl
                              simp only [Bool.and_eq_true, beq_iff_eq] at hOk10
                              have hA3_10 : s10.regs.get Reg.a3.toFin.val = 0x6100_604f := hOk10.1.2
                              have hA7_10 : s10.regs.get Reg.a7.toFin.val = 0x54 := hOk10.2
                              obtain ⟨st11, hB11, hInv11, hNs11, hNb11, _, hGet11, hNe11, hM11⟩ :=
                                f_step_sb_sram_byte env (avoidP := fun p => p2AvoidAll p = true)
                                  0x6001_3e8e#32 .a7 .a3 0 hDecE8e (by decide) hInv10 hM10 hOk10.1.1
                                  (by rw [hA3_10]; decide) (by rw [hA7_10]; decide)
                                  (by rw [hA3_10, hI0]; decide)
                              have hM11a : FStateMatches st0.tick
                                  { s10 with
                                    pc := 0x6001_3e92, dt := s10.dt + 1,
                                    sramLo := s10.sramLo.set 7 6163 FUnk } st11 := by
                                simpa only [hA3_10, hI0,
                                  show (0x6100_604f + 0) % FUnk = 0x6100_604f by decide,
                                  show 0x6100_604f < 0x6101_0000 by decide,
                                  show ¬(0x611f_c000 ≤ 0x6100_604f) by decide, ↓reduceIte,
                                  show ((0x6001_3e8e#32 : BitVec 32).toNat + 4) % FUnk =
                                    0x6001_3e92 by decide,
                                  show (0x6100_604f - 0x6100_0000) / 4 = 6163 by decide] using hM11
                              have hW0 : st11.mach.data.dmem.get?
                                  (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * 6163)) = some 7 := by
                                rw [hNe11 _ (by rw [hA3_10, hI0]; decide),
                                    hPr10a _ (by decide) (by decide),
                                    hNe9 _ (by rw [hA3_8, hI0]; decide),
                                    hPr8a _ (by decide) (by decide),
                                    hNe7 _ (by rw [hA3_6, hI0]; decide),
                                    hPr6a _ (by decide) (by decide)]
                                rw [hA3_4, hA4_4, hI0] at hGet5; exact hGet5
                              have hW1 : st11.mach.data.dmem.get?
                                  (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * 6163 + 1)) =
                                  some 0xa4 := by
                                rw [hNe11 _ (by rw [hA3_10, hI0]; decide),
                                    hPr10a _ (by decide) (by decide),
                                    hNe9 _ (by rw [hA3_8, hI0]; decide),
                                    hPr8a _ (by decide) (by decide)]
                                rw [hA3_6, hA7_6, hI0] at hGet7; exact hGet7
                              have hW2 : st11.mach.data.dmem.get?
                                  (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * 6163 + 2)) =
                                  some 0xb8 := by
                                rw [hNe11 _ (by rw [hA3_10, hI0]; decide),
                                    hPr10a _ (by decide) (by decide)]
                                rw [hA3_8, hA7_8, hI0] at hGet9; exact hGet9
                              have hW3 : st11.mach.data.dmem.get?
                                  (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * 6163 + 3)) =
                                  some 0x54 := by
                                rw [hA3_10, hA7_10, hI0] at hGet11; exact hGet11
                              have hM11b := f_sramLo_word_of_4bytes (wIdx := 6163) (b0 := 7)
                                (b1 := 0xa4) (b2 := 0xb8) (b3 := 0x54)
                                hM11a (by decide) hW0 hW1 hW2 hW3
                              have hM11b' : FStateMatches st0.tick
                                  { s10 with
                                    pc := 0x6001_3e92, dt := s10.dt + 1,
                                    sramLo :=
                                      (s10.sramLo.set 7 6163 FUnk).set 7 6163 0x54b8_a407 }
                                  st11 := hM11b
                              have hM11c : FStateMatches st0.tick
                                  { s10 with
                                    pc := 0x6001_3e92, dt := s10.dt + 1,
                                    sramLo := s10.sramLo.set 7 6163 0x54b8_a407 } st11 := by
                                refine ⟨hM11b'.1, hM11b'.2.1, hM11b'.2.2.1, hM11b'.2.2.2.1,
                                  fun i hi hlt => ?_, hM11b'.2.2.2.2.2⟩
                                have hG :
                                    ((s10.sramLo.set 7 6163 FUnk).set 7 6163 0x54b8_a407).get 7 i =
                                    (s10.sramLo.set 7 6163 0x54b8_a407).get 7 i := by
                                  by_cases hE : 6163 = i
                                  · subst hE; rw [Tree4.get_set_same, Tree4.get_set_same]
                                  · rw [Tree4.get_set_ne 7 _ 6163 i _ (by decide) hi hE,
                                        Tree4.get_set_ne 7 _ 6163 i _ (by decide) hi hE,
                                        Tree4.get_set_ne 7 _ 6163 i _ (by decide) hi hE]
                                have h1 := hM11b'.2.2.2.2.1 i hi (by change _ < FUnk; rwa [hG])
                                change Mem.loadInt st11.mach.data.dmem _ 4 = some (_ : Int)
                                rwa [← hG]
                              by_cases hC11 : fSnapCheckTree 0x60013e92 396 mS3MidRegs mS3MidLo
                                  mS3MidHi
                                    { s10 with
                                      pc := 0x6001_3e92, dt := s10.dt + 1,
                                      sramLo := s10.sramLo.set 7 6163 0x54b8_a407 } = true
                              · have hMS :=
                                  fSnapCheckTree_sound (by decide) (by decide) (by decide)
                                    hM11c hC11
                                have hB_1_6 := boot0StepsAvoids_trans (boot0StepsAvoids_trans
                                  (boot0StepsAvoids_trans (boot0StepsAvoids_trans
                                    (boot0StepsAvoids_trans hB1 hB2) hB3) hB4) hB5) hB6
                                have hB_7_11 := boot0StepsAvoids_trans (boot0StepsAvoids_trans
                                  (boot0StepsAvoids_trans (boot0StepsAvoids_trans hB7 hB8) hB9)
                                    hB10) hB11
                                have hBAll := boot0StepsAvoids_trans hB_1_6 hB_7_11
                                have hNsAll := nonSramEq_trans hNs1 (nonSramEq_trans hNs2
                                  (nonSramEq_trans hNs3 (nonSramEq_trans hNs4 (nonSramEq_trans hNs5
                                    (nonSramEq_trans hNs6 (nonSramEq_trans hNs7
                                      (nonSramEq_trans hNs8 (nonSramEq_trans hNs9
                                        (nonSramEq_trans hNs10 hNs11)))))))))
                                have hNb_1_6 := boot0NoBioMmio_trans_steps hB1.1
                                  (boot0Steps_trans hB2.1 (boot0Steps_trans hB3.1
                                    (boot0Steps_trans hB4.1 (boot0Steps_trans hB5.1 hB6.1)))) hNb1
                                  (boot0NoBioMmio_trans_steps hB2.1 (boot0Steps_trans hB3.1
                                    (boot0Steps_trans hB4.1 (boot0Steps_trans hB5.1 hB6.1))) hNb2
                                  (boot0NoBioMmio_trans_steps hB3.1 (boot0Steps_trans hB4.1
                                    (boot0Steps_trans hB5.1 hB6.1)) hNb3
                                  (boot0NoBioMmio_trans_steps hB4.1 (boot0Steps_trans hB5.1 hB6.1)
                                    hNb4 (boot0NoBioMmio_trans_steps hB5.1 hB6.1 hNb5 hNb6))))
                                have hNb_7_11 := boot0NoBioMmio_trans_steps hB7.1
                                  (boot0Steps_trans hB8.1 (boot0Steps_trans hB9.1
                                    (boot0Steps_trans hB10.1 hB11.1))) hNb7
                                  (boot0NoBioMmio_trans_steps hB8.1 (boot0Steps_trans hB9.1
                                    (boot0Steps_trans hB10.1 hB11.1)) hNb8
                                  (boot0NoBioMmio_trans_steps hB9.1 (boot0Steps_trans hB10.1 hB11.1)
                                    hNb9 (boot0NoBioMmio_trans_steps hB10.1 hB11.1 hNb10 hNb11)))
                                have hNbAll :=
                                  boot0NoBioMmio_trans_steps hB_1_6.1 hB_7_11.1 hNb_1_6 hNb_7_11
                                have hNeVk : ∀ (a : BitVec 32), 0x611f_f5c4 ≤ a.toNat →
                                    a.toNat < 0x611f_f684 → ∀ (v : Nat), v < 0x6101_0000 →
                                    a ≠ BitVec.ofNat 32 v := fun a ha1 _ v hv hEq => by
                                  have hN := congrArg BitVec.toNat hEq
                                  rw [BitVec.toNat_ofNat,
                                    Nat.mod_eq_of_lt (by omega : v < 2 ^ 32)] at hN; omega
                                refine ⟨st11, hBAll, hInv11, hNsAll, hNbAll,
                                  ⟨hMS.1, hMS.2.1, (Nat.add_zero _).symm,
                                    hMS.2.2.2.1, hMS.2.2.2.2.1, hMS.2.2.2.2.2⟩,
                                  fun a ha1 ha2 => ?_⟩
                                have hK := hNeVk a ha1 ha2
                                rw [hNe11 a (by rw [hA3_10, hI0]; exact hK _ (by decide)),
                                    hPr10b a ha1 ha2,
                                    hNe9 a (by rw [hA3_8, hI0]; exact hK _ (by decide)),
                                    hPr8b a ha1 ha2,
                                    hNe7 a (by rw [hA3_6, hI0]; exact hK _ (by decide)),
                                    hPr6b a ha1 ha2,
                                    hNe5 a (by rw [hA3_4, hI0]; exact hK _ (by decide)),
                                    hPr4 a ha1 ha2, hDm3, hPr2b a ha1 ha2,
                                    hNe1 a (by rw [hA3_0, hI0]; exact hK _ (by decide))]
                              · have hF : fSnapCheckTree 0x60013e92 396 mS3MidRegs mS3MidLo mS3MidHi
                                    { s10 with
                                      pc := 0x6001_3e92, dt := s10.dt + 1,
                                      sramLo := s10.sramLo.set 7 6163 0x54b8_a407 } = false := by
                                  cases hc : fSnapCheckTree 0x60013e92 396 mS3MidRegs mS3MidLo
                                      mS3MidHi
                                        { s10 with
                                          pc := 0x6001_3e92, dt := s10.dt + 1,
                                          sramLo := s10.sramLo.set 7 6163 0x54b8_a407 }
                                  · rfl
                                  · exact absurd hc hC11
                                simp [hF] at hRun

private theorem mSite3B_sound (env : MmioEnv 32) {x : BitVec 32} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches st0.tick mS3MidZeroSnap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 236 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches st1.tick mVerifyStZeroSnap st1 ∧
      st1.mach.data.dmem.get? 0x6100_606c#32 = some 0x41 ∧
      (∀ a : BitVec 32, 0x611f_f5c4 ≤ a.toNat → a.toNat < 0x611f_f684 →
        st1.mach.data.dmem.get? a = st0.mach.data.dmem.get? a) := by
  have hEnv := p2FMmio_none_agrees env st0.tick hNd
  have hDecEe4 : boot0FetchDecode 0x6001_3ee4#32 = some (4, ⟨.SB .a4 ⟨.a3, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hI0 : ((0 : Int64).toBitVec.setWidth 32).toNat = 0 := rfl
  have hRun := mSite3BRun_isSome x
  unfold mSite3BRun at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h12 : fRunProt mCacheS3B x (p2FMmio none)
      0x611f_f5c4 0x611f_f684 false 9 134 mS3MidZeroSnap [] with
  | none => rw [h12] at hRun; cases hRun
  | some p12 =>
    rcases p12 with ⟨s12, _⟩; rw [h12] at hRun; dsimp only at hRun
    obtain ⟨st12, _, _, hB12, hInv12, hNs12, hNb12, _, hM12, hPr12, _, _, _⟩ :=
      fRunProt_sound env 9 134 mCacheS3B_valid hEnv hInv hM0 h12
    split at hRun
    · cases hRun
    · rename_i hC12
      have hOk12 : (s12.pc == 0x6001_3ee4 && s12.regs.get 13 == 0x6100_606c &&
          s12.regs.get 14 == 0x41) = true := by
        cases hc : (s12.pc == 0x6001_3ee4 && s12.regs.get 13 == 0x6100_606c &&
            s12.regs.get 14 == 0x41)
        · exfalso; exact hC12 (by simp [hc])
        · rfl
      simp only [Bool.and_eq_true, beq_iff_eq] at hOk12
      have hA3_12 : s12.regs.get Reg.a3.toFin.val = 0x6100_606c := hOk12.1.2
      have hA4_12 : s12.regs.get Reg.a4.toFin.val = 0x41 := hOk12.2
      obtain ⟨st13, hB13, hInv13, hNs13, hNb13, _, hGet13, hNe13, hM13⟩ :=
        f_step_sb_sram_byte env (avoidP := fun p => p2AvoidAll p = true) 0x6001_3ee4#32 .a4 .a3 0
          hDecEe4 (by decide) hInv12 hM12 hOk12.1.1 (by rw [hA3_12]; decide)
          (by rw [hA4_12]; decide) (by rw [hA3_12, hI0]; decide)
      have hM13' : FStateMatches st0.tick
          { s12 with
            pc := 0x6001_3ee8, dt := s12.dt + 1,
            sramLo := s12.sramLo.set 7 6171 FUnk } st13 := by
        simpa only [hA3_12, hI0, show (0x6100_606c + 0) % FUnk = 0x6100_606c by decide,
          show 0x6100_606c < 0x6101_0000 by decide, show ¬(0x611f_c000 ≤ 0x6100_606c) by decide,
          ↓reduceIte, show ((0x6001_3ee4#32 : BitVec 32).toNat + 4) % FUnk = 0x6001_3ee8 by decide,
          show (0x6100_606c - 0x6100_0000) / 4 = 6171 by decide] using hM13
      cases h14a : fRunProt mCacheS3B x (p2FMmio none) 0x6100_606c 0x6100_606d false 8 101
          { s12 with
            pc := 0x6001_3ee8, dt := s12.dt + 1,
            sramLo := s12.sramLo.set 7 6171 FUnk } [] with
      | none => rw [h14a] at hRun; cases hRun
      | some p14a =>
        rcases p14a with ⟨s14, _⟩; rw [h14a] at hRun; dsimp only at hRun
        cases h14b : fRunProt mCacheS3B x (p2FMmio none) 0x611f_f5c4 0x611f_f684 false 8 101
            { s12 with
              pc := 0x6001_3ee8, dt := s12.dt + 1,
              sramLo := s12.sramLo.set 7 6171 FUnk } [] with
        | none => rw [h14b] at hRun; cases hRun
        | some p14b =>
          rcases p14b with ⟨_, _⟩; rw [h14b] at hRun; dsimp only at hRun
          obtain ⟨st14, hB14, hInv14, hNs14, hNb14, hM14, hPr14a, hPr14b⟩ :=
            mRunProt2_sound env 8 101 mCacheS3B_valid hEnv hInv13 hM13' h14a h14b
          by_cases hC14 :
              fSnapCheckTree 0x60013816 236 mVerifyStRegs mVerifyStLo mVerifyStHi s14 = true
          · have hMS := fSnapCheckTree_sound (by decide) (by decide) (by decide) hM14 hC14
            have hB68 : st14.mach.data.dmem.get? 0x6100_606c#32 = some 0x41 := by
              rw [hPr14a 0x6100_606c#32 (by decide) (by decide)]
              rw [hA3_12, hA4_12, hI0] at hGet13; exact hGet13
            have hNeVk : ∀ (a : BitVec 32), 0x611f_f5c4 ≤ a.toNat → a.toNat < 0x611f_f684 →
                a ≠ BitVec.ofNat 32 0x6100_606c := fun a ha1 _ hEq => by
              have hN := congrArg BitVec.toNat hEq
              rw [show (BitVec.ofNat 32 0x6100_606c).toNat = 0x6100_606c by decide] at hN; omega
            refine ⟨st14, boot0StepsAvoids_trans (boot0StepsAvoids_trans hB12 hB13) hB14,
              hInv14, nonSramEq_trans hNs12 (nonSramEq_trans hNs13 hNs14),
              boot0NoBioMmio_trans_steps hB12.1 (boot0Steps_trans hB13.1 hB14.1) hNb12
                (boot0NoBioMmio_trans_steps hB13.1 hB14.1 hNb13 hNb14),
              ⟨hMS.1, hMS.2.1, (Nat.add_zero _).symm, hMS.2.2.2.1, hMS.2.2.2.2.1, hMS.2.2.2.2.2⟩,
              hB68, fun a ha1 ha2 => ?_⟩
            rw [hPr14b a ha1 ha2, hNe13 a (by rw [hA3_12, hI0]; exact hNeVk a ha1 ha2),
              hPr12 a ha1 ha2]
          · have hF : fSnapCheckTree 0x60013816 236 mVerifyStRegs mVerifyStLo mVerifyStHi s14 =
                false := by
              cases hc : fSnapCheckTree 0x60013816 236 mVerifyStRegs mVerifyStLo mVerifyStHi s14
              · rfl
              · exact absurd hc hC14
            simp [hF] at hRun

private theorem mPostDec_check :
    fPostCryptoCheck sc1PreEndFSnap mPostDecRegs mPostDecLo mPostDecHi
      0x611f_ea9c 0x611f_f42c 0x611f_f83c 0x611f_f8e0
      [(2, 0x611f_f42c)] (some (3599, 1)) = true := by decide

private theorem mPostSt_check :
    fPostCryptoCheck mVerifyStZeroSnap sc1Erase1StartRegs sc1Erase1StartLo sc1Erase1StartHi
      0x611f_c000 0x611f_f42c 0 0 [(2, 0x611f_f42c), (10, 0)] none = true := by decide

private theorem mPostStU_check :
    fPostCryptoCheck mVerifyStZeroSnap vstPostURegs vstPostULo vstPostUHi
      0x611f_c000 0x611f_f42c 0 0 [(2, 0x611f_f42c)] none = true := by decide

private theorem mPrePk0_check :
    ((List.range 32).all fun i =>
      fSramByte? 6 0x611f_c000 sc1PreEndFSnap.sramHi (0x611f_f954 + i) ==
        some (UInt8.ofBitVec ((bao1xBoot0Pubkeys ⟨0, by decide⟩).pk.extractLsb' (8 * i) 8))) =
      true := by decide

private theorem mSc1Msg68_check :
    ((List.range 68).all fun i =>
      fSramByte? 7 0x6100_0000 mVerifyStZeroSnap.sramLo (0x6100_6028 + i) ==
        some ((sc1MsgBytes.take 68).getD i 0)) = true := by decide

private theorem mSc1Sig64_check :
    ((List.range 64).all fun i =>
      fSramByte? 6 0x611f_c000 mVerifyStZeroSnap.sramHi (0x611f_f714 + i) ==
        some ((sc1RBytes ++ sc1SBytes).getD i 0)) = true := by decide

public section

/-- **Phase 2 Part 2 (`DECOMP_sc1 → val_copy_vk → Sc1Memcpy → VERIFY_ST`, `<= std3`):**
Constructs causal `envSc1` (patching Burst 1, Burst 2, and `sc1ChalMsg`), executes `DECOMP_sc1` +
`val_copy_vk` + `Sc1Memcpy` + `Sc1PostB` + `VERIFY_ST`, and delivers `stPostSt` at `0x6000_b5c4`
matching `sc1Erase1StartSnap` once `0x6000_b5c4` no-revisit holds! -/
theorem fiveCore_sc1_mid_trace (x : BitVec 32) {stDecomp : MmioState 32}
    (hInv : FiveCoreRealMemInv x stDecomp.mach.data.dmem)
    (hM : FStateMatches 0 sc1PreEndFSnap stDecomp) :
    ∃ (envSc1 : MmioEnv 32) (nMid : Nat) (_stVerifySt stPostSt : MmioState 32),
      (∀ t < stDecomp.tick, ∀ addr w, envSc1.mmioRead t addr w = earlyEnv.mmioRead t addr w) ∧
      EnvNonDigestEq envSc1 fiveCoreBaseEnv ∧
      Boot0StepsAvoids envSc1 ValSafePc nMid stDecomp stPostSt ∧
      FiveCoreRealMemInv x stPostSt.mach.data.dmem ∧
      NonSramEq stDecomp.mach.data.dmem stPostSt.mach.data.dmem ∧
      Boot0NoBioMmio stDecomp stPostSt ∧
      FStateMatches stPostSt.tick sc1Erase1StartSnap stPostSt := by
  have hPk0 := p2_memLoadPk32_of_fState ⟨0, by decide⟩ hM mPrePk0_check
  obtain ⟨nDec, stVk0, A0, hBDec, _, hNbDec, hInvVk0, hNsDec, hPcVk0, hSpVk0, hCalDec, hMemDec,
      hTagVk0, hDecA0, hExtA0, hAvDecFn⟩ :=
    fiveCore_decomp_exec earlyEnv ⟨0, by decide⟩ stDecomp hInv
      (by rw [hM.2.1]; rfl) (by exact hM.2.2.2.1 .sp (by decide))
      (by exact hM.2.2.2.1 .ra (by decide)) (by exact hM.2.2.2.1 .a0 (by decide))
      (by exact hM.2.2.2.1 .a1 (by decide)) hPk0
  have hBDecAv : Boot0StepsAvoids earlyEnv (fun p => isCryptoPcB p = true) nDec stDecomp stVk0 :=
    hAvDecFn fun stAv hPcAv hLAv hSpAv hCalAv hMemAv hInvAv =>
      sc1_decomp_noRev earlyEnv earlyEnv_nonDigestEq hM hPcAv hLAv hSpAv hCalAv hMemAv hInvAv
  have hMVk0 : FStateMatches stVk0.tick mPostDecSnap stVk0 :=
    fPostCryptoCheck_sound (by decide) hPcVk0 hM hCalDec
      (fun a h1 h2 => hMemDec a (by omega))
      (fun q hq r hr => by
        simp only [List.mem_singleton] at hq; subst hq
        have : r = .sp := Reg.toFin_inj.mp (Fin.ext hr); subst this; exact hSpVk0)
      (fun p hp => by
        rcases p with ⟨idx, val⟩
        have hEq := Option.some.inj hp
        have hi : 3599 = idx := (Prod.mk.inj hEq).1
        have hv : 1 = val := (Prod.mk.inj hEq).2
        subst hi; subst hv
        have hAddr : RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * 3599) = 0x611f_f83c#32 := by decide
        rw [hAddr]; exact hTagVk0)
      mPostDec_check
  obtain ⟨stAfterVk, hBVk, _, hInvAfterVk, hNsVk, hNbVk, hMAfterVk⟩ :=
    mVk_sound earlyEnv earlyEnv_nonDigestEq hInvVk0 hMVk0
  have hBVkSafe : Boot0StepsAvoids earlyEnv ValSafePc 857 stVk0 stAfterVk :=
    sc1_vk_safe earlyEnv earlyEnv_nonDigestEq hM hInvVk0 hPcVk0 hSpVk0 hCalDec hMemDec hTagVk0 hBVk
  have hS11Vk0 : stVk0.mach.data.regs.get .s11 =
      BOOT0_START + 0xbc#32 + BitVec.ofNat 32 (36 * (⟨0, by decide⟩ : Fin 4).val) := by
    have h := hMVk0.2.2.2.1 .s11 (by decide)
    rwa [show BitVec.ofNat 32 (mPostDecSnap.regs.get Reg.s11.toFin.val) =
      BOOT0_START + 0xbc#32 + BitVec.ofNat 32 (36 * (⟨0, by decide⟩ : Fin 4).val) by decide] at h
  obtain ⟨_, _, stVkSym, hVS1, _, _, hVS2, _, hVS3, _, hVk0⟩ :=
    fiveCore_val_copy_vk_symbolic earlyEnv ⟨0, by decide⟩ hInvVk0 hPcVk0 hSpVk0
      (hMVk0.2.2.2.1 .s0 (by decide)) (hMVk0.2.2.2.1 .s8 (by decide)) hS11Vk0
      (hMVk0.2.2.2.2.1 2 (by decide) (by decide)) (hMVk0.2.2.2.2.1 3 (by decide) (by decide))
      (hMVk0.2.2.2.2.1 5 (by decide) (by decide)) (hMVk0.2.2.2.2.1 6 (by decide) (by decide))
      (hMVk0.2.2.2.2.1 7 (by decide) (by decide)) (hMVk0.2.2.2.2.1 6144 (by decide) (by decide))
      (hMVk0.2.2.2.2.1 6145 (by decide) (by decide)) hTagVk0 hDecA0 hExtA0
  have hVkEq : stVkSym = stAfterVk :=
    MmioByteSteps.deterministic (boot0Steps_trans (boot0Steps_trans hVS1 hVS2) hVS3) hBVk
  have hVkAfter : MemHasVerifyingKey stAfterVk.mach.data.dmem 0x611f_f5c4#32
      (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk :=
    hVkEq ▸ hVk0
  obtain ⟨stPreMc, hBPostA, hInvPreMc, hNsPostA, hNbPostA, hMPreMc, hPrPostA⟩ :=
    mPostA_sound earlyEnv earlyEnv_nonDigestEq hInvAfterVk hMAfterVk
  obtain ⟨stMc30, hBMc30, hInvMc30, hNsMc30, hNbMc30, hMMc30, hPrMc30⟩ :=
    mMc30_step earlyEnv earlyEnv_nonDigestEq hInvPreMc hMPreMc
      (by decide) (by decide) (by decide) (mMc30_ok x)
  obtain ⟨stMc60, hBMc60, hInvMc60, hNsMc60, hNbMc60, hMMc60, hPrMc60⟩ :=
    mMc30_step earlyEnv earlyEnv_nonDigestEq hInvMc30 hMMc30
      (by decide) (by decide) (by decide) (mMc60_ok x)
  obtain ⟨stMc90, hBMc90, hInvMc90, hNsMc90, hNbMc90, hMMc90, hPrMc90⟩ :=
    mMc30_step earlyEnv earlyEnv_nonDigestEq hInvMc60 hMMc60
      (by decide) (by decide) (by decide) (mMc90_ok x)
  obtain ⟨stMc120, hBMc120, hInvMc120, hNsMc120, hNbMc120, hMMc120, hPrMc120⟩ :=
    mMc30_step earlyEnv earlyEnv_nonDigestEq hInvMc90 hMMc90
      (by decide) (by decide) (by decide) (mMc120_ok x)
  obtain ⟨stMc150, hBMc150, hInvMc150, hNsMc150, hNbMc150, hMMc150, hPrMc150⟩ :=
    mMc30_step earlyEnv earlyEnv_nonDigestEq hInvMc120 hMMc120
      (by decide) (by decide) (by decide) (mMc150_ok x)
  obtain ⟨stMc180, hBMc180, hInvMc180, hNsMc180, hNbMc180, hMMc180, hPrMc180⟩ :=
    mMc30_step earlyEnv earlyEnv_nonDigestEq hInvMc150 hMMc150
      (by decide) (by decide) (by decide) (mMc180_ok x)
  obtain ⟨stPostMc, hBMcTail, hInvPostMc, hNsMcTail, hNbMcTail, hMPostMc, hPrMcTail⟩ :=
    mMcTail_sound earlyEnv earlyEnv_nonDigestEq hInvMc180 hMMc180
  have hBToPostMcAv : Boot0StepsAvoids earlyEnv ValSafePc _ stDecomp stPostMc :=
    boot0StepsAvoids_trans (valSafePc_of_boot0StepsAvoids_crypto hBDecAv)
      (boot0StepsAvoids_trans hBVkSafe (valSafePc_of_boot0StepsAvoids_p2
        (boot0StepsAvoids_trans hBPostA (boot0StepsAvoids_trans hBMc30
          (boot0StepsAvoids_trans hBMc60 (boot0StepsAvoids_trans hBMc90
            (boot0StepsAvoids_trans hBMc120 (boot0StepsAvoids_trans hBMc150
              (boot0StepsAvoids_trans hBMc180 hBMcTail)))))))))
  have hBToPostMc := hBToPostMcAv.1
  have hMPostMcZ : FStateMatches stPostMc.tick mPostMcZeroSnap stPostMc :=
    ⟨hMPostMc.1, hMPostMc.2.1, (Nat.add_zero _).symm,
      hMPostMc.2.2.2.1, hMPostMc.2.2.2.2.1, hMPostMc.2.2.2.2.2⟩
  -- Causal Burst 1 at stPostMc.tick
  let env1 := withWordsFrom stPostMc.tick earlyEnv sc1Burst1Words
  have hNd1 : EnvNonDigestEq env1 fiveCoreBaseEnv :=
    envNonDigestEq_trans (withWordsFrom_nonDigestEq _ _ _) earlyEnv_nonDigestEq
  obtain ⟨stPostB1, hBB1, hInvPostB1, hNsB1, hNbB1, hMPostB1, hPrB1⟩ :=
    mBurst1_sound earlyEnv earlyEnv_nonDigestEq hInvPostMc hMPostMcZ
  -- Causal Burst 2 at stPostB1.tick
  let env2 := withWordsFrom stPostB1.tick env1 sc1Burst2Words
  have hNd2 : EnvNonDigestEq env2 fiveCoreBaseEnv :=
    envNonDigestEq_trans (withWordsFrom_nonDigestEq _ _ _) hNd1
  obtain ⟨stPreS3, hBB2, hInvPreS3, hNsB2, hNbB2, hMPreS3, hPrB2⟩ :=
    mBurst2_sound env1 hNd1 hInvPostB1 hMPostB1
  obtain ⟨stS3Mid, hBS3A, hInvS3M, hNsS3A, hNbS3A, hMS3M, hPrS3A⟩ :=
    mSite3A_sound env2 hNd2 hInvPreS3 hMPreS3
  obtain ⟨stVerifySt, hBS3B, hInvVSt, hNsS3B, hNbS3B, hMVSt, hByte68, hPrS3B⟩ :=
    mSite3B_sound env2 hNd2 hInvS3M hMS3M
  have hBS3 := boot0StepsAvoids_trans hBS3A hBS3B
  have hNsS3 := nonSramEq_trans hNsS3A hNsS3B
  have hNbS3 := boot0NoBioMmio_trans_steps hBS3A.1 hBS3B.1 hNbS3A hNbS3B
  -- Assemble MemHasVerifyingKey, MemReadsBytes sc1MsgBytes, sc1Sig64 at stVerifySt!
  have hVkVSt : MemHasVerifyingKey stVerifySt.mach.data.dmem 0x611f_f5c4#32
      (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk :=
    memHasVerifyingKey_of_bytes_eq (by decide) hVkAfter fun a ha1 ha2 => by
      have ha1' : 0x611f_f5c4 ≤ a.toNat := ha1
      have ha2' : a.toNat < 0x611f_f684 := ha2
      rw [hPrS3B a ha1' ha2', hPrS3A a ha1' ha2', hPrB2 a ha1' ha2', hPrB1 a ha1' ha2',
          hPrMcTail a ha1' ha2', hPrMc180 a ha1' ha2', hPrMc150 a ha1' ha2', hPrMc120 a ha1' ha2',
          hPrMc90 a ha1' ha2', hPrMc60 a ha1' ha2', hPrMc30 a ha1' ha2', hPrPostA a ha1' ha2']
  have hMsg68 := p2_sramLo_bytes_of_fState (baseAddr := 0x6100_6028) (bs := sc1MsgBytes.take 68)
    hMVSt (by decide) mSc1Msg68_check
  have hSc1MsgLen : sc1MsgBytes.length = 69 := by decide
  have hMsgVSt : MemReadsBytes stVerifySt.mach.data.dmem 0x6100_6028#32 sc1MsgBytes := by
    intro i hi
    by_cases h68 : i < 68
    · have h1 := hMsg68 i (by simp [hSc1MsgLen]; omega)
      have hTake : (sc1MsgBytes.take 68).getD i 0 = sc1MsgBytes.getD i 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h68]
      rw [hTake] at h1; exact p2_memLoadU8_of_get? h1
    · have hi68 : i = 68 := by omega
      subst hi68
      rw [show (0x6100_6028#32 : BitVec 32) + BitVec.ofNat 32 68 = 0x6100_606c#32 by decide]
      have h68Val : sc1MsgBytes.getD 68 0 = 0x41 := by decide
      rw [h68Val]; exact p2_memLoadU8_of_get? hByte68
  have hSigVSt := p2_sramHi_bytes_of_fState (baseAddr := 0x611f_f714) (bs := sc1RBytes ++ sc1SBytes)
    hMVSt (by decide) mSc1Sig64_check
  -- Execute VERIFY_ST!
  obtain ⟨_, stPostSt, hBVSt, hNbVSt, hInvPostSt, hNsVSt, hPcPostSt, hSpPostSt,
      hCalVSt, hMemVSt, _, hA0VSt⟩ :=
    fiveCore_verify_st_exec env2 stVerifySt hNd2 hInvVSt
      (by rw [hMVSt.2.1]; rfl) (hMVSt.2.2.2.1 .sp (by decide)) (hMVSt.2.2.2.1 .ra (by decide))
      (hMVSt.2.2.2.1 .a0 (by decide)) (hMVSt.2.2.2.1 .a1 (by decide))
      (hMVSt.2.2.2.1 .a2 (by decide)) (hMVSt.2.2.2.1 .a3 (by decide))
      hVkVSt hMsgVSt (fun i hi => hSigVSt i
        (by simpa [show (sc1RBytes ++ sc1SBytes).length = 64 by decide] using hi))
  -- Lift earlier Boot0Steps causally to envSc1 := withDigestFrom stVerifySt.tick env2 sc1ChalMsg.
  let envSc1 := withDigestFrom stVerifySt.tick env2 sc1ChalMsg
  have hTk1 := boot0Steps_tick_eq hBToPostMc
  have hTk2 := boot0Steps_tick_eq hBB1.1
  have hTk3 := boot0Steps_tick_eq hBB2.1
  have hTk4 := boot0Steps_tick_eq hBS3.1
  have hAg12 : ∀ t < stPostB1.tick, ∀ a w, env2.mmioRead t a w = env1.mmioRead t a w :=
    fun t ht a w => by unfold env2 withWordsFrom patchEnvFrom; dsimp only; exact ite_eq_left ht
  have hAg01 : ∀ t < stPostMc.tick, ∀ a w, env1.mmioRead t a w = earlyEnv.mmioRead t a w :=
    fun t ht a w => by unfold env1 withWordsFrom patchEnvFrom; dsimp only; exact ite_eq_left ht
  have hAg2S : ∀ t < stVerifySt.tick, ∀ a w, envSc1.mmioRead t a w = env2.mmioRead t a w :=
    fun t ht a w => by unfold envSc1 withDigestFrom patchEnvFrom; dsimp only; exact ite_eq_left ht
  have hNdS : EnvNonDigestEq envSc1 fiveCoreBaseEnv :=
    envNonDigestEq_trans (withDigestFrom_nonDigestEq _ _ _) hNd2
  have hLift0Av := val_boot0StepsAvoids_env_agree_lt hBToPostMcAv
    (fun t _ ht => funext fun a => funext fun w => by
      rw [hAg2S t (by omega), hAg12 t (by omega), hAg01 t (by omega)])
    (fun t _ _ => by rw [congrFun hNdS.1 t, congrFun earlyEnv_nonDigestEq.1 t])
  have hLift1Av := val_boot0StepsAvoids_env_agree_lt (valSafePc_of_boot0StepsAvoids_p2 hBB1)
    (fun t _ ht => funext fun a => funext fun w => by
      rw [hAg2S t (by omega), hAg12 t (by omega)])
    (fun t _ _ => by rw [congrFun hNdS.1 t, congrFun hNd1.1 t])
  have hLift2Av := val_boot0StepsAvoids_env_agree_lt
    (valSafePc_of_boot0StepsAvoids_p2 (boot0StepsAvoids_trans hBB2 hBS3))
    (fun t _ ht => funext fun a => funext fun w => hAg2S t (by omega) a w)
    (fun t _ _ => by rw [congrFun hNdS.1 t, congrFun hNd2.1 t])
  have hLift0 := hLift0Av.1
  have hLift1 := hLift1Av.1
  have hLift2 := hLift2Av.1
  have hBAllAv := boot0StepsAvoids_trans hLift0Av
    (boot0StepsAvoids_trans hLift1Av (boot0StepsAvoids_trans hLift2Av
      (valSafePc_of_boot0StepsAvoids_crypto hBVSt)))
  have hMPostU : FStateMatches stPostSt.tick vstPostUSnap stPostSt :=
    fPostCryptoCheck_sound (by decide) hPcPostSt hMVSt hCalVSt
      (fun a h1 _ => hMemVSt a h1)
      (fun q hq r hr => by
        simp only [List.mem_singleton] at hq; subst hq
        have : r = .sp := Reg.toFin_inj.mp (Fin.ext hr); subst this; exact hSpPostSt)
      (fun _ h => by cases h) mPostStU_check
  have hA0Zero : stPostSt.mach.data.regs.get .a0 = 0#32 :=
    sc1_verify_st_a0_zero envSc1 hNdS hInvPostSt hMPostU (MmioByteSteps.log_extends hBVSt.1) hA0VSt
  have hNsAll := nonSramEq_trans hNsDec (nonSramEq_trans hNsVk (nonSramEq_trans hNsPostA
    (nonSramEq_trans hNsMc30 (nonSramEq_trans hNsMc60 (nonSramEq_trans hNsMc90
    (nonSramEq_trans hNsMc120 (nonSramEq_trans hNsMc150 (nonSramEq_trans hNsMc180
    (nonSramEq_trans hNsMcTail (nonSramEq_trans hNsB1 (nonSramEq_trans hNsB2
    (nonSramEq_trans hNsS3 hNsVSt))))))))))))
  have hNbToPostMc := boot0NoBioMmio_trans_steps hBDec (boot0Steps_trans hBVk
    (boot0Steps_trans hBPostA.1 (boot0Steps_trans hBMc30.1 (boot0Steps_trans hBMc60.1
    (boot0Steps_trans hBMc90.1 (boot0Steps_trans hBMc120.1 (boot0Steps_trans hBMc150.1
    (boot0Steps_trans hBMc180.1 hBMcTail.1)))))))) hNbDec
    (boot0NoBioMmio_trans_steps hBVk (boot0Steps_trans hBPostA.1 (boot0Steps_trans hBMc30.1
    (boot0Steps_trans hBMc60.1 (boot0Steps_trans hBMc90.1 (boot0Steps_trans hBMc120.1
    (boot0Steps_trans hBMc150.1 (boot0Steps_trans hBMc180.1 hBMcTail.1))))))) hNbVk
    (boot0NoBioMmio_trans_steps hBPostA.1 (boot0Steps_trans hBMc30.1 (boot0Steps_trans hBMc60.1
    (boot0Steps_trans hBMc90.1 (boot0Steps_trans hBMc120.1 (boot0Steps_trans hBMc150.1
    (boot0Steps_trans hBMc180.1 hBMcTail.1)))))) hNbPostA
    (boot0NoBioMmio_trans_steps hBMc30.1 (boot0Steps_trans hBMc60.1 (boot0Steps_trans hBMc90.1
    (boot0Steps_trans hBMc120.1 (boot0Steps_trans hBMc150.1
    (boot0Steps_trans hBMc180.1 hBMcTail.1))))) hNbMc30
    (boot0NoBioMmio_trans_steps hBMc60.1 (boot0Steps_trans hBMc90.1 (boot0Steps_trans hBMc120.1
    (boot0Steps_trans hBMc150.1 (boot0Steps_trans hBMc180.1 hBMcTail.1)))) hNbMc60
    (boot0NoBioMmio_trans_steps hBMc90.1 (boot0Steps_trans hBMc120.1 (boot0Steps_trans hBMc150.1
    (boot0Steps_trans hBMc180.1 hBMcTail.1))) hNbMc90
    (boot0NoBioMmio_trans_steps hBMc120.1 (boot0Steps_trans hBMc150.1
    (boot0Steps_trans hBMc180.1 hBMcTail.1)) hNbMc120
    (boot0NoBioMmio_trans_steps hBMc150.1 (boot0Steps_trans hBMc180.1 hBMcTail.1) hNbMc150
    (boot0NoBioMmio_trans_steps hBMc180.1 hBMcTail.1 hNbMc180 hNbMcTail))))))))
  have hNbAll := boot0NoBioMmio_trans_steps hLift0
    (boot0Steps_trans hLift1 (boot0Steps_trans hLift2 hBVSt.1)) hNbToPostMc
    (boot0NoBioMmio_trans_steps hLift1 (boot0Steps_trans hLift2 hBVSt.1) hNbB1
    (boot0NoBioMmio_trans_steps hLift2 hBVSt.1
      (boot0NoBioMmio_trans_steps hBB2.1 hBS3.1 hNbB2 hNbS3) hNbVSt))
  refine ⟨envSc1, _, stVerifySt, stPostSt, fun t ht a w => by
      rw [hAg2S t (by omega), hAg12 t (by omega), hAg01 t (by omega)],
    hNdS, hBAllAv, hInvPostSt, hNsAll, hNbAll, ?_⟩
  exact fPostCryptoCheck_sound (by decide) hPcPostSt hMVSt hCalVSt
    (fun a h1 _ => hMemVSt a h1)
    (fun q hq r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · have : r = .sp := Reg.toFin_inj.mp (Fin.ext hr); subst this; exact hSpPostSt
      · have : r = .a0 := Reg.toFin_inj.mp (Fin.ext hr); subst this; exact hA0Zero)
    (fun _ h => by cases h) mPostSt_check

end -- public section

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_sc1_mid_trace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_sc1_mid_trace

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
