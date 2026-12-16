/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0ValCommon
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0DieSled
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Phase 3 Slot 3 `a0 ≠ 0` Symbolic Console Runner (`FiveCoreBoot0Slot3NzCore`)

Provides the strict 3-step `0x6000_2202` (`LB + FENCE + c.beqz`) console-init runner `s3RunNz`
and shared `3-LBU` / `2-SB` / `2-LBU` soundness bridges for both `b0 = 0` and `b0 ≠ 0` branches.
Strictly Tier-0 (`<= std3`, zero overrides).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

def s3PhRegs : FChunks (Nat × Nat) :=
  (.node (.node (.leaf [(1, 0x6000b66a), (2, 0x611ff42c), (6, 0x60013df4), (8, 0x0),
  (9, 0x611ff69c), (10, 0x611ff5c4)]) (.leaf [(11, 0x611ff754), (12, 0x611ff714), (13, 0x611ff790),
  (14, 0x611ff790), (15, 0x63), (16, 0x0)])) (.node (.leaf [(17, 0x1c), (18, 0x611ffef4),
  (19, 0x611ffa74), (20, 0x3f), (21, 0x60000000), (22, 0x7c)]) (.leaf [(23, 0x14c),
  (24, 0x611ff9ec), (25, 0x4), (26, 0x603da000), (27, 0x60020000), (31, 0x611ff790)])))
def s3PhLo : FChunks (Nat × Nat) :=
  (.node (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
  (6144, 0x40000)]) (.leaf [(6145, 0x0), (6146, 0x6c627570), (6147, 0x6b206369), (6148, 0x806e7965),
  (6149, 0x3ffec), (6150, 0x0)]))
def s3PhHi : FChunks (Nat × Nat) :=
  (.node (.node (.node (.node (.node (.leaf [(3326, 0x3), (3328, 0x4), (3329, 0x611ff9ec),
  (3330, 0x14c), (3331, 0x7c), (3332, 0x60000000), (3333, 0x0)]) (.leaf [(3334, 0x611ffa74),
  (3335, 0x611ffef4), (3336, 0x0), (3337, 0x39c), (3338, 0x39c), (3340, 0x9480c107),
  (3341, 0x75c8ea2a)])) (.node (.leaf [(3342, 0xe3ea9b1c), (3344, 0xff00), (3345, 0x600000bc),
  (3346, 0x60020084), (3347, 0x3b9f7c), (3348, 0x39c), (3349, 0x40020600)]) (.leaf [(3350,
  0x60020000), (3351, 0x3000006f), (3352, 0x368dead7), (3353, 0x6d226ef7), (3354, 0x27ba0d10),
  (3355, 0xec113a7d), (3356, 0x11715ee4), (3357, 0xf92c005d)]))) (.node (.node (.leaf [(3358,
  0xd75eaa6d), (3359, 0xba00ebaf), (3360, 0xb9383abd), (3361, 0xbb32f13d), (3362, 0x75380a39),
  (3363, 0xab4f4f46), (3364, 0xfd0872e4)]) (.leaf [(3365, 0xa6c9b8aa), (3366, 0xd1831b7e),
  (3367, 0xeb5deb2), (3368, 0x0), (3369, 0x0), (3370, 0x0), (3371, 0x0)])) (.node (.leaf [(3372,
  0x0), (3373, 0x0), (3374, 0x0), (3375, 0x0), (3376, 0x0), (3377, 0x0), (3378, 0x0)]) (.leaf
  [(3379, 0x0), (3380, 0x0), (3381, 0x0), (3382, 0x0), (3383, 0x0), (3384, 0x100),
  (3385, 0x79756d79), (3386, 0x42616f33)])))) (.node (.node (.node (.leaf [(3387, 0x39c),
  (3388, 0x2), (3389, 0x1), (3390, 0x0), (3391, 0x0), (3392, 0x0), (3393, 0x0)]) (.leaf [(3394,
  0x0), (3395, 0x0), (3396, 0x0), (3397, 0x0), (3398, 0x985f7aa8), (3399, 0x51fbabda),
  (3400, 0xe5c2c32f)])) (.node (.leaf [(3401, 0xeb3b9b74), (3402, 0xd2882319), (3403, 0xdda76001),
  (3404, 0x9dfb8858), (3405, 0x3a5209a4), (3406, 0x316f6162), (3407, 0xc65d1379)]) (.leaf [(3408,
  0xf7f4af67), (3409, 0x3b952d3), (3410, 0xbf8e7828), (3411, 0x7886c792), (3412, 0x77b33821),
  (3413, 0x19150b37), (3414, 0x8828314e), (3415, 0x326f6162)]))) (.node (.node (.leaf [(3416,
  0x29999780), (3417, 0x404ed0ed), (3418, 0xca524b12), (3419, 0xb254aee9), (3420, 0x2af7df4b),
  (3421, 0x4c008a7b), (3422, 0xd15b0641)]) (.leaf [(3423, 0xa7782040), (3424, 0x61746562),
  (3425, 0xe3ea9b1c), (3426, 0x75c8ea2a), (3427, 0x9480c107), (3428, 0x1cff7e38),
  (3429, 0x82426174), (3430, 0x5281fdaf)])) (.node (.leaf [(3431, 0x2e3571d8), (3432, 0xbb583fdf),
  (3433, 0x20766564), (3434, 0x0), (3435, 0x0), (3436, 0x0), (3437, 0x0)]) (.leaf [(3438, 0x0),
  (3439, 0x3), (3440, 0x0), (3441, 0xe3ea9b1c), (3442, 0x75c8ea2a), (3443, 0x9480c107),
  (3444, 0x1cff7e38), (3445, 0x82426174)]))))) (.node (.node (.node (.node (.leaf [(3446,
  0x5281fdaf), (3447, 0x2e3571d8), (3448, 0xbb583fdf), (3525, 0x368dead7), (3526, 0x6d226ef7),
  (3527, 0x27ba0d10), (3528, 0xec113a7d)]) (.leaf [(3529, 0x11715ee4), (3530, 0xf92c005d),
  (3531, 0xd75eaa6d), (3532, 0xba00ebaf), (3533, 0xb9383abd), (3534, 0xbb32f13d),
  (3535, 0x75380a39)])) (.node (.leaf [(3536, 0xab4f4f46), (3537, 0xfd0872e4), (3538, 0xa6c9b8aa),
  (3539, 0xd1831b7e), (3540, 0xeb5deb2), (3541, 0x40020600), (3542, 0x10)]) (.leaf [(3543, 0x7),
  (3544, 0x0), (3545, 0x0), (3546, 0x0), (3547, 0x4002b000), (3548, 0x2), (3549, 0xffd593),
  (3550, 0xf5d593)]))) (.node (.node (.leaf [(3551, 0xb50533), (3552, 0x50813), (3553, 0x100e13),
  (3554, 0x100b13), (3555, 0x63), (3556, 0x0), (3557, 0x0)]) (.leaf [(3558, 0x0), (3559, 0x0),
  (3560, 0x0), (3561, 0x0), (3562, 0x0), (3563, 0x0), (3564, 0x0), (3565, 0x0)])) (.node (.leaf
  [(3566, 0x0), (3567, 0x0), (3568, 0x0), (3569, 0x0), (3570, 0x0), (3571, 0x0), (3572, 0x0)])
  (.leaf [(3573, 0x0), (3574, 0x0), (3575, 0x0), (3576, 0x0), (3577, 0x0), (3578, 0x0), (3579, 0x0),
  (3580, 0x0)])))) (.node (.node (.node (.leaf [(3581, 0x611ff61c), (3582, 0x0), (3583, 0x1cff7e38),
  (3584, 0x82426174), (3585, 0x5281fdaf), (3586, 0x2e3571d8), (3587, 0xbb583fdf)]) (.leaf [(3599,
  0x1), (3669, 0xe3ea9b1c), (3670, 0x75c8ea2a), (3671, 0x9480c107), (3672, 0x1cff7e38),
  (3673, 0x82426174), (3674, 0x5281fdaf)])) (.node (.leaf [(3675, 0x2e3571d8), (3676, 0xbb583fdf),
  (3686, 0x60000808), (3687, 0x40040000), (3688, 0x3f), (3689, 0x611ffef8), (3690, 0x603db000)])
  (.leaf [(3691, 0x611ffbf4), (3692, 0x611ffbd4), (3693, 0x60014128), (3694, 0x60014e40),
  (3695, 0x2), (3696, 0x83e44a), (3697, 0x0), (3698, 0x60005c2a)]))) (.node (.node (.leaf [(3705,
  0x1), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82),
  (3769, 0x20f52ebe), (3770, 0xa40ff8a9)]) (.leaf [(3771, 0x2c29592), (3772, 0x4761dffb),
  (3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x1e),
  (3819, 0x0)])) (.node (.leaf [(3820, 0x0), (3828, 0x60014dbc), (3829, 0x2), (3830, 0x60020000),
  (3831, 0x60000000), (3832, 0x7c), (3873, 0x1)]) (.leaf [(3874, 0x2), (3880, 0x60014e10),
  (3881, 0x3), (3882, 0x60060000), (3883, 0x60000000), (3884, 0x7c), (4046, 0x2),
  (4047, 0x611ffbc0)]))))))
def s3PhSnap : FState :=
  mkFSnapTree 0x60006c72 0 s3PhRegs s3PhLo s3PhHi

def s3PostPhURegs : FChunks (Nat × Nat) :=
  (.node (.leaf [(2, 0x611ff42c), (8, 0x0), (9, 0x611ff69c), (18, 0x611ffef4), (19, 0x611ffa74),
  (20, 0x3f)]) (.leaf [(21, 0x60000000), (22, 0x7c), (23, 0x14c), (24, 0x611ff9ec), (25, 0x4),
  (26, 0x603da000), (27, 0x60020000)]))
def s3PostPhULo : FChunks (Nat × Nat) :=
  (.node (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
  (6144, 0x40000)]) (.leaf [(6145, 0x0), (6146, 0x6c627570), (6147, 0x6b206369), (6148, 0x806e7965),
  (6149, 0x3ffec), (6150, 0x0)]))
def s3PostPhUHi : FChunks (Nat × Nat) :=
  (.node (.node (.node (.node (.node (.leaf [(3340, 0x9480c107), (3341, 0x75c8ea2a),
  (3342, 0xe3ea9b1c), (3344, 0xff00), (3345, 0x600000bc), (3346, 0x60020084)]) (.leaf [(3347,
  0x3b9f7c), (3348, 0x39c), (3349, 0x40020600), (3350, 0x60020000), (3351, 0x3000006f),
  (3352, 0x368dead7), (3353, 0x6d226ef7)])) (.node (.leaf [(3354, 0x27ba0d10), (3355, 0xec113a7d),
  (3356, 0x11715ee4), (3357, 0xf92c005d), (3358, 0xd75eaa6d), (3359, 0xba00ebaf),
  (3360, 0xb9383abd)]) (.leaf [(3361, 0xbb32f13d), (3362, 0x75380a39), (3363, 0xab4f4f46),
  (3364, 0xfd0872e4), (3365, 0xa6c9b8aa), (3366, 0xd1831b7e), (3367, 0xeb5deb2)]))) (.node (.node
  (.leaf [(3368, 0x0), (3369, 0x0), (3370, 0x0), (3371, 0x0), (3372, 0x0), (3373, 0x0),
  (3374, 0x0)]) (.leaf [(3375, 0x0), (3376, 0x0), (3377, 0x0), (3378, 0x0), (3379, 0x0),
  (3380, 0x0), (3381, 0x0)])) (.node (.leaf [(3382, 0x0), (3383, 0x0), (3384, 0x100),
  (3385, 0x79756d79), (3386, 0x42616f33), (3387, 0x39c), (3388, 0x2)]) (.leaf [(3389, 0x1),
  (3390, 0x0), (3391, 0x0), (3392, 0x0), (3393, 0x0), (3394, 0x0), (3395, 0x0)])))) (.node (.node
  (.node (.leaf [(3396, 0x0), (3397, 0x0), (3398, 0x985f7aa8), (3399, 0x51fbabda),
  (3400, 0xe5c2c32f), (3401, 0xeb3b9b74), (3402, 0xd2882319)]) (.leaf [(3403, 0xdda76001),
  (3404, 0x9dfb8858), (3405, 0x3a5209a4), (3406, 0x316f6162), (3407, 0xc65d1379),
  (3408, 0xf7f4af67), (3409, 0x3b952d3)])) (.node (.leaf [(3410, 0xbf8e7828), (3411, 0x7886c792),
  (3412, 0x77b33821), (3413, 0x19150b37), (3414, 0x8828314e), (3415, 0x326f6162),
  (3416, 0x29999780)]) (.leaf [(3417, 0x404ed0ed), (3418, 0xca524b12), (3419, 0xb254aee9),
  (3420, 0x2af7df4b), (3421, 0x4c008a7b), (3422, 0xd15b0641), (3423, 0xa7782040)]))) (.node (.node
  (.leaf [(3424, 0x61746562), (3425, 0xe3ea9b1c), (3426, 0x75c8ea2a), (3427, 0x9480c107),
  (3428, 0x1cff7e38), (3429, 0x82426174), (3430, 0x5281fdaf)]) (.leaf [(3431, 0x2e3571d8),
  (3432, 0xbb583fdf), (3433, 0x20766564), (3434, 0x0), (3435, 0x0), (3436, 0x0), (3437, 0x0)]))
  (.node (.leaf [(3438, 0x0), (3439, 0x3), (3440, 0x0), (3441, 0xe3ea9b1c), (3442, 0x75c8ea2a),
  (3443, 0x9480c107), (3444, 0x1cff7e38)]) (.leaf [(3445, 0x82426174), (3446, 0x5281fdaf),
  (3447, 0x2e3571d8), (3448, 0xbb583fdf), (3525, 0x368dead7), (3526, 0x6d226ef7),
  (3527, 0x27ba0d10)]))))) (.node (.node (.node (.node (.leaf [(3528, 0xec113a7d),
  (3529, 0x11715ee4), (3530, 0xf92c005d), (3531, 0xd75eaa6d), (3532, 0xba00ebaf),
  (3533, 0xb9383abd), (3534, 0xbb32f13d)]) (.leaf [(3535, 0x75380a39), (3536, 0xab4f4f46),
  (3537, 0xfd0872e4), (3538, 0xa6c9b8aa), (3539, 0xd1831b7e), (3540, 0xeb5deb2),
  (3541, 0x40020600)])) (.node (.leaf [(3542, 0x10), (3543, 0x7), (3544, 0x0), (3545, 0x0),
  (3546, 0x0), (3547, 0x4002b000), (3548, 0x2)]) (.leaf [(3549, 0xffd593), (3550, 0xf5d593),
  (3551, 0xb50533), (3552, 0x50813), (3553, 0x100e13), (3554, 0x100b13), (3555, 0x63)]))) (.node
  (.node (.leaf [(3556, 0x0), (3557, 0x0), (3558, 0x0), (3559, 0x0), (3560, 0x0), (3561, 0x0),
  (3562, 0x0)]) (.leaf [(3563, 0x0), (3564, 0x0), (3565, 0x0), (3566, 0x0), (3567, 0x0),
  (3568, 0x0), (3569, 0x0)])) (.node (.leaf [(3570, 0x0), (3571, 0x0), (3572, 0x0), (3573, 0x0),
  (3574, 0x0), (3575, 0x0), (3576, 0x0)]) (.leaf [(3577, 0x0), (3578, 0x0), (3579, 0x0),
  (3580, 0x0), (3581, 0x611ff61c), (3582, 0x0), (3583, 0x1cff7e38)])))) (.node (.node (.node (.leaf
  [(3584, 0x82426174), (3585, 0x5281fdaf), (3586, 0x2e3571d8), (3587, 0xbb583fdf), (3599, 0x1),
  (3669, 0xe3ea9b1c), (3670, 0x75c8ea2a)]) (.leaf [(3671, 0x9480c107), (3672, 0x1cff7e38),
  (3673, 0x82426174), (3674, 0x5281fdaf), (3675, 0x2e3571d8), (3676, 0xbb583fdf),
  (3686, 0x60000808)])) (.node (.leaf [(3687, 0x40040000), (3688, 0x3f), (3689, 0x611ffef8),
  (3690, 0x603db000), (3691, 0x611ffbf4), (3692, 0x611ffbd4), (3693, 0x60014128)]) (.leaf [(3694,
  0x60014e40), (3695, 0x2), (3696, 0x83e44a), (3697, 0x0), (3698, 0x60005c2a), (3705, 0x1),
  (3765, 0xc73b619a)]))) (.node (.node (.leaf [(3766, 0xa9e956cf), (3767, 0x1a65baf7),
  (3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592),
  (3772, 0x4761dffb)]) (.leaf [(3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c),
  (3776, 0xd18d94ca), (3805, 0x1e), (3819, 0x0), (3820, 0x0)])) (.node (.leaf [(3828, 0x60014dbc),
  (3829, 0x2), (3830, 0x60020000), (3831, 0x60000000), (3832, 0x7c), (3873, 0x1), (3874, 0x2)])
  (.leaf [(3880, 0x60014e10), (3881, 0x3), (3882, 0x60060000), (3883, 0x60000000), (3884, 0x7c),
  (4046, 0x2), (4047, 0x611ffbc0)]))))))
def s3PostPhUSnap : FState :=
  mkFSnapTree 0x6000b66a 0 s3PostPhURegs s3PostPhULo s3PostPhUHi

def s3Nz2EndRegs : FChunks (Nat × Nat) :=
  (.node (.node (.leaf [(1, 0x6000b786), (2, 0x611ff41c), (5, 0x766e6920), (6, 0x61006024),
  (7, 0x600158ec), (8, 0x600158c9), (9, 0x61006000)]) (.leaf [(10, 0x61006000), (11, 0x600158f3),
  (12, 0x0), (13, 0x6100602a), (14, 0x64), (15, 0x18), (16, 0x8)])) (.node (.leaf [(17, 0x2b),
  (18, 0x611ffef4), (19, 0x611ffa74), (20, 0x3f), (21, 0x1), (22, 0x7c), (23, 0x14c)]) (.leaf [(24,
  0x611ff9ec), (25, 0x4), (26, 0x603da000), (27, 0x60020000), (28, 0x0), (29, 0x0),
  (30, 0x600158ec), (31, 0x61006024)])))
def s3Nz2EndLo : FChunks (Nat × Nat) :=
  (.node (.leaf [(2, 0x0), (3, 0x2c), (5, 0x6100602c), (6, 0x61006000), (7, 0x61046000),
  (6144, 0x76206f4e), (6145, 0x64696c61), (6146, 0x62757020)]) (.node (.leaf [(6147, 0x7379656b),
  (6148, 0x756f6620), (6149, 0x6f20646e), (6150, 0x69732072)]) (.leaf [(6151, 0x74616e67),
  (6152, 0x20657275), (6153, 0x61766e69), (6155, 0x3ffd4), (6156, 0x0)])))
def s3Nz2EndHi : FChunks (Nat × Nat) :=
  (.node (.node (.node (.node (.node (.leaf [(3325, 0x611ff997), (3326, 0x6001532c),
  (3327, 0xe0000020), (3328, 0x2c), (3329, 0x1), (3330, 0x14c), (3331, 0x7c)]) (.leaf [(3332, 0x1),
  (3333, 0x3f), (3334, 0x611ffa74), (3335, 0x6100fef4), (3336, 0x611ff661), (3337, 0x206f4e00),
  (3338, 0x2b), (3340, 0x9480c107)])) (.node (.leaf [(3341, 0x75c8ea2a), (3342, 0xe3ea9b1c),
  (3344, 0xff00), (3345, 0x600000bc), (3346, 0x60020084), (3347, 0x3b9f7c), (3348, 0x39c)]) (.leaf
  [(3349, 0x40020600), (3350, 0x60020000), (3351, 0x3000006f), (3352, 0x368dead7),
  (3353, 0x6d226ef7), (3354, 0x27ba0d10), (3355, 0xec113a7d), (3356, 0x11715ee4)]))) (.node (.node
  (.leaf [(3357, 0xf92c005d), (3358, 0xd75eaa6d), (3359, 0xba00ebaf), (3360, 0xb9383abd),
  (3361, 0xbb32f13d), (3362, 0x75380a39), (3363, 0xab4f4f46)]) (.leaf [(3364, 0xfd0872e4),
  (3365, 0xa6c9b8aa), (3366, 0xd1831b7e), (3367, 0xeb5deb2), (3368, 0x0), (3369, 0x0), (3370, 0x0),
  (3371, 0x0)])) (.node (.leaf [(3372, 0x0), (3373, 0x0), (3374, 0x0), (3375, 0x0), (3376, 0x0),
  (3377, 0x0), (3378, 0x0)]) (.leaf [(3379, 0x0), (3380, 0x0), (3381, 0x0), (3382, 0x0),
  (3383, 0x0), (3384, 0x100), (3385, 0x79756d79), (3386, 0x42616f33)])))) (.node (.node (.node
  (.leaf [(3387, 0x39c), (3388, 0x2), (3389, 0x1), (3390, 0x0), (3391, 0x0), (3392, 0x0),
  (3393, 0x0)]) (.leaf [(3394, 0x0), (3395, 0x0), (3396, 0x0), (3397, 0x0), (3398, 0x985f7aa8),
  (3399, 0x51fbabda), (3400, 0xe5c2c32f), (3401, 0xeb3b9b74)])) (.node (.leaf [(3402, 0xd2882319),
  (3403, 0xdda76001), (3404, 0x9dfb8858), (3405, 0x3a5209a4), (3406, 0x316f6162),
  (3407, 0xc65d1379), (3408, 0xf7f4af67)]) (.leaf [(3409, 0x3b952d3), (3410, 0xbf8e7828),
  (3411, 0x7886c792), (3412, 0x77b33821), (3413, 0x19150b37), (3414, 0x8828314e),
  (3415, 0x326f6162), (3416, 0x29999780)]))) (.node (.node (.leaf [(3417, 0x404ed0ed),
  (3418, 0xca524b12), (3419, 0xb254aee9), (3420, 0x2af7df4b), (3421, 0x4c008a7b),
  (3422, 0xd15b0641), (3423, 0xa7782040)]) (.leaf [(3424, 0x61746562), (3425, 0xe3ea9b1c),
  (3426, 0x75c8ea2a), (3427, 0x9480c107), (3428, 0x1cff7e38), (3429, 0x82426174),
  (3430, 0x5281fdaf), (3431, 0x2e3571d8)])) (.node (.leaf [(3432, 0xbb583fdf), (3433, 0x20766564),
  (3434, 0x0), (3435, 0x0), (3436, 0x0), (3437, 0x0), (3438, 0x0)]) (.leaf [(3439, 0x3),
  (3440, 0x0), (3441, 0xe3ea9b1c), (3442, 0x75c8ea2a), (3443, 0x9480c107), (3444, 0x1cff7e38),
  (3445, 0x82426174), (3446, 0x5281fdaf)]))))) (.node (.node (.node (.node (.leaf [(3447,
  0x2e3571d8), (3448, 0xbb583fdf), (3525, 0x368dead7), (3526, 0x6d226ef7), (3527, 0x27ba0d10),
  (3528, 0xec113a7d), (3529, 0x11715ee4)]) (.leaf [(3530, 0xf92c005d), (3531, 0xd75eaa6d),
  (3532, 0xba00ebaf), (3533, 0xb9383abd), (3534, 0xbb32f13d), (3535, 0x75380a39),
  (3536, 0xab4f4f46), (3537, 0xfd0872e4)])) (.node (.leaf [(3538, 0xa6c9b8aa), (3539, 0xd1831b7e),
  (3540, 0xeb5deb2), (3541, 0x40020600), (3542, 0x10), (3543, 0x7), (3544, 0x0)]) (.leaf [(3545,
  0x0), (3546, 0x0), (3547, 0x4002b000), (3548, 0x2), (3549, 0xffd593), (3550, 0xf5d593),
  (3551, 0xb50533), (3552, 0x50813)]))) (.node (.node (.leaf [(3553, 0x100e13), (3554, 0x100b13),
  (3555, 0x63), (3556, 0x0), (3557, 0x0), (3558, 0x0), (3559, 0x0)]) (.leaf [(3560, 0x0),
  (3561, 0x0), (3562, 0x0), (3563, 0x0), (3564, 0x0), (3565, 0x0), (3566, 0x0), (3567, 0x0)]))
  (.node (.leaf [(3568, 0x0), (3569, 0x0), (3570, 0x0), (3571, 0x0), (3572, 0x0), (3573, 0x0),
  (3574, 0x0)]) (.leaf [(3575, 0x0), (3576, 0x0), (3577, 0x0), (3578, 0x0), (3579, 0x0),
  (3580, 0x0), (3581, 0x611ff61c), (3582, 0x0)])))) (.node (.node (.node (.leaf [(3583, 0x1cff7e38),
  (3584, 0x82426174), (3585, 0x5281fdaf), (3586, 0x2e3571d8), (3587, 0xbb583fdf),
  (3599, 0x60015718), (3600, 0x1)]) (.leaf [(3601, 0x4), (3602, 0x0), (3603, 0x0),
  (3669, 0xe3ea9b1c), (3670, 0x75c8ea2a), (3671, 0x9480c107), (3672, 0x1cff7e38),
  (3673, 0x82426174)])) (.node (.leaf [(3674, 0x5281fdaf), (3675, 0x2e3571d8), (3676, 0xbb583fdf),
  (3686, 0x60000808), (3687, 0x40040000), (3688, 0x3f), (3689, 0x611ffef8)]) (.leaf [(3690,
  0x603db000), (3691, 0x611ffbf4), (3692, 0x611ffbd4), (3693, 0x60014128), (3694, 0x60014e40),
  (3695, 0x2), (3696, 0x83e44a), (3697, 0x0)]))) (.node (.node (.leaf [(3698, 0x60005c2a),
  (3705, 0x1), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82),
  (3769, 0x20f52ebe)]) (.leaf [(3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb),
  (3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x20)]))
  (.node (.leaf [(3819, 0xfb02c295), (3820, 0x4761df), (3828, 0x60014dbc), (3829, 0x2),
  (3830, 0x60020000), (3831, 0x60000000), (3832, 0x7c), (3873, 0x1)]) (.leaf [(3874, 0x2),
  (3880, 0x60014e10), (3881, 0x3), (3882, 0x60060000), (3883, 0x60000000), (3884, 0x7c),
  (4046, 0x2), (4047, 0x611ffbc0)]))))))
def s3Nz2EndSnap : FState :=
  mkFSnapTree 0x60013ee8 0 s3Nz2EndRegs s3Nz2EndLo s3Nz2EndHi

def s3NzCache : FCache :=
  fCachePopTree valNoRetAvoid
    (.node (.node (.node (.node (.node (.leaf [(0x60000556, 8), (0x600005f4, 7)]) (.leaf
    [(0x60000808, 16), (0x6000082a, 16), (0x60000856, 16)])) (.node (.leaf [(0x6000088a, 1),
    (0x600009ee, 3)]) (.leaf [(0x60000a10, 3), (0x60000a30, 2), (0x60000a46, 16)]))) (.node (.node
    (.leaf [(0x60000a6c, 12), (0x600021d2, 16)]) (.leaf [(0x600021fa, 2), (0x6000220c, 16),
    (0x60002236, 16)])) (.node (.leaf [(0x6000225c, 4), (0x60005b18, 16), (0x60005b46, 3)]) (.leaf
    [(0x60005b70, 4), (0x60005bc2, 9), (0x60005bfc, 16)])))) (.node (.node (.node (.leaf
    [(0x60005c2e, 16), (0x60005c6a, 9)]) (.leaf [(0x60005ccc, 9), (0x60005d06, 3),
    (0x60005d2c, 7)])) (.node (.leaf [(0x60007482, 9), (0x6000750c, 16)]) (.leaf [(0x6000752e, 1),
    (0x600075d6, 10), (0x6000941c, 10)]))) (.node (.node (.leaf [(0x6000944c, 12),
    (0x6000a44c, 16)]) (.leaf [(0x6000a48a, 5), (0x6000a4bc, 5), (0x6000a518, 9)])) (.node (.leaf
    [(0x6000a552, 8), (0x6000a588, 14), (0x6000a5d4, 4)]) (.leaf [(0x6000a654, 9), (0x6000a68e, 12),
    (0x6000a746, 11)]))))) (.node (.node (.node (.node (.leaf [(0x6000a7de, 16), (0x6000a81a, 7)])
    (.leaf [(0x6000ad36, 6), (0x6000b66e, 13), (0x6000b6bc, 16)])) (.node (.leaf [(0x6000b71a, 9),
    (0x6000b754, 16)]) (.leaf [(0x6000b78e, 3), (0x6000bb12, 4), (0x6000c3cc, 16)]))) (.node (.node
    (.leaf [(0x6000c3f2, 5), (0x6000c4ce, 16)]) (.leaf [(0x6000c502, 16), (0x6000c52c, 16),
    (0x6000c556, 9)])) (.node (.leaf [(0x6001392e, 12), (0x6001398a, 8), (0x600139c8, 16)]) (.leaf
    [(0x600139f0, 3), (0x60013a0e, 16), (0x60013a3c, 4)])))) (.node (.node (.node (.leaf
    [(0x60013a5a, 9), (0x60013a7c, 16)]) (.leaf [(0x60013aa2, 6), (0x60013ac2, 4),
    (0x60013ade, 5)])) (.node (.leaf [(0x60013af0, 16), (0x60013b32, 16), (0x60013b64, 8)]) (.leaf
    [(0x60013bea, 16), (0x60013c10, 1), (0x60013c2a, 10)]))) (.node (.node (.leaf [(0x60013df4, 2),
    (0x60013e68, 8)]) (.leaf [(0x60013e98, 16), (0x60013ece, 2), (0x60013ede, 16)])) (.node (.leaf
    [(0x60013f0a, 1), (0x60013f26, 16), (0x60013f5c, 13)]) (.leaf [(0x60013f8e, 9),
    (0x60013fba, 16), (0x60013fec, 6)])))))) (.leaf none)

def s3StepNz (isZero : Bool) (cache : FCache) (seed : BitVec 32) (pLo pHi : Nat)
    (s : FState) : Option FState :=
  if s.pc == 0x6000_2202 then
    if s.regs.get 19 == 0x6100_0000 then
      s.regs.wset 10 (if isZero then 0 else FUnk) fun r' =>
        some { s with
          pc := if isZero then 0x6000_2236 else 0x6000_220c,
          dt := s.dt + 3, regs := r' }
    else none
  else (fStepProt cache seed (p2FMmio none) pLo pHi false s []).map Prod.fst

def s3RunNzSmall (isZero : Bool) (cache : FCache) (seed : BitVec 32) (pLo pHi : Nat) :
    Nat → FState → Option FState
  | 0, s => some s
  | n + 1, s =>
    match s3StepNz isZero cache seed pLo pHi s with
    | none => none
    | some s1 => s3RunNzSmall isZero cache seed pLo pHi n s1

def s3RunNz (isZero : Bool) (cache : FCache) (seed : BitVec 32) (pLo pHi : Nat) :
    Nat → Nat → FState → Option FState
  | _, 0, s => some s
  | 0, _ + 1, _ => none
  | fuel + 1, n + 1, s =>
    if n < 4 then s3RunNzSmall isZero cache seed pLo pHi (n + 1) s
    else
      let m := n + 1
      let q1 := m / 4
      let r1 := m - q1
      let q2 := r1 / 3
      let r2 := r1 - q2
      let q3 := r2 / 2
      match s3RunNz isZero cache seed pLo pHi fuel q1 s with
      | none => none
      | some s1 =>
        match s3RunNz isZero cache seed pLo pHi fuel q2 s1 with
        | none => none
        | some s2 =>
          match s3RunNz isZero cache seed pLo pHi fuel q3 s2 with
          | none => none
          | some s3 => s3RunNz isZero cache seed pLo pHi fuel (r2 - q3) s3

def s3NzLbu3 (isZero : Bool) (n3 nStep : Nat) (x : BitVec 32) : Option FState :=
  match s3RunNz isZero s3NzCache x 0x6100_0004 0x6100_602b 11 n3 s3Nz2EndSnap with
  | none => none
  | some s3 =>
    if !(s3.pc == 0x6000_0870 && s3.regs.get 10 == 0x6100_6028) then none
    else
      match s3.regs.wset 13 0x6c fun r3 =>
        s3RunNz isZero s3NzCache x 0x6100_0004 0x6100_602b 4 nStep
          { s3 with pc := 0x6000_0874, dt := s3.dt + 1, regs := r3 } with
      | none => none
      | some s4 =>
        if !(s4.pc == 0x6000_0870 && s4.regs.get 10 == 0x6100_6029) then none
        else
          match s4.regs.wset 13 0x69 fun r4 =>
            s3RunNz isZero s3NzCache x 0x6100_0004 0x6100_602b 4 nStep
              { s4 with pc := 0x6000_0874, dt := s4.dt + 1, regs := r4 } with
          | none => none
          | some s5 =>
            if !(s5.pc == 0x6000_0870 && s5.regs.get 10 == 0x6100_602a) then none
            else
              s5.regs.wset 13 0x64 fun r5 =>
                some { s5 with pc := 0x6000_0874, dt := s5.dt + 1, regs := r5 }

def s3NzSb2 (isZero : Bool) (n6b nStep : Nat) (s6 : FState) (x : BitVec 32) : Option FState :=
  match s3RunNz isZero s3NzCache x 0x6100_0004 0x6100_0005 12 n6b s6 with
  | none => none
  | some sa =>
    if !(sa.pc == 0x6001_3ee4 && sa.regs.get 13 == 0x6100_6034 && sa.regs.get 14 == 0x65) then none
    else
      match sa.sramLo.withSet 7 6157 FUnk fun loa =>
        s3RunNz isZero s3NzCache x 0x6100_0004 0x6100_6036 4 nStep
          { sa with pc := 0x6001_3ee8, dt := sa.dt + 1, sramLo := loa } with
      | none => none
      | some sb =>
        if !(sb.pc == 0x6001_3ee4 && sb.regs.get 13 == 0x6100_6035 && sb.regs.get 14 == 0x64) then
          none
        else
          sb.sramLo.withSet 7 6157 FUnk fun lob =>
            some { sb with pc := 0x6001_3ee8, dt := sb.dt + 1, sramLo := lob }

def s3NzLbu2 (isZero : Bool) (n7 nStep : Nat) (s7 : FState) (x : BitVec 32) : Option FState :=
  match s3RunNz isZero s3NzCache x 0x6100_0004 0x6100_6036 11 n7 s7 with
  | none => none
  | some sa =>
    if !(sa.pc == 0x6000_0870 && sa.regs.get 10 == 0x6100_6034) then none
    else
      match sa.regs.wset 13 0x65 fun ra =>
        s3RunNz isZero s3NzCache x 0x6100_0004 0x6100_6036 4 nStep
          { sa with pc := 0x6000_0874, dt := sa.dt + 1, regs := ra } with
      | none => none
      | some sb =>
        if !(sb.pc == 0x6000_0870 && sb.regs.get 10 == 0x6100_6035) then none
        else
          sb.regs.wset 13 0x64 fun rb =>
            some { sb with pc := 0x6000_0874, dt := sb.dt + 1, regs := rb }

def fSnapCheckNoDt (pc : Nat) (regs lo hi : FChunks (Nat × Nat)) (s : FState) : Bool :=
  (s.pc == pc) &&
  regs.all (fun p => s.regs.get p.1 == p.2) &&
  lo.all (fun p => s.sramLo.get 7 p.1 == p.2) &&
  hi.all (fun p => s.sramHi.get 6 p.1 == p.2)

end -- @[expose] public section

private theorem s3_eval_req (env : MmioEnv 32) (s0 : MachineState 32) (t uCause : Nat)
    (log : List (MmioEvent 32))
    (req : Std.Rco (Kraken.AddressBound 32) → (Unit → Effects 32) → Effects 32)
    (a b : BitVec 32) (k : Unit → Effects 32)
    (hReq : req = Kraken.Effects.require_read_access ∨ req = Kraken.Effects.require_write_access) :
    evalEffectsMmio PrivMode.M env s0 t log (Kraken.require_access req a b k) uCause =
    evalEffectsMmio PrivMode.M env s0 t log (k ()) uCause := by
  unfold Kraken.require_access; dsimp only; split <;> (rcases hReq with rfl | rfl <;> rfl)

private theorem s3_step_2202_3steps (env : MmioEnv 32) {x : BitVec 32} {t0 : Nat}
    {s : FState} {st : MmioState 32} {b0 : UInt8} {isZero : Bool}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 s st)
    (hPc : s.pc = 0x6000_2202)
    (hS3 : s.regs.get 19 = 0x6100_0000)
    (hB0 : st.mach.data.dmem.get? 0x6100_0004#32 = some b0)
    (hZ : (b0 == 0) = isZero) :
    ∃ st3 : MmioState 32,
      Boot0StepsAvoids env (fun p => valNoRetAvoid p = true) 3 st st3 ∧
      st3.mach.data.dmem = st.mach.data.dmem ∧
      FiveCoreRealMemInv x st3.mach.data.dmem ∧
      FStateMatches t0
        { s with pc := if isZero then 0x6000_2236 else 0x6000_220c,
                 dt := s.dt + 3,
                 regs := s.regs.set 10 (if isZero then 0 else FUnk) } st3 := by
  have hDec1 : boot0FetchDecode 0x6000_2202#32 = some (4, ⟨.LB .a0 ⟨.s3, .int64 4⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDec2 : boot0FetchDecode 0x6000_2206#32 = some (4, ⟨.FENCE 2#4 3#4⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDec3 : boot0FetchDecode 0x6000_220a#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 44)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hPc0 : st.mach.pc = pc64 0x6000_2202#32 := by rw [hM.2.1, hPc]
  have hS3Eq : st.mach.data.regs.get .s3 = 0x6100_0000#32 := by
    have h := hM.2.2.2.1 .s3 (by change s.regs.get 19 < FUnk; rw [hS3]; decide)
    change _ = BitVec.ofNat 32 (s.regs.get 19) at h; rw [hS3] at h; exact h
  have hLoad : Mem.loadInt st.mach.data.dmem 0x6100_0004#32 1 = some (b0.toNat : Int) := by
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
    simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.mapM_cons,
      List.mapM_nil, Option.pure_def, Option.bind_eq_bind, hB0, id_eq, Option.bind_some,
      Option.map_some]
    simp [Int.ofBytes]
  let v : BitVec 32 := (BitVec.ofInt 8 (b0.toNat : Int)).signExtend 32
  let d1 : MachineData 32 :=
    { st.mach.data with regs := st.mach.data.regs.set .a0 v
                        csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
  let st1 : MmioState 32 := ⟨⟨d1, pc64 0x6000_2206#32⟩, st.mmioLog, st.tick + 1⟩
  have hSt1 : Boot0Step env st st1 := by
    refine boot0Step_of_eval hPc0 hDec1 (fun uCause => ?_)
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
      MachineData.load MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st1, d1]
    rw [hS3Eq,
        show (0x6100_0000#32 : BitVec 32) + (4 : Int64).toBitVec.setWidth 32 =
          0x6100_0004#32 by decide,
        show isAligned .W8 0x6100_0004#32 = true from rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [s3_eval_req _ _ _ _ _ _ _ _ _ (Or.inl rfl), hLoad]
    dsimp only [evalEffectsMmio, MemWidth.bytes, MemWidth.bits, v, pc64]
    congr 3
  let d2 : MachineData 32 := { d1 with csrs := { d1.csrs with mip := env.extMip st1.tick } }
  let st2 : MmioState 32 := ⟨⟨d2, pc64 0x6000_220a#32⟩, st1.mmioLog, st1.tick + 1⟩
  have hSt2 : Boot0Step env st1 st2 := by
    refine boot0Step_of_eval rfl hDec2 (fun uCause => ?_)
    unfold execDecoded Instr.interp Operation.interp
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st2, d2, st1, pc64]
    congr 3
  have hA0_2 : st2.mach.data.regs.get .a0 = v := by
    dsimp only [st2, d2, d1]; exact regFile_get_set_eq _ .a0 (by decide) v
  have hOfIntEq : BitVec.ofInt 8 (b0.toNat : Int) = b0.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have hb : b0.toBitVec.toNat < 256 := b0.toBitVec.isLt
    change ((b0.toBitVec.toNat : Int) % (2 ^ 8 : Nat)).toNat = b0.toBitVec.toNat
    have : (2 ^ 8 : Nat) = 256 := rfl; rw [this]; omega
  have hCmp : (v == 0#32) = isZero := by
    cases isZero
    · have hNe : b0.toBitVec ≠ 0#8 := fun h => by
        have h0 : b0 = 0 := UInt8.eq_of_toBitVec_eq h; subst h0; cases hZ
      have hSext : ∀ y : BitVec 8, y ≠ 0#8 → y.signExtend 32 ≠ 0#32 := by decide
      have hVNe : v ≠ 0#32 := by dsimp only [v]; rw [hOfIntEq]; exact hSext b0.toBitVec hNe
      exact beq_false_of_ne hVNe
    · have hEq : b0 = 0 := beq_iff_eq.mp hZ; subst hEq; rfl
  let d3 : MachineData 32 := { d2 with csrs := { d2.csrs with mip := env.extMip st2.tick } }
  let st3 : MmioState 32 :=
    ⟨⟨d3, pc64 (if isZero then 0x6000_2236#32 else 0x6000_220c#32)⟩, st2.mmioLog, st2.tick + 1⟩
  have hSt3 : Boot0Step env st2 st3 := by
    refine boot0Step_of_eval rfl hDec3 (fun uCause => ?_)
    unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st3, d3]
    rw [hA0_2, regFile_get_x0, hCmp]
    cases isZero <;> (dsimp only [↓reduceIte, Bool.false_eq_true, pc64]; congr 3)
  have hB3 : Boot0Steps env 3 st st3 :=
    .step hSt1 (.step hSt2 (.step hSt3 (.refl (cfg := bao1xCfg) _)))
  have hAv3 : Boot0StepsAvoids env (fun p => valNoRetAvoid p = true) 3 st st3 := by
    refine ⟨hB3, fun j hj sj hSj => ?_⟩
    cases j with
    | zero =>
      rw [MmioByteSteps.deterministic hSj (.refl (cfg := bao1xCfg) _)]
      unfold pc32; rw [hPc0, pc32_pc64]; decide
    | succ j1 =>
      cases j1 with
      | zero =>
        rw [MmioByteSteps.deterministic hSj (.step hSt1 (.refl (cfg := bao1xCfg) _))]
        unfold pc32; dsimp only [st1]; rw [pc32_pc64]; decide
      | succ j2 =>
        cases j2 with
        | zero =>
          rw [MmioByteSteps.deterministic hSj (.step hSt1 (.step hSt2 (.refl (cfg := bao1xCfg) _)))]
          unfold pc32; dsimp only [st2]; rw [pc32_pc64]; decide
        | succ _ => omega
  have hM3 : FStateMatches t0
      { s with pc := if isZero then 0x6000_2236 else 0x6000_220c, dt := s.dt + 3,
               regs := s.regs.set 10 (if isZero then 0 else FUnk) } st3 := by
    refine ⟨by cases isZero <;> (dsimp only; decide), by cases isZero <;> rfl,
      by dsimp only [st3, st2, st1]; have := hM.2.2.1; omega, fun r hr => ?_,
      hM.2.2.2.2.1, hM.2.2.2.2.2⟩
    by_cases h0 : r.toFin.val = 0
    · have hrx : r = .x0 := Reg.toFin_inj.mp (Fin.ext h0); subst hrx; exact regFile_get_x0 _
    · by_cases h10 : r.toFin.val = 10
      · have hrx : r = .a0 := Reg.toFin_inj.mp (Fin.ext h10); subst hrx
        have hSet :
            (s.regs.set 10 (if isZero then 0 else FUnk)).get 10 =
            if isZero then 0 else FUnk := by
          rw [fr32_get_set _ 10 10 _ (by decide) (by decide)]; rfl
        change (s.regs.set 10 (if isZero then 0 else FUnk)).get 10 < FUnk at hr
        rw [hSet] at hr
        change st3.mach.data.regs.get .a0 =
          BitVec.ofNat 32 ((s.regs.set 10 (if isZero then 0 else FUnk)).get 10)
        rw [hSet]
        cases isZero with
        | false => exact absurd hr (by decide)
        | true => dsimp only [st3, d3]; rw [hA0_2]; exact beq_iff_eq.mp hCmp
      · change (s.regs.set 10 (if isZero then 0 else FUnk)).get r.toFin.val < FUnk at hr
        rw [fr32_get_set _ 10 r.toFin.val _ (by decide) r.toFin.isLt,
            ite_eq_right h0, ite_eq_right h10] at hr
        change st3.mach.data.regs.get r =
          BitVec.ofNat 32 ((s.regs.set 10 (if isZero then 0 else FUnk)).get r.toFin.val)
        rw [fr32_get_set _ 10 r.toFin.val _ (by decide) r.toFin.isLt,
            ite_eq_right h0, ite_eq_right h10]
        dsimp only [st3, d3, d2, d1]
        rw [regFile_get_set_ne _ .a0 r (fun he => h10 (by rw [← he]; rfl))]
        exact hM.2.2.2.1 r hr
  exact ⟨st3, hAv3, rfl, hInv, hM3⟩

public section

theorem s3NzCache_valid : FCacheValid valNoRetAvoid s3NzCache := by
  unfold s3NzCache; exact fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

theorem s3_snap_of_chk {t0 pc : Nat} {regs lo hi : FChunks (Nat × Nat)}
    {s : FState} {st : MmioState 32}
    (hReg : regs.all (fun p => decide (p.1 < 32)) = true)
    (hLo : lo.all (fun p => decide (p.1 < 4 ^ 7)) = true)
    (hHi : hi.all (fun p => decide (p.1 < 4 ^ 6)) = true)
    (hM : FStateMatches t0 s st) (hChk : fSnapCheckTree pc s.dt regs lo hi s = true) :
    FStateMatches st.tick (mkFSnapTree pc 0 regs lo hi) st := by
  have hM1 := fSnapCheckTree_sound hReg hLo hHi hM hChk
  exact ⟨hM1.1, hM1.2.1, (Nat.add_zero _).symm, hM1.2.2.2.1, hM1.2.2.2.2.1, hM1.2.2.2.2.2⟩

theorem s3_snap_of_parts {t0 pc : Nat} {regs lo hi : FChunks (Nat × Nat)}
    {s : FState} {st : MmioState 32}
    (hReg : regs.all (fun p => decide (p.1 < 32)) = true)
    (hLo : lo.all (fun p => decide (p.1 < 4 ^ 7)) = true)
    (hHi : hi.all (fun p => decide (p.1 < 4 ^ 6)) = true)
    (hM : FStateMatches t0 s st) (hPc : s.pc = pc)
    (hR : regs.all (fun p => s.regs.get p.1 == p.2) = true)
    (hL : lo.all (fun p => s.sramLo.get 7 p.1 == p.2) = true)
    (hH : hi.all (fun p => s.sramHi.get 6 p.1 == p.2) = true) :
    FStateMatches st.tick (mkFSnapTree pc 0 regs lo hi) st :=
  s3_snap_of_chk hReg hLo hHi hM (by unfold fSnapCheckTree; simp [hPc, hR, hL, hH])

private theorem s3StepNz_sound (env : MmioEnv 32) {x : BitVec 32} {t0 pLo pHi : Nat}
    {cache : FCache} {b0 : UInt8} {isZero : Bool} {s s' : FState} {st : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hVal : FCacheValid valNoRetAvoid cache)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 s st)
    (hB0 : st.mach.data.dmem.get? 0x6100_0004#32 = some b0)
    (hZ : (b0 == 0) = isZero)
    (hR : s3StepNz isZero cache x pLo pHi s = some s') :
    ∃ (k : Nat) (st' : MmioState 32),
      Boot0StepsAvoids env (fun p => valNoRetAvoid p = true) k st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      FStateMatches t0 s' st' ∧
      (∀ a : BitVec 32, pLo ≤ a.toNat → a.toNat < pHi →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) := by
  unfold s3StepNz at hR
  by_cases hPc : s.pc = 0x6000_2202
  · simp only [beq_iff_eq.mpr hPc, ↓reduceIte] at hR
    by_cases hS3 : s.regs.get 19 = 0x6100_0000
    · simp only [beq_iff_eq.mpr hS3, ↓reduceIte] at hR
      rw [fr32_wset_eq] at hR; injection hR with hEq; subst hEq
      obtain ⟨st3, hAv3, hDm3, hInv3, hM3⟩ :=
        s3_step_2202_3steps env hInv hM hPc hS3 hB0 hZ
      exact ⟨3, st3, hAv3, hInv3, hM3, fun a _ _ => by rw [hDm3]⟩
    · simp only [beq_false_of_ne hS3, Bool.false_eq_true, ↓reduceIte] at hR; cases hR
  · simp only [beq_false_of_ne hPc, Bool.false_eq_true, ↓reduceIte] at hR
    cases hP : fStepProt cache x (p2FMmio none) pLo pHi false s [] with
    | none => rw [hP] at hR; cases hR
    | some pr =>
      rw [hP] at hR; simp only [Option.map_some, Option.some.injEq] at hR; subst hR
      have hR1 : fRunProt cache x (p2FMmio none) pLo pHi false 1 1 s [] = some pr := by
        unfold fRunProt; simp only [show (1 : Nat) ≤ 16 by decide, ↓reduceIte]
        unfold fRunProtSmall; rw [hP]; rfl
      obtain ⟨st1, _, _, hAv1, hInv1, _, _, _, hM1, hPr1, _, _, _⟩ :=
        fRunProt_sound env 1 1 hVal (p2FMmio_none_agrees env t0 hNd) hInv hM hR1
      exact ⟨1, st1, hAv1, hInv1, hM1, hPr1⟩

private theorem s3RunNzSmall_sound (env : MmioEnv 32) {x : BitVec 32} {t0 pLo pHi : Nat}
    {cache : FCache} {b0 : UInt8} {isZero : Bool}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hVal : FCacheValid valNoRetAvoid cache)
    (hB0Lo : pLo ≤ 0x6100_0004) (hB0Hi : 0x6100_0004 < pHi) :
    ∀ n s s' st,
      FiveCoreRealMemInv x st.mach.data.dmem →
      FStateMatches t0 s st →
      st.mach.data.dmem.get? 0x6100_0004#32 = some b0 →
      (b0 == 0) = isZero →
      s3RunNzSmall isZero cache x pLo pHi n s = some s' →
      ∃ (k : Nat) (st' : MmioState 32),
        Boot0StepsAvoids env (fun p => valNoRetAvoid p = true) k st st' ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧
        FStateMatches t0 s' st' ∧
        (∀ a : BitVec 32, pLo ≤ a.toNat → a.toNat < pHi →
          st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a)
  | 0, s, s', st, hInv, hM, _, _, hR => by
    unfold s3RunNzSmall at hR; injection hR with hEq; subst hEq
    exact ⟨0, st, ⟨.refl (cfg := bao1xCfg) _, fun _ h => by omega⟩, hInv, hM, fun _ _ _ => rfl⟩
  | n + 1, s, s', st, hInv, hM, hB0, hZ, hR => by
    unfold s3RunNzSmall at hR
    cases h1 : s3StepNz isZero cache x pLo pHi s with
    | none => rw [h1] at hR; cases hR
    | some s1 =>
      rw [h1] at hR
      obtain ⟨k1, st1, hAv1, hInv1, hM1, hPr1⟩ :=
        s3StepNz_sound env hNd hVal hInv hM hB0 hZ h1
      have hB01 : st1.mach.data.dmem.get? 0x6100_0004#32 = some b0 :=
        (hPr1 0x6100_0004#32 (by change pLo ≤ 0x6100_0004; omega)
          (by change 0x6100_0004 < pHi; omega)).trans hB0
      obtain ⟨k2, st2, hAv2, hInv2, hM2, hPr2⟩ :=
        s3RunNzSmall_sound env hNd hVal hB0Lo hB0Hi n s1 s' st1 hInv1 hM1 hB01 hZ hR
      exact ⟨k1 + k2, st2, boot0StepsAvoids_trans hAv1 hAv2, hInv2, hM2,
        fun a ha1 ha2 => (hPr2 a ha1 ha2).trans (hPr1 a ha1 ha2)⟩

theorem s3RunNz_sound (env : MmioEnv 32) {x : BitVec 32} {t0 pLo pHi : Nat}
    {cache : FCache} {b0 : UInt8} {isZero : Bool}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hVal : FCacheValid valNoRetAvoid cache)
    (hB0Lo : pLo ≤ 0x6100_0004) (hB0Hi : 0x6100_0004 < pHi) :
    ∀ fuel n s s' st,
      FiveCoreRealMemInv x st.mach.data.dmem →
      FStateMatches t0 s st →
      st.mach.data.dmem.get? 0x6100_0004#32 = some b0 →
      (b0 == 0) = isZero →
      s3RunNz isZero cache x pLo pHi fuel n s = some s' →
      ∃ (k : Nat) (st' : MmioState 32),
        Boot0StepsAvoids env (fun p => valNoRetAvoid p = true) k st st' ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧
        FStateMatches t0 s' st' ∧
        (∀ a : BitVec 32, pLo ≤ a.toNat → a.toNat < pHi →
          st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a)
  | _, 0, s, s', st, hInv, hM, _, _, hR => by
    unfold s3RunNz at hR; injection hR with hEq; subst hEq
    exact ⟨0, st, ⟨.refl (cfg := bao1xCfg) _, fun _ h => by omega⟩, hInv, hM, fun _ _ _ => rfl⟩
  | 0, _ + 1, _, _, _, _, _, _, _, hR => by cases hR
  | fuel + 1, n + 1, s, s', st, hInv, hM, hB0, hZ, hR => by
    unfold s3RunNz at hR; dsimp only at hR
    by_cases hn : n < 4
    · simp only [hn, ↓reduceIte] at hR
      exact s3RunNzSmall_sound env hNd hVal hB0Lo hB0Hi (n + 1) s s' st hInv hM hB0 hZ hR
    · simp only [hn, ↓reduceIte] at hR
      have hB0Step : ∀ {sa sb : MmioState 32},
          (∀ a : BitVec 32, pLo ≤ a.toNat → a.toNat < pHi →
            sb.mach.data.dmem.get? a = sa.mach.data.dmem.get? a) →
          sa.mach.data.dmem.get? 0x6100_0004#32 = some b0 →
          sb.mach.data.dmem.get? 0x6100_0004#32 = some b0 := fun hPr hA =>
        (hPr 0x6100_0004#32 (by change pLo ≤ 0x6100_0004; omega)
          (by change 0x6100_0004 < pHi; omega)).trans hA
      cases h1 : s3RunNz isZero cache x pLo pHi fuel ((n + 1) / 4) s with
      | none => rw [h1] at hR; cases hR
      | some s1 =>
        rw [h1] at hR; dsimp only at hR
        cases h2 : s3RunNz isZero cache x pLo pHi fuel ((n + 1 - (n + 1) / 4) / 3) s1 with
        | none => rw [h2] at hR; cases hR
        | some s2 =>
          rw [h2] at hR; dsimp only at hR
          cases h3 : s3RunNz isZero cache x pLo pHi fuel
              ((n + 1 - (n + 1) / 4 - (n + 1 - (n + 1) / 4) / 3) / 2) s2 with
          | none => rw [h3] at hR; cases hR
          | some s3 =>
            rw [h3] at hR; dsimp only at hR
            obtain ⟨k1, st1, hAv1, hInv1, hM1, hPr1⟩ :=
              s3RunNz_sound env hNd hVal hB0Lo hB0Hi fuel _ s s1 st hInv hM hB0 hZ h1
            have hB01 := hB0Step hPr1 hB0
            obtain ⟨k2, st2, hAv2, hInv2, hM2, hPr2⟩ :=
              s3RunNz_sound env hNd hVal hB0Lo hB0Hi fuel _ s1 s2 st1 hInv1 hM1 hB01 hZ h2
            have hB02 := hB0Step hPr2 hB01
            obtain ⟨k3, st3, hAv3, hInv3, hM3, hPr3⟩ :=
              s3RunNz_sound env hNd hVal hB0Lo hB0Hi fuel _ s2 s3 st2 hInv2 hM2 hB02 hZ h3
            have hB03 := hB0Step hPr3 hB02
            obtain ⟨k4, st4, hAv4, hInv4, hM4, hPr4⟩ :=
              s3RunNz_sound env hNd hVal hB0Lo hB0Hi fuel _ s3 s' st3 hInv3 hM3 hB03 hZ hR
            exact ⟨_, st4,
              boot0StepsAvoids_trans hAv1 (boot0StepsAvoids_trans hAv2
                (boot0StepsAvoids_trans hAv3 hAv4)),
              hInv4, hM4,
              fun a ha1 ha2 =>
                (hPr4 a ha1 ha2).trans ((hPr3 a ha1 ha2).trans
                  ((hPr2 a ha1 ha2).trans (hPr1 a ha1 ha2)))⟩

private theorem s3_nz_lbu3_sound (env : MmioEnv 32) {x : BitVec 32} {st2s : MmioState 32}
    {b0 : UInt8} {isZero : Bool} {n3 nStep : Nat} {s5 : FState}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st2s.mach.data.dmem)
    (hM : FStateMatches st2s.tick s3Nz2EndSnap st2s)
    (hB0 : st2s.mach.data.dmem.get? 0x6100_0004#32 = some b0) (hZ : (b0 == 0) = isZero)
    (hBy0 : st2s.mach.data.dmem.get? 0x6100_6028#32 = some 0x6c)
    (hBy1 : st2s.mach.data.dmem.get? 0x6100_6029#32 = some 0x69)
    (hBy2 : st2s.mach.data.dmem.get? 0x6100_602a#32 = some 0x64)
    (hRun : s3NzLbu3 isZero n3 nStep x = some s5) :
    ∃ (k : Nat) (st5 : MmioState 32),
      Boot0StepsAvoids env (fun p => valNoRetAvoid p = true) k st2s st5 ∧
      FiveCoreRealMemInv x st5.mach.data.dmem ∧
      st5.mach.data.dmem.get? 0x6100_0004#32 = some b0 ∧ FStateMatches st2s.tick s5 st5 := by
  have hDecLbu : boot0FetchDecode 0x6000_0870#32 = some (4, ⟨.LBU .a3 ⟨.a0, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hA0Idx : Reg.a0.toFin.val = 10 := by decide
  have hA3Idx : Reg.a3.toFin.val = 13 := by decide
  have hI0 : ((0 : Int64).toBitVec.setWidth 32).toNat = 0 := rfl
  unfold s3NzLbu3 at hRun
  cases hr3 : s3RunNz isZero s3NzCache x 0x6100_0004 0x6100_602b 11 n3 s3Nz2EndSnap with
  | none => rw [hr3] at hRun; cases hRun
  | some s3 =>
    rw [hr3] at hRun; dsimp only at hRun
    cases hc3 : (s3.pc == 0x6000_0870 && s3.regs.get 10 == 0x6100_6028) with
    | false => rw [hc3] at hRun; cases hRun
    | true =>
      rw [hc3] at hRun
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, fr32_wset_eq] at hRun
      simp only [Bool.and_eq_true, beq_iff_eq] at hc3
      cases hr4 : s3RunNz isZero s3NzCache x 0x6100_0004 0x6100_602b 4 nStep
          { s3 with pc := 0x6000_0874, dt := s3.dt + 1, regs := s3.regs.set 13 0x6c } with
      | none => rw [hr4] at hRun; cases hRun
      | some s4 =>
        rw [hr4] at hRun; dsimp only at hRun
        cases hc4 : (s4.pc == 0x6000_0870 && s4.regs.get 10 == 0x6100_6029) with
        | false => rw [hc4] at hRun; cases hRun
        | true =>
          rw [hc4] at hRun; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRun
          simp only [Bool.and_eq_true, beq_iff_eq] at hc4
          cases hr5 : s3RunNz isZero s3NzCache x 0x6100_0004 0x6100_602b 4 nStep
              { s4 with pc := 0x6000_0874, dt := s4.dt + 1, regs := s4.regs.set 13 0x69 } with
          | none => rw [hr5] at hRun; cases hRun
          | some s5a =>
            rw [hr5] at hRun; dsimp only at hRun
            cases hc5 : (s5a.pc == 0x6000_0870 && s5a.regs.get 10 == 0x6100_602a) with
            | false => rw [hc5] at hRun; cases hRun
            | true =>
              rw [hc5] at hRun; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRun
              injection hRun with hEq; subst hEq; simp only [Bool.and_eq_true, beq_iff_eq] at hc5
              obtain ⟨k3, st3, hB3, hInv3, hM3, hPr3⟩ :=
                s3RunNz_sound env hNd s3NzCache_valid (by decide) (by decide) 11 n3 _ _ _
                  hInv hM hB0 hZ hr3
              obtain ⟨st3l, hB3l, hD3l, hInv3l, _, _, _, hM3l⟩ :=
                f_step_lbu_sram_byte env (avoidP := fun p => valNoRetAvoid p = true)
                  0x6000_0870#32 .a3 .a0 0 0x6c hDecLbu (by decide) hInv3 hM3 hc3.1
                  (by rw [hA0Idx, hc3.2]; decide)
                  (by rw [hA0Idx, hc3.2, hI0]
                      exact (hPr3 0x6100_6028#32 (by decide) (by decide)).trans hBy0)
              have hM3l' : FStateMatches st2s.tick
                  { s3 with pc := 0x6000_0874, dt := s3.dt + 1,
                            regs := s3.regs.set 13 0x6c } st3l := by
                rw [hA3Idx] at hM3l; exact hM3l
              have hB0_3l : st3l.mach.data.dmem.get? 0x6100_0004#32 = some b0 := by
                rw [hD3l]; exact (hPr3 0x6100_0004#32 (by decide) (by decide)).trans hB0
              obtain ⟨k4, st4, hB4, hInv4, hM4, hPr4⟩ :=
                s3RunNz_sound env hNd s3NzCache_valid (by decide) (by decide) 4 nStep _ _ _
                  hInv3l hM3l' hB0_3l hZ hr4
              obtain ⟨st4l, hB4l, hD4l, hInv4l, _, _, _, hM4l⟩ :=
                f_step_lbu_sram_byte env (avoidP := fun p => valNoRetAvoid p = true)
                  0x6000_0870#32 .a3 .a0 0 0x69 hDecLbu (by decide) hInv4 hM4 hc4.1
                  (by rw [hA0Idx, hc4.2]; decide)
                  (by rw [hA0Idx, hc4.2, hI0]
                      exact (hPr4 0x6100_6029#32 (by decide) (by decide)).trans
                        (by rw [hD3l]
                            exact (hPr3 0x6100_6029#32 (by decide) (by decide)).trans hBy1))
              have hM4l' : FStateMatches st2s.tick
                  { s4 with pc := 0x6000_0874, dt := s4.dt + 1,
                            regs := s4.regs.set 13 0x69 } st4l := by
                rw [hA3Idx] at hM4l; exact hM4l
              have hB0_4l : st4l.mach.data.dmem.get? 0x6100_0004#32 = some b0 := by
                rw [hD4l]; exact (hPr4 0x6100_0004#32 (by decide) (by decide)).trans hB0_3l
              obtain ⟨k5, st5a, hB5, hInv5, hM5, hPr5⟩ :=
                s3RunNz_sound env hNd s3NzCache_valid (by decide) (by decide) 4 nStep _ _ _
                  hInv4l hM4l' hB0_4l hZ hr5
              obtain ⟨st5l, hB5l, hD5l, hInv5l, _, _, _, hM5l⟩ :=
                f_step_lbu_sram_byte env (avoidP := fun p => valNoRetAvoid p = true)
                  0x6000_0870#32 .a3 .a0 0 0x64 hDecLbu (by decide) hInv5 hM5 hc5.1
                  (by rw [hA0Idx, hc5.2]; decide)
                  (by rw [hA0Idx, hc5.2, hI0]
                      exact (hPr5 0x6100_602a#32 (by decide) (by decide)).trans
                        (by rw [hD4l]
                            exact (hPr4 0x6100_602a#32 (by decide) (by decide)).trans
                              (by rw [hD3l]
                                  exact (hPr3 0x6100_602a#32 (by decide) (by decide)).trans hBy2)))
              have hM5l' : FStateMatches st2s.tick
                  { s5a with pc := 0x6000_0874, dt := s5a.dt + 1,
                             regs := s5a.regs.set 13 0x64 } st5l := by
                rw [hA3Idx] at hM5l; exact hM5l
              have hB0_5l : st5l.mach.data.dmem.get? 0x6100_0004#32 = some b0 := by
                rw [hD5l]; exact (hPr5 0x6100_0004#32 (by decide) (by decide)).trans hB0_4l
              exact ⟨_, st5l,
                boot0StepsAvoids_trans hB3 (boot0StepsAvoids_trans hB3l
                  (boot0StepsAvoids_trans hB4 (boot0StepsAvoids_trans hB4l
                    (boot0StepsAvoids_trans hB5 hB5l)))),
                hInv5l, hB0_5l, hM5l'⟩

private theorem s3_nz_sb2_sound (env : MmioEnv 32) {x : BitVec 32} {st6 : MmioState 32}
    {b0 : UInt8} {isZero : Bool} {n6b nStep : Nat} {s6 s7 : FState}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st6.mach.data.dmem)
    (hM : FStateMatches st6.tick s6 st6)
    (hB0 : st6.mach.data.dmem.get? 0x6100_0004#32 = some b0) (hZ : (b0 == 0) = isZero)
    (hRun : s3NzSb2 isZero n6b nStep s6 x = some s7) :
    ∃ (k : Nat) (st7 : MmioState 32),
      Boot0StepsAvoids env (fun p => valNoRetAvoid p = true) k st6 st7 ∧
      FiveCoreRealMemInv x st7.mach.data.dmem ∧
      st7.mach.data.dmem.get? 0x6100_0004#32 = some b0 ∧
      st7.mach.data.dmem.get? 0x6100_6034#32 = some 0x65 ∧
      st7.mach.data.dmem.get? 0x6100_6035#32 = some 0x64 ∧
      FStateMatches st6.tick s7 st7 := by
  have hDecSb : boot0FetchDecode 0x6001_3ee4#32 = some (4, ⟨.SB .a4 ⟨.a3, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hA3Idx : Reg.a3.toFin.val = 13 := by decide
  have hA4Idx : Reg.a4.toFin.val = 14 := by decide
  have hI0 : ((0 : Int64).toBitVec.setWidth 32).toNat = 0 := rfl
  unfold s3NzSb2 at hRun
  cases hra : s3RunNz isZero s3NzCache x 0x6100_0004 0x6100_0005 12 n6b s6 with
  | none => rw [hra] at hRun; cases hRun
  | some sa =>
    rw [hra] at hRun; dsimp only at hRun
    cases hca : (sa.pc == 0x6001_3ee4 && sa.regs.get 13 == 0x6100_6034 &&
        sa.regs.get 14 == 0x65) with
    | false => rw [hca] at hRun; cases hRun
    | true =>
      rw [hca] at hRun
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Tree4.withSet_eq] at hRun
      simp only [Bool.and_eq_true, beq_iff_eq] at hca
      cases hrb : s3RunNz isZero s3NzCache x 0x6100_0004 0x6100_6036 4 nStep
          { sa with pc := 0x6001_3ee8, dt := sa.dt + 1,
                    sramLo := sa.sramLo.set 7 6157 FUnk } with
      | none => rw [hrb] at hRun; cases hRun
      | some sb =>
        rw [hrb] at hRun; dsimp only at hRun
        cases hcb : (sb.pc == 0x6001_3ee4 && sb.regs.get 13 == 0x6100_6035 &&
            sb.regs.get 14 == 0x64) with
        | false => rw [hcb] at hRun; cases hRun
        | true =>
          rw [hcb] at hRun; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRun
          injection hRun with hEq; subst hEq; simp only [Bool.and_eq_true, beq_iff_eq] at hcb
          obtain ⟨ka, sta, hBa, hInva, hMa, hPra⟩ :=
            s3RunNz_sound env hNd s3NzCache_valid (by decide) (by decide) 12 n6b _ _ _
              hInv hM hB0 hZ hra
          obtain ⟨stas, hBas, hInvas, _, _, _, hBya, hPras, hMas⟩ :=
            f_step_sb_sram_byte env (avoidP := fun p => valNoRetAvoid p = true)
              0x6001_3ee4#32 .a4 .a3 0 hDecSb (by decide) hInva hMa hca.1.1
              (by rw [hA3Idx, hca.1.2]; decide) (by rw [hA4Idx, hca.2]; decide)
              (by rw [hA3Idx, hca.1.2, hI0]; decide)
          have hBya' : stas.mach.data.dmem.get? 0x6100_6034#32 = some 0x65 := by
            rw [hA3Idx, hA4Idx, hca.1.2, hca.2, hI0] at hBya; exact hBya
          have hB0a : stas.mach.data.dmem.get? 0x6100_0004#32 = some b0 := by
            rw [hPras 0x6100_0004#32 (by rw [hA3Idx, hca.1.2, hI0]; decide),
                hPra 0x6100_0004#32 (by decide) (by decide), hB0]
          have hMas' : FStateMatches st6.tick
              { sa with pc := 0x6001_3ee8, dt := sa.dt + 1,
                        sramLo := sa.sramLo.set 7 6157 FUnk } stas := by
            rw [hA3Idx, hca.1.2, hI0] at hMas; exact hMas
          obtain ⟨kb, stb, hBb, hInvb, hMb, hPrb⟩ :=
            s3RunNz_sound env hNd s3NzCache_valid (by decide) (by decide) 4 nStep _ _ _
              hInvas hMas' hB0a hZ hrb
          obtain ⟨stbs, hBbs, hInvbs, _, _, _, hByb, hPrbs, hMbs⟩ :=
            f_step_sb_sram_byte env (avoidP := fun p => valNoRetAvoid p = true)
              0x6001_3ee4#32 .a4 .a3 0 hDecSb (by decide) hInvb hMb hcb.1.1
              (by rw [hA3Idx, hcb.1.2]; decide) (by rw [hA4Idx, hcb.2]; decide)
              (by rw [hA3Idx, hcb.1.2, hI0]; decide)
          have hByb' : stbs.mach.data.dmem.get? 0x6100_6035#32 = some 0x64 := by
            rw [hA3Idx, hA4Idx, hcb.1.2, hcb.2, hI0] at hByb; exact hByb
          have hBya_b : stbs.mach.data.dmem.get? 0x6100_6034#32 = some 0x65 := by
            rw [hPrbs 0x6100_6034#32 (by rw [hA3Idx, hcb.1.2, hI0]; decide),
                hPrb 0x6100_6034#32 (by decide) (by decide), hBya']
          have hB0b : stbs.mach.data.dmem.get? 0x6100_0004#32 = some b0 := by
            rw [hPrbs 0x6100_0004#32 (by rw [hA3Idx, hcb.1.2, hI0]; decide),
                hPrb 0x6100_0004#32 (by decide) (by decide), hB0a]
          have hMbs' : FStateMatches st6.tick
              { sb with pc := 0x6001_3ee8, dt := sb.dt + 1,
                        sramLo := sb.sramLo.set 7 6157 FUnk } stbs := by
            rw [hA3Idx, hcb.1.2, hI0] at hMbs; exact hMbs
          exact ⟨_, stbs,
            boot0StepsAvoids_trans hBa (boot0StepsAvoids_trans hBas
              (boot0StepsAvoids_trans hBb hBbs)),
            hInvbs, hB0b, hBya_b, hByb', hMbs'⟩

private theorem s3_nz_lbu2_sound (env : MmioEnv 32) {x : BitVec 32} {st7 : MmioState 32}
    {b0 : UInt8} {isZero : Bool} {n7 nStep : Nat} {s7 s8 : FState}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st7.mach.data.dmem)
    (hM : FStateMatches st7.tick s7 st7)
    (hB0 : st7.mach.data.dmem.get? 0x6100_0004#32 = some b0) (hZ : (b0 == 0) = isZero)
    (hBy0 : st7.mach.data.dmem.get? 0x6100_6034#32 = some 0x65)
    (hBy1 : st7.mach.data.dmem.get? 0x6100_6035#32 = some 0x64)
    (hRun : s3NzLbu2 isZero n7 nStep s7 x = some s8) :
    ∃ (k : Nat) (st8 : MmioState 32),
      Boot0StepsAvoids env (fun p => valNoRetAvoid p = true) k st7 st8 ∧
      FiveCoreRealMemInv x st8.mach.data.dmem ∧
      st8.mach.data.dmem.get? 0x6100_0004#32 = some b0 ∧ FStateMatches st7.tick s8 st8 := by
  have hDecLbu : boot0FetchDecode 0x6000_0870#32 = some (4, ⟨.LBU .a3 ⟨.a0, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hA0Idx : Reg.a0.toFin.val = 10 := by decide
  have hA3Idx : Reg.a3.toFin.val = 13 := by decide
  have hI0 : ((0 : Int64).toBitVec.setWidth 32).toNat = 0 := rfl
  unfold s3NzLbu2 at hRun
  cases hra : s3RunNz isZero s3NzCache x 0x6100_0004 0x6100_6036 11 n7 s7 with
  | none => rw [hra] at hRun; cases hRun
  | some sa =>
    rw [hra] at hRun; dsimp only at hRun
    cases hca : (sa.pc == 0x6000_0870 && sa.regs.get 10 == 0x6100_6034) with
    | false => rw [hca] at hRun; cases hRun
    | true =>
      rw [hca] at hRun
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, fr32_wset_eq] at hRun
      simp only [Bool.and_eq_true, beq_iff_eq] at hca
      cases hrb : s3RunNz isZero s3NzCache x 0x6100_0004 0x6100_6036 4 nStep
          { sa with pc := 0x6000_0874, dt := sa.dt + 1, regs := sa.regs.set 13 0x65 } with
      | none => rw [hrb] at hRun; cases hRun
      | some sb =>
        rw [hrb] at hRun; dsimp only at hRun
        cases hcb : (sb.pc == 0x6000_0870 && sb.regs.get 10 == 0x6100_6035) with
        | false => rw [hcb] at hRun; cases hRun
        | true =>
          rw [hcb] at hRun; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRun
          injection hRun with hEq; subst hEq; simp only [Bool.and_eq_true, beq_iff_eq] at hcb
          obtain ⟨ka, sta, hBa, hInva, hMa, hPra⟩ :=
            s3RunNz_sound env hNd s3NzCache_valid (by decide) (by decide) 11 n7 _ _ _
              hInv hM hB0 hZ hra
          obtain ⟨stal, hBal, hDal, hInval, _, _, _, hMal⟩ :=
            f_step_lbu_sram_byte env (avoidP := fun p => valNoRetAvoid p = true)
              0x6000_0870#32 .a3 .a0 0 0x65 hDecLbu (by decide) hInva hMa hca.1
              (by rw [hA0Idx, hca.2]; decide)
              (by rw [hA0Idx, hca.2, hI0]
                  exact (hPra 0x6100_6034#32 (by decide) (by decide)).trans hBy0)
          have hMal' : FStateMatches st7.tick
              { sa with pc := 0x6000_0874, dt := sa.dt + 1,
                        regs := sa.regs.set 13 0x65 } stal := by
            rw [hA3Idx] at hMal; exact hMal
          have hB0a : stal.mach.data.dmem.get? 0x6100_0004#32 = some b0 := by
            rw [hDal]; exact (hPra 0x6100_0004#32 (by decide) (by decide)).trans hB0
          obtain ⟨kb, stb, hBb, hInvb, hMb, hPrb⟩ :=
            s3RunNz_sound env hNd s3NzCache_valid (by decide) (by decide) 4 nStep _ _ _
              hInval hMal' hB0a hZ hrb
          obtain ⟨stbl, hBbl, hDbl, hInvbl, _, _, _, hMbl⟩ :=
            f_step_lbu_sram_byte env (avoidP := fun p => valNoRetAvoid p = true)
              0x6000_0870#32 .a3 .a0 0 0x64 hDecLbu (by decide) hInvb hMb hcb.1
              (by rw [hA0Idx, hcb.2]; decide)
              (by rw [hA0Idx, hcb.2, hI0]
                  exact (hPrb 0x6100_6035#32 (by decide) (by decide)).trans
                    (by rw [hDal]
                        exact (hPra 0x6100_6035#32 (by decide) (by decide)).trans hBy1))
          have hMbl' : FStateMatches st7.tick
              { sb with pc := 0x6000_0874, dt := sb.dt + 1,
                        regs := sb.regs.set 13 0x64 } stbl := by
            rw [hA3Idx] at hMbl; exact hMbl
          have hB0b : stbl.mach.data.dmem.get? 0x6100_0004#32 = some b0 := by
            rw [hDbl]; exact (hPrb 0x6100_0004#32 (by decide) (by decide)).trans hB0a
          exact ⟨_, stbl,
            boot0StepsAvoids_trans hBa (boot0StepsAvoids_trans hBal
              (boot0StepsAvoids_trans hBb hBbl)),
            hInvbl, hB0b, hMbl'⟩

private theorem s3_opt_map_eq_some {α β : Type} {o : Option α} {f : α → β} {b : β}
    (h : o.map f = some b) : ∃ a, o = some a ∧ f a = b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩

theorem s3_snap_of_noDt {t0 pc : Nat} {regs lo hi : FChunks (Nat × Nat)}
    {s : FState} {st : MmioState 32}
    (hReg : regs.all (fun p => decide (p.1 < 32)) = true)
    (hLo : lo.all (fun p => decide (p.1 < 4 ^ 7)) = true)
    (hHi : hi.all (fun p => decide (p.1 < 4 ^ 6)) = true)
    (hM : FStateMatches t0 s st)
    (hChk : fSnapCheckNoDt pc regs lo hi s = true) :
    FStateMatches st.tick (mkFSnapTree pc 0 regs lo hi) st := by
  apply s3_snap_of_chk hReg hLo hHi hM
  unfold fSnapCheckNoDt at hChk
  unfold fSnapCheckTree
  simp only [Bool.and_eq_true, beq_iff_eq] at hChk ⊢
  exact ⟨⟨⟨⟨hChk.1.1.1, trivial⟩, hChk.1.1.2⟩, hChk.1.2⟩, hChk.2⟩

structure S3SnapBundle where
  pc : Nat
  r : FChunks (Nat × Nat)
  l : FChunks (Nat × Nat)
  hi : FChunks (Nat × Nat)
  hR : r.all (fun p => decide (p.1 < 32)) = true
  hL : l.all (fun p => decide (p.1 < 4 ^ 7)) = true
  hH : hi.all (fun p => decide (p.1 < 4 ^ 6)) = true

theorem s3_nz_branch_to_die (env : MmioEnv 32) {x : BitVec 32} {st2s : MmioState 32}
    {b0 : UInt8} {isZero : Bool} {n3 n6a n6b n7 n8a n8b ns1 ns2 ns3 : Nat}
    (b5 b6 b7 b8 b9 : S3SnapBundle)
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st2s.mach.data.dmem)
    (hM : FStateMatches st2s.tick s3Nz2EndSnap st2s)
    (hB0 : st2s.mach.data.dmem.get? 0x6100_0004#32 = some b0) (hZ : (b0 == 0) = isZero)
    (hBy0 : st2s.mach.data.dmem.get? 0x6100_6028#32 = some 0x6c)
    (hBy1 : st2s.mach.data.dmem.get? 0x6100_6029#32 = some 0x69)
    (hBy2 : st2s.mach.data.dmem.get? 0x6100_602a#32 = some 0x64)
    (hc5 : ((s3NzLbu3 isZero n3 ns1 x).map fun s =>
      fSnapCheckNoDt b5.pc b5.r b5.l b5.hi s) = some true)
    (hc6 : ((s3RunNz isZero s3NzCache x 0x6100_0004 0x6100_0005 12 n6a
      (mkFSnapTree b5.pc 0 b5.r b5.l b5.hi)).map fun s =>
      fSnapCheckNoDt b6.pc b6.r b6.l b6.hi s) = some true)
    (hc7 : ((s3NzSb2 isZero n6b ns2 (mkFSnapTree b6.pc 0 b6.r b6.l b6.hi) x).map fun s =>
      fSnapCheckNoDt b7.pc b7.r b7.l b7.hi s) = some true)
    (hc8 : ((s3NzLbu2 isZero n7 ns3 (mkFSnapTree b7.pc 0 b7.r b7.l b7.hi) x).map fun s =>
      fSnapCheckNoDt b8.pc b8.r b8.l b8.hi s) = some true)
    (hc9 : ((s3RunNz isZero s3NzCache x 0x6100_0004 0x6100_0005 12 n8a
      (mkFSnapTree b8.pc 0 b8.r b8.l b8.hi)).map fun s =>
      fSnapCheckNoDt b9.pc b9.r b9.l b9.hi s) = some true)
    (hcE : ((s3RunNz isZero s3NzCache x 0x6100_0004 0x6100_0005 12 n8b
      (mkFSnapTree b9.pc 0 b9.r b9.l b9.hi)).map fun s =>
      s.pc == 0x6000_5d48) = some true) :
    ∃ nTail stDie,
      Boot0StepsAvoids env (fun p => valNoRetAvoid p = true) nTail st2s stDie ∧
      FiveCoreRealMemInv x stDie.mach.data.dmem ∧
      stDie.mach.pc = pc64 0x6000_5d48#32 := by
  obtain ⟨s5, hm5, hc5'⟩ := s3_opt_map_eq_some hc5
  obtain ⟨k5, st5, hB5, hI5, hB05, hM50⟩ :=
    s3_nz_lbu3_sound env hNd hInv hM hB0 hZ hBy0 hBy1 hBy2 hm5
  have hM5 := s3_snap_of_noDt b5.hR b5.hL b5.hH hM50 hc5'
  obtain ⟨s6, hm6, hc6'⟩ := s3_opt_map_eq_some hc6
  obtain ⟨k6, st6, hB6, hI6, hM60, hPr6⟩ :=
    s3RunNz_sound env hNd s3NzCache_valid (by decide) (by decide) 12 n6a _ _ _
      hI5 hM5 hB05 hZ hm6
  have hB06 : st6.mach.data.dmem.get? 0x6100_0004#32 = some b0 :=
    (hPr6 0x6100_0004#32 (by decide) (by decide)).trans hB05
  have hM6 := s3_snap_of_noDt b6.hR b6.hL b6.hH hM60 hc6'
  obtain ⟨s7, hm7, hc7'⟩ := s3_opt_map_eq_some hc7
  obtain ⟨k7, st7, hB7, hI7, hB07, hBy34, hBy35, hM70⟩ :=
    s3_nz_sb2_sound env hNd hI6 hM6 hB06 hZ hm7
  have hM7 := s3_snap_of_noDt b7.hR b7.hL b7.hH hM70 hc7'
  obtain ⟨s8, hm8, hc8'⟩ := s3_opt_map_eq_some hc8
  obtain ⟨k8, st8, hB8, hI8, hB08, hM80⟩ :=
    s3_nz_lbu2_sound env hNd hI7 hM7 hB07 hZ hBy34 hBy35 hm8
  have hM8 := s3_snap_of_noDt b8.hR b8.hL b8.hH hM80 hc8'
  obtain ⟨s9, hm9, hc9'⟩ := s3_opt_map_eq_some hc9
  obtain ⟨k9, st9, hB9, hI9, hM90, hPr9⟩ :=
    s3RunNz_sound env hNd s3NzCache_valid (by decide) (by decide) 12 n8a _ _ _
      hI8 hM8 hB08 hZ hm9
  have hB09 : st9.mach.data.dmem.get? 0x6100_0004#32 = some b0 :=
    (hPr9 0x6100_0004#32 (by decide) (by decide)).trans hB08
  have hM9 := s3_snap_of_noDt b9.hR b9.hL b9.hH hM90 hc9'
  obtain ⟨sE, hmE, hcE'⟩ := s3_opt_map_eq_some hcE
  obtain ⟨kE, stDie, hBE, hIDie, hMDie, _⟩ :=
    s3RunNz_sound env hNd s3NzCache_valid (by decide) (by decide) 12 n8b _ _ _
      hI9 hM9 hB09 hZ hmE
  exact ⟨_, stDie,
    boot0StepsAvoids_trans hB5 (boot0StepsAvoids_trans hB6 (boot0StepsAvoids_trans hB7
      (boot0StepsAvoids_trans hB8 (boot0StepsAvoids_trans hB9 hBE)))),
    hIDie, by rw [hMDie.2.1, beq_iff_eq.mp hcE']⟩

end -- public section

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.s3_nz_branch_to_die'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s3_nz_branch_to_die

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
