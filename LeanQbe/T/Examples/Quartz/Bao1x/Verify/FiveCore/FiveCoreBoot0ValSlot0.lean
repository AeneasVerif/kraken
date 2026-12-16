/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Sc1Erase2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0ValCommon

/-!
# Phase 3 `validate_image` Prologue + Slot 0 (`FiveCoreBoot0ValSlot0`)

Executes real POR steps `6,342,452 → 10,304,891` (`0x6000_5c22 → 0x6001_1232` Slot 1):
- Captures `ValidateImageRun` prologue gates (`stValCall`, `stSigMagic`, `stAfterMagic`, `stVer`,
  `stAfterVer`, `stFc`, `stAfterFc`, `hValCallDmem`, `hFcFirstExit`),
- Executes Slot 0 `DECOMP` (+ unconditional `hNoRev`), `val_copy_vk`, `postVk` (`fRunProt`),
  `VERIFY_PH` (+ unconditional `a0 = 0 → BOOT1_START` contradiction proving `a0 ≠ 0`),
  and steps to Slot 1 `DECOMP` entry (`valSlot1StartSnap`).
Strictly Tier-0 (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`, zero
overrides).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

def valFcAvoid (p : BitVec 32) : Bool :=
  p2AvoidAll p && (p != 0x6000_a898#32)

def valSlot1StartRegs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x6000ad70), (2, 0x611ff42c), (6, 0x60013df4), (8, 0x0), (9, 0x1a65ba),
            (10, 0x611ff83c)])
      (.leaf [(11, 0x611ff954), (12, 0x0), (13, 0x611ff974), (14, 0x611ff974), (15, 0x8828314e),
            (16, 0x0)]))
    (.node
      (.leaf [(17, 0x20), (18, 0x611ffef4), (19, 0x611ffa74), (20, 0x3f), (21, 0x60000000),
            (22, 0x7c)])
      (.leaf [(23, 0x104), (24, 0x611ff9ec), (25, 0x2), (26, 0x603da000), (27, 0x600000e0),
            (31, 0x611ff974)])))
def valSlot1StartLo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000), (6144, 0x40000)])
    (.leaf [(6145, 0x0), (6146, 0x6c627570), (6147, 0x6b206369), (6148, 0x806e7965),
          (6149, 0x3ffec), (6150, 0x0)]))
def valSlot1StartHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3325, 0x611ff997), (3326, 0x6001532c), (3327, 0xe0000020), (3328, 0x0),
                  (3329, 0x611ff9ec), (3330, 0xe0), (3331, 0x7c)])
            (.leaf [(3332, 0x60000000), (3333, 0x3f), (3334, 0x611ffa74), (3335, 0x611ffef4),
                  (3336, 0x611ff69c), (3337, 0xa9e9), (3338, 0x0), (3340, 0xe5c2c32f)]))
          (.node
            (.leaf [(3341, 0x51fbabda), (3342, 0x985f7aa8), (3344, 0xff00), (3345, 0x600000bc),
                  (3346, 0x60020084), (3347, 0x3b9f7c), (3348, 0x39c)])
            (.leaf [(3349, 0x40020600), (3350, 0x60020000), (3351, 0x3000006f), (3352, 0x368dead7),
                  (3353, 0x6d226ef7), (3354, 0x27ba0d10), (3355, 0xec113a7d), (3356, 0x11715ee4)])))
        (.node
          (.node
            (.leaf [(3357, 0xf92c005d), (3358, 0xd75eaa6d), (3359, 0xba00ebaf), (3360, 0xb9383abd),
                  (3361, 0xbb32f13d), (3362, 0x75380a39), (3363, 0xab4f4f46)])
            (.leaf [(3364, 0xfd0872e4), (3365, 0xa6c9b8aa), (3366, 0xd1831b7e), (3367, 0xeb5deb2),
                  (3368, 0x0), (3369, 0x0), (3370, 0x0), (3371, 0x0)]))
          (.node
            (.leaf [(3372, 0x0), (3373, 0x0), (3374, 0x0), (3375, 0x0), (3376, 0x0), (3377, 0x0),
                  (3378, 0x0)])
            (.leaf [(3379, 0x0), (3380, 0x0), (3381, 0x0), (3382, 0x0), (3383, 0x0), (3384, 0x100),
                  (3385, 0x79756d79), (3386, 0x42616f33)]))))
      (.node
        (.node
          (.node
            (.leaf [(3387, 0x39c), (3388, 0x2), (3389, 0x1), (3390, 0x0), (3391, 0x0), (3392, 0x0),
                  (3393, 0x0)])
            (.leaf [(3394, 0x0), (3395, 0x0), (3396, 0x0), (3397, 0x0), (3398, 0x985f7aa8),
                  (3399, 0x51fbabda), (3400, 0xe5c2c32f), (3401, 0xeb3b9b74)]))
          (.node
            (.leaf [(3402, 0xd2882319), (3403, 0xdda76001), (3404, 0x9dfb8858), (3405, 0x3a5209a4),
                  (3406, 0x316f6162), (3407, 0xc65d1379), (3408, 0xf7f4af67)])
            (.leaf [(3409, 0x3b952d3), (3410, 0xbf8e7828), (3411, 0x7886c792), (3412, 0x77b33821),
                  (3413, 0x19150b37), (3414, 0x8828314e), (3415, 0x326f6162), (3416, 0x29999780)])))
        (.node
          (.node
            (.leaf [(3417, 0x404ed0ed), (3418, 0xca524b12), (3419, 0xb254aee9), (3420, 0x2af7df4b),
                  (3421, 0x4c008a7b), (3422, 0xd15b0641), (3423, 0xa7782040)])
            (.leaf [(3424, 0x61746562), (3425, 0xe3ea9b1c), (3426, 0x75c8ea2a), (3427, 0x9480c107),
                  (3428, 0x1cff7e38), (3429, 0x82426174), (3430, 0x5281fdaf), (3431, 0x2e3571d8)]))
          (.node
            (.leaf [(3432, 0xbb583fdf), (3433, 0x20766564), (3434, 0x0), (3435, 0x0), (3436, 0x0),
                  (3437, 0x0), (3438, 0x0)])
            (.leaf [(3439, 0x1), (3440, 0x0), (3441, 0x985f7aa8), (3442, 0x51fbabda),
                  (3443, 0xe5c2c32f), (3444, 0xeb3b9b74), (3445, 0xd2882319),
                  (3446, 0xdda76001)])))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3447, 0x9dfb8858), (3448, 0x3a5209a4), (3525, 0x368dead7), (3526, 0x6d226ef7),
                  (3527, 0x27ba0d10), (3528, 0xec113a7d), (3529, 0x11715ee4)])
            (.leaf [(3530, 0xf92c005d), (3531, 0xd75eaa6d), (3532, 0xba00ebaf), (3533, 0xb9383abd),
                  (3534, 0xbb32f13d), (3535, 0x75380a39), (3536, 0xab4f4f46), (3537, 0xfd0872e4)]))
          (.node
            (.leaf [(3538, 0xa6c9b8aa), (3539, 0xd1831b7e), (3540, 0xeb5deb2), (3541, 0x40020600),
                  (3542, 0x10), (3543, 0x7), (3544, 0x0)])
            (.leaf [(3545, 0x0), (3546, 0x0), (3547, 0x4002b000), (3548, 0x2), (3549, 0xffd593),
                  (3550, 0xf5d593), (3551, 0xb50533), (3552, 0x50813)])))
        (.node
          (.node
            (.leaf [(3553, 0x100e13), (3554, 0x100b13), (3555, 0x63), (3556, 0x0), (3557, 0x0),
                  (3558, 0x0), (3559, 0x0)])
            (.leaf [(3560, 0x0), (3561, 0x0), (3562, 0x0), (3563, 0x0), (3564, 0x0), (3565, 0x0),
                  (3566, 0x0), (3567, 0x0)]))
          (.node
            (.leaf [(3568, 0x0), (3569, 0x0), (3570, 0x0), (3571, 0x0), (3572, 0x0), (3573, 0x0),
                  (3574, 0x0)])
            (.leaf [(3575, 0x0), (3576, 0x0), (3577, 0x0), (3578, 0x0), (3579, 0x0), (3580, 0x0),
                  (3581, 0x611ff61c), (3582, 0x0)]))))
      (.node
        (.node
          (.node
            (.leaf [(3583, 0xeb3b9b74), (3584, 0xd2882319), (3585, 0xdda76001), (3586, 0x9dfb8858),
                  (3587, 0x3a5209a4), (3599, 0x60015718), (3600, 0x1)])
            (.leaf [(3601, 0x4), (3602, 0x0), (3603, 0x0), (3669, 0xc65d1379), (3670, 0xf7f4af67),
                  (3671, 0x3b952d3), (3672, 0xbf8e7828), (3673, 0x7886c792)]))
          (.node
            (.leaf [(3674, 0x77b33821), (3675, 0x19150b37), (3676, 0x8828314e), (3686, 0x60000808),
                  (3687, 0x40040000), (3688, 0x3f), (3689, 0x611ffef8)])
            (.leaf [(3690, 0x603db000), (3691, 0x611ffbf4), (3692, 0x611ffbd4), (3693, 0x60014128),
                  (3694, 0x60014e40), (3695, 0x2), (3696, 0x83e44a), (3697, 0x0)])))
        (.node
          (.node
            (.leaf [(3698, 0x60005c2a), (3705, 0x1), (3765, 0xc73b619a), (3766, 0xa9e956cf),
                  (3767, 0x1a65baf7), (3768, 0xf7eeaf82), (3769, 0x20f52ebe)])
            (.leaf [(3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1),
                  (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x1c)]))
          (.node
            (.leaf [(3819, 0x821a65ba), (3820, 0xf7eeaf), (3828, 0x60014dbc), (3829, 0x2),
                  (3830, 0x60020000), (3831, 0x60000000), (3832, 0x7c), (3873, 0x1)])
            (.leaf [(3874, 0x2), (3880, 0x60014e10), (3881, 0x3), (3882, 0x60060000),
                  (3883, 0x60000000), (3884, 0x7c), (4046, 0x2), (4047, 0x611ffbc0)]))))))
def valSlot1StartSnap : FState :=
  mkFSnapTree 0x60011232 0 valSlot1StartRegs valSlot1StartLo valSlot1StartHi

end -- @[expose] public section

private def vpValCallCache : FCache :=
  fCachePopTree p2AvoidAll
    (.leaf [(0x60005c22, 2)])
    (.leaf none)
private theorem vpValCallCache_valid : FCacheValid p2AvoidAll vpValCallCache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def vpPreFcCache : FCache :=
  fCachePopTree p2AvoidAll
    (.node
      (.leaf [(0x6000a44c, 16), (0x6000a48a, 5), (0x6000a4bc, 5), (0x6000a518, 9), (0x6000a552, 8),
            (0x6000a588, 14), (0x6000a5d4, 4), (0x6000a654, 9)])
      (.node
        (.leaf [(0x6000a68e, 13), (0x6000a6d0, 5), (0x6000a6fe, 8), (0x6000a834, 1)])
        (.leaf [(0x60013df4, 2), (0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2),
              (0x60013eee, 3)])))
    (.leaf none)
private theorem vpPreFcCache_valid : FCacheValid p2AvoidAll vpPreFcCache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def vpFcCache : FCache :=
  fCachePopTree valFcAvoid
    (.leaf [(0x6000a838, 5)])
    (.leaf none)
private theorem vpFcCache_valid : FCacheValid valFcAvoid vpFcCache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def vpPostFcCache : FCache :=
  fCachePopTree p2AvoidAll
    (.node
      (.node
        (.leaf [(0x6000a846, 1), (0x6000a868, 5), (0x6000a93a, 10), (0x6000a976, 16),
              (0x6000a9a8, 16), (0x6000a9da, 3), (0x6000aa0e, 9)])
        (.leaf [(0x6000aa48, 3), (0x6000aa6e, 16), (0x6000aa9e, 2), (0x6000aab4, 14),
              (0x6000aaec, 7), (0x6000ab0e, 2), (0x6000ab22, 11)]))
      (.node
        (.leaf [(0x6000ab4c, 7), (0x6000ab6e, 3), (0x6000ab96, 4), (0x6000abec, 9), (0x6000ac26, 5),
              (0x6000ac52, 4), (0x6000aca8, 9)])
        (.leaf [(0x6000ace2, 3), (0x6000ad4e, 9), (0x60013df4, 2), (0x60013e68, 8),
              (0x60013e98, 16), (0x60013ece, 2), (0x60013eee, 3)])))
    (.leaf none)
private theorem vpPostFcCache_valid : FCacheValid p2AvoidAll vpPostFcCache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def vpMagicRegs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x6000a566), (2, 0x611ff42c), (5, 0x64), (6, 0x60013df4), (7, 0xd1b71759),
            (8, 0x83), (9, 0x83e44a)])
      (.leaf [(10, 0x0), (11, 0x0), (12, 0x83), (13, 0x611ff5bc), (14, 0x611ff5bc), (15, 0x0),
            (16, 0x0)]))
    (.node
      (.leaf [(17, 0x160), (18, 0x611ffef4), (19, 0x2), (20, 0x60014dbc), (21, 0x60000000),
            (22, 0x7c), (23, 0x39c)])
      (.leaf [(24, 0x611ff9ec), (25, 0x3f), (26, 0x40040000), (27, 0x60020000), (28, 0x2710),
            (29, 0x2), (30, 0x98967f), (31, 0x611ff5bc)])))
private def vpMagicLo : FChunks (Nat × Nat) :=
  (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000), (6144, 0x40000),
        (6145, 0x0), (6148, 0x806e4b9f)])
private def vpMagicHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3338, 0x83e4), (3351, 0x3000006f), (3352, 0x368dead7), (3353, 0x6d226ef7),
                  (3354, 0x27ba0d10), (3355, 0xec113a7d), (3356, 0x11715ee4)])
            (.leaf [(3357, 0xf92c005d), (3358, 0xd75eaa6d), (3359, 0xba00ebaf), (3360, 0xb9383abd),
                  (3361, 0xbb32f13d), (3362, 0x75380a39), (3363, 0xab4f4f46)]))
          (.node
            (.leaf [(3364, 0xfd0872e4), (3365, 0xa6c9b8aa), (3366, 0xd1831b7e), (3367, 0xeb5deb2),
                  (3368, 0x0), (3369, 0x0), (3370, 0x0)])
            (.leaf [(3371, 0x0), (3372, 0x0), (3373, 0x0), (3374, 0x0), (3375, 0x0), (3376, 0x0),
                  (3377, 0x0), (3378, 0x0)])))
        (.node
          (.node
            (.leaf [(3379, 0x0), (3380, 0x0), (3381, 0x0), (3382, 0x0), (3383, 0x0), (3384, 0x100),
                  (3385, 0x79756d79)])
            (.leaf [(3386, 0x42616f33), (3387, 0x39c), (3388, 0x2), (3389, 0x1), (3390, 0x0),
                  (3391, 0x0), (3392, 0x0)]))
          (.node
            (.leaf [(3393, 0x0), (3394, 0x0), (3395, 0x0), (3396, 0x0), (3397, 0x0),
                  (3398, 0x985f7aa8), (3399, 0x51fbabda)])
            (.leaf [(3400, 0xe5c2c32f), (3401, 0xeb3b9b74), (3402, 0xd2882319), (3403, 0xdda76001),
                  (3404, 0x9dfb8858), (3405, 0x3a5209a4), (3406, 0x316f6162),
                  (3407, 0xc65d1379)]))))
      (.node
        (.node
          (.node
            (.leaf [(3408, 0xf7f4af67), (3409, 0x3b952d3), (3410, 0xbf8e7828), (3411, 0x7886c792),
                  (3412, 0x77b33821), (3413, 0x19150b37), (3414, 0x8828314e)])
            (.leaf [(3415, 0x326f6162), (3416, 0x29999780), (3417, 0x404ed0ed), (3418, 0xca524b12),
                  (3419, 0xb254aee9), (3420, 0x2af7df4b), (3421, 0x4c008a7b)]))
          (.node
            (.leaf [(3422, 0xd15b0641), (3423, 0xa7782040), (3424, 0x61746562), (3425, 0xe3ea9b1c),
                  (3426, 0x75c8ea2a), (3427, 0x9480c107), (3428, 0x1cff7e38)])
            (.leaf [(3429, 0x82426174), (3430, 0x5281fdaf), (3431, 0x2e3571d8), (3432, 0xbb583fdf),
                  (3433, 0x20766564), (3434, 0x0), (3435, 0x0), (3436, 0x0)])))
        (.node
          (.node
            (.leaf [(3437, 0x0), (3438, 0x0), (3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8),
                  (3442, 0xa), (3443, 0xe5c2c32f)])
            (.leaf [(3444, 0x8), (3445, 0xd2882301), (3446, 0x8), (3447, 0x9dfb8802), (3448, 0x4),
                  (3450, 0x8), (3452, 0x8)]))
          (.node
            (.leaf [(3454, 0x8), (3456, 0x8), (3458, 0x1), (3460, 0x2), (3461, 0xffffffff),
                  (3462, 0xff), (3463, 0x0)])
            (.leaf [(3464, 0x4), (3465, 0x3ffff), (3466, 0x3), (3467, 0x0), (3468, 0x2),
                  (3469, 0xffffffff), (3470, 0xff), (3471, 0x8)])))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3472, 0x4), (3473, 0x3ffff), (3474, 0x3), (3475, 0x2), (3476, 0x2),
                  (3477, 0xffffffff), (3478, 0xff)])
            (.leaf [(3479, 0x10), (3480, 0x4), (3481, 0x3ffff), (3482, 0x3), (3483, 0x4),
                  (3484, 0x2), (3485, 0xffffffff)]))
          (.node
            (.leaf [(3486, 0xff), (3487, 0x18), (3488, 0x4), (3489, 0x3ffff), (3490, 0x3),
                  (3491, 0x6), (3492, 0x3)])
            (.leaf [(3493, 0xffffffff), (3494, 0xff), (3495, 0x0), (3496, 0x4), (3497, 0x3ffff),
                  (3498, 0x3), (3499, 0x8), (3500, 0x3)])))
        (.node
          (.node
            (.leaf [(3501, 0xffffffff), (3502, 0xff), (3503, 0x8), (3504, 0x4), (3505, 0x3ffff),
                  (3506, 0x3), (3507, 0xa)])
            (.leaf [(3508, 0x3), (3509, 0xffffffff), (3510, 0xff), (3511, 0x10), (3512, 0x4),
                  (3513, 0x3ffff), (3514, 0x3)]))
          (.node
            (.leaf [(3515, 0xc), (3516, 0x3), (3517, 0xffffffff), (3518, 0xff), (3519, 0x18),
                  (3520, 0x4), (3521, 0x3ffff)])
            (.leaf [(3522, 0x3), (3523, 0xe), (3524, 0x2), (3525, 0xffffffff), (3526, 0xff),
                  (3527, 0x0), (3528, 0x4), (3529, 0x3ffff)]))))
      (.node
        (.node
          (.node
            (.leaf [(3530, 0x3), (3531, 0x0), (3532, 0x2), (3533, 0xffffffff), (3534, 0xff),
                  (3535, 0x8), (3536, 0x4)])
            (.leaf [(3537, 0x3ffff), (3538, 0x3), (3539, 0x2), (3540, 0x2), (3541, 0xffffffff),
                  (3542, 0xff), (3548, 0x2)]))
          (.node
            (.leaf [(3581, 0x611ff610), (3582, 0x0), (3686, 0x60000808), (3687, 0x40040000),
                  (3688, 0x3f), (3689, 0x611ffef8), (3690, 0x603db000)])
            (.leaf [(3691, 0x611ffbf4), (3692, 0x611ffbd4), (3693, 0x60014128), (3694, 0x60014e40),
                  (3695, 0x2), (3696, 0x83e44a), (3697, 0x0), (3698, 0x60005c2a)])))
        (.node
          (.node
            (.leaf [(3705, 0x1), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7),
                  (3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9)])
            (.leaf [(3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a),
                  (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x18), (3819, 0x83)]))
          (.node
            (.leaf [(3820, 0x0), (3828, 0x60014dbc), (3829, 0x2), (3830, 0x60020000),
                  (3831, 0x60000000), (3832, 0x7c), (3873, 0x1)])
            (.leaf [(3874, 0x2), (3880, 0x60014e10), (3881, 0x3), (3882, 0x60060000),
                  (3883, 0x60000000), (3884, 0x7c), (4046, 0x2), (4047, 0x611ffbc0)]))))))
private def vpMagicSnap : FState :=
  mkFSnapTree 0x6000a692 0 vpMagicRegs vpMagicLo vpMagicHi

private def vpVerRegs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x6000a566), (2, 0x611ff42c), (5, 0x64), (6, 0x60013df4), (7, 0xd1b71759),
            (8, 0x83), (9, 0x83e44a)])
      (.leaf [(10, 0x0), (11, 0x0), (12, 0x79756d79), (13, 0x611ff5bc), (14, 0x611ff5bc), (15, 0x0),
            (16, 0x0)]))
    (.node
      (.leaf [(17, 0x160), (18, 0x611ffef4), (19, 0x2), (20, 0x60014dbc), (21, 0x60000000),
            (22, 0x7c), (23, 0x39c)])
      (.leaf [(24, 0x611ff9ec), (25, 0x3f), (26, 0x40040000), (27, 0x60020000), (28, 0x2710),
            (29, 0x2), (30, 0x98967f), (31, 0x611ff5bc)])))
private def vpVerLo : FChunks (Nat × Nat) :=
  (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000), (6144, 0x40000),
        (6145, 0x0), (6148, 0x806e4b9f)])
private def vpVerHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3338, 0x83e4), (3351, 0x3000006f), (3352, 0x368dead7), (3353, 0x6d226ef7),
                  (3354, 0x27ba0d10), (3355, 0xec113a7d), (3356, 0x11715ee4)])
            (.leaf [(3357, 0xf92c005d), (3358, 0xd75eaa6d), (3359, 0xba00ebaf), (3360, 0xb9383abd),
                  (3361, 0xbb32f13d), (3362, 0x75380a39), (3363, 0xab4f4f46)]))
          (.node
            (.leaf [(3364, 0xfd0872e4), (3365, 0xa6c9b8aa), (3366, 0xd1831b7e), (3367, 0xeb5deb2),
                  (3368, 0x0), (3369, 0x0), (3370, 0x0)])
            (.leaf [(3371, 0x0), (3372, 0x0), (3373, 0x0), (3374, 0x0), (3375, 0x0), (3376, 0x0),
                  (3377, 0x0), (3378, 0x0)])))
        (.node
          (.node
            (.leaf [(3379, 0x0), (3380, 0x0), (3381, 0x0), (3382, 0x0), (3383, 0x0), (3384, 0x100),
                  (3385, 0x79756d79)])
            (.leaf [(3386, 0x42616f33), (3387, 0x39c), (3388, 0x2), (3389, 0x1), (3390, 0x0),
                  (3391, 0x0), (3392, 0x0)]))
          (.node
            (.leaf [(3393, 0x0), (3394, 0x0), (3395, 0x0), (3396, 0x0), (3397, 0x0),
                  (3398, 0x985f7aa8), (3399, 0x51fbabda)])
            (.leaf [(3400, 0xe5c2c32f), (3401, 0xeb3b9b74), (3402, 0xd2882319), (3403, 0xdda76001),
                  (3404, 0x9dfb8858), (3405, 0x3a5209a4), (3406, 0x316f6162),
                  (3407, 0xc65d1379)]))))
      (.node
        (.node
          (.node
            (.leaf [(3408, 0xf7f4af67), (3409, 0x3b952d3), (3410, 0xbf8e7828), (3411, 0x7886c792),
                  (3412, 0x77b33821), (3413, 0x19150b37), (3414, 0x8828314e)])
            (.leaf [(3415, 0x326f6162), (3416, 0x29999780), (3417, 0x404ed0ed), (3418, 0xca524b12),
                  (3419, 0xb254aee9), (3420, 0x2af7df4b), (3421, 0x4c008a7b)]))
          (.node
            (.leaf [(3422, 0xd15b0641), (3423, 0xa7782040), (3424, 0x61746562), (3425, 0xe3ea9b1c),
                  (3426, 0x75c8ea2a), (3427, 0x9480c107), (3428, 0x1cff7e38)])
            (.leaf [(3429, 0x82426174), (3430, 0x5281fdaf), (3431, 0x2e3571d8), (3432, 0xbb583fdf),
                  (3433, 0x20766564), (3434, 0x0), (3435, 0x0), (3436, 0x0)])))
        (.node
          (.node
            (.leaf [(3437, 0x0), (3438, 0x0), (3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8),
                  (3442, 0xa), (3443, 0xe5c2c32f)])
            (.leaf [(3444, 0x8), (3445, 0xd2882301), (3446, 0x8), (3447, 0x9dfb8802), (3448, 0x4),
                  (3450, 0x8), (3452, 0x8)]))
          (.node
            (.leaf [(3454, 0x8), (3456, 0x8), (3458, 0x1), (3460, 0x2), (3461, 0xffffffff),
                  (3462, 0xff), (3463, 0x0)])
            (.leaf [(3464, 0x4), (3465, 0x3ffff), (3466, 0x3), (3467, 0x0), (3468, 0x2),
                  (3469, 0xffffffff), (3470, 0xff), (3471, 0x8)])))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3472, 0x4), (3473, 0x3ffff), (3474, 0x3), (3475, 0x2), (3476, 0x2),
                  (3477, 0xffffffff), (3478, 0xff)])
            (.leaf [(3479, 0x10), (3480, 0x4), (3481, 0x3ffff), (3482, 0x3), (3483, 0x4),
                  (3484, 0x2), (3485, 0xffffffff)]))
          (.node
            (.leaf [(3486, 0xff), (3487, 0x18), (3488, 0x4), (3489, 0x3ffff), (3490, 0x3),
                  (3491, 0x6), (3492, 0x3)])
            (.leaf [(3493, 0xffffffff), (3494, 0xff), (3495, 0x0), (3496, 0x4), (3497, 0x3ffff),
                  (3498, 0x3), (3499, 0x8), (3500, 0x3)])))
        (.node
          (.node
            (.leaf [(3501, 0xffffffff), (3502, 0xff), (3503, 0x8), (3504, 0x4), (3505, 0x3ffff),
                  (3506, 0x3), (3507, 0xa)])
            (.leaf [(3508, 0x3), (3509, 0xffffffff), (3510, 0xff), (3511, 0x10), (3512, 0x4),
                  (3513, 0x3ffff), (3514, 0x3)]))
          (.node
            (.leaf [(3515, 0xc), (3516, 0x3), (3517, 0xffffffff), (3518, 0xff), (3519, 0x18),
                  (3520, 0x4), (3521, 0x3ffff)])
            (.leaf [(3522, 0x3), (3523, 0xe), (3524, 0x2), (3525, 0xffffffff), (3526, 0xff),
                  (3527, 0x0), (3528, 0x4), (3529, 0x3ffff)]))))
      (.node
        (.node
          (.node
            (.leaf [(3530, 0x3), (3531, 0x0), (3532, 0x2), (3533, 0xffffffff), (3534, 0xff),
                  (3535, 0x8), (3536, 0x4)])
            (.leaf [(3537, 0x3ffff), (3538, 0x3), (3539, 0x2), (3540, 0x2), (3541, 0xffffffff),
                  (3542, 0xff), (3548, 0x2)]))
          (.node
            (.leaf [(3581, 0x611ff610), (3582, 0x0), (3686, 0x60000808), (3687, 0x40040000),
                  (3688, 0x3f), (3689, 0x611ffef8), (3690, 0x603db000)])
            (.leaf [(3691, 0x611ffbf4), (3692, 0x611ffbd4), (3693, 0x60014128), (3694, 0x60014e40),
                  (3695, 0x2), (3696, 0x83e44a), (3697, 0x0), (3698, 0x60005c2a)])))
        (.node
          (.node
            (.leaf [(3705, 0x1), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7),
                  (3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9)])
            (.leaf [(3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a),
                  (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x18), (3819, 0x83)]))
          (.node
            (.leaf [(3820, 0x0), (3828, 0x60014dbc), (3829, 0x2), (3830, 0x60020000),
                  (3831, 0x60000000), (3832, 0x7c), (3873, 0x1)])
            (.leaf [(3874, 0x2), (3880, 0x60014e10), (3881, 0x3), (3882, 0x60060000),
                  (3883, 0x60000000), (3884, 0x7c), (4046, 0x2), (4047, 0x611ffbc0)]))))))
private def vpVerSnap : FState :=
  mkFSnapTree 0x6000a6d0 0 vpVerRegs vpVerLo vpVerHi

private def vpAfterFcRegs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x6000a566), (2, 0x611ff42c), (5, 0x60014dc0), (6, 0x60013df4), (7, 0xd1b71759),
            (8, 0x83), (9, 0x83e44a)])
      (.leaf [(10, 0x2), (11, 0x2), (12, 0x0), (13, 0x0), (14, 0x4), (15, 0x0), (16, 0x611ff4f0)]))
    (.node
      (.leaf [(17, 0x2), (18, 0x611ffef4), (19, 0x2), (20, 0x60014dbc), (21, 0x60000000),
            (22, 0x7c), (23, 0x39c)])
      (.leaf [(24, 0x611ff9ec), (25, 0x3f), (26, 0x40040000), (27, 0x60020000), (28, 0x2710),
            (29, 0x2), (30, 0x98967f), (31, 0x611ff5bc)])))
private def vpAfterFcLo : FChunks (Nat × Nat) :=
  (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000), (6144, 0x40000),
        (6145, 0x0), (6148, 0x806e4b9f)])
private def vpAfterFcHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3338, 0x83e4), (3351, 0x3000006f), (3352, 0x368dead7), (3353, 0x6d226ef7),
                  (3354, 0x27ba0d10), (3355, 0xec113a7d), (3356, 0x11715ee4)])
            (.leaf [(3357, 0xf92c005d), (3358, 0xd75eaa6d), (3359, 0xba00ebaf), (3360, 0xb9383abd),
                  (3361, 0xbb32f13d), (3362, 0x75380a39), (3363, 0xab4f4f46)]))
          (.node
            (.leaf [(3364, 0xfd0872e4), (3365, 0xa6c9b8aa), (3366, 0xd1831b7e), (3367, 0xeb5deb2),
                  (3368, 0x0), (3369, 0x0), (3370, 0x0)])
            (.leaf [(3371, 0x0), (3372, 0x0), (3373, 0x0), (3374, 0x0), (3375, 0x0), (3376, 0x0),
                  (3377, 0x0), (3378, 0x0)])))
        (.node
          (.node
            (.leaf [(3379, 0x0), (3380, 0x0), (3381, 0x0), (3382, 0x0), (3383, 0x0), (3384, 0x100),
                  (3385, 0x79756d79)])
            (.leaf [(3386, 0x42616f33), (3387, 0x39c), (3388, 0x2), (3389, 0x1), (3390, 0x0),
                  (3391, 0x0), (3392, 0x0)]))
          (.node
            (.leaf [(3393, 0x0), (3394, 0x0), (3395, 0x0), (3396, 0x0), (3397, 0x0),
                  (3398, 0x985f7aa8), (3399, 0x51fbabda)])
            (.leaf [(3400, 0xe5c2c32f), (3401, 0xeb3b9b74), (3402, 0xd2882319), (3403, 0xdda76001),
                  (3404, 0x9dfb8858), (3405, 0x3a5209a4), (3406, 0x316f6162),
                  (3407, 0xc65d1379)]))))
      (.node
        (.node
          (.node
            (.leaf [(3408, 0xf7f4af67), (3409, 0x3b952d3), (3410, 0xbf8e7828), (3411, 0x7886c792),
                  (3412, 0x77b33821), (3413, 0x19150b37), (3414, 0x8828314e)])
            (.leaf [(3415, 0x326f6162), (3416, 0x29999780), (3417, 0x404ed0ed), (3418, 0xca524b12),
                  (3419, 0xb254aee9), (3420, 0x2af7df4b), (3421, 0x4c008a7b)]))
          (.node
            (.leaf [(3422, 0xd15b0641), (3423, 0xa7782040), (3424, 0x61746562), (3425, 0xe3ea9b1c),
                  (3426, 0x75c8ea2a), (3427, 0x9480c107), (3428, 0x1cff7e38)])
            (.leaf [(3429, 0x82426174), (3430, 0x5281fdaf), (3431, 0x2e3571d8), (3432, 0xbb583fdf),
                  (3433, 0x20766564), (3434, 0x0), (3435, 0x0), (3436, 0x0)])))
        (.node
          (.node
            (.leaf [(3437, 0x0), (3438, 0x0), (3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8),
                  (3442, 0xa), (3443, 0xe5c2c32f)])
            (.leaf [(3444, 0x8), (3445, 0xd2882301), (3446, 0x8), (3447, 0x9dfb8802), (3448, 0x4),
                  (3450, 0x8), (3452, 0x8)]))
          (.node
            (.leaf [(3454, 0x8), (3456, 0x8), (3458, 0x1), (3460, 0x2), (3461, 0xffffffff),
                  (3462, 0xff), (3463, 0x0)])
            (.leaf [(3464, 0x4), (3465, 0x3ffff), (3466, 0x3), (3467, 0x0), (3468, 0x2),
                  (3469, 0xffffffff), (3470, 0xff), (3471, 0x8)])))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3472, 0x4), (3473, 0x3ffff), (3474, 0x3), (3475, 0x2), (3476, 0x2),
                  (3477, 0xffffffff), (3478, 0xff)])
            (.leaf [(3479, 0x10), (3480, 0x4), (3481, 0x3ffff), (3482, 0x3), (3483, 0x4),
                  (3484, 0x2), (3485, 0xffffffff)]))
          (.node
            (.leaf [(3486, 0xff), (3487, 0x18), (3488, 0x4), (3489, 0x3ffff), (3490, 0x3),
                  (3491, 0x6), (3492, 0x3)])
            (.leaf [(3493, 0xffffffff), (3494, 0xff), (3495, 0x0), (3496, 0x4), (3497, 0x3ffff),
                  (3498, 0x3), (3499, 0x8), (3500, 0x3)])))
        (.node
          (.node
            (.leaf [(3501, 0xffffffff), (3502, 0xff), (3503, 0x8), (3504, 0x4), (3505, 0x3ffff),
                  (3506, 0x3), (3507, 0xa)])
            (.leaf [(3508, 0x3), (3509, 0xffffffff), (3510, 0xff), (3511, 0x10), (3512, 0x4),
                  (3513, 0x3ffff), (3514, 0x3)]))
          (.node
            (.leaf [(3515, 0xc), (3516, 0x3), (3517, 0xffffffff), (3518, 0xff), (3519, 0x18),
                  (3520, 0x4), (3521, 0x3ffff)])
            (.leaf [(3522, 0x3), (3523, 0xe), (3524, 0x2), (3525, 0xffffffff), (3526, 0xff),
                  (3527, 0x0), (3528, 0x4), (3529, 0x3ffff)]))))
      (.node
        (.node
          (.node
            (.leaf [(3530, 0x3), (3531, 0x0), (3532, 0x2), (3533, 0xffffffff), (3534, 0xff),
                  (3535, 0x8), (3536, 0x4)])
            (.leaf [(3537, 0x3ffff), (3538, 0x3), (3539, 0x2), (3540, 0x2), (3541, 0xffffffff),
                  (3542, 0xff), (3548, 0x2)]))
          (.node
            (.leaf [(3581, 0x611ff610), (3582, 0x0), (3686, 0x60000808), (3687, 0x40040000),
                  (3688, 0x3f), (3689, 0x611ffef8), (3690, 0x603db000)])
            (.leaf [(3691, 0x611ffbf4), (3692, 0x611ffbd4), (3693, 0x60014128), (3694, 0x60014e40),
                  (3695, 0x2), (3696, 0x83e44a), (3697, 0x0), (3698, 0x60005c2a)])))
        (.node
          (.node
            (.leaf [(3705, 0x1), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7),
                  (3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9)])
            (.leaf [(3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a),
                  (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x18), (3819, 0x83)]))
          (.node
            (.leaf [(3820, 0x0), (3828, 0x60014dbc), (3829, 0x2), (3830, 0x60020000),
                  (3831, 0x60000000), (3832, 0x7c), (3873, 0x1)])
            (.leaf [(3874, 0x2), (3880, 0x60014e10), (3881, 0x3), (3882, 0x60060000),
                  (3883, 0x60000000), (3884, 0x7c), (4046, 0x2), (4047, 0x611ffbc0)]))))))
private def vpAfterFcSnap : FState :=
  mkFSnapTree 0x6000a846 0 vpAfterFcRegs vpAfterFcLo vpAfterFcHi

private def vpDec0Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x6000ad70), (2, 0x611ff42c), (5, 0x60014dc0), (6, 0x60013df4), (7, 0xd1b71759),
            (8, 0x0), (9, 0x56cfc7)])
      (.leaf [(10, 0x611ff83c), (11, 0x611ff954), (12, 0x0), (13, 0x611ff974), (14, 0x611ff974),
            (15, 0x3a5209a4), (16, 0x0)]))
    (.node
      (.leaf [(17, 0x20), (18, 0x611ffef4), (19, 0x611ffa74), (20, 0x3f), (21, 0x60000000),
            (22, 0x7c), (23, 0xe0)])
      (.leaf [(24, 0x611ff9ec), (25, 0x1), (26, 0x603da000), (27, 0x600000bc), (28, 0x2710),
            (29, 0x2), (30, 0x98967f), (31, 0x611ff974)])))
private def vpDec0Lo : FChunks (Nat × Nat) :=
  (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000), (6144, 0x40000),
        (6145, 0x0), (6148, 0x806e4b9f)])
private def vpDec0Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3338, 0x0), (3344, 0xff00), (3345, 0x600000bc), (3346, 0x60020084),
                  (3347, 0x3b9f7c), (3348, 0x39c), (3349, 0x40020600)])
            (.leaf [(3350, 0x60020000), (3351, 0x3000006f), (3352, 0x368dead7), (3353, 0x6d226ef7),
                  (3354, 0x27ba0d10), (3355, 0xec113a7d), (3356, 0x11715ee4), (3357, 0xf92c005d)]))
          (.node
            (.leaf [(3358, 0xd75eaa6d), (3359, 0xba00ebaf), (3360, 0xb9383abd), (3361, 0xbb32f13d),
                  (3362, 0x75380a39), (3363, 0xab4f4f46), (3364, 0xfd0872e4), (3365, 0xa6c9b8aa)])
            (.leaf [(3366, 0xd1831b7e), (3367, 0xeb5deb2), (3368, 0x0), (3369, 0x0), (3370, 0x0),
                  (3371, 0x0), (3372, 0x0), (3373, 0x0)])))
        (.node
          (.node
            (.leaf [(3374, 0x0), (3375, 0x0), (3376, 0x0), (3377, 0x0), (3378, 0x0), (3379, 0x0),
                  (3380, 0x0)])
            (.leaf [(3381, 0x0), (3382, 0x0), (3383, 0x0), (3384, 0x100), (3385, 0x79756d79),
                  (3386, 0x42616f33), (3387, 0x39c), (3388, 0x2)]))
          (.node
            (.leaf [(3389, 0x1), (3390, 0x0), (3391, 0x0), (3392, 0x0), (3393, 0x0), (3394, 0x0),
                  (3395, 0x0), (3396, 0x0)])
            (.leaf [(3397, 0x0), (3398, 0x985f7aa8), (3399, 0x51fbabda), (3400, 0xe5c2c32f),
                  (3401, 0xeb3b9b74), (3402, 0xd2882319), (3403, 0xdda76001),
                  (3404, 0x9dfb8858)]))))
      (.node
        (.node
          (.node
            (.leaf [(3405, 0x3a5209a4), (3406, 0x316f6162), (3407, 0xc65d1379), (3408, 0xf7f4af67),
                  (3409, 0x3b952d3), (3410, 0xbf8e7828), (3411, 0x7886c792)])
            (.leaf [(3412, 0x77b33821), (3413, 0x19150b37), (3414, 0x8828314e), (3415, 0x326f6162),
                  (3416, 0x29999780), (3417, 0x404ed0ed), (3418, 0xca524b12), (3419, 0xb254aee9)]))
          (.node
            (.leaf [(3420, 0x2af7df4b), (3421, 0x4c008a7b), (3422, 0xd15b0641), (3423, 0xa7782040),
                  (3424, 0x61746562), (3425, 0xe3ea9b1c), (3426, 0x75c8ea2a), (3427, 0x9480c107)])
            (.leaf [(3428, 0x1cff7e38), (3429, 0x82426174), (3430, 0x5281fdaf), (3431, 0x2e3571d8),
                  (3432, 0xbb583fdf), (3433, 0x20766564), (3434, 0x0), (3435, 0x0)])))
        (.node
          (.node
            (.leaf [(3436, 0x0), (3437, 0x0), (3438, 0x0), (3439, 0x0), (3440, 0x0),
                  (3441, 0x985f7aa8), (3442, 0xa)])
            (.leaf [(3443, 0xe5c2c32f), (3444, 0x8), (3445, 0xd2882301), (3446, 0x8),
                  (3447, 0x9dfb8802), (3448, 0x4), (3450, 0x8), (3452, 0x8)]))
          (.node
            (.leaf [(3454, 0x8), (3456, 0x8), (3458, 0x1), (3460, 0x2), (3461, 0xffffffff),
                  (3462, 0xff), (3463, 0x0), (3464, 0x4)])
            (.leaf [(3465, 0x3ffff), (3466, 0x3), (3467, 0x0), (3468, 0x2), (3469, 0xffffffff),
                  (3470, 0xff), (3471, 0x8), (3472, 0x4)])))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3473, 0x3ffff), (3474, 0x3), (3475, 0x2), (3476, 0x2), (3477, 0xffffffff),
                  (3478, 0xff), (3479, 0x10)])
            (.leaf [(3480, 0x4), (3481, 0x3ffff), (3482, 0x3), (3483, 0x4), (3484, 0x2),
                  (3485, 0xffffffff), (3486, 0xff), (3487, 0x18)]))
          (.node
            (.leaf [(3488, 0x4), (3489, 0x3ffff), (3490, 0x3), (3491, 0x6), (3492, 0x3),
                  (3493, 0xffffffff), (3494, 0xff), (3495, 0x0)])
            (.leaf [(3496, 0x4), (3497, 0x3ffff), (3498, 0x3), (3499, 0x8), (3500, 0x3),
                  (3501, 0xffffffff), (3502, 0xff), (3503, 0x8)])))
        (.node
          (.node
            (.leaf [(3504, 0x4), (3505, 0x3ffff), (3506, 0x3), (3507, 0xa), (3508, 0x3),
                  (3509, 0xffffffff), (3510, 0xff)])
            (.leaf [(3511, 0x10), (3512, 0x4), (3513, 0x3ffff), (3514, 0x3), (3515, 0xc),
                  (3516, 0x3), (3517, 0xffffffff), (3518, 0xff)]))
          (.node
            (.leaf [(3519, 0x18), (3520, 0x4), (3521, 0x3ffff), (3522, 0x3), (3523, 0xe),
                  (3524, 0x2), (3525, 0xffffffff), (3526, 0xff)])
            (.leaf [(3527, 0x0), (3528, 0x4), (3529, 0x3ffff), (3530, 0x3), (3531, 0x0),
                  (3532, 0x2), (3533, 0xffffffff), (3534, 0xff)]))))
      (.node
        (.node
          (.node
            (.leaf [(3535, 0x8), (3536, 0x4), (3537, 0x3ffff), (3538, 0x3), (3539, 0x2),
                  (3540, 0x2), (3541, 0xffffffff)])
            (.leaf [(3542, 0xff), (3548, 0x2), (3581, 0x611ff610), (3582, 0x0), (3669, 0x985f7aa8),
                  (3670, 0x51fbabda), (3671, 0xe5c2c32f), (3672, 0xeb3b9b74)]))
          (.node
            (.leaf [(3673, 0xd2882319), (3674, 0xdda76001), (3675, 0x9dfb8858), (3676, 0x3a5209a4),
                  (3686, 0x60000808), (3687, 0x40040000), (3688, 0x3f), (3689, 0x611ffef8)])
            (.leaf [(3690, 0x603db000), (3691, 0x611ffbf4), (3692, 0x611ffbd4), (3693, 0x60014128),
                  (3694, 0x60014e40), (3695, 0x2), (3696, 0x83e44a), (3697, 0x0)])))
        (.node
          (.node
            (.leaf [(3698, 0x60005c2a), (3705, 0x1), (3765, 0xc73b619a), (3766, 0xa9e956cf),
                  (3767, 0x1a65baf7), (3768, 0xf7eeaf82), (3769, 0x20f52ebe)])
            (.leaf [(3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1),
                  (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x1a)]))
          (.node
            (.leaf [(3819, 0xe956cfc7), (3820, 0xa9), (3828, 0x60014dbc), (3829, 0x2),
                  (3830, 0x60020000), (3831, 0x60000000), (3832, 0x7c), (3873, 0x1)])
            (.leaf [(3874, 0x2), (3880, 0x60014e10), (3881, 0x3), (3882, 0x60060000),
                  (3883, 0x60000000), (3884, 0x7c), (4046, 0x2), (4047, 0x611ffbc0)]))))))
private def vpDec0Snap : FState :=
  mkFSnapTree 0x60011232 0 vpDec0Regs vpDec0Lo vpDec0Hi

private def vpR0 (x : BitVec 32) : Option (FState × List (BitVec 32 × BitVec 32)) :=
  fRunProt vpValCallCache x (p2FMmio none) 0x6100_0000 0x6120_0000 false 3 2 sc1Erase2EndZeroSnap []
private def vpR1 (x : BitVec 32) : Option FState :=
  (vpR0 x).bind fun p => fRun vpPreFcCache x (p2FMmio none) 12 1437 p.1
private def vpR2 (x : BitVec 32) : Option FState :=
  fRun vpPreFcCache x (p2FMmio none) 5 10 vpMagicSnap
private def vpR3 (x : BitVec 32) : Option FState :=
  (vpR2 x).bind fun s => fRun vpPreFcCache x (p2FMmio none) 2 1 s
private def vpR4 (x : BitVec 32) : Option FState :=
  fRun vpPreFcCache x (p2FMmio none) 3 3 vpVerSnap
private def vpR5 (x : BitVec 32) : Option FState :=
  (vpR4 x).bind fun s => fRun vpPreFcCache x (p2FMmio none) 5 11 s
private def vpR6 (x : BitVec 32) : Option FState :=
  (vpR5 x).bind fun s => fRun vpFcCache x (p2FMmio none) 4 5 s
private def vpR7 (x : BitVec 32) : Option FState :=
  fRun vpPostFcCache x (p2FMmio none) 12 1634 vpAfterFcSnap

private theorem vpC0 (x : BitVec 32) : ((vpR0 x).map fun p => p.1.pc == 0x6000_a44c) = some true :=
  rfl
private theorem vpC1
  (x : BitVec 32)
  : ((vpR1 x).map fun s => fSnapCheckTree 0x6000_a692 1439 vpMagicRegs vpMagicLo vpMagicHi s) =
  some true := rfl
private theorem vpC2 (x : BitVec 32) : ((vpR2 x).map fun s => s.pc == 0x6000_a6ae) = some true :=
  rfl
private theorem vpC3
  (x : BitVec 32)
  : ((vpR3 x).map fun s => fSnapCheckTree 0x6000_a6d0 11 vpVerRegs vpVerLo vpVerHi s) = some true :=
  rfl
private theorem vpC4 (x : BitVec 32) : ((vpR4 x).map fun s => s.pc == 0x6000_a6da) = some true :=
  rfl
private theorem vpC5 (x : BitVec 32) : ((vpR5 x).map fun s => (s.pc == 0x6000_a838) &&
  (s.regs.get 5 == 0x6001_4dbc) && (s.regs.get 11 == 2) && (s.regs.get 14 == 8)) = some true := rfl
private theorem vpC6
  (x : BitVec 32)
  : ((vpR6 x).map fun s => fSnapCheckTree 0x6000_a846 19 vpAfterFcRegs vpAfterFcLo vpAfterFcHi s) =
  some true := rfl
private theorem vpC7
  (x : BitVec 32)
  : ((vpR7 x).map fun s => fSnapCheckTree 0x6001_1232 1634 vpDec0Regs vpDec0Lo vpDec0Hi s) =
  some true := rfl

private theorem vpMagicSig_chk :
    ((List.range 64).all fun i => fSramByte? 6 0x611f_c000 vpMagicSnap.sramHi (0x611f_f460 + i) ==
      some (UInt8.ofBitVec (vexStage1SigHeader.signature.extractLsb' (8 * i) 8))) = true := by
        decide
private theorem vpVerSig_chk :
    ((List.range 64).all fun i => fSramByte? 6 0x611f_c000 vpVerSnap.sramHi (0x611f_f460 + i) ==
      some (UInt8.ofBitVec (vexStage1SigHeader.signature.extractLsb' (8 * i) 8))) = true := by
        decide

private theorem vp_sound (env0 : MmioEnv 32) {x : BitVec 32} {stRust : MmioState 32}
    (hNd0 : EnvNonDigestEq env0 fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x stRust.mach.data.dmem)
    (hM0 : FStateMatches stRust.tick sc1Erase2EndZeroSnap stRust) :
    ∃ stValCall stSigMagic stAfterMagic stVer stAfterVer stFc stAfterFc stDec0,
      Boot0StepsAvoids env0 ValSafePc 2 stRust stValCall ∧
      Boot0StepsAvoids env0 ValSafePc 1437 stValCall stSigMagic ∧
      Boot0StepsAvoids env0 ValSafePc 10 stSigMagic stAfterMagic ∧
      Boot0StepsAvoids env0 ValSafePc 1 stAfterMagic stVer ∧
      Boot0StepsAvoids env0 ValSafePc 3 stVer stAfterVer ∧
      Boot0StepsAvoids env0 ValSafePc 11 stAfterVer stFc ∧
      Boot0StepsAvoids env0 ValSafePc 5 stFc stAfterFc ∧
      Boot0StepsAvoids env0 ValSafePc 1634 stAfterFc stDec0 ∧
      stValCall.mach.pc = pc64 PC_VALIDATE_IMAGE ∧
      stValCall.mach.data.dmem = stRust.mach.data.dmem ∧
      stSigMagic.mach.pc = pc64 0x6000_a692#32 ∧
      stSigMagic.mach.data.regs.get .sp = 0x611f_f42c#32 ∧
      MemHasSigHeader stSigMagic.mach.data.dmem (0x611f_f42c#32 + 48#32) vexStage1SigHeader ∧
      pc32 stAfterMagic = 0x6000_a6ae#32 ∧
      stVer.mach.pc = pc64 0x6000_a6d0#32 ∧
      stVer.mach.data.regs.get .sp = 0x611f_f42c#32 ∧
      MemHasSigHeader stVer.mach.data.dmem (0x611f_f42c#32 + 48#32) vexStage1SigHeader ∧
      pc32 stAfterVer = 0x6000_a6da#32 ∧
      stFc.mach.pc = pc64 0x6000_a838#32 ∧
      stFc.mach.data.regs.get .t0 = secCfgBoot0ToBoot1.fcPtr ∧
      stFc.mach.data.regs.get .a1 = vexStage1SigHeader.functionCode ∧
      stFc.mach.data.regs.get .a4 = BitVec.ofNat 32 (4 * secCfgBoot0ToBoot1.fcLen.toNat) ∧
      FiveCoreRealMemInv x stFc.mach.data.dmem ∧
      (∀ m < 5, ∀ sm, Boot0Steps env0 m stFc sm → pc32 sm ≠ 0x6000_a898#32) ∧
      pc32 stAfterFc = 0x6000_a846#32 ∧
      FiveCoreRealMemInv x stDec0.mach.data.dmem ∧
      NonSramEq stRust.mach.data.dmem stDec0.mach.data.dmem ∧
      Boot0NoBioMmio stRust stDec0 ∧
      FStateMatches stDec0.tick vpDec0Snap stDec0 := by
  have hC0 := vpC0 x; have hC1 := vpC1 x; have hC2 := vpC2 x; have hC3 := vpC3 x
  have hC4 := vpC4 x; have hC5 := vpC5 x; have hC6 := vpC6 x; have hC7 := vpC7 x
  cases hr0 : vpR0 x with
  | none => rw [hr0] at hC0; cases hC0
  | some p0 =>
    rw [hr0] at hC0; simp only [Option.map_some, Option.some.injEq, beq_iff_eq] at hC0
    cases hr1 : fRun vpPreFcCache x (p2FMmio none) 12 1437 p0.1 with
    | none => unfold vpR1 at hC1; rw [hr0, Option.bind_some, hr1] at hC1; cases hC1
    | some s1 =>
      unfold vpR1 at hC1; rw [hr0, Option.bind_some, hr1] at hC1; simp only [Option.map_some,
        Option.some.injEq] at hC1
      cases hr2 : vpR2 x with
      | none => rw [hr2] at hC2; cases hC2
      | some s2 =>
        rw [hr2] at hC2; simp only [Option.map_some, Option.some.injEq, beq_iff_eq] at hC2
        cases hr3 : fRun vpPreFcCache x (p2FMmio none) 2 1 s2 with
        | none => unfold vpR3 at hC3; rw [hr2, Option.bind_some, hr3] at hC3; cases hC3
        | some s3 =>
          unfold vpR3 at hC3; rw [hr2, Option.bind_some, hr3] at hC3; simp only [Option.map_some,
            Option.some.injEq] at hC3
          cases hr4 : vpR4 x with
          | none => rw [hr4] at hC4; cases hC4
          | some s4 =>
            rw [hr4] at hC4; simp only [Option.map_some, Option.some.injEq, beq_iff_eq] at hC4
            cases hr5 : fRun vpPreFcCache x (p2FMmio none) 5 11 s4 with
            | none => unfold vpR5 at hC5; rw [hr4, Option.bind_some, hr5] at hC5; cases hC5
            | some s5 =>
              unfold vpR5 at hC5; rw [hr4, Option.bind_some,
                hr5] at hC5; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
                beq_iff_eq] at hC5
              cases hr6 : fRun vpFcCache x (p2FMmio none) 4 5 s5 with
              | none =>
                  unfold vpR6 vpR5 at hC6; rw [hr4, Option.bind_some, hr5, Option.bind_some,
                  hr6] at hC6; cases hC6
              | some s6 =>
                unfold vpR6 vpR5 at hC6; rw [hr4, Option.bind_some, hr5, Option.bind_some,
                  hr6] at hC6; simp only [Option.map_some, Option.some.injEq] at hC6
                cases hr7 : vpR7 x with
                | none => rw [hr7] at hC7; cases hC7
                | some s7 =>
                  rw [hr7] at hC7; simp only [Option.map_some, Option.some.injEq] at hC7
                  have hEnv0 := p2FMmio_none_agrees env0 stRust.tick hNd0
                  obtain ⟨st0, _, _, hB0, hInv0, hNs0, hNb0, _, hM0', hPr0, _, _, _⟩ :=
                    fRunProt_sound env0 3 2 vpValCallCache_valid hEnv0 hInv hM0 hr0
                  obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
                    fRun_sound env0 12 1437 vpPreFcCache_valid hEnv0 hInv0 hM0' hr1
                  have hMMag0 := fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC1
                  have hMMag : FStateMatches st1.tick vpMagicSnap st1 :=
                    ⟨hMMag0.1, hMMag0.2.1, (Nat.add_zero _).symm, hMMag0.2.2.2.1, hMMag0.2.2.2.2.1,
                    hMMag0.2.2.2.2.2⟩
                  have hEnv1 := p2FMmio_none_agrees env0 st1.tick hNd0
                  obtain ⟨st2, hB2, hInv2, hNs2, hNb2, _, hM2⟩ :=
                    fRun_sound env0 5 10 vpPreFcCache_valid hEnv1 hInv1 hMMag hr2
                  obtain ⟨st3, hB3, hInv3, hNs3, hNb3, _, hM3⟩ :=
                    fRun_sound env0 2 1 vpPreFcCache_valid hEnv1 hInv2 hM2 hr3
                  have hMVer0 := fSnapCheckTree_sound (by decide) (by decide) (by decide) hM3 hC3
                  have hMVer : FStateMatches st3.tick vpVerSnap st3 :=
                    ⟨hMVer0.1, hMVer0.2.1, (Nat.add_zero _).symm, hMVer0.2.2.2.1, hMVer0.2.2.2.2.1,
                    hMVer0.2.2.2.2.2⟩
                  have hEnv3 := p2FMmio_none_agrees env0 st3.tick hNd0
                  obtain ⟨st4, hB4, hInv4, hNs4, hNb4, _, hM4⟩ :=
                    fRun_sound env0 3 3 vpPreFcCache_valid hEnv3 hInv3 hMVer hr4
                  obtain ⟨st5, hB5, hInv5, hNs5, hNb5, _, hM5⟩ :=
                    fRun_sound env0 5 11 vpPreFcCache_valid hEnv3 hInv4 hM4 hr5
                  obtain ⟨st6, hB6, hInv6, hNs6, hNb6, _, hM6⟩ :=
                    fRun_sound env0 4 5 vpFcCache_valid hEnv3 hInv5 hM5 hr6
                  have hMAfc0 := fSnapCheckTree_sound (by decide) (by decide) (by decide) hM6 hC6
                  have hMAfc : FStateMatches st6.tick vpAfterFcSnap st6 :=
                    ⟨hMAfc0.1, hMAfc0.2.1, (Nat.add_zero _).symm, hMAfc0.2.2.2.1, hMAfc0.2.2.2.2.1,
                    hMAfc0.2.2.2.2.2⟩
                  obtain ⟨st7, hB7, hInv7, hNs7, hNb7, _, hM7⟩ :=
                    fRun_sound env0 12 1634 vpPostFcCache_valid
                    (p2FMmio_none_agrees env0 st6.tick hNd0) hInv6 hMAfc hr7
                  have hMDec00 := fSnapCheckTree_sound (by decide) (by decide) (by decide) hM7 hC7
                  have hMDec0 : FStateMatches st7.tick vpDec0Snap st7 :=
                    ⟨hMDec00.1, hMDec00.2.1, (Nat.add_zero _).symm, hMDec00.2.2.2.1,
                    hMDec00.2.2.2.2.1, hMDec00.2.2.2.2.2⟩
                  have hB6Safe : Boot0StepsAvoids env0 ValSafePc 5 st5 st6 :=
                    ⟨hB6.1, fun j hj sj hSj => by
                      have hAv := hB6.2 j hj sj hSj; unfold valFcAvoid at hAv
                      simp only [Bool.and_eq_true] at hAv; exact valSafePc_of_p2AvoidAll hAv.1⟩
                  have hFcFirst : ∀ m < 5, ∀ sm,
                    Boot0Steps env0 m st5 sm → pc32 sm ≠ 0x6000_a898#32 := by
                    intro m hm sm hSm; have hAv := hB6.2 m hm sm hSm; unfold valFcAvoid at hAv
                    simp only [Bool.and_eq_true, bne_iff_ne] at hAv; exact hAv.2
                  have hNb :=
                    boot0NoBioMmio_trans_steps hB0.1
                    (boot0Steps_trans hB1.1
                    (boot0Steps_trans hB2.1
                    (boot0Steps_trans hB3.1
                    (boot0Steps_trans hB4.1
                    (boot0Steps_trans hB5.1 (boot0Steps_trans hB6.1 hB7.1)))))) hNb0
                    (boot0NoBioMmio_trans_steps hB1.1
                      (boot0Steps_trans hB2.1
                      (boot0Steps_trans hB3.1
                      (boot0Steps_trans hB4.1
                      (boot0Steps_trans hB5.1 (boot0Steps_trans hB6.1 hB7.1))))) hNb1
                      (boot0NoBioMmio_trans_steps hB2.1
                        (boot0Steps_trans hB3.1
                        (boot0Steps_trans hB4.1
                        (boot0Steps_trans hB5.1 (boot0Steps_trans hB6.1 hB7.1)))) hNb2
                        (boot0NoBioMmio_trans_steps hB3.1
                          (boot0Steps_trans hB4.1
                          (boot0Steps_trans hB5.1 (boot0Steps_trans hB6.1 hB7.1))) hNb3
                          (boot0NoBioMmio_trans_steps hB4.1
                            (boot0Steps_trans hB5.1 (boot0Steps_trans hB6.1 hB7.1)) hNb4
                            (boot0NoBioMmio_trans_steps hB5.1 (boot0Steps_trans hB6.1 hB7.1) hNb5
                              (boot0NoBioMmio_trans_steps hB6.1 hB7.1 hNb6 hNb7))))))
                  refine ⟨st0, st1, st2, st3, st4, st5, st6, st7,
                    valSafePc_of_boot0StepsAvoids_p2 hB0, valSafePc_of_boot0StepsAvoids_p2 hB1,
                    valSafePc_of_boot0StepsAvoids_p2 hB2, valSafePc_of_boot0StepsAvoids_p2 hB3,
                    valSafePc_of_boot0StepsAvoids_p2 hB4, valSafePc_of_boot0StepsAvoids_p2 hB5,
                    hB6Safe, valSafePc_of_boot0StepsAvoids_p2 hB7,
                    by rw [hM0'.2.1, hC0]; rfl, val_dmem_eq_of_sram_pres hNs0 hPr0,
                    by rw [hMMag.2.1]; rfl, hMMag.2.2.2.1 .sp (by decide),
                    val_memHasSigHeader_of_fState hMMag vpMagicSig_chk (by decide),
                    by unfold pc32; rw [hM2.2.1, hC2, pc32_pc64],
                    by rw [hMVer.2.1]; rfl, hMVer.2.2.2.1 .sp (by decide),
                    val_memHasSigHeader_of_fState hMVer vpVerSig_chk (by decide),
                    by unfold pc32; rw [hM4.2.1, hC4, pc32_pc64],
                    by rw [hM5.2.1, hC5.1.1.1],
                    by
                      have h := hM5.2.2.2.1 .t0
                        (by change s5.regs.get 5 < FUnk; rw [hC5.1.1.2]; decide)
                      change _ = BitVec.ofNat 32 (s5.regs.get 5) at h
                      rw [hC5.1.1.2] at h; exact h.trans (by decide),
                    by
                      have h := hM5.2.2.2.1 .a1
                        (by change s5.regs.get 11 < FUnk; rw [hC5.1.2]; decide)
                      change _ = BitVec.ofNat 32 (s5.regs.get 11) at h
                      rw [hC5.1.2] at h; exact h.trans (by decide),
                    by
                      have h := hM5.2.2.2.1 .a4
                        (by change s5.regs.get 14 < FUnk; rw [hC5.2]; decide)
                      change _ = BitVec.ofNat 32 (s5.regs.get 14) at h
                      rw [hC5.2] at h; exact h.trans (by decide),
                    hInv5, hFcFirst, by unfold pc32; rw [hMAfc.2.1, pc32_pc64]; decide,
                    hInv7,
                      nonSramEq_trans hNs0
                      (nonSramEq_trans hNs1
                      (nonSramEq_trans hNs2
                      (nonSramEq_trans hNs3
                      (nonSramEq_trans hNs4 (nonSramEq_trans hNs5 (nonSramEq_trans hNs6 hNs7)))))),
                    hNb, hMDec0⟩

private def s0AvRegs : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x611ff42c), (8, 0x0), (9, 0x56cfc7), (18, 0x611ffef4), (19, 0x611ffa74),
          (20, 0x3f)])
    (.leaf [(21, 0x60000000), (22, 0x7c), (23, 0xe0), (24, 0x611ff9ec), (25, 0x1), (26, 0x603da000),
          (27, 0x600000bc)]))
private def s0AvLo : FChunks (Nat × Nat) :=
  (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000), (6144, 0x40000),
        (6145, 0x0), (6148, 0x806e4b9f)])
private def s0AvHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3344, 0xff00), (3345, 0x600000bc), (3346, 0x60020084), (3347, 0x3b9f7c),
                  (3348, 0x39c), (3349, 0x40020600), (3350, 0x60020000)])
            (.leaf [(3351, 0x3000006f), (3352, 0x368dead7), (3353, 0x6d226ef7), (3354, 0x27ba0d10),
                  (3355, 0xec113a7d), (3356, 0x11715ee4), (3357, 0xf92c005d), (3358, 0xd75eaa6d)]))
          (.node
            (.leaf [(3359, 0xba00ebaf), (3360, 0xb9383abd), (3361, 0xbb32f13d), (3362, 0x75380a39),
                  (3363, 0xab4f4f46), (3364, 0xfd0872e4), (3365, 0xa6c9b8aa)])
            (.leaf [(3366, 0xd1831b7e), (3367, 0xeb5deb2), (3368, 0x0), (3369, 0x0), (3370, 0x0),
                  (3371, 0x0), (3372, 0x0), (3373, 0x0)])))
        (.node
          (.node
            (.leaf [(3374, 0x0), (3375, 0x0), (3376, 0x0), (3377, 0x0), (3378, 0x0), (3379, 0x0),
                  (3380, 0x0)])
            (.leaf [(3381, 0x0), (3382, 0x0), (3383, 0x0), (3384, 0x100), (3385, 0x79756d79),
                  (3386, 0x42616f33), (3387, 0x39c), (3388, 0x2)]))
          (.node
            (.leaf [(3389, 0x1), (3390, 0x0), (3391, 0x0), (3392, 0x0), (3393, 0x0), (3394, 0x0),
                  (3395, 0x0), (3396, 0x0)])
            (.leaf [(3397, 0x0), (3398, 0x985f7aa8), (3399, 0x51fbabda), (3400, 0xe5c2c32f),
                  (3401, 0xeb3b9b74), (3402, 0xd2882319), (3403, 0xdda76001),
                  (3404, 0x9dfb8858)]))))
      (.node
        (.node
          (.node
            (.leaf [(3405, 0x3a5209a4), (3406, 0x316f6162), (3407, 0xc65d1379), (3408, 0xf7f4af67),
                  (3409, 0x3b952d3), (3410, 0xbf8e7828), (3411, 0x7886c792)])
            (.leaf [(3412, 0x77b33821), (3413, 0x19150b37), (3414, 0x8828314e), (3415, 0x326f6162),
                  (3416, 0x29999780), (3417, 0x404ed0ed), (3418, 0xca524b12), (3419, 0xb254aee9)]))
          (.node
            (.leaf [(3420, 0x2af7df4b), (3421, 0x4c008a7b), (3422, 0xd15b0641), (3423, 0xa7782040),
                  (3424, 0x61746562), (3425, 0xe3ea9b1c), (3426, 0x75c8ea2a), (3427, 0x9480c107)])
            (.leaf [(3428, 0x1cff7e38), (3429, 0x82426174), (3430, 0x5281fdaf), (3431, 0x2e3571d8),
                  (3432, 0xbb583fdf), (3433, 0x20766564), (3434, 0x0), (3435, 0x0)])))
        (.node
          (.node
            (.leaf [(3436, 0x0), (3437, 0x0), (3438, 0x0), (3439, 0x0), (3440, 0x0),
                  (3441, 0x985f7aa8), (3442, 0xa)])
            (.leaf [(3443, 0xe5c2c32f), (3444, 0x8), (3445, 0xd2882301), (3446, 0x8),
                  (3447, 0x9dfb8802), (3448, 0x4), (3450, 0x8), (3452, 0x8)]))
          (.node
            (.leaf [(3454, 0x8), (3456, 0x8), (3458, 0x1), (3460, 0x2), (3461, 0xffffffff),
                  (3462, 0xff), (3463, 0x0), (3464, 0x4)])
            (.leaf [(3465, 0x3ffff), (3466, 0x3), (3467, 0x0), (3468, 0x2), (3469, 0xffffffff),
                  (3470, 0xff), (3471, 0x8), (3472, 0x4)])))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3473, 0x3ffff), (3474, 0x3), (3475, 0x2), (3476, 0x2), (3477, 0xffffffff),
                  (3478, 0xff), (3479, 0x10)])
            (.leaf [(3480, 0x4), (3481, 0x3ffff), (3482, 0x3), (3483, 0x4), (3484, 0x2),
                  (3485, 0xffffffff), (3486, 0xff), (3487, 0x18)]))
          (.node
            (.leaf [(3488, 0x4), (3489, 0x3ffff), (3490, 0x3), (3491, 0x6), (3492, 0x3),
                  (3493, 0xffffffff), (3494, 0xff), (3495, 0x0)])
            (.leaf [(3496, 0x4), (3497, 0x3ffff), (3498, 0x3), (3499, 0x8), (3500, 0x3),
                  (3501, 0xffffffff), (3502, 0xff), (3503, 0x8)])))
        (.node
          (.node
            (.leaf [(3504, 0x4), (3505, 0x3ffff), (3506, 0x3), (3507, 0xa), (3508, 0x3),
                  (3509, 0xffffffff), (3510, 0xff)])
            (.leaf [(3511, 0x10), (3512, 0x4), (3513, 0x3ffff), (3514, 0x3), (3515, 0xc),
                  (3516, 0x3), (3517, 0xffffffff), (3518, 0xff)]))
          (.node
            (.leaf [(3519, 0x18), (3520, 0x4), (3521, 0x3ffff), (3522, 0x3), (3523, 0xe),
                  (3524, 0x2), (3525, 0xffffffff), (3526, 0xff)])
            (.leaf [(3527, 0x0), (3528, 0x4), (3529, 0x3ffff), (3530, 0x3), (3531, 0x0),
                  (3532, 0x2), (3533, 0xffffffff), (3534, 0xff)]))))
      (.node
        (.node
          (.node
            (.leaf [(3535, 0x8), (3536, 0x4), (3537, 0x3ffff), (3538, 0x3), (3539, 0x2),
                  (3540, 0x2), (3541, 0xffffffff)])
            (.leaf [(3542, 0xff), (3548, 0x2), (3581, 0x611ff610), (3582, 0x0), (3669, 0x985f7aa8),
                  (3670, 0x51fbabda), (3671, 0xe5c2c32f), (3672, 0xeb3b9b74)]))
          (.node
            (.leaf [(3673, 0xd2882319), (3674, 0xdda76001), (3675, 0x9dfb8858), (3676, 0x3a5209a4),
                  (3686, 0x60000808), (3687, 0x40040000), (3688, 0x3f), (3689, 0x611ffef8)])
            (.leaf [(3690, 0x603db000), (3691, 0x611ffbf4), (3692, 0x611ffbd4), (3693, 0x60014128),
                  (3694, 0x60014e40), (3695, 0x2), (3696, 0x83e44a), (3697, 0x0)])))
        (.node
          (.node
            (.leaf [(3698, 0x60005c2a), (3705, 0x1), (3765, 0xc73b619a), (3766, 0xa9e956cf),
                  (3767, 0x1a65baf7), (3768, 0xf7eeaf82), (3769, 0x20f52ebe)])
            (.leaf [(3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1),
                  (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x1a)]))
          (.node
            (.leaf [(3819, 0xe956cfc7), (3820, 0xa9), (3828, 0x60014dbc), (3829, 0x2),
                  (3830, 0x60020000), (3831, 0x60000000), (3832, 0x7c), (3873, 0x1)])
            (.leaf [(3874, 0x2), (3880, 0x60014e10), (3881, 0x3), (3882, 0x60060000),
                  (3883, 0x60000000), (3884, 0x7c), (4046, 0x2), (4047, 0x611ffbc0)]))))))
private def s0AvSnap : FState :=
  mkFSnapTree 0x6000ad70 0 s0AvRegs s0AvLo s0AvHi

private def s0Tag0Cache : FCache :=
  fCachePopTree valNoRetAvoid
    (.node
      (.node
        (.leaf [(0x600021d2, 16), (0x600021fa, 2), (0x60005c2a, 16), (0x60005c66, 6),
              (0x6000a7fa, 15), (0x6000ad74, 1), (0x6000ae12, 12)])
        (.leaf [(0x6000bb1e, 7), (0x6000c3cc, 16), (0x6000c3f2, 5), (0x6000c4ce, 16),
              (0x6000c502, 1), (0x6001392e, 12), (0x6001398a, 8)]))
      (.node
        (.leaf [(0x600139c8, 16), (0x600139f0, 3), (0x60013a0e, 16), (0x60013a3c, 4),
              (0x60013a5a, 9), (0x60013a7c, 16), (0x60013aa2, 6)])
        (.leaf [(0x60013ac2, 4), (0x60013ade, 5), (0x60013af0, 3), (0x60013df4, 2), (0x60013e68, 8),
              (0x60013e98, 16), (0x60013ece, 1), (0x60013ede, 9)])))
    (.leaf none)
private theorem s0Tag0Cache_valid : FCacheValid valNoRetAvoid s0Tag0Cache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def s0MidCache : FCache :=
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
private theorem s0MidCache_valid : FCacheValid valNoRetAvoid s0MidCache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def s0TailCache : FCache :=
  fCachePopTree valNoRetAvoid
    (.node
      (.node
        (.leaf [(0x600021d2, 16), (0x600021fa, 2), (0x60005c2a, 16), (0x60005c66, 6),
              (0x6000750c, 16), (0x6000752e, 1), (0x6000a7fa, 15)])
        (.leaf [(0x6000ae36, 16), (0x6000ae64, 16), (0x6000ae9a, 4), (0x6000aef0, 9),
              (0x6000af2a, 3), (0x6000af50, 12), (0x6000bb1e, 7), (0x6000c3cc, 16)]))
      (.node
        (.leaf [(0x6000c3f2, 5), (0x6000c4ce, 16), (0x6000c502, 1), (0x6001392e, 12),
              (0x60013af8, 13), (0x60013b32, 16), (0x60013b64, 8)])
        (.leaf [(0x60013bea, 16), (0x60013c10, 1), (0x60013c2a, 10), (0x60013df4, 2),
              (0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2), (0x60013eee, 3)])))
    (.leaf none)
private theorem s0TailCache_valid : FCacheValid valNoRetAvoid s0TailCache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def s0PostDecRegs : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x611ff42c), (8, 0x0), (9, 0x56cfc7), (18, 0x611ffef4), (19, 0x611ffa74),
          (20, 0x3f)])
    (.leaf [(21, 0x60000000), (22, 0x7c), (23, 0xe0), (24, 0x611ff9ec), (25, 0x1), (26, 0x603da000),
          (27, 0x600000bc)]))
private def s0PostDecLo : FChunks (Nat × Nat) :=
  (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000), (6144, 0x40000),
        (6145, 0x0), (6148, 0x806e4b9f)])
private def s0PostDecHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3344, 0xff00), (3345, 0x600000bc), (3346, 0x60020084), (3347, 0x3b9f7c),
                  (3348, 0x39c), (3349, 0x40020600), (3350, 0x60020000)])
            (.leaf [(3351, 0x3000006f), (3352, 0x368dead7), (3353, 0x6d226ef7), (3354, 0x27ba0d10),
                  (3355, 0xec113a7d), (3356, 0x11715ee4), (3357, 0xf92c005d), (3358, 0xd75eaa6d)]))
          (.node
            (.leaf [(3359, 0xba00ebaf), (3360, 0xb9383abd), (3361, 0xbb32f13d), (3362, 0x75380a39),
                  (3363, 0xab4f4f46), (3364, 0xfd0872e4), (3365, 0xa6c9b8aa), (3366, 0xd1831b7e)])
            (.leaf [(3367, 0xeb5deb2), (3368, 0x0), (3369, 0x0), (3370, 0x0), (3371, 0x0),
                  (3372, 0x0), (3373, 0x0), (3374, 0x0)])))
        (.node
          (.node
            (.leaf [(3375, 0x0), (3376, 0x0), (3377, 0x0), (3378, 0x0), (3379, 0x0), (3380, 0x0),
                  (3381, 0x0)])
            (.leaf [(3382, 0x0), (3383, 0x0), (3384, 0x100), (3385, 0x79756d79), (3386, 0x42616f33),
                  (3387, 0x39c), (3388, 0x2), (3389, 0x1)]))
          (.node
            (.leaf [(3390, 0x0), (3391, 0x0), (3392, 0x0), (3393, 0x0), (3394, 0x0), (3395, 0x0),
                  (3396, 0x0), (3397, 0x0)])
            (.leaf [(3398, 0x985f7aa8), (3399, 0x51fbabda), (3400, 0xe5c2c32f), (3401, 0xeb3b9b74),
                  (3402, 0xd2882319), (3403, 0xdda76001), (3404, 0x9dfb8858),
                  (3405, 0x3a5209a4)]))))
      (.node
        (.node
          (.node
            (.leaf [(3406, 0x316f6162), (3407, 0xc65d1379), (3408, 0xf7f4af67), (3409, 0x3b952d3),
                  (3410, 0xbf8e7828), (3411, 0x7886c792), (3412, 0x77b33821)])
            (.leaf [(3413, 0x19150b37), (3414, 0x8828314e), (3415, 0x326f6162), (3416, 0x29999780),
                  (3417, 0x404ed0ed), (3418, 0xca524b12), (3419, 0xb254aee9), (3420, 0x2af7df4b)]))
          (.node
            (.leaf [(3421, 0x4c008a7b), (3422, 0xd15b0641), (3423, 0xa7782040), (3424, 0x61746562),
                  (3425, 0xe3ea9b1c), (3426, 0x75c8ea2a), (3427, 0x9480c107), (3428, 0x1cff7e38)])
            (.leaf [(3429, 0x82426174), (3430, 0x5281fdaf), (3431, 0x2e3571d8), (3432, 0xbb583fdf),
                  (3433, 0x20766564), (3434, 0x0), (3435, 0x0), (3436, 0x0)])))
        (.node
          (.node
            (.leaf [(3437, 0x0), (3438, 0x0), (3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8),
                  (3442, 0xa), (3443, 0xe5c2c32f)])
            (.leaf [(3444, 0x8), (3445, 0xd2882301), (3446, 0x8), (3447, 0x9dfb8802), (3448, 0x4),
                  (3450, 0x8), (3452, 0x8), (3454, 0x8)]))
          (.node
            (.leaf [(3456, 0x8), (3458, 0x1), (3460, 0x2), (3461, 0xffffffff), (3462, 0xff),
                  (3463, 0x0), (3464, 0x4), (3465, 0x3ffff)])
            (.leaf [(3466, 0x3), (3467, 0x0), (3468, 0x2), (3469, 0xffffffff), (3470, 0xff),
                  (3471, 0x8), (3472, 0x4), (3473, 0x3ffff)])))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3474, 0x3), (3475, 0x2), (3476, 0x2), (3477, 0xffffffff), (3478, 0xff),
                  (3479, 0x10), (3480, 0x4)])
            (.leaf [(3481, 0x3ffff), (3482, 0x3), (3483, 0x4), (3484, 0x2), (3485, 0xffffffff),
                  (3486, 0xff), (3487, 0x18), (3488, 0x4)]))
          (.node
            (.leaf [(3489, 0x3ffff), (3490, 0x3), (3491, 0x6), (3492, 0x3), (3493, 0xffffffff),
                  (3494, 0xff), (3495, 0x0), (3496, 0x4)])
            (.leaf [(3497, 0x3ffff), (3498, 0x3), (3499, 0x8), (3500, 0x3), (3501, 0xffffffff),
                  (3502, 0xff), (3503, 0x8), (3504, 0x4)])))
        (.node
          (.node
            (.leaf [(3505, 0x3ffff), (3506, 0x3), (3507, 0xa), (3508, 0x3), (3509, 0xffffffff),
                  (3510, 0xff), (3511, 0x10)])
            (.leaf [(3512, 0x4), (3513, 0x3ffff), (3514, 0x3), (3515, 0xc), (3516, 0x3),
                  (3517, 0xffffffff), (3518, 0xff), (3519, 0x18)]))
          (.node
            (.leaf [(3520, 0x4), (3521, 0x3ffff), (3522, 0x3), (3523, 0xe), (3524, 0x2),
                  (3525, 0xffffffff), (3526, 0xff), (3527, 0x0)])
            (.leaf [(3528, 0x4), (3529, 0x3ffff), (3530, 0x3), (3531, 0x0), (3532, 0x2),
                  (3533, 0xffffffff), (3534, 0xff), (3535, 0x8)]))))
      (.node
        (.node
          (.node
            (.leaf [(3536, 0x4), (3537, 0x3ffff), (3538, 0x3), (3539, 0x2), (3540, 0x2),
                  (3541, 0xffffffff), (3542, 0xff)])
            (.leaf [(3548, 0x2), (3581, 0x611ff610), (3582, 0x0), (3669, 0x985f7aa8),
                  (3670, 0x51fbabda), (3671, 0xe5c2c32f), (3672, 0xeb3b9b74), (3673, 0xd2882319)]))
          (.node
            (.leaf [(3674, 0xdda76001), (3675, 0x9dfb8858), (3676, 0x3a5209a4), (3686, 0x60000808),
                  (3687, 0x40040000), (3688, 0x3f), (3689, 0x611ffef8), (3690, 0x603db000)])
            (.leaf [(3691, 0x611ffbf4), (3692, 0x611ffbd4), (3693, 0x60014128), (3694, 0x60014e40),
                  (3695, 0x2), (3696, 0x83e44a), (3697, 0x0), (3698, 0x60005c2a)])))
        (.node
          (.node
            (.leaf [(3705, 0x1), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7),
                  (3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9)])
            (.leaf [(3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a),
                  (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x1a), (3819, 0xe956cfc7)]))
          (.node
            (.leaf [(3820, 0xa9), (3828, 0x60014dbc), (3829, 0x2), (3830, 0x60020000),
                  (3831, 0x60000000), (3832, 0x7c), (3873, 0x1), (3874, 0x2)])
            (.leaf [(3880, 0x60014e10), (3881, 0x3), (3882, 0x60060000), (3883, 0x60000000),
                  (3884, 0x7c), (4046, 0x2), (4047, 0x611ffbc0), (3599, 0x1)]))))))
private def s0PostDecSnap : FState :=
  mkFSnapTree 0x6000ad70 0 s0PostDecRegs s0PostDecLo s0PostDecHi

private def s0Vk0Cache : FCache :=
  fCachePopTree (p2AvoidExcept 0x6000_ad70#32)
    (.leaf [(0x6000ad70, 1)])
    (.leaf none)
private theorem s0Vk0Cache_valid : FCacheValid (p2AvoidExcept 0x6000_ad70#32) s0Vk0Cache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def s0Vk1Cache : FCache :=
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
private theorem s0Vk1Cache_valid : FCacheValid p2AvoidAll s0Vk1Cache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def s0PvkCache : FCache :=
  fCachePopTree p2AvoidAll
    (.node
      (.node
        (.leaf [(0x6000ae9a, 4), (0x6000aef0, 9), (0x6000af2a, 3), (0x6000af50, 16),
              (0x6000af80, 12), (0x6000afca, 7), (0x6000aff6, 1)])
        (.leaf [(0x6000b060, 16), (0x6000b096, 16), (0x6000b0ca, 2), (0x6000b0f0, 6),
              (0x6000b150, 9), (0x6000b18a, 4), (0x6000b1b2, 1)]))
      (.node
        (.leaf [(0x6000b244, 5), (0x6000b61e, 9), (0x6000b658, 7), (0x60013d22, 16),
              (0x60013d44, 16), (0x60013d74, 16), (0x60013da6, 14)])
        (.leaf [(0x60013df4, 8), (0x60013e20, 16), (0x60013e56, 3), (0x60013e68, 8),
              (0x60013e98, 16), (0x60013ece, 2), (0x60013eee, 3)])))
    (.leaf none)
private theorem s0PvkCache_valid : FCacheValid p2AvoidAll s0PvkCache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def s0PhRegs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x6000b66a), (2, 0x611ff42c), (6, 0x60013df4), (8, 0xa9e9), (9, 0x611ff69c),
            (10, 0x611ff5c4)])
      (.leaf [(11, 0x611ff754), (12, 0x611ff714), (13, 0x611ff790), (14, 0x611ff790), (15, 0x63),
            (16, 0x0)]))
    (.node
      (.leaf [(17, 0x1c), (18, 0x611ffef4), (19, 0x611ffa74), (20, 0x3f), (21, 0x60000000),
            (22, 0x7c)])
      (.leaf [(23, 0xe0), (24, 0x611ff9ec), (25, 0x1), (26, 0x603da000), (27, 0x60020000),
            (31, 0x611ff790)])))
private def s0PhLo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000), (6144, 0x40000)])
    (.leaf [(6145, 0x0), (6146, 0x6c627570), (6147, 0x6b206369), (6148, 0x806e7965),
          (6149, 0x3ffec), (6150, 0x0)]))
private def s0PhHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3326, 0x3), (3328, 0x1), (3329, 0x611ff9ec), (3330, 0xe0), (3331, 0x7c),
                  (3332, 0x60000000), (3333, 0x0)])
            (.leaf [(3334, 0x611ffa74), (3335, 0x611ffef4), (3336, 0x0), (3337, 0x39c),
                  (3338, 0x39c), (3340, 0xe5c2c32f), (3341, 0x51fbabda)]))
          (.node
            (.leaf [(3342, 0x985f7aa8), (3344, 0xff00), (3345, 0x600000bc), (3346, 0x60020084),
                  (3347, 0x3b9f7c), (3348, 0x39c), (3349, 0x40020600)])
            (.leaf [(3350, 0x60020000), (3351, 0x3000006f), (3352, 0x368dead7), (3353, 0x6d226ef7),
                  (3354, 0x27ba0d10), (3355, 0xec113a7d), (3356, 0x11715ee4), (3357, 0xf92c005d)])))
        (.node
          (.node
            (.leaf [(3358, 0xd75eaa6d), (3359, 0xba00ebaf), (3360, 0xb9383abd), (3361, 0xbb32f13d),
                  (3362, 0x75380a39), (3363, 0xab4f4f46), (3364, 0xfd0872e4)])
            (.leaf [(3365, 0xa6c9b8aa), (3366, 0xd1831b7e), (3367, 0xeb5deb2), (3368, 0x0),
                  (3369, 0x0), (3370, 0x0), (3371, 0x0)]))
          (.node
            (.leaf [(3372, 0x0), (3373, 0x0), (3374, 0x0), (3375, 0x0), (3376, 0x0), (3377, 0x0),
                  (3378, 0x0)])
            (.leaf [(3379, 0x0), (3380, 0x0), (3381, 0x0), (3382, 0x0), (3383, 0x0), (3384, 0x100),
                  (3385, 0x79756d79), (3386, 0x42616f33)]))))
      (.node
        (.node
          (.node
            (.leaf [(3387, 0x39c), (3388, 0x2), (3389, 0x1), (3390, 0x0), (3391, 0x0), (3392, 0x0),
                  (3393, 0x0)])
            (.leaf [(3394, 0x0), (3395, 0x0), (3396, 0x0), (3397, 0x0), (3398, 0x985f7aa8),
                  (3399, 0x51fbabda), (3400, 0xe5c2c32f)]))
          (.node
            (.leaf [(3401, 0xeb3b9b74), (3402, 0xd2882319), (3403, 0xdda76001), (3404, 0x9dfb8858),
                  (3405, 0x3a5209a4), (3406, 0x316f6162), (3407, 0xc65d1379)])
            (.leaf [(3408, 0xf7f4af67), (3409, 0x3b952d3), (3410, 0xbf8e7828), (3411, 0x7886c792),
                  (3412, 0x77b33821), (3413, 0x19150b37), (3414, 0x8828314e), (3415, 0x326f6162)])))
        (.node
          (.node
            (.leaf [(3416, 0x29999780), (3417, 0x404ed0ed), (3418, 0xca524b12), (3419, 0xb254aee9),
                  (3420, 0x2af7df4b), (3421, 0x4c008a7b), (3422, 0xd15b0641)])
            (.leaf [(3423, 0xa7782040), (3424, 0x61746562), (3425, 0xe3ea9b1c), (3426, 0x75c8ea2a),
                  (3427, 0x9480c107), (3428, 0x1cff7e38), (3429, 0x82426174), (3430, 0x5281fdaf)]))
          (.node
            (.leaf [(3431, 0x2e3571d8), (3432, 0xbb583fdf), (3433, 0x20766564), (3434, 0x0),
                  (3435, 0x0), (3436, 0x0), (3437, 0x0)])
            (.leaf [(3438, 0x0), (3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8), (3442, 0x51fbabda),
                  (3443, 0xe5c2c32f), (3444, 0xeb3b9b74), (3445, 0xd2882319)])))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3446, 0xdda76001), (3447, 0x9dfb8858), (3448, 0x3a5209a4), (3525, 0x368dead7),
                  (3526, 0x6d226ef7), (3527, 0x27ba0d10), (3528, 0xec113a7d)])
            (.leaf [(3529, 0x11715ee4), (3530, 0xf92c005d), (3531, 0xd75eaa6d), (3532, 0xba00ebaf),
                  (3533, 0xb9383abd), (3534, 0xbb32f13d), (3535, 0x75380a39)]))
          (.node
            (.leaf [(3536, 0xab4f4f46), (3537, 0xfd0872e4), (3538, 0xa6c9b8aa), (3539, 0xd1831b7e),
                  (3540, 0xeb5deb2), (3541, 0x40020600), (3542, 0x10)])
            (.leaf [(3543, 0x7), (3544, 0x0), (3545, 0x0), (3546, 0x0), (3547, 0x4002b000),
                  (3548, 0x2), (3549, 0xffd593), (3550, 0xf5d593)])))
        (.node
          (.node
            (.leaf [(3551, 0xb50533), (3552, 0x50813), (3553, 0x100e13), (3554, 0x100b13),
                  (3555, 0x63), (3556, 0x0), (3557, 0x0)])
            (.leaf [(3558, 0x0), (3559, 0x0), (3560, 0x0), (3561, 0x0), (3562, 0x0), (3563, 0x0),
                  (3564, 0x0), (3565, 0x0)]))
          (.node
            (.leaf [(3566, 0x0), (3567, 0x0), (3568, 0x0), (3569, 0x0), (3570, 0x0), (3571, 0x0),
                  (3572, 0x0)])
            (.leaf [(3573, 0x0), (3574, 0x0), (3575, 0x0), (3576, 0x0), (3577, 0x0), (3578, 0x0),
                  (3579, 0x0), (3580, 0x0)]))))
      (.node
        (.node
          (.node
            (.leaf [(3581, 0x611ff61c), (3582, 0x0), (3583, 0xeb3b9b74), (3584, 0xd2882319),
                  (3585, 0xdda76001), (3586, 0x9dfb8858), (3587, 0x3a5209a4)])
            (.leaf [(3599, 0x1), (3669, 0x985f7aa8), (3670, 0x51fbabda), (3671, 0xe5c2c32f),
                  (3672, 0xeb3b9b74), (3673, 0xd2882319), (3674, 0xdda76001)]))
          (.node
            (.leaf [(3675, 0x9dfb8858), (3676, 0x3a5209a4), (3686, 0x60000808), (3687, 0x40040000),
                  (3688, 0x3f), (3689, 0x611ffef8), (3690, 0x603db000)])
            (.leaf [(3691, 0x611ffbf4), (3692, 0x611ffbd4), (3693, 0x60014128), (3694, 0x60014e40),
                  (3695, 0x2), (3696, 0x83e44a), (3697, 0x0), (3698, 0x60005c2a)])))
        (.node
          (.node
            (.leaf [(3705, 0x1), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7),
                  (3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9)])
            (.leaf [(3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a),
                  (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x1a), (3819, 0xa9e9)]))
          (.node
            (.leaf [(3820, 0x0), (3828, 0x60014dbc), (3829, 0x2), (3830, 0x60020000),
                  (3831, 0x60000000), (3832, 0x7c), (3873, 0x1)])
            (.leaf [(3874, 0x2), (3880, 0x60014e10), (3881, 0x3), (3882, 0x60060000),
                  (3883, 0x60000000), (3884, 0x7c), (4046, 0x2), (4047, 0x611ffbc0)]))))))
private def s0PhSnap : FState :=
  mkFSnapTree 0x60006c72 0 s0PhRegs s0PhLo s0PhHi

private def s0PostPhZRegs : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x611ff42c), (8, 0xa9e9), (9, 0x611ff69c), (18, 0x611ffef4), (19, 0x611ffa74),
          (20, 0x3f), (21, 0x60000000)])
    (.leaf [(22, 0x7c), (23, 0xe0), (24, 0x611ff9ec), (25, 0x1), (26, 0x603da000), (27, 0x60020000),
          (10, 0x0)]))
private def s0PostPhZLo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000), (6144, 0x40000)])
    (.leaf [(6145, 0x0), (6146, 0x6c627570), (6147, 0x6b206369), (6148, 0x806e7965),
          (6149, 0x3ffec), (6150, 0x0)]))
private def s0PostPhZHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3340, 0xe5c2c32f), (3341, 0x51fbabda), (3342, 0x985f7aa8), (3344, 0xff00),
                  (3345, 0x600000bc), (3346, 0x60020084)])
            (.leaf [(3347, 0x3b9f7c), (3348, 0x39c), (3349, 0x40020600), (3350, 0x60020000),
                  (3351, 0x3000006f), (3352, 0x368dead7), (3353, 0x6d226ef7)]))
          (.node
            (.leaf [(3354, 0x27ba0d10), (3355, 0xec113a7d), (3356, 0x11715ee4), (3357, 0xf92c005d),
                  (3358, 0xd75eaa6d), (3359, 0xba00ebaf), (3360, 0xb9383abd)])
            (.leaf [(3361, 0xbb32f13d), (3362, 0x75380a39), (3363, 0xab4f4f46), (3364, 0xfd0872e4),
                  (3365, 0xa6c9b8aa), (3366, 0xd1831b7e), (3367, 0xeb5deb2)])))
        (.node
          (.node
            (.leaf [(3368, 0x0), (3369, 0x0), (3370, 0x0), (3371, 0x0), (3372, 0x0), (3373, 0x0),
                  (3374, 0x0)])
            (.leaf [(3375, 0x0), (3376, 0x0), (3377, 0x0), (3378, 0x0), (3379, 0x0), (3380, 0x0),
                  (3381, 0x0)]))
          (.node
            (.leaf [(3382, 0x0), (3383, 0x0), (3384, 0x100), (3385, 0x79756d79), (3386, 0x42616f33),
                  (3387, 0x39c), (3388, 0x2)])
            (.leaf [(3389, 0x1), (3390, 0x0), (3391, 0x0), (3392, 0x0), (3393, 0x0), (3394, 0x0),
                  (3395, 0x0)]))))
      (.node
        (.node
          (.node
            (.leaf [(3396, 0x0), (3397, 0x0), (3398, 0x985f7aa8), (3399, 0x51fbabda),
                  (3400, 0xe5c2c32f), (3401, 0xeb3b9b74), (3402, 0xd2882319)])
            (.leaf [(3403, 0xdda76001), (3404, 0x9dfb8858), (3405, 0x3a5209a4), (3406, 0x316f6162),
                  (3407, 0xc65d1379), (3408, 0xf7f4af67), (3409, 0x3b952d3)]))
          (.node
            (.leaf [(3410, 0xbf8e7828), (3411, 0x7886c792), (3412, 0x77b33821), (3413, 0x19150b37),
                  (3414, 0x8828314e), (3415, 0x326f6162), (3416, 0x29999780)])
            (.leaf [(3417, 0x404ed0ed), (3418, 0xca524b12), (3419, 0xb254aee9), (3420, 0x2af7df4b),
                  (3421, 0x4c008a7b), (3422, 0xd15b0641), (3423, 0xa7782040)])))
        (.node
          (.node
            (.leaf [(3424, 0x61746562), (3425, 0xe3ea9b1c), (3426, 0x75c8ea2a), (3427, 0x9480c107),
                  (3428, 0x1cff7e38), (3429, 0x82426174), (3430, 0x5281fdaf)])
            (.leaf [(3431, 0x2e3571d8), (3432, 0xbb583fdf), (3433, 0x20766564), (3434, 0x0),
                  (3435, 0x0), (3436, 0x0), (3437, 0x0)]))
          (.node
            (.leaf [(3438, 0x0), (3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8), (3442, 0x51fbabda),
                  (3443, 0xe5c2c32f), (3444, 0xeb3b9b74)])
            (.leaf [(3445, 0xd2882319), (3446, 0xdda76001), (3447, 0x9dfb8858), (3448, 0x3a5209a4),
                  (3525, 0x368dead7), (3526, 0x6d226ef7), (3527, 0x27ba0d10)])))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3528, 0xec113a7d), (3529, 0x11715ee4), (3530, 0xf92c005d), (3531, 0xd75eaa6d),
                  (3532, 0xba00ebaf), (3533, 0xb9383abd), (3534, 0xbb32f13d)])
            (.leaf [(3535, 0x75380a39), (3536, 0xab4f4f46), (3537, 0xfd0872e4), (3538, 0xa6c9b8aa),
                  (3539, 0xd1831b7e), (3540, 0xeb5deb2), (3541, 0x40020600)]))
          (.node
            (.leaf [(3542, 0x10), (3543, 0x7), (3544, 0x0), (3545, 0x0), (3546, 0x0),
                  (3547, 0x4002b000), (3548, 0x2)])
            (.leaf [(3549, 0xffd593), (3550, 0xf5d593), (3551, 0xb50533), (3552, 0x50813),
                  (3553, 0x100e13), (3554, 0x100b13), (3555, 0x63)])))
        (.node
          (.node
            (.leaf [(3556, 0x0), (3557, 0x0), (3558, 0x0), (3559, 0x0), (3560, 0x0), (3561, 0x0),
                  (3562, 0x0)])
            (.leaf [(3563, 0x0), (3564, 0x0), (3565, 0x0), (3566, 0x0), (3567, 0x0), (3568, 0x0),
                  (3569, 0x0)]))
          (.node
            (.leaf [(3570, 0x0), (3571, 0x0), (3572, 0x0), (3573, 0x0), (3574, 0x0), (3575, 0x0),
                  (3576, 0x0)])
            (.leaf [(3577, 0x0), (3578, 0x0), (3579, 0x0), (3580, 0x0), (3581, 0x611ff61c),
                  (3582, 0x0), (3583, 0xeb3b9b74)]))))
      (.node
        (.node
          (.node
            (.leaf [(3584, 0xd2882319), (3585, 0xdda76001), (3586, 0x9dfb8858), (3587, 0x3a5209a4),
                  (3599, 0x1), (3669, 0x985f7aa8), (3670, 0x51fbabda)])
            (.leaf [(3671, 0xe5c2c32f), (3672, 0xeb3b9b74), (3673, 0xd2882319), (3674, 0xdda76001),
                  (3675, 0x9dfb8858), (3676, 0x3a5209a4), (3686, 0x60000808)]))
          (.node
            (.leaf [(3687, 0x40040000), (3688, 0x3f), (3689, 0x611ffef8), (3690, 0x603db000),
                  (3691, 0x611ffbf4), (3692, 0x611ffbd4), (3693, 0x60014128)])
            (.leaf [(3694, 0x60014e40), (3695, 0x2), (3696, 0x83e44a), (3697, 0x0),
                  (3698, 0x60005c2a), (3705, 0x1), (3765, 0xc73b619a)])))
        (.node
          (.node
            (.leaf [(3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82), (3769, 0x20f52ebe),
                  (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb)])
            (.leaf [(3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca),
                  (3805, 0x1a), (3819, 0xa9e9), (3820, 0x0)]))
          (.node
            (.leaf [(3828, 0x60014dbc), (3829, 0x2), (3830, 0x60020000), (3831, 0x60000000),
                  (3832, 0x7c), (3873, 0x1), (3874, 0x2)])
            (.leaf [(3880, 0x60014e10), (3881, 0x3), (3882, 0x60060000), (3883, 0x60000000),
                  (3884, 0x7c), (4046, 0x2), (4047, 0x611ffbc0)]))))))
private def s0PostPhZSnap : FState :=
  mkFSnapTree 0x6000b66a 0 s0PostPhZRegs s0PostPhZLo s0PostPhZHi

private def s0PostPhURegs : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x611ff42c), (8, 0xa9e9), (9, 0x611ff69c), (18, 0x611ffef4), (19, 0x611ffa74),
          (20, 0x3f)])
    (.leaf [(21, 0x60000000), (22, 0x7c), (23, 0xe0), (24, 0x611ff9ec), (25, 0x1), (26, 0x603da000),
          (27, 0x60020000)]))
private def s0PostPhULo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000), (6144, 0x40000)])
    (.leaf [(6145, 0x0), (6146, 0x6c627570), (6147, 0x6b206369), (6148, 0x806e7965),
          (6149, 0x3ffec), (6150, 0x0)]))
private def s0PostPhUHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3340, 0xe5c2c32f), (3341, 0x51fbabda), (3342, 0x985f7aa8), (3344, 0xff00),
                  (3345, 0x600000bc), (3346, 0x60020084)])
            (.leaf [(3347, 0x3b9f7c), (3348, 0x39c), (3349, 0x40020600), (3350, 0x60020000),
                  (3351, 0x3000006f), (3352, 0x368dead7), (3353, 0x6d226ef7)]))
          (.node
            (.leaf [(3354, 0x27ba0d10), (3355, 0xec113a7d), (3356, 0x11715ee4), (3357, 0xf92c005d),
                  (3358, 0xd75eaa6d), (3359, 0xba00ebaf), (3360, 0xb9383abd)])
            (.leaf [(3361, 0xbb32f13d), (3362, 0x75380a39), (3363, 0xab4f4f46), (3364, 0xfd0872e4),
                  (3365, 0xa6c9b8aa), (3366, 0xd1831b7e), (3367, 0xeb5deb2)])))
        (.node
          (.node
            (.leaf [(3368, 0x0), (3369, 0x0), (3370, 0x0), (3371, 0x0), (3372, 0x0), (3373, 0x0),
                  (3374, 0x0)])
            (.leaf [(3375, 0x0), (3376, 0x0), (3377, 0x0), (3378, 0x0), (3379, 0x0), (3380, 0x0),
                  (3381, 0x0)]))
          (.node
            (.leaf [(3382, 0x0), (3383, 0x0), (3384, 0x100), (3385, 0x79756d79), (3386, 0x42616f33),
                  (3387, 0x39c), (3388, 0x2)])
            (.leaf [(3389, 0x1), (3390, 0x0), (3391, 0x0), (3392, 0x0), (3393, 0x0), (3394, 0x0),
                  (3395, 0x0)]))))
      (.node
        (.node
          (.node
            (.leaf [(3396, 0x0), (3397, 0x0), (3398, 0x985f7aa8), (3399, 0x51fbabda),
                  (3400, 0xe5c2c32f), (3401, 0xeb3b9b74), (3402, 0xd2882319)])
            (.leaf [(3403, 0xdda76001), (3404, 0x9dfb8858), (3405, 0x3a5209a4), (3406, 0x316f6162),
                  (3407, 0xc65d1379), (3408, 0xf7f4af67), (3409, 0x3b952d3)]))
          (.node
            (.leaf [(3410, 0xbf8e7828), (3411, 0x7886c792), (3412, 0x77b33821), (3413, 0x19150b37),
                  (3414, 0x8828314e), (3415, 0x326f6162), (3416, 0x29999780)])
            (.leaf [(3417, 0x404ed0ed), (3418, 0xca524b12), (3419, 0xb254aee9), (3420, 0x2af7df4b),
                  (3421, 0x4c008a7b), (3422, 0xd15b0641), (3423, 0xa7782040)])))
        (.node
          (.node
            (.leaf [(3424, 0x61746562), (3425, 0xe3ea9b1c), (3426, 0x75c8ea2a), (3427, 0x9480c107),
                  (3428, 0x1cff7e38), (3429, 0x82426174), (3430, 0x5281fdaf)])
            (.leaf [(3431, 0x2e3571d8), (3432, 0xbb583fdf), (3433, 0x20766564), (3434, 0x0),
                  (3435, 0x0), (3436, 0x0), (3437, 0x0)]))
          (.node
            (.leaf [(3438, 0x0), (3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8), (3442, 0x51fbabda),
                  (3443, 0xe5c2c32f), (3444, 0xeb3b9b74)])
            (.leaf [(3445, 0xd2882319), (3446, 0xdda76001), (3447, 0x9dfb8858), (3448, 0x3a5209a4),
                  (3525, 0x368dead7), (3526, 0x6d226ef7), (3527, 0x27ba0d10)])))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3528, 0xec113a7d), (3529, 0x11715ee4), (3530, 0xf92c005d), (3531, 0xd75eaa6d),
                  (3532, 0xba00ebaf), (3533, 0xb9383abd), (3534, 0xbb32f13d)])
            (.leaf [(3535, 0x75380a39), (3536, 0xab4f4f46), (3537, 0xfd0872e4), (3538, 0xa6c9b8aa),
                  (3539, 0xd1831b7e), (3540, 0xeb5deb2), (3541, 0x40020600)]))
          (.node
            (.leaf [(3542, 0x10), (3543, 0x7), (3544, 0x0), (3545, 0x0), (3546, 0x0),
                  (3547, 0x4002b000), (3548, 0x2)])
            (.leaf [(3549, 0xffd593), (3550, 0xf5d593), (3551, 0xb50533), (3552, 0x50813),
                  (3553, 0x100e13), (3554, 0x100b13), (3555, 0x63)])))
        (.node
          (.node
            (.leaf [(3556, 0x0), (3557, 0x0), (3558, 0x0), (3559, 0x0), (3560, 0x0), (3561, 0x0),
                  (3562, 0x0)])
            (.leaf [(3563, 0x0), (3564, 0x0), (3565, 0x0), (3566, 0x0), (3567, 0x0), (3568, 0x0),
                  (3569, 0x0)]))
          (.node
            (.leaf [(3570, 0x0), (3571, 0x0), (3572, 0x0), (3573, 0x0), (3574, 0x0), (3575, 0x0),
                  (3576, 0x0)])
            (.leaf [(3577, 0x0), (3578, 0x0), (3579, 0x0), (3580, 0x0), (3581, 0x611ff61c),
                  (3582, 0x0), (3583, 0xeb3b9b74)]))))
      (.node
        (.node
          (.node
            (.leaf [(3584, 0xd2882319), (3585, 0xdda76001), (3586, 0x9dfb8858), (3587, 0x3a5209a4),
                  (3599, 0x1), (3669, 0x985f7aa8), (3670, 0x51fbabda)])
            (.leaf [(3671, 0xe5c2c32f), (3672, 0xeb3b9b74), (3673, 0xd2882319), (3674, 0xdda76001),
                  (3675, 0x9dfb8858), (3676, 0x3a5209a4), (3686, 0x60000808)]))
          (.node
            (.leaf [(3687, 0x40040000), (3688, 0x3f), (3689, 0x611ffef8), (3690, 0x603db000),
                  (3691, 0x611ffbf4), (3692, 0x611ffbd4), (3693, 0x60014128)])
            (.leaf [(3694, 0x60014e40), (3695, 0x2), (3696, 0x83e44a), (3697, 0x0),
                  (3698, 0x60005c2a), (3705, 0x1), (3765, 0xc73b619a)])))
        (.node
          (.node
            (.leaf [(3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82), (3769, 0x20f52ebe),
                  (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb)])
            (.leaf [(3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca),
                  (3805, 0x1a), (3819, 0xa9e9), (3820, 0x0)]))
          (.node
            (.leaf [(3828, 0x60014dbc), (3829, 0x2), (3830, 0x60020000), (3831, 0x60000000),
                  (3832, 0x7c), (3873, 0x1), (3874, 0x2)])
            (.leaf [(3880, 0x60014e10), (3881, 0x3), (3882, 0x60060000), (3883, 0x60000000),
                  (3884, 0x7c), (4046, 0x2), (4047, 0x611ffbc0)]))))))
private def s0PostPhUSnap : FState :=
  mkFSnapTree 0x6000b66a 0 s0PostPhURegs s0PostPhULo s0PostPhUHi

private def s0A0zCache : FCache :=
  fCachePopTree valNoRetAvoid
    (.node
      (.node
        (.node
          (.leaf [(0x60000618, 9), (0x6000066c, 11), (0x60005c2a, 2), (0x60005e84, 5),
                (0x60006368, 5), (0x60006398, 4), (0x600063b0, 9)])
          (.leaf [(0x600063ea, 5), (0x60006414, 1), (0x60006436, 4), (0x6000644e, 9),
                (0x60006488, 4), (0x600064ac, 1), (0x600064ce, 4)]))
        (.node
          (.leaf [(0x600064e6, 9), (0x60006520, 3), (0x60006546, 4), (0x6000655e, 9),
                (0x60006598, 3), (0x600067c6, 3), (0x6000690e, 7)])
          (.leaf [(0x60006934, 1), (0x60006956, 4), (0x6000696e, 9), (0x600069a8, 3),
                (0x600069cc, 4), (0x600069e4, 9), (0x60006a1e, 3), (0x60006a44, 13)])))
      (.node
        (.node
          (.leaf [(0x60007482, 9), (0x6000a7fa, 15), (0x6000b6c0, 4), (0x6000b71a, 9),
                (0x6000b754, 3), (0x6000b794, 14), (0x6000b7ee, 9)])
          (.leaf [(0x6000b828, 16), (0x6000b858, 2), (0x6000b8bc, 7), (0x6000b920, 9),
                (0x6000b95a, 3), (0x6000b980, 2), (0x6000b9f2, 1), (0x6000ba14, 2)]))
        (.node
          (.leaf [(0x6000bac2, 1), (0x6000bae4, 16), (0x6000bb14, 3), (0x6000bbe0, 1),
                (0x6000bc02, 16), (0x6000bc3c, 4), (0x6000bc68, 2)])
          (.leaf [(0x6000be38, 9), (0x6000be9c, 9), (0x6000bed6, 7), (0x6000c3cc, 16),
                (0x6000c3f2, 5), (0x6000c4ce, 2), (0x6000c524, 16), (0x6000c550, 12)]))))
    (.leaf none)
private theorem s0A0zCache_valid : FCacheValid valNoRetAvoid s0A0zCache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private theorem s0Tag0_ok (x : BitVec 32) : ((fRun s0Tag0Cache x (p2FMmio none) 10 270
    { s0AvSnap with pc := 0x6000_ad74, dt := 0, regs := s0AvSnap.regs.set 20 0 }).map fun s =>
  (s.pc == 0x6000_2202) && (s.regs.get 2 == 0x611f_f94c) && (s.regs.get 9 == 0x4004_2000) &&
  (s.regs.get 19 == 0x6100_0000) && (s.regs.get 20 == 1)) = some true := rfl

private def s0MidRun (x : BitVec 32) : Option FState :=
  fRun s0MidCache x (p2FMmio none) 10 477
    { s0AvSnap with pc := 0x6000_ad78, dt := 0, regs := s0AvSnap.regs.set 20 FUnk }

private theorem s0Mid_ok (x : BitVec 32) : ((s0MidRun x).map fun sMid =>
  (sMid.pc == 0x6000_ae36) &&
  ((fRun s0TailCache x (p2FMmio none) 8 101
    { sMid with
      dt := 0,
      regs := sMid.regs.set 20 0 }).map fun s =>
    (s.pc == 0x6000_2202) && (s.regs.get 2 == 0x611f_f94c) && (s.regs.get 9 == 0x4004_2000) &&
    (s.regs.get 19 == 0x6100_0000) && (s.regs.get 20 == 1)) == some true &&
  ((fRun s0TailCache x (p2FMmio none) 12 1131
    { sMid with
      pc := 0x6000_ae3a, dt := 0,
      regs := sMid.regs.set 20 FUnk }).map fun s =>
    (s.pc == 0x6000_af76) && (s.regs.get 8 == 0x4002_b000) &&
      (s.regs.get 10 == 4)) == some true) = some true := rfl

private theorem s0UartNz_ok (x : BitVec 32) :
    ((fRun valUartCache x (p2FMmio none) 5 16 (valUartInitNz 0x611f_f94c)).map fun s =>
      (s.pc == 0x6000_221c) && (s.regs.get 12 == 0x5001_f000)) = some true := rfl

private theorem s0Av_chk :
    fPostCryptoCheck vpDec0Snap s0AvRegs s0AvLo s0AvHi
      0x611f_ea9c 0x611f_f42c 0x611f_f83c 0x611f_f8e0 [(2, 0x611f_f42c)] none = true := by decide

private theorem s0PostDec_chk :
    fPostCryptoCheck vpDec0Snap s0PostDecRegs s0PostDecLo s0PostDecHi
      0x611f_ea9c 0x611f_f42c 0x611f_f83c 0x611f_f8e0 [(2,
        0x611f_f42c)] (some (3599, 1)) = true := by decide

private theorem s0Pk_chk :
    ((List.range 32).all fun i => fSramByte? 6 0x611f_c000 vpDec0Snap.sramHi (0x611f_f954 + i) ==
      some (UInt8.ofBitVec ((bao1xBoot0Pubkeys ⟨0,
        by decide⟩).pk.extractLsb' (8 * i) 8))) = true := by decide

private def s0Vk0Run (x : BitVec 32) : Option FState :=
  fRun s0Vk0Cache x (p2FMmio none) 2 1 s0PostDecSnap
private def s0Vk1Run (x : BitVec 32) : Option FState :=
  (s0Vk0Run x).bind fun s => fRun s0Vk1Cache x (p2FMmio none) 11 856 s
private def s0Pvk1Run (x : BitVec 32) : Option (FState × List (BitVec 32 × BitVec 32)) :=
  (s0Vk1Run x).bind fun s =>
    fRunProt s0PvkCache x (p2FMmio none) 0x611f_f5c4 0x611f_f684 false 12 1583 s []
private def s0Pvk2Run (x : BitVec 32) : Option (FState × List (BitVec 32 × BitVec 32)) :=
  (s0Pvk1Run x).bind fun p =>
    fRunProt s0PvkCache x (p2FMmio none) 0x611f_f5c4 0x611f_f684 false 12 1583 p.1 p.2
private theorem s0Pvk_ok (x : BitVec 32) :
    ((s0Pvk2Run x).map fun p => fSnapCheckTree 0x6000_6c72 4023 s0PhRegs s0PhLo s0PhHi p.1) =
      some true := rfl

private theorem s0Hasher_chk :
    ((List.range 42).all fun j => s0PhSnap.sramHi.get 6 (3541 + j) ==
      valExpectedHasherWords.getD j 0) = true := rfl

private theorem s0Sig_chk :
    ((List.range 64).all fun i => fSramByte? 6 0x611f_c000 s0PhSnap.sramHi (0x611f_f714 + i) ==
      some ((vexRBytes ++ vexSBytes).getD i 0)) = true := rfl

private theorem s0PostPhZ_chk :
    fPostCryptoCheck s0PhSnap s0PostPhZRegs s0PostPhZLo s0PostPhZHi
      0x611f_c000 0x611f_f42c 0 0 [(2, 0x611f_f42c), (10, 0)] none = true := by decide

private theorem s0PostPhU_chk :
    fPostCryptoCheck s0PhSnap s0PostPhURegs s0PostPhULo s0PostPhUHi
      0x611f_c000 0x611f_f42c 0 0 [(2, 0x611f_f42c)] none = true := by decide

private def s0A0zStep1 (x : BitVec 32) : Option FState :=
  fRun valB66aStepCache x (p2FMmio none) 2 1 s0PostPhZSnap
private theorem s0A0z_ok (x : BitVec 32) :
    (((s0A0zStep1 x).bind fun s1 =>
      (fRun s0A0zCache x (p2FMmio none) 13 2802 s1).bind fun s2 =>
      fRun s0A0zCache x (p2FMmio none) 13 2803 s2).map fun s =>
      s.pc == 0x6002_0000) = some true := rfl

private theorem s0_a0_ne_zero (env : MmioEnv 32) {x : BitVec 32} {stPh stRet : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x stRet.mach.data.dmem)
    (hMPh : FStateMatches stPh.tick s0PhSnap stPh)
    (hPc : stRet.mach.pc = pc64 0x6000_b66a#32)
    (hSp : stRet.mach.data.regs.get .sp = 0x611f_f42c#32)
    (hCal : ∀ r ∈ rvCalleeSaved, stRet.mach.data.regs.get r = stPh.mach.data.regs.get r)
    (hMem : ∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f42c ≤ a.toNat) →
      stRet.mach.data.dmem.get? a = stPh.mach.data.dmem.get? a)
    (hA0 : (∀ m ≥ 1, ∀ s2, Boot0Steps env m stRet s2 → s2.mach.pc = pc64 0x6000_b66a#32 →
      ¬(∃ pfx, s2.mmioLog = pfx ++ stPh.mmioLog ∧
        (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 32)))) →
      stRet.mach.data.regs.get .a0 = 1#32) :
    stRet.mach.data.regs.get .a0 ≠ 0#32 := by
  intro hZ
  have hMZ : FStateMatches stRet.tick s0PostPhZSnap stRet :=
    fPostCryptoCheck_sound (by decide) hPc hMPh hCal (fun a h1 _ => hMem a h1)
      (fun q hq r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · have : r = .sp := Reg.toFin_inj.mp (Fin.ext hr); subst this; exact hSp
        · have : r = .a0 := Reg.toFin_inj.mp (Fin.ext hr); subst this; exact hZ)
      (fun _ h => by cases h) s0PostPhZ_chk
  have hOk := s0A0z_ok x
  cases h1 : s0A0zStep1 x with
  | none => rw [h1] at hOk; cases hOk
  | some s1 =>
    rw [h1] at hOk; dsimp only [Option.bind_some] at hOk
    cases h2 : fRun s0A0zCache x (p2FMmio none) 13 2802 s1 with
    | none => rw [h2] at hOk; cases hOk
    | some s2 =>
      rw [h2] at hOk; dsimp only [Option.bind_some] at hOk
      cases h3 : fRun s0A0zCache x (p2FMmio none) 13 2803 s2 with
      | none => rw [h3] at hOk; cases hOk
      | some s3 =>
        rw [h3] at hOk; simp only [Option.map_some, Option.some.injEq, beq_iff_eq] at hOk
        have hEnv := p2FMmio_none_agrees env stRet.tick hNd
        obtain ⟨st1, hB1, hInv1, _, _, _, hM1⟩ :=
          fRun_sound env 2 1 valB66aStepCache_valid hEnv hInv hMZ h1
        obtain ⟨st2, hB2, hInv2, _, _, _, hM2⟩ :=
          fRun_sound env 13 2802 s0A0zCache_valid hEnv hInv1 hM1 h2
        obtain ⟨st3, hB3, _, _, _, _, hM3⟩ :=
          fRun_sound env 13 2803 s0A0zCache_valid hEnv hInv2 hM2 h3
        have hB23 := boot0StepsAvoids_trans hB2 hB3
        have hBoot1 : st3.mach.pc = pc64 BOOT1_START := by rw [hM3.2.1, hOk]; rfl
        have hNoRev : ∀ m ≥ 1, ∀ sx, Boot0Steps env m stRet sx → sx.mach.pc ≠ pc64 0x6000_b66a#32 :=
          by
          refine val_noRev_of_boot1 (boot0Steps_trans hB1.1 hB23.1)
            (fun j hj1 hj2 sj hSj hPcJ => ?_) hBoot1
          by_cases hJE : j = 1 + (2802 + 2803)
          · subst hJE; rw [MmioByteSteps.deterministic hSj (boot0Steps_trans hB1.1 hB23.1),
              hBoot1] at hPcJ; revert hPcJ; decide
          · have hAv := hB23.2 (j - 1) (by omega) sj (boot0Steps_suffix_of_le hB1.1 hSj (by omega))
            unfold valNoRetAvoid at hAv; simp only [Bool.and_eq_true, bne_iff_ne] at hAv
            exact hAv.2 (by unfold pc32; rw [hPcJ, pc32_pc64])
        have hEq1 := hA0 (fun m hm sx hSx hPcX _ => hNoRev m hm sx hSx hPcX)
        rw [hZ] at hEq1; revert hEq1; decide

private theorem s0_decomp_to_ph (env0 : MmioEnv 32) {x : BitVec 32} {stDec : MmioState 32}
    (hNd0 : EnvNonDigestEq env0 fiveCoreBaseEnv)
    (hInv0 : FiveCoreRealMemInv x stDec.mach.data.dmem)
    (hMDec : FStateMatches stDec.tick vpDec0Snap stDec) :
    ∃ (env1 : MmioEnv 32) (n : Nat) (stPhRet : MmioState 32),
      (∀ t < stDec.tick, ∀ addr w, env1.mmioRead t addr w = env0.mmioRead t addr w) ∧
      EnvNonDigestEq env1 env0 ∧
      Boot0StepsAvoids env1 ValSafePc n stDec stPhRet ∧
      FiveCoreRealMemInv x stPhRet.mach.data.dmem ∧
      NonSramEq stDec.mach.data.dmem stPhRet.mach.data.dmem ∧
      Boot0NoBioMmio stDec stPhRet ∧
      stPhRet.mach.data.regs.get .a0 ≠ 0#32 ∧
      FStateMatches stPhRet.tick s0PostPhUSnap stPhRet := by
  have hPk := p2_memLoadPk32_of_fState ⟨0, by decide⟩ hMDec s0Pk_chk
  obtain ⟨nDec, stDecRet, A, hBDec0, hLDec, hNbDec, hInvDec, hNsDec, hPcDecRet, hSpDecRet, hCalDec,
    hMemDec, hTagDec, hEdDec, hExtDec, hAvDecFn⟩ :=
    fiveCore_decomp_exec env0 ⟨0, by decide⟩ stDec hInv0
      (by rw [hMDec.2.1]; decide) (hMDec.2.2.2.1 .sp (by decide)) (hMDec.2.2.2.1 .ra (by decide))
      (hMDec.2.2.2.1 .a0 (by decide)) (hMDec.2.2.2.1 .a1 (by decide)) hPk
  have hBDecAv : Boot0StepsAvoids env0 (fun p => isCryptoPcB p = true) nDec stDec stDecRet := by
    refine hAvDecFn fun stAv hPcAv hLAv hSpAv hCalAv hMemAv hInvAv => ?_
    have hMAv : FStateMatches stAv.tick s0AvSnap stAv :=
      fPostCryptoCheck_sound (by decide) hPcAv hMDec hCalAv (fun a h1 h2 => hMemAv a (by omega))
        (fun q hq r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          subst hq
          have : r = .sp := Reg.toFin_inj.mp (Fin.ext hr)
          subst this; exact hSpAv)
        (fun _ h => by cases h) s0Av_chk
    have hMid := s0Mid_ok x
    cases hRM : s0MidRun x with
    | none => rw [hRM] at hMid; cases hMid
    | some sMid =>
      rw [hRM] at hMid; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
        beq_iff_eq] at hMid
      have hNR := val_decomp_noRev_core env0 hNd0 hInvAv hMAv rfl (by decide) (by decide)
        s0Tag0Cache_valid s0MidCache_valid s0TailCache_valid (s0Tag0_ok x)
        ⟨sMid, hRM, hMid.1.1, hMid.1.2, hMid.2⟩ (s0UartNz_ok x)
      intro m hm s2 hS2 hPc2; rw [← hLAv]; exact hNR m hm s2 hS2 hPc2
  have hMPostDec : FStateMatches stDecRet.tick s0PostDecSnap stDecRet :=
    fPostCryptoCheck_sound (by decide) hPcDecRet hMDec hCalDec (fun a h1 h2 => hMemDec a (by omega))
      (fun q hq r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        have : r = .sp := Reg.toFin_inj.mp (Fin.ext hr)
        subst this; exact hSpDecRet)
      (fun q hq => by
        rcases q with ⟨idx, val⟩
        have hEq := Option.some.inj hq
        have hi : 3599 = idx := (Prod.mk.inj hEq).1
        have hv : 1 = val := (Prod.mk.inj hEq).2
        subst hi; subst hv; exact hTagDec) s0PostDec_chk
  obtain ⟨_, _, stVkSym, hBVk1S, _, _, hBVk2S, _, hBVk3S, _, hVkSym⟩ :=
    fiveCore_val_copy_vk_symbolic env0 ⟨0, by decide⟩ hInvDec hPcDecRet hSpDecRet
      (hMPostDec.2.2.2.1 .s0 (by decide)) (hMPostDec.2.2.2.1 .s8 (by decide))
      (by have h := hMPostDec.2.2.2.1 .s11 (by decide); exact h.trans (by decide))
      (hMPostDec.2.2.2.2.1 2 (by decide) (by decide))
        (hMPostDec.2.2.2.2.1 3 (by decide) (by decide))
      (hMPostDec.2.2.2.2.1 5 (by decide) (by decide))
        (hMPostDec.2.2.2.2.1 6 (by decide) (by decide))
      (hMPostDec.2.2.2.2.1 7 (by decide) (by decide))
        (hMPostDec.2.2.2.2.1 6144 (by decide) (by decide))
      (hMPostDec.2.2.2.2.1 6145 (by decide) (by decide)) hTagDec hEdDec hExtDec
  have hPvkOk := s0Pvk_ok x
  cases hR0 : s0Vk0Run x with
  | none => unfold s0Pvk2Run s0Pvk1Run s0Vk1Run at hPvkOk; rw [hR0] at hPvkOk; cases hPvkOk
  | some sVk0 =>
    cases hR1 : fRun s0Vk1Cache x (p2FMmio none) 11 856 sVk0 with
    | none =>
        unfold s0Pvk2Run s0Pvk1Run s0Vk1Run at hPvkOk; rw [hR0, Option.bind_some,
        hR1] at hPvkOk; cases hPvkOk
    | some sVk1 =>
      cases hP1 : fRunProt s0PvkCache x (p2FMmio none) 0x611f_f5c4 0x611f_f684 false 12 1583 sVk1
        [] with
      | none =>
          unfold s0Pvk2Run s0Pvk1Run s0Vk1Run at hPvkOk; rw [hR0, Option.bind_some, hR1,
          Option.bind_some, hP1] at hPvkOk; cases hPvkOk
      | some p1 =>
        cases hP2 : fRunProt s0PvkCache x
          (p2FMmio none) 0x611f_f5c4 0x611f_f684 false 12 1583 p1.1 p1.2 with
        | none =>
            unfold s0Pvk2Run s0Pvk1Run s0Vk1Run at hPvkOk; rw [hR0, Option.bind_some, hR1,
            Option.bind_some, hP1, Option.bind_some, hP2] at hPvkOk; cases hPvkOk
        | some p2 =>
          unfold s0Pvk2Run s0Pvk1Run s0Vk1Run at hPvkOk; rw [hR0, Option.bind_some, hR1,
            Option.bind_some, hP1, Option.bind_some, hP2] at hPvkOk
          simp only [Option.map_some, Option.some.injEq] at hPvkOk
          have hEnvD := p2FMmio_none_agrees env0 stDecRet.tick hNd0
          obtain ⟨stVk0, hBV0, hInvV0, hNsV0, hNbV0, _, hMV0⟩ :=
            fRun_sound env0 2 1 s0Vk0Cache_valid hEnvD hInvDec hMPostDec hR0
          obtain ⟨stVk1, hBV1, hInvV1, hNsV1, hNbV1, _, hMV1⟩ :=
            fRun_sound env0 11 856 s0Vk1Cache_valid hEnvD hInvV0 hMV0 hR1
          have hBVkS : Boot0Steps env0 (479 + (1 + 377)) stDecRet stVkSym :=
            boot0Steps_trans hBVk1S (boot0Steps_trans hBVk2S hBVk3S)
          have hVkEq : stVk1 = stVkSym :=
            MmioByteSteps.deterministic (boot0Steps_trans hBV0.1 hBV1.1) hBVkS
          have hVk1 : MemHasVerifyingKey stVk1.mach.data.dmem 0x611f_f5c4#32 (bao1xBoot0Pubkeys ⟨0,
            by decide⟩).pk := hVkEq ▸ hVkSym
          obtain ⟨stP1, _, _, hBP1, hInvP1, hNsP1, hNbP1, _, hMP1, hPrP1, _, _, _⟩ :=
            fRunProt_sound env0 12 1583 s0PvkCache_valid hEnvD hInvV1 hMV1 hP1
          obtain ⟨stPh, _, _, hBP2, hInvPh, hNsPh, hNbP2, _, hMPh0, hPrP2, _, _, _⟩ :=
            fRunProt_sound env0 12 1583 s0PvkCache_valid hEnvD hInvP1 hMP1 hP2
          have hMPh1 := fSnapCheckTree_sound (by decide) (by decide) (by decide) hMPh0 hPvkOk
          have hMPh : FStateMatches stPh.tick s0PhSnap stPh :=
            ⟨hMPh1.1, hMPh1.2.1, (Nat.add_zero _).symm, hMPh1.2.2.2.1, hMPh1.2.2.2.2.1,
              hMPh1.2.2.2.2.2⟩
          have hVkPh : MemHasVerifyingKey stPh.mach.data.dmem 0x611f_f5c4#32 (bao1xBoot0Pubkeys ⟨0,
            by decide⟩).pk :=
            memHasVerifyingKey_of_bytes_eq (by decide) hVk1 fun a ha1 ha2 =>
              by rw [hPrP2 a ha1 ha2, hPrP1 a ha1 ha2]
          have hSigPh : ∀ i < 64,
            stPh.mach.data.dmem.get? (0x611f_f714#32 + BitVec.ofNat 32 i) = some ((vexRBytes ++
            vexSBytes).getD i 0) := by
            have hSLen : (vexRBytes ++ vexSBytes).length = 64 := by decide
            have hS :=
              p2_sramHi_bytes_of_fState (baseAddr := 0x611f_f714) (bs := vexRBytes ++
              vexSBytes) hMPh (by rw [hSLen]; decide) (by rw [hSLen]; exact s0Sig_chk)
            intro i hi; exact hS i (by omega)
          obtain ⟨env1, nPh, stPhRet, hAgPh, hNd10, hBPhAv, hNbPh, hInvPhRet, hNsPhRet, hPcPhRet,
            hSpPhRet, hCalPh, hMemPh, _, _, hA0Ph⟩ :=
            fiveCore_verify_ph_exec env0 ⟨0, by decide⟩ valPad1 valPad2 rfl rfl stPh hNd0 hInvPh
              (by rw [hMPh.2.1]; decide) (hMPh.2.2.2.1 .sp (by decide))
                (hMPh.2.2.2.1 .ra (by decide))
              (hMPh.2.2.2.1 .a0 (by decide)) (hMPh.2.2.2.1 .a1 (by decide))
                (hMPh.2.2.2.1 .a2 (by decide))
              hVkPh (val_hasher_of_fState_words hMPh s0Hasher_chk) hSigPh
          have hNd1 : EnvNonDigestEq env1 fiveCoreBaseEnv := envNonDigestEq_trans hNd10 hNd0
          have hA0Ne : stPhRet.mach.data.regs.get .a0 ≠ 0#32 :=
            s0_a0_ne_zero env1 hNd1 hInvPhRet hMPh hPcPhRet hSpPhRet hCalPh hMemPh
              (by simpa using hA0Ph)
          have hMPhU : FStateMatches stPhRet.tick s0PostPhUSnap stPhRet :=
            fPostCryptoCheck_sound (by decide) hPcPhRet hMPh hCalPh (fun a h1 _ => hMemPh a h1)
              (fun q hq r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                subst hq
                have : r = .sp := Reg.toFin_inj.mp (Fin.ext hr)
                subst this; exact hSpPhRet)
              (fun _ h => by cases h) s0PostPhU_chk
          have hBV0Safe : Boot0StepsAvoids env0 ValSafePc 1 stDecRet stVk0 :=
            ⟨hBV0.1, fun j hj sj hSj => by
              have hAv := hBV0.2 j hj sj hSj; unfold p2AvoidExcept at hAv
              simp only [Bool.or_eq_true, beq_iff_eq] at hAv
              rcases hAv with hEq | hP2
              · rw [hEq]; exact ⟨by decide, by decide, by decide⟩
              · exact valSafePc_of_p2AvoidAll hP2⟩
          have hPreSafe : Boot0StepsAvoids env0 ValSafePc (nDec +
            (1 + (856 + (1583 + 1583)))) stDec stPh :=
            boot0StepsAvoids_trans (valSafePc_of_boot0StepsAvoids_crypto hBDecAv)
              (boot0StepsAvoids_trans hBV0Safe
                (boot0StepsAvoids_trans (valSafePc_of_boot0StepsAvoids_p2 hBV1)
                (boot0StepsAvoids_trans (valSafePc_of_boot0StepsAvoids_p2 hBP1)
                  (valSafePc_of_boot0StepsAvoids_p2 hBP2))))
          have hTkPre := boot0Steps_tick_eq hPreSafe.1
          have hPreLift : Boot0StepsAvoids env1 ValSafePc _ stDec stPh :=
            val_boot0StepsAvoids_env_agree_lt hPreSafe
              (fun t _ ht => funext fun a => funext fun w => hAgPh t (by omega) a w)
              (fun t _ _ => congrFun hNd10.1 t)
          have hNbPre :=
            boot0NoBioMmio_trans_steps hBDec0
            (boot0Steps_trans hBV0.1 (boot0Steps_trans hBV1.1 (boot0Steps_trans hBP1.1 hBP2.1)))
            hNbDec
            (boot0NoBioMmio_trans_steps hBV0.1
              (boot0Steps_trans hBV1.1 (boot0Steps_trans hBP1.1 hBP2.1)) hNbV0
              (boot0NoBioMmio_trans_steps hBV1.1 (boot0Steps_trans hBP1.1 hBP2.1) hNbV1
                (boot0NoBioMmio_trans_steps hBP1.1 hBP2.1 hNbP1 hNbP2)))
          exact ⟨env1, _, stPhRet, fun t ht a w => hAgPh t (by omega) a w, hNd10,
            boot0StepsAvoids_trans hPreLift (valSafePc_of_boot0StepsAvoids_crypto hBPhAv),
            hInvPhRet,
              nonSramEq_trans hNsDec
              (nonSramEq_trans hNsV0
              (nonSramEq_trans hNsV1 (nonSramEq_trans hNsP1 (nonSramEq_trans hNsPh hNsPhRet)))),
            boot0NoBioMmio_trans_steps hPreLift.1 hBPhAv.1 hNbPre hNbPh, hA0Ne, hMPhU⟩

private def s0ToNextCache : FCache :=
  fCachePopTree p2AvoidAll
    (.node
      (.node
        (.leaf [(0x60007482, 9), (0x6000a9b4, 5), (0x6000aa0e, 9), (0x6000aa48, 3),
              (0x6000aa6e, 16), (0x6000aa9e, 2), (0x6000aab4, 14)])
        (.leaf [(0x6000aaec, 7), (0x6000ab0e, 2), (0x6000ab22, 11), (0x6000ab4c, 7),
              (0x6000ab6e, 3), (0x6000ab96, 4), (0x6000abec, 9), (0x6000ac26, 5)]))
      (.node
        (.leaf [(0x6000ac52, 13), (0x6000aca8, 9), (0x6000ace2, 3), (0x6000ad36, 15),
              (0x6000b66e, 12), (0x6000c3cc, 16), (0x6000c3f2, 5)])
        (.leaf [(0x6000c4ce, 2), (0x6000c524, 16), (0x6000c550, 12), (0x60013df4, 2),
              (0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2), (0x60013eee, 3)])))
    (.leaf none)
private theorem s0ToNextCache_valid : FCacheValid p2AvoidAll s0ToNextCache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def s0ToNextRun (x : BitVec 32) : Option FState :=
  fRun s0ToNextCache x (p2FMmio none) 13 2299 { s0PostPhUSnap with pc := 0x6000_b66e, dt := 0 }
private theorem s0ToNext_ok (x : BitVec 32) :
    ((s0ToNextRun x).map fun s => fSnapCheckTree 0x6001_1232 2299 valSlot1StartRegs valSlot1StartLo
      valSlot1StartHi s) = some true := rfl

public section

/-- **Phase 3 Prologue + Slot 0 (`6,342,452 → 10,304,891`, `<= std3`):** -/
theorem fiveCore_val_slot0_trace (env0 : MmioEnv 32) {x : BitVec 32} {stRust : MmioState 32}
    (hNd0 : EnvNonDigestEq env0 fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x stRust.mach.data.dmem)
    (hM0 : FStateMatches stRust.tick sc1Erase2EndZeroSnap stRust) :
    ∃ (env1 : MmioEnv 32) (nRest : Nat)
      (stValCall stSigMagic stAfterMagic stVer stAfterVer stFc stAfterFc stDec1 : MmioState 32),
      (∀ t < stRust.tick, ∀ addr w, env1.mmioRead t addr w = env0.mmioRead t addr w) ∧
      EnvNonDigestEq env1 env0 ∧
      Boot0StepsAvoids env1 ValSafePc 2 stRust stValCall ∧
      Boot0StepsAvoids env1 ValSafePc 1437 stValCall stSigMagic ∧
      Boot0StepsAvoids env1 ValSafePc 10 stSigMagic stAfterMagic ∧
      Boot0StepsAvoids env1 ValSafePc 1 stAfterMagic stVer ∧
      Boot0StepsAvoids env1 ValSafePc 3 stVer stAfterVer ∧
      Boot0StepsAvoids env1 ValSafePc 11 stAfterVer stFc ∧
      Boot0StepsAvoids env1 ValSafePc 5 stFc stAfterFc ∧
      Boot0StepsAvoids env1 ValSafePc nRest stAfterFc stDec1 ∧
      stValCall.mach.pc = pc64 PC_VALIDATE_IMAGE ∧
      stValCall.mach.data.dmem = stRust.mach.data.dmem ∧
      stSigMagic.mach.pc = pc64 0x6000_a692#32 ∧
      stSigMagic.mach.data.regs.get .sp = 0x611f_f42c#32 ∧
      MemHasSigHeader stSigMagic.mach.data.dmem (0x611f_f42c#32 + 48#32) vexStage1SigHeader ∧
      pc32 stAfterMagic = 0x6000_a6ae#32 ∧
      stVer.mach.pc = pc64 0x6000_a6d0#32 ∧
      stVer.mach.data.regs.get .sp = 0x611f_f42c#32 ∧
      MemHasSigHeader stVer.mach.data.dmem (0x611f_f42c#32 + 48#32) vexStage1SigHeader ∧
      pc32 stAfterVer = 0x6000_a6da#32 ∧
      stFc.mach.pc = pc64 0x6000_a838#32 ∧
      stFc.mach.data.regs.get .t0 = secCfgBoot0ToBoot1.fcPtr ∧
      stFc.mach.data.regs.get .a1 = vexStage1SigHeader.functionCode ∧
      stFc.mach.data.regs.get .a4 = BitVec.ofNat 32 (4 * secCfgBoot0ToBoot1.fcLen.toNat) ∧
      FiveCoreRealMemInv x stFc.mach.data.dmem ∧
      (∀ m < 5, ∀ sm, Boot0Steps env1 m stFc sm → pc32 sm ≠ 0x6000_a898#32) ∧
      pc32 stAfterFc = 0x6000_a846#32 ∧
      FiveCoreRealMemInv x stDec1.mach.data.dmem ∧
      NonSramEq stRust.mach.data.dmem stDec1.mach.data.dmem ∧
      Boot0NoBioMmio stRust stDec1 ∧
      FStateMatches stDec1.tick valSlot1StartSnap stDec1 := by
  obtain ⟨stValCall, stSigMagic, stAfterMagic, stVer, stAfterVer, stFc, stAfterFc, stDec0,
    hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7,
    hPcVC, hDmVC, hPcMag, hSpMag, hHdrMag, hPassMag, hPcVer, hSpVer, hHdrVer, hPassVer,
    hPcFc, hT0Fc, hA1Fc, hA4Fc, hInvFc, hFcFirst0, hPassFc, hInvDec0, hNsPre, hNbPre, hMDec0⟩ :=
    vp_sound env0 hNd0 hInv hM0
  obtain ⟨env1, nS0, stPhRet, hAg1, hNd10, hBS0, hInvPhRet, hNsS0, hNbS0, hA0Ne, hMPhU⟩ :=
    s0_decomp_to_ph env0 hNd0 hInvDec0 hMDec0
  have hNd1 : EnvNonDigestEq env1 fiveCoreBaseEnv := envNonDigestEq_trans hNd10 hNd0
  have hDecBeq : boot0FetchDecode 0x6000_b66a#32 = some (4, ⟨.BEQ .a0 .x0 (.int64 1398)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  obtain ⟨stNe, hBNe, _, _, _, hInvNe, hNsNe, hNbNe, hMNe0⟩ :=
    p2_step_beq_x0_ne env1 (avoidP := ValSafePc) 0x6000_b66a#32 .a0 1398 hDecBeq
      ⟨by decide, by decide, by decide⟩ hInvPhRet hMPhU rfl hA0Ne
  have hMNe : FStateMatches stNe.tick { s0PostPhUSnap with pc := 0x6000_b66e, dt := 0 } stNe :=
    ⟨by decide, by rw [hMNe0.2.1]; decide, (Nat.add_zero _).symm, hMNe0.2.2.2.1, hMNe0.2.2.2.2.1,
      hMNe0.2.2.2.2.2⟩
  have hOk := s0ToNext_ok x
  cases hR : s0ToNextRun x with
  | none => rw [hR] at hOk; cases hOk
  | some sN =>
    rw [hR] at hOk; simp only [Option.map_some, Option.some.injEq] at hOk
    obtain ⟨stDec1, hBN, hInvN, hNsN, hNbN, _, hMN0⟩ :=
      fRun_sound env1 13 2299 s0ToNextCache_valid
        (p2FMmio_none_agrees env1 stNe.tick hNd1) hInvNe hMNe hR
    have hMN1 := fSnapCheckTree_sound (by decide) (by decide) (by decide) hMN0 hOk
    have hMN : FStateMatches stDec1.tick valSlot1StartSnap stDec1 :=
      ⟨hMN1.1, hMN1.2.1, (Nat.add_zero _).symm, hMN1.2.2.2.1, hMN1.2.2.2.2.1, hMN1.2.2.2.2.2⟩
    have hTk0 := boot0Steps_tick_eq hB0.1; have hTk1 := boot0Steps_tick_eq hB1.1
    have hTk2 := boot0Steps_tick_eq hB2.1; have hTk3 := boot0Steps_tick_eq hB3.1
    have hTk4 := boot0Steps_tick_eq hB4.1; have hTk5 := boot0Steps_tick_eq hB5.1
    have hTk6 := boot0Steps_tick_eq hB6.1; have hTk7 := boot0Steps_tick_eq hB7.1
    have hLift : ∀ {m : Nat} {sa sb : MmioState 32},
        Boot0StepsAvoids env0 ValSafePc m sa sb → sb.tick ≤ stDec0.tick →
        Boot0StepsAvoids env1 ValSafePc m sa sb := fun hS hLe =>
      val_boot0StepsAvoids_env_agree_lt hS
        (fun t _ ht => funext fun a => funext fun w => hAg1 t
          (by have := boot0Steps_tick_eq hS.1; omega) a w)
        (fun t _ _ => congrFun hNd10.1 t)
    have hL0 := hLift hB0 (by omega); have hL1 := hLift hB1 (by omega)
    have hL2 := hLift hB2 (by omega); have hL3 := hLift hB3 (by omega)
    have hL4 := hLift hB4 (by omega); have hL5 := hLift hB5 (by omega)
    have hL6 := hLift hB6 (by omega); have hL7 := hLift hB7 (by omega)
    have hFcFirst1 : ∀ m < 5, ∀ sm, Boot0Steps env1 m stFc sm → pc32 sm ≠ 0x6000_a898#32 :=
      fun m hm sm hSm => hFcFirst0 m hm sm (boot0Steps_env_agree_lt hSm
        (fun t _ ht => funext fun a => funext fun w => (hAg1 t (by omega) a w).symm)
        (fun t _ _ => (congrFun hNd10.1 t).symm))
    have hPreAll :=
      boot0Steps_trans hL0.1 (boot0Steps_trans hL1.1 (boot0Steps_trans hL2.1 (boot0Steps_trans hL3.1
      (boot0Steps_trans hL4.1 (boot0Steps_trans hL5.1 (boot0Steps_trans hL6.1 hL7.1))))))
    have hPostAll := boot0Steps_trans hBS0.1 (boot0Steps_trans hBNe.1 hBN.1)
    have hNbAll := boot0NoBioMmio_trans_steps hPreAll hPostAll hNbPre
      (boot0NoBioMmio_trans_steps hBS0.1 (boot0Steps_trans hBNe.1 hBN.1) hNbS0
        (boot0NoBioMmio_trans_steps hBNe.1 hBN.1 hNbNe hNbN))
    exact ⟨env1, _, stValCall, stSigMagic, stAfterMagic, stVer, stAfterVer, stFc, stAfterFc, stDec1,
      fun t ht a w => hAg1 t (by omega) a w, hNd10,
      hL0, hL1, hL2, hL3, hL4, hL5, hL6,
      boot0StepsAvoids_trans hL7
        (boot0StepsAvoids_trans hBS0
        (boot0StepsAvoids_trans hBNe (valSafePc_of_boot0StepsAvoids_p2 hBN))),
      hPcVC, hDmVC, hPcMag, hSpMag, hHdrMag, hPassMag, hPcVer, hSpVer, hHdrVer, hPassVer,
      hPcFc, hT0Fc, hA1Fc, hA4Fc, hInvFc, hFcFirst1, hPassFc,
      hInvN, nonSramEq_trans hNsPre (nonSramEq_trans hNsS0 (nonSramEq_trans hNsNe hNsN)), hNbAll,
        hMN⟩

end -- public section

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_val_slot0_trace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_val_slot0_trace

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
