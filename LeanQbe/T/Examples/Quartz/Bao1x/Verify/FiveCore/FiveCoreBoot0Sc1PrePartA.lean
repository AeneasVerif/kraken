/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0P2Helpers
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Phase 2 Part 1: Post-`early_init` to `DECOMP_sc1` (`0x6000_44b4 → 0x6001_1232`)
(`FiveCoreBoot0Sc1Pre`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`, zero `maxRecDepth`/`maxHeartbeats`):
Executes all `38,395` real instructions from `earlyEndFSnap` (`tick = 1666159`) to `DECOMP_sc1`
(`tick = 1704554`), promoting the 2 sub-word `SB` sites (`hi[3833..3834]` & `hi[4029..4030]`) via
`FiveCoreBoot0ByteOps` and maintaining `p2AvoidAll` on every step after `0x6000_44b4`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public def preFirstC : FCache :=
  fCachePopRange (p2AvoidExcept 0x6000_44b4#32) 0x6000_44b4 1 (.leaf none)

public theorem preFirstC_valid : FCacheValid (p2AvoidExcept 0x6000_44b4#32) preFirstC :=
  fCachePopRange_valid _ _ _ _ (fCacheEmpty_valid _)

@[expose] public def preCache5 : FCache :=
  fCachePopTree p2AvoidAll (.leaf [(0x60013ede, 6)]) (.leaf none)

public theorem preCache5_valid : FCacheValid p2AvoidAll preCache5 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

@[expose] public def preCache9 : FCache :=
  fCachePopTree p2AvoidAll (.leaf [(0x60005160, 3), (0x6000535e, 3), (0x60013ee8, 6)]) (.leaf none)

public theorem preCache9_valid : FCacheValid p2AvoidAll preCache9 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

@[expose] public def p0After1Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60004374), (2, 0x611ff9cc), (5, 0x0), (6, 0x60013df4), (7, 0x0), (8, 0x139753),
            (9, 0x8961)])
      (.leaf [(10, 0x5a5a5a5a), (11, 0x40052000), (12, 0xa5a5a5a5), (13, 0x611ffbb4),
            (14, 0x611ffbb4), (15, 0x0), (16, 0x0)]))
    (.node
      (.leaf [(17, 0x1c8), (18, 0x0), (19, 0x611ffa0c), (20, 0x25), (21, 0x0), (22, 0x28010000),
            (23, 0x603db000)])
      (.leaf [(24, 0xfc00), (25, 0x40040000), (26, 0xf1f), (27, 0x0), (28, 0x611ffa31), (29, 0x0),
            (30, 0x28000000), (31, 0x611ffbb4)])))
@[expose] public def p0After1Lo : FChunks (Nat × Nat) :=
  (.leaf [(1, 0x1), (2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
        (6144, 0x40000), (6145, 0x0)])
@[expose] public def p0After1Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c), (3703, 0xfc00),
              (3743, 0x67492b6b)])
        (.leaf [(3744, 0x7dcfb498), (3745, 0xc1627527), (3746, 0xfd6b3db8), (3747, 0x9fe4b3ff),
              (3748, 0x664a4ff)]))
      (.node
        (.leaf [(3749, 0x6a528e7d), (3750, 0x3f28ca33), (3751, 0x166cfef1), (3752, 0xb66f2aef),
              (3753, 0xb8b55c6f)])
        (.leaf [(3754, 0x4ae2aa33), (3755, 0x9744d1a2), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1),
              (3758, 0xdafdef1c)])))
    (.node
      (.node
        (.leaf [(3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4),
              (3763, 0x83e44ad3)])
        (.leaf [(3764, 0xad464e5a), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7),
              (3768, 0xf7eeaf82)]))
      (.node
        (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb),
              (3773, 0x2445c3e1)])
        (.leaf [(3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x2),
              (3820, 0x0)]))))
@[expose] public def p0After1Snap : FState :=
  mkFSnapTree 0x600044b8 1666160 p0After1Regs p0After1Lo p0After1Hi

@[expose] public def site1EndRegs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60005160), (2, 0x611ff9cc), (5, 0x0), (6, 0x60013df4), (7, 0x0), (8, 0x0),
            (9, 0x0)])
      (.leaf [(10, 0x0), (11, 0x0), (12, 0x0), (13, 0x611ffbf0), (14, 0x0), (15, 0x0), (16, 0x0)]))
    (.node
      (.leaf [(17, 0x30), (18, 0x611ffe5c), (19, 0x611ffbe5), (20, 0x6002014c), (21, 0x20),
            (22, 0x3f), (23, 0x603db000)])
      (.leaf [(24, 0x2), (25, 0x600200bc), (26, 0xa5a55a5a), (27, 0x1f), (28, 0x611ffa31),
            (29, 0x0), (30, 0x28000000), (31, 0x611ffe8c)])))
@[expose] public def site1EndLo : FChunks (Nat × Nat) :=
  (.leaf [(1, 0x1), (2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
        (6144, 0x40000), (6145, 0x0)])
@[expose] public def site1EndHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c), (3703, 0xfc00),
              (3747, 0x9fe4b3ff)])
        (.leaf [(3748, 0x664a4ff), (3749, 0x6a528e7d), (3750, 0x3f28ca33), (3751, 0x166cfef1),
              (3752, 0xb66f2aef)]))
      (.node
        (.leaf [(3753, 0xb8b55c6f), (3754, 0x4ae2aa33), (3755, 0x9744d1a2), (3756, 0x9b6f1c29),
              (3757, 0xaa24c2a1)])
        (.leaf [(3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2),
              (3762, 0xcbd197a4), (3763, 0x83e44ad3)])))
    (.node
      (.node
        (.leaf [(3764, 0xad464e5a), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7),
              (3768, 0xf7eeaf82)])
        (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb),
              (3773, 0x2445c3e1), (3774, 0xdb97110a)]))
      (.node
        (.leaf [(3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x6), (3833, 0x200), (3834, 0x109)])
        (.leaf [(3835, 0x0), (4077, 0x4), (4078, 0x603e0000), (4079, 0x10000), (4080, 0x603dc000),
              (4081, 0x2000)]))))
@[expose] public def site1EndSnap : FState :=
  mkFSnapTree 0x60005170 1682780 site1EndRegs site1EndLo site1EndHi

@[expose] public def site2EndRegs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x6000535e), (2, 0x611ff9cc), (5, 0x0), (6, 0x60013df4), (7, 0x0),
            (8, 0x600200bc), (9, 0xa4ff9fe4)])
      (.leaf [(10, 0x664), (11, 0xa4ff9fe4), (12, 0x0), (13, 0x611fff00), (14, 0x0), (15, 0x0),
            (16, 0x0)]))
    (.node
      (.leaf [(17, 0x30), (18, 0x611ffc94), (19, 0x60014128), (20, 0x611ffef5), (21, 0x2),
            (22, 0x3f), (23, 0x603db000)])
      (.leaf [(24, 0x60014e78), (25, 0x7), (26, 0x611ffbc0), (27, 0x0), (28, 0x611ffa31), (29, 0x0),
            (30, 0x28000000), (31, 0x611ffcc4)])))
@[expose] public def site2EndLo : FChunks (Nat × Nat) :=
  (.leaf [(1, 0x1), (2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
        (6144, 0x40000), (6145, 0x0)])
@[expose] public def site2EndHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c), (3749, 0x6a528e7d),
              (3750, 0x3f28ca33), (3751, 0x166cfef1)])
        (.leaf [(3752, 0xb66f2aef), (3753, 0xb8b55c6f), (3754, 0x4ae2aa33), (3755, 0x9744d1a2),
              (3756, 0x9b6f1c29), (3757, 0xaa24c2a1), (3758, 0xdafdef1c)]))
      (.node
        (.leaf [(3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4),
              (3763, 0x83e44ad3), (3764, 0xad464e5a)])
        (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82),
              (3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592)])))
    (.node
      (.node
        (.leaf [(3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c),
              (3776, 0xd18d94ca), (3805, 0x8)])
        (.leaf [(3873, 0x600200e0), (3874, 0x6002014c), (3875, 0x1), (3876, 0x4), (3880, 0x200),
              (3881, 0x10a), (3882, 0x0)]))
      (.node
        (.leaf [(3883, 0x200), (3884, 0x10b), (3885, 0x0), (3886, 0x200), (3887, 0x10c),
              (3888, 0x0)])
        (.leaf [(4029, 0x200), (4030, 0x109), (4031, 0x0), (4077, 0x4), (4078, 0x603e0000),
              (4080, 0x603dc000), (4081, 0x2000)]))))
@[expose] public def site2EndSnap : FState :=
  mkFSnapTree 0x6000536e 1686000 site2EndRegs site2EndLo site2EndHi

@[expose] public def p0G0Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60009f72), (2, 0x611ff8ec), (5, 0x0), (6, 0x6000ccc4), (7, 0x0),
            (8, 0x611ff910), (9, 0x600000bc)])
      (.leaf [(10, 0x611ff940), (11, 0x611fffb4), (12, 0x611ff910), (13, 0x6), (14, 0x4),
            (15, 0x600021d2), (16, 0xe0000020)]))
    (.node
      (.leaf [(17, 0x1c8), (18, 0x57), (19, 0x611ff9ec), (20, 0x5a5aa5a5), (21, 0x611fffb4),
            (22, 0x600000bc), (23, 0x6000014c)])
      (.leaf [(24, 0x4), (25, 0x20), (26, 0xa5a55a5a), (27, 0x0), (28, 0x611ffa31), (29, 0x0),
            (30, 0x28000000), (31, 0x611ffbb4)])))
@[expose] public def p0G0Lo : FChunks (Nat × Nat) :=
  (.leaf [(1, 0x1), (2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
        (6144, 0x40000), (6145, 0x0)])
@[expose] public def p0G0Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c), (3652, 0x10000),
              (3653, 0x4), (3655, 0x10000), (3656, 0x5), (3658, 0x10000)])
        (.leaf [(3659, 0x6), (3661, 0x10000), (3662, 0x7), (3687, 0xf1f), (3688, 0x40040000),
              (3689, 0xfc00), (3690, 0x603db000), (3691, 0x28010000)]))
      (.node
        (.leaf [(3692, 0x0), (3693, 0x25), (3694, 0x611ffa0c), (3695, 0x0), (3696, 0x8961),
              (3697, 0x0), (3698, 0x6000488e), (3703, 0xfc00)])
        (.node
          (.leaf [(3743, 0x67492b6b), (3744, 0x7dcfb498), (3745, 0xc1627527), (3746, 0xfd6b3db8)])
          (.leaf [(3747, 0x9fe4b3ff), (3748, 0x664a4ff), (3749, 0x6a528e7d), (3750, 0x3f28ca33),
                (3751, 0x166cfef1)]))))
    (.node
      (.node
        (.leaf [(3752, 0xb66f2aef), (3753, 0xb8b55c6f), (3754, 0x4ae2aa33), (3755, 0x9744d1a2),
              (3756, 0x9b6f1c29), (3757, 0xaa24c2a1), (3758, 0xdafdef1c), (3759, 0xdd19ef4a)])
        (.leaf [(3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3),
              (3764, 0xad464e5a), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7)]))
      (.node
        (.leaf [(3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592),
              (3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c)])
        (.node
          (.leaf [(3776, 0xd18d94ca), (3805, 0x2), (3819, 0x0), (3820, 0x0)])
          (.leaf [(4077, 0x4), (4078, 0x603e0000), (4079, 0x10000), (4080, 0x603dc000),
                (4081, 0x2000)])))))
@[expose] public def p0G0Snap : FState :=
  mkFSnapTree 0x600075f2 1668604 p0G0Regs p0G0Lo p0G0Hi

@[expose] public def p0G1Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60009f8e), (2, 0x611ff90c), (5, 0x0), (6, 0x6000ccc4), (7, 0x0),
            (8, 0x611ff910), (9, 0x600200bc)])
      (.leaf [(10, 0x603e0097), (11, 0x600200d3), (12, 0x9), (13, 0xdd), (14, 0xdd),
            (15, 0x600021d2), (16, 0xe0000020)]))
    (.node
      (.leaf [(17, 0x1c8), (18, 0x58), (19, 0x611ff9ec), (20, 0x5a5aa5a5), (21, 0x611fffb4),
            (22, 0x600200bc), (23, 0x6002014c)])
      (.leaf [(24, 0x4), (25, 0x20), (26, 0xa5a55a5a), (27, 0x0), (28, 0x611ffa31), (29, 0x0),
            (30, 0x28000000), (31, 0x611ffbb4)])))
@[expose] public def p0G1Lo : FChunks (Nat × Nat) :=
  (.leaf [(1, 0x1), (2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
        (6144, 0x40000), (6145, 0x0)])
@[expose] public def p0G1Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c), (3655, 0x10000),
              (3656, 0x5), (3658, 0x10000), (3659, 0x6)])
        (.leaf [(3661, 0x10000), (3662, 0x7), (3687, 0xf1f), (3688, 0x40040000), (3689, 0xfc00),
              (3690, 0x603db000), (3691, 0x28010000), (3692, 0x0)]))
      (.node
        (.leaf [(3693, 0x25), (3694, 0x611ffa0c), (3695, 0x0), (3696, 0x5a5aa5a5),
              (3697, 0x60020000), (3698, 0x60004956), (3703, 0xfc00), (3745, 0xc1627527)])
        (.leaf [(3746, 0xfd6b3db8), (3747, 0x9fe4b3ff), (3748, 0x664a4ff), (3749, 0x6a528e7d),
              (3750, 0x3f28ca33), (3751, 0x166cfef1), (3752, 0xb66f2aef), (3753, 0xb8b55c6f)])))
    (.node
      (.node
        (.leaf [(3754, 0x4ae2aa33), (3755, 0x9744d1a2), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1),
              (3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5)])
        (.leaf [(3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3), (3764, 0xad464e5a),
              (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82)]))
      (.node
        (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb),
              (3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca)])
        (.leaf [(3805, 0x4), (3819, 0xb4986749), (3820, 0x7dcf), (4077, 0x4), (4078, 0x603e0000),
              (4079, 0x10000), (4080, 0x603dc000), (4081, 0x2000)]))))
@[expose] public def p0G1Snap : FState :=
  mkFSnapTree 0x60013dde 1671804 p0G1Regs p0G1Lo p0G1Hi

@[expose] public def p0G2Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60004b6a), (2, 0x611ff9cc), (5, 0x0), (6, 0x6000ccc4), (7, 0x0),
            (8, 0x600200bc), (9, 0x6002014c)])
      (.leaf [(10, 0x604001a4), (11, 0x600200c1), (12, 0x1a), (13, 0xda), (14, 0xda),
            (15, 0x600021d2), (16, 0xe0000020)]))
    (.node
      (.leaf [(17, 0x1c8), (18, 0x604001a0), (19, 0x8), (20, 0x1), (21, 0x7dcfb498), (22, 0x1f),
            (23, 0x603db000)])
      (.leaf [(24, 0x60400240), (25, 0x600200bc), (26, 0x3f), (27, 0x1f), (28, 0x611ffa31),
            (29, 0x0), (30, 0x28000000), (31, 0x611ffbb4)])))
@[expose] public def p0G2Lo : FChunks (Nat × Nat) :=
  (.leaf [(1, 0x1), (2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
        (6144, 0x40000), (6145, 0x0)])
@[expose] public def p0G2Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c), (3703, 0xfc00),
              (3745, 0xc1627527), (3746, 0xfd6b3db8)])
        (.leaf [(3747, 0x9fe4b3ff), (3748, 0x664a4ff), (3749, 0x6a528e7d), (3750, 0x3f28ca33),
              (3751, 0x166cfef1), (3752, 0xb66f2aef), (3753, 0xb8b55c6f)]))
      (.node
        (.leaf [(3754, 0x4ae2aa33), (3755, 0x9744d1a2), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1),
              (3758, 0xdafdef1c), (3759, 0xdd19ef4a)])
        (.leaf [(3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3),
              (3764, 0xad464e5a), (3765, 0xc73b619a), (3766, 0xa9e956cf)])))
    (.node
      (.node
        (.leaf [(3767, 0x1a65baf7), (3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9),
              (3771, 0x2c29592), (3772, 0x4761dffb)])
        (.leaf [(3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca),
              (3805, 0x4), (3819, 0x7dcfb4), (3820, 0x0)]))
      (.node
        (.leaf [(3839, 0x604001a0), (3840, 0x1f), (3841, 0x604001c0), (3842, 0x1f),
              (3843, 0x604001e0), (3844, 0x1f)])
        (.leaf [(3845, 0x60400200), (3846, 0x1f), (4077, 0x4), (4078, 0x603e0000), (4079, 0x10000),
              (4080, 0x603dc000), (4081, 0x2000)]))))
@[expose] public def p0G2Snap : FState :=
  mkFSnapTree 0x60013de6 1675004 p0G2Regs p0G2Lo p0G2Hi

@[expose] public def p0G3Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60004c58), (2, 0x611ff9cc), (5, 0x0), (6, 0x6000ccc4), (7, 0x0), (8, 0x0),
            (9, 0x0)])
      (.leaf [(10, 0x0), (11, 0x24), (12, 0x0), (13, 0x3), (14, 0x2120), (15, 0x600021d2),
            (16, 0xe0000020)]))
    (.node
      (.leaf [(17, 0x1c8), (18, 0x5a5aa5a5), (19, 0x611ffbfc), (20, 0x3f), (21, 0x604001a0),
            (22, 0x1f), (23, 0x603db000)])
      (.leaf [(24, 0x600200bc), (25, 0x4), (26, 0xa5a55a5a), (27, 0x1f), (28, 0x611ffa31),
            (29, 0x0), (30, 0x28000000), (31, 0x611ffbb4)])))
@[expose] public def p0G3Lo : FChunks (Nat × Nat) :=
  (.leaf [(1, 0x1), (2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
        (6144, 0x40000), (6145, 0x0)])
@[expose] public def p0G3Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c), (3703, 0xfc00),
              (3745, 0xc1627527), (3746, 0xfd6b3db8)])
        (.leaf [(3747, 0x9fe4b3ff), (3748, 0x664a4ff), (3749, 0x6a528e7d), (3750, 0x3f28ca33),
              (3751, 0x166cfef1), (3752, 0xb66f2aef)]))
      (.node
        (.leaf [(3753, 0xb8b55c6f), (3754, 0x4ae2aa33), (3755, 0x9744d1a2), (3756, 0x9b6f1c29),
              (3757, 0xaa24c2a1), (3758, 0xdafdef1c)])
        (.leaf [(3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4),
              (3763, 0x83e44ad3), (3764, 0xad464e5a), (3765, 0xc73b619a)])))
    (.node
      (.node
        (.leaf [(3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82), (3769, 0x20f52ebe),
              (3770, 0xa40ff8a9), (3771, 0x2c29592)])
        (.leaf [(3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c),
              (3776, 0xd18d94ca), (3805, 0x4)]))
      (.node
        (.leaf [(3819, 0x0), (3820, 0x0), (3841, 0x604001c0), (3842, 0x1f), (3843, 0x604001e0),
              (3844, 0x1f)])
        (.leaf [(3845, 0x60400200), (3846, 0x1f), (4077, 0x4), (4078, 0x603e0000), (4079, 0x10000),
              (4080, 0x603dc000), (4081, 0x2000)]))))
@[expose] public def p0G3Snap : FState :=
  mkFSnapTree 0x60004daa 1678204 p0G3Regs p0G3Lo p0G3Hi

@[expose] public def p0G4Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60004dee), (2, 0x611ff9cc), (5, 0x0), (6, 0x6000ccc4), (7, 0x0), (8, 0x2),
            (9, 0xfd6b)])
      (.leaf [(10, 0x0), (11, 0xe), (12, 0xfd6b), (13, 0x58), (14, 0x58), (15, 0x600021d2),
            (16, 0xe0000020)]))
    (.node
      (.leaf [(17, 0x1c8), (18, 0x5a5aa5a5), (19, 0x3f), (20, 0x60020000), (21, 0x60400240),
            (22, 0x4), (23, 0x603db000)])
      (.leaf [(24, 0xa5a55a5a), (25, 0x4), (26, 0xa5a55a5a), (27, 0x1f), (28, 0x611ffa31),
            (29, 0x0), (30, 0x28000000), (31, 0x611ffbb4)])))
@[expose] public def p0G4Lo : FChunks (Nat × Nat) :=
  (.leaf [(1, 0x1), (2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
        (6144, 0x40000), (6145, 0x0)])
@[expose] public def p0G4Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c), (3703, 0xfc00),
              (3747, 0x9fe4b3ff)])
        (.leaf [(3748, 0x664a4ff), (3749, 0x6a528e7d), (3750, 0x3f28ca33), (3751, 0x166cfef1),
              (3752, 0xb66f2aef)]))
      (.node
        (.leaf [(3753, 0xb8b55c6f), (3754, 0x4ae2aa33), (3755, 0x9744d1a2), (3756, 0x9b6f1c29),
              (3757, 0xaa24c2a1)])
        (.leaf [(3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2),
              (3762, 0xcbd197a4), (3763, 0x83e44ad3)])))
    (.node
      (.node
        (.leaf [(3764, 0xad464e5a), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7),
              (3768, 0xf7eeaf82)])
        (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb),
              (3773, 0x2445c3e1)]))
      (.node
        (.leaf [(3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x6),
              (3819, 0xfd6b)])
        (.leaf [(3820, 0x0), (4077, 0x4), (4078, 0x603e0000), (4079, 0x10000), (4080, 0x603dc000),
              (4081, 0x2000)]))))
@[expose] public def p0G4Snap : FState :=
  mkFSnapTree 0x60004f28 1681404 p0G4Regs p0G4Lo p0G4Hi

@[expose] public def p0G5Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60005160), (2, 0x611ff9bc), (5, 0x0), (6, 0x60013df4), (7, 0x0), (8, 0x0),
            (9, 0xfd)])
      (.leaf [(10, 0x611ffbe5), (11, 0x611ffe5d), (12, 0xa), (13, 0x611ffbe5), (14, 0x2), (15, 0x0),
            (16, 0x0)]))
    (.node
      (.leaf [(17, 0x30), (18, 0x611ffe5c), (19, 0x611ffbe5), (20, 0x6002014c), (21, 0x20),
            (22, 0x3f), (23, 0x603db000)])
      (.leaf [(24, 0x2), (25, 0x600200bc), (26, 0xa5a55a5a), (27, 0x1f), (28, 0x611ffa31),
            (29, 0x0), (30, 0x28000000), (31, 0x611ffe8c)])))
@[expose] public def p0G5Lo : FChunks (Nat × Nat) :=
  (.leaf [(1, 0x1), (2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
        (6144, 0x40000), (6145, 0x0)])
@[expose] public def p0G5Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c), (3698, 0x0),
              (3703, 0xfc00)])
        (.leaf [(3747, 0x9fe4b3ff), (3748, 0x664a4ff), (3749, 0x6a528e7d), (3750, 0x3f28ca33),
              (3751, 0x166cfef1), (3752, 0xb66f2aef)]))
      (.node
        (.leaf [(3753, 0xb8b55c6f), (3754, 0x4ae2aa33), (3755, 0x9744d1a2), (3756, 0x9b6f1c29),
              (3757, 0xaa24c2a1), (3758, 0xdafdef1c)])
        (.leaf [(3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4),
              (3763, 0x83e44ad3), (3764, 0xad464e5a)])))
    (.node
      (.node
        (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82),
              (3769, 0x20f52ebe)])
        (.leaf [(3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1),
              (3774, 0xdb97110a), (3775, 0xe141610c)]))
      (.node
        (.leaf [(3776, 0xd18d94ca), (3805, 0x6), (3819, 0x0), (3820, 0x0), (3991, 0x200),
              (3992, 0x109)])
        (.leaf [(3993, 0x0), (4077, 0x4), (4078, 0x603e0000), (4079, 0x10000), (4080, 0x603dc000),
              (4081, 0x2000)]))))
@[expose] public def p0G5Snap : FState :=
  mkFSnapTree 0x60013ee4 1682709 p0G5Regs p0G5Lo p0G5Hi

@[expose] public def p1G0Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x6000535e), (2, 0x611ff9bc), (5, 0x0), (6, 0x60013df4), (7, 0x0),
            (8, 0x600200bc), (9, 0x9fe4b3)])
      (.leaf [(10, 0x611ffef5), (11, 0x611ffc95), (12, 0xa), (13, 0x611ffef5), (14, 0x2), (15, 0x0),
            (16, 0x0)]))
    (.node
      (.leaf [(17, 0x30), (18, 0x611ffc94), (19, 0x60014128), (20, 0x611ffef5), (21, 0x2),
            (22, 0x3f), (23, 0x603db000)])
      (.leaf [(24, 0x60014e78), (25, 0x7), (26, 0x611ffbc0), (27, 0x0), (28, 0x611ffa31), (29, 0x0),
            (30, 0x28000000), (31, 0x611ffcc4)])))
@[expose] public def p1G0Lo : FChunks (Nat × Nat) :=
  (.leaf [(1, 0x1), (2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
        (6144, 0x40000), (6145, 0x0)])
@[expose] public def p1G0Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c), (3698, 0x600200bc),
              (3749, 0x6a528e7d), (3750, 0x3f28ca33)])
        (.leaf [(3751, 0x166cfef1), (3752, 0xb66f2aef), (3753, 0xb8b55c6f), (3754, 0x4ae2aa33),
              (3755, 0x9744d1a2), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1)]))
      (.node
        (.leaf [(3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2),
              (3762, 0xcbd197a4), (3763, 0x83e44ad3), (3764, 0xad464e5a)])
        (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82),
              (3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592)])))
    (.node
      (.node
        (.leaf [(3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c),
              (3776, 0xd18d94ca), (3805, 0x8), (3819, 0xa4ff9fe4)])
        (.leaf [(3820, 0x664), (3873, 0x600200e0), (3874, 0x6002014c), (3875, 0x1), (3876, 0x4),
              (3877, 0x200), (3878, 0x109)]))
      (.node
        (.leaf [(3879, 0x0), (3880, 0x200), (3881, 0x10a), (3882, 0x0), (3883, 0x200),
              (3884, 0x10b), (3885, 0x0)])
        (.leaf [(3886, 0x200), (3887, 0x10c), (3888, 0x0), (4077, 0x4), (4078, 0x603e0000),
              (4080, 0x603dc000), (4081, 0x2000)]))))
@[expose] public def p1G0Snap : FState :=
  mkFSnapTree 0x60013ee4 1685929 p1G0Regs p1G0Lo p1G0Hi

@[expose] public def p2G0Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60007c50), (2, 0x611ff8ac), (5, 0x0), (6, 0x60013df4), (7, 0x0),
            (8, 0x600200bc), (9, 0x3e2120)])
      (.leaf [(10, 0x603e2120), (11, 0x40000000), (12, 0x603e2140), (13, 0x611ff914),
            (14, 0x603e2124), (15, 0x985f7aa8), (16, 0x0)]))
    (.node
      (.leaf [(17, 0x20), (18, 0x600200bc), (19, 0x600200dc), (20, 0x1f), (21, 0x60000000),
            (22, 0x2), (23, 0x40000000)])
      (.leaf [(24, 0x60000000), (25, 0x20), (26, 0x0), (27, 0x20), (28, 0x611ffa31), (29, 0x0),
            (30, 0x28000000), (31, 0x611ff934)])))
@[expose] public def p2G0Lo : FChunks (Nat × Nat) :=
  (.leaf [(1, 0x1), (2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
        (6144, 0x40000), (6145, 0x0)])
@[expose] public def p2G0Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c), (3641, 0x0),
                (3642, 0x603e2120)])
          (.leaf [(3646, 0x600200bc), (3647, 0x0), (3654, 0x51fbabda), (3655, 0xe5c2c32f),
                (3656, 0xeb3b9b74), (3657, 0xd2882319)]))
        (.node
          (.leaf [(3658, 0xdda76001), (3659, 0x9dfb8858), (3660, 0x3a5209a4), (3662, 0x0),
                (3663, 0x611ffbc0)])
          (.leaf [(3664, 0x7), (3665, 0x4), (3666, 0x611ffef4), (3667, 0x60000000),
                (3668, 0x40000000), (3669, 0x611ffbb4)])))
      (.node
        (.node
          (.leaf [(3670, 0x20), (3671, 0x600200bc), (3672, 0x0), (3673, 0x611fffb4),
                (3674, 0x60007a44)])
          (.leaf [(3689, 0x60014e78), (3690, 0x603db000), (3691, 0x3f), (3692, 0x2),
                (3693, 0x611ffef5), (3694, 0x60014128)]))
        (.node
          (.leaf [(3695, 0x611ffc94), (3696, 0xa4ff9f), (3697, 0x600200bc), (3698, 0x60005434),
                (3749, 0x6a528e7d)])
          (.leaf [(3750, 0x3f28ca33), (3751, 0x166cfef1), (3752, 0xb66f2aef), (3753, 0xb8b55c6f),
                (3754, 0x4ae2aa33), (3755, 0x9744d1a2)]))))
    (.node
      (.node
        (.node
          (.leaf [(3756, 0x9b6f1c29), (3757, 0xaa24c2a1), (3758, 0xdafdef1c), (3759, 0xdd19ef4a),
                (3760, 0x1af96af5)])
          (.leaf [(3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3), (3764, 0xad464e5a),
                (3765, 0xc73b619a), (3766, 0xa9e956cf)]))
        (.node
          (.leaf [(3767, 0x1a65baf7), (3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9),
                (3771, 0x2c29592)])
          (.leaf [(3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c),
                (3776, 0xd18d94ca), (3805, 0x8)])))
      (.node
        (.node
          (.leaf [(3819, 0x64a4ff9f), (3820, 0x6), (3873, 0x600200e0), (3874, 0x6002014c),
                (3875, 0x1)])
          (.leaf [(3876, 0x4), (3880, 0x200), (3881, 0x10a), (3882, 0x0), (3883, 0x200),
                (3884, 0x10b)]))
        (.node
          (.leaf [(3885, 0x0), (3886, 0x200), (3887, 0x10c), (3888, 0x0), (4029, 0x200)])
          (.leaf [(4030, 0x109), (4031, 0x0), (4077, 0x4), (4078, 0x603e0000), (4080, 0x603dc000),
                (4081, 0x2000)])))))
@[expose] public def p2G0Snap : FState :=
  mkFSnapTree 0x60007d36 1687623 p2G0Regs p2G0Lo p2G0Hi

@[expose] public def p2G1Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60007994), (2, 0x611ff96c), (5, 0x0), (6, 0x60013df4), (7, 0x0),
            (8, 0x611fffb4), (9, 0x0)])
      (.leaf [(10, 0x10a), (11, 0x20), (12, 0x0), (13, 0x0), (14, 0x611ffef4), (15, 0x600200e0),
            (16, 0x20)]))
    (.node
      (.leaf [(17, 0x2), (18, 0x600200e0), (19, 0x20), (20, 0x611ffbb4), (21, 0x40000000),
            (22, 0x60000000), (23, 0x611ffef4)])
      (.leaf [(24, 0x4), (25, 0x7), (26, 0x611ffbc0), (27, 0x0), (28, 0x611ffa31), (29, 0x0),
            (30, 0x28000000), (31, 0x9)])))
@[expose] public def p2G1Lo : FChunks (Nat × Nat) :=
  (.leaf [(1, 0x1), (2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
        (6144, 0x40000), (6145, 0x0)])
@[expose] public def p2G1Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c), (3689, 0x60014e78),
              (3690, 0x603db000), (3691, 0x3f), (3692, 0x2)])
        (.leaf [(3693, 0x611ffef5), (3694, 0x60014128), (3695, 0x611ffc94), (3696, 0x64a4ff),
              (3697, 0x600200e0), (3698, 0x60005434), (3749, 0x6a528e7d), (3750, 0x3f28ca33)]))
      (.node
        (.leaf [(3751, 0x166cfef1), (3752, 0xb66f2aef), (3753, 0xb8b55c6f), (3754, 0x4ae2aa33),
              (3755, 0x9744d1a2), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1)])
        (.leaf [(3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2),
              (3762, 0xcbd197a4), (3763, 0x83e44ad3), (3764, 0xad464e5a), (3765, 0xc73b619a)])))
    (.node
      (.node
        (.leaf [(3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82), (3769, 0x20f52ebe),
              (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb)])
        (.leaf [(3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca),
              (3805, 0x8), (3819, 0x664a4ff), (3820, 0x0), (3873, 0x60020104)]))
      (.node
        (.leaf [(3874, 0x6002014c), (3875, 0x2), (3876, 0x4), (3883, 0x200), (3884, 0x10b),
              (3885, 0x0), (3886, 0x200), (3887, 0x10c)])
        (.leaf [(3888, 0x0), (4029, 0x200), (4030, 0x10a), (4031, 0x0), (4077, 0x4),
              (4078, 0x603e0000), (4080, 0x603dc000), (4081, 0x2000)]))))
@[expose] public def p2G1Snap : FState :=
  mkFSnapTree 0x60007a1a 1690687 p2G1Regs p2G1Lo p2G1Hi

@[expose] public def p2G2Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60007c68), (2, 0x611ff8cc), (5, 0x0), (6, 0x60013df4), (7, 0x0),
            (8, 0x60020100), (9, 0x3e2160)])
      (.leaf [(10, 0x3), (11, 0x60014d98), (12, 0x20), (13, 0x3), (14, 0x79), (15, 0x8828314e),
            (16, 0x0)]))
    (.node
      (.leaf [(17, 0x20), (18, 0x600200e0), (19, 0x20), (20, 0x1f), (21, 0x60000000), (22, 0x2),
            (23, 0x40000000)])
      (.leaf [(24, 0x60000000), (25, 0x20), (26, 0x0), (27, 0x20), (28, 0x611ffa31), (29, 0x0),
            (30, 0x28000000), (31, 0x611ff934)])))
@[expose] public def p2G2Lo : FChunks (Nat × Nat) :=
  (.leaf [(1, 0x1), (2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
        (6144, 0x40000), (6145, 0x0)])
@[expose] public def p2G2Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c), (3641, 0x0),
                (3647, 0x0)])
          (.leaf [(3648, 0x2), (3649, 0x611ff900), (3650, 0x6000da40), (3651, 0x60014d98),
                (3652, 0x6000da40)]))
        (.node
          (.leaf [(3653, 0x6001557c), (3657, 0x0), (3662, 0x0), (3663, 0x611ffbc0), (3664, 0x7)])
          (.leaf [(3665, 0x4), (3666, 0x611ffef4), (3667, 0x60000000), (3668, 0x40000000),
                (3669, 0x611ffbb4)])))
      (.node
        (.node
          (.leaf [(3670, 0x20), (3671, 0x600200e0), (3672, 0x0), (3673, 0x611fffb4),
                (3674, 0x60007a44)])
          (.leaf [(3689, 0x60014e78), (3690, 0x603db000), (3691, 0x3f), (3692, 0x2),
                (3693, 0x611ffef5)]))
        (.node
          (.leaf [(3694, 0x60014128), (3695, 0x611ffc94), (3696, 0x64a4ff), (3697, 0x600200e0),
                (3698, 0x60005434)])
          (.leaf [(3749, 0x6a528e7d), (3750, 0x3f28ca33), (3751, 0x166cfef1), (3752, 0xb66f2aef),
                (3753, 0xb8b55c6f), (3754, 0x4ae2aa33)]))))
    (.node
      (.node
        (.node
          (.leaf [(3755, 0x9744d1a2), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1), (3758, 0xdafdef1c),
                (3759, 0xdd19ef4a)])
          (.leaf [(3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3),
                (3764, 0xad464e5a)]))
        (.node
          (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82),
                (3769, 0x20f52ebe)])
          (.leaf [(3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1),
                (3774, 0xdb97110a), (3775, 0xe141610c)])))
      (.node
        (.node
          (.leaf [(3776, 0xd18d94ca), (3805, 0x8), (3819, 0x664a4ff), (3820, 0x0),
                (3873, 0x60020104)])
          (.leaf [(3874, 0x6002014c), (3875, 0x2), (3876, 0x4), (3883, 0x200), (3884, 0x10b)]))
        (.node
          (.leaf [(3885, 0x0), (3886, 0x200), (3887, 0x10c), (3888, 0x0), (4029, 0x200)])
          (.leaf [(4030, 0x10a), (4031, 0x0), (4077, 0x4), (4078, 0x603e0000), (4080, 0x603dc000),
                (4081, 0x2000)])))))
@[expose] public def p2G2Snap : FState :=
  mkFSnapTree 0x60007c96 1691613 p2G2Regs p2G2Lo p2G2Hi

@[expose] public def p2G3Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60007a44), (2, 0x611ff8cc), (5, 0x0), (6, 0x60013df4), (7, 0x0),
            (8, 0x611fffb4), (9, 0x0)])
      (.leaf [(10, 0x20), (11, 0x60000000), (12, 0x3e2160), (13, 0x611ff914), (14, 0x603e2160),
            (15, 0x60020104), (16, 0x20)]))
    (.node
      (.leaf [(17, 0x2), (18, 0x0), (19, 0x20), (20, 0x611ffbb4), (21, 0x40000000),
            (22, 0x60000000), (23, 0x40000000)])
      (.leaf [(24, 0x60000000), (25, 0x0), (26, 0x611ffbc0), (27, 0x0), (28, 0x611ffa31), (29, 0x0),
            (30, 0x28000000), (31, 0x9)])))
@[expose] public def p2G3Lo : FChunks (Nat × Nat) :=
  (.leaf [(1, 0x1), (2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
        (6144, 0x40000), (6145, 0x0)])
@[expose] public def p2G3Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c), (3645, 0x20)])
          (.leaf [(3646, 0x60020104), (3662, 0x0), (3663, 0x611ffbc0), (3664, 0x7), (3665, 0x4)]))
        (.node
          (.leaf [(3666, 0x611ffef4), (3667, 0x60000000), (3668, 0x40000000), (3669, 0x611ffbb4)])
          (.leaf [(3670, 0x20), (3671, 0x60020104), (3672, 0x0), (3673, 0x611fffb4),
                (3674, 0x60007a44)])))
      (.node
        (.node
          (.leaf [(3689, 0x60014e78), (3690, 0x603db000), (3691, 0x3f), (3692, 0x2)])
          (.leaf [(3693, 0x611ffef5), (3694, 0x60014128), (3695, 0x611ffc94), (3696, 0x664a4),
                (3697, 0x60020104)]))
        (.node
          (.leaf [(3698, 0x60005434), (3749, 0x6a528e7d), (3750, 0x3f28ca33), (3751, 0x166cfef1)])
          (.leaf [(3752, 0xb66f2aef), (3753, 0xb8b55c6f), (3754, 0x4ae2aa33), (3755, 0x9744d1a2),
                (3756, 0x9b6f1c29)]))))
    (.node
      (.node
        (.node
          (.leaf [(3757, 0xaa24c2a1), (3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5)])
          (.leaf [(3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3), (3764, 0xad464e5a),
                (3765, 0xc73b619a)]))
        (.node
          (.leaf [(3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82), (3769, 0x20f52ebe)])
          (.leaf [(3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1),
                (3774, 0xdb97110a)])))
      (.node
        (.node
          (.leaf [(3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x8), (3819, 0x664a4)])
          (.leaf [(3820, 0x0), (3873, 0x60020128), (3874, 0x6002014c), (3875, 0x3), (3876, 0x4)]))
        (.node
          (.leaf [(3886, 0x200), (3887, 0x10c), (3888, 0x0), (4029, 0x200), (4030, 0x10b)])
          (.leaf [(4031, 0x0), (4077, 0x4), (4078, 0x603e0000), (4080, 0x603dc000),
                (4081, 0x2000)])))))
@[expose] public def p2G3Snap : FState :=
  mkFSnapTree 0x60007b8c 1694922 p2G3Regs p2G3Lo p2G3Hi

@[expose] public def p2G4Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60007c68), (2, 0x611ff8cc), (5, 0x0), (6, 0x60013df4), (7, 0x0),
            (8, 0x60020124), (9, 0x3e2180)])
      (.leaf [(10, 0x3), (11, 0x60014d98), (12, 0x20), (13, 0x3), (14, 0x80), (15, 0xa7782040),
            (16, 0x0)]))
    (.node
      (.leaf [(17, 0x20), (18, 0x60020104), (19, 0x20), (20, 0x1f), (21, 0x60000000), (22, 0x2),
            (23, 0x40000000)])
      (.leaf [(24, 0x60000000), (25, 0x20), (26, 0x0), (27, 0x20), (28, 0x611ffa31), (29, 0x0),
            (30, 0x28000000), (31, 0x611ff934)])))
@[expose] public def p2G4Lo : FChunks (Nat × Nat) :=
  (.leaf [(1, 0x1), (2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
        (6144, 0x40000), (6145, 0x0)])
@[expose] public def p2G4Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c), (3641, 0x0),
                (3647, 0x0)])
          (.leaf [(3648, 0x2), (3649, 0x611ff900), (3650, 0x6000da40), (3651, 0x60014d98),
                (3652, 0x6000da40)]))
        (.node
          (.leaf [(3653, 0x6001557c), (3657, 0x0), (3662, 0x0), (3663, 0x611ffbc0), (3664, 0x7)])
          (.leaf [(3665, 0x4), (3666, 0x611ffef4), (3667, 0x60000000), (3668, 0x40000000),
                (3669, 0x611ffbb4)])))
      (.node
        (.node
          (.leaf [(3670, 0x20), (3671, 0x60020104), (3672, 0x0), (3673, 0x611fffb4),
                (3674, 0x60007a44)])
          (.leaf [(3689, 0x60014e78), (3690, 0x603db000), (3691, 0x3f), (3692, 0x2),
                (3693, 0x611ffef5)]))
        (.node
          (.leaf [(3694, 0x60014128), (3695, 0x611ffc94), (3696, 0x664a4), (3697, 0x60020104),
                (3698, 0x60005434)])
          (.leaf [(3749, 0x6a528e7d), (3750, 0x3f28ca33), (3751, 0x166cfef1), (3752, 0xb66f2aef),
                (3753, 0xb8b55c6f)]))))
    (.node
      (.node
        (.node
          (.leaf [(3754, 0x4ae2aa33), (3755, 0x9744d1a2), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1),
                (3758, 0xdafdef1c)])
          (.leaf [(3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4),
                (3763, 0x83e44ad3)]))
        (.node
          (.leaf [(3764, 0xad464e5a), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7),
                (3768, 0xf7eeaf82)])
          (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb),
                (3773, 0x2445c3e1)])))
      (.node
        (.node
          (.leaf [(3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x8),
                (3819, 0x664a4)])
          (.leaf [(3820, 0x0), (3873, 0x60020128), (3874, 0x6002014c), (3875, 0x3), (3876, 0x4)]))
        (.node
          (.leaf [(3886, 0x200), (3887, 0x10c), (3888, 0x0), (4029, 0x200), (4030, 0x10b)])
          (.leaf [(4031, 0x0), (4077, 0x4), (4078, 0x603e0000), (4080, 0x603dc000),
                (4081, 0x2000)])))))
@[expose] public def p2G4Snap : FState :=
  mkFSnapTree 0x60007c96 1695793 p2G4Regs p2G4Lo p2G4Hi

@[expose] public def p2G5Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60007a44), (2, 0x611ff8cc), (5, 0x0), (6, 0x60013df4), (7, 0x0),
            (8, 0x611fffb4), (9, 0x0)])
      (.leaf [(10, 0x20), (11, 0x60000000), (12, 0x3e2180), (13, 0x611ff914), (14, 0x603e2180),
            (15, 0x60020128), (16, 0x20)]))
    (.node
      (.leaf [(17, 0x2), (18, 0x0), (19, 0x20), (20, 0x611ffbb4), (21, 0x40000000),
            (22, 0x60000000), (23, 0x40000000)])
      (.leaf [(24, 0x60000000), (25, 0x0), (26, 0x611ffbc0), (27, 0x0), (28, 0x611ffa31), (29, 0x0),
            (30, 0x28000000), (31, 0x9)])))
@[expose] public def p2G5Lo : FChunks (Nat × Nat) :=
  (.leaf [(1, 0x1), (2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
        (6144, 0x40000), (6145, 0x0)])
@[expose] public def p2G5Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c), (3645, 0x20),
              (3646, 0x60020128), (3662, 0x0), (3663, 0x611ffbc0)])
        (.leaf [(3664, 0x7), (3665, 0x4), (3666, 0x611ffef4), (3667, 0x60000000),
              (3668, 0x40000000), (3669, 0x611ffbb4), (3670, 0x20), (3671, 0x60020128)]))
      (.node
        (.leaf [(3672, 0x0), (3673, 0x611fffb4), (3674, 0x60007a44), (3689, 0x60014e78),
              (3690, 0x603db000), (3691, 0x3f), (3692, 0x2)])
        (.leaf [(3693, 0x611ffef5), (3694, 0x60014128), (3695, 0x611ffc94), (3696, 0x664),
              (3697, 0x60020128), (3698, 0x60005434), (3749, 0x6a528e7d), (3750, 0x3f28ca33)])))
    (.node
      (.node
        (.leaf [(3751, 0x166cfef1), (3752, 0xb66f2aef), (3753, 0xb8b55c6f), (3754, 0x4ae2aa33),
              (3755, 0x9744d1a2), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1)])
        (.leaf [(3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2),
              (3762, 0xcbd197a4), (3763, 0x83e44ad3), (3764, 0xad464e5a), (3765, 0xc73b619a)]))
      (.node
        (.leaf [(3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82), (3769, 0x20f52ebe),
              (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1)])
        (.leaf [(3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x8),
              (3819, 0x664), (3820, 0x0), (3873, 0x6002014c), (3874, 0x6002014c)]))))
@[expose] public def p2G5Snap : FState :=
  mkFSnapTree 0x60007b8c 1698829 p2G5Regs p2G5Lo p2G5Hi

@[expose] public def p2G6Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60007c68), (2, 0x611ff8cc), (5, 0x0), (6, 0x60013df4), (7, 0x0),
            (8, 0x60020148), (9, 0x3e21a0)])
      (.leaf [(10, 0x3), (11, 0x60014d98), (12, 0x20), (13, 0x3), (14, 0x1c), (15, 0xbb583fdf),
            (16, 0x0)]))
    (.node
      (.leaf [(17, 0x20), (18, 0x60020128), (19, 0x20), (20, 0x1f), (21, 0x60000000), (22, 0x2),
            (23, 0x40000000)])
      (.leaf [(24, 0x60000000), (25, 0x20), (26, 0x0), (27, 0x20), (28, 0x611ffa31), (29, 0x0),
            (30, 0x28000000), (31, 0x611ff934)])))
@[expose] public def p2G6Lo : FChunks (Nat × Nat) :=
  (.leaf [(1, 0x1), (2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000),
        (6144, 0x40000), (6145, 0x0)])
@[expose] public def p2G6Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c), (3641, 0x0),
              (3647, 0x0), (3648, 0x2), (3649, 0x611ff900), (3650, 0x6000da40)])
        (.node
          (.leaf [(3651, 0x60014d98), (3652, 0x6000da40), (3653, 0x6001557c), (3657, 0x0)])
          (.leaf [(3662, 0x0), (3663, 0x611ffbc0), (3664, 0x7), (3665, 0x4), (3666, 0x611ffef4)])))
      (.node
        (.leaf [(3667, 0x60000000), (3668, 0x40000000), (3669, 0x611ffbb4), (3670, 0x20),
              (3671, 0x60020128), (3672, 0x0), (3673, 0x611fffb4), (3674, 0x60007a44)])
        (.node
          (.leaf [(3689, 0x60014e78), (3690, 0x603db000), (3691, 0x3f), (3692, 0x2)])
          (.leaf [(3693, 0x611ffef5), (3694, 0x60014128), (3695, 0x611ffc94), (3696, 0x664),
                (3697, 0x60020128)]))))
    (.node
      (.node
        (.leaf [(3698, 0x60005434), (3749, 0x6a528e7d), (3750, 0x3f28ca33), (3751, 0x166cfef1),
              (3752, 0xb66f2aef), (3753, 0xb8b55c6f), (3754, 0x4ae2aa33), (3755, 0x9744d1a2)])
        (.node
          (.leaf [(3756, 0x9b6f1c29), (3757, 0xaa24c2a1), (3758, 0xdafdef1c), (3759, 0xdd19ef4a)])
          (.leaf [(3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3),
                (3764, 0xad464e5a)])))
      (.node
        (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82),
              (3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb)])
        (.node
          (.leaf [(3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca)])
          (.leaf [(3805, 0x8), (3819, 0x664), (3820, 0x0), (3873, 0x6002014c),
                (3874, 0x6002014c)])))))
@[expose] public def p2G6Snap : FState :=
  mkFSnapTree 0x60007c96 1699700 p2G6Regs p2G6Lo p2G6Hi

@[expose] public def p2G7Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x600054a2), (2, 0x611ff9cc), (5, 0x0), (6, 0x60015bd1), (7, 0x0), (8, 0x0),
            (9, 0x0)])
      (.leaf [(10, 0x4), (11, 0x0), (12, 0x0), (13, 0x5a), (14, 0x30000), (15, 0x40040000),
            (16, 0x611ff894)]))
    (.node
      (.leaf [(17, 0x2), (18, 0x611ffc94), (19, 0x60014128), (20, 0x611ffef5), (21, 0x2),
            (22, 0x3f), (23, 0x603db000)])
      (.leaf [(24, 0x60014e78), (25, 0x7), (26, 0x611ffbc0), (27, 0x0), (28, 0x611ffa31), (29, 0x0),
            (30, 0x28000000), (31, 0x9)])))
@[expose] public def p2G7Lo : FChunks (Nat × Nat) :=
  (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000), (6144, 0x40000),
        (6145, 0x0)])
@[expose] public def p2G7Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(3548, 0xb0380bf5), (3581, 0x67df33da), (3582, 0xa876ac9c), (3705, 0x1)])
        (.leaf [(3750, 0x3f28ca33), (3751, 0x166cfef1), (3752, 0xb66f2aef), (3753, 0xb8b55c6f),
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
        (.leaf [(3805, 0x9), (3819, 0x664), (3820, 0x0), (4046, 0x2), (4047, 0x611ffbc0)]))))
@[expose] public def p2G7Snap : FState :=
  mkFSnapTree 0x60005526 1702232 p2G7Regs p2G7Lo p2G7Hi

@[expose] public def p2G8Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x6000ad70), (2, 0x611ff42c), (5, 0x60014d90), (6, 0x60013df4), (7, 0x0),
            (8, 0x0), (9, 0x6cfef1)])
      (.leaf [(10, 0x611ff83c), (11, 0x611ff954), (12, 0x0), (13, 0x611ff974), (14, 0x611ff974),
            (15, 0x3a5209a4), (16, 0x0)]))
    (.node
      (.leaf [(17, 0x20), (18, 0x611ffc84), (19, 0x611ffa74), (20, 0x3f), (21, 0x60000000),
            (22, 0x7c), (23, 0xe0)])
      (.leaf [(24, 0x611ff9ec), (25, 0x1), (26, 0x603da000), (27, 0x600000bc), (28, 0x611ffa31),
            (29, 0x0), (30, 0x28000000), (31, 0x611ff974)])))
@[expose] public def p2G8Lo : FChunks (Nat × Nat) :=
  (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000), (6144, 0x40000),
        (6145, 0x0)])
@[expose] public def p2G8Hi : FChunks (Nat × Nat) :=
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
@[expose] public def p2G8Snap : FState :=
  mkFSnapTree 0x60011232 1704554 p2G8Regs p2G8Lo p2G8Hi

@[expose] public def sc1PreEndFSnap : FState := p2G8Snap


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
