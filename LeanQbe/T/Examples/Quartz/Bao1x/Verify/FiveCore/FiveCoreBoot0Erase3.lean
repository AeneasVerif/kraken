/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0CuHelper
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Phase 3 Tail: `RustEntryBootRun` + `EraseSecretsRun` + `jump_to(BOOT1_START)`
(`FiveCoreBoot0Erase3`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`, zero `maxRecDepth`/`maxHeartbeats`):
Executes all `145,684` real instructions from `stValRet` (`0x6000_5c2a`) through anti-glitch
complement guard, `Coreuser::set`, `Reram::new`, `AORAM` zeroize, all `16` `erase_check` loops,
`OWC #85` developer-mode gate, `skip_disable`, and `jump_to(BOOT1_START)` (`0x6002_0000`) under
**any** `env` with `EnvNonDigestEq env fiveCoreBaseEnv`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public def erase3StartRegs : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x611ff9cc), (8, 0x0), (9, 0x83e44a), (18, 0x2), (19, 0x60014e40),
          (20, 0x60014128)])
    (.leaf [(21, 0x611ffbd4), (22, 0x611ffbf4), (23, 0x603db000), (24, 0x611ffef8), (25, 0x3f),
          (26, 0x40040000), (27, 0x60000808)]))
@[expose] public def erase3StartLo : FChunks (Nat × Nat) :=
  (.leaf [])
@[expose] public def erase3StartHi : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(3445, 0x82426174), (3447, 0x2e3571d8), (3705, 0x1), (3773, 0x2445c3e1),
          (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x20)])
    (.node
      (.leaf [(3819, 0x4761dffb), (3820, 0x0), (4029, 0x0), (4030, 0x3)])
      (.leaf [(4031, 0xfffffffc), (4032, 0x20766564), (4033, 0x40746564), (4046, 0x2),
            (4047, 0x611ffbc0)])))
@[expose] public def erase3StartSnap : FState :=
  mkFSnapTree 0x60005c2a 0 erase3StartRegs erase3StartLo erase3StartHi

private def e3AfterCuEnRegs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60008168), (2, 0x611ff5cc), (5, 0xe0002000), (6, 0x60013df4), (7, 0xc),
            (8, 0x0), (9, 0x611ff614)])
      (.leaf [(10, 0xe0002010), (11, 0x611ff908), (12, 0x0), (13, 0x0), (14, 0x0), (15, 0x3),
            (16, 0x611ff614)]))
    (.node
      (.leaf [(17, 0x60014644), (18, 0x611ff92c), (19, 0x8), (20, 0x20766564), (21, 0x611ffbd4),
            (22, 0x611ffbf4), (23, 0x611ff9ec)])
      (.leaf [(24, 0x611ffef8), (25, 0x3f), (26, 0x40040000), (27, 0x60000808), (28, 0xe),
            (29, 0x40000), (31, 0x611ff900)])))
private def e3AfterCuEnLo : FChunks (Nat × Nat) :=
  (.leaf [])
private def e3AfterCuEnHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(3634, 0xff), (3635, 0x10), (3650, 0x40746564), (3651, 0x2), (3652, 0xfffffffc),
            (3653, 0x0), (3654, 0x600097be)])
      (.leaf [(3657, 0x611fff34), (3686, 0x60000808), (3687, 0x40040000), (3688, 0x3f),
            (3689, 0x611ffef8), (3690, 0x603db000), (3691, 0x611ffbf4), (3692, 0x611ffbd4)]))
    (.node
      (.leaf [(3693, 0x20766564), (3694, 0x40746564), (3695, 0x2), (3696, 0xfffffffc), (3697, 0x0),
            (3698, 0x600068f8), (3705, 0x1), (3773, 0x2445c3e1)])
      (.leaf [(3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x20),
            (3819, 0x4761dffb), (3820, 0x0), (4046, 0x2), (4047, 0x611ffbc0)])))
private def e3AfterCuEnSnap : FState :=
  mkFSnapTree 0x600081da 1335 e3AfterCuEnRegs e3AfterCuEnLo e3AfterCuEnHi

private def e3PreLoopsRegs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x600098a8), (2, 0x611ff91c), (5, 0xe0002000), (6, 0x60013df4), (7, 0xc),
            (8, 0x4761df), (9, 0xfffffffc)])
      (.leaf [(10, 0x50300000), (11, 0x0), (12, 0x0), (13, 0x50300020), (14, 0x50300020), (15, 0x0),
            (16, 0x0)]))
    (.node
      (.leaf [(17, 0x60014644), (18, 0x2), (19, 0x40746564), (20, 0x611ffa74), (21, 0x611ffbd4),
            (22, 0x611ffbf4), (23, 0x611ff9ec)])
      (.leaf [(24, 0x611ffef8), (25, 0x3f), (26, 0x40040000), (27, 0x60000808), (28, 0xe),
            (29, 0x40000), (31, 0x611ff900)])))
private def e3PreLoopsLo : FChunks (Nat × Nat) :=
  (.leaf [])
private def e3PreLoopsHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(3634, 0xff), (3635, 0x10), (3657, 0x611fff34), (3660, 0x4), (3661, 0x603e0000),
            (3662, 0x10000), (3663, 0x603dc000)])
      (.leaf [(3664, 0x2000), (3686, 0x60000808), (3687, 0x40040000), (3688, 0x3f),
            (3689, 0x611ffef8), (3690, 0x603db000), (3691, 0x611ffbf4), (3692, 0x611ffbd4)]))
    (.node
      (.leaf [(3693, 0x20766564), (3694, 0x40746564), (3695, 0x2), (3696, 0xfffffffc), (3697, 0x0),
            (3698, 0x600068f8), (3705, 0x1), (3773, 0x2445c3e1)])
      (.leaf [(3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x20),
            (3819, 0x4761df), (3820, 0x0), (4046, 0x2), (4047, 0x611ffbc0)])))
private def e3PreLoopsSnap : FState :=
  mkFSnapTree 0x600098a8 2178 e3PreLoopsRegs e3PreLoopsLo e3PreLoopsHi

private def e3PostL0Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60009be0), (2, 0x611ff91c), (5, 0xe0002000), (6, 0x60013df4), (7, 0xc),
            (8, 0x603dc000), (9, 0x47)])
      (.leaf [(10, 0x603e20a0), (11, 0x0), (12, 0x3), (13, 0x20a0), (14, 0x3), (15, 0x0),
            (16, 0x0)]))
    (.node
      (.leaf [(17, 0x60014644), (18, 0x3), (19, 0x0), (20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0),
            (23, 0x611ff9ec)])
      (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954), (28, 0xe),
            (29, 0x40000), (31, 0x611ff900)])))
private def e3PostL0Lo : FChunks (Nat × Nat) :=
  (.leaf [])
private def e3PostL0Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(3634, 0xff), (3635, 0x10), (3657, 0x611fff34), (3660, 0x4), (3661, 0x603e0000),
            (3662, 0x10000), (3663, 0x603dc000), (3664, 0x2000)])
      (.leaf [(3665, 0x60015a80), (3666, 0x0), (3686, 0x60000808), (3687, 0x40040000), (3688, 0x3f),
            (3689, 0x611ffef8), (3690, 0x603db000), (3691, 0x611ffbf4)]))
    (.node
      (.leaf [(3692, 0x611ffbd4), (3693, 0x20766564), (3694, 0x40746564), (3695, 0x2),
            (3696, 0xfffffffc), (3697, 0x0), (3698, 0x600068f8), (3705, 0x1)])
      (.node
        (.leaf [(3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca)])
        (.leaf [(3805, 0x20), (3819, 0x47), (3820, 0x0), (4046, 0x2), (4047, 0x611ffbc0)]))))
private def e3PostL0Snap : FState :=
  mkFSnapTree 0x60009c3c 3611 e3PostL0Regs e3PostL0Lo e3PostL0Hi

private def e3PostL1Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60009be0), (2, 0x611ff91c), (5, 0xe0002000), (6, 0x60015bd1), (7, 0xc),
            (8, 0x603dc000), (9, 0x2445c3)])
      (.leaf [(10, 0x603e2060), (11, 0x0), (12, 0x3), (13, 0x2060), (14, 0x3), (15, 0x60007498),
            (16, 0x611ff8e4)]))
    (.node
      (.leaf [(17, 0x1), (18, 0x3), (19, 0xc), (20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0),
            (23, 0x611ff9ec)])
      (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954), (28, 0xe), (29, 0x2),
            (31, 0x9)])))
private def e3PostL1Lo : FChunks (Nat × Nat) :=
  (.leaf [])
private def e3PostL1Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(3634, 0x310000ff), (3635, 0x31000003), (3657, 0x611fff34), (3660, 0x4),
            (3661, 0x603e0000), (3662, 0x10000), (3663, 0x603dc000)])
      (.leaf [(3664, 0x2000), (3665, 0x60015a8c), (3666, 0x0), (3686, 0x60000808),
            (3687, 0x40040000), (3688, 0x3f), (3689, 0x611ffef8), (3690, 0x603db000)]))
    (.node
      (.leaf [(3691, 0x611ffbf4), (3692, 0x611ffbd4), (3693, 0x20766564), (3694, 0x40746564),
            (3695, 0x2), (3696, 0xfffffffc), (3697, 0x0), (3698, 0x600068f8)])
      (.leaf [(3705, 0x1), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x22), (3819, 0xa2445c3),
            (3820, 0xdb9711), (4046, 0x2), (4047, 0x611ffbc0)])))
private def e3PostL1Snap : FState :=
  mkFSnapTree 0x60009c3c 5538 e3PostL1Regs e3PostL1Lo e3PostL1Hi

private def e3PostL2Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60009be0), (2, 0x611ff91c), (5, 0xe0002000), (6, 0x60015bd1), (7, 0xc),
            (8, 0x603dc000), (9, 0x110a24)])
      (.leaf [(10, 0x603e2040), (11, 0x0), (12, 0x3), (13, 0x2040), (14, 0x3), (15, 0x60007498),
            (16, 0x611ff8e4)]))
    (.node
      (.leaf [(17, 0x1), (18, 0x3), (19, 0x18), (20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0),
            (23, 0x611ff9ec)])
      (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954), (28, 0xe), (29, 0x2),
            (31, 0x9)])))
private def e3PostL2Lo : FChunks (Nat × Nat) :=
  (.leaf [])
private def e3PostL2Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(3634, 0x310000ff), (3635, 0x31000003), (3657, 0x611fff34), (3660, 0x4),
            (3661, 0x603e0000), (3662, 0x10000), (3663, 0x603dc000)])
      (.leaf [(3664, 0x2000), (3665, 0x60015a98), (3666, 0x0), (3686, 0x60000808),
            (3687, 0x40040000), (3688, 0x3f), (3689, 0x611ffef8), (3690, 0x603db000)]))
    (.node
      (.leaf [(3691, 0x611ffbf4), (3692, 0x611ffbd4), (3693, 0x20766564), (3694, 0x40746564),
            (3695, 0x2), (3696, 0xfffffffc), (3697, 0x0), (3698, 0x600068f8)])
      (.leaf [(3705, 0x1), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x22), (3819, 0x97110a24),
            (3820, 0xdb), (4046, 0x2), (4047, 0x611ffbc0)])))
private def e3PostL2Snap : FState :=
  mkFSnapTree 0x60009c3c 7359 e3PostL2Regs e3PostL2Lo e3PostL2Hi

private def e3PostL3Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60009be0), (2, 0x611ff91c), (5, 0xe0002000), (6, 0x60015bd1), (7, 0xc),
            (8, 0x603dc000), (9, 0xdb9711)])
      (.leaf [(10, 0x603e2020), (11, 0x0), (12, 0x3), (13, 0x2020), (14, 0x3), (15, 0x60007498),
            (16, 0x611ff8e4)]))
    (.node
      (.leaf [(17, 0x1), (18, 0x3), (19, 0x24), (20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0),
            (23, 0x611ff9ec)])
      (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954), (28, 0xe), (29, 0x2),
            (31, 0x9)])))
private def e3PostL3Lo : FChunks (Nat × Nat) :=
  (.leaf [])
private def e3PostL3Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(3634, 0x310000ff), (3635, 0x31000003), (3657, 0x611fff34), (3660, 0x4),
            (3661, 0x603e0000), (3662, 0x10000), (3663, 0x603dc000)])
      (.leaf [(3664, 0x2000), (3665, 0x60015aa4), (3666, 0x0), (3686, 0x60000808),
            (3687, 0x40040000), (3688, 0x3f), (3689, 0x611ffef8), (3690, 0x603db000)]))
    (.node
      (.leaf [(3691, 0x611ffbf4), (3692, 0x611ffbd4), (3693, 0x20766564), (3694, 0x40746564),
            (3695, 0x2), (3696, 0xfffffffc), (3697, 0x0), (3698, 0x600068f8)])
      (.leaf [(3705, 0x1), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x22), (3819, 0xdb9711),
            (3820, 0x0), (4046, 0x2), (4047, 0x611ffbc0)])))
private def e3PostL3Snap : FState :=
  mkFSnapTree 0x60009c3c 8526 e3PostL3Regs e3PostL3Lo e3PostL3Hi

private def e3PostL4Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60009be0), (2, 0x611ff91c), (5, 0xe0002000), (6, 0x60015bd1), (7, 0xc),
            (8, 0x603dc000), (9, 0xdb)])
      (.leaf [(10, 0x603e1000), (11, 0x0), (12, 0x3), (13, 0x100), (14, 0x1000), (15, 0x60007498),
            (16, 0x611ff8e4)]))
    (.node
      (.leaf [(17, 0x1), (18, 0x3), (19, 0x30), (20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0),
            (23, 0x611ff9ec)])
      (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954), (28, 0xe), (29, 0x2),
            (31, 0x9)])))
private def e3PostL4Lo : FChunks (Nat × Nat) :=
  (.leaf [])
private def e3PostL4Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(3634, 0x310000ff), (3635, 0x31000003), (3657, 0x611fff34), (3660, 0x4),
            (3661, 0x603e0000), (3662, 0x10000), (3663, 0x603dc000)])
      (.leaf [(3664, 0x2000), (3665, 0x60015ab0), (3666, 0x0), (3686, 0x60000808),
            (3687, 0x40040000), (3688, 0x3f), (3689, 0x611ffef8), (3690, 0x603db000)]))
    (.node
      (.leaf [(3691, 0x611ffbf4), (3692, 0x611ffbd4), (3693, 0x20766564), (3694, 0x40746564),
            (3695, 0x2), (3696, 0xfffffffc), (3697, 0x0), (3698, 0x600068f8)])
      (.leaf [(3705, 0x1), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x22), (3819, 0xdb),
            (3820, 0x0), (4046, 0x2), (4047, 0x611ffbc0)])))
private def e3PostL4Snap : FState :=
  mkFSnapTree 0x60009c3c 50785 e3PostL4Regs e3PostL4Lo e3PostL4Hi

private def e3PostL5Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60009be0), (2, 0x611ff91c), (5, 0xe0002000), (6, 0x60015bd1), (7, 0xc),
            (8, 0x603dc000), (9, 0xe14161)])
      (.leaf [(10, 0x603f0000), (11, 0x0), (12, 0x3), (13, 0xf000), (14, 0x10000), (15, 0x60007498),
            (16, 0x611ff8e4)]))
    (.node
      (.leaf [(17, 0x78), (18, 0x3), (19, 0x3c), (20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0),
            (23, 0x611ff9ec)])
      (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954), (28, 0xe), (29, 0x2),
            (31, 0x7)])))
private def e3PostL5Lo : FChunks (Nat × Nat) :=
  (.leaf [])
private def e3PostL5Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(3634, 0x310000ff), (3635, 0x30323103), (3657, 0x611fff34), (3660, 0x4),
            (3661, 0x603e0000), (3662, 0x10000), (3663, 0x603dc000)])
      (.leaf [(3664, 0x2000), (3665, 0x60015abc), (3666, 0x0), (3686, 0x60000808),
            (3687, 0x40040000), (3688, 0x3f), (3689, 0x611ffef8)]))
    (.node
      (.leaf [(3690, 0x603db000), (3691, 0x611ffbf4), (3692, 0x611ffbd4), (3693, 0x20766564),
            (3694, 0x40746564), (3695, 0x2), (3696, 0xfffffffc)])
      (.leaf [(3697, 0x0), (3698, 0x600068f8), (3705, 0x1), (3819, 0xcae14161), (3820, 0xd18d94),
            (4046, 0x2), (4047, 0x611ffbc0)])))
private def e3PostL5Snap : FState :=
  mkFSnapTree 0x60009c3c 95984 e3PostL5Regs e3PostL5Lo e3PostL5Hi

private def e3PostL6Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60009be0), (2, 0x611ff91c), (5, 0x64), (6, 0x60015bd1), (7, 0xd1b71759),
            (8, 0x603dc000), (9, 0x94cae1)])
      (.leaf [(10, 0x603e2080), (11, 0x0), (12, 0x3), (13, 0x2080), (14, 0x3), (15, 0x60007498),
            (16, 0x611ff8e4)]))
    (.node
      (.leaf [(17, 0x80), (18, 0x3), (19, 0x48), (20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0),
            (23, 0x611ff9ec)])
      (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954), (28, 0x2710),
            (29, 0x2), (30, 0x98967f), (31, 0x7)])))
private def e3PostL6Lo : FChunks (Nat × Nat) :=
  (.leaf [])
private def e3PostL6Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(3634, 0x310000ff), (3635, 0x38323103), (3657, 0x611fff34), (3660, 0x4),
            (3661, 0x603e0000), (3662, 0x10000), (3663, 0x603dc000)])
      (.leaf [(3664, 0x2000), (3665, 0x60015ac8), (3666, 0x0), (3686, 0x60000808),
            (3687, 0x40040000), (3688, 0x3f), (3689, 0x611ffef8)]))
    (.node
      (.leaf [(3690, 0x603db000), (3691, 0x611ffbf4), (3692, 0x611ffbd4), (3693, 0x20766564),
            (3694, 0x40746564), (3695, 0x2), (3696, 0xfffffffc)])
      (.leaf [(3697, 0x0), (3698, 0x600068f8), (3705, 0x1), (3819, 0x8d94cae1), (3820, 0xd1),
            (4046, 0x2), (4047, 0x611ffbc0)])))
private def e3PostL6Snap : FState :=
  mkFSnapTree 0x60009c3c 97534 e3PostL6Regs e3PostL6Lo e3PostL6Hi

private def e3PostL7Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60009be0), (2, 0x611ff91c), (5, 0x64), (6, 0x60015bd1), (7, 0xd1b71759),
            (8, 0x603dc000), (9, 0xd18d94)])
      (.leaf [(10, 0x603e2000), (11, 0x0), (12, 0x3), (13, 0x1000), (14, 0x2000), (15, 0x60007498),
            (16, 0x611ff8e4)]))
    (.node
      (.leaf [(17, 0x1), (18, 0x3), (19, 0x54), (20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0),
            (23, 0x611ff9ec)])
      (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954), (28, 0x2710),
            (29, 0x2), (30, 0x98967f), (31, 0x9)])))
private def e3PostL7Lo : FChunks (Nat × Nat) :=
  (.leaf [])
private def e3PostL7Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(3634, 0x310000ff), (3635, 0x31000003), (3657, 0x611fff34), (3660, 0x4),
            (3661, 0x603e0000), (3662, 0x10000), (3663, 0x603dc000)])
      (.leaf [(3664, 0x2000), (3665, 0x60015ad4), (3666, 0x0), (3686, 0x60000808),
            (3687, 0x40040000), (3688, 0x3f), (3689, 0x611ffef8)]))
    (.node
      (.leaf [(3690, 0x603db000), (3691, 0x611ffbf4), (3692, 0x611ffbd4), (3693, 0x20766564),
            (3694, 0x40746564), (3695, 0x2), (3696, 0xfffffffc)])
      (.leaf [(3697, 0x0), (3698, 0x600068f8), (3705, 0x1), (3819, 0xd18d94), (3820, 0x0),
            (4046, 0x2), (4047, 0x611ffbc0)])))
private def e3PostL7Snap : FState :=
  mkFSnapTree 0x60009c3c 143306 e3PostL7Regs e3PostL7Lo e3PostL7Hi

private def e3PostLoopsRegs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(1, 0x60009dce), (2, 0x611ff91c), (5, 0x64), (6, 0x60013df4), (7, 0xd1b71759),
            (8, 0x603db000), (9, 0xd18d94)])
      (.leaf [(10, 0x50300000), (11, 0x603e2000), (12, 0x0), (13, 0x50300020), (14, 0x50300020),
            (15, 0x3030303), (16, 0x0)]))
    (.node
      (.leaf [(17, 0x20), (18, 0x3), (19, 0x60), (20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0),
            (23, 0x611ff9ec)])
      (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954), (28, 0x2710),
            (29, 0x2), (30, 0x98967f), (31, 0x50300020)])))
private def e3PostLoopsLo : FChunks (Nat × Nat) :=
  (.leaf [])
private def e3PostLoopsHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(3657, 0x611fff34), (3686, 0x60000808), (3687, 0x40040000), (3688, 0x3f)])
      (.leaf [(3689, 0x611ffef8), (3690, 0x603db000), (3691, 0x611ffbf4), (3692, 0x611ffbd4),
            (3693, 0x20766564)]))
    (.node
      (.leaf [(3694, 0x40746564), (3695, 0x2), (3696, 0xfffffffc), (3697, 0x0), (3698, 0x600068f8)])
      (.leaf [(3705, 0x1), (3819, 0xd18d), (3820, 0x0), (4046, 0x2), (4047, 0x611ffbc0)])))
private def e3PostLoopsSnap : FState :=
  mkFSnapTree 0x60009df0 144543 e3PostLoopsRegs e3PostLoopsLo e3PostLoopsHi

private def e3CacheA1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.leaf [(0x60005c2a, 2), (0x60005e84, 5), (0x60006368, 4), (0x600068ea, 4)])
    (.leaf [(0x60007f3e, 16), (0x60007f6c, 3), (0x6000978e, 16), (0x600097ae, 5)])) (.leaf none)
private theorem e3CacheA1_valid : FCacheValid p2AvoidAll e3CacheA1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def e3CacheA2 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.leaf [(0x6000788c, 11), (0x600081da, 10), (0x600097be, 8), (0x600097f6, 6)])
    (.leaf [(0x60009858, 9), (0x60009892, 7), (0x60013dfc, 6), (0x60013e20, 14),
      (0x60013e5a, 1)])) (.leaf none)
private theorem e3CacheA2_valid : FCacheValid p2AvoidAll e3CacheA2 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def e3CacheC : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x60000618, 9), (0x6000066c, 11), (0x600068f8, 1), (0x6000690e, 7)])
      (.leaf [(0x60006934, 1), (0x60006956, 4), (0x6000696e, 9), (0x600069a8, 3)]))
    (.node
      (.leaf [(0x600069cc, 4), (0x600069e4, 9), (0x60006a1e, 3), (0x60006a44, 13)])
      (.leaf [(0x60009df0, 3), (0x60009e1c, 2), (0x60009e56, 16), (0x60009e78, 2)]))) (.leaf none)
private theorem e3CacheC_valid : FCacheValid p2AvoidAll e3CacheC :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def e3A1Run (x : BitVec 32) : Option FState := do
  let s1 ← fRun e3CacheA1 x (p2FMmio none) 3 2 erase3StartSnap
  let s2 ← fRun e3CacheA1 x (p2FMmio none) 4 5 s1
  let s3 ← fRun e3CacheA1 x (p2FMmio none) 5 8 s2
  if !(s3.pc == 0x6000_978e && s3.regs.get 19 == 0x4074_6564 &&
    s3.regs.get 20 == 0x2076_6564) then none
  let s4 ← fRun e3CacheA1 x (p2FMmio none) 7 39 s3
  if !(s4.pc == 0x6000_7f70 && s4.regs.get 15 == 0xe000_2000) then none
  let s5 ← fRun e3CacheA1 x (p2FMmio none) 2 1 s4
  let s6 ← fRunCoreUserBody x s5
  if !fSnapCheckTree 0x600081da 1335 e3AfterCuEnRegs e3AfterCuEnLo e3AfterCuEnHi s6 then none
  some s6

private theorem e3A1Run_isSome (x : BitVec 32) : (e3A1Run x).isSome = true := rfl

private theorem e3A1_sound (env : MmioEnv 32) {x : BitVec 32} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches st0.tick erase3StartSnap st0) :
    ∃ (stAfterDisc stAfterGuard stAfterDevChk stCuZero stAfterCuZero stCuLo stAfterCuLo stCuHi
      stAfterCuHi stCuEn : MmioState 32),
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 2 st0 stAfterDisc ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 5 stAfterDisc stAfterGuard ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 8 stAfterGuard stAfterDevChk ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 39 stAfterDevChk stCuZero ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1 stCuZero stAfterCuZero ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1038 stAfterCuZero stCuLo ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1 stCuLo stAfterCuLo ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 127 stAfterCuLo stCuHi ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1 stCuHi stAfterCuHi ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 113 stAfterCuHi stCuEn ∧
      stAfterDevChk.mach.pc = pc64 PC_ERASE_SECRETS ∧
      stAfterDevChk.mach.data.regs.get .s3 = 0x4074_6564#32 ∧
      stAfterDevChk.mach.data.regs.get .s4 = 0x2076_6564#32 ∧
      Bao1xMmioMemLayout stCuZero.mach.data.dmem ∧
      stCuZero.mach.pc = pc64 0x6000_7f70#32 ∧
      stCuZero.mach.data.regs.get .a5 = HW_COREUSER_BASE ∧
      Bao1xMmioMemLayout stCuLo.mach.data.dmem ∧
      stCuLo.mach.pc = pc64 0x6000_81aa#32 ∧
      stCuLo.mach.data.regs.get .a4 = HW_COREUSER_BASE + 0x08#32 ∧
      stCuLo.mach.data.regs.get .a0 = 1#32 ∧
      Bao1xMmioMemLayout stCuHi.mach.data.dmem ∧
      stCuHi.mach.pc = pc64 0x6000_81aa#32 ∧
      stCuHi.mach.data.regs.get .a4 = HW_COREUSER_BASE + 0x0c#32 ∧
      stCuHi.mach.data.regs.get .a0 = 5#32 ∧
      Bao1xMmioMemLayout stCuEn.mach.data.dmem ∧
      stCuEn.mach.pc = pc64 0x6000_81da#32 ∧
      stCuEn.mach.data.regs.get .t0 = HW_COREUSER_BASE ∧
      FiveCoreRealMemInv x stCuEn.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem stCuEn.mach.data.dmem ∧
      Boot0NoBioMmio st0 stCuEn ∧
      FStateMatches st0.tick e3AfterCuEnSnap stCuEn := by
  have hEnv := p2FMmio_none_agrees env st0.tick hNd
  have hRun := e3A1Run_isSome x
  unfold e3A1Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRun e3CacheA1 x (p2FMmio none) 3 2 erase3StartSnap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRun_sound env 3 2 e3CacheA1_valid hEnv hInv hM0 h1
    cases h2 : fRun e3CacheA1 x (p2FMmio none) 4 5 s1 with
    | none => rw [h2] at hRun; cases hRun
    | some s2 =>
      rw [h2] at hRun; dsimp only at hRun
      obtain ⟨st2, hB2, hInv2, hNs2, hNb2, _, hM2⟩ :=
        fRun_sound env 4 5 e3CacheA1_valid hEnv hInv1 hM1 h2
      cases h3 : fRun e3CacheA1 x (p2FMmio none) 5 8 s2 with
      | none => rw [h3] at hRun; cases hRun
      | some s3 =>
        rw [h3] at hRun; dsimp only at hRun
        obtain ⟨st3, hB3, hInv3, hNs3, hNb3, _, hM3⟩ :=
          fRun_sound env 5 8 e3CacheA1_valid hEnv hInv2 hM2 h3
        split at hRun
        · cases hRun
        · rename_i hC3
          have hOk3 : (s3.pc == 0x6000_978e && s3.regs.get 19 == 0x4074_6564 &&
            s3.regs.get 20 == 0x2076_6564) = true := by
            cases hc : (s3.pc == 0x6000_978e && s3.regs.get 19 == 0x4074_6564 &&
              s3.regs.get 20 == 0x2076_6564); exfalso; exact hC3 (by simp [hc]); rfl
          simp only [Bool.and_eq_true, beq_iff_eq] at hOk3
          cases h4 : fRun e3CacheA1 x (p2FMmio none) 7 39 s3 with
          | none => rw [h4] at hRun; cases hRun
          | some s4 =>
            rw [h4] at hRun; dsimp only at hRun
            obtain ⟨st4, hB4, hInv4, hNs4, hNb4, _, hM4⟩ :=
              fRun_sound env 7 39 e3CacheA1_valid hEnv hInv3 hM3 h4
            split at hRun
            · cases hRun
            · rename_i hC4
              have hOk4 : (s4.pc == 0x6000_7f70 && s4.regs.get 15 == 0xe000_2000) = true := by
                cases hc : (s4.pc == 0x6000_7f70 &&
                  s4.regs.get 15 == 0xe000_2000); exfalso; exact hC4 (by simp [hc]); rfl
              simp only [Bool.and_eq_true, beq_iff_eq] at hOk4
              cases h5 : fRun e3CacheA1 x (p2FMmio none) 2 1 s4 with
              | none => rw [h5] at hRun; cases hRun
              | some s5 =>
                rw [h5] at hRun; dsimp only at hRun
                obtain ⟨st5, hB5, hInv5, hNs5, hNb5, _, hM5⟩ :=
                  fRun_sound env 2 1 e3CacheA1_valid hEnv hInv4 hM4 h5
                cases h6 : fRunCoreUserBody x s5 with
                | none => rw [h6] at hRun; cases hRun
                | some s6 =>
                  rw [h6] at hRun; dsimp only at hRun
                  obtain ⟨stCuLo, stAfterCuLo, stCuHi, stAfterCuHi, stCuEn,
                    hBCu1, hBCu2, hBCu3, hBCu4, hBCu5, hBCuAll,
                    hLayLo, hPcLo, hA4Lo, hA0Lo, hLayHi, hPcHi, hA4Hi, hA0Hi,
                    hLayEn, hPcEn, hT0En, hInv6, hNs6, hNb6, hM6⟩ :=
                    fRunCoreUserBody_sound env hNd hInv5 hM5 h6
                  by_cases hC6 : fSnapCheckTree 0x600081da 1335 e3AfterCuEnRegs e3AfterCuEnLo
                    e3AfterCuEnHi s6 = true
                  · refine ⟨st1, st2, st3, st4, st5, stCuLo, stAfterCuLo, stCuHi, stAfterCuHi,
                      stCuEn,
                      hB1, hB2, hB3, hB4, hB5, hBCu1, hBCu2, hBCu3, hBCu4, hBCu5,
                      by rw [hM3.2.1, hOk3.1.1]; rfl,
                      by
                        have := hM3.2.2.2.1 .s3
                          (by change s3.regs.get 19 < FUnk; rw [hOk3.1.2]; decide)
                        change _ = BitVec.ofNat 32 (s3.regs.get 19) at this
                        rw [hOk3.1.2] at this; exact this,
                      by
                        have := hM3.2.2.2.1 .s4
                          (by change s3.regs.get 20 < FUnk; rw [hOk3.2]; decide)
                        change _ = BitVec.ofNat 32 (s3.regs.get 20) at this
                        rw [hOk3.2] at this; exact this,
                      hInv4.1, by rw [hM4.2.1, hOk4.1],
                      by
                        have := hM4.2.2.2.1 .a5
                          (by change s4.regs.get 15 < FUnk; rw [hOk4.2]; decide)
                        change _ = BitVec.ofNat 32 (s4.regs.get 15) at this
                        rw [hOk4.2] at this; exact this,
                      hLayLo, hPcLo, hA4Lo, hA0Lo, hLayHi, hPcHi, hA4Hi, hA0Hi, hLayEn, hPcEn,
                        hT0En,
                      hInv6,
                        nonSramEq_trans hNs1
                        (nonSramEq_trans hNs2
                        (nonSramEq_trans hNs3 (nonSramEq_trans hNs4 (nonSramEq_trans hNs5 hNs6)))),
                      boot0NoBioMmio_trans_steps hB1.1
                        (boot0Steps_trans hB2.1
                        (boot0Steps_trans hB3.1
                        (boot0Steps_trans hB4.1 (boot0Steps_trans hB5.1 hBCuAll.1)))) hNb1
                        (boot0NoBioMmio_trans_steps hB2.1
                          (boot0Steps_trans hB3.1
                          (boot0Steps_trans hB4.1 (boot0Steps_trans hB5.1 hBCuAll.1))) hNb2
                          (boot0NoBioMmio_trans_steps hB3.1
                            (boot0Steps_trans hB4.1 (boot0Steps_trans hB5.1 hBCuAll.1)) hNb3
                            (boot0NoBioMmio_trans_steps hB4.1 (boot0Steps_trans hB5.1 hBCuAll.1)
                              hNb4
                              (boot0NoBioMmio_trans_steps hB5.1 hBCuAll.1 hNb5 hNb6)))),
                      fSnapCheckTree_sound (by decide) (by decide) (by decide) hM6 hC6⟩
                  · have hF : fSnapCheckTree 0x600081da 1335 e3AfterCuEnRegs e3AfterCuEnLo
                      e3AfterCuEnHi s6 = false := by
                      cases hc : fSnapCheckTree 0x600081da 1335 e3AfterCuEnRegs e3AfterCuEnLo
                        e3AfterCuEnHi s6; rfl; exact absurd hc hC6
                    simp [hF] at hRun

private def e3A2Run (x : BitVec 32) : Option FState := do
  let s4 ← fRun e3CacheA2 x (p2FMmio none) 3 3 e3AfterCuEnSnap
  let s5 ← fRun e3CacheA2 x (p2FMmio none) 6 21 s4
  if !(s5.pc == 0x6000_97c8) then none
  let s6 ← fRun e3CacheA2 x (p2FMmio none) 4 4 s5
  let s7 ← fRun e3CacheA2 x (p2FMmio none) 11 768 s6
  if !(s7.pc == 0x6000_9896) then none
  let s8 ← fRun e3CacheA2 x (p2FMmio none) 7 47 s7
  if !fSnapCheckTree 0x600098a8 2178 e3PreLoopsRegs e3PreLoopsLo e3PreLoopsHi s8 then none
  some s8

private theorem e3A2Run_isSome (x : BitVec 32) : (e3A2Run x).isSome = true := rfl

private theorem e3A2_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 e3AfterCuEnSnap st0) :
    ∃ (stAfterCuEn stRrc stAfterRrc stAoram stAfterAoram : MmioState 32),
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 3 st0 stAfterCuEn ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 21 stAfterCuEn stRrc ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 4 stRrc stAfterRrc ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 768 stAfterRrc stAoram ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 47 stAoram stAfterAoram ∧
      Bao1xMmioMemLayout stRrc.mach.data.dmem ∧
      stRrc.mach.pc = pc64 0x6000_97c8#32 ∧
      Bao1xMmioMemLayout stAoram.mach.data.dmem ∧
      stAoram.mach.pc = pc64 0x6000_9896#32 ∧
      FiveCoreRealMemInv x stAfterAoram.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem stAfterAoram.mach.data.dmem ∧
      Boot0NoBioMmio st0 stAfterAoram ∧
      FStateMatches t0 e3PreLoopsSnap stAfterAoram := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := e3A2Run_isSome x
  unfold e3A2Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h4 : fRun e3CacheA2 x (p2FMmio none) 3 3 e3AfterCuEnSnap with
  | none => rw [h4] at hRun; cases hRun
  | some s4 =>
    rw [h4] at hRun; dsimp only at hRun
    obtain ⟨st4, hB4, hInv4, hNs4, hNb4, _, hM4⟩ :=
      fRun_sound env 3 3 e3CacheA2_valid hEnv hInv hM0 h4
    cases h5 : fRun e3CacheA2 x (p2FMmio none) 6 21 s4 with
    | none => rw [h5] at hRun; cases hRun
    | some s5 =>
      rw [h5] at hRun; dsimp only at hRun
      obtain ⟨st5, hB5, hInv5, hNs5, hNb5, _, hM5⟩ :=
        fRun_sound env 6 21 e3CacheA2_valid hEnv hInv4 hM4 h5
      split at hRun
      · cases hRun
      · rename_i hC5
        have hOk5 : s5.pc = 0x6000_97c8 := by
          cases hc : (s5.pc == 0x6000_97c8); exfalso
          exact hC5 (by simp [hc]); exact beq_iff_eq.mp hc
        cases h6 : fRun e3CacheA2 x (p2FMmio none) 4 4 s5 with
        | none => rw [h6] at hRun; cases hRun
        | some s6 =>
          rw [h6] at hRun; dsimp only at hRun
          obtain ⟨st6, hB6, hInv6, hNs6, hNb6, _, hM6⟩ :=
            fRun_sound env 4 4 e3CacheA2_valid hEnv hInv5 hM5 h6
          cases h7 : fRun e3CacheA2 x (p2FMmio none) 11 768 s6 with
          | none => rw [h7] at hRun; cases hRun
          | some s7 =>
            rw [h7] at hRun; dsimp only at hRun
            obtain ⟨st7, hB7, hInv7, hNs7, hNb7, _, hM7⟩ :=
              fRun_sound env 11 768 e3CacheA2_valid hEnv hInv6 hM6 h7
            split at hRun
            · cases hRun
            · rename_i hC7
              have hOk7 : s7.pc = 0x6000_9896 := by
                cases hc : (s7.pc == 0x6000_9896); exfalso
                exact hC7 (by simp [hc]); exact beq_iff_eq.mp hc
              cases h8 : fRun e3CacheA2 x (p2FMmio none) 7 47 s7 with
              | none => rw [h8] at hRun; cases hRun
              | some s8 =>
                rw [h8] at hRun; dsimp only at hRun
                obtain ⟨st8, hB8, hInv8, hNs8, hNb8, _, hM8⟩ :=
                  fRun_sound env 7 47 e3CacheA2_valid hEnv hInv7 hM7 h8
                by_cases hC8 : fSnapCheckTree 0x600098a8 2178 e3PreLoopsRegs e3PreLoopsLo
                  e3PreLoopsHi s8 = true
                · refine ⟨st4, st5, st6, st7, st8, hB4, hB5, hB6, hB7, hB8,
                    hInv5.1, by rw [hM5.2.1, hOk5],
                    hInv7.1, by rw [hM7.2.1, hOk7],
                    hInv8,
                      nonSramEq_trans hNs4
                      (nonSramEq_trans hNs5 (nonSramEq_trans hNs6 (nonSramEq_trans hNs7 hNs8))),
                    boot0NoBioMmio_trans_steps hB4.1
                      (boot0Steps_trans hB5.1
                      (boot0Steps_trans hB6.1 (boot0Steps_trans hB7.1 hB8.1))) hNb4
                      (boot0NoBioMmio_trans_steps hB5.1
                        (boot0Steps_trans hB6.1 (boot0Steps_trans hB7.1 hB8.1)) hNb5
                        (boot0NoBioMmio_trans_steps hB6.1 (boot0Steps_trans hB7.1 hB8.1) hNb6
                          (boot0NoBioMmio_trans_steps hB7.1 hB8.1 hNb7 hNb8))),
                    fSnapCheckTree_sound (by decide) (by decide) (by decide) hM8 hC8⟩
                · have hF : fSnapCheckTree 0x600098a8 2178 e3PreLoopsRegs e3PreLoopsLo e3PreLoopsHi
                    s8 = false := by
                    cases hc : fSnapCheckTree 0x600098a8 2178 e3PreLoopsRegs e3PreLoopsLo
                      e3PreLoopsHi s8; rfl; exact absurd hc hC8
                  simp [hF] at hRun

private def e3L0C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x600076fa, 14), (0x6000772c, 16), (0x6000775c, 3), (0x600077e6, 3)])
      (.leaf [(0x600077fa, 10), (0x600078a6, 3), (0x600078de, 11), (0x600098a8, 3)]))
    (.node
      (.leaf [(0x600098ce, 11), (0x60009912, 5), (0x6000997a, 9), (0x600099b4, 9)])
      (.leaf [(0x60009a1a, 9), (0x60009a54, 16), (0x60009ad2, 15), (0x60009bd2, 7)]))) (.leaf none)
private theorem e3L0C0_valid : FCacheValid p2AvoidAll e3L0C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L0Caches : Nat → FCache := fun _ => e3L0C0
private theorem e3L0Caches_valid : ∀ i, FCacheValid p2AvoidAll (e3L0Caches i) :=
  fun _ => e3L0C0_valid
private def e3L0Ops : List EraseOp := [
  .run 0 12 1090,
  .loop 0x60009b16 188 0x603e2080 32 3,
  .run 0 6 21,
  .loop 0x60009be4 88 0x603e2080 32 3
]
private def e3L0Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq e3L0Caches x (p2FMmio none) e3L0Ops e3PreLoopsSnap
  if !fSnapCheckTree 0x60009c3c 3611 e3PostL0Regs e3PostL0Lo e3PostL0Hi s1 then none
  some s1

private theorem e3L0Run_isSome (x : BitVec 32) : (e3L0Run x).isSome = true := rfl

private theorem e3L0_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 e3PreLoopsSnap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1433 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 e3PostL0Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := e3L0Run_isSome x
  unfold e3L0Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq e3L0Caches x (p2FMmio none) e3L0Ops e3PreLoopsSnap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd e3L0Caches_valid hEnv e3L0Ops hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009c3c 3611 e3PostL0Regs e3PostL0Lo e3PostL0Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009c3c 3611 e3PostL0Regs e3PostL0Lo e3PostL0Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009c3c 3611 e3PostL0Regs e3PostL0Lo e3PostL0Hi s1; rfl
        exact absurd hc hC
      simp [hF] at hRun

private def e3L1C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007482, 9), (0x600078a6, 3), (0x600078de, 11)])
        (.leaf [(0x60009a72, 4), (0x60009ad2, 15), (0x60009bd2, 7), (0x60009c3c, 8)]))
      (.node
        (.leaf [(0x60009c5e, 16), (0x60009c86, 9), (0x6000c3cc, 16), (0x6000c3f2, 5)])
        (.leaf [(0x6000c4ce, 16), (0x6000c502, 10), (0x6000c568, 16), (0x6000c588, 14)])))
    (.node
      (.node
        (.leaf [(0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3)])
        (.leaf [(0x6000c7a0, 13), (0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000d8e0, 6)]))
      (.node
        (.leaf [(0x6000d982, 4), (0x6000d9cc, 16), (0x6000d9f6, 16), (0x6000da24, 5)])
        (.leaf [(0x6000da40, 12), (0x6000dae8, 16), (0x6000db1a, 16),
          (0x6000db48, 16)])))) (.leaf none)
private theorem e3L1C0_valid : FCacheValid p2AvoidAll e3L1C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L1C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007498, 2), (0x600076fa, 14), (0x6000772c, 16)])
        (.leaf [(0x6000775c, 3), (0x600077e6, 3), (0x600077fa, 10), (0x600098ea, 3)]))
      (.node
        (.leaf [(0x60009912, 5), (0x6000997a, 9), (0x600099b4, 16), (0x600099e6, 3)])
        (.leaf [(0x60009a1a, 9), (0x60009a54, 12), (0x60009c9e, 1), (0x60009cc0, 2)])))
    (.node
      (.node
        (.leaf [(0x6000c4ee, 16), (0x6000c51a, 2), (0x6000c52c, 16), (0x6000c556, 16)])
        (.leaf [(0x6000c576, 16), (0x6000c598, 7), (0x6000c5da, 16), (0x6000c602, 13)]))
      (.node
        (.leaf [(0x6000c62e, 3), (0x6000c7a0, 13), (0x6000c7d2, 1), (0x6000c7ee, 9)])
        (.leaf [(0x6000da30, 16), (0x6000da58, 3), (0x6000db28, 16),
          (0x6000db54, 12)])))) (.leaf none)
private theorem e3L1C1_valid : FCacheValid p2AvoidAll e3L1C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L1Caches : Nat → FCache | 0 => e3L1C0 | _ => e3L1C1
private theorem e3L1Caches_valid : ∀ i, FCacheValid p2AvoidAll (e3L1Caches i)
  | 0 => e3L1C0_valid
  | _ + 1 => e3L1C1_valid
private def e3L1Ops : List EraseOp := [
  .run 0 10 296,
  .run 1 12 1256,
  .run 0 7 32,
  .loop 0x60009b16 188 0x603e2040 32 3,
  .run 0 6 21,
  .loop 0x60009be4 88 0x603e2040 32 3
]
private def e3L1Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq e3L1Caches x (p2FMmio none) e3L1Ops e3PostL0Snap
  if !fSnapCheckTree 0x60009c3c 5538 e3PostL1Regs e3PostL1Lo e3PostL1Hi s1 then none
  some s1

private theorem e3L1Run_isSome (x : BitVec 32) : (e3L1Run x).isSome = true := rfl

private theorem e3L1_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 e3PostL0Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1927 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 e3PostL1Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := e3L1Run_isSome x
  unfold e3L1Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq e3L1Caches x (p2FMmio none) e3L1Ops e3PostL0Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd e3L1Caches_valid hEnv e3L1Ops hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009c3c 5538 e3PostL1Regs e3PostL1Lo e3PostL1Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009c3c 5538 e3PostL1Regs e3PostL1Lo e3PostL1Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009c3c 5538 e3PostL1Regs e3PostL1Lo e3PostL1Hi s1; rfl
        exact absurd hc hC
      simp [hF] at hRun

private def e3L2C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007482, 9), (0x600078a6, 3), (0x600078de, 11)])
        (.leaf [(0x60009ae0, 10), (0x60009bd2, 7), (0x60009c3c, 8), (0x60009c5e, 16)]))
      (.node
        (.leaf [(0x60009c86, 9), (0x6000c3cc, 16), (0x6000c3f2, 5)])
        (.leaf [(0x6000c4ce, 16), (0x6000c502, 10), (0x6000c568, 16), (0x6000c588, 14)])))
    (.node
      (.node
        (.leaf [(0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3)])
        (.leaf [(0x6000c7a0, 13), (0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000d8e0, 6)]))
      (.node
        (.leaf [(0x6000d982, 4), (0x6000d9cc, 16), (0x6000d9f6, 16), (0x6000da24, 5)])
        (.leaf [(0x6000da40, 12), (0x6000dae8, 16), (0x6000db1a, 16),
          (0x6000db48, 16)])))) (.leaf none)
private theorem e3L2C0_valid : FCacheValid p2AvoidAll e3L2C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L2C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007498, 2), (0x600076fa, 14), (0x6000772c, 16), (0x6000775c, 3)])
        (.leaf [(0x600077e6, 3), (0x600077fa, 10), (0x600078a6, 1), (0x600098ea, 3)]))
      (.node
        (.leaf [(0x60009912, 5), (0x6000997a, 9), (0x600099b4, 9), (0x60009a1a, 9)])
        (.leaf [(0x60009a54, 16), (0x60009ad2, 5), (0x60009c9e, 1), (0x60009cc0, 2)])))
    (.node
      (.node
        (.leaf [(0x6000c4ee, 16), (0x6000c51a, 2), (0x6000c52c, 16), (0x6000c556, 16)])
        (.leaf [(0x6000c576, 16), (0x6000c598, 7), (0x6000c5da, 16), (0x6000c602, 13)]))
      (.node
        (.leaf [(0x6000c62e, 3), (0x6000c7a0, 13), (0x6000c7d2, 1), (0x6000c7ee, 9)])
        (.leaf [(0x6000da30, 16), (0x6000da58, 3), (0x6000db28, 16),
          (0x6000db54, 12)])))) (.leaf none)
private theorem e3L2C1_valid : FCacheValid p2AvoidAll e3L2C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L2Caches : Nat → FCache | 0 => e3L2C0 | _ => e3L2C1
private theorem e3L2Caches_valid : ∀ i, FCacheValid p2AvoidAll (e3L2Caches i)
  | 0 => e3L2C0_valid
  | _ + 1 => e3L2C1_valid
private def e3L2Ops : List EraseOp := [
  .run 0 10 296,
  .run 1 12 1160,
  .run 0 6 22,
  .loop 0x60009b16 188 0x603e2020 32 3,
  .run 0 6 21,
  .loop 0x60009be4 88 0x603e2020 32 3
]
private def e3L2Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq e3L2Caches x (p2FMmio none) e3L2Ops e3PostL1Snap
  if !fSnapCheckTree 0x60009c3c 7359 e3PostL2Regs e3PostL2Lo e3PostL2Hi s1 then none
  some s1

private theorem e3L2Run_isSome (x : BitVec 32) : (e3L2Run x).isSome = true := rfl

private theorem e3L2_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 e3PostL1Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1821 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 e3PostL2Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := e3L2Run_isSome x
  unfold e3L2Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq e3L2Caches x (p2FMmio none) e3L2Ops e3PostL1Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd e3L2Caches_valid hEnv e3L2Ops hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009c3c 7359 e3PostL2Regs e3PostL2Lo e3PostL2Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009c3c 7359 e3PostL2Regs e3PostL2Lo e3PostL2Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009c3c 7359 e3PostL2Regs e3PostL2Lo e3PostL2Hi s1; rfl
        exact absurd hc hC
      simp [hF] at hRun

private def e3L3C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007482, 9), (0x600078a6, 3), (0x600078de, 11)])
        (.leaf [(0x60009ae0, 10), (0x60009bd2, 7), (0x60009c3c, 8), (0x60009c5e, 16)]))
      (.node
        (.leaf [(0x60009c86, 9), (0x6000c3cc, 16), (0x6000c3f2, 5)])
        (.leaf [(0x6000c4ce, 16), (0x6000c502, 10), (0x6000c568, 16), (0x6000c588, 14)])))
    (.node
      (.node
        (.leaf [(0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3)])
        (.leaf [(0x6000c7a0, 13), (0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000d8e0, 6)]))
      (.node
        (.leaf [(0x6000d982, 4), (0x6000d9cc, 16), (0x6000d9f6, 16), (0x6000da24, 5)])
        (.leaf [(0x6000da40, 12), (0x6000dae8, 16), (0x6000db1a, 16),
          (0x6000db48, 16)])))) (.leaf none)
private theorem e3L3C0_valid : FCacheValid p2AvoidAll e3L3C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L3C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007498, 2), (0x600076fa, 14), (0x6000772c, 16), (0x6000775c, 3)])
        (.leaf [(0x600077e6, 3), (0x600077fa, 10), (0x600078a6, 1), (0x600098ea, 3)]))
      (.node
        (.leaf [(0x60009912, 5), (0x6000997a, 9), (0x600099b4, 9), (0x60009a1a, 9)])
        (.leaf [(0x60009a54, 16), (0x60009ad2, 5), (0x60009c9e, 1), (0x60009cc0, 2)])))
    (.node
      (.node
        (.leaf [(0x6000c4ee, 16), (0x6000c51a, 2), (0x6000c52c, 16), (0x6000c556, 16)])
        (.leaf [(0x6000c576, 16), (0x6000c598, 7), (0x6000c5da, 16), (0x6000c602, 13)]))
      (.node
        (.leaf [(0x6000c62e, 3), (0x6000c7a0, 13), (0x6000c7d2, 1), (0x6000c7ee, 9)])
        (.leaf [(0x6000da30, 16), (0x6000da58, 3), (0x6000db28, 16),
          (0x6000db54, 12)])))) (.leaf none)
private theorem e3L3C1_valid : FCacheValid p2AvoidAll e3L3C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L3Caches : Nat → FCache | 0 => e3L3C0 | _ => e3L3C1
private theorem e3L3Caches_valid : ∀ i, FCacheValid p2AvoidAll (e3L3Caches i)
  | 0 => e3L3C0_valid
  | _ + 1 => e3L3C1_valid
private def e3L3Ops : List EraseOp := [
  .run 0 10 296,
  .run 1 10 506,
  .run 0 6 22,
  .loop 0x60009b16 188 0x603e2000 32 3,
  .run 0 6 21,
  .loop 0x60009be4 88 0x603e2000 32 3
]
private def e3L3Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq e3L3Caches x (p2FMmio none) e3L3Ops e3PostL2Snap
  if !fSnapCheckTree 0x60009c3c 8526 e3PostL3Regs e3PostL3Lo e3PostL3Hi s1 then none
  some s1

private theorem e3L3Run_isSome (x : BitVec 32) : (e3L3Run x).isSome = true := rfl

private theorem e3L3_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 e3PostL2Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1167 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 e3PostL3Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := e3L3Run_isSome x
  unfold e3L3Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq e3L3Caches x (p2FMmio none) e3L3Ops e3PostL2Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd e3L3Caches_valid hEnv e3L3Ops hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009c3c 8526 e3PostL3Regs e3PostL3Lo e3PostL3Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009c3c 8526 e3PostL3Regs e3PostL3Lo e3PostL3Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009c3c 8526 e3PostL3Regs e3PostL3Lo e3PostL3Hi s1; rfl
        exact absurd hc hC
      simp [hF] at hRun

private def e3L4C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007482, 9), (0x600078a6, 16), (0x600078d6, 3)])
        (.leaf [(0x600078f6, 3), (0x60009bd2, 7), (0x60009c3c, 8), (0x60009c5e, 16)]))
      (.node
        (.leaf [(0x60009c86, 9), (0x6000c3cc, 16), (0x6000c3f2, 5)])
        (.leaf [(0x6000c4ce, 16), (0x6000c502, 10), (0x6000c568, 16), (0x6000c588, 14)])))
    (.node
      (.node
        (.leaf [(0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3)])
        (.leaf [(0x6000c7a0, 13), (0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000d8e0, 6)]))
      (.node
        (.leaf [(0x6000d982, 4), (0x6000d9cc, 16), (0x6000d9f6, 16), (0x6000da24, 5)])
        (.leaf [(0x6000da40, 12), (0x6000dae8, 16), (0x6000db1a, 16),
          (0x6000db48, 16)])))) (.leaf none)
private theorem e3L4C0_valid : FCacheValid p2AvoidAll e3L4C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L4C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60006b28, 2), (0x60007498, 2), (0x600076fa, 16)])
        (.leaf [(0x6000771e, 2), (0x60007764, 16), (0x60007798, 16), (0x600077ca, 5)]))
      (.node
        (.leaf [(0x600098ea, 3), (0x60009912, 5), (0x6000997a, 9), (0x600099b4, 9)])
        (.leaf [(0x60009a1a, 9), (0x60009a54, 11), (0x60009c9e, 1), (0x60009cc0, 2)])))
    (.node
      (.node
        (.leaf [(0x6000c4ee, 16), (0x6000c51a, 2), (0x6000c52c, 16), (0x6000c556, 16)])
        (.leaf [(0x6000c576, 16), (0x6000c598, 7), (0x6000c5da, 16), (0x6000c602, 13)]))
      (.node
        (.leaf [(0x6000c62e, 3), (0x6000c7a0, 13), (0x6000c7d2, 1), (0x6000c7ee, 9)])
        (.leaf [(0x6000da30, 16), (0x6000da58, 3), (0x6000db28, 16),
          (0x6000db54, 12)])))) (.leaf none)
private theorem e3L4C1_valid : FCacheValid p2AvoidAll e3L4C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L4C2 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.leaf [(0x60006b28, 2), (0x60007760, 2), (0x600077a6, 16), (0x600077da, 8), (0x600077fa, 10)])
    (.leaf [(0x600078a6, 16), (0x600078d6, 3), (0x600078f6, 3), (0x60009a70, 5),
      (0x60009ad2, 15)])) (.leaf none)
private theorem e3L4C2_valid : FCacheValid p2AvoidAll e3L4C2 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L4Caches : Nat → FCache | 0 => e3L4C0 | 1 => e3L4C1 | _ => e3L4C2
private theorem e3L4Caches_valid : ∀ i, FCacheValid p2AvoidAll (e3L4Caches i)
  | 0 => e3L4C0_valid
  | 1 => e3L4C1_valid
  | _ + 2 => e3L4C2_valid
private def e3L4Ops : List EraseOp := [
  .run 0 10 296,
  .run 1 11 874,
  .run 2 13 2658,
  .loop 0x60009b16 188 0x603e0100 3840 3,
  .run 0 6 29,
  .loop 0x60009be4 88 0x603e0100 3840 3
]
private def e3L4Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq e3L4Caches x (p2FMmio none) e3L4Ops e3PostL3Snap
  if !fSnapCheckTree 0x60009c3c 50785 e3PostL4Regs e3PostL4Lo e3PostL4Hi s1 then none
  some s1

private theorem e3L4Run_isSome (x : BitVec 32) : (e3L4Run x).isSome = true := rfl

private theorem e3L4_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 e3PostL3Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 42259 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 e3PostL4Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := e3L4Run_isSome x
  unfold e3L4Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq e3L4Caches x (p2FMmio none) e3L4Ops e3PostL3Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd e3L4Caches_valid hEnv e3L4Ops hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009c3c 50785 e3PostL4Regs e3PostL4Lo e3PostL4Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009c3c 50785 e3PostL4Regs e3PostL4Lo e3PostL4Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009c3c 50785 e3PostL4Regs e3PostL4Lo e3PostL4Hi s1; rfl
        exact absurd hc hC
      simp [hF] at hRun

private def e3L5C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007482, 9), (0x600078a6, 16), (0x600078d6, 3)])
        (.leaf [(0x600078f6, 3), (0x60009bd2, 7), (0x60009c3c, 16), (0x60009c62, 16)]))
      (.node
        (.leaf [(0x60009c8a, 7), (0x6000c3cc, 16), (0x6000c3f2, 5)])
        (.leaf [(0x6000c4ce, 16), (0x6000c502, 10), (0x6000c568, 16), (0x6000c588, 14)])))
    (.node
      (.node
        (.leaf [(0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3)])
        (.leaf [(0x6000c7a0, 13), (0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000d8e0, 6)]))
      (.node
        (.leaf [(0x6000d982, 4), (0x6000d9cc, 16), (0x6000d9f6, 16), (0x6000da24, 16)])
        (.leaf [(0x6000da48, 8), (0x6000dae8, 8), (0x6000db28, 16),
          (0x6000db54, 12)])))) (.leaf none)
private theorem e3L5C0_valid : FCacheValid p2AvoidAll e3L5C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L5C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60006b28, 2), (0x60007498, 2), (0x600076fa, 16)])
        (.leaf [(0x6000771e, 2), (0x60007764, 16), (0x60007798, 16), (0x600077ca, 10)]))
      (.node
        (.leaf [(0x600098ea, 3), (0x60009912, 5), (0x6000997a, 9), (0x600099b4, 16)])
        (.leaf [(0x600099e6, 3), (0x60009a1a, 9), (0x60009a54, 11), (0x60009c9e, 1)])))
    (.node
      (.node
        (.leaf [(0x60009cc0, 2), (0x6000c510, 6), (0x6000c52c, 16)])
        (.leaf [(0x6000c556, 16), (0x6000c576, 16), (0x6000c598, 7), (0x6000c5da, 16)]))
      (.node
        (.leaf [(0x6000c602, 13), (0x6000c62e, 3), (0x6000c7a0, 13), (0x6000c7d2, 1)])
        (.leaf [(0x6000c7ee, 9), (0x6000db04, 16), (0x6000db30, 16),
          (0x6000db5e, 5)])))) (.leaf none)
private theorem e3L5C1_valid : FCacheValid p2AvoidAll e3L5C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L5C2 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.leaf [(0x60006b28, 2), (0x60007760, 2), (0x600077a6, 16), (0x600077da, 8), (0x600077fa, 10)])
    (.leaf [(0x600078a6, 16), (0x600078d6, 3), (0x600078f6, 3), (0x60009a70, 5),
      (0x60009ad2, 15)])) (.leaf none)
private theorem e3L5C2_valid : FCacheValid p2AvoidAll e3L5C2 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L5Caches : Nat → FCache | 0 => e3L5C0 | 1 => e3L5C1 | _ => e3L5C2
private theorem e3L5Caches_valid : ∀ i, FCacheValid p2AvoidAll (e3L5Caches i)
  | 0 => e3L5C0_valid
  | 1 => e3L5C1_valid
  | _ + 2 => e3L5C2_valid
private def e3L5Ops : List EraseOp := [
  .run 0 10 415,
  .run 1 13 3200,
  .run 2 11 593,
  .loop 0x60009b16 188 0x603ef000 4096 3,
  .run 0 6 29,
  .loop 0x60009be4 88 0x603ef000 4096 3
]
private def e3L5Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq e3L5Caches x (p2FMmio none) e3L5Ops e3PostL4Snap
  if !fSnapCheckTree 0x60009c3c 95984 e3PostL5Regs e3PostL5Lo e3PostL5Hi s1 then none
  some s1

private theorem e3L5Run_isSome (x : BitVec 32) : (e3L5Run x).isSome = true := rfl

private theorem e3L5_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 e3PostL4Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 45199 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 e3PostL5Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := e3L5Run_isSome x
  unfold e3L5Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq e3L5Caches x (p2FMmio none) e3L5Ops e3PostL4Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd e3L5Caches_valid hEnv e3L5Ops hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009c3c 95984 e3PostL5Regs e3PostL5Lo e3PostL5Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009c3c 95984 e3PostL5Regs e3PostL5Lo e3PostL5Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009c3c 95984 e3PostL5Regs e3PostL5Lo e3PostL5Hi s1; rfl
        exact absurd hc hC
      simp [hF] at hRun

private def e3L6C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007482, 9), (0x600078a6, 3), (0x600078de, 11)])
        (.leaf [(0x60009bd2, 7), (0x60009c3c, 16), (0x60009c62, 16), (0x60009c8a, 7)]))
      (.node
        (.leaf [(0x6000c3cc, 16), (0x6000c3f2, 5), (0x6000c4ce, 16)])
        (.leaf [(0x6000c502, 10), (0x6000c568, 16), (0x6000c588, 14), (0x6000c5da, 16)])))
    (.node
      (.node
        (.leaf [(0x6000c602, 13), (0x6000c62e, 3), (0x6000c7a0, 13)])
        (.leaf [(0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000d8e0, 6), (0x6000d982, 4)]))
      (.node
        (.leaf [(0x6000d9cc, 8), (0x6000d9f4, 14), (0x6000da40, 16), (0x6000da6e, 16)])
        (.leaf [(0x6000daa4, 16), (0x6000dad8, 5), (0x6000db28, 2),
          (0x6000db42, 15)])))) (.leaf none)
private theorem e3L6C0_valid : FCacheValid p2AvoidAll e3L6C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L6C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007498, 2), (0x600076fa, 14), (0x6000772c, 8)])
        (.leaf [(0x600098ea, 3), (0x60009912, 5), (0x6000997a, 9), (0x600099b4, 9)]))
      (.node
        (.leaf [(0x60009a1a, 9), (0x60009a54, 11), (0x60009c9e, 1)])
        (.leaf [(0x60009cc0, 2), (0x6000c4ee, 16), (0x6000c51a, 2), (0x6000c52c, 16)])))
    (.node
      (.node
        (.leaf [(0x6000c556, 16), (0x6000c576, 16), (0x6000c598, 7)])
        (.leaf [(0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3), (0x6000c7a0, 13)]))
      (.node
        (.leaf [(0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000d9e4, 7), (0x6000da1c, 16)])
        (.leaf [(0x6000da42, 11), (0x6000dae8, 16), (0x6000db1a, 16),
          (0x6000db48, 16)])))) (.leaf none)
private theorem e3L6C1_valid : FCacheValid p2AvoidAll e3L6C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L6C2 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.leaf [(0x60007746, 11), (0x600077e6, 3), (0x600077fa, 10)])
    (.leaf [(0x600078a6, 3), (0x600078de, 11), (0x60009a70, 5), (0x60009ad2, 15)])) (.leaf none)
private theorem e3L6C2_valid : FCacheValid p2AvoidAll e3L6C2 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L6Caches : Nat → FCache | 0 => e3L6C0 | 1 => e3L6C1 | _ => e3L6C2
private theorem e3L6Caches_valid : ∀ i, FCacheValid p2AvoidAll (e3L6Caches i)
  | 0 => e3L6C0_valid
  | 1 => e3L6C1_valid
  | _ + 2 => e3L6C2_valid
private def e3L6Ops : List EraseOp := [
  .run 0 10 296,
  .run 1 11 854,
  .run 2 7 57,
  .loop 0x60009b16 188 0x603e2060 32 3,
  .run 0 6 21,
  .loop 0x60009be4 88 0x603e2060 32 3
]
private def e3L6Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq e3L6Caches x (p2FMmio none) e3L6Ops e3PostL5Snap
  if !fSnapCheckTree 0x60009c3c 97534 e3PostL6Regs e3PostL6Lo e3PostL6Hi s1 then none
  some s1

private theorem e3L6Run_isSome (x : BitVec 32) : (e3L6Run x).isSome = true := rfl

private theorem e3L6_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 e3PostL5Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1550 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 e3PostL6Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := e3L6Run_isSome x
  unfold e3L6Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq e3L6Caches x (p2FMmio none) e3L6Ops e3PostL5Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd e3L6Caches_valid hEnv e3L6Ops hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009c3c 97534 e3PostL6Regs e3PostL6Lo e3PostL6Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009c3c 97534 e3PostL6Regs e3PostL6Lo e3PostL6Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009c3c 97534 e3PostL6Regs e3PostL6Lo e3PostL6Hi s1; rfl
        exact absurd hc hC
      simp [hF] at hRun

private def e3L7C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007482, 9), (0x600078a6, 16), (0x600078d6, 3)])
        (.leaf [(0x600078f6, 3), (0x60009bd2, 7), (0x60009c3c, 8), (0x60009c5e, 16)]))
      (.node
        (.leaf [(0x60009c86, 9), (0x6000c3cc, 16), (0x6000c3f2, 5)])
        (.leaf [(0x6000c4ce, 16), (0x6000c502, 10), (0x6000c568, 16), (0x6000c588, 14)])))
    (.node
      (.node
        (.leaf [(0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3)])
        (.leaf [(0x6000c7a0, 13), (0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000d8e0, 6)]))
      (.node
        (.leaf [(0x6000d982, 4), (0x6000d9cc, 16), (0x6000d9f6, 16), (0x6000da24, 5)])
        (.leaf [(0x6000da40, 12), (0x6000dae8, 16), (0x6000db1a, 16),
          (0x6000db48, 16)])))) (.leaf none)
private theorem e3L7C0_valid : FCacheValid p2AvoidAll e3L7C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L7C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60006b28, 2), (0x60007498, 2), (0x600076fa, 16)])
        (.leaf [(0x6000771e, 2), (0x60007764, 16), (0x60007798, 16), (0x600077ca, 5)]))
      (.node
        (.leaf [(0x600098ea, 3), (0x60009912, 5), (0x6000997a, 9), (0x600099b4, 9)])
        (.leaf [(0x60009a1a, 9), (0x60009a54, 11), (0x60009c9e, 1), (0x60009cc0, 2)])))
    (.node
      (.node
        (.leaf [(0x6000c4ee, 16), (0x6000c51a, 2), (0x6000c52c, 16), (0x6000c556, 16)])
        (.leaf [(0x6000c576, 16), (0x6000c598, 7), (0x6000c5da, 16), (0x6000c602, 13)]))
      (.node
        (.leaf [(0x6000c62e, 3), (0x6000c7a0, 13), (0x6000c7d2, 1), (0x6000c7ee, 9)])
        (.leaf [(0x6000da30, 16), (0x6000da58, 3), (0x6000db28, 16),
          (0x6000db54, 12)])))) (.leaf none)
private theorem e3L7C1_valid : FCacheValid p2AvoidAll e3L7C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L7C2 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.leaf [(0x60006b28, 2), (0x60007760, 2), (0x600077a6, 16), (0x600077da, 8), (0x600077fa, 10)])
    (.leaf [(0x600078a6, 16), (0x600078d6, 3), (0x600078f6, 3), (0x60009a70, 5),
      (0x60009ad2, 15)])) (.leaf none)
private theorem e3L7C2_valid : FCacheValid p2AvoidAll e3L7C2 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L7Caches : Nat → FCache | 0 => e3L7C0 | 1 => e3L7C1 | _ => e3L7C2
private theorem e3L7Caches_valid : ∀ i, FCacheValid p2AvoidAll (e3L7Caches i)
  | 0 => e3L7C0_valid
  | 1 => e3L7C1_valid
  | _ + 2 => e3L7C2_valid
private def e3L7Ops : List EraseOp := [
  .run 0 10 296,
  .run 1 12 1651,
  .run 2 13 2834,
  .loop 0x60009b16 188 0x603e1000 4096 3,
  .run 0 6 29,
  .loop 0x60009be4 88 0x603e1000 4096 3
]
private def e3L7Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq e3L7Caches x (p2FMmio none) e3L7Ops e3PostL6Snap
  if !fSnapCheckTree 0x60009c3c 143306 e3PostL7Regs e3PostL7Lo e3PostL7Hi s1 then none
  some s1

private theorem e3L7Run_isSome (x : BitVec 32) : (e3L7Run x).isSome = true := rfl

private theorem e3L7_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 e3PostL6Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 45772 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 e3PostL7Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := e3L7Run_isSome x
  unfold e3L7Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq e3L7Caches x (p2FMmio none) e3L7Ops e3PostL6Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd e3L7Caches_valid hEnv e3L7Ops hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009c3c 143306 e3PostL7Regs e3PostL7Lo e3PostL7Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009c3c 143306 e3PostL7Regs e3PostL7Lo e3PostL7Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009c3c 143306 e3PostL7Regs e3PostL7Lo e3PostL7Hi s1; rfl
        exact absurd hc hC
      simp [hF] at hRun

private def e3L8C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x60007482, 9), (0x60009c3c, 16), (0x60009c62, 16), (0x60009c8a, 7),
            (0x6000c3cc, 16), (0x6000c3f2, 5)])
      (.leaf [(0x6000c4ce, 16), (0x6000c502, 10), (0x6000c568, 16), (0x6000c588, 14),
            (0x6000c5da, 16), (0x6000c602, 13)]))
    (.node
      (.leaf [(0x6000c62e, 3), (0x6000c7a0, 13), (0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000d8e0, 6),
            (0x6000d982, 4)])
      (.leaf [(0x6000d9cc, 16), (0x6000d9f6, 16), (0x6000da40, 12), (0x6000dae8, 16),
        (0x6000db1a, 16), (0x6000db48, 16)]))) (.leaf none)
private theorem e3L8C0_valid : FCacheValid p2AvoidAll e3L8C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L8C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007498, 2), (0x600075f0, 14), (0x600076fa, 14)])
        (.leaf [(0x6000772c, 16), (0x6000775c, 3), (0x600077e6, 3), (0x600077fa, 5)]))
      (.node
        (.leaf [(0x60009c9e, 1), (0x60009cc0, 3), (0x60009cea, 5)])
        (.leaf [(0x60009d5c, 9), (0x60009d96, 8), (0x6000c4ee, 16), (0x6000c51a, 2)])))
    (.node
      (.node
        (.leaf [(0x6000c52c, 16), (0x6000c556, 16), (0x6000c576, 16)])
        (.leaf [(0x6000c598, 7), (0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3)]))
      (.node
        (.leaf [(0x6000c7a0, 13), (0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000da24, 16)])
        (.leaf [(0x6000da48, 8), (0x6000dae8, 16), (0x6000db1a, 16),
          (0x6000db48, 16)])))) (.leaf none)
private theorem e3L8C1_valid : FCacheValid p2AvoidAll e3L8C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L8C2 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.leaf [(0x60007610, 5), (0x60007624, 16), (0x60007690, 16), (0x600076c8, 7), (0x60007804, 5)])
    (.leaf [(0x60009dae, 12), (0x60013df4, 2), (0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2),
      (0x60013eee, 3)])) (.leaf none)
private theorem e3L8C2_valid : FCacheValid p2AvoidAll e3L8C2 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def e3L8Caches : Nat → FCache | 0 => e3L8C0 | 1 => e3L8C1 | _ => e3L8C2
private theorem e3L8Caches_valid : ∀ i, FCacheValid p2AvoidAll (e3L8Caches i)
  | 0 => e3L8C0_valid
  | 1 => e3L8C1_valid
  | _ + 2 => e3L8C2_valid
private def e3L8Ops : List EraseOp := [
  .run 0 10 296,
  .run 1 11 815,
  .run 2 8 126
]
private def e3L8Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq e3L8Caches x (p2FMmio none) e3L8Ops e3PostL7Snap
  if !fSnapCheckTree 0x60009df0 144543 e3PostLoopsRegs e3PostLoopsLo e3PostLoopsHi s1 then none
  some s1

private theorem e3L8Run_isSome (x : BitVec 32) : (e3L8Run x).isSome = true := rfl

private theorem e3L8_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 e3PostL7Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1237 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 e3PostLoopsSnap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := e3L8Run_isSome x
  unfold e3L8Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq e3L8Caches x (p2FMmio none) e3L8Ops e3PostL7Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd e3L8Caches_valid hEnv e3L8Ops hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009df0 144543 e3PostLoopsRegs e3PostLoopsLo e3PostLoopsHi s1 =
      true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009df0 144543 e3PostLoopsRegs e3PostLoopsLo e3PostLoopsHi s1 =
        false := by
        cases hc : fSnapCheckTree 0x60009df0 144543 e3PostLoopsRegs e3PostLoopsLo e3PostLoopsHi s1
        rfl; exact absurd hc hC
      simp [hF] at hRun

private def e3CRun (x : BitVec 32) : Option FState := do
  if !(e3PostLoopsSnap.pc == 0x6000_9df0 && e3PostLoopsSnap.regs.get 8 == 0x603d_b000) then none
  let s1 ← fRun e3CacheC x (p2FMmio none) 3 3 e3PostLoopsSnap
  let s2 ← fRun e3CacheC x (p2FMmio none) 12 1125 s1
  if !(s2.pc == 0x6000_6a44 && s2.regs.get 2 == 0x611f_f9cc && s2.regs.get 19 == 0x4074_6564 &&
    s2.regs.get 20 == 0x2076_6564 && s2.sramHi.get 6 3705 == 1) then none
  let s3 ← fRun e3CacheC x (p2FMmio none) 5 13 s2
  if !(s3.pc == 0x6002_0000) then none
  some s3

private theorem e3CRun_isSome (x : BitVec 32) : (e3CRun x).isSome = true := rfl

private theorem e3C_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 e3PostLoopsSnap st0) :
    ∃ (stAfterOwc stSkip stBoot1 : MmioState 32),
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 3 st0 stAfterOwc ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1125 stAfterOwc stSkip ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 13 stSkip stBoot1 ∧
      st0.mach.pc = pc64 0x6000_9df0#32 ∧
      st0.mach.data.regs.get .s0 = ONEWAY2_START ∧
      memLoadU32 st0.mach.data.dmem (owcAddr OWC_DEVELOPER_MODE) 15#32 ∧
      stSkip.mach.pc = pc64 0x6000_6a44#32 ∧
      Bao1xMmioMemLayout stSkip.mach.data.dmem ∧
      stSkip.mach.data.regs.get .sp = 0x611f_f9cc#32 ∧
      memLoadU32 stSkip.mach.data.dmem (0x611f_f9cc#32 + 24#32) 1#32 ∧
      stSkip.mach.data.regs.get .s3 = 0x4074_6564#32 ∧
      stSkip.mach.data.regs.get .s4 = 0x2076_6564#32 ∧
      stBoot1.mach.pc = pc64 BOOT1_START ∧
      FiveCoreRealMemInv x stBoot1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem stBoot1.mach.data.dmem ∧
      Boot0NoBioMmio st0 stBoot1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := e3CRun_isSome x
  unfold e3CRun at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  have hOk0 : (e3PostLoopsSnap.pc == 0x6000_9df0 &&
    e3PostLoopsSnap.regs.get 8 == 0x603d_b000) = true := by decide
  simp only [hOk0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRun
  simp only [Bool.and_eq_true, beq_iff_eq] at hOk0
  cases h1 : fRun e3CacheC x (p2FMmio none) 3 3 e3PostLoopsSnap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRun_sound env 3 3 e3CacheC_valid hEnv hInv hM0 h1
    cases h2 : fRun e3CacheC x (p2FMmio none) 12 1125 s1 with
    | none => rw [h2] at hRun; cases hRun
    | some s2 =>
      rw [h2] at hRun; dsimp only at hRun
      obtain ⟨st2, hB2, hInv2, hNs2, hNb2, _, hM2⟩ :=
        fRun_sound env 12 1125 e3CacheC_valid hEnv hInv1 hM1 h2
      split at hRun
      · cases hRun
      · rename_i hC2
        have hOk2 : (s2.pc == 0x6000_6a44 && s2.regs.get 2 == 0x611f_f9cc &&
          s2.regs.get 19 == 0x4074_6564 && s2.regs.get 20 == 0x2076_6564 &&
          s2.sramHi.get 6 3705 == 1) = true := by
          cases hc : (s2.pc == 0x6000_6a44 && s2.regs.get 2 == 0x611f_f9cc &&
            s2.regs.get 19 == 0x4074_6564 && s2.regs.get 20 == 0x2076_6564 &&
            s2.sramHi.get 6 3705 == 1)
          · exfalso; exact hC2 (by simp [hc])
          · rfl
        simp only [Bool.and_eq_true, beq_iff_eq] at hOk2
        cases h3 : fRun e3CacheC x (p2FMmio none) 5 13 s2 with
        | none => rw [h3] at hRun; cases hRun
        | some s3 =>
          rw [h3] at hRun; dsimp only at hRun
          split at hRun
          · cases hRun
          · rename_i hC3
            have hOk3 : s3.pc = 0x6002_0000 := by
              cases hc : (s3.pc == 0x6002_0000); exfalso
              exact hC3 (by simp [hc]); exact beq_iff_eq.mp hc
            obtain ⟨st3, hB3, hInv3, hNs3, hNb3, _, hM3⟩ :=
              fRun_sound env 5 13 e3CacheC_valid hEnv hInv2 hM2 h3
            have hOwc85 : memLoadU32 st0.mach.data.dmem (owcAddr OWC_DEVELOPER_MODE) 15#32 := by
              unfold memLoadU32; rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
              have hG : ∀ j < 4,
                st0.mach.data.dmem.get? (owcAddr OWC_DEVELOPER_MODE + BitVec.ofNat 32 j) =
                  some (realOwcByteAt (32 * OWC_DEVELOPER_MODE + j)) := fun j hj => by
                have hA : owcAddr OWC_DEVELOPER_MODE + BitVec.ofNat 32 j =
                    ONEWAY_START + BitVec.ofNat 32 (32 * OWC_DEVELOPER_MODE + j) := by
                  unfold owcAddr OWC_DEVELOPER_MODE
                  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
                rw [hA]
                exact hInv.2.2.2.1 (32 * OWC_DEVELOPER_MODE +
                  j) (by unfold OWC_DEVELOPER_MODE; omega)
              change (([0, 1, 2,
                3].map fun j =>
                st0.mach.data.dmem.get? (owcAddr OWC_DEVELOPER_MODE +
                BitVec.ofNat 32 j)).mapM id).map Int.ofBytes = _
              simp only [List.map_cons, List.map_nil, hG 0 (by decide), hG 1 (by decide),
                hG 2 (by decide), hG 3 (by decide)]
              decide
            have hUseSkip : memLoadU32 st2.mach.data.dmem (0x611f_f9cc#32 + 24#32) 1#32 := by
              have h := hM2.2.2.2.2.2 3705 (by decide) (by rw [hOk2.2]; decide)
              rw [hOk2.2] at h
              rwa [show RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * 3705) =
                0x611f_f9cc#32 + 24#32 by decide] at h
            refine ⟨st1, st2, st3, hB1, hB2, hB3,
              by rw [hM0.2.1, hOk0.1],
              by
                have := hM0.2.2.2.1 .s0
                  (by change e3PostLoopsSnap.regs.get 8 < FUnk; rw [hOk0.2]; decide)
                change _ = BitVec.ofNat 32 (e3PostLoopsSnap.regs.get 8) at this
                rw [hOk0.2] at this; exact this,
              hOwc85,
              by rw [hM2.2.1, hOk2.1.1.1.1],
              hInv2.1,
              by
                have := hM2.2.2.2.1 .sp
                  (by change s2.regs.get 2 < FUnk; rw [hOk2.1.1.1.2]; decide)
                change _ = BitVec.ofNat 32 (s2.regs.get 2) at this
                rw [hOk2.1.1.1.2] at this; exact this,
              hUseSkip,
              by
                have := hM2.2.2.2.1 .s3
                  (by change s2.regs.get 19 < FUnk; rw [hOk2.1.1.2]; decide)
                change _ = BitVec.ofNat 32 (s2.regs.get 19) at this
                rw [hOk2.1.1.2] at this; exact this,
              by
                have := hM2.2.2.2.1 .s4
                  (by change s2.regs.get 20 < FUnk; rw [hOk2.1.2]; decide)
                change _ = BitVec.ofNat 32 (s2.regs.get 20) at this
                rw [hOk2.1.2] at this; exact this,
              by rw [hM3.2.1, hOk3]; rfl,
              hInv3, nonSramEq_trans hNs1 (nonSramEq_trans hNs2 hNs3),
              boot0NoBioMmio_trans_steps hB1.1 (boot0Steps_trans hB2.1 hB3.1) hNb1
                (boot0NoBioMmio_trans_steps hB2.1 hB3.1 hNb2 hNb3)⟩

public section

/-- **Phase 3 Tail (`stValRet 0x6000_5c2a → stBoot1 0x6002_0000`, `145,684` steps, `<= std3`):**
Constructively inhabits `EraseSecretsRun` AND all post-`validate_image` fields of `RustEntryBootRun`
under **any** `env` with `EnvNonDigestEq env fiveCoreBaseEnv`, avoiding `p2AvoidAll` on every step!
-/
theorem fiveCore_erase3_trace (env : MmioEnv 32) {x : BitVec 32} {stValRet : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x stValRet.mach.data.dmem)
    (hM : FStateMatches stValRet.tick erase3StartSnap stValRet) :
    ∃ (stAfterDisc stAfterGuard stAfterDevChk stAfterErase stSkip stBoot1 : MmioState 32),
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 145684 stValRet stBoot1 ∧
      Boot0Steps env 2 stValRet stAfterDisc ∧
      Boot0Steps env 5 stAfterDisc stAfterGuard ∧
      Boot0Steps env 8 stAfterGuard stAfterDevChk ∧
      Nonempty (EraseSecretsRun env stAfterDevChk stAfterErase) ∧
      Boot0Steps env 1125 stAfterErase stSkip ∧
      Boot0Steps env 13 stSkip stBoot1 ∧
      stValRet.mach.data.regs.get .sp = 0x611f_f9cc#32 ∧
      stSkip.mach.pc = pc64 0x6000_6a44#32 ∧
      Bao1xMmioMemLayout stSkip.mach.data.dmem ∧
      stSkip.mach.data.regs.get .sp = 0x611f_f9cc#32 ∧
      memLoadU32 stSkip.mach.data.dmem (0x611f_f9cc#32 + 24#32) 1#32 ∧
      stSkip.mach.data.regs.get .s3 = stAfterDevChk.mach.data.regs.get .s3 ∧
      stSkip.mach.data.regs.get .s4 = stAfterDevChk.mach.data.regs.get .s4 ∧
      stBoot1.mach.pc = pc64 BOOT1_START ∧
      FiveCoreRealMemInv x stBoot1.mach.data.dmem ∧
      NonSramEq stValRet.mach.data.dmem stBoot1.mach.data.dmem ∧
      Boot0NoBioMmio stValRet stBoot1 := by
  obtain ⟨stAfterDisc, stAfterGuard, stAfterDevChk, stCuZero, stAfterCuZero, stCuLo, stAfterCuLo,
    stCuHi, stAfterCuHi, stCuEn,
    hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9, hB10, hPcDev, hS3Dev, hS4Dev,
    hLayZ, hPcZ, hA5Z, hLayLo, hPcLo, hA4Lo, hA0Lo, hLayHi, hPcHi, hA4Hi, hA0Hi,
    hLayEn, hPcEn, hT0En, hInvA1, hNsA1, hNbA1, hMA1⟩ :=
    e3A1_sound env hNd hInv hM
  obtain ⟨stAfterCuEn, stRrc, stAfterRrc, stAoram, stAfterAoram,
    hB11, hB12, hB13, hB14, hB15,
    hLayRrc, hPcRrc, hLayAo, hPcAo,
    hInvA2, hNsA2, hNbA2, hMA2⟩ := e3A2_sound env hNd hInvA1 hMA1
  obtain ⟨stL0, hBL0, hInvL0, hNsL0, hNbL0, hML0⟩ := e3L0_sound env hNd hInvA2 hMA2
  obtain ⟨stL1, hBL1, hInvL1, hNsL1, hNbL1, hML1⟩ := e3L1_sound env hNd hInvL0 hML0
  obtain ⟨stL2, hBL2, hInvL2, hNsL2, hNbL2, hML2⟩ := e3L2_sound env hNd hInvL1 hML1
  obtain ⟨stL3, hBL3, hInvL3, hNsL3, hNbL3, hML3⟩ := e3L3_sound env hNd hInvL2 hML2
  obtain ⟨stL4, hBL4, hInvL4, hNsL4, hNbL4, hML4⟩ := e3L4_sound env hNd hInvL3 hML3
  obtain ⟨stL5, hBL5, hInvL5, hNsL5, hNbL5, hML5⟩ := e3L5_sound env hNd hInvL4 hML4
  obtain ⟨stL6, hBL6, hInvL6, hNsL6, hNbL6, hML6⟩ := e3L6_sound env hNd hInvL5 hML5
  obtain ⟨stL7, hBL7, hInvL7, hNsL7, hNbL7, hML7⟩ := e3L7_sound env hNd hInvL6 hML6
  obtain ⟨stOwc, hBL8, hInvL8, hNsL8, hNbL8, hML8⟩ := e3L8_sound env hNd hInvL7 hML7
  obtain ⟨stAfterOwc, stSkip, stBoot1, hBC1, hBC2, hBC3,
    hPcOwc, hS0Owc, hOwcMem, hPcSkip, hLaySkip, hSpSkip, hUseSkip, hS3Skip, hS4Skip,
    hPcBoot1, hInvBoot1, hNsC, hNbC⟩ := e3C_sound env hNd hInvL8 hML8
  have hBA1 := boot0StepsAvoids_trans hB1 (boot0StepsAvoids_trans hB2 (boot0StepsAvoids_trans hB3
    (boot0StepsAvoids_trans hB4 (boot0StepsAvoids_trans hB5 (boot0StepsAvoids_trans hB6
      (boot0StepsAvoids_trans hB7
        (boot0StepsAvoids_trans hB8 (boot0StepsAvoids_trans hB9 hB10))))))))
  have hBA2 := boot0StepsAvoids_trans hB11 (boot0StepsAvoids_trans hB12 (boot0StepsAvoids_trans hB13
    (boot0StepsAvoids_trans hB14 hB15)))
  have hBL_03 :=
    boot0StepsAvoids_trans hBL0 (boot0StepsAvoids_trans hBL1 (boot0StepsAvoids_trans hBL2 hBL3))
  have hBL_48 :=
    boot0StepsAvoids_trans hBL4
    (boot0StepsAvoids_trans hBL5 (boot0StepsAvoids_trans hBL6 (boot0StepsAvoids_trans hBL7 hBL8)))
  have hBL := boot0StepsAvoids_trans hBL_03 hBL_48
  have hBC := boot0StepsAvoids_trans hBC1 (boot0StepsAvoids_trans hBC2 hBC3)
  have hBAll :=
    boot0StepsAvoids_trans hBA1 (boot0StepsAvoids_trans hBA2 (boot0StepsAvoids_trans hBL hBC))
  have hNbL03 :=
    boot0NoBioMmio_trans_steps hBL0.1
    (boot0Steps_trans hBL1.1 (boot0Steps_trans hBL2.1 hBL3.1)) hNbL0
    (boot0NoBioMmio_trans_steps hBL1.1 (boot0Steps_trans hBL2.1 hBL3.1) hNbL1
      (boot0NoBioMmio_trans_steps hBL2.1 hBL3.1 hNbL2 hNbL3))
  have hNbL48 :=
    boot0NoBioMmio_trans_steps hBL4.1
    (boot0Steps_trans hBL5.1 (boot0Steps_trans hBL6.1 (boot0Steps_trans hBL7.1 hBL8.1))) hNbL4
    (boot0NoBioMmio_trans_steps hBL5.1 (boot0Steps_trans hBL6.1 (boot0Steps_trans hBL7.1 hBL8.1))
      hNbL5
      (boot0NoBioMmio_trans_steps hBL6.1 (boot0Steps_trans hBL7.1 hBL8.1) hNbL6
        (boot0NoBioMmio_trans_steps hBL7.1 hBL8.1 hNbL7 hNbL8)))
  have hNbL := boot0NoBioMmio_trans_steps hBL_03.1 hBL_48.1 hNbL03 hNbL48
  have hNbAll :=
    boot0NoBioMmio_trans_steps hBA1.1 (boot0Steps_trans hBA2.1 (boot0Steps_trans hBL.1 hBC.1)) hNbA1
    (boot0NoBioMmio_trans_steps hBA2.1 (boot0Steps_trans hBL.1 hBC.1) hNbA2
      (boot0NoBioMmio_trans_steps hBL.1 hBC.1 hNbL hNbC))
  have hEraseRun : EraseSecretsRun env stAfterDevChk stAfterOwc :=
    { entryPc := hPcDev
    , stCuZero := stCuZero, stAfterCuZero := stAfterCuZero
    , stCuLo := stCuLo, stAfterCuLo := stAfterCuLo
    , stCuHi := stCuHi, stAfterCuHi := stAfterCuHi
    , stCuEn := stCuEn, stAfterCuEn := stAfterCuEn
    , vLo := 1#32, vHi := 5#32
    , hCuZeroLay := hLayZ, hCuZeroPc := hPcZ, hCuZeroA5 := hA5Z, hCuZeroStep := hB5.1
    , hCuLoLay := hLayLo, hCuLoPc := hPcLo, hCuLoA4 := hA4Lo, hCuLoA0 := hA0Lo, hCuLoStep := hB7.1
    , hCuHiLay := hLayHi, hCuHiPc := hPcHi, hCuHiA4 := hA4Hi, hCuHiA0 := hA0Hi, hCuHiStep := hB9.1
    , hCuEnLay := hLayEn, hCuEnPc := hPcEn, hCuEnT0 := hT0En, hCuEnStep := hB11.1
    , stRrc := stRrc, stAfterRrc := stAfterRrc
    , hRrcLay := hLayRrc, hRrcPc := hPcRrc, hRrcStep := hB13.1
    , stAoram := stAoram, stAfterAoram := stAfterAoram
    , hAoramLay := hLayAo, hAoramPc := hPcAo, hAoramStep := hB15.1
    , stOwc := stOwc, stAfterOwc := stAfterOwc, owc85Val := 15#32
    , hOwcPc := hPcOwc, hOwcS0 := hS0Owc, hOwcMem := hOwcMem, hOwcStep := hBC1.1
    , hToCuZero := ⟨39, hB4.1⟩
    , hZeroToLo := ⟨1038, hB6.1⟩
    , hLoToHi := ⟨127, hB8.1⟩
    , hHiToEn := ⟨113, hB10.1⟩
    , hEnToRrc := ⟨21, hB12.1⟩
    , hRrcToAoram := ⟨768, hB14.1⟩
    , hAoramToOwc := ⟨_, hBL.1⟩
    , hOwcToRet := ⟨0, .refl (cfg := bao1xCfg) _⟩ }
  exact ⟨stAfterDisc, stAfterGuard, stAfterDevChk, stAfterOwc, stSkip, stBoot1,
    hBAll, hB1.1, hB2.1, hB3.1, ⟨hEraseRun⟩, hBC2.1, hBC3.1,
    hM.2.2.2.1 .sp (by decide), hPcSkip, hLaySkip, hSpSkip, hUseSkip,
    hS3Skip.trans hS3Dev.symm, hS4Skip.trans hS4Dev.symm,
    hPcBoot1, hInvBoot1,
    nonSramEq_trans hNsA1 (nonSramEq_trans hNsA2 (nonSramEq_trans hNsL0
      (nonSramEq_trans hNsL1 (nonSramEq_trans hNsL2 (nonSramEq_trans hNsL3
        (nonSramEq_trans hNsL4
          (nonSramEq_trans hNsL5
          (nonSramEq_trans hNsL6 (nonSramEq_trans hNsL7 (nonSramEq_trans hNsL8 hNsC)))))))))),
    hNbAll⟩

end -- public section

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_erase3_trace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_erase3_trace

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
