/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0CuHelper
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Phase 2 Erase Module (`FiveCoreBoot0Sc1Erase2`, `tick 6192831 → 6342452`, `149621` steps)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`, zero `maxRecDepth`/`maxHeartbeats`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public def sc1Erase2StartRegs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009be0), (2, 0x611ff91c), (5, 0x64)])
        (.leaf [(6, 0x60015bd1), (7, 0xd1b71759), (8, 0x603dc000), (9, 0x0)]))
      (.node
        (.leaf [(10, 0x603e2000), (11, 0x0), (12, 0x3)])
        (.leaf [(13, 0x1000), (14, 0x2000), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x1), (18, 0x3), (19, 0x54)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954)])
        (.leaf [(28, 0x2710), (29, 0x2), (30, 0x98967f), (31, 0x9)]))))
@[expose] public def sc1Erase2StartLo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
@[expose] public def sc1Erase2StartHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8)])
          (.leaf [(3443, 0xe5c2c32f), (3445, 0xd2882301), (3447, 0x9dfb8802), (3634, 0x310000ff)]))
        (.node
          (.leaf [(3635, 0x31000003), (3657, 0x611ffc84), (3660, 0x4)])
          (.leaf [(3661, 0x603e0000), (3662, 0x10000), (3663, 0x603dc000), (3664, 0x2000)])))
      (.node
        (.node
          (.leaf [(3665, 0x60015ad4), (3666, 0x0), (3686, 0x0)])
          (.leaf [(3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000)]))
        (.node
          (.leaf [(3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5)])
          (.leaf [(3694, 0x60014128), (3695, 0x611ffc94), (3696, 0x4b), (3697, 0x0)]))))
    (.node
      (.node
        (.node
          (.leaf [(3698, 0x60005836), (3705, 0x1), (3758, 0xdafdef1c)])
          (.leaf [(3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4)]))
        (.node
          (.leaf [(3763, 0x83e44ad3), (3764, 0xad464e5a), (3765, 0xc73b619a)])
          (.leaf [(3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82), (3769, 0x20f52ebe)])))
      (.node
        (.node
          (.leaf [(3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb)])
          (.leaf [(3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca)]))
        (.node
          (.leaf [(3805, 0x11), (3819, 0x0), (3820, 0x0)])
          (.leaf [(3874, 0x0), (3875, 0xffffffff), (4046, 0x2), (4047, 0x611ffbc0)])))))
@[expose] public def sc1Erase2StartSnap : FState :=
  mkFSnapTree 0x60009c3c 0 sc1Erase2StartRegs sc1Erase2StartLo sc1Erase2StartHi

private def fiveCore_sc1_erase2G0Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x600097be), (2, 0x611ff5cc), (5, 0x7)])
        (.leaf [(6, 0x60013df4), (7, 0x6), (8, 0x0), (9, 0x611ff5d4)]))
      (.node
        (.leaf [(10, 0x4), (11, 0x3), (12, 0x0)])
        (.leaf [(13, 0x2), (14, 0x50300020), (15, 0xe0002000), (16, 0x1)])))
    (.node
      (.node
        (.leaf [(17, 0x30000), (18, 0x611ff92c), (19, 0x8)])
        (.leaf [(20, 0x611ffef5), (21, 0x2), (22, 0x3f), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60014e78), (25, 0x7), (26, 0x611ffbc0), (27, 0x0)])
        (.leaf [(28, 0x5), (29, 0x2), (30, 0x98967f), (31, 0x50300020)]))))
private def fiveCore_sc1_erase2G0Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase2G0Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8)])
          (.leaf [(3443, 0xe5c2c32f), (3445, 0xd2882301), (3447, 0x9dfb8802)]))
        (.node
          (.leaf [(3650, 0x60014128), (3651, 0x611ffc94), (3652, 0x4b)])
          (.leaf [(3653, 0x0), (3654, 0x600097be), (3657, 0x611ffc84)])))
      (.node
        (.node
          (.leaf [(3659, 0xe0002000), (3686, 0x0), (3687, 0x611ffbc0)])
          (.leaf [(3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000)]))
        (.node
          (.leaf [(3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5)])
          (.leaf [(3694, 0x60014128), (3695, 0x611ffc94), (3696, 0x4b), (3697, 0x0)]))))
    (.node
      (.node
        (.node
          (.leaf [(3698, 0x600058e2), (3705, 0x1), (3760, 0x1af96af5)])
          (.leaf [(3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3)]))
        (.node
          (.leaf [(3764, 0xad464e5a), (3765, 0xc73b619a), (3766, 0xa9e956cf)])
          (.leaf [(3767, 0x1a65baf7), (3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9)])))
      (.node
        (.node
          (.leaf [(3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1)])
          (.leaf [(3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca)]))
        (.node
          (.leaf [(3805, 0x13), (3819, 0xef4adafd), (3820, 0xdd19)])
          (.leaf [(3874, 0x0), (3875, 0xffffffff), (4046, 0x2), (4047, 0x611ffbc0)])))))
private def fiveCore_sc1_erase2G0Snap : FState :=
  mkFSnapTree 0x60007f74 1712 fiveCore_sc1_erase2G0Regs fiveCore_sc1_erase2G0Lo
    fiveCore_sc1_erase2G0Hi

private def fiveCore_sc1_erase2G0C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007482, 9), (0x60009c3c, 16), (0x60009c62, 16)])
        (.leaf [(0x60009c8a, 8), (0x60009cc0, 3), (0x60009cea, 9), (0x6000c3cc, 16)]))
      (.node
        (.leaf [(0x6000c3f2, 5), (0x6000c4ce, 16), (0x6000c502, 12)])
        (.leaf [(0x6000c52c, 16), (0x6000c556, 16), (0x6000c576, 16), (0x6000c598, 7)])))
    (.node
      (.node
        (.leaf [(0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3)])
        (.leaf [(0x6000c7a0, 13), (0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000d8e0, 6)]))
      (.node
        (.leaf [(0x6000d982, 4), (0x6000d9cc, 16), (0x6000d9f6, 16), (0x6000da24, 16)])
        (.leaf [(0x6000da48, 8), (0x6000dae8, 16), (0x6000db1a, 16),
          (0x6000db48, 16)])))) (.leaf none)
private theorem fiveCore_sc1_erase2G0C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G0C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G0C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60000618, 9), (0x6000066c, 11), (0x60005836, 7), (0x6000585c, 1)])
        (.node
          (.leaf [(0x6000587e, 4), (0x60005896, 9)])
          (.leaf [(0x600058d0, 7), (0x600075f0, 16), (0x60007614, 3)])))
      (.node
        (.leaf [(0x60007624, 16), (0x60007690, 16), (0x600076c8, 7), (0x600076fa, 14)])
        (.node
          (.leaf [(0x6000772c, 16), (0x6000775c, 3)])
          (.leaf [(0x600077e6, 3), (0x600077fa, 10), (0x60007f3e, 16)]))))
    (.node
      (.node
        (.leaf [(0x60007f6c, 16), (0x60007f98, 16), (0x60007fce, 16), (0x60008008, 5)])
        (.node
          (.leaf [(0x6000978e, 16), (0x600097ae, 5)])
          (.leaf [(0x60009d0c, 6), (0x60009d5c, 9), (0x60009d96, 16)])))
      (.node
        (.node
          (.leaf [(0x60009dc2, 4), (0x60009df0, 3)])
          (.leaf [(0x60009e1c, 2), (0x60009e56, 16), (0x60009e78, 2)]))
        (.node
          (.leaf [(0x60013df4, 2), (0x60013e68, 8)])
          (.leaf [(0x60013e98, 16), (0x60013ece, 2), (0x60013eee, 3)]))))) (.leaf none)
private theorem fiveCore_sc1_erase2G0C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G0C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G0Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase2G0C0 else fiveCore_sc1_erase2G0C1
private theorem fiveCore_sc1_erase2G0Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase2G0Caches ci) := by
  unfold fiveCore_sc1_erase2G0Caches; split
  · exact fiveCore_sc1_erase2G0C0_valid
  · exact fiveCore_sc1_erase2G0C1_valid
private def fiveCore_sc1_erase2G0Ops : List EraseOp := [.run 0 11 602, .run 1 12 1110]
private def fiveCore_sc1_erase2G0Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase2G0Caches x
    (p2FMmio none) fiveCore_sc1_erase2G0Ops sc1Erase2StartSnap
  if !fSnapCheckTree 0x60007f74 1712 fiveCore_sc1_erase2G0Regs fiveCore_sc1_erase2G0Lo
    fiveCore_sc1_erase2G0Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase2G0Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase2G0Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase2G0_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 sc1Erase2StartSnap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1712 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase2G0Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase2G0Run_isSome x
  unfold fiveCore_sc1_erase2G0Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase2G0Caches x
    (p2FMmio none) fiveCore_sc1_erase2G0Ops sc1Erase2StartSnap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase2G0Caches_valid hEnv fiveCore_sc1_erase2G0Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60007f74 1712 fiveCore_sc1_erase2G0Regs fiveCore_sc1_erase2G0Lo
      fiveCore_sc1_erase2G0Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60007f74 1712 fiveCore_sc1_erase2G0Regs fiveCore_sc1_erase2G0Lo
        fiveCore_sc1_erase2G0Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60007f74 1712 fiveCore_sc1_erase2G0Regs fiveCore_sc1_erase2G0Lo
          fiveCore_sc1_erase2G0Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase2G1Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60008168), (2, 0x611ff5cc), (5, 0xe0002000)])
        (.leaf [(6, 0x60013df4), (7, 0xc), (8, 0x0), (9, 0x611ff614)]))
      (.node
        (.leaf [(10, 0xe0002010), (11, 0x611ff908), (12, 0x0)])
        (.leaf [(13, 0x0), (14, 0x0), (15, 0x3), (16, 0x611ff614)])))
    (.node
      (.node
        (.leaf [(17, 0x60014644), (18, 0x611ff92c), (19, 0x8)])
        (.leaf [(20, 0x611ffef5), (21, 0x2), (22, 0x3f), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60014e78), (25, 0x7), (26, 0x611ffbc0), (27, 0x0)])
        (.leaf [(28, 0xe), (29, 0x40000), (30, 0x98967f), (31, 0x611ff900)]))))
private def fiveCore_sc1_erase2G1Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase2G1Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8), (3442, 0xa)])
            (.leaf [(3443, 0xe5c2c32f), (3444, 0x8), (3445, 0xd2882301), (3446, 0x8),
                  (3447, 0x9dfb8802)]))
          (.node
            (.leaf [(3448, 0x4), (3450, 0x8), (3452, 0x8), (3454, 0x8)])
            (.leaf [(3456, 0x8), (3458, 0x1), (3460, 0x2), (3461, 0xffffffff), (3462, 0xff)])))
        (.node
          (.node
            (.leaf [(3463, 0x0), (3464, 0x4), (3465, 0x3ffff), (3466, 0x3)])
            (.leaf [(3467, 0x0), (3468, 0x2), (3469, 0xffffffff), (3470, 0xff), (3471, 0x8)]))
          (.node
            (.leaf [(3472, 0x4), (3473, 0x3ffff), (3474, 0x3), (3475, 0x2)])
            (.leaf [(3476, 0x2), (3477, 0xffffffff), (3478, 0xff), (3479, 0x10), (3480, 0x4)]))))
      (.node
        (.node
          (.node
            (.leaf [(3481, 0x3ffff), (3482, 0x3), (3483, 0x4), (3484, 0x2)])
            (.leaf [(3485, 0xffffffff), (3486, 0xff), (3487, 0x18), (3488, 0x4), (3489, 0x3ffff)]))
          (.node
            (.leaf [(3490, 0x3), (3491, 0x6), (3492, 0x3), (3493, 0xffffffff)])
            (.leaf [(3494, 0xff), (3495, 0x0), (3496, 0x4), (3497, 0x3ffff), (3498, 0x3)])))
        (.node
          (.node
            (.leaf [(3499, 0x8), (3500, 0x3), (3501, 0xffffffff), (3502, 0xff)])
            (.leaf [(3503, 0x8), (3504, 0x4), (3505, 0x3ffff), (3506, 0x3), (3507, 0xa)]))
          (.node
            (.leaf [(3508, 0x3), (3509, 0xffffffff), (3510, 0xff), (3511, 0x10), (3512, 0x4)])
            (.leaf [(3513, 0x3ffff), (3514, 0x3), (3515, 0xc), (3516, 0x3), (3517, 0xffffffff)])))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3518, 0xff), (3519, 0x18), (3520, 0x4), (3521, 0x3ffff)])
            (.leaf [(3522, 0x3), (3523, 0xe), (3524, 0x2), (3525, 0xffffffff), (3526, 0xff)]))
          (.node
            (.leaf [(3527, 0x0), (3528, 0x4), (3529, 0x3ffff), (3530, 0x3)])
            (.leaf [(3531, 0x0), (3532, 0x2), (3533, 0xffffffff), (3534, 0xff), (3535, 0x8)])))
        (.node
          (.node
            (.leaf [(3536, 0x4), (3537, 0x3ffff), (3538, 0x3), (3539, 0x2)])
            (.leaf [(3540, 0x2), (3541, 0xffffffff), (3542, 0xff), (3548, 0x2),
                  (3581, 0x611ff610)]))
          (.node
            (.leaf [(3582, 0x0), (3634, 0xff), (3635, 0x10), (3650, 0x60014128),
                  (3651, 0x611ffc94)])
            (.leaf [(3652, 0x4b), (3653, 0x0), (3654, 0x600097be), (3657, 0x611ffc84),
                  (3686, 0x0)]))))
      (.node
        (.node
          (.node
            (.leaf [(3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000)])
            (.leaf [(3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5), (3694, 0x60014128),
                  (3695, 0x611ffc94)]))
          (.node
            (.leaf [(3696, 0x4b), (3697, 0x0), (3698, 0x600058e2), (3705, 0x1)])
            (.leaf [(3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3),
                  (3764, 0xad464e5a)])))
        (.node
          (.node
            (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82)])
            (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb),
                  (3773, 0x2445c3e1)]))
          (.node
            (.leaf [(3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x13),
                  (3819, 0xef4adafd)])
            (.leaf [(3820, 0xdd19), (3874, 0x0), (3875, 0xffffffff), (4046, 0x2),
                  (4047, 0x611ffbc0)]))))))
private def fiveCore_sc1_erase2G1Snap : FState :=
  mkFSnapTree 0x600081da 2992 fiveCore_sc1_erase2G1Regs fiveCore_sc1_erase2G1Lo
    fiveCore_sc1_erase2G1Hi

private def fiveCore_sc1_erase2G1Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunCoreUserBody x fiveCore_sc1_erase2G0Snap
  if !fSnapCheckTree 0x600081da 2992 fiveCore_sc1_erase2G1Regs fiveCore_sc1_erase2G1Lo
    fiveCore_sc1_erase2G1Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase2G1Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase2G1Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase2G1_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase2G0Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1280 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase2G1Snap st1 := by
  have hRun := fiveCore_sc1_erase2G1Run_isSome x
  unfold fiveCore_sc1_erase2G1Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunCoreUserBody x fiveCore_sc1_erase2G0Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨_, _, _, _, st1, _, _, _, _, _, hB1, _, _, _, _, _, _, _, _, _, _, _, hInv1, hNs1, hNb1,
      hM1⟩ :=
      fRunCoreUserBody_sound env hNd hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x600081da 2992 fiveCore_sc1_erase2G1Regs fiveCore_sc1_erase2G1Lo
      fiveCore_sc1_erase2G1Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x600081da 2992 fiveCore_sc1_erase2G1Regs fiveCore_sc1_erase2G1Lo
        fiveCore_sc1_erase2G1Hi s1 = false := by
        cases hc : fSnapCheckTree 0x600081da 2992 fiveCore_sc1_erase2G1Regs fiveCore_sc1_erase2G1Lo
          fiveCore_sc1_erase2G1Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase2G2Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009ae0), (2, 0x611ff91c), (5, 0xe0002000)])
        (.leaf [(6, 0x60013df4), (7, 0xc), (8, 0x603dc000), (9, 0xdd19ef)]))
      (.node
        (.leaf [(10, 0x603e20a0), (11, 0x0), (12, 0x3)])
        (.leaf [(13, 0x603e2081), (14, 0x3), (15, 0x0), (16, 0x0)])))
    (.node
      (.node
        (.leaf [(17, 0x60014644), (18, 0x3), (19, 0x0)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954)])
        (.leaf [(28, 0xe), (29, 0x40000), (30, 0x98967f), (31, 0x611ff900)]))))
private def fiveCore_sc1_erase2G2Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase2G2Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8), (3442, 0xa)])
            (.leaf [(3443, 0xe5c2c32f), (3444, 0x8), (3445, 0xd2882301), (3446, 0x8),
                  (3447, 0x9dfb8802)]))
          (.node
            (.leaf [(3448, 0x4), (3450, 0x8), (3452, 0x8), (3454, 0x8)])
            (.leaf [(3456, 0x8), (3458, 0x1), (3460, 0x2), (3461, 0xffffffff), (3462, 0xff)])))
        (.node
          (.node
            (.leaf [(3463, 0x0), (3464, 0x4), (3465, 0x3ffff), (3466, 0x3)])
            (.leaf [(3467, 0x0), (3468, 0x2), (3469, 0xffffffff), (3470, 0xff), (3471, 0x8)]))
          (.node
            (.leaf [(3472, 0x4), (3473, 0x3ffff), (3474, 0x3), (3475, 0x2), (3476, 0x2)])
            (.leaf [(3477, 0xffffffff), (3478, 0xff), (3479, 0x10), (3480, 0x4),
                  (3481, 0x3ffff)]))))
      (.node
        (.node
          (.node
            (.leaf [(3482, 0x3), (3483, 0x4), (3484, 0x2), (3485, 0xffffffff)])
            (.leaf [(3486, 0xff), (3487, 0x18), (3488, 0x4), (3489, 0x3ffff), (3490, 0x3)]))
          (.node
            (.leaf [(3491, 0x6), (3492, 0x3), (3493, 0xffffffff), (3494, 0xff)])
            (.leaf [(3495, 0x0), (3496, 0x4), (3497, 0x3ffff), (3498, 0x3), (3499, 0x8)])))
        (.node
          (.node
            (.leaf [(3500, 0x3), (3501, 0xffffffff), (3502, 0xff), (3503, 0x8)])
            (.leaf [(3504, 0x4), (3505, 0x3ffff), (3506, 0x3), (3507, 0xa), (3508, 0x3)]))
          (.node
            (.leaf [(3509, 0xffffffff), (3510, 0xff), (3511, 0x10), (3512, 0x4), (3513, 0x3ffff)])
            (.leaf [(3514, 0x3), (3515, 0xc), (3516, 0x3), (3517, 0xffffffff), (3518, 0xff)])))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3519, 0x18), (3520, 0x4), (3521, 0x3ffff), (3522, 0x3)])
            (.leaf [(3523, 0xe), (3524, 0x2), (3525, 0xffffffff), (3526, 0xff), (3527, 0x0)]))
          (.node
            (.leaf [(3528, 0x4), (3529, 0x3ffff), (3530, 0x3), (3531, 0x0)])
            (.leaf [(3532, 0x2), (3533, 0xffffffff), (3534, 0xff), (3535, 0x8), (3536, 0x4)])))
        (.node
          (.node
            (.leaf [(3537, 0x3ffff), (3538, 0x3), (3539, 0x2), (3540, 0x2)])
            (.leaf [(3541, 0xffffffff), (3542, 0xff), (3548, 0x2), (3581, 0x611ff610),
                  (3582, 0x0)]))
          (.node
            (.leaf [(3634, 0xff), (3635, 0x10), (3657, 0x611ffc84), (3660, 0x4),
                  (3661, 0x603e0000)])
            (.leaf [(3662, 0x10000), (3663, 0x603dc000), (3664, 0x2000), (3665, 0x60015a80),
                  (3666, 0x0)]))))
      (.node
        (.node
          (.node
            (.leaf [(3686, 0x0), (3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78)])
            (.leaf [(3690, 0x603db000), (3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5),
                  (3694, 0x60014128)]))
          (.node
            (.leaf [(3695, 0x611ffc94), (3696, 0x4b), (3697, 0x0), (3698, 0x600058e2), (3705, 0x1)])
            (.leaf [(3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3),
                  (3764, 0xad464e5a)])))
        (.node
          (.node
            (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82)])
            (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb),
                  (3773, 0x2445c3e1)]))
          (.node
            (.leaf [(3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x13),
                  (3819, 0xdd19ef)])
            (.leaf [(3820, 0x0), (3874, 0x0), (3875, 0xffffffff), (4046, 0x2),
                  (4047, 0x611ffbc0)]))))))
private def fiveCore_sc1_erase2G2Snap : FState :=
  mkFSnapTree 0x60009bd2 5008 fiveCore_sc1_erase2G2Regs fiveCore_sc1_erase2G2Lo
    fiveCore_sc1_erase2G2Hi

private def fiveCore_sc1_erase2G2C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x600076fa, 14), (0x6000772c, 16), (0x6000775c, 3), (0x600077e6, 3)])
        (.leaf [(0x600077fa, 2), (0x6000788c, 11), (0x6000801c, 16), (0x6000805c, 16)]))
      (.node
        (.leaf [(0x6000809c, 16), (0x600080d6, 16), (0x60008108, 16), (0x6000813c, 16)])
        (.leaf [(0x60008174, 16), (0x600081a6, 16), (0x600081ce, 14), (0x600097be, 8)])))
    (.node
      (.node
        (.leaf [(0x600097f6, 6), (0x60009858, 9), (0x60009892, 10), (0x600098ce, 11)])
        (.leaf [(0x60009912, 5), (0x6000997a, 9), (0x600099b4, 9), (0x60009a1a, 9)]))
      (.node
        (.leaf [(0x60009a54, 11), (0x60013df4, 8), (0x60013e20, 14), (0x60013e5a, 1)])
        (.leaf [(0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2),
          (0x60013eee, 3)])))) (.leaf none)
private theorem fiveCore_sc1_erase2G2C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G2C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G2C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.leaf [(0x600077fe, 8), (0x600078a6, 3)])
    (.leaf [(0x600078de, 11), (0x60009a70, 5), (0x60009ad2, 15)])) (.leaf none)
private theorem fiveCore_sc1_erase2G2C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G2C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G2Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase2G2C0 else fiveCore_sc1_erase2G2C1
private theorem fiveCore_sc1_erase2G2Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase2G2Caches ci) := by
  unfold fiveCore_sc1_erase2G2Caches; split
  · exact fiveCore_sc1_erase2G2C0_valid
  · exact fiveCore_sc1_erase2G2C1_valid
private def fiveCore_sc1_erase2G2Ops : List EraseOp :=
  [.run 0 12 1814, .run 1 7 41, .loop 0x60009b16 188 0x603e2080 32 3]
private def fiveCore_sc1_erase2G2Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase2G2Caches x
    (p2FMmio none) fiveCore_sc1_erase2G2Ops fiveCore_sc1_erase2G1Snap
  if !fSnapCheckTree 0x60009bd2 5008 fiveCore_sc1_erase2G2Regs fiveCore_sc1_erase2G2Lo
    fiveCore_sc1_erase2G2Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase2G2Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase2G2Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase2G2_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase2G1Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 2016 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase2G2Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase2G2Run_isSome x
  unfold fiveCore_sc1_erase2G2Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase2G2Caches x
    (p2FMmio none) fiveCore_sc1_erase2G2Ops fiveCore_sc1_erase2G1Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase2G2Caches_valid hEnv fiveCore_sc1_erase2G2Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009bd2 5008 fiveCore_sc1_erase2G2Regs fiveCore_sc1_erase2G2Lo
      fiveCore_sc1_erase2G2Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009bd2 5008 fiveCore_sc1_erase2G2Regs fiveCore_sc1_erase2G2Lo
        fiveCore_sc1_erase2G2Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009bd2 5008 fiveCore_sc1_erase2G2Regs fiveCore_sc1_erase2G2Lo
          fiveCore_sc1_erase2G2Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase2G3Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009c9e), (2, 0x611ff91c), (5, 0xe0002000)])
        (.leaf [(6, 0x60015bd1), (7, 0xc), (8, 0xdd19), (9, 0xdd19)]))
      (.node
        (.leaf [(10, 0x0), (11, 0xef), (12, 0x18)])
        (.leaf [(13, 0x60007498), (14, 0x0), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x1), (18, 0x3), (19, 0xc)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954)])
        (.leaf [(28, 0xe), (29, 0x2), (30, 0x98967f), (31, 0x9)]))))
private def fiveCore_sc1_erase2G3Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase2G3Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8), (3442, 0xa)])
            (.leaf [(3443, 0xe5c2c32f), (3444, 0x8), (3445, 0xd2882301), (3446, 0x8),
                  (3447, 0x9dfb8802)]))
          (.node
            (.leaf [(3448, 0x4), (3450, 0x8), (3452, 0x8), (3454, 0x8)])
            (.leaf [(3456, 0x8), (3458, 0x1), (3460, 0x2), (3461, 0xffffffff), (3462, 0xff)])))
        (.node
          (.node
            (.leaf [(3463, 0x0), (3464, 0x4), (3465, 0x3ffff), (3466, 0x3)])
            (.leaf [(3467, 0x0), (3468, 0x2), (3469, 0xffffffff), (3470, 0xff), (3471, 0x8)]))
          (.node
            (.leaf [(3472, 0x4), (3473, 0x3ffff), (3474, 0x3), (3475, 0x2)])
            (.leaf [(3476, 0x2), (3477, 0xffffffff), (3478, 0xff), (3479, 0x10), (3480, 0x4)]))))
      (.node
        (.node
          (.node
            (.leaf [(3481, 0x3ffff), (3482, 0x3), (3483, 0x4), (3484, 0x2)])
            (.leaf [(3485, 0xffffffff), (3486, 0xff), (3487, 0x18), (3488, 0x4), (3489, 0x3ffff)]))
          (.node
            (.leaf [(3490, 0x3), (3491, 0x6), (3492, 0x3), (3493, 0xffffffff)])
            (.leaf [(3494, 0xff), (3495, 0x0), (3496, 0x4), (3497, 0x3ffff), (3498, 0x3)])))
        (.node
          (.node
            (.leaf [(3499, 0x8), (3500, 0x3), (3501, 0xffffffff), (3502, 0xff)])
            (.leaf [(3503, 0x8), (3504, 0x4), (3505, 0x3ffff), (3506, 0x3), (3507, 0xa)]))
          (.node
            (.leaf [(3508, 0x3), (3509, 0xffffffff), (3510, 0xff), (3511, 0x10), (3512, 0x4)])
            (.leaf [(3513, 0x3ffff), (3514, 0x3), (3515, 0xc), (3516, 0x3), (3517, 0xffffffff)])))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3518, 0xff), (3519, 0x18), (3520, 0x4), (3521, 0x3ffff)])
            (.leaf [(3522, 0x3), (3523, 0xe), (3524, 0x2), (3525, 0xffffffff), (3526, 0xff)]))
          (.node
            (.leaf [(3527, 0x0), (3528, 0x4), (3529, 0x3ffff), (3530, 0x3)])
            (.leaf [(3531, 0x0), (3532, 0x2), (3533, 0xffffffff), (3534, 0xff), (3535, 0x8)])))
        (.node
          (.node
            (.leaf [(3536, 0x4), (3537, 0x3ffff), (3538, 0x3), (3539, 0x2)])
            (.leaf [(3540, 0x2), (3541, 0xffffffff), (3542, 0xff), (3548, 0x2),
                  (3581, 0x611ff610)]))
          (.node
            (.leaf [(3582, 0x0), (3634, 0x310000ff), (3635, 0x31000003), (3657, 0x611ffc84),
                  (3660, 0x4)])
            (.leaf [(3661, 0x603e0000), (3662, 0x10000), (3663, 0x603dc000), (3664, 0x2000),
                  (3665, 0x60015a8c)]))))
      (.node
        (.node
          (.node
            (.leaf [(3686, 0x0), (3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78)])
            (.leaf [(3690, 0x603db000), (3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5),
                  (3694, 0x60014128)]))
          (.node
            (.leaf [(3695, 0x611ffc94), (3696, 0x4b), (3697, 0x0), (3698, 0x600058e2)])
            (.leaf [(3705, 0x1), (3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4),
                  (3763, 0x83e44ad3)])))
        (.node
          (.node
            (.leaf [(3764, 0xad464e5a), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7)])
            (.leaf [(3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592),
                  (3772, 0x4761dffb)]))
          (.node
            (.leaf [(3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca),
                  (3805, 0x13)])
            (.leaf [(3819, 0xdd19), (3874, 0x0), (3875, 0xffffffff), (4046, 0x2),
                  (4047, 0x611ffbc0)]))))))
private def fiveCore_sc1_erase2G3Snap : FState :=
  mkFSnapTree 0x6000998c 5771 fiveCore_sc1_erase2G3Regs fiveCore_sc1_erase2G3Lo
    fiveCore_sc1_erase2G3Hi

private def fiveCore_sc1_erase2G3C0 : FCache :=
  fCachePopTree p2AvoidAll (.leaf [(0x600078a6, 3), (0x600078de, 11), (0x60009bd2, 7)]) (.leaf none)
private theorem fiveCore_sc1_erase2G3C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G3C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G3C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007482, 9), (0x600098ea, 3), (0x60009912, 5), (0x6000997a, 6)])
        (.leaf [(0x60009c3c, 8), (0x60009c5e, 16), (0x60009c86, 10), (0x60009cc0, 2)]))
      (.node
        (.leaf [(0x6000c3cc, 16), (0x6000c3f2, 5), (0x6000c4ce, 16), (0x6000c502, 12)])
        (.leaf [(0x6000c52c, 16), (0x6000c556, 16), (0x6000c576, 16), (0x6000c598, 7)])))
    (.node
      (.node
        (.leaf [(0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3), (0x6000c7a0, 13)])
        (.leaf [(0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000d8e0, 6), (0x6000d982, 4)]))
      (.node
        (.leaf [(0x6000d9cc, 16), (0x6000d9f6, 16), (0x6000da24, 16), (0x6000da48, 8)])
        (.leaf [(0x6000dae8, 16), (0x6000db1a, 16), (0x6000db48, 16),
          (0x6000db70, 1)])))) (.leaf none)
private theorem fiveCore_sc1_erase2G3C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G3C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G3Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase2G3C0 else fiveCore_sc1_erase2G3C1
private theorem fiveCore_sc1_erase2G3Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase2G3Caches ci) := by
  unfold fiveCore_sc1_erase2G3Caches; split
  · exact fiveCore_sc1_erase2G3C0_valid
  · exact fiveCore_sc1_erase2G3C1_valid
private def fiveCore_sc1_erase2G3Ops : List EraseOp :=
  [.run 0 6 21, .loop 0x60009be4 88 0x603e2080 32 3, .run 1 11 581]
private def fiveCore_sc1_erase2G3Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase2G3Caches x
    (p2FMmio none) fiveCore_sc1_erase2G3Ops fiveCore_sc1_erase2G2Snap
  if !fSnapCheckTree 0x6000998c 5771 fiveCore_sc1_erase2G3Regs fiveCore_sc1_erase2G3Lo
    fiveCore_sc1_erase2G3Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase2G3Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase2G3Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase2G3_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase2G2Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 763 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase2G3Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase2G3Run_isSome x
  unfold fiveCore_sc1_erase2G3Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase2G3Caches x
    (p2FMmio none) fiveCore_sc1_erase2G3Ops fiveCore_sc1_erase2G2Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase2G3Caches_valid hEnv fiveCore_sc1_erase2G3Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x6000998c 5771 fiveCore_sc1_erase2G3Regs fiveCore_sc1_erase2G3Lo
      fiveCore_sc1_erase2G3Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x6000998c 5771 fiveCore_sc1_erase2G3Regs fiveCore_sc1_erase2G3Lo
        fiveCore_sc1_erase2G3Hi s1 = false := by
        cases hc : fSnapCheckTree 0x6000998c 5771 fiveCore_sc1_erase2G3Regs fiveCore_sc1_erase2G3Lo
          fiveCore_sc1_erase2G3Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase2G4Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009be0), (2, 0x611ff91c), (5, 0xe0002000)])
        (.leaf [(6, 0x60015bd1), (7, 0xc), (8, 0x603dc000), (9, 0xdd)]))
      (.node
        (.leaf [(10, 0x603e2060), (11, 0x0), (12, 0x3)])
        (.leaf [(13, 0x2060), (14, 0x3), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x1), (18, 0x3), (19, 0xc)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954)])
        (.leaf [(28, 0xe), (29, 0x2), (30, 0x98967f), (31, 0x9)]))))
private def fiveCore_sc1_erase2G4Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase2G4Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8), (3442, 0xa)])
            (.leaf [(3443, 0xe5c2c32f), (3444, 0x8), (3445, 0xd2882301), (3446, 0x8),
                  (3447, 0x9dfb8802)]))
          (.node
            (.leaf [(3448, 0x4), (3450, 0x8), (3452, 0x8), (3454, 0x8)])
            (.leaf [(3456, 0x8), (3458, 0x1), (3460, 0x2), (3461, 0xffffffff), (3462, 0xff)])))
        (.node
          (.node
            (.leaf [(3463, 0x0), (3464, 0x4), (3465, 0x3ffff), (3466, 0x3)])
            (.leaf [(3467, 0x0), (3468, 0x2), (3469, 0xffffffff), (3470, 0xff), (3471, 0x8)]))
          (.node
            (.leaf [(3472, 0x4), (3473, 0x3ffff), (3474, 0x3), (3475, 0x2), (3476, 0x2)])
            (.leaf [(3477, 0xffffffff), (3478, 0xff), (3479, 0x10), (3480, 0x4),
                  (3481, 0x3ffff)]))))
      (.node
        (.node
          (.node
            (.leaf [(3482, 0x3), (3483, 0x4), (3484, 0x2), (3485, 0xffffffff)])
            (.leaf [(3486, 0xff), (3487, 0x18), (3488, 0x4), (3489, 0x3ffff), (3490, 0x3)]))
          (.node
            (.leaf [(3491, 0x6), (3492, 0x3), (3493, 0xffffffff), (3494, 0xff)])
            (.leaf [(3495, 0x0), (3496, 0x4), (3497, 0x3ffff), (3498, 0x3), (3499, 0x8)])))
        (.node
          (.node
            (.leaf [(3500, 0x3), (3501, 0xffffffff), (3502, 0xff), (3503, 0x8)])
            (.leaf [(3504, 0x4), (3505, 0x3ffff), (3506, 0x3), (3507, 0xa), (3508, 0x3)]))
          (.node
            (.leaf [(3509, 0xffffffff), (3510, 0xff), (3511, 0x10), (3512, 0x4), (3513, 0x3ffff)])
            (.leaf [(3514, 0x3), (3515, 0xc), (3516, 0x3), (3517, 0xffffffff), (3518, 0xff)])))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3519, 0x18), (3520, 0x4), (3521, 0x3ffff), (3522, 0x3)])
            (.leaf [(3523, 0xe), (3524, 0x2), (3525, 0xffffffff), (3526, 0xff), (3527, 0x0)]))
          (.node
            (.leaf [(3528, 0x4), (3529, 0x3ffff), (3530, 0x3), (3531, 0x0)])
            (.leaf [(3532, 0x2), (3533, 0xffffffff), (3534, 0xff), (3535, 0x8), (3536, 0x4)])))
        (.node
          (.node
            (.leaf [(3537, 0x3ffff), (3538, 0x3), (3539, 0x2), (3540, 0x2)])
            (.leaf [(3541, 0xffffffff), (3542, 0xff), (3548, 0x2), (3581, 0x611ff610),
                  (3582, 0x0)]))
          (.node
            (.leaf [(3634, 0x310000ff), (3635, 0x31000003), (3657, 0x611ffc84), (3660, 0x4),
                  (3661, 0x603e0000)])
            (.leaf [(3662, 0x10000), (3663, 0x603dc000), (3664, 0x2000), (3665, 0x60015a8c),
                  (3666, 0x0)]))))
      (.node
        (.node
          (.node
            (.leaf [(3686, 0x0), (3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78)])
            (.leaf [(3690, 0x603db000), (3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5),
                  (3694, 0x60014128)]))
          (.node
            (.leaf [(3695, 0x611ffc94), (3696, 0x4b), (3697, 0x0), (3698, 0x600058e2), (3705, 0x1)])
            (.leaf [(3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3),
                  (3764, 0xad464e5a)])))
        (.node
          (.node
            (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82)])
            (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb),
                  (3773, 0x2445c3e1)]))
          (.node
            (.leaf [(3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x13),
                  (3819, 0xdd)])
            (.leaf [(3820, 0x0), (3874, 0x0), (3875, 0xffffffff), (4046, 0x2),
                  (4047, 0x611ffbc0)]))))))
private def fiveCore_sc1_erase2G4Snap : FState :=
  mkFSnapTree 0x60009c3c 7011 fiveCore_sc1_erase2G4Regs fiveCore_sc1_erase2G4Lo
    fiveCore_sc1_erase2G4Hi

private def fiveCore_sc1_erase2G4C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x600076fa, 14), (0x6000772c, 16), (0x6000775c, 3)])
      (.leaf [(0x600077e6, 3), (0x600077fa, 10), (0x600078a6, 3)]))
    (.node
      (.leaf [(0x600078de, 11), (0x6000998c, 3), (0x600099b4, 9)])
      (.leaf [(0x60009a1a, 9), (0x60009a54, 16), (0x60009ad2, 15)]))) (.leaf none)
private theorem fiveCore_sc1_erase2G4C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G4C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G4C1 : FCache :=
  fCachePopTree p2AvoidAll (.leaf [(0x600078a6, 3), (0x600078de, 11), (0x60009bd2, 7)]) (.leaf none)
private theorem fiveCore_sc1_erase2G4C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G4C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G4Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase2G4C0 else fiveCore_sc1_erase2G4C1
private theorem fiveCore_sc1_erase2G4Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase2G4Caches ci) := by
  unfold fiveCore_sc1_erase2G4Caches; split
  · exact fiveCore_sc1_erase2G4C0_valid
  · exact fiveCore_sc1_erase2G4C1_valid
private def fiveCore_sc1_erase2G4Ops : List EraseOp :=
  [.run 0 11 897, .loop 0x60009b16 188 0x603e2040 32 3, .run 1 6 21, .loop 0x60009be4 88 0x603e2040
  32 3]
private def fiveCore_sc1_erase2G4Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase2G4Caches x
    (p2FMmio none) fiveCore_sc1_erase2G4Ops fiveCore_sc1_erase2G3Snap
  if !fSnapCheckTree 0x60009c3c 7011 fiveCore_sc1_erase2G4Regs fiveCore_sc1_erase2G4Lo
    fiveCore_sc1_erase2G4Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase2G4Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase2G4Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase2G4_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase2G3Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1240 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase2G4Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase2G4Run_isSome x
  unfold fiveCore_sc1_erase2G4Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase2G4Caches x
    (p2FMmio none) fiveCore_sc1_erase2G4Ops fiveCore_sc1_erase2G3Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase2G4Caches_valid hEnv fiveCore_sc1_erase2G4Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009c3c 7011 fiveCore_sc1_erase2G4Regs fiveCore_sc1_erase2G4Lo
      fiveCore_sc1_erase2G4Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009c3c 7011 fiveCore_sc1_erase2G4Regs fiveCore_sc1_erase2G4Lo
        fiveCore_sc1_erase2G4Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009c3c 7011 fiveCore_sc1_erase2G4Regs fiveCore_sc1_erase2G4Lo
          fiveCore_sc1_erase2G4Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase2G5Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009ae0), (2, 0x611ff91c), (5, 0xe0002000)])
        (.leaf [(6, 0x60015bd1), (7, 0xc), (8, 0x603dc000), (9, 0x1af96a)]))
      (.node
        (.leaf [(10, 0x603e2040), (11, 0x0), (12, 0x3)])
        (.leaf [(13, 0x603e2021), (14, 0x3), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x1), (18, 0x3), (19, 0x18)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954)])
        (.leaf [(28, 0xe), (29, 0x2), (30, 0x98967f), (31, 0x9)]))))
private def fiveCore_sc1_erase2G5Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase2G5Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8), (3442, 0xa)])
            (.leaf [(3443, 0xe5c2c32f), (3444, 0x8), (3445, 0xd2882301), (3446, 0x8),
                  (3447, 0x9dfb8802)]))
          (.node
            (.leaf [(3448, 0x4), (3450, 0x8), (3452, 0x8), (3454, 0x8)])
            (.leaf [(3456, 0x8), (3458, 0x1), (3460, 0x2), (3461, 0xffffffff), (3462, 0xff)])))
        (.node
          (.node
            (.leaf [(3463, 0x0), (3464, 0x4), (3465, 0x3ffff), (3466, 0x3)])
            (.leaf [(3467, 0x0), (3468, 0x2), (3469, 0xffffffff), (3470, 0xff), (3471, 0x8)]))
          (.node
            (.leaf [(3472, 0x4), (3473, 0x3ffff), (3474, 0x3), (3475, 0x2)])
            (.leaf [(3476, 0x2), (3477, 0xffffffff), (3478, 0xff), (3479, 0x10), (3480, 0x4)]))))
      (.node
        (.node
          (.node
            (.leaf [(3481, 0x3ffff), (3482, 0x3), (3483, 0x4), (3484, 0x2)])
            (.leaf [(3485, 0xffffffff), (3486, 0xff), (3487, 0x18), (3488, 0x4), (3489, 0x3ffff)]))
          (.node
            (.leaf [(3490, 0x3), (3491, 0x6), (3492, 0x3), (3493, 0xffffffff)])
            (.leaf [(3494, 0xff), (3495, 0x0), (3496, 0x4), (3497, 0x3ffff), (3498, 0x3)])))
        (.node
          (.node
            (.leaf [(3499, 0x8), (3500, 0x3), (3501, 0xffffffff), (3502, 0xff)])
            (.leaf [(3503, 0x8), (3504, 0x4), (3505, 0x3ffff), (3506, 0x3), (3507, 0xa)]))
          (.node
            (.leaf [(3508, 0x3), (3509, 0xffffffff), (3510, 0xff), (3511, 0x10), (3512, 0x4)])
            (.leaf [(3513, 0x3ffff), (3514, 0x3), (3515, 0xc), (3516, 0x3), (3517, 0xffffffff)])))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3518, 0xff), (3519, 0x18), (3520, 0x4), (3521, 0x3ffff)])
            (.leaf [(3522, 0x3), (3523, 0xe), (3524, 0x2), (3525, 0xffffffff), (3526, 0xff)]))
          (.node
            (.leaf [(3527, 0x0), (3528, 0x4), (3529, 0x3ffff), (3530, 0x3)])
            (.leaf [(3531, 0x0), (3532, 0x2), (3533, 0xffffffff), (3534, 0xff), (3535, 0x8)])))
        (.node
          (.node
            (.leaf [(3536, 0x4), (3537, 0x3ffff), (3538, 0x3), (3539, 0x2)])
            (.leaf [(3540, 0x2), (3541, 0xffffffff), (3542, 0xff), (3548, 0x2),
                  (3581, 0x611ff610)]))
          (.node
            (.leaf [(3582, 0x0), (3634, 0x310000ff), (3635, 0x31000003), (3657, 0x611ffc84),
                  (3660, 0x4)])
            (.leaf [(3661, 0x603e0000), (3662, 0x10000), (3663, 0x603dc000), (3664, 0x2000),
                  (3665, 0x60015a98)]))))
      (.node
        (.node
          (.node
            (.leaf [(3666, 0x0), (3686, 0x0), (3687, 0x611ffbc0), (3688, 0x7)])
            (.leaf [(3689, 0x60014e78), (3690, 0x603db000), (3691, 0x3f), (3692, 0x2),
                  (3693, 0x611ffef5)]))
          (.node
            (.leaf [(3694, 0x60014128), (3695, 0x611ffc94), (3696, 0x4b), (3697, 0x0)])
            (.leaf [(3698, 0x600058e2), (3705, 0x1), (3762, 0xcbd197a4), (3763, 0x83e44ad3),
                  (3764, 0xad464e5a)])))
        (.node
          (.node
            (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82)])
            (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb),
                  (3773, 0x2445c3e1)]))
          (.node
            (.leaf [(3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x15),
                  (3819, 0xe21af96a)])
            (.leaf [(3820, 0xf8e82a), (3874, 0x0), (3875, 0xffffffff), (4046, 0x2),
                  (4047, 0x611ffbc0)]))))))
private def fiveCore_sc1_erase2G5Snap : FState :=
  mkFSnapTree 0x60009bd2 9266 fiveCore_sc1_erase2G5Regs fiveCore_sc1_erase2G5Lo
    fiveCore_sc1_erase2G5Hi

private def fiveCore_sc1_erase2G5C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007482, 9), (0x600098ea, 3), (0x60009912, 5), (0x6000997a, 6)])
        (.leaf [(0x60009c3c, 8), (0x60009c5e, 16), (0x60009c86, 10), (0x60009cc0, 2)]))
      (.node
        (.leaf [(0x6000c3cc, 16), (0x6000c3f2, 5), (0x6000c4ce, 16), (0x6000c502, 12)])
        (.leaf [(0x6000c52c, 16), (0x6000c556, 16), (0x6000c576, 16), (0x6000c598, 7)])))
    (.node
      (.node
        (.leaf [(0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3), (0x6000c7a0, 13)])
        (.leaf [(0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000d8e0, 6), (0x6000d982, 4)]))
      (.node
        (.leaf [(0x6000d9cc, 16), (0x6000d9f6, 16), (0x6000da24, 16), (0x6000da48, 8)])
        (.leaf [(0x6000dae8, 16), (0x6000db1a, 16), (0x6000db48, 16),
          (0x6000db70, 1)])))) (.leaf none)
private theorem fiveCore_sc1_erase2G5C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G5C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G5C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x600076fa, 14), (0x6000772c, 16), (0x6000775c, 3)])
      (.leaf [(0x600077e6, 3), (0x600077fa, 10), (0x600078a6, 3)]))
    (.node
      (.leaf [(0x600078de, 11), (0x6000998c, 3), (0x600099b4, 16)])
      (.leaf [(0x600099e6, 3), (0x60009a1a, 9), (0x60009a54, 16), (0x60009ad2, 15)]))) (.leaf none)
private theorem fiveCore_sc1_erase2G5C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G5C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G5Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase2G5C0 else fiveCore_sc1_erase2G5C1
private theorem fiveCore_sc1_erase2G5Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase2G5Caches ci) := by
  unfold fiveCore_sc1_erase2G5Caches; split
  · exact fiveCore_sc1_erase2G5C0_valid
  · exact fiveCore_sc1_erase2G5C1_valid
private def fiveCore_sc1_erase2G5Ops : List EraseOp :=
  [.run 0 11 581, .run 1 12 1513, .loop 0x60009b16 188 0x603e2020 32 3]
private def fiveCore_sc1_erase2G5Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase2G5Caches x
    (p2FMmio none) fiveCore_sc1_erase2G5Ops fiveCore_sc1_erase2G4Snap
  if !fSnapCheckTree 0x60009bd2 9266 fiveCore_sc1_erase2G5Regs fiveCore_sc1_erase2G5Lo
    fiveCore_sc1_erase2G5Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase2G5Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase2G5Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase2G5_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase2G4Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 2255 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase2G5Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase2G5Run_isSome x
  unfold fiveCore_sc1_erase2G5Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase2G5Caches x
    (p2FMmio none) fiveCore_sc1_erase2G5Ops fiveCore_sc1_erase2G4Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase2G5Caches_valid hEnv fiveCore_sc1_erase2G5Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009bd2 9266 fiveCore_sc1_erase2G5Regs fiveCore_sc1_erase2G5Lo
      fiveCore_sc1_erase2G5Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009bd2 9266 fiveCore_sc1_erase2G5Regs fiveCore_sc1_erase2G5Lo
        fiveCore_sc1_erase2G5Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009bd2 9266 fiveCore_sc1_erase2G5Regs fiveCore_sc1_erase2G5Lo
          fiveCore_sc1_erase2G5Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase2G6Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009c9e), (2, 0x611ff91c), (5, 0xe0002000)])
        (.leaf [(6, 0x60015bd1), (7, 0xc), (8, 0xe21af9), (9, 0x2ae21af9)]))
      (.node
        (.leaf [(10, 0xf8e8), (11, 0x6a), (12, 0x18)])
        (.leaf [(13, 0x60007498), (14, 0x0), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x1), (18, 0x3), (19, 0x24)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954)])
        (.leaf [(28, 0xe), (29, 0x2), (30, 0x98967f), (31, 0x9)]))))
private def fiveCore_sc1_erase2G6Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase2G6Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8), (3442, 0xa)])
            (.leaf [(3443, 0xe5c2c32f), (3444, 0x8), (3445, 0xd2882301), (3446, 0x8),
                  (3447, 0x9dfb8802)]))
          (.node
            (.leaf [(3448, 0x4), (3450, 0x8), (3452, 0x8), (3454, 0x8)])
            (.leaf [(3456, 0x8), (3458, 0x1), (3460, 0x2), (3461, 0xffffffff), (3462, 0xff)])))
        (.node
          (.node
            (.leaf [(3463, 0x0), (3464, 0x4), (3465, 0x3ffff), (3466, 0x3)])
            (.leaf [(3467, 0x0), (3468, 0x2), (3469, 0xffffffff), (3470, 0xff), (3471, 0x8)]))
          (.node
            (.leaf [(3472, 0x4), (3473, 0x3ffff), (3474, 0x3), (3475, 0x2)])
            (.leaf [(3476, 0x2), (3477, 0xffffffff), (3478, 0xff), (3479, 0x10), (3480, 0x4)]))))
      (.node
        (.node
          (.node
            (.leaf [(3481, 0x3ffff), (3482, 0x3), (3483, 0x4), (3484, 0x2)])
            (.leaf [(3485, 0xffffffff), (3486, 0xff), (3487, 0x18), (3488, 0x4), (3489, 0x3ffff)]))
          (.node
            (.leaf [(3490, 0x3), (3491, 0x6), (3492, 0x3), (3493, 0xffffffff)])
            (.leaf [(3494, 0xff), (3495, 0x0), (3496, 0x4), (3497, 0x3ffff), (3498, 0x3)])))
        (.node
          (.node
            (.leaf [(3499, 0x8), (3500, 0x3), (3501, 0xffffffff), (3502, 0xff)])
            (.leaf [(3503, 0x8), (3504, 0x4), (3505, 0x3ffff), (3506, 0x3), (3507, 0xa)]))
          (.node
            (.leaf [(3508, 0x3), (3509, 0xffffffff), (3510, 0xff), (3511, 0x10)])
            (.leaf [(3512, 0x4), (3513, 0x3ffff), (3514, 0x3), (3515, 0xc), (3516, 0x3)])))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3517, 0xffffffff), (3518, 0xff), (3519, 0x18), (3520, 0x4)])
            (.leaf [(3521, 0x3ffff), (3522, 0x3), (3523, 0xe), (3524, 0x2), (3525, 0xffffffff)]))
          (.node
            (.leaf [(3526, 0xff), (3527, 0x0), (3528, 0x4), (3529, 0x3ffff)])
            (.leaf [(3530, 0x3), (3531, 0x0), (3532, 0x2), (3533, 0xffffffff), (3534, 0xff)])))
        (.node
          (.node
            (.leaf [(3535, 0x8), (3536, 0x4), (3537, 0x3ffff), (3538, 0x3)])
            (.leaf [(3539, 0x2), (3540, 0x2), (3541, 0xffffffff), (3542, 0xff), (3548, 0x2)]))
          (.node
            (.leaf [(3581, 0x611ff610), (3582, 0x0), (3634, 0x310000ff), (3635, 0x31000003)])
            (.leaf [(3657, 0x611ffc84), (3660, 0x4), (3661, 0x603e0000), (3662, 0x10000),
                  (3663, 0x603dc000)]))))
      (.node
        (.node
          (.node
            (.leaf [(3664, 0x2000), (3665, 0x60015aa4), (3686, 0x0), (3687, 0x611ffbc0)])
            (.leaf [(3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000), (3691, 0x3f),
                  (3692, 0x2)]))
          (.node
            (.leaf [(3693, 0x611ffef5), (3694, 0x60014128), (3695, 0x611ffc94), (3696, 0x4b)])
            (.leaf [(3697, 0x0), (3698, 0x600058e2), (3705, 0x1), (3762, 0xcbd197a4),
                  (3763, 0x83e44ad3)])))
        (.node
          (.node
            (.leaf [(3764, 0xad464e5a), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7)])
            (.leaf [(3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592),
                  (3772, 0x4761dffb)]))
          (.node
            (.leaf [(3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca),
                  (3805, 0x15)])
            (.leaf [(3819, 0x2ae21af9), (3874, 0x0), (3875, 0xffffffff), (4046, 0x2),
                  (4047, 0x611ffbc0)]))))))
private def fiveCore_sc1_erase2G6Snap : FState :=
  mkFSnapTree 0x6000998c 10029 fiveCore_sc1_erase2G6Regs fiveCore_sc1_erase2G6Lo
    fiveCore_sc1_erase2G6Hi

private def fiveCore_sc1_erase2G6C0 : FCache :=
  fCachePopTree p2AvoidAll (.leaf [(0x600078a6, 3), (0x600078de, 11), (0x60009bd2, 7)]) (.leaf none)
private theorem fiveCore_sc1_erase2G6C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G6C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G6C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007482, 9), (0x600098ea, 3), (0x60009912, 5), (0x6000997a, 6)])
        (.leaf [(0x60009c3c, 8), (0x60009c5e, 16), (0x60009c86, 10), (0x60009cc0, 2)]))
      (.node
        (.leaf [(0x6000c3cc, 16), (0x6000c3f2, 5), (0x6000c4ce, 16), (0x6000c502, 12)])
        (.leaf [(0x6000c52c, 16), (0x6000c556, 16), (0x6000c576, 16), (0x6000c598, 7)])))
    (.node
      (.node
        (.leaf [(0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3), (0x6000c7a0, 13)])
        (.leaf [(0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000d8e0, 6), (0x6000d982, 4)]))
      (.node
        (.leaf [(0x6000d9cc, 16), (0x6000d9f6, 16), (0x6000da24, 16), (0x6000da48, 8)])
        (.leaf [(0x6000dae8, 16), (0x6000db1a, 16), (0x6000db48, 16),
          (0x6000db70, 1)])))) (.leaf none)
private theorem fiveCore_sc1_erase2G6C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G6C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G6Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase2G6C0 else fiveCore_sc1_erase2G6C1
private theorem fiveCore_sc1_erase2G6Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase2G6Caches ci) := by
  unfold fiveCore_sc1_erase2G6Caches; split
  · exact fiveCore_sc1_erase2G6C0_valid
  · exact fiveCore_sc1_erase2G6C1_valid
private def fiveCore_sc1_erase2G6Ops : List EraseOp :=
  [.run 0 6 21, .loop 0x60009be4 88 0x603e2020 32 3, .run 1 11 581]
private def fiveCore_sc1_erase2G6Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase2G6Caches x
    (p2FMmio none) fiveCore_sc1_erase2G6Ops fiveCore_sc1_erase2G5Snap
  if !fSnapCheckTree 0x6000998c 10029 fiveCore_sc1_erase2G6Regs fiveCore_sc1_erase2G6Lo
    fiveCore_sc1_erase2G6Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase2G6Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase2G6Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase2G6_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase2G5Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 763 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase2G6Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase2G6Run_isSome x
  unfold fiveCore_sc1_erase2G6Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase2G6Caches x
    (p2FMmio none) fiveCore_sc1_erase2G6Ops fiveCore_sc1_erase2G5Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase2G6Caches_valid hEnv fiveCore_sc1_erase2G6Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x6000998c 10029 fiveCore_sc1_erase2G6Regs fiveCore_sc1_erase2G6Lo
      fiveCore_sc1_erase2G6Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x6000998c 10029 fiveCore_sc1_erase2G6Regs fiveCore_sc1_erase2G6Lo
        fiveCore_sc1_erase2G6Hi s1 = false := by
        cases hc : fSnapCheckTree 0x6000998c 10029 fiveCore_sc1_erase2G6Regs fiveCore_sc1_erase2G6Lo
          fiveCore_sc1_erase2G6Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

@[expose] public def fiveCore_sc1_erase2G7Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009be0), (2, 0x611ff91c), (5, 0xe0002000)])
        (.leaf [(6, 0x60015bd1), (7, 0xc), (8, 0x603dc000), (9, 0x2ae21a)]))
      (.node
        (.leaf [(10, 0x603e2020), (11, 0x0), (12, 0x3)])
        (.leaf [(13, 0x2020), (14, 0x3), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x1), (18, 0x3), (19, 0x24)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954)])
        (.leaf [(28, 0xe), (29, 0x2), (30, 0x98967f), (31, 0x9)]))))
@[expose] public def fiveCore_sc1_erase2G7Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
@[expose] public def fiveCore_sc1_erase2G7Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8), (3442, 0xa)])
            (.leaf [(3443, 0xe5c2c32f), (3444, 0x8), (3445, 0xd2882301), (3446, 0x8),
                  (3447, 0x9dfb8802)]))
          (.node
            (.leaf [(3448, 0x4), (3450, 0x8), (3452, 0x8), (3454, 0x8)])
            (.leaf [(3456, 0x8), (3458, 0x1), (3460, 0x2), (3461, 0xffffffff), (3462, 0xff)])))
        (.node
          (.node
            (.leaf [(3463, 0x0), (3464, 0x4), (3465, 0x3ffff), (3466, 0x3)])
            (.leaf [(3467, 0x0), (3468, 0x2), (3469, 0xffffffff), (3470, 0xff), (3471, 0x8)]))
          (.node
            (.leaf [(3472, 0x4), (3473, 0x3ffff), (3474, 0x3), (3475, 0x2)])
            (.leaf [(3476, 0x2), (3477, 0xffffffff), (3478, 0xff), (3479, 0x10), (3480, 0x4)]))))
      (.node
        (.node
          (.node
            (.leaf [(3481, 0x3ffff), (3482, 0x3), (3483, 0x4), (3484, 0x2)])
            (.leaf [(3485, 0xffffffff), (3486, 0xff), (3487, 0x18), (3488, 0x4), (3489, 0x3ffff)]))
          (.node
            (.leaf [(3490, 0x3), (3491, 0x6), (3492, 0x3), (3493, 0xffffffff)])
            (.leaf [(3494, 0xff), (3495, 0x0), (3496, 0x4), (3497, 0x3ffff), (3498, 0x3)])))
        (.node
          (.node
            (.leaf [(3499, 0x8), (3500, 0x3), (3501, 0xffffffff), (3502, 0xff)])
            (.leaf [(3503, 0x8), (3504, 0x4), (3505, 0x3ffff), (3506, 0x3), (3507, 0xa)]))
          (.node
            (.leaf [(3508, 0x3), (3509, 0xffffffff), (3510, 0xff), (3511, 0x10), (3512, 0x4)])
            (.leaf [(3513, 0x3ffff), (3514, 0x3), (3515, 0xc), (3516, 0x3), (3517, 0xffffffff)])))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3518, 0xff), (3519, 0x18), (3520, 0x4), (3521, 0x3ffff)])
            (.leaf [(3522, 0x3), (3523, 0xe), (3524, 0x2), (3525, 0xffffffff), (3526, 0xff)]))
          (.node
            (.leaf [(3527, 0x0), (3528, 0x4), (3529, 0x3ffff), (3530, 0x3)])
            (.leaf [(3531, 0x0), (3532, 0x2), (3533, 0xffffffff), (3534, 0xff), (3535, 0x8)])))
        (.node
          (.node
            (.leaf [(3536, 0x4), (3537, 0x3ffff), (3538, 0x3), (3539, 0x2)])
            (.leaf [(3540, 0x2), (3541, 0xffffffff), (3542, 0xff), (3548, 0x2),
                  (3581, 0x611ff610)]))
          (.node
            (.leaf [(3582, 0x0), (3634, 0x310000ff), (3635, 0x31000003), (3657, 0x611ffc84),
                  (3660, 0x4)])
            (.leaf [(3661, 0x603e0000), (3662, 0x10000), (3663, 0x603dc000), (3664, 0x2000),
                  (3665, 0x60015aa4)]))))
      (.node
        (.node
          (.node
            (.leaf [(3666, 0x0), (3686, 0x0), (3687, 0x611ffbc0), (3688, 0x7)])
            (.leaf [(3689, 0x60014e78), (3690, 0x603db000), (3691, 0x3f), (3692, 0x2),
                  (3693, 0x611ffef5)]))
          (.node
            (.leaf [(3694, 0x60014128), (3695, 0x611ffc94), (3696, 0x4b), (3697, 0x0)])
            (.leaf [(3698, 0x600058e2), (3705, 0x1), (3762, 0xcbd197a4), (3763, 0x83e44ad3),
                  (3764, 0xad464e5a)])))
        (.node
          (.node
            (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82)])
            (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb),
                  (3773, 0x2445c3e1)]))
          (.node
            (.leaf [(3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x15),
                  (3819, 0xe82ae21a)])
            (.leaf [(3820, 0xf8), (3874, 0x0), (3875, 0xffffffff), (4046, 0x2),
                  (4047, 0x611ffbc0)]))))))
@[expose] public def fiveCore_sc1_erase2G7Snap : FState :=
  mkFSnapTree 0x60009c3c 11542 fiveCore_sc1_erase2G7Regs fiveCore_sc1_erase2G7Lo
    fiveCore_sc1_erase2G7Hi

private def fiveCore_sc1_erase2G7C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x600076fa, 14), (0x6000772c, 16), (0x6000775c, 3)])
      (.leaf [(0x600077e6, 3), (0x600077fa, 10), (0x600078a6, 3)]))
    (.node
      (.leaf [(0x600078de, 11), (0x6000998c, 3), (0x600099b4, 9)])
      (.leaf [(0x60009a1a, 9), (0x60009a54, 16), (0x60009ad2, 15)]))) (.leaf none)
private theorem fiveCore_sc1_erase2G7C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G7C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G7C1 : FCache :=
  fCachePopTree p2AvoidAll (.leaf [(0x600078a6, 3), (0x600078de, 11), (0x60009bd2, 7)]) (.leaf none)
private theorem fiveCore_sc1_erase2G7C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G7C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G7Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase2G7C0 else fiveCore_sc1_erase2G7C1
private theorem fiveCore_sc1_erase2G7Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase2G7Caches ci) := by
  unfold fiveCore_sc1_erase2G7Caches; split
  · exact fiveCore_sc1_erase2G7C0_valid
  · exact fiveCore_sc1_erase2G7C1_valid
private def fiveCore_sc1_erase2G7Ops : List EraseOp :=
  [.run 0 12 1170, .loop 0x60009b16 188 0x603e2000 32 3, .run 1 6 21, .loop 0x60009be4 88 0x603e2000
  32 3]
private def fiveCore_sc1_erase2G7Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase2G7Caches x
    (p2FMmio none) fiveCore_sc1_erase2G7Ops fiveCore_sc1_erase2G6Snap
  if !fSnapCheckTree 0x60009c3c 11542 fiveCore_sc1_erase2G7Regs fiveCore_sc1_erase2G7Lo
    fiveCore_sc1_erase2G7Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase2G7Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase2G7Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase2G7_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase2G6Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1513 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase2G7Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase2G7Run_isSome x
  unfold fiveCore_sc1_erase2G7Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase2G7Caches x
    (p2FMmio none) fiveCore_sc1_erase2G7Ops fiveCore_sc1_erase2G6Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase2G7Caches_valid hEnv fiveCore_sc1_erase2G7Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009c3c 11542 fiveCore_sc1_erase2G7Regs fiveCore_sc1_erase2G7Lo
      fiveCore_sc1_erase2G7Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009c3c 11542 fiveCore_sc1_erase2G7Regs fiveCore_sc1_erase2G7Lo
        fiveCore_sc1_erase2G7Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009c3c 11542 fiveCore_sc1_erase2G7Regs fiveCore_sc1_erase2G7Lo
          fiveCore_sc1_erase2G7Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun


public theorem fiveCore_sc1_erase2_partA_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 sc1Erase2StartSnap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 11542 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase2G7Snap st1 := by
  obtain ⟨st0, hB0, hInv0, hNs0, hNb0, hM0⟩ := fiveCore_sc1_erase2G0_sound env hNd hInv hM0
  obtain ⟨st1, hB1, hInv1, hNs1, hNb1, hM1⟩ := fiveCore_sc1_erase2G1_sound env hNd hInv0 hM0
  have hBA1 := boot0StepsAvoids_trans hB0 hB1
  have hNsA1 := nonSramEq_trans hNs0 hNs1
  have hNbA1 := boot0NoBioMmio_trans_steps hB0.1 hB1.1 hNb0 hNb1
  obtain ⟨st2, hB2, hInv2, hNs2, hNb2, hM2⟩ := fiveCore_sc1_erase2G2_sound env hNd hInv1 hM1
  have hBA2 := boot0StepsAvoids_trans hBA1 hB2
  have hNsA2 := nonSramEq_trans hNsA1 hNs2
  have hNbA2 := boot0NoBioMmio_trans_steps hBA1.1 hB2.1 hNbA1 hNb2
  obtain ⟨st3, hB3, hInv3, hNs3, hNb3, hM3⟩ := fiveCore_sc1_erase2G3_sound env hNd hInv2 hM2
  have hBA3 := boot0StepsAvoids_trans hBA2 hB3
  have hNsA3 := nonSramEq_trans hNsA2 hNs3
  have hNbA3 := boot0NoBioMmio_trans_steps hBA2.1 hB3.1 hNbA2 hNb3
  obtain ⟨st4, hB4, hInv4, hNs4, hNb4, hM4⟩ := fiveCore_sc1_erase2G4_sound env hNd hInv3 hM3
  have hBA4 := boot0StepsAvoids_trans hBA3 hB4
  have hNsA4 := nonSramEq_trans hNsA3 hNs4
  have hNbA4 := boot0NoBioMmio_trans_steps hBA3.1 hB4.1 hNbA3 hNb4
  obtain ⟨st5, hB5, hInv5, hNs5, hNb5, hM5⟩ := fiveCore_sc1_erase2G5_sound env hNd hInv4 hM4
  have hBA5 := boot0StepsAvoids_trans hBA4 hB5
  have hNsA5 := nonSramEq_trans hNsA4 hNs5
  have hNbA5 := boot0NoBioMmio_trans_steps hBA4.1 hB5.1 hNbA4 hNb5
  obtain ⟨st6, hB6, hInv6, hNs6, hNb6, hM6⟩ := fiveCore_sc1_erase2G6_sound env hNd hInv5 hM5
  have hBA6 := boot0StepsAvoids_trans hBA5 hB6
  have hNsA6 := nonSramEq_trans hNsA5 hNs6
  have hNbA6 := boot0NoBioMmio_trans_steps hBA5.1 hB6.1 hNbA5 hNb6
  obtain ⟨st7, hB7, hInv7, hNs7, hNb7, hM7⟩ := fiveCore_sc1_erase2G7_sound env hNd hInv6 hM6
  exact ⟨st7, boot0StepsAvoids_trans hBA6 hB7, hInv7, nonSramEq_trans hNsA6 hNs7,
    boot0NoBioMmio_trans_steps hBA6.1 hB7.1 hNbA6 hNb7, hM7⟩

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
