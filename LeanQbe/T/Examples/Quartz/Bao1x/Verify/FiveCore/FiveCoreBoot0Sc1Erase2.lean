/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Sc1Erase2PartA
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Phase 2 Erase Module (`FiveCoreBoot0Sc1Erase2`, `tick 6192831 → 6342452`, `149621` steps)

Re-exports `FiveCoreBoot0Sc1Erase2PartA` (`G0..G7`) and proves `G8..G15` +
`fiveCore_sc1_erase2_trace` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

private def fiveCore_sc1_erase2G8Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009ae0), (2, 0x611ff91c), (5, 0xe0002000)])
        (.leaf [(6, 0x60015bd1), (7, 0xc), (8, 0x603dc000), (9, 0xf8e82a)]))
      (.node
        (.leaf [(10, 0x603e1000), (11, 0x0), (12, 0x3)])
        (.leaf [(13, 0x603e0101), (14, 0x3), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x1), (18, 0x3), (19, 0x30)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954)])
        (.leaf [(28, 0xe), (29, 0x2), (30, 0x98967f), (31, 0x9)]))))
private def fiveCore_sc1_erase2G8Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase2G8Hi : FChunks (Nat × Nat) :=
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
                  (3665, 0x60015ab0)]))))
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
                  (3819, 0xf8e82a)])
            (.leaf [(3820, 0x0), (3874, 0x0), (3875, 0xffffffff), (4046, 0x2),
                  (4047, 0x611ffbc0)]))))))
private def fiveCore_sc1_erase2G8Snap : FState :=
  mkFSnapTree 0x60009bd2 34823 fiveCore_sc1_erase2G8Regs fiveCore_sc1_erase2G8Lo
    fiveCore_sc1_erase2G8Hi

private def fiveCore_sc1_erase2G8C0 : FCache :=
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
private theorem fiveCore_sc1_erase2G8C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G8C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G8C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x60006b28, 2), (0x600076fa, 16), (0x6000771e, 2)])
      (.leaf [(0x60007760, 16), (0x60007794, 16), (0x600077c2, 16), (0x600077fa, 10)]))
    (.node
      (.leaf [(0x600078a6, 16), (0x600078d6, 3), (0x600078f6, 3), (0x6000998c, 3)])
      (.leaf [(0x600099b4, 9), (0x60009a1a, 9), (0x60009a54, 16), (0x60009ad2, 15)]))) (.leaf none)
private theorem fiveCore_sc1_erase2G8C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G8C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G8Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase2G8C0 else fiveCore_sc1_erase2G8C1
private theorem fiveCore_sc1_erase2G8Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase2G8Caches ci) := by
  unfold fiveCore_sc1_erase2G8Caches; split
  · exact fiveCore_sc1_erase2G8C0_valid
  · exact fiveCore_sc1_erase2G8C1_valid
private def fiveCore_sc1_erase2G8Ops : List EraseOp :=
  [.run 0 11 581, .run 1 13 3499, .loop 0x60009b16 188 0x603e0100 3840 3]
private def fiveCore_sc1_erase2G8Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase2G8Caches x
    (p2FMmio none) fiveCore_sc1_erase2G8Ops fiveCore_sc1_erase2G7Snap
  if !fSnapCheckTree 0x60009bd2 34823 fiveCore_sc1_erase2G8Regs fiveCore_sc1_erase2G8Lo
    fiveCore_sc1_erase2G8Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase2G8Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase2G8Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase2G8_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase2G7Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 23281 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase2G8Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase2G8Run_isSome x
  unfold fiveCore_sc1_erase2G8Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase2G8Caches x
    (p2FMmio none) fiveCore_sc1_erase2G8Ops fiveCore_sc1_erase2G7Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase2G8Caches_valid hEnv fiveCore_sc1_erase2G8Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009bd2 34823 fiveCore_sc1_erase2G8Regs fiveCore_sc1_erase2G8Lo
      fiveCore_sc1_erase2G8Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009bd2 34823 fiveCore_sc1_erase2G8Regs fiveCore_sc1_erase2G8Lo
        fiveCore_sc1_erase2G8Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009bd2 34823 fiveCore_sc1_erase2G8Regs fiveCore_sc1_erase2G8Lo
          fiveCore_sc1_erase2G8Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase2G9Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009c9e), (2, 0x611ff91c), (5, 0xe0002000)])
        (.leaf [(6, 0x60015bd1), (7, 0xc), (8, 0xf8e82a), (9, 0xf8e82a)]))
      (.node
        (.leaf [(10, 0x0), (11, 0x2a), (12, 0x18)])
        (.leaf [(13, 0x60007498), (14, 0x0), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x78), (18, 0x3), (19, 0x3c)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954)])
        (.leaf [(28, 0xe), (29, 0x2), (30, 0x98967f), (31, 0x7)]))))
private def fiveCore_sc1_erase2G9Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase2G9Hi : FChunks (Nat × Nat) :=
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
            (.leaf [(3581, 0x611ff610), (3582, 0x0), (3634, 0x310000ff), (3635, 0x30323103)])
            (.leaf [(3657, 0x611ffc84), (3660, 0x4), (3661, 0x603e0000), (3662, 0x10000),
                  (3663, 0x603dc000)]))))
      (.node
        (.node
          (.node
            (.leaf [(3664, 0x2000), (3665, 0x60015abc), (3686, 0x0), (3687, 0x611ffbc0)])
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
            (.leaf [(3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca)])
            (.leaf [(3805, 0x15), (3874, 0x0), (3875, 0xffffffff), (4046, 0x2),
                  (4047, 0x611ffbc0)]))))))
private def fiveCore_sc1_erase2G9Snap : FState :=
  mkFSnapTree 0x6000997e 54634 fiveCore_sc1_erase2G9Regs fiveCore_sc1_erase2G9Lo
    fiveCore_sc1_erase2G9Hi

private def fiveCore_sc1_erase2G9C0 : FCache :=
  fCachePopTree p2AvoidAll (.leaf [(0x600078a6, 16), (0x600078d6, 3), (0x600078f6, 3),
    (0x60009bd2, 7)]) (.leaf none)
private theorem fiveCore_sc1_erase2G9C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G9C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G9C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007482, 9), (0x600098ea, 3), (0x60009912, 5), (0x6000997a, 1)])
        (.leaf [(0x60009c3c, 16), (0x60009c62, 16), (0x60009c8a, 8), (0x60009cc0, 2)]))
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
private theorem fiveCore_sc1_erase2G9C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G9C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G9Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase2G9C0 else fiveCore_sc1_erase2G9C1
private theorem fiveCore_sc1_erase2G9Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase2G9Caches ci) := by
  unfold fiveCore_sc1_erase2G9Caches; split
  · exact fiveCore_sc1_erase2G9C0_valid
  · exact fiveCore_sc1_erase2G9C1_valid
private def fiveCore_sc1_erase2G9Ops : List EraseOp :=
  [.run 0 6 29, .loop 0x60009be4 88 0x603e0100 3840 3, .run 1 11 581]
private def fiveCore_sc1_erase2G9Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase2G9Caches x
    (p2FMmio none) fiveCore_sc1_erase2G9Ops fiveCore_sc1_erase2G8Snap
  if !fSnapCheckTree 0x6000997e 54634 fiveCore_sc1_erase2G9Regs fiveCore_sc1_erase2G9Lo
    fiveCore_sc1_erase2G9Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase2G9Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase2G9Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase2G9_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase2G8Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 19811 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase2G9Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase2G9Run_isSome x
  unfold fiveCore_sc1_erase2G9Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase2G9Caches x
    (p2FMmio none) fiveCore_sc1_erase2G9Ops fiveCore_sc1_erase2G8Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase2G9Caches_valid hEnv fiveCore_sc1_erase2G9Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x6000997e 54634 fiveCore_sc1_erase2G9Regs fiveCore_sc1_erase2G9Lo
      fiveCore_sc1_erase2G9Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x6000997e 54634 fiveCore_sc1_erase2G9Regs fiveCore_sc1_erase2G9Lo
        fiveCore_sc1_erase2G9Hi s1 = false := by
        cases hc : fSnapCheckTree 0x6000997e 54634 fiveCore_sc1_erase2G9Regs fiveCore_sc1_erase2G9Lo
          fiveCore_sc1_erase2G9Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase2G10Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009ae0), (2, 0x611ff91c), (5, 0xe0002000)])
        (.leaf [(6, 0x60015bd1), (7, 0xc), (8, 0x603dc000), (9, 0xf8)]))
      (.node
        (.leaf [(10, 0x603f0000), (11, 0x0), (12, 0x3)])
        (.leaf [(13, 0x603ef001), (14, 0x3), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x78), (18, 0x3), (19, 0x3c)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954)])
        (.leaf [(28, 0xe), (29, 0x2), (30, 0x98967f), (31, 0x7)]))))
private def fiveCore_sc1_erase2G10Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase2G10Hi : FChunks (Nat × Nat) :=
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
            (.leaf [(3582, 0x0), (3634, 0x310000ff), (3635, 0x30323103), (3657, 0x611ffc84),
                  (3660, 0x4)])
            (.leaf [(3661, 0x603e0000), (3662, 0x10000), (3663, 0x603dc000), (3664, 0x2000),
                  (3665, 0x60015abc)]))))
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
                  (3819, 0xf8)])
            (.leaf [(3820, 0x0), (3874, 0x0), (3875, 0xffffffff), (4046, 0x2),
                  (4047, 0x611ffbc0)]))))))
private def fiveCore_sc1_erase2G10Snap : FState :=
  mkFSnapTree 0x60009bd2 78861 fiveCore_sc1_erase2G10Regs fiveCore_sc1_erase2G10Lo
    fiveCore_sc1_erase2G10Hi

private def fiveCore_sc1_erase2G10C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x60006b28, 2), (0x600076fa, 16)])
      (.leaf [(0x6000771e, 2), (0x60007764, 16), (0x60007798, 16)]))
    (.node
      (.leaf [(0x600077ca, 10), (0x6000997e, 8)])
      (.leaf [(0x600099b4, 9), (0x60009a1a, 9), (0x60009a54, 11)]))) (.leaf none)
private theorem fiveCore_sc1_erase2G10C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G10C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G10C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x60006b28, 2), (0x60007760, 2)])
      (.leaf [(0x600077a6, 16), (0x600077da, 8), (0x600077fa, 10)]))
    (.node
      (.leaf [(0x600078a6, 16), (0x600078d6, 3)])
      (.leaf [(0x600078f6, 3), (0x60009a70, 5), (0x60009ad2, 15)]))) (.leaf none)
private theorem fiveCore_sc1_erase2G10C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G10C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G10Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase2G10C0 else fiveCore_sc1_erase2G10C1
private theorem fiveCore_sc1_erase2G10Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase2G10Caches ci) := by
  unfold fiveCore_sc1_erase2G10Caches; split
  · exact fiveCore_sc1_erase2G10C0_valid
  · exact fiveCore_sc1_erase2G10C1_valid
private def fiveCore_sc1_erase2G10Ops : List EraseOp :=
  [.run 0 13 3500, .run 1 9 246, .loop 0x60009b16 188 0x603ef000 4096 3]
private def fiveCore_sc1_erase2G10Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase2G10Caches x
    (p2FMmio none) fiveCore_sc1_erase2G10Ops fiveCore_sc1_erase2G9Snap
  if !fSnapCheckTree 0x60009bd2 78861 fiveCore_sc1_erase2G10Regs fiveCore_sc1_erase2G10Lo
    fiveCore_sc1_erase2G10Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase2G10Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase2G10Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase2G10_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase2G9Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 24227 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase2G10Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase2G10Run_isSome x
  unfold fiveCore_sc1_erase2G10Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase2G10Caches x
    (p2FMmio none) fiveCore_sc1_erase2G10Ops fiveCore_sc1_erase2G9Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase2G10Caches_valid hEnv fiveCore_sc1_erase2G10Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009bd2 78861 fiveCore_sc1_erase2G10Regs
      fiveCore_sc1_erase2G10Lo fiveCore_sc1_erase2G10Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009bd2 78861 fiveCore_sc1_erase2G10Regs fiveCore_sc1_erase2G10Lo
        fiveCore_sc1_erase2G10Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009bd2 78861 fiveCore_sc1_erase2G10Regs
          fiveCore_sc1_erase2G10Lo fiveCore_sc1_erase2G10Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase2G11Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x6000c510), (2, 0x611ff8bc), (5, 0x64)])
        (.leaf [(6, 0x60015bd1), (7, 0xd1b71759), (8, 0x611ff8dc), (9, 0x611ff98c)]))
      (.node
        (.leaf [(10, 0x31), (11, 0x32), (12, 0x38)])
        (.leaf [(13, 0x60015bd3), (14, 0x611ff8ce), (15, 0x611ff8d0), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x80), (18, 0x3), (19, 0x611ff964)])
        (.leaf [(20, 0x611ff994), (21, 0x60015bbc), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954)])
        (.leaf [(28, 0x2710), (29, 0x2), (30, 0x98967f), (31, 0x7)]))))
private def fiveCore_sc1_erase2G11Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase2G11Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8), (3442, 0xa), (3443, 0xe5c2c32f)])
            (.leaf [(3444, 0x8), (3445, 0xd2882301), (3446, 0x8), (3447, 0x9dfb8802), (3448, 0x4)]))
          (.node
            (.leaf [(3450, 0x8), (3452, 0x8), (3454, 0x8), (3456, 0x8), (3458, 0x1)])
            (.leaf [(3460, 0x2), (3461, 0xffffffff), (3462, 0xff), (3463, 0x0), (3464, 0x4)])))
        (.node
          (.node
            (.leaf [(3465, 0x3ffff), (3466, 0x3), (3467, 0x0), (3468, 0x2), (3469, 0xffffffff)])
            (.leaf [(3470, 0xff), (3471, 0x8), (3472, 0x4), (3473, 0x3ffff), (3474, 0x3)]))
          (.node
            (.leaf [(3475, 0x2), (3476, 0x2), (3477, 0xffffffff), (3478, 0xff), (3479, 0x10)])
            (.node
              (.leaf [(3480, 0x4), (3481, 0x3ffff), (3482, 0x3)])
              (.leaf [(3483, 0x4), (3484, 0x2), (3485, 0xffffffff)])))))
      (.node
        (.node
          (.node
            (.leaf [(3486, 0xff), (3487, 0x18), (3488, 0x4), (3489, 0x3ffff), (3490, 0x3)])
            (.leaf [(3491, 0x6), (3492, 0x3), (3493, 0xffffffff), (3494, 0xff), (3495, 0x0)]))
          (.node
            (.leaf [(3496, 0x4), (3497, 0x3ffff), (3498, 0x3), (3499, 0x8), (3500, 0x3)])
            (.leaf [(3501, 0xffffffff), (3502, 0xff), (3503, 0x8), (3504, 0x4), (3505, 0x3ffff)])))
        (.node
          (.node
            (.leaf [(3506, 0x3), (3507, 0xa), (3508, 0x3), (3509, 0xffffffff), (3510, 0xff)])
            (.leaf [(3511, 0x10), (3512, 0x4), (3513, 0x3ffff), (3514, 0x3), (3515, 0xc)]))
          (.node
            (.leaf [(3516, 0x3), (3517, 0xffffffff), (3518, 0xff), (3519, 0x18), (3520, 0x4)])
            (.node
              (.leaf [(3521, 0x3ffff), (3522, 0x3), (3523, 0xe)])
              (.leaf [(3524, 0x2), (3525, 0xffffffff), (3526, 0xff)]))))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3527, 0x0), (3528, 0x4), (3529, 0x3ffff), (3530, 0x3), (3531, 0x0)])
            (.leaf [(3532, 0x2), (3533, 0xffffffff), (3534, 0xff), (3535, 0x8), (3536, 0x4)]))
          (.node
            (.leaf [(3537, 0x3ffff), (3538, 0x3), (3539, 0x2), (3540, 0x2), (3541, 0xffffffff)])
            (.leaf [(3542, 0xff), (3548, 0x2), (3581, 0x611ff610), (3582, 0x0),
                  (3634, 0x310000ff)])))
        (.node
          (.node
            (.leaf [(3635, 0x38320003), (3636, 0x611ff98c), (3637, 0x611ff91c), (3638, 0x6000c510),
                  (3641, 0x611ff997)])
            (.leaf [(3642, 0x6001532c), (3643, 0xe0000020), (3644, 0x0), (3645, 0x60015a80),
                  (3646, 0x611ff9ec)]))
          (.node
            (.leaf [(3647, 0x0), (3648, 0x611ff97c), (3649, 0x611ffa74), (3650, 0x48), (3651, 0x3)])
            (.node
              (.leaf [(3652, 0xf8), (3653, 0x603dc000), (3654, 0x60009c9e)])
              (.leaf [(3657, 0x611ffc84), (3660, 0x4), (3661, 0x603e0000)])))))
      (.node
        (.node
          (.node
            (.leaf [(3662, 0x10000), (3663, 0x603dc000), (3664, 0x2000), (3673, 0x60015ba8),
                  (3674, 0x4)])
            (.leaf [(3686, 0x0), (3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78),
                  (3690, 0x603db000)]))
          (.node
            (.leaf [(3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5), (3694, 0x60014128),
                  (3695, 0x611ffc94)])
            (.leaf [(3696, 0x4b), (3697, 0x0), (3698, 0x600058e2), (3705, 0x1),
                  (3762, 0xcbd197a4)])))
        (.node
          (.node
            (.leaf [(3763, 0x83e44ad3), (3764, 0xad464e5a), (3765, 0xc73b619a), (3766, 0xa9e956cf),
                  (3767, 0x1a65baf7)])
            (.leaf [(3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592),
                  (3772, 0x4761dffb)]))
          (.node
            (.leaf [(3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca),
                  (3805, 0x15)])
            (.node
              (.leaf [(3819, 0xf8), (3820, 0x0), (3874, 0x0)])
              (.leaf [(3875, 0xffffffff), (4046, 0x2), (4047, 0x611ffbc0)])))))))
private def fiveCore_sc1_erase2G11Snap : FState :=
  mkFSnapTree 0x6000db38 99835 fiveCore_sc1_erase2G11Regs fiveCore_sc1_erase2G11Lo
    fiveCore_sc1_erase2G11Hi

private def fiveCore_sc1_erase2G11C0 : FCache :=
  fCachePopTree p2AvoidAll (.leaf [(0x600078a6, 16), (0x600078d6, 3), (0x600078f6, 3),
    (0x60009bd2, 7)]) (.leaf none)
private theorem fiveCore_sc1_erase2G11C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G11C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G11C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007482, 9), (0x60009c3c, 16), (0x60009c62, 16)])
        (.leaf [(0x60009c8a, 7), (0x6000c3cc, 16), (0x6000c3f2, 5), (0x6000c4ce, 16)]))
      (.node
        (.leaf [(0x6000c502, 10), (0x6000c568, 16), (0x6000c588, 14)])
        (.leaf [(0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3), (0x6000c7a0, 13)])))
    (.node
      (.node
        (.leaf [(0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000d8e0, 6)])
        (.leaf [(0x6000d982, 4), (0x6000d9cc, 16), (0x6000d9f6, 16), (0x6000da24, 16)]))
      (.node
        (.leaf [(0x6000da48, 16), (0x6000da7e, 16), (0x6000dab2, 16)])
        (.leaf [(0x6000dae4, 16), (0x6000db16, 12), (0x6000db42, 16),
          (0x6000db6a, 2)])))) (.leaf none)
private theorem fiveCore_sc1_erase2G11C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G11C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G11Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase2G11C0 else fiveCore_sc1_erase2G11C1
private theorem fiveCore_sc1_erase2G11Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase2G11Caches ci) := by
  unfold fiveCore_sc1_erase2G11Caches; split
  · exact fiveCore_sc1_erase2G11C0_valid
  · exact fiveCore_sc1_erase2G11C1_valid
private def fiveCore_sc1_erase2G11Ops : List EraseOp :=
  [.run 0 6 29, .loop 0x60009be4 88 0x603ef000 4096 3, .run 1 10 464]
private def fiveCore_sc1_erase2G11Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase2G11Caches x
    (p2FMmio none) fiveCore_sc1_erase2G11Ops fiveCore_sc1_erase2G10Snap
  if !fSnapCheckTree 0x6000db38 99835 fiveCore_sc1_erase2G11Regs fiveCore_sc1_erase2G11Lo
    fiveCore_sc1_erase2G11Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase2G11Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase2G11Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase2G11_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase2G10Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 20974 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase2G11Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase2G11Run_isSome x
  unfold fiveCore_sc1_erase2G11Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase2G11Caches x
    (p2FMmio none) fiveCore_sc1_erase2G11Ops fiveCore_sc1_erase2G10Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase2G11Caches_valid hEnv fiveCore_sc1_erase2G11Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x6000db38 99835 fiveCore_sc1_erase2G11Regs
      fiveCore_sc1_erase2G11Lo fiveCore_sc1_erase2G11Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x6000db38 99835 fiveCore_sc1_erase2G11Regs fiveCore_sc1_erase2G11Lo
        fiveCore_sc1_erase2G11Hi s1 = false := by
        cases hc : fSnapCheckTree 0x6000db38 99835 fiveCore_sc1_erase2G11Regs
          fiveCore_sc1_erase2G11Lo fiveCore_sc1_erase2G11Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase2G12Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009be0), (2, 0x611ff91c), (5, 0x64)])
        (.leaf [(6, 0x60015bd1), (7, 0xd1b71759), (8, 0x603dc000), (9, 0xcbd197)]))
      (.node
        (.leaf [(10, 0x603e2080), (11, 0x0), (12, 0x3)])
        (.leaf [(13, 0x2080), (14, 0x3), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x80), (18, 0x3), (19, 0x48)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954)])
        (.leaf [(28, 0x2710), (29, 0x2), (30, 0x98967f), (31, 0x7)]))))
private def fiveCore_sc1_erase2G12Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase2G12Hi : FChunks (Nat × Nat) :=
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
            (.leaf [(3581, 0x611ff610), (3582, 0x0), (3634, 0x310000ff), (3635, 0x38323103)])
            (.leaf [(3657, 0x611ffc84), (3660, 0x4), (3661, 0x603e0000), (3662, 0x10000),
                  (3663, 0x603dc000)]))))
      (.node
        (.node
          (.node
            (.leaf [(3664, 0x2000), (3665, 0x60015ac8), (3666, 0x0), (3686, 0x0)])
            (.leaf [(3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000),
                  (3691, 0x3f)]))
          (.node
            (.leaf [(3692, 0x2), (3693, 0x611ffef5), (3694, 0x60014128), (3695, 0x611ffc94)])
            (.leaf [(3696, 0x4b), (3697, 0x0), (3698, 0x600058e2), (3705, 0x1),
                  (3764, 0xad464e5a)])))
        (.node
          (.node
            (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82)])
            (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb),
                  (3773, 0x2445c3e1)]))
          (.node
            (.leaf [(3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x17),
                  (3819, 0xd3cbd197)])
            (.leaf [(3820, 0x83e44a), (3874, 0x0), (3875, 0xffffffff), (4046, 0x2),
                  (4047, 0x611ffbc0)]))))))
private def fiveCore_sc1_erase2G12Snap : FState :=
  mkFSnapTree 0x60009c3c 101681 fiveCore_sc1_erase2G12Regs fiveCore_sc1_erase2G12Lo
    fiveCore_sc1_erase2G12Hi

private def fiveCore_sc1_erase2G12C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007498, 2), (0x600076fa, 14), (0x6000772c, 16)])
        (.leaf [(0x6000775c, 3), (0x600077e6, 3), (0x600077fa, 10), (0x600078a6, 3)]))
      (.node
        (.leaf [(0x600078de, 11), (0x600098ea, 3), (0x60009912, 5), (0x6000997a, 9)])
        (.leaf [(0x600099b4, 16), (0x600099e6, 3), (0x60009a1a, 9), (0x60009a54, 16)])))
    (.node
      (.node
        (.leaf [(0x60009ad2, 15), (0x60009c9e, 1), (0x60009cc0, 2), (0x6000c510, 6)])
        (.leaf [(0x6000c52c, 16), (0x6000c556, 16), (0x6000c576, 16), (0x6000c598, 7)]))
      (.node
        (.leaf [(0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3), (0x6000c7a0, 13)])
        (.leaf [(0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000db38, 16),
          (0x6000db64, 2)])))) (.leaf none)
private theorem fiveCore_sc1_erase2G12C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G12C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G12C1 : FCache :=
  fCachePopTree p2AvoidAll (.leaf [(0x600078a6, 3), (0x600078de, 11), (0x60009bd2, 7)]) (.leaf none)
private theorem fiveCore_sc1_erase2G12C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G12C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G12Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase2G12C0 else fiveCore_sc1_erase2G12C1
private theorem fiveCore_sc1_erase2G12Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase2G12Caches ci) := by
  unfold fiveCore_sc1_erase2G12Caches; split
  · exact fiveCore_sc1_erase2G12C0_valid
  · exact fiveCore_sc1_erase2G12C1_valid
private def fiveCore_sc1_erase2G12Ops : List EraseOp :=
  [.run 0 12 1503, .loop 0x60009b16 188 0x603e2060 32 3, .run 1 6 21, .loop 0x60009be4 88 0x603e2060
  32 3]
private def fiveCore_sc1_erase2G12Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase2G12Caches x
    (p2FMmio none) fiveCore_sc1_erase2G12Ops fiveCore_sc1_erase2G11Snap
  if !fSnapCheckTree 0x60009c3c 101681 fiveCore_sc1_erase2G12Regs fiveCore_sc1_erase2G12Lo
    fiveCore_sc1_erase2G12Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase2G12Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase2G12Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase2G12_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase2G11Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1846 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase2G12Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase2G12Run_isSome x
  unfold fiveCore_sc1_erase2G12Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase2G12Caches x
    (p2FMmio none) fiveCore_sc1_erase2G12Ops fiveCore_sc1_erase2G11Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase2G12Caches_valid hEnv fiveCore_sc1_erase2G12Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009c3c 101681 fiveCore_sc1_erase2G12Regs
      fiveCore_sc1_erase2G12Lo fiveCore_sc1_erase2G12Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009c3c 101681 fiveCore_sc1_erase2G12Regs fiveCore_sc1_erase2G12Lo
        fiveCore_sc1_erase2G12Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009c3c 101681 fiveCore_sc1_erase2G12Regs
          fiveCore_sc1_erase2G12Lo fiveCore_sc1_erase2G12Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase2G13Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x600077b4), (2, 0x611ff8fc), (5, 0x64)])
        (.leaf [(6, 0x60015bd1), (7, 0xd1b71759), (8, 0x0), (9, 0xeb)]))
      (.node
        (.leaf [(10, 0x0), (11, 0x0), (12, 0x0)])
        (.leaf [(13, 0x0), (14, 0x0), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x1), (18, 0x611ff97c), (19, 0x2000)])
        (.leaf [(20, 0x603dc000), (21, 0x100), (22, 0xfffffffb), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954)])
        (.leaf [(28, 0x2710), (29, 0x2), (30, 0x98967f), (31, 0x9)]))))
private def fiveCore_sc1_erase2G13Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase2G13Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8), (3442, 0xa)])
            (.leaf [(3443, 0xe5c2c32f), (3444, 0x8), (3445, 0xd2882301), (3446, 0x8),
                  (3447, 0x9dfb8802)]))
          (.node
            (.leaf [(3448, 0x4), (3450, 0x8), (3452, 0x8), (3454, 0x8), (3456, 0x8)])
            (.leaf [(3458, 0x1), (3460, 0x2), (3461, 0xffffffff), (3462, 0xff), (3463, 0x0)])))
        (.node
          (.node
            (.leaf [(3464, 0x4), (3465, 0x3ffff), (3466, 0x3), (3467, 0x0)])
            (.leaf [(3468, 0x2), (3469, 0xffffffff), (3470, 0xff), (3471, 0x8), (3472, 0x4)]))
          (.node
            (.leaf [(3473, 0x3ffff), (3474, 0x3), (3475, 0x2), (3476, 0x2), (3477, 0xffffffff)])
            (.leaf [(3478, 0xff), (3479, 0x10), (3480, 0x4), (3481, 0x3ffff), (3482, 0x3)]))))
      (.node
        (.node
          (.node
            (.leaf [(3483, 0x4), (3484, 0x2), (3485, 0xffffffff), (3486, 0xff)])
            (.leaf [(3487, 0x18), (3488, 0x4), (3489, 0x3ffff), (3490, 0x3), (3491, 0x6)]))
          (.node
            (.leaf [(3492, 0x3), (3493, 0xffffffff), (3494, 0xff), (3495, 0x0), (3496, 0x4)])
            (.leaf [(3497, 0x3ffff), (3498, 0x3), (3499, 0x8), (3500, 0x3), (3501, 0xffffffff)])))
        (.node
          (.node
            (.leaf [(3502, 0xff), (3503, 0x8), (3504, 0x4), (3505, 0x3ffff)])
            (.leaf [(3506, 0x3), (3507, 0xa), (3508, 0x3), (3509, 0xffffffff), (3510, 0xff)]))
          (.node
            (.leaf [(3511, 0x10), (3512, 0x4), (3513, 0x3ffff), (3514, 0x3), (3515, 0xc)])
            (.leaf [(3516, 0x3), (3517, 0xffffffff), (3518, 0xff), (3519, 0x18), (3520, 0x4)])))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3521, 0x3ffff), (3522, 0x3), (3523, 0xe), (3524, 0x2)])
            (.leaf [(3525, 0xffffffff), (3526, 0xff), (3527, 0x0), (3528, 0x4), (3529, 0x3ffff)]))
          (.node
            (.leaf [(3530, 0x3), (3531, 0x0), (3532, 0x2), (3533, 0xffffffff), (3534, 0xff)])
            (.leaf [(3535, 0x8), (3536, 0x4), (3537, 0x3ffff), (3538, 0x3), (3539, 0x2)])))
        (.node
          (.node
            (.leaf [(3540, 0x2), (3541, 0xffffffff), (3542, 0xff), (3548, 0x2)])
            (.leaf [(3581, 0x611ff610), (3582, 0x0), (3634, 0x310000ff), (3635, 0x31000003),
                  (3647, 0x0)]))
          (.node
            (.leaf [(3648, 0x611ff97c), (3649, 0x611ffa74), (3650, 0x54), (3651, 0x3),
                  (3652, 0x4ad3cb)])
            (.leaf [(3653, 0x603dc000), (3654, 0x60009a70), (3657, 0x611ffc84), (3660, 0x4),
                  (3661, 0x603e0000)]))))
      (.node
        (.node
          (.node
            (.leaf [(3662, 0x10000), (3663, 0x603dc000), (3664, 0x2000), (3665, 0x60015ad4)])
            (.leaf [(3666, 0x0), (3686, 0x0), (3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78)]))
          (.node
            (.leaf [(3690, 0x603db000), (3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5),
                  (3694, 0x60014128)])
            (.leaf [(3695, 0x611ffc94), (3696, 0x4b), (3697, 0x0), (3698, 0x600058e2),
                  (3705, 0x1)])))
        (.node
          (.node
            (.leaf [(3764, 0xad464e5a), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7),
                  (3768, 0xf7eeaf82)])
            (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb),
                  (3773, 0x2445c3e1)]))
          (.node
            (.leaf [(3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x17),
                  (3819, 0xe44ad3cb)])
            (.leaf [(3820, 0x83), (3874, 0x0), (3875, 0xffffffff), (4046, 0x2),
                  (4047, 0x611ffbc0)]))))))
private def fiveCore_sc1_erase2G13Snap : FState :=
  mkFSnapTree 0x600077de 105762 fiveCore_sc1_erase2G13Regs fiveCore_sc1_erase2G13Lo
    fiveCore_sc1_erase2G13Hi

private def fiveCore_sc1_erase2G13C0 : FCache :=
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
private theorem fiveCore_sc1_erase2G13C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G13C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G13C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x60006b28, 2), (0x600076fa, 16)])
      (.leaf [(0x6000771e, 2), (0x60007764, 16), (0x60007798, 16)]))
    (.node
      (.leaf [(0x600077ca, 10), (0x6000998c, 3)])
      (.leaf [(0x600099b4, 9), (0x60009a1a, 9), (0x60009a54, 11)]))) (.leaf none)
private theorem fiveCore_sc1_erase2G13C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G13C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G13Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase2G13C0 else fiveCore_sc1_erase2G13C1
private theorem fiveCore_sc1_erase2G13Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase2G13Caches ci) := by
  unfold fiveCore_sc1_erase2G13Caches; split
  · exact fiveCore_sc1_erase2G13C0_valid
  · exact fiveCore_sc1_erase2G13C1_valid
private def fiveCore_sc1_erase2G13Ops : List EraseOp := [.run 0 11 581, .run 1 13 3500]
private def fiveCore_sc1_erase2G13Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase2G13Caches x
    (p2FMmio none) fiveCore_sc1_erase2G13Ops fiveCore_sc1_erase2G12Snap
  if !fSnapCheckTree 0x600077de 105762 fiveCore_sc1_erase2G13Regs fiveCore_sc1_erase2G13Lo
    fiveCore_sc1_erase2G13Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase2G13Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase2G13Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase2G13_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase2G12Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 4081 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase2G13Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase2G13Run_isSome x
  unfold fiveCore_sc1_erase2G13Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase2G13Caches x
    (p2FMmio none) fiveCore_sc1_erase2G13Ops fiveCore_sc1_erase2G12Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase2G13Caches_valid hEnv fiveCore_sc1_erase2G13Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x600077de 105762 fiveCore_sc1_erase2G13Regs
      fiveCore_sc1_erase2G13Lo fiveCore_sc1_erase2G13Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x600077de 105762 fiveCore_sc1_erase2G13Regs fiveCore_sc1_erase2G13Lo
        fiveCore_sc1_erase2G13Hi s1 = false := by
        cases hc : fSnapCheckTree 0x600077de 105762 fiveCore_sc1_erase2G13Regs
          fiveCore_sc1_erase2G13Lo fiveCore_sc1_erase2G13Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase2G14Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009be0), (2, 0x611ff91c), (5, 0x64)])
        (.leaf [(6, 0x60015bd1), (7, 0xd1b71759), (8, 0x603dc000), (9, 0x4ad3cb)]))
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
private def fiveCore_sc1_erase2G14Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase2G14Hi : FChunks (Nat × Nat) :=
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
            (.leaf [(3664, 0x2000), (3665, 0x60015ad4), (3666, 0x0), (3686, 0x0)])
            (.leaf [(3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000),
                  (3691, 0x3f)]))
          (.node
            (.leaf [(3692, 0x2), (3693, 0x611ffef5), (3694, 0x60014128), (3695, 0x611ffc94)])
            (.leaf [(3696, 0x4b), (3697, 0x0), (3698, 0x600058e2), (3705, 0x1),
                  (3764, 0xad464e5a)])))
        (.node
          (.node
            (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82)])
            (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592), (3772, 0x4761dffb),
                  (3773, 0x2445c3e1)]))
          (.node
            (.leaf [(3774, 0xdb97110a), (3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x17),
                  (3819, 0xe44ad3cb)])
            (.leaf [(3820, 0x83), (3874, 0x0), (3875, 0xffffffff), (4046, 0x2),
                  (4047, 0x611ffbc0)]))))))
private def fiveCore_sc1_erase2G14Snap : FState :=
  mkFSnapTree 0x60009c3c 147252 fiveCore_sc1_erase2G14Regs fiveCore_sc1_erase2G14Lo
    fiveCore_sc1_erase2G14Hi

private def fiveCore_sc1_erase2G14C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x60006b28, 2), (0x60007760, 2)])
      (.leaf [(0x600077a6, 16), (0x600077da, 8), (0x600077fa, 10)]))
    (.node
      (.leaf [(0x600078a6, 16), (0x600078d6, 3)])
      (.leaf [(0x600078f6, 3), (0x60009a70, 5), (0x60009ad2, 15)]))) (.leaf none)
private theorem fiveCore_sc1_erase2G14C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G14C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G14C1 : FCache :=
  fCachePopTree p2AvoidAll (.leaf [(0x600078a6, 16), (0x600078d6, 3), (0x600078f6, 3),
    (0x60009bd2, 7)]) (.leaf none)
private theorem fiveCore_sc1_erase2G14C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G14C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G14Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase2G14C0 else fiveCore_sc1_erase2G14C1
private theorem fiveCore_sc1_erase2G14Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase2G14Caches ci) := by
  unfold fiveCore_sc1_erase2G14Caches; split
  · exact fiveCore_sc1_erase2G14C0_valid
  · exact fiveCore_sc1_erase2G14C1_valid
private def fiveCore_sc1_erase2G14Ops : List EraseOp :=
  [.run 0 10 499, .loop 0x60009b16 188 0x603e1000 4096 3, .run 1 6 29, .loop 0x60009be4 88
  0x603e1000 4096 3]
private def fiveCore_sc1_erase2G14Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase2G14Caches x
    (p2FMmio none) fiveCore_sc1_erase2G14Ops fiveCore_sc1_erase2G13Snap
  if !fSnapCheckTree 0x60009c3c 147252 fiveCore_sc1_erase2G14Regs fiveCore_sc1_erase2G14Lo
    fiveCore_sc1_erase2G14Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase2G14Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase2G14Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase2G14_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase2G13Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 41490 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase2G14Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase2G14Run_isSome x
  unfold fiveCore_sc1_erase2G14Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase2G14Caches x
    (p2FMmio none) fiveCore_sc1_erase2G14Ops fiveCore_sc1_erase2G13Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase2G14Caches_valid hEnv fiveCore_sc1_erase2G14Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009c3c 147252 fiveCore_sc1_erase2G14Regs
      fiveCore_sc1_erase2G14Lo fiveCore_sc1_erase2G14Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009c3c 147252 fiveCore_sc1_erase2G14Regs fiveCore_sc1_erase2G14Lo
        fiveCore_sc1_erase2G14Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009c3c 147252 fiveCore_sc1_erase2G14Regs
          fiveCore_sc1_erase2G14Lo fiveCore_sc1_erase2G14Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

@[expose] public def sc1Erase2EndRegs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60005c0e), (2, 0x611ff9cc), (5, 0x64)])
        (.leaf [(6, 0x60013df4), (7, 0xd1b71759), (8, 0x0), (9, 0x83e44a)]))
      (.node
        (.leaf [(10, 0x611ffef4), (11, 0x611ffbd0), (12, 0x611ff9ec)])
        (.leaf [(13, 0x60000000), (14, 0x611ffcb4), (15, 0x7c), (16, 0x0)])))
    (.node
      (.node
        (.leaf [(17, 0x28), (18, 0x2), (19, 0x60014e40)])
        (.leaf [(20, 0x60014128), (21, 0x611ffbd4), (22, 0x611ffbf4), (23, 0x603db000)]))
      (.node
        (.leaf [(24, 0x611ffef8), (25, 0x3f), (26, 0x40040000), (27, 0x60000808)])
        (.leaf [(28, 0x2710), (29, 0x2), (30, 0x98967f), (31, 0x611ffcb4)]))))
@[expose] public def sc1Erase2EndLo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
@[expose] public def sc1Erase2EndHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8)])
            (.leaf [(3442, 0xa), (3443, 0xe5c2c32f), (3444, 0x8), (3445, 0xd2882301)]))
          (.node
            (.leaf [(3446, 0x8), (3447, 0x9dfb8802), (3448, 0x4), (3450, 0x8)])
            (.leaf [(3452, 0x8), (3454, 0x8), (3456, 0x8), (3458, 0x1)])))
        (.node
          (.node
            (.leaf [(3460, 0x2), (3461, 0xffffffff), (3462, 0xff), (3463, 0x0)])
            (.leaf [(3464, 0x4), (3465, 0x3ffff), (3466, 0x3), (3467, 0x0)]))
          (.node
            (.leaf [(3468, 0x2), (3469, 0xffffffff), (3470, 0xff), (3471, 0x8)])
            (.leaf [(3472, 0x4), (3473, 0x3ffff), (3474, 0x3), (3475, 0x2)]))))
      (.node
        (.node
          (.node
            (.leaf [(3476, 0x2), (3477, 0xffffffff), (3478, 0xff)])
            (.leaf [(3479, 0x10), (3480, 0x4), (3481, 0x3ffff), (3482, 0x3)]))
          (.node
            (.leaf [(3483, 0x4), (3484, 0x2), (3485, 0xffffffff), (3486, 0xff)])
            (.leaf [(3487, 0x18), (3488, 0x4), (3489, 0x3ffff), (3490, 0x3)])))
        (.node
          (.node
            (.leaf [(3491, 0x6), (3492, 0x3), (3493, 0xffffffff), (3494, 0xff)])
            (.leaf [(3495, 0x0), (3496, 0x4), (3497, 0x3ffff), (3498, 0x3)]))
          (.node
            (.leaf [(3499, 0x8), (3500, 0x3), (3501, 0xffffffff), (3502, 0xff)])
            (.leaf [(3503, 0x8), (3504, 0x4), (3505, 0x3ffff), (3506, 0x3)])))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [(3507, 0xa), (3508, 0x3), (3509, 0xffffffff)])
            (.leaf [(3510, 0xff), (3511, 0x10), (3512, 0x4), (3513, 0x3ffff)]))
          (.node
            (.leaf [(3514, 0x3), (3515, 0xc), (3516, 0x3), (3517, 0xffffffff)])
            (.leaf [(3518, 0xff), (3519, 0x18), (3520, 0x4), (3521, 0x3ffff)])))
        (.node
          (.node
            (.leaf [(3522, 0x3), (3523, 0xe), (3524, 0x2), (3525, 0xffffffff)])
            (.leaf [(3526, 0xff), (3527, 0x0), (3528, 0x4), (3529, 0x3ffff)]))
          (.node
            (.leaf [(3530, 0x3), (3531, 0x0), (3532, 0x2), (3533, 0xffffffff)])
            (.leaf [(3534, 0xff), (3535, 0x8), (3536, 0x4), (3537, 0x3ffff)]))))
      (.node
        (.node
          (.node
            (.leaf [(3538, 0x3), (3539, 0x2), (3540, 0x2)])
            (.leaf [(3541, 0xffffffff), (3542, 0xff), (3548, 0x2), (3581, 0x611ff610)]))
          (.node
            (.leaf [(3582, 0x0), (3705, 0x1), (3765, 0xc73b619a), (3766, 0xa9e956cf)])
            (.leaf [(3767, 0x1a65baf7), (3768, 0xf7eeaf82), (3769, 0x20f52ebe),
                  (3770, 0xa40ff8a9)])))
        (.node
          (.node
            (.leaf [(3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a)])
            (.leaf [(3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x18), (3819, 0x83e44a)]))
          (.node
            (.leaf [(3820, 0x0), (3828, 0x60014dbc), (3829, 0x2), (3830, 0x60020000)])
            (.node
              (.leaf [(3831, 0x60000000), (3832, 0x7c), (3873, 0x1), (3874, 0x2),
                    (3880, 0x60014e10)])
              (.leaf [(3881, 0x3), (3882, 0x60060000), (3883, 0x60000000), (3884, 0x7c),
                    (4046, 0x2), (4047, 0x611ffbc0)])))))))
@[expose] public def sc1Erase2EndSnap : FState :=
  mkFSnapTree 0x60005c22 149621 sc1Erase2EndRegs sc1Erase2EndLo sc1Erase2EndHi

private def fiveCore_sc1_erase2G15C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007482, 9), (0x60009c3c, 16), (0x60009c62, 16)])
        (.leaf [(0x60009c8a, 8), (0x60009cc0, 3), (0x60009cea, 5), (0x60009d5c, 4)]))
      (.node
        (.leaf [(0x6000c3cc, 16), (0x6000c3f2, 5), (0x6000c4ce, 16), (0x6000c502, 12)])
        (.leaf [(0x6000c52c, 16), (0x6000c556, 16), (0x6000c576, 16), (0x6000c598, 7)])))
    (.node
      (.node
        (.leaf [(0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3)])
        (.leaf [(0x6000c7a0, 13), (0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000d8e0, 6)]))
      (.node
        (.leaf [(0x6000d982, 4), (0x6000d9cc, 16), (0x6000d9f6, 16), (0x6000da24, 16)])
        (.leaf [(0x6000da48, 8), (0x6000dae8, 16), (0x6000db1a, 16),
          (0x6000db48, 16)])))) (.leaf none)
private theorem fiveCore_sc1_erase2G15C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G15C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G15C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60000618, 9), (0x6000066c, 11), (0x600058e2, 7), (0x60005908, 1)])
        (.node
          (.leaf [(0x6000592a, 9), (0x60005aa6, 16)])
          (.leaf [(0x60005ade, 16), (0x60005b18, 16), (0x60005b46, 3)])))
      (.node
        (.leaf [(0x60005b70, 4), (0x60005bc2, 9), (0x60005bfc, 13), (0x600075f0, 16)])
        (.node
          (.leaf [(0x60007614, 3), (0x60007624, 16)])
          (.leaf [(0x60007690, 16), (0x600076c8, 7), (0x600076fa, 14)]))))
    (.node
      (.node
        (.leaf [(0x6000772c, 16), (0x6000775c, 3), (0x600077e6, 3), (0x600077fa, 10)])
        (.node
          (.leaf [(0x6000941c, 10), (0x6000944c, 12)])
          (.leaf [(0x60009d68, 5), (0x60009d96, 16), (0x60009dc2, 4)])))
      (.node
        (.leaf [(0x60009df0, 3), (0x60009e1c, 2), (0x60009e56, 16), (0x60009e78, 2)])
        (.node
          (.leaf [(0x60013df4, 2), (0x60013e68, 8)])
          (.leaf [(0x60013e98, 16), (0x60013ece, 2), (0x60013eee, 3)]))))) (.leaf none)
private theorem fiveCore_sc1_erase2G15C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase2G15C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase2G15Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase2G15C0 else fiveCore_sc1_erase2G15C1
private theorem fiveCore_sc1_erase2G15Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase2G15Caches ci) := by
  unfold fiveCore_sc1_erase2G15Caches; split
  · exact fiveCore_sc1_erase2G15C0_valid
  · exact fiveCore_sc1_erase2G15C1_valid
private def fiveCore_sc1_erase2G15Ops : List EraseOp := [.run 0 11 602, .run 1 12 1767]
private def fiveCore_sc1_erase2G15Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase2G15Caches x
    (p2FMmio none) fiveCore_sc1_erase2G15Ops fiveCore_sc1_erase2G14Snap
  if !fSnapCheckTree 0x60005c22 149621 sc1Erase2EndRegs sc1Erase2EndLo sc1Erase2EndHi s1 then none
  some s1

private theorem fiveCore_sc1_erase2G15Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase2G15Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase2G15_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase2G14Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 2369 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 sc1Erase2EndSnap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase2G15Run_isSome x
  unfold fiveCore_sc1_erase2G15Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase2G15Caches x
    (p2FMmio none) fiveCore_sc1_erase2G15Ops fiveCore_sc1_erase2G14Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase2G15Caches_valid hEnv fiveCore_sc1_erase2G15Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60005c22 149621 sc1Erase2EndRegs sc1Erase2EndLo sc1Erase2EndHi s1
      = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60005c22 149621 sc1Erase2EndRegs sc1Erase2EndLo sc1Erase2EndHi s1 =
        false := by
        cases hc : fSnapCheckTree 0x60005c22 149621 sc1Erase2EndRegs sc1Erase2EndLo sc1Erase2EndHi
          s1; rfl; exact absurd hc hC
      simp [hF] at hRun

public section

@[expose] def sc1Erase2EndZeroSnap : FState :=
  mkFSnapTree 0x60005c22 0 sc1Erase2EndRegs sc1Erase2EndLo sc1Erase2EndHi

/-- **Phase 2 `FiveCoreBoot0Sc1Erase2` (`tick 6192831 → 6342452`, `149621` steps, `<= std3`):** -/
theorem fiveCore_sc1_erase2_trace (env : MmioEnv 32) {x : BitVec 32} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches st0.tick sc1Erase2StartSnap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 149621 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches st1.tick sc1Erase2EndZeroSnap st1 := by
  obtain ⟨st7, hBA7, hInv7, hNsA7, hNbA7, hM7⟩ :=
    fiveCore_sc1_erase2_partA_sound env hNd hInv hM0
  obtain ⟨st8, hB8, hInv8, hNs8, hNb8, hM8⟩ := fiveCore_sc1_erase2G8_sound env hNd hInv7 hM7
  have hBA8 := boot0StepsAvoids_trans hBA7 hB8
  have hNsA8 := nonSramEq_trans hNsA7 hNs8
  have hNbA8 := boot0NoBioMmio_trans_steps hBA7.1 hB8.1 hNbA7 hNb8
  obtain ⟨st9, hB9, hInv9, hNs9, hNb9, hM9⟩ := fiveCore_sc1_erase2G9_sound env hNd hInv8 hM8
  have hBA9 := boot0StepsAvoids_trans hBA8 hB9
  have hNsA9 := nonSramEq_trans hNsA8 hNs9
  have hNbA9 := boot0NoBioMmio_trans_steps hBA8.1 hB9.1 hNbA8 hNb9
  obtain ⟨st10, hB10, hInv10, hNs10, hNb10, hM10⟩ := fiveCore_sc1_erase2G10_sound env hNd hInv9 hM9
  have hBA10 := boot0StepsAvoids_trans hBA9 hB10
  have hNsA10 := nonSramEq_trans hNsA9 hNs10
  have hNbA10 := boot0NoBioMmio_trans_steps hBA9.1 hB10.1 hNbA9 hNb10
  obtain ⟨st11, hB11, hInv11, hNs11, hNb11, hM11⟩ :=
    fiveCore_sc1_erase2G11_sound env hNd hInv10 hM10
  have hBA11 := boot0StepsAvoids_trans hBA10 hB11
  have hNsA11 := nonSramEq_trans hNsA10 hNs11
  have hNbA11 := boot0NoBioMmio_trans_steps hBA10.1 hB11.1 hNbA10 hNb11
  obtain ⟨st12, hB12, hInv12, hNs12, hNb12, hM12⟩ :=
    fiveCore_sc1_erase2G12_sound env hNd hInv11 hM11
  have hBA12 := boot0StepsAvoids_trans hBA11 hB12
  have hNsA12 := nonSramEq_trans hNsA11 hNs12
  have hNbA12 := boot0NoBioMmio_trans_steps hBA11.1 hB12.1 hNbA11 hNb12
  obtain ⟨st13, hB13, hInv13, hNs13, hNb13, hM13⟩ :=
    fiveCore_sc1_erase2G13_sound env hNd hInv12 hM12
  have hBA13 := boot0StepsAvoids_trans hBA12 hB13
  have hNsA13 := nonSramEq_trans hNsA12 hNs13
  have hNbA13 := boot0NoBioMmio_trans_steps hBA12.1 hB13.1 hNbA12 hNb13
  obtain ⟨st14, hB14, hInv14, hNs14, hNb14, hM14⟩ :=
    fiveCore_sc1_erase2G14_sound env hNd hInv13 hM13
  have hBA14 := boot0StepsAvoids_trans hBA13 hB14
  have hNsA14 := nonSramEq_trans hNsA13 hNs14
  have hNbA14 := boot0NoBioMmio_trans_steps hBA13.1 hB14.1 hNbA13 hNb14
  obtain ⟨st15, hB15, hInv15, hNs15, hNb15, hM15⟩ :=
    fiveCore_sc1_erase2G15_sound env hNd hInv14 hM14
  have hBA15 := boot0StepsAvoids_trans hBA14 hB15
  have hNsA15 := nonSramEq_trans hNsA14 hNs15
  have hNbA15 := boot0NoBioMmio_trans_steps hBA14.1 hB15.1 hNbA14 hNb15
  have hMZero : FStateMatches st15.tick sc1Erase2EndZeroSnap st15 :=
    ⟨hM15.1, hM15.2.1, (Nat.add_zero _).symm, hM15.2.2.2.1, hM15.2.2.2.2.1, hM15.2.2.2.2.2⟩
  exact ⟨st15, hBA15, hInv15, hNsA15, hNbA15, hMZero⟩

end -- public section

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_sc1_erase2_trace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_sc1_erase2_trace

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
