/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0CuHelper
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Phase 2 Erase Module (`FiveCoreBoot0Sc1Erase1`, `tick 6046075 → 6192831`, `146756` steps)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`, zero `maxRecDepth`/`maxHeartbeats`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public def sc1Erase1StartRegs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(2, 0x611ff42c), (8, 0x0), (9, 0x41c694)])
      (.leaf [(10, 0x0), (18, 0x611ffc84), (19, 0x611ffa74), (20, 0x3f)]))
    (.node
      (.leaf [(21, 0x60000000), (22, 0x7c), (23, 0xe0)])
      (.leaf [(24, 0x611ff9ec), (25, 0x1), (26, 0x603da000), (27, 0x61006028)])))
@[expose] public def sc1Erase1StartLo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x4c), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000)])
    (.leaf [(6144, 0x28), (6145, 0x61006074), (6148, 0x806e4b9f), (6173, 0x3ff8c), (6174, 0x0)]))
@[expose] public def sc1Erase1StartHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3345, 0x600000bc), (3350, 0x60000000), (3388, 0x1)])
          (.leaf [(3389, 0x1), (3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8)]))
        (.node
          (.leaf [(3443, 0xe5c2c32f), (3445, 0xd2882319), (3447, 0x9dfb8858)])
          (.leaf [(3669, 0x4a), (3670, 0x61006028), (3686, 0x0), (3687, 0x611ffbc0)])))
      (.node
        (.node
          (.leaf [(3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000)])
          (.leaf [(3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5), (3694, 0x60014128)]))
        (.node
          (.leaf [(3695, 0x611ffc94), (3696, 0x0), (3697, 0x0)])
          (.leaf [(3698, 0x60005578), (3705, 0x1), (3752, 0xb66f2aef), (3753, 0xb8b55c6f)]))))
    (.node
      (.node
        (.node
          (.leaf [(3754, 0x4ae2aa33), (3755, 0x9744d1a2), (3756, 0x9b6f1c29)])
          (.leaf [(3757, 0xaa24c2a1), (3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5)]))
        (.node
          (.leaf [(3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3)])
          (.leaf [(3764, 0xad464e5a), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7)])))
      (.node
        (.node
          (.leaf [(3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9)])
          (.leaf [(3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a)]))
        (.node
          (.leaf [(3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0xb)])
          (.leaf [(3819, 0x0), (3820, 0x0), (4046, 0x2), (4047, 0x611ffbc0)])))))
@[expose] public def sc1Erase1StartSnap : FState :=
  mkFSnapTree 0x6000b5c4 0 sc1Erase1StartRegs sc1Erase1StartLo sc1Erase1StartHi

private def fiveCore_sc1_erase1Step1Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(2, 0x611ff42c), (8, 0x0), (9, 0x41c694)])
      (.leaf [(10, 0x0), (18, 0x611ffc84), (19, 0x611ffa74), (20, 0x3f)]))
    (.node
      (.leaf [(21, 0x60000000), (22, 0x7c), (23, 0xe0)])
      (.leaf [(24, 0x611ff9ec), (25, 0x1), (26, 0x603da000), (27, 0x61006028)])))
private def fiveCore_sc1_erase1Step1Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x4c), (5, 0x61006000), (6, 0x61006000), (7, 0x61046000)])
    (.leaf [(6144, 0x28), (6145, 0x61006074), (6148, 0x806e4b9f), (6173, 0x3ff8c), (6174, 0x0)]))
private def fiveCore_sc1_erase1Step1Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3345, 0x600000bc), (3350, 0x60000000), (3388, 0x1)])
          (.leaf [(3389, 0x1), (3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8)]))
        (.node
          (.leaf [(3443, 0xe5c2c32f), (3445, 0xd2882319), (3447, 0x9dfb8858)])
          (.leaf [(3669, 0x4a), (3670, 0x61006028), (3686, 0x0), (3687, 0x611ffbc0)])))
      (.node
        (.node
          (.leaf [(3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000)])
          (.leaf [(3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5), (3694, 0x60014128)]))
        (.node
          (.leaf [(3695, 0x611ffc94), (3696, 0x0), (3697, 0x0)])
          (.leaf [(3698, 0x60005578), (3705, 0x1), (3752, 0xb66f2aef), (3753, 0xb8b55c6f)]))))
    (.node
      (.node
        (.node
          (.leaf [(3754, 0x4ae2aa33), (3755, 0x9744d1a2), (3756, 0x9b6f1c29)])
          (.leaf [(3757, 0xaa24c2a1), (3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5)]))
        (.node
          (.leaf [(3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3)])
          (.leaf [(3764, 0xad464e5a), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7)])))
      (.node
        (.node
          (.leaf [(3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9)])
          (.leaf [(3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a)]))
        (.node
          (.leaf [(3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0xb)])
          (.leaf [(3819, 0x0), (3820, 0x0), (4046, 0x2), (4047, 0x611ffbc0)])))))
private def fiveCore_sc1_erase1Step1Snap : FState :=
  mkFSnapTree 0x6000bb46 1 fiveCore_sc1_erase1Step1Regs fiveCore_sc1_erase1Step1Lo
    fiveCore_sc1_erase1Step1Hi

private def erFirstCache : FCache :=
  fCachePopRange (p2AvoidExcept 0x6000_b5c4#32) 0x6000_b5c4 1 (.leaf none)

private theorem erFirstCache_valid : FCacheValid (p2AvoidExcept 0x6000_b5c4#32) erFirstCache :=
  fCachePopRange_valid _ _ _ _ (fCacheEmpty_valid _)

private def erFirstRun (x : BitVec 32) : Option FState := do
  let s1 ← fRun erFirstCache x (p2FMmio none) 2 1 sc1Erase1StartSnap
  if !fSnapCheckTree 0x6000bb46 1 fiveCore_sc1_erase1Step1Regs fiveCore_sc1_erase1Step1Lo
    fiveCore_sc1_erase1Step1Hi s1 then none
  some s1

private theorem erFirstRun_isSome (x : BitVec 32) : (erFirstRun x).isSome = true := rfl

private theorem erFirst_sound (env : MmioEnv 32) {x : BitVec 32} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches st0.tick sc1Erase1StartSnap st0) :
    ∃ st1, Boot0Steps env 1 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches st0.tick fiveCore_sc1_erase1Step1Snap st1 := by
  have hEnv := p2FMmio_none_agrees env st0.tick hNd
  have hRun := erFirstRun_isSome x
  unfold erFirstRun at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRun erFirstCache x (p2FMmio none) 2 1 sc1Erase1StartSnap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRun_sound env 2 1 erFirstCache_valid hEnv hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x6000bb46 1 fiveCore_sc1_erase1Step1Regs
      fiveCore_sc1_erase1Step1Lo fiveCore_sc1_erase1Step1Hi s1 = true
    · exact ⟨st1, hB1.1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x6000bb46 1 fiveCore_sc1_erase1Step1Regs fiveCore_sc1_erase1Step1Lo
        fiveCore_sc1_erase1Step1Hi s1 = false := by
        cases hc : fSnapCheckTree 0x6000bb46 1 fiveCore_sc1_erase1Step1Regs
          fiveCore_sc1_erase1Step1Lo fiveCore_sc1_erase1Step1Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase1G0Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x600097be), (2, 0x611ff5cc), (5, 0x7)])
        (.leaf [(6, 0x6001352a), (7, 0x6), (8, 0x0)]))
      (.node
        (.leaf [(9, 0x611ff5d4), (10, 0x4), (11, 0x3)])
        (.leaf [(12, 0x4b), (13, 0x2), (14, 0x316f6162), (15, 0xe0002000)])))
    (.node
      (.node
        (.leaf [(16, 0x1), (17, 0x30000), (18, 0x611ff92c)])
        (.leaf [(19, 0x8), (20, 0x611ffef5), (21, 0x2)]))
      (.node
        (.leaf [(22, 0x3f), (23, 0x611ff9ec), (24, 0x60014e78)])
        (.leaf [(25, 0x7), (26, 0x611ffbc0), (27, 0x0), (28, 0x5)]))))
private def fiveCore_sc1_erase1G0Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase1G0Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8)])
          (.leaf [(3443, 0xe5c2c32f), (3445, 0xd2882319), (3447, 0x9dfb8858), (3650, 0x60014128)]))
        (.node
          (.leaf [(3651, 0x611ffc94), (3652, 0x4b), (3653, 0x0)])
          (.leaf [(3654, 0x600097be), (3657, 0x611ffc84), (3659, 0xe0002000), (3686, 0x0)])))
      (.node
        (.node
          (.leaf [(3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78)])
          (.leaf [(3690, 0x603db000), (3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5)]))
        (.node
          (.leaf [(3694, 0x60014128), (3695, 0x611ffc94), (3696, 0x4b)])
          (.leaf [(3697, 0x0), (3698, 0x60005836), (3705, 0x1), (3754, 0x4ae2aa33)]))))
    (.node
      (.node
        (.node
          (.leaf [(3755, 0x9744d1a2), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1)])
          (.leaf [(3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2)]))
        (.node
          (.leaf [(3762, 0xcbd197a4), (3763, 0x83e44ad3), (3764, 0xad464e5a)])
          (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82)])))
      (.node
        (.node
          (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592)])
          (.leaf [(3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c)]))
        (.node
          (.leaf [(3776, 0xd18d94ca), (3805, 0xd), (3819, 0xb8), (3820, 0x0)])
          (.leaf [(3874, 0x0), (3875, 0xffffffff), (4046, 0x2), (4047, 0x611ffbc0)])))))
private def fiveCore_sc1_erase1G0Snap : FState :=
  mkFSnapTree 0x60007f74 3427 fiveCore_sc1_erase1G0Regs fiveCore_sc1_erase1G0Lo
    fiveCore_sc1_erase1G0Hi

private def fiveCore_sc1_erase1G0C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.node
          (.leaf [(0x60000682, 6), (0x60005578, 4)])
          (.leaf [(0x60007482, 9), (0x6000750c, 16), (0x6000752e, 1)]))
        (.node
          (.leaf [(0x6000a7fa, 15), (0x6000b5c4, 1)])
          (.leaf [(0x6000b6c0, 4), (0x6000b71a, 9), (0x6000b754, 3)])))
      (.node
        (.node
          (.leaf [(0x6000b794, 4), (0x6000b7ee, 9)])
          (.leaf [(0x6000b828, 16), (0x6000b8bc, 7), (0x6000b920, 9)]))
        (.node
          (.leaf [(0x6000b95a, 3), (0x6000b980, 2), (0x6000b9f2, 1)])
          (.leaf [(0x6000ba14, 2), (0x6000bac2, 1), (0x6000bae4, 16)]))))
    (.node
      (.node
        (.node
          (.leaf [(0x6000bb14, 3), (0x6000bb46, 1)])
          (.leaf [(0x6000bb68, 15), (0x6000bbbe, 10), (0x6000bc44, 2)]))
        (.node
          (.leaf [(0x6000bc68, 2), (0x6000be38, 16), (0x6000be6a, 4)])
          (.leaf [(0x6000be9c, 9), (0x6000bed6, 7), (0x6000c3cc, 16)])))
      (.node
        (.node
          (.leaf [(0x6000c3f2, 5), (0x6000c4ce, 2)])
          (.leaf [(0x6000c524, 16), (0x6000c550, 12), (0x6001392e, 12)]))
        (.node
          (.leaf [(0x60013af8, 13), (0x60013b32, 10), (0x60013b8e, 5)])
          (.leaf [(0x60013bcc, 16), (0x60013bfc, 10), (0x60013c2a, 10)]))))) (.leaf none)
private theorem fiveCore_sc1_erase1G0C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G0C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G0C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x6000068e, 5), (0x60005584, 4), (0x6000559c, 9), (0x600055d6, 9)])
        (.node
          (.leaf [(0x60005610, 4), (0x60005628, 9)])
          (.leaf [(0x60005662, 3), (0x600056f0, 1), (0x60005712, 4)])))
      (.node
        (.leaf [(0x6000572a, 9), (0x60005764, 3), (0x6000577a, 9), (0x600057a2, 7)])
        (.node
          (.leaf [(0x600057c6, 2), (0x600057da, 9)])
          (.leaf [(0x60005802, 7), (0x60005826, 6), (0x60007f3e, 16)]))))
    (.node
      (.node
        (.leaf [(0x60007f6c, 16), (0x60007f98, 16), (0x60007fce, 16), (0x60008008, 16)])
        (.node
          (.leaf [(0x60008048, 16), (0x60008088, 16)])
          (.leaf [(0x600080c6, 16), (0x600080f8, 16), (0x6000812c, 16)])))
      (.node
        (.leaf [(0x60008160, 16), (0x60008196, 2), (0x6000978e, 16), (0x600097ae, 5)])
        (.node
          (.leaf [(0x60013df4, 2), (0x60013e68, 8)])
          (.leaf [(0x60013e98, 16), (0x60013ece, 2), (0x60013eee, 3)]))))) (.leaf none)
private theorem fiveCore_sc1_erase1G0C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G0C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G0Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase1G0C0 else fiveCore_sc1_erase1G0C1
private theorem fiveCore_sc1_erase1G0Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase1G0Caches ci) := by
  unfold fiveCore_sc1_erase1G0Caches; split
  · exact fiveCore_sc1_erase1G0C0_valid
  · exact fiveCore_sc1_erase1G0C1_valid
private def fiveCore_sc1_erase1G0Ops : List EraseOp := [.run 0 13 2053, .run 1 12 1373]
private def fiveCore_sc1_erase1G0Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase1G0Caches x
    (p2FMmio none) fiveCore_sc1_erase1G0Ops fiveCore_sc1_erase1Step1Snap
  if !fSnapCheckTree 0x60007f74 3427 fiveCore_sc1_erase1G0Regs fiveCore_sc1_erase1G0Lo
    fiveCore_sc1_erase1G0Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase1G0Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase1G0Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase1G0_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase1Step1Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 3426 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase1G0Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase1G0Run_isSome x
  unfold fiveCore_sc1_erase1G0Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase1G0Caches x
    (p2FMmio none) fiveCore_sc1_erase1G0Ops fiveCore_sc1_erase1Step1Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase1G0Caches_valid hEnv fiveCore_sc1_erase1G0Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60007f74 3427 fiveCore_sc1_erase1G0Regs fiveCore_sc1_erase1G0Lo
      fiveCore_sc1_erase1G0Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60007f74 3427 fiveCore_sc1_erase1G0Regs fiveCore_sc1_erase1G0Lo
        fiveCore_sc1_erase1G0Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60007f74 3427 fiveCore_sc1_erase1G0Regs fiveCore_sc1_erase1G0Lo
          fiveCore_sc1_erase1G0Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase1G1Regs : FChunks (Nat × Nat) :=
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
        (.leaf [(24, 0x60014e78), (25, 0x7), (26, 0x611ffbc0)])
        (.leaf [(27, 0x0), (28, 0xe), (29, 0x40000), (31, 0x611ff900)]))))
private def fiveCore_sc1_erase1G1Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase1G1Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8)])
          (.leaf [(3443, 0xe5c2c32f), (3445, 0xd2882301), (3447, 0x9dfb8802), (3634, 0xff)]))
        (.node
          (.leaf [(3635, 0x10), (3650, 0x60014128), (3651, 0x611ffc94)])
          (.leaf [(3652, 0x4b), (3653, 0x0), (3654, 0x600097be), (3657, 0x611ffc84)])))
      (.node
        (.node
          (.leaf [(3686, 0x0), (3687, 0x611ffbc0), (3688, 0x7)])
          (.leaf [(3689, 0x60014e78), (3690, 0x603db000), (3691, 0x3f), (3692, 0x2)]))
        (.node
          (.leaf [(3693, 0x611ffef5), (3694, 0x60014128), (3695, 0x611ffc94), (3696, 0x4b)])
          (.leaf [(3697, 0x0), (3698, 0x60005836), (3705, 0x1), (3754, 0x4ae2aa33)]))))
    (.node
      (.node
        (.node
          (.leaf [(3755, 0x9744d1a2), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1)])
          (.leaf [(3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2)]))
        (.node
          (.leaf [(3762, 0xcbd197a4), (3763, 0x83e44ad3), (3764, 0xad464e5a)])
          (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82)])))
      (.node
        (.node
          (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592)])
          (.leaf [(3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c)]))
        (.node
          (.leaf [(3776, 0xd18d94ca), (3805, 0xd), (3819, 0xb8), (3820, 0x0)])
          (.leaf [(3874, 0x0), (3875, 0xffffffff), (4046, 0x2), (4047, 0x611ffbc0)])))))
private def fiveCore_sc1_erase1G1Snap : FState :=
  mkFSnapTree 0x600081da 4707 fiveCore_sc1_erase1G1Regs fiveCore_sc1_erase1G1Lo
    fiveCore_sc1_erase1G1Hi

private def fiveCore_sc1_erase1G1Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunCoreUserBody x fiveCore_sc1_erase1G0Snap
  if !fSnapCheckTree 0x600081da 4707 fiveCore_sc1_erase1G1Regs fiveCore_sc1_erase1G1Lo
    fiveCore_sc1_erase1G1Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase1G1Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase1G1Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase1G1_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase1G0Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1280 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase1G1Snap st1 := by
  have hRun := fiveCore_sc1_erase1G1Run_isSome x
  unfold fiveCore_sc1_erase1G1Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunCoreUserBody x fiveCore_sc1_erase1G0Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨_, _, _, _, st1, _, _, _, _, _, hB1, _, _, _, _, _, _, _, _, _, _, _, hInv1, hNs1, hNb1,
      hM1⟩ :=
      fRunCoreUserBody_sound env hNd hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x600081da 4707 fiveCore_sc1_erase1G1Regs fiveCore_sc1_erase1G1Lo
      fiveCore_sc1_erase1G1Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x600081da 4707 fiveCore_sc1_erase1G1Regs fiveCore_sc1_erase1G1Lo
        fiveCore_sc1_erase1G1Hi s1 = false := by
        cases hc : fSnapCheckTree 0x600081da 4707 fiveCore_sc1_erase1G1Regs fiveCore_sc1_erase1G1Lo
          fiveCore_sc1_erase1G1Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase1G2Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009be0), (2, 0x611ff91c), (5, 0xe0002000)])
        (.leaf [(6, 0x60013df4), (7, 0xc), (8, 0x603dc000), (9, 0xa24ae2)]))
      (.node
        (.leaf [(10, 0x603e20a0), (11, 0x0), (12, 0x3)])
        (.leaf [(13, 0x20a0), (14, 0x3), (15, 0x0), (16, 0x0)])))
    (.node
      (.node
        (.leaf [(17, 0x60014644), (18, 0x3), (19, 0x0)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40)])
        (.leaf [(27, 0x611ff954), (28, 0xe), (29, 0x40000), (31, 0x611ff900)]))))
private def fiveCore_sc1_erase1G2Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase1G2Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8)])
          (.leaf [(3443, 0xe5c2c32f), (3445, 0xd2882301), (3447, 0x9dfb8802), (3634, 0xff)]))
        (.node
          (.leaf [(3635, 0x10), (3657, 0x611ffc84), (3660, 0x4)])
          (.leaf [(3661, 0x603e0000), (3662, 0x10000), (3663, 0x603dc000), (3664, 0x2000)])))
      (.node
        (.node
          (.leaf [(3665, 0x60015a80), (3666, 0x0), (3686, 0x0)])
          (.leaf [(3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000)]))
        (.node
          (.leaf [(3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5), (3694, 0x60014128)])
          (.leaf [(3695, 0x611ffc94), (3696, 0x4b), (3697, 0x0), (3698, 0x60005836)]))))
    (.node
      (.node
        (.node
          (.leaf [(3705, 0x1), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1)])
          (.leaf [(3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2)]))
        (.node
          (.leaf [(3762, 0xcbd197a4), (3763, 0x83e44ad3), (3764, 0xad464e5a)])
          (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82)])))
      (.node
        (.node
          (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592)])
          (.leaf [(3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c)]))
        (.node
          (.leaf [(3776, 0xd18d94ca), (3805, 0xf), (3819, 0xd1a24ae2), (3820, 0x9744)])
          (.leaf [(3874, 0x0), (3875, 0xffffffff), (4046, 0x2), (4047, 0x611ffbc0)])))))
private def fiveCore_sc1_erase1G2Snap : FState :=
  mkFSnapTree 0x60009c3c 6495 fiveCore_sc1_erase1G2Regs fiveCore_sc1_erase1G2Lo
    fiveCore_sc1_erase1G2Hi

private def fiveCore_sc1_erase1G2C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x600076fa, 14), (0x6000772c, 16), (0x6000775c, 3)])
        (.leaf [(0x600077e6, 3), (0x600077fa, 10), (0x6000788c, 14)]))
      (.node
        (.leaf [(0x600078de, 11), (0x60008182, 16), (0x600081ae, 16)])
        (.leaf [(0x600081da, 10), (0x600097be, 8), (0x600097f6, 6)])))
    (.node
      (.node
        (.leaf [(0x60009858, 9), (0x60009892, 10), (0x600098ce, 11)])
        (.leaf [(0x60009912, 15), (0x6000997a, 9), (0x600099b4, 9)]))
      (.node
        (.leaf [(0x60009a1a, 9), (0x60009a54, 16), (0x60009ad2, 15)])
        (.leaf [(0x60013dfc, 6), (0x60013e20, 14), (0x60013e5a, 1)])))) (.leaf none)
private theorem fiveCore_sc1_erase1G2C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G2C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G2C1 : FCache :=
  fCachePopTree p2AvoidAll (.leaf [(0x600078a6, 3), (0x600078de, 11), (0x60009bd2, 7)]) (.leaf none)
private theorem fiveCore_sc1_erase1G2C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G2C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G2Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase1G2C0 else fiveCore_sc1_erase1G2C1
private theorem fiveCore_sc1_erase1G2Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase1G2Caches ci) := by
  unfold fiveCore_sc1_erase1G2Caches; split
  · exact fiveCore_sc1_erase1G2C0_valid
  · exact fiveCore_sc1_erase1G2C1_valid
private def fiveCore_sc1_erase1G2Ops : List EraseOp :=
  [.run 0 12 1445, .loop 0x60009b16 188 0x603e2080 32 3, .run 1 6 21, .loop 0x60009be4 88 0x603e2080
  32 3]
private def fiveCore_sc1_erase1G2Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase1G2Caches x
    (p2FMmio none) fiveCore_sc1_erase1G2Ops fiveCore_sc1_erase1G1Snap
  if !fSnapCheckTree 0x60009c3c 6495 fiveCore_sc1_erase1G2Regs fiveCore_sc1_erase1G2Lo
    fiveCore_sc1_erase1G2Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase1G2Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase1G2Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase1G2_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase1G1Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1788 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase1G2Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase1G2Run_isSome x
  unfold fiveCore_sc1_erase1G2Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase1G2Caches x
    (p2FMmio none) fiveCore_sc1_erase1G2Ops fiveCore_sc1_erase1G1Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase1G2Caches_valid hEnv fiveCore_sc1_erase1G2Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009c3c 6495 fiveCore_sc1_erase1G2Regs fiveCore_sc1_erase1G2Lo
      fiveCore_sc1_erase1G2Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009c3c 6495 fiveCore_sc1_erase1G2Regs fiveCore_sc1_erase1G2Lo
        fiveCore_sc1_erase1G2Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009c3c 6495 fiveCore_sc1_erase1G2Regs fiveCore_sc1_erase1G2Lo
          fiveCore_sc1_erase1G2Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase1G3Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009ae0), (2, 0x611ff91c), (5, 0xe0002000)])
        (.leaf [(6, 0x60015bd1), (7, 0xc), (8, 0x603dc000), (9, 0x44d1a2)]))
      (.node
        (.leaf [(10, 0x603e2060), (11, 0x0), (12, 0x3)])
        (.leaf [(13, 0x603e2041), (14, 0x3), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x1), (18, 0x3), (19, 0xc)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40)])
        (.leaf [(27, 0x611ff954), (28, 0xe), (29, 0x2), (31, 0x9)]))))
private def fiveCore_sc1_erase1G3Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase1G3Hi : FChunks (Nat × Nat) :=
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
          (.leaf [(3665, 0x60015a8c), (3666, 0x0), (3686, 0x0)])
          (.leaf [(3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000)]))
        (.node
          (.leaf [(3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5), (3694, 0x60014128)])
          (.leaf [(3695, 0x611ffc94), (3696, 0x4b), (3697, 0x0), (3698, 0x60005836)]))))
    (.node
      (.node
        (.node
          (.leaf [(3705, 0x1), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1)])
          (.leaf [(3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2)]))
        (.node
          (.leaf [(3762, 0xcbd197a4), (3763, 0x83e44ad3), (3764, 0xad464e5a)])
          (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82)])))
      (.node
        (.node
          (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592)])
          (.leaf [(3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c)]))
        (.node
          (.leaf [(3776, 0xd18d94ca), (3805, 0xf), (3819, 0x9744d1a2), (3820, 0x0)])
          (.leaf [(3874, 0x0), (3875, 0xffffffff), (4046, 0x2), (4047, 0x611ffbc0)])))))
private def fiveCore_sc1_erase1G3Snap : FState :=
  mkFSnapTree 0x60009bd2 8242 fiveCore_sc1_erase1G3Regs fiveCore_sc1_erase1G3Lo
    fiveCore_sc1_erase1G3Hi

private def fiveCore_sc1_erase1G3C0 : FCache :=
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
private theorem fiveCore_sc1_erase1G3C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G3C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G3C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x600076fa, 14), (0x6000772c, 16), (0x6000775c, 3)])
      (.leaf [(0x600077e6, 3), (0x600077fa, 10), (0x600078a6, 3)]))
    (.node
      (.leaf [(0x600078de, 11), (0x6000998c, 3), (0x600099b4, 9)])
      (.leaf [(0x60009a1a, 9), (0x60009a54, 16), (0x60009ad2, 15)]))) (.leaf none)
private theorem fiveCore_sc1_erase1G3C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G3C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G3Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase1G3C0 else fiveCore_sc1_erase1G3C1
private theorem fiveCore_sc1_erase1G3Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase1G3Caches ci) := by
  unfold fiveCore_sc1_erase1G3Caches; split
  · exact fiveCore_sc1_erase1G3C0_valid
  · exact fiveCore_sc1_erase1G3C1_valid
private def fiveCore_sc1_erase1G3Ops : List EraseOp :=
  [.run 0 11 581, .run 1 11 1005, .loop 0x60009b16 188 0x603e2040 32 3]
private def fiveCore_sc1_erase1G3Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase1G3Caches x
    (p2FMmio none) fiveCore_sc1_erase1G3Ops fiveCore_sc1_erase1G2Snap
  if !fSnapCheckTree 0x60009bd2 8242 fiveCore_sc1_erase1G3Regs fiveCore_sc1_erase1G3Lo
    fiveCore_sc1_erase1G3Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase1G3Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase1G3Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase1G3_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase1G2Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1747 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase1G3Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase1G3Run_isSome x
  unfold fiveCore_sc1_erase1G3Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase1G3Caches x
    (p2FMmio none) fiveCore_sc1_erase1G3Ops fiveCore_sc1_erase1G2Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase1G3Caches_valid hEnv fiveCore_sc1_erase1G3Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009bd2 8242 fiveCore_sc1_erase1G3Regs fiveCore_sc1_erase1G3Lo
      fiveCore_sc1_erase1G3Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009bd2 8242 fiveCore_sc1_erase1G3Regs fiveCore_sc1_erase1G3Lo
        fiveCore_sc1_erase1G3Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009bd2 8242 fiveCore_sc1_erase1G3Regs fiveCore_sc1_erase1G3Lo
          fiveCore_sc1_erase1G3Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase1G4Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009c9e), (2, 0x611ff91c), (5, 0xe0002000)])
        (.leaf [(6, 0x60015bd1), (7, 0xc), (8, 0x9744d1), (9, 0x9744d1)]))
      (.node
        (.leaf [(10, 0x0), (11, 0xa2), (12, 0x18)])
        (.leaf [(13, 0x60007498), (14, 0x0), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x1), (18, 0x3), (19, 0x18)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40)])
        (.leaf [(27, 0x611ff954), (28, 0xe), (29, 0x2), (31, 0x9)]))))
private def fiveCore_sc1_erase1G4Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase1G4Hi : FChunks (Nat × Nat) :=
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
          (.leaf [(3665, 0x60015a98), (3686, 0x0), (3687, 0x611ffbc0)])
          (.leaf [(3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000), (3691, 0x3f)]))
        (.node
          (.leaf [(3692, 0x2), (3693, 0x611ffef5), (3694, 0x60014128)])
          (.leaf [(3695, 0x611ffc94), (3696, 0x4b), (3697, 0x0), (3698, 0x60005836)]))))
    (.node
      (.node
        (.node
          (.leaf [(3705, 0x1), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1)])
          (.leaf [(3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2)]))
        (.node
          (.leaf [(3762, 0xcbd197a4), (3763, 0x83e44ad3), (3764, 0xad464e5a)])
          (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82)])))
      (.node
        (.node
          (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592)])
          (.leaf [(3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c)]))
        (.node
          (.leaf [(3776, 0xd18d94ca), (3805, 0xf), (3819, 0x9744d1)])
          (.leaf [(3874, 0x0), (3875, 0xffffffff), (4046, 0x2), (4047, 0x611ffbc0)])))))
private def fiveCore_sc1_erase1G4Snap : FState :=
  mkFSnapTree 0x6000998c 9005 fiveCore_sc1_erase1G4Regs fiveCore_sc1_erase1G4Lo
    fiveCore_sc1_erase1G4Hi

private def fiveCore_sc1_erase1G4C0 : FCache :=
  fCachePopTree p2AvoidAll (.leaf [(0x600078a6, 3), (0x600078de, 11), (0x60009bd2, 7)]) (.leaf none)
private theorem fiveCore_sc1_erase1G4C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G4C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G4C1 : FCache :=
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
private theorem fiveCore_sc1_erase1G4C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G4C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G4Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase1G4C0 else fiveCore_sc1_erase1G4C1
private theorem fiveCore_sc1_erase1G4Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase1G4Caches ci) := by
  unfold fiveCore_sc1_erase1G4Caches; split
  · exact fiveCore_sc1_erase1G4C0_valid
  · exact fiveCore_sc1_erase1G4C1_valid
private def fiveCore_sc1_erase1G4Ops : List EraseOp :=
  [.run 0 6 21, .loop 0x60009be4 88 0x603e2040 32 3, .run 1 11 581]
private def fiveCore_sc1_erase1G4Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase1G4Caches x
    (p2FMmio none) fiveCore_sc1_erase1G4Ops fiveCore_sc1_erase1G3Snap
  if !fSnapCheckTree 0x6000998c 9005 fiveCore_sc1_erase1G4Regs fiveCore_sc1_erase1G4Lo
    fiveCore_sc1_erase1G4Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase1G4Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase1G4Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase1G4_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase1G3Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 763 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase1G4Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase1G4Run_isSome x
  unfold fiveCore_sc1_erase1G4Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase1G4Caches x
    (p2FMmio none) fiveCore_sc1_erase1G4Ops fiveCore_sc1_erase1G3Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase1G4Caches_valid hEnv fiveCore_sc1_erase1G4Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x6000998c 9005 fiveCore_sc1_erase1G4Regs fiveCore_sc1_erase1G4Lo
      fiveCore_sc1_erase1G4Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x6000998c 9005 fiveCore_sc1_erase1G4Regs fiveCore_sc1_erase1G4Lo
        fiveCore_sc1_erase1G4Hi s1 = false := by
        cases hc : fSnapCheckTree 0x6000998c 9005 fiveCore_sc1_erase1G4Regs fiveCore_sc1_erase1G4Lo
          fiveCore_sc1_erase1G4Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase1G5Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009be0), (2, 0x611ff91c), (5, 0xe0002000)])
        (.leaf [(6, 0x60015bd1), (7, 0xc), (8, 0x603dc000), (9, 0x9744)]))
      (.node
        (.leaf [(10, 0x603e2040), (11, 0x0), (12, 0x3)])
        (.leaf [(13, 0x2040), (14, 0x3), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x1), (18, 0x3), (19, 0x18)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40)])
        (.leaf [(27, 0x611ff954), (28, 0xe), (29, 0x2), (31, 0x9)]))))
private def fiveCore_sc1_erase1G5Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase1G5Hi : FChunks (Nat × Nat) :=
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
          (.leaf [(3665, 0x60015a98), (3666, 0x0), (3686, 0x0)])
          (.leaf [(3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000)]))
        (.node
          (.leaf [(3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5), (3694, 0x60014128)])
          (.leaf [(3695, 0x611ffc94), (3696, 0x4b), (3697, 0x0), (3698, 0x60005836)]))))
    (.node
      (.node
        (.node
          (.leaf [(3705, 0x1), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1)])
          (.leaf [(3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2)]))
        (.node
          (.leaf [(3762, 0xcbd197a4), (3763, 0x83e44ad3), (3764, 0xad464e5a)])
          (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82)])))
      (.node
        (.node
          (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592)])
          (.leaf [(3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c)]))
        (.node
          (.leaf [(3776, 0xd18d94ca), (3805, 0xf), (3819, 0x9744), (3820, 0x0)])
          (.leaf [(3874, 0x0), (3875, 0xffffffff), (4046, 0x2), (4047, 0x611ffbc0)])))))
private def fiveCore_sc1_erase1G5Snap : FState :=
  mkFSnapTree 0x60009c3c 10566 fiveCore_sc1_erase1G5Regs fiveCore_sc1_erase1G5Lo
    fiveCore_sc1_erase1G5Hi

private def fiveCore_sc1_erase1G5C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x600076fa, 14), (0x6000772c, 16), (0x6000775c, 3)])
      (.leaf [(0x600077e6, 3), (0x600077fa, 10), (0x600078a6, 3)]))
    (.node
      (.leaf [(0x600078de, 11), (0x6000998c, 3), (0x600099b4, 9)])
      (.leaf [(0x60009a1a, 9), (0x60009a54, 16), (0x60009ad2, 15)]))) (.leaf none)
private theorem fiveCore_sc1_erase1G5C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G5C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G5C1 : FCache :=
  fCachePopTree p2AvoidAll (.leaf [(0x600078a6, 3), (0x600078de, 11), (0x60009bd2, 7)]) (.leaf none)
private theorem fiveCore_sc1_erase1G5C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G5C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G5Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase1G5C0 else fiveCore_sc1_erase1G5C1
private theorem fiveCore_sc1_erase1G5Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase1G5Caches ci) := by
  unfold fiveCore_sc1_erase1G5Caches; split
  · exact fiveCore_sc1_erase1G5C0_valid
  · exact fiveCore_sc1_erase1G5C1_valid
private def fiveCore_sc1_erase1G5Ops : List EraseOp :=
  [.run 0 12 1218, .loop 0x60009b16 188 0x603e2020 32 3, .run 1 6 21, .loop 0x60009be4 88 0x603e2020
  32 3]
private def fiveCore_sc1_erase1G5Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase1G5Caches x
    (p2FMmio none) fiveCore_sc1_erase1G5Ops fiveCore_sc1_erase1G4Snap
  if !fSnapCheckTree 0x60009c3c 10566 fiveCore_sc1_erase1G5Regs fiveCore_sc1_erase1G5Lo
    fiveCore_sc1_erase1G5Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase1G5Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase1G5Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase1G5_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase1G4Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1561 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase1G5Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase1G5Run_isSome x
  unfold fiveCore_sc1_erase1G5Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase1G5Caches x
    (p2FMmio none) fiveCore_sc1_erase1G5Ops fiveCore_sc1_erase1G4Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase1G5Caches_valid hEnv fiveCore_sc1_erase1G5Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009c3c 10566 fiveCore_sc1_erase1G5Regs fiveCore_sc1_erase1G5Lo
      fiveCore_sc1_erase1G5Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009c3c 10566 fiveCore_sc1_erase1G5Regs fiveCore_sc1_erase1G5Lo
        fiveCore_sc1_erase1G5Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009c3c 10566 fiveCore_sc1_erase1G5Regs fiveCore_sc1_erase1G5Lo
          fiveCore_sc1_erase1G5Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase1G6Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009ae0), (2, 0x611ff91c), (5, 0xe0002000)])
        (.leaf [(6, 0x60015bd1), (7, 0xc), (8, 0x603dc000), (9, 0x0)]))
      (.node
        (.leaf [(10, 0x603e2020), (11, 0x0), (12, 0x3)])
        (.leaf [(13, 0x603e2001), (14, 0x3), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x1), (18, 0x3), (19, 0x24)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40)])
        (.leaf [(27, 0x611ff954), (28, 0xe), (29, 0x2), (31, 0x9)]))))
private def fiveCore_sc1_erase1G6Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase1G6Hi : FChunks (Nat × Nat) :=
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
          (.leaf [(3665, 0x60015aa4), (3666, 0x0), (3686, 0x0)])
          (.leaf [(3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000)]))
        (.node
          (.leaf [(3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5), (3694, 0x60014128)])
          (.leaf [(3695, 0x611ffc94), (3696, 0x4b), (3697, 0x0), (3698, 0x60005836)]))))
    (.node
      (.node
        (.node
          (.leaf [(3705, 0x1), (3756, 0x9b6f1c29), (3757, 0xaa24c2a1)])
          (.leaf [(3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2)]))
        (.node
          (.leaf [(3762, 0xcbd197a4), (3763, 0x83e44ad3), (3764, 0xad464e5a)])
          (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82)])))
      (.node
        (.node
          (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592)])
          (.leaf [(3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c)]))
        (.node
          (.leaf [(3776, 0xd18d94ca), (3805, 0xf), (3819, 0x0), (3820, 0x0)])
          (.leaf [(3874, 0x0), (3875, 0xffffffff), (4046, 0x2), (4047, 0x611ffbc0)])))))
private def fiveCore_sc1_erase1G6Snap : FState :=
  mkFSnapTree 0x60009bd2 12070 fiveCore_sc1_erase1G6Regs fiveCore_sc1_erase1G6Lo
    fiveCore_sc1_erase1G6Hi

private def fiveCore_sc1_erase1G6C0 : FCache :=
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
private theorem fiveCore_sc1_erase1G6C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G6C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G6C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x600076fa, 14), (0x6000772c, 16), (0x6000775c, 3)])
      (.leaf [(0x600077e6, 3), (0x600077fa, 10), (0x600078a6, 3)]))
    (.node
      (.leaf [(0x600078de, 11), (0x6000998c, 3), (0x600099b4, 9)])
      (.leaf [(0x60009a1a, 9), (0x60009a54, 16), (0x60009ad2, 15)]))) (.leaf none)
private theorem fiveCore_sc1_erase1G6C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G6C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G6Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase1G6C0 else fiveCore_sc1_erase1G6C1
private theorem fiveCore_sc1_erase1G6Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase1G6Caches ci) := by
  unfold fiveCore_sc1_erase1G6Caches; split
  · exact fiveCore_sc1_erase1G6C0_valid
  · exact fiveCore_sc1_erase1G6C1_valid
private def fiveCore_sc1_erase1G6Ops : List EraseOp :=
  [.run 0 11 581, .run 1 11 762, .loop 0x60009b16 188 0x603e2000 32 3]
private def fiveCore_sc1_erase1G6Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase1G6Caches x
    (p2FMmio none) fiveCore_sc1_erase1G6Ops fiveCore_sc1_erase1G5Snap
  if !fSnapCheckTree 0x60009bd2 12070 fiveCore_sc1_erase1G6Regs fiveCore_sc1_erase1G6Lo
    fiveCore_sc1_erase1G6Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase1G6Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase1G6Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase1G6_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase1G5Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1504 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase1G6Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase1G6Run_isSome x
  unfold fiveCore_sc1_erase1G6Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase1G6Caches x
    (p2FMmio none) fiveCore_sc1_erase1G6Ops fiveCore_sc1_erase1G5Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase1G6Caches_valid hEnv fiveCore_sc1_erase1G6Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009bd2 12070 fiveCore_sc1_erase1G6Regs fiveCore_sc1_erase1G6Lo
      fiveCore_sc1_erase1G6Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009bd2 12070 fiveCore_sc1_erase1G6Regs fiveCore_sc1_erase1G6Lo
        fiveCore_sc1_erase1G6Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009bd2 12070 fiveCore_sc1_erase1G6Regs fiveCore_sc1_erase1G6Lo
          fiveCore_sc1_erase1G6Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase1G7Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009c9e), (2, 0x611ff91c), (5, 0xe0002000)])
        (.leaf [(6, 0x60015bd1), (7, 0xc), (8, 0x0), (9, 0x0)]))
      (.node
        (.leaf [(10, 0x3c), (11, 0x11), (12, 0x18)])
        (.leaf [(13, 0x60007498), (14, 0x0), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x1), (18, 0x3), (19, 0x30)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40)])
        (.leaf [(27, 0x611ff954), (28, 0xe), (29, 0x2), (31, 0x9)]))))
private def fiveCore_sc1_erase1G7Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase1G7Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8)])
          (.leaf [(3443, 0xe5c2c32f), (3445, 0xd2882301), (3447, 0x9dfb8802)]))
        (.node
          (.leaf [(3634, 0x310000ff), (3635, 0x31000003), (3657, 0x611ffc84)])
          (.leaf [(3660, 0x4), (3661, 0x603e0000), (3662, 0x10000), (3663, 0x603dc000)])))
      (.node
        (.node
          (.leaf [(3664, 0x2000), (3665, 0x60015ab0), (3686, 0x0)])
          (.leaf [(3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000)]))
        (.node
          (.leaf [(3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5)])
          (.leaf [(3694, 0x60014128), (3695, 0x611ffc94), (3696, 0x4b), (3697, 0x0)]))))
    (.node
      (.node
        (.node
          (.leaf [(3698, 0x60005836), (3705, 0x1), (3756, 0x9b6f1c29)])
          (.leaf [(3757, 0xaa24c2a1), (3758, 0xdafdef1c), (3759, 0xdd19ef4a), (3760, 0x1af96af5)]))
        (.node
          (.leaf [(3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3)])
          (.leaf [(3764, 0xad464e5a), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7)])))
      (.node
        (.node
          (.leaf [(3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9)])
          (.leaf [(3771, 0x2c29592), (3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a)]))
        (.node
          (.leaf [(3775, 0xe141610c), (3776, 0xd18d94ca), (3805, 0x11)])
          (.leaf [(3874, 0x0), (3875, 0xffffffff), (4046, 0x2), (4047, 0x611ffbc0)])))))
private def fiveCore_sc1_erase1G7Snap : FState :=
  mkFSnapTree 0x6000993a 12833 fiveCore_sc1_erase1G7Regs fiveCore_sc1_erase1G7Lo
    fiveCore_sc1_erase1G7Hi

private def fiveCore_sc1_erase1G7C0 : FCache :=
  fCachePopTree p2AvoidAll (.leaf [(0x600078a6, 3), (0x600078de, 11), (0x60009bd2, 7)]) (.leaf none)
private theorem fiveCore_sc1_erase1G7C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G7C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G7C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007482, 9), (0x600098ea, 3), (0x60009912, 11)])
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
private theorem fiveCore_sc1_erase1G7C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G7C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G7Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase1G7C0 else fiveCore_sc1_erase1G7C1
private theorem fiveCore_sc1_erase1G7Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase1G7Caches ci) := by
  unfold fiveCore_sc1_erase1G7Caches; split
  · exact fiveCore_sc1_erase1G7C0_valid
  · exact fiveCore_sc1_erase1G7C1_valid
private def fiveCore_sc1_erase1G7Ops : List EraseOp :=
  [.run 0 6 21, .loop 0x60009be4 88 0x603e2000 32 3, .run 1 11 581]
private def fiveCore_sc1_erase1G7Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase1G7Caches x
    (p2FMmio none) fiveCore_sc1_erase1G7Ops fiveCore_sc1_erase1G6Snap
  if !fSnapCheckTree 0x6000993a 12833 fiveCore_sc1_erase1G7Regs fiveCore_sc1_erase1G7Lo
    fiveCore_sc1_erase1G7Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase1G7Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase1G7Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase1G7_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase1G6Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 763 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase1G7Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase1G7Run_isSome x
  unfold fiveCore_sc1_erase1G7Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase1G7Caches x
    (p2FMmio none) fiveCore_sc1_erase1G7Ops fiveCore_sc1_erase1G6Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase1G7Caches_valid hEnv fiveCore_sc1_erase1G7Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x6000993a 12833 fiveCore_sc1_erase1G7Regs fiveCore_sc1_erase1G7Lo
      fiveCore_sc1_erase1G7Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x6000993a 12833 fiveCore_sc1_erase1G7Regs fiveCore_sc1_erase1G7Lo
        fiveCore_sc1_erase1G7Hi s1 = false := by
        cases hc : fSnapCheckTree 0x6000993a 12833 fiveCore_sc1_erase1G7Regs fiveCore_sc1_erase1G7Lo
          fiveCore_sc1_erase1G7Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase1G8Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009be0), (2, 0x611ff91c), (5, 0xe0002000)])
        (.leaf [(6, 0x60015bd1), (7, 0xc), (8, 0x603dc000), (9, 0xa19b6f)]))
      (.node
        (.leaf [(10, 0x603e1000), (11, 0x0), (12, 0x3)])
        (.leaf [(13, 0x100), (14, 0x1000), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x1), (18, 0x3), (19, 0x30)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40)])
        (.leaf [(27, 0x611ff954), (28, 0xe), (29, 0x2), (31, 0x9)]))))
private def fiveCore_sc1_erase1G8Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase1G8Hi : FChunks (Nat × Nat) :=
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
          (.leaf [(3665, 0x60015ab0), (3666, 0x0), (3686, 0x0)])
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
          (.leaf [(3805, 0x11), (3819, 0xc2a19b6f), (3820, 0xaa24)])
          (.leaf [(3874, 0x0), (3875, 0xffffffff), (4046, 0x2), (4047, 0x611ffbc0)])))))
private def fiveCore_sc1_erase1G8Snap : FState :=
  mkFSnapTree 0x60009c3c 54224 fiveCore_sc1_erase1G8Regs fiveCore_sc1_erase1G8Lo
    fiveCore_sc1_erase1G8Hi

private def fiveCore_sc1_erase1G8C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x60006b28, 2), (0x600076fa, 16), (0x6000771e, 2), (0x60007760, 16)])
      (.leaf [(0x60007794, 16), (0x600077c2, 16), (0x600077fa, 10), (0x600078a6, 16)]))
    (.node
      (.leaf [(0x600078d6, 3), (0x600078f6, 3), (0x6000993a, 4), (0x6000997a, 9)])
      (.leaf [(0x600099b4, 9), (0x60009a1a, 9), (0x60009a54, 16), (0x60009ad2, 15)]))) (.leaf none)
private theorem fiveCore_sc1_erase1G8C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G8C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G8C1 : FCache :=
  fCachePopTree p2AvoidAll (.leaf [(0x600078a6, 16), (0x600078d6, 3), (0x600078f6, 3),
    (0x60009bd2, 7)]) (.leaf none)
private theorem fiveCore_sc1_erase1G8C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G8C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G8Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase1G8C0 else fiveCore_sc1_erase1G8C1
private theorem fiveCore_sc1_erase1G8Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase1G8Caches ci) := by
  unfold fiveCore_sc1_erase1G8Caches; split
  · exact fiveCore_sc1_erase1G8C0_valid
  · exact fiveCore_sc1_erase1G8C1_valid
private def fiveCore_sc1_erase1G8Ops : List EraseOp :=
  [.run 0 13 2960, .loop 0x60009b16 188 0x603e0100 3840 3, .run 1 6 29, .loop 0x60009be4 88
  0x603e0100 3840 3]
private def fiveCore_sc1_erase1G8Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase1G8Caches x
    (p2FMmio none) fiveCore_sc1_erase1G8Ops fiveCore_sc1_erase1G7Snap
  if !fSnapCheckTree 0x60009c3c 54224 fiveCore_sc1_erase1G8Regs fiveCore_sc1_erase1G8Lo
    fiveCore_sc1_erase1G8Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase1G8Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase1G8Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase1G8_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase1G7Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 41391 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase1G8Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase1G8Run_isSome x
  unfold fiveCore_sc1_erase1G8Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase1G8Caches x
    (p2FMmio none) fiveCore_sc1_erase1G8Ops fiveCore_sc1_erase1G7Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase1G8Caches_valid hEnv fiveCore_sc1_erase1G8Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009c3c 54224 fiveCore_sc1_erase1G8Regs fiveCore_sc1_erase1G8Lo
      fiveCore_sc1_erase1G8Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009c3c 54224 fiveCore_sc1_erase1G8Regs fiveCore_sc1_erase1G8Lo
        fiveCore_sc1_erase1G8Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009c3c 54224 fiveCore_sc1_erase1G8Regs fiveCore_sc1_erase1G8Lo
          fiveCore_sc1_erase1G8Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase1G9Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x600077b4), (2, 0x611ff8fc), (5, 0xe0002000)])
        (.leaf [(6, 0x60015bd1), (7, 0xc), (8, 0x0), (9, 0x7f8)]))
      (.node
        (.leaf [(10, 0x603ddfe0), (11, 0x0), (12, 0x0)])
        (.leaf [(13, 0x0), (14, 0x0), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x78), (18, 0x611ff97c), (19, 0x2000)])
        (.leaf [(20, 0x603dc000), (21, 0x800), (22, 0xfffffffb), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40)])
        (.leaf [(27, 0x611ff954), (28, 0xe), (29, 0x2), (31, 0x7)]))))
private def fiveCore_sc1_erase1G9Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase1G9Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8), (3443, 0xe5c2c32f)])
          (.leaf [(3445, 0xd2882301), (3447, 0x9dfb8802), (3634, 0x310000ff), (3635, 0x30323103)]))
        (.node
          (.leaf [(3647, 0x0), (3648, 0x611ff97c), (3649, 0x611ffa74), (3650, 0x3c)])
          (.leaf [(3651, 0x3), (3652, 0x24c2a1), (3653, 0x603dc000), (3654, 0x60009a70)])))
      (.node
        (.node
          (.leaf [(3657, 0x611ffc84), (3660, 0x4), (3661, 0x603e0000), (3662, 0x10000)])
          (.leaf [(3663, 0x603dc000), (3664, 0x2000), (3665, 0x60015abc), (3666, 0x0)]))
        (.node
          (.leaf [(3686, 0x0), (3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78)])
          (.leaf [(3690, 0x603db000), (3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5)]))))
    (.node
      (.node
        (.node
          (.leaf [(3694, 0x60014128), (3695, 0x611ffc94), (3696, 0x4b), (3697, 0x0)])
          (.leaf [(3698, 0x60005836), (3705, 0x1), (3758, 0xdafdef1c), (3759, 0xdd19ef4a)]))
        (.node
          (.leaf [(3760, 0x1af96af5), (3761, 0xf8e82ae2), (3762, 0xcbd197a4), (3763, 0x83e44ad3)])
          (.leaf [(3764, 0xad464e5a), (3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7)])))
      (.node
        (.node
          (.leaf [(3768, 0xf7eeaf82), (3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592)])
          (.leaf [(3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c)]))
        (.node
          (.leaf [(3776, 0xd18d94ca), (3805, 0x11), (3819, 0xaa24c2a1), (3820, 0x0)])
          (.leaf [(3874, 0x0), (3875, 0xffffffff), (4046, 0x2), (4047, 0x611ffbc0)])))))
private def fiveCore_sc1_erase1G9Snap : FState :=
  mkFSnapTree 0x600077c6 58305 fiveCore_sc1_erase1G9Regs fiveCore_sc1_erase1G9Lo
    fiveCore_sc1_erase1G9Hi

private def fiveCore_sc1_erase1G9C0 : FCache :=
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
private theorem fiveCore_sc1_erase1G9C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G9C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G9C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x60006b28, 2), (0x600076fa, 16)])
      (.leaf [(0x6000771e, 2), (0x60007764, 16), (0x60007798, 16)]))
    (.node
      (.leaf [(0x600077ca, 10), (0x6000997e, 8)])
      (.leaf [(0x600099b4, 9), (0x60009a1a, 9), (0x60009a54, 11)]))) (.leaf none)
private theorem fiveCore_sc1_erase1G9C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G9C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G9Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase1G9C0 else fiveCore_sc1_erase1G9C1
private theorem fiveCore_sc1_erase1G9Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase1G9Caches ci) := by
  unfold fiveCore_sc1_erase1G9Caches; split
  · exact fiveCore_sc1_erase1G9C0_valid
  · exact fiveCore_sc1_erase1G9C1_valid
private def fiveCore_sc1_erase1G9Ops : List EraseOp := [.run 0 11 581, .run 1 13 3500]
private def fiveCore_sc1_erase1G9Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase1G9Caches x
    (p2FMmio none) fiveCore_sc1_erase1G9Ops fiveCore_sc1_erase1G8Snap
  if !fSnapCheckTree 0x600077c6 58305 fiveCore_sc1_erase1G9Regs fiveCore_sc1_erase1G9Lo
    fiveCore_sc1_erase1G9Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase1G9Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase1G9Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase1G9_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase1G8Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 4081 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase1G9Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase1G9Run_isSome x
  unfold fiveCore_sc1_erase1G9Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase1G9Caches x
    (p2FMmio none) fiveCore_sc1_erase1G9Ops fiveCore_sc1_erase1G8Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase1G9Caches_valid hEnv fiveCore_sc1_erase1G9Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x600077c6 58305 fiveCore_sc1_erase1G9Regs fiveCore_sc1_erase1G9Lo
      fiveCore_sc1_erase1G9Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x600077c6 58305 fiveCore_sc1_erase1G9Regs fiveCore_sc1_erase1G9Lo
        fiveCore_sc1_erase1G9Hi s1 = false := by
        cases hc : fSnapCheckTree 0x600077c6 58305 fiveCore_sc1_erase1G9Regs fiveCore_sc1_erase1G9Lo
          fiveCore_sc1_erase1G9Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase1G10Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009be0), (2, 0x611ff91c), (5, 0xe0002000)])
        (.leaf [(6, 0x60015bd1), (7, 0xc), (8, 0x603dc000), (9, 0x24c2a1)]))
      (.node
        (.leaf [(10, 0x603f0000), (11, 0x0), (12, 0x3)])
        (.leaf [(13, 0xf000), (14, 0x10000), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x78), (18, 0x3), (19, 0x3c)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40)])
        (.leaf [(27, 0x611ff954), (28, 0xe), (29, 0x2), (31, 0x7)]))))
private def fiveCore_sc1_erase1G10Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase1G10Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8)])
          (.leaf [(3443, 0xe5c2c32f), (3445, 0xd2882301), (3447, 0x9dfb8802), (3634, 0x310000ff)]))
        (.node
          (.leaf [(3635, 0x30323103), (3657, 0x611ffc84), (3660, 0x4)])
          (.leaf [(3661, 0x603e0000), (3662, 0x10000), (3663, 0x603dc000), (3664, 0x2000)])))
      (.node
        (.node
          (.leaf [(3665, 0x60015abc), (3666, 0x0), (3686, 0x0)])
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
          (.leaf [(3805, 0x11), (3819, 0xaa24c2a1), (3820, 0x0)])
          (.leaf [(3874, 0x0), (3875, 0xffffffff), (4046, 0x2), (4047, 0x611ffbc0)])))))
private def fiveCore_sc1_erase1G10Snap : FState :=
  mkFSnapTree 0x60009c3c 99518 fiveCore_sc1_erase1G10Regs fiveCore_sc1_erase1G10Lo
    fiveCore_sc1_erase1G10Hi

private def fiveCore_sc1_erase1G10C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x60006b28, 2), (0x60007760, 2)])
      (.leaf [(0x600077a6, 16), (0x600077da, 8), (0x600077fa, 10)]))
    (.node
      (.leaf [(0x600078a6, 16), (0x600078d6, 3)])
      (.leaf [(0x600078f6, 3), (0x60009a70, 5), (0x60009ad2, 15)]))) (.leaf none)
private theorem fiveCore_sc1_erase1G10C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G10C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G10C1 : FCache :=
  fCachePopTree p2AvoidAll (.leaf [(0x600078a6, 16), (0x600078d6, 3), (0x600078f6, 3),
    (0x60009bd2, 7)]) (.leaf none)
private theorem fiveCore_sc1_erase1G10C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G10C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G10Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase1G10C0 else fiveCore_sc1_erase1G10C1
private theorem fiveCore_sc1_erase1G10Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase1G10Caches ci) := by
  unfold fiveCore_sc1_erase1G10Caches; split
  · exact fiveCore_sc1_erase1G10C0_valid
  · exact fiveCore_sc1_erase1G10C1_valid
private def fiveCore_sc1_erase1G10Ops : List EraseOp :=
  [.run 0 9 222, .loop 0x60009b16 188 0x603ef000 4096 3, .run 1 6 29, .loop 0x60009be4 88 0x603ef000
  4096 3]
private def fiveCore_sc1_erase1G10Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase1G10Caches x
    (p2FMmio none) fiveCore_sc1_erase1G10Ops fiveCore_sc1_erase1G9Snap
  if !fSnapCheckTree 0x60009c3c 99518 fiveCore_sc1_erase1G10Regs fiveCore_sc1_erase1G10Lo
    fiveCore_sc1_erase1G10Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase1G10Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase1G10Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase1G10_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase1G9Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 41213 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase1G10Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase1G10Run_isSome x
  unfold fiveCore_sc1_erase1G10Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase1G10Caches x
    (p2FMmio none) fiveCore_sc1_erase1G10Ops fiveCore_sc1_erase1G9Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase1G10Caches_valid hEnv fiveCore_sc1_erase1G10Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009c3c 99518 fiveCore_sc1_erase1G10Regs
      fiveCore_sc1_erase1G10Lo fiveCore_sc1_erase1G10Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009c3c 99518 fiveCore_sc1_erase1G10Regs fiveCore_sc1_erase1G10Lo
        fiveCore_sc1_erase1G10Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009c3c 99518 fiveCore_sc1_erase1G10Regs
          fiveCore_sc1_erase1G10Lo fiveCore_sc1_erase1G10Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase1G11Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009ae0), (2, 0x611ff91c), (5, 0x64)])
        (.leaf [(6, 0x60015bd1), (7, 0xd1b71759), (8, 0x603dc000), (9, 0xaa24)]))
      (.node
        (.leaf [(10, 0x603e2080), (11, 0x0), (12, 0x3)])
        (.leaf [(13, 0x603e2061), (14, 0x3), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x80), (18, 0x3), (19, 0x48)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954)])
        (.leaf [(28, 0x2710), (29, 0x2), (30, 0x98967f), (31, 0x7)]))))
private def fiveCore_sc1_erase1G11Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase1G11Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8)])
          (.leaf [(3443, 0xe5c2c32f), (3445, 0xd2882301), (3447, 0x9dfb8802), (3634, 0x310000ff)]))
        (.node
          (.leaf [(3635, 0x38323103), (3657, 0x611ffc84), (3660, 0x4)])
          (.leaf [(3661, 0x603e0000), (3662, 0x10000), (3663, 0x603dc000), (3664, 0x2000)])))
      (.node
        (.node
          (.leaf [(3665, 0x60015ac8), (3666, 0x0), (3686, 0x0)])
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
          (.leaf [(3805, 0x11), (3819, 0xaa24), (3820, 0x0)])
          (.leaf [(3874, 0x0), (3875, 0xffffffff), (4046, 0x2), (4047, 0x611ffbc0)])))))
private def fiveCore_sc1_erase1G11Snap : FState :=
  mkFSnapTree 0x60009bd2 101465 fiveCore_sc1_erase1G11Regs fiveCore_sc1_erase1G11Lo
    fiveCore_sc1_erase1G11Hi

private def fiveCore_sc1_erase1G11C0 : FCache :=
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
private theorem fiveCore_sc1_erase1G11C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G11C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G11C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007498, 2), (0x600076fa, 14), (0x6000772c, 16)])
        (.leaf [(0x6000775c, 3), (0x600077e6, 3), (0x600077fa, 10), (0x600078a6, 3)]))
      (.node
        (.leaf [(0x600078de, 11), (0x600098ea, 3), (0x60009912, 5), (0x6000997a, 9)])
        (.leaf [(0x600099b4, 9), (0x60009a1a, 9), (0x60009a54, 16), (0x60009ad2, 15)])))
    (.node
      (.node
        (.leaf [(0x60009c9e, 1), (0x60009cc0, 2), (0x6000c510, 6)])
        (.leaf [(0x6000c52c, 16), (0x6000c556, 16), (0x6000c576, 16), (0x6000c598, 7)]))
      (.node
        (.leaf [(0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3), (0x6000c7a0, 13)])
        (.leaf [(0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000db38, 16),
          (0x6000db64, 2)])))) (.leaf none)
private theorem fiveCore_sc1_erase1G11C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G11C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G11Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase1G11C0 else fiveCore_sc1_erase1G11C1
private theorem fiveCore_sc1_erase1G11Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase1G11Caches ci) := by
  unfold fiveCore_sc1_erase1G11Caches; split
  · exact fiveCore_sc1_erase1G11C0_valid
  · exact fiveCore_sc1_erase1G11C1_valid
private def fiveCore_sc1_erase1G11Ops : List EraseOp :=
  [.run 0 10 464, .run 1 12 1322, .loop 0x60009b16 188 0x603e2060 32 3]
private def fiveCore_sc1_erase1G11Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase1G11Caches x
    (p2FMmio none) fiveCore_sc1_erase1G11Ops fiveCore_sc1_erase1G10Snap
  if !fSnapCheckTree 0x60009bd2 101465 fiveCore_sc1_erase1G11Regs fiveCore_sc1_erase1G11Lo
    fiveCore_sc1_erase1G11Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase1G11Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase1G11Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase1G11_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase1G10Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1947 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase1G11Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase1G11Run_isSome x
  unfold fiveCore_sc1_erase1G11Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase1G11Caches x
    (p2FMmio none) fiveCore_sc1_erase1G11Ops fiveCore_sc1_erase1G10Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase1G11Caches_valid hEnv fiveCore_sc1_erase1G11Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009bd2 101465 fiveCore_sc1_erase1G11Regs
      fiveCore_sc1_erase1G11Lo fiveCore_sc1_erase1G11Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009bd2 101465 fiveCore_sc1_erase1G11Regs fiveCore_sc1_erase1G11Lo
        fiveCore_sc1_erase1G11Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009bd2 101465 fiveCore_sc1_erase1G11Regs
          fiveCore_sc1_erase1G11Lo fiveCore_sc1_erase1G11Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase1G12Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009c9e), (2, 0x611ff91c), (5, 0x64)])
        (.leaf [(6, 0x60015bd1), (7, 0xd1b71759), (8, 0xaa), (9, 0xaa)]))
      (.node
        (.leaf [(10, 0x0), (11, 0x24), (12, 0x18)])
        (.leaf [(13, 0x60007498), (14, 0x0), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x1), (18, 0x3), (19, 0x54)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954)])
        (.leaf [(28, 0x2710), (29, 0x2), (30, 0x98967f), (31, 0x9)]))))
private def fiveCore_sc1_erase1G12Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase1G12Hi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3439, 0x0), (3440, 0x0), (3441, 0x985f7aa8)])
          (.leaf [(3443, 0xe5c2c32f), (3445, 0xd2882301), (3447, 0x9dfb8802)]))
        (.node
          (.leaf [(3634, 0x310000ff), (3635, 0x31000003), (3657, 0x611ffc84)])
          (.leaf [(3660, 0x4), (3661, 0x603e0000), (3662, 0x10000), (3663, 0x603dc000)])))
      (.node
        (.node
          (.leaf [(3664, 0x2000), (3665, 0x60015ad4), (3686, 0x0)])
          (.leaf [(3687, 0x611ffbc0), (3688, 0x7), (3689, 0x60014e78), (3690, 0x603db000)]))
        (.node
          (.leaf [(3691, 0x3f), (3692, 0x2), (3693, 0x611ffef5)])
          (.leaf [(3694, 0x60014128), (3695, 0x611ffc94), (3696, 0x4b), (3697, 0x0)]))))
    (.node
      (.node
        (.node
          (.leaf [(3698, 0x60005836), (3705, 0x1), (3758, 0xdafdef1c)])
          (.leaf [(3759, 0xdd19ef4a), (3760, 0x1af96af5), (3761, 0xf8e82ae2)]))
        (.node
          (.leaf [(3762, 0xcbd197a4), (3763, 0x83e44ad3), (3764, 0xad464e5a)])
          (.leaf [(3765, 0xc73b619a), (3766, 0xa9e956cf), (3767, 0x1a65baf7), (3768, 0xf7eeaf82)])))
      (.node
        (.node
          (.leaf [(3769, 0x20f52ebe), (3770, 0xa40ff8a9), (3771, 0x2c29592)])
          (.leaf [(3772, 0x4761dffb), (3773, 0x2445c3e1), (3774, 0xdb97110a), (3775, 0xe141610c)]))
        (.node
          (.leaf [(3776, 0xd18d94ca), (3805, 0x11), (3819, 0xaa)])
          (.leaf [(3874, 0x0), (3875, 0xffffffff), (4046, 0x2), (4047, 0x611ffbc0)])))))
private def fiveCore_sc1_erase1G12Snap : FState :=
  mkFSnapTree 0x6000998c 102228 fiveCore_sc1_erase1G12Regs fiveCore_sc1_erase1G12Lo
    fiveCore_sc1_erase1G12Hi

private def fiveCore_sc1_erase1G12C0 : FCache :=
  fCachePopTree p2AvoidAll (.leaf [(0x600078a6, 3), (0x600078de, 11), (0x60009bd2, 7)]) (.leaf none)
private theorem fiveCore_sc1_erase1G12C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G12C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G12C1 : FCache :=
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
private theorem fiveCore_sc1_erase1G12C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G12C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G12Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase1G12C0 else fiveCore_sc1_erase1G12C1
private theorem fiveCore_sc1_erase1G12Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase1G12Caches ci) := by
  unfold fiveCore_sc1_erase1G12Caches; split
  · exact fiveCore_sc1_erase1G12C0_valid
  · exact fiveCore_sc1_erase1G12C1_valid
private def fiveCore_sc1_erase1G12Ops : List EraseOp :=
  [.run 0 6 21, .loop 0x60009be4 88 0x603e2060 32 3, .run 1 11 581]
private def fiveCore_sc1_erase1G12Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase1G12Caches x
    (p2FMmio none) fiveCore_sc1_erase1G12Ops fiveCore_sc1_erase1G11Snap
  if !fSnapCheckTree 0x6000998c 102228 fiveCore_sc1_erase1G12Regs fiveCore_sc1_erase1G12Lo
    fiveCore_sc1_erase1G12Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase1G12Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase1G12Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase1G12_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase1G11Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 763 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase1G12Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase1G12Run_isSome x
  unfold fiveCore_sc1_erase1G12Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase1G12Caches x
    (p2FMmio none) fiveCore_sc1_erase1G12Ops fiveCore_sc1_erase1G11Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase1G12Caches_valid hEnv fiveCore_sc1_erase1G12Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x6000998c 102228 fiveCore_sc1_erase1G12Regs
      fiveCore_sc1_erase1G12Lo fiveCore_sc1_erase1G12Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x6000998c 102228 fiveCore_sc1_erase1G12Regs fiveCore_sc1_erase1G12Lo
        fiveCore_sc1_erase1G12Hi s1 = false := by
        cases hc : fSnapCheckTree 0x6000998c 102228 fiveCore_sc1_erase1G12Regs
          fiveCore_sc1_erase1G12Lo fiveCore_sc1_erase1G12Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

private def fiveCore_sc1_erase1G13Regs : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x60009ae0), (2, 0x611ff91c), (5, 0x64)])
        (.leaf [(6, 0x60015bd1), (7, 0xd1b71759), (8, 0x603dc000), (9, 0x0)]))
      (.node
        (.leaf [(10, 0x603e2000), (11, 0x0), (12, 0x3)])
        (.leaf [(13, 0x603e1001), (14, 0x3), (15, 0x60007498), (16, 0x611ff8e4)])))
    (.node
      (.node
        (.leaf [(17, 0x1), (18, 0x3), (19, 0x54)])
        (.leaf [(20, 0x611ffa74), (21, 0x611ff97c), (22, 0x0), (23, 0x611ff9ec)]))
      (.node
        (.leaf [(24, 0x60015a80), (25, 0x2), (26, 0x6000da40), (27, 0x611ff954)])
        (.leaf [(28, 0x2710), (29, 0x2), (30, 0x98967f), (31, 0x9)]))))
private def fiveCore_sc1_erase1G13Lo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
private def fiveCore_sc1_erase1G13Hi : FChunks (Nat × Nat) :=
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
private def fiveCore_sc1_erase1G13Snap : FState :=
  mkFSnapTree 0x60009bd2 126246 fiveCore_sc1_erase1G13Regs fiveCore_sc1_erase1G13Lo
    fiveCore_sc1_erase1G13Hi

private def fiveCore_sc1_erase1G13C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x60006b28, 2), (0x600076fa, 16)])
      (.leaf [(0x6000771e, 2), (0x60007760, 16), (0x60007794, 16)]))
    (.node
      (.leaf [(0x600077c2, 16), (0x600077fa, 10), (0x6000998c, 3)])
      (.leaf [(0x600099b4, 9), (0x60009a1a, 9), (0x60009a54, 15)]))) (.leaf none)
private theorem fiveCore_sc1_erase1G13C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G13C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G13C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.leaf [(0x600078a6, 16), (0x600078d6, 3)])
    (.leaf [(0x600078f6, 3), (0x60009a7a, 1), (0x60009ad2, 15)])) (.leaf none)
private theorem fiveCore_sc1_erase1G13C1_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G13C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G13Caches (ci : Nat) : FCache :=
  if ci == 0 then fiveCore_sc1_erase1G13C0 else fiveCore_sc1_erase1G13C1
private theorem fiveCore_sc1_erase1G13Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase1G13Caches ci) := by
  unfold fiveCore_sc1_erase1G13Caches; split
  · exact fiveCore_sc1_erase1G13C0_valid
  · exact fiveCore_sc1_erase1G13C1_valid
private def fiveCore_sc1_erase1G13Ops : List EraseOp :=
  [.run 0 13 3500, .run 1 7 37, .loop 0x60009b16 188 0x603e1000 4096 3]
private def fiveCore_sc1_erase1G13Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase1G13Caches x
    (p2FMmio none) fiveCore_sc1_erase1G13Ops fiveCore_sc1_erase1G12Snap
  if !fSnapCheckTree 0x60009bd2 126246 fiveCore_sc1_erase1G13Regs fiveCore_sc1_erase1G13Lo
    fiveCore_sc1_erase1G13Hi s1 then none
  some s1

private theorem fiveCore_sc1_erase1G13Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase1G13Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase1G13_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase1G12Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 24018 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 fiveCore_sc1_erase1G13Snap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase1G13Run_isSome x
  unfold fiveCore_sc1_erase1G13Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase1G13Caches x
    (p2FMmio none) fiveCore_sc1_erase1G13Ops fiveCore_sc1_erase1G12Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase1G13Caches_valid hEnv fiveCore_sc1_erase1G13Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009bd2 126246 fiveCore_sc1_erase1G13Regs
      fiveCore_sc1_erase1G13Lo fiveCore_sc1_erase1G13Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009bd2 126246 fiveCore_sc1_erase1G13Regs fiveCore_sc1_erase1G13Lo
        fiveCore_sc1_erase1G13Hi s1 = false := by
        cases hc : fSnapCheckTree 0x60009bd2 126246 fiveCore_sc1_erase1G13Regs
          fiveCore_sc1_erase1G13Lo fiveCore_sc1_erase1G13Hi s1; rfl; exact absurd hc hC
      simp [hF] at hRun

@[expose] public def sc1Erase1EndRegs : FChunks (Nat × Nat) :=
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
@[expose] public def sc1Erase1EndLo : FChunks (Nat × Nat) :=
  (.node
    (.leaf [(2, 0x0), (3, 0x0), (5, 0x61006000), (6, 0x61006000)])
    (.leaf [(7, 0x61046000), (6144, 0x40000), (6145, 0x0), (6148, 0x806e4b9f)]))
@[expose] public def sc1Erase1EndHi : FChunks (Nat × Nat) :=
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
@[expose] public def sc1Erase1EndSnap : FState :=
  mkFSnapTree 0x60009c3c 146756 sc1Erase1EndRegs sc1Erase1EndLo sc1Erase1EndHi

private def fiveCore_sc1_erase1G14C0 : FCache :=
  fCachePopTree p2AvoidAll (.leaf [(0x600078a6, 16), (0x600078d6, 3), (0x600078f6, 3),
    (0x60009bd2, 7)]) (.leaf none)
private theorem fiveCore_sc1_erase1G14C0_valid : FCacheValid p2AvoidAll fiveCore_sc1_erase1G14C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)
private def fiveCore_sc1_erase1G14Caches (_ : Nat) : FCache := fiveCore_sc1_erase1G14C0
private theorem fiveCore_sc1_erase1G14Caches_valid (ci : Nat) : FCacheValid p2AvoidAll
  (fiveCore_sc1_erase1G14Caches ci) := fiveCore_sc1_erase1G14C0_valid
private def fiveCore_sc1_erase1G14Ops : List EraseOp :=
  [.run 0 6 29, .loop 0x60009be4 88 0x603e1000 4096 3]
private def fiveCore_sc1_erase1G14Run (x : BitVec 32) : Option FState := do
  let s1 ← fRunEraseSeq fiveCore_sc1_erase1G14Caches x
    (p2FMmio none) fiveCore_sc1_erase1G14Ops fiveCore_sc1_erase1G13Snap
  if !fSnapCheckTree 0x60009c3c 146756 sc1Erase1EndRegs sc1Erase1EndLo sc1Erase1EndHi s1 then none
  some s1

private theorem fiveCore_sc1_erase1G14Run_isSome
  (x : BitVec 32) : (fiveCore_sc1_erase1G14Run x).isSome = true := rfl

private theorem fiveCore_sc1_erase1G14_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
  {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 fiveCore_sc1_erase1G13Snap st0) :
    ∃ st1, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 20510 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches t0 sc1Erase1EndSnap st1 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hRun := fiveCore_sc1_erase1G14Run_isSome x
  unfold fiveCore_sc1_erase1G14Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRunEraseSeq fiveCore_sc1_erase1G14Caches x
    (p2FMmio none) fiveCore_sc1_erase1G14Ops fiveCore_sc1_erase1G13Snap with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRunEraseSeq_sound env hNd fiveCore_sc1_erase1G14Caches_valid hEnv fiveCore_sc1_erase1G14Ops
        hInv hM0 h1
    by_cases hC : fSnapCheckTree 0x60009c3c 146756 sc1Erase1EndRegs sc1Erase1EndLo sc1Erase1EndHi s1
      = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x60009c3c 146756 sc1Erase1EndRegs sc1Erase1EndLo sc1Erase1EndHi s1 =
        false := by
        cases hc : fSnapCheckTree 0x60009c3c 146756 sc1Erase1EndRegs sc1Erase1EndLo sc1Erase1EndHi
          s1; rfl; exact absurd hc hC
      simp [hF] at hRun

public section

@[expose] def sc1Erase1EndZeroSnap : FState :=
  mkFSnapTree 0x60009c3c 0 sc1Erase1EndRegs sc1Erase1EndLo sc1Erase1EndHi

/-- **Phase 2 `FiveCoreBoot0Sc1Erase1` (`tick 6046075 → 6192831`, `146756` steps, `<= std3`):**
Step 0 departs `0x6000_b5c4`; every step `1 ≤ j < 146756` satisfies `p2AvoidAll`! -/
theorem fiveCore_sc1_erase1_trace (env : MmioEnv 32) {x : BitVec 32} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches st0.tick sc1Erase1StartSnap st0) :
    ∃ st1, Boot0Steps env 146756 st0 st1 ∧
      (∀ j, 0 < j → j < 146756 → ∀ sj, Boot0Steps env j st0 sj → p2AvoidAll (pc32 sj) = true) ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches st1.tick sc1Erase1EndZeroSnap st1 := by
  obtain ⟨stA, hBA, hInvA, hNsA, hNbA, hMA⟩ := erFirst_sound env hNd hInv hM0
  obtain ⟨st0, hB0, hInv0, hNs0, hNb0, hM0⟩ := fiveCore_sc1_erase1G0_sound env hNd hInvA hMA
  obtain ⟨st1, hB1, hInv1, hNs1, hNb1, hM1⟩ := fiveCore_sc1_erase1G1_sound env hNd hInv0 hM0
  have hBA1 := boot0StepsAvoids_trans hB0 hB1
  have hNsA1 := nonSramEq_trans hNs0 hNs1
  have hNbA1 := boot0NoBioMmio_trans_steps hB0.1 hB1.1 hNb0 hNb1
  obtain ⟨st2, hB2, hInv2, hNs2, hNb2, hM2⟩ := fiveCore_sc1_erase1G2_sound env hNd hInv1 hM1
  have hBA2 := boot0StepsAvoids_trans hBA1 hB2
  have hNsA2 := nonSramEq_trans hNsA1 hNs2
  have hNbA2 := boot0NoBioMmio_trans_steps hBA1.1 hB2.1 hNbA1 hNb2
  obtain ⟨st3, hB3, hInv3, hNs3, hNb3, hM3⟩ := fiveCore_sc1_erase1G3_sound env hNd hInv2 hM2
  have hBA3 := boot0StepsAvoids_trans hBA2 hB3
  have hNsA3 := nonSramEq_trans hNsA2 hNs3
  have hNbA3 := boot0NoBioMmio_trans_steps hBA2.1 hB3.1 hNbA2 hNb3
  obtain ⟨st4, hB4, hInv4, hNs4, hNb4, hM4⟩ := fiveCore_sc1_erase1G4_sound env hNd hInv3 hM3
  have hBA4 := boot0StepsAvoids_trans hBA3 hB4
  have hNsA4 := nonSramEq_trans hNsA3 hNs4
  have hNbA4 := boot0NoBioMmio_trans_steps hBA3.1 hB4.1 hNbA3 hNb4
  obtain ⟨st5, hB5, hInv5, hNs5, hNb5, hM5⟩ := fiveCore_sc1_erase1G5_sound env hNd hInv4 hM4
  have hBA5 := boot0StepsAvoids_trans hBA4 hB5
  have hNsA5 := nonSramEq_trans hNsA4 hNs5
  have hNbA5 := boot0NoBioMmio_trans_steps hBA4.1 hB5.1 hNbA4 hNb5
  obtain ⟨st6, hB6, hInv6, hNs6, hNb6, hM6⟩ := fiveCore_sc1_erase1G6_sound env hNd hInv5 hM5
  have hBA6 := boot0StepsAvoids_trans hBA5 hB6
  have hNsA6 := nonSramEq_trans hNsA5 hNs6
  have hNbA6 := boot0NoBioMmio_trans_steps hBA5.1 hB6.1 hNbA5 hNb6
  obtain ⟨st7, hB7, hInv7, hNs7, hNb7, hM7⟩ := fiveCore_sc1_erase1G7_sound env hNd hInv6 hM6
  have hBA7 := boot0StepsAvoids_trans hBA6 hB7
  have hNsA7 := nonSramEq_trans hNsA6 hNs7
  have hNbA7 := boot0NoBioMmio_trans_steps hBA6.1 hB7.1 hNbA6 hNb7
  obtain ⟨st8, hB8, hInv8, hNs8, hNb8, hM8⟩ := fiveCore_sc1_erase1G8_sound env hNd hInv7 hM7
  have hBA8 := boot0StepsAvoids_trans hBA7 hB8
  have hNsA8 := nonSramEq_trans hNsA7 hNs8
  have hNbA8 := boot0NoBioMmio_trans_steps hBA7.1 hB8.1 hNbA7 hNb8
  obtain ⟨st9, hB9, hInv9, hNs9, hNb9, hM9⟩ := fiveCore_sc1_erase1G9_sound env hNd hInv8 hM8
  have hBA9 := boot0StepsAvoids_trans hBA8 hB9
  have hNsA9 := nonSramEq_trans hNsA8 hNs9
  have hNbA9 := boot0NoBioMmio_trans_steps hBA8.1 hB9.1 hNbA8 hNb9
  obtain ⟨st10, hB10, hInv10, hNs10, hNb10, hM10⟩ := fiveCore_sc1_erase1G10_sound env hNd hInv9 hM9
  have hBA10 := boot0StepsAvoids_trans hBA9 hB10
  have hNsA10 := nonSramEq_trans hNsA9 hNs10
  have hNbA10 := boot0NoBioMmio_trans_steps hBA9.1 hB10.1 hNbA9 hNb10
  obtain ⟨st11, hB11, hInv11, hNs11, hNb11, hM11⟩ :=
    fiveCore_sc1_erase1G11_sound env hNd hInv10 hM10
  have hBA11 := boot0StepsAvoids_trans hBA10 hB11
  have hNsA11 := nonSramEq_trans hNsA10 hNs11
  have hNbA11 := boot0NoBioMmio_trans_steps hBA10.1 hB11.1 hNbA10 hNb11
  obtain ⟨st12, hB12, hInv12, hNs12, hNb12, hM12⟩ :=
    fiveCore_sc1_erase1G12_sound env hNd hInv11 hM11
  have hBA12 := boot0StepsAvoids_trans hBA11 hB12
  have hNsA12 := nonSramEq_trans hNsA11 hNs12
  have hNbA12 := boot0NoBioMmio_trans_steps hBA11.1 hB12.1 hNbA11 hNb12
  obtain ⟨st13, hB13, hInv13, hNs13, hNb13, hM13⟩ :=
    fiveCore_sc1_erase1G13_sound env hNd hInv12 hM12
  have hBA13 := boot0StepsAvoids_trans hBA12 hB13
  have hNsA13 := nonSramEq_trans hNsA12 hNs13
  have hNbA13 := boot0NoBioMmio_trans_steps hBA12.1 hB13.1 hNbA12 hNb13
  obtain ⟨st14, hB14, hInv14, hNs14, hNb14, hM14⟩ :=
    fiveCore_sc1_erase1G14_sound env hNd hInv13 hM13
  have hBA14 := boot0StepsAvoids_trans hBA13 hB14
  have hNsA14 := nonSramEq_trans hNsA13 hNs14
  have hNbA14 := boot0NoBioMmio_trans_steps hBA13.1 hB14.1 hNbA13 hNb14
  have hMZero : FStateMatches st14.tick sc1Erase1EndZeroSnap st14 :=
    ⟨hM14.1, hM14.2.1, (Nat.add_zero _).symm, hM14.2.2.2.1, hM14.2.2.2.2.1, hM14.2.2.2.2.2⟩
  refine ⟨st14, boot0Steps_trans hBA hBA14.1, fun j hj1 hjLt sj hSj => ?_,
    hInv14, nonSramEq_trans hNsA hNsA14, boot0NoBioMmio_trans_steps hBA hBA14.1 hNbA hNbA14, hMZero⟩
  exact hBA14.2 (j - 1) (by omega) sj (boot0Steps_suffix_of_le hBA hSj (by omega))

end -- public section

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_sc1_erase1_trace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_sc1_erase1_trace

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
