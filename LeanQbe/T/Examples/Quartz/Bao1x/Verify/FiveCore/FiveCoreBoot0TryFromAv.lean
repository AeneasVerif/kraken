/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0ByteOps
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0VerifyCal
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Concrete `Signature::try_from` Avoidance on `vexStage1Sig` (`FiveCoreBoot0TryFromAv`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`, zero `maxRecDepth`/`maxHeartbeats`):
Executes all `3,326` real RV32IMAC instructions of `Signature::try_from` + discriminant branch
(`0x6001_1c42 → 0x6000_6c9a`) on `vexRBytes ++ vexSBytes` at `0x611f_f714`, preserving
`[0x611f_f420, 0x6120_0000)` and avoiding `isCryptoPcB` and `0x6000_6c9a` unconditionally!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

private def tfAvoidB (p : BitVec 32) : Bool :=
  isCryptoPcB p && (p != 0x6000_6c9a#32)

private def tfMmio (_dt _addr _w : Nat) : Nat := FUnk

private def tfSigWords : List Nat :=
  [0x368dead7, 0x6d226ef7, 0x27ba0d10, 0xec113a7d, 0x11715ee4, 0xf92c005d, 0xd75eaa6d, 0xba00ebaf,
    0xb9383abd, 0xbb32f13d, 0x75380a39, 0xab4f4f46, 0xfd0872e4, 0xa6c9b8aa, 0xd1831b7e, 0x0eb5deb2]

private def tfSigHi : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.leaf [(3525, 0x368dead7), (3526, 0x6d226ef7), (3527, 0x27ba0d10), (3528, 0xec113a7d)])
      (.leaf [(3529, 0x11715ee4), (3530, 0xf92c005d), (3531, 0xd75eaa6d), (3532, 0xba00ebaf)]))
    (.node
      (.leaf [(3533, 0xb9383abd), (3534, 0xbb32f13d), (3535, 0x75380a39), (3536, 0xab4f4f46)])
      (.leaf [(3537, 0xfd0872e4), (3538, 0xa6c9b8aa), (3539, 0xd1831b7e), (3540, 0x0eb5deb2)])))

private def tfInit : FState :=
  mkFSnapTree 0x6001_1c42 0
    (.leaf [(1, 0x6000_6c90), (2, 0x611f_f2ec), (8, 0x611f_f5c4),
            (9, 0x611f_f754), (10, 0x611f_f374), (11, 0x611f_f714)])
    (.leaf []) tfSigHi

private def tfRegs965 : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0xaf90d8e2), (2, 0x611ff0ac), (5, 0xb9f2df4b)])
        (.leaf [(6, 0x20000000), (7, 0x7d302bd), (8, 0x99e2b2f9), (9, 0xdea2b593)]))
      (.node
        (.leaf [(10, 0x4556e35), (11, 0xf9411d58), (12, 0x87870015)])
        (.leaf [(13, 0x1de73596), (14, 0x1), (15, 0xe5b6a3), (16, 0x173d3f43)])))
    (.node
      (.node
        (.leaf [(17, 0xf815a16), (18, 0x9e2de3c), (19, 0x0)])
        (.leaf [(20, 0x7467f98), (21, 0x37a687e), (22, 0x7467f98), (23, 0x611ff274)]))
      (.node
        (.leaf [(24, 0x4d2e235), (25, 0xdca2568a), (26, 0x48e3583), (27, 0xfc5f9951)])
        (.leaf [(28, 0xfc755031), (29, 0xd5819b3b), (30, 0x1b46a70), (31, 0xbf053077)]))))

private def tfHi965 : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3115, 0x611ff734), (3116, 0x611ff714), (3120, 0x1fffffff), (3136, 0x5e03393),
                (3137, 0x9e2de3c)])
          (.node
            (.leaf [(3138, 0x4772c0c), (3139, 0x0), (3140, 0xff957a24)])
            (.leaf [(3141, 0xb0cf5d84), (3143, 0x7308f996), (3144, 0x46185bf)])))
        (.node
          (.node
            (.leaf [(3145, 0xb73d3f43), (3146, 0xec85d1a8), (3147, 0x9318d2)])
            (.leaf [(3149, 0xe271cbb8), (3150, 0x4ffed326), (3151, 0x9062c8d)]))
          (.node
            (.leaf [(3152, 0x6a80a884), (3153, 0xcba46fb7), (3154, 0x700d3eb)])
            (.leaf [(3156, 0x1de73596), (3161, 0x2b35461), (3162, 0x4f1dd99)]))))
      (.node
        (.node
          (.leaf [(3163, 0xa50705e), (3164, 0x1a338b0), (3165, 0x9179f1f0), (3166, 0x1620c3b),
                (3167, 0x6b12bb6)])
          (.node
            (.leaf [(3168, 0x4b6e119), (3169, 0x20f631ac), (3170, 0x333750c)])
            (.leaf [(3171, 0x7570112), (3172, 0x37bc408), (3173, 0x9a336d2a)])))
        (.node
          (.node
            (.leaf [(3174, 0x30b640e6), (3175, 0xe1393eee), (3176, 0x4fd8e3b0)])
            (.leaf [(3177, 0x51530846), (3178, 0x6bea54f), (3179, 0x11dbcc51)]))
          (.node
            (.leaf [(3180, 0x5b0ac53), (3181, 0x367e6892), (3182, 0x84adab5)])
            (.leaf [(3183, 0x616400ec), (3184, 0xcd4cf47b), (3185, 0x99a260a2)])))))
    (.node
      (.node
        (.node
          (.leaf [(3186, 0x18a83ca4), (3187, 0x6feee8f), (3188, 0x5e881d8), (3189, 0xd04c4a98),
                (3190, 0xb0225d90)])
          (.node
            (.leaf [(3191, 0x2bd61860), (3192, 0x1), (3193, 0x611ff374)])
            (.leaf [(3194, 0x1cf5d3ed), (3195, 0x76a5ab05), (3196, 0x12547e1b)])))
        (.node
          (.node
            (.leaf [(3197, 0xadfc7e99), (3198, 0xafc719bf), (3199, 0x87870015)])
            (.leaf [(3200, 0x2cdfc71), (3201, 0x33c5e), (3202, 0xeb)]))
          (.node
            (.leaf [(3203, 0x48e3584), (3204, 0x5dd14a22), (3229, 0xb9383abd)])
            (.leaf [(3230, 0xbb32f13d), (3231, 0x75380a39), (3232, 0xab4f4f46)]))))
      (.node
        (.node
          (.leaf [(3233, 0xfd0872e4), (3234, 0xa6c9b8aa), (3235, 0xd1831b7e), (3236, 0xeb5deb2),
                (3256, 0x611ff754)])
          (.node
            (.leaf [(3257, 0x611ff5c4), (3258, 0x60006c90), (3525, 0x368dead7)])
            (.leaf [(3526, 0x6d226ef7), (3527, 0x27ba0d10), (3528, 0xec113a7d)])))
        (.node
          (.node
            (.leaf [(3529, 0x11715ee4), (3530, 0xf92c005d), (3531, 0xd75eaa6d)])
            (.leaf [(3532, 0xba00ebaf), (3533, 0xb9383abd), (3534, 0xbb32f13d)]))
          (.node
            (.leaf [(3535, 0x75380a39), (3536, 0xab4f4f46), (3537, 0xfd0872e4)])
            (.leaf [(3538, 0xa6c9b8aa), (3539, 0xd1831b7e), (3540, 0xeb5deb2)]))))))

private def tfSnap965 : FState :=
  mkFSnapTree 0x600123ac 965 tfRegs965 (.leaf []) tfHi965

private def tfRegs1852 : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.leaf [(1, 0x6000dfa6), (2, 0x611ff04c), (5, 0x2ce702c)])
        (.leaf [(6, 0x48f1ffd), (7, 0x178719bf), (8, 0x611ff068), (9, 0x60016980)]))
      (.node
        (.leaf [(10, 0x1), (11, 0x600169a4), (12, 0x1ffeb5de)])
        (.leaf [(13, 0x100000), (14, 0x611ff08c), (15, 0x0), (16, 0x0)])))
    (.node
      (.node
        (.leaf [(17, 0x12ee68ed), (18, 0x611ff294), (19, 0x611ff08c)])
        (.leaf [(20, 0x1), (21, 0x1fffffff), (22, 0x0), (23, 0x611ff274)]))
      (.node
        (.leaf [(24, 0x11086fce), (25, 0xd6314a22), (26, 0x20f6bbec), (27, 0x12547e1b)])
        (.leaf [(28, 0x15468e26), (29, 0x14d), (30, 0x968f46fe), (31, 0x91540b77)]))))

private def tfHi1852 : FChunks (Nat × Nat) :=
  (.node
    (.node
      (.node
        (.node
          (.leaf [(3098, 0x1c4266d0), (3099, 0x1904711a), (3100, 0x101b58d8)])
          (.leaf [(3101, 0xaacfa4), (3102, 0x72e4967), (3103, 0x1c557e84), (3104, 0xdfa9b26)]))
        (.node
          (.leaf [(3105, 0x165a3063), (3106, 0x1ffeb5de), (3107, 0xd7dc7e99)])
          (.leaf [(3108, 0x818e953), (3109, 0xc6f739d), (3110, 0x9b22eff1), (3111, 0x1fffffff)])))
      (.node
        (.node
          (.leaf [(3112, 0x1), (3113, 0x611ff214), (3114, 0x60012c20)])
          (.leaf [(3115, 0x611ff734), (3116, 0x611ff714), (3192, 0x1), (3193, 0x611ff374)]))
        (.node
          (.leaf [(3205, 0x19383abd), (3206, 0x199789ed), (3207, 0xe028e6e)])
          (.leaf [(3208, 0x1e9e8cea), (3209, 0x72e4ab4), (3210, 0x1c557e84), (3211, 0xdfa9b26)]))))
    (.node
      (.node
        (.node
          (.leaf [(3212, 0x165a3063), (3229, 0xb9383abd), (3230, 0xbb32f13d)])
          (.leaf [(3231, 0x75380a39), (3232, 0xab4f4f46), (3233, 0xfd0872e4), (3234, 0xa6c9b8aa)]))
        (.node
          (.leaf [(3235, 0xd1831b7e), (3236, 0xeb5deb2), (3256, 0x611ff754)])
          (.leaf [(3257, 0x611ff5c4), (3258, 0x60006c90), (3525, 0x368dead7), (3526, 0x6d226ef7)])))
      (.node
        (.node
          (.leaf [(3527, 0x27ba0d10), (3528, 0xec113a7d), (3529, 0x11715ee4)])
          (.leaf [(3530, 0xf92c005d), (3531, 0xd75eaa6d), (3532, 0xba00ebaf), (3533, 0xb9383abd)]))
        (.node
          (.leaf [(3534, 0xbb32f13d), (3535, 0x75380a39), (3536, 0xab4f4f46)])
          (.leaf [(3537, 0xfd0872e4), (3538, 0xa6c9b8aa), (3539, 0xd1831b7e),
                (3540, 0xeb5deb2)])))))

private def tfSnap1852 : FState :=
  mkFSnapTree 0x6000df2a 1852 tfRegs1852 (.leaf []) tfHi1852

private def tfCacheA0 : FCache :=
  fCachePopTree tfAvoidB (.node
    (.node
      (.node
        (.leaf [(0x6000df28, 5), (0x60011c42, 16), (0x60011c82, 16)])
        (.leaf [(0x60011cba, 16), (0x60011ce6, 16), (0x60011d1e, 16)]))
      (.node
        (.leaf [(0x60011d5e, 16), (0x60011d9c, 16), (0x60011dda, 16)])
        (.leaf [(0x60011e14, 16), (0x60011e4c, 16), (0x60011e84, 16), (0x60011eba, 16)])))
    (.node
      (.node
        (.leaf [(0x60011eee, 16), (0x60011f1c, 16), (0x60011f4c, 16)])
        (.leaf [(0x60011f80, 16), (0x60011fb6, 16), (0x60011fec, 1)]))
      (.node
        (.leaf [(0x60013df4, 8), (0x60013e20, 14), (0x60013e5a, 1)])
        (.leaf [(0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2),
          (0x60013eee, 3)])))) (.leaf none)

private theorem tfCacheA0_valid : FCacheValid tfAvoidB tfCacheA0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def tfCacheA1 : FCache :=
  fCachePopTree tfAvoidB (.node
    (.node
      (.node
        (.leaf [(0x60011ff0, 16), (0x60012026, 16)])
        (.leaf [(0x6001205c, 16), (0x60012082, 16), (0x600120aa, 16)]))
      (.node
        (.leaf [(0x600120d0, 16), (0x60012104, 16)])
        (.leaf [(0x60012132, 16), (0x6001216a, 16), (0x60012198, 16)])))
    (.node
      (.node
        (.leaf [(0x600121cc, 16), (0x600121f2, 16)])
        (.leaf [(0x6001221c, 16), (0x60012248, 16), (0x60012280, 16)]))
      (.node
        (.leaf [(0x600122b0, 16), (0x600122da, 16), (0x600122fe, 16)])
        (.leaf [(0x60012330, 16), (0x60012362, 16), (0x6001238e, 10)])))) (.leaf none)

private theorem tfCacheA1_valid : FCacheValid tfAvoidB tfCacheA1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def tfCacheA2 : FCache :=
  fCachePopTree tfAvoidB (.node
    (.node
      (.node
        (.leaf [(0x600123ac, 16), (0x600123da, 16)])
        (.leaf [(0x60012408, 16), (0x6001243a, 16), (0x6001246c, 16)]))
      (.node
        (.leaf [(0x60012498, 16), (0x600124be, 16)])
        (.leaf [(0x600124ec, 16), (0x60012518, 16), (0x60012546, 16)])))
    (.node
      (.node
        (.leaf [(0x60012570, 16), (0x600125a2, 16)])
        (.leaf [(0x600125d4, 16), (0x6001260c, 16), (0x6001263e, 16)]))
      (.node
        (.leaf [(0x6001266e, 16), (0x600126a2, 16), (0x600126d4, 16)])
        (.leaf [(0x60012708, 16), (0x6001273a, 16), (0x6001276a, 10)])))) (.leaf none)

private theorem tfCacheA2_valid : FCacheValid tfAvoidB tfCacheA2 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def tfCacheA3 : FCache :=
  fCachePopTree tfAvoidB (.node
    (.node
      (.node
        (.leaf [(0x60012788, 16), (0x600127bc, 16)])
        (.leaf [(0x600127ee, 16), (0x6001281a, 16), (0x60012850, 16)]))
      (.node
        (.leaf [(0x60012884, 16), (0x600128bc, 16)])
        (.leaf [(0x600128ee, 16), (0x60012922, 16), (0x60012954, 16)])))
    (.node
      (.node
        (.leaf [(0x60012986, 16), (0x600129b8, 16)])
        (.leaf [(0x600129e8, 16), (0x60012a1a, 16), (0x60012a4c, 16)]))
      (.node
        (.leaf [(0x60012a7c, 16), (0x60012ab0, 16), (0x60012ae4, 16)])
        (.leaf [(0x60012b12, 16), (0x60012b40, 16), (0x60012b6e, 10)])))) (.leaf none)

private theorem tfCacheA3_valid : FCacheValid tfAvoidB tfCacheA3 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def tfCacheA4 : FCache :=
  fCachePopTree tfAvoidB (.node
    (.node
      (.leaf [(0x6000df28, 1), (0x6000df36, 16)])
      (.leaf [(0x6000df5a, 16), (0x6000df86, 10), (0x60012b8a, 16)]))
    (.node
      (.leaf [(0x60012bb6, 16), (0x60012be2, 16), (0x60012c16, 3)])
      (.leaf [(0x60013dfc, 6), (0x60013e20, 14), (0x60013e5a, 1)]))) (.leaf none)

private theorem tfCacheA4_valid : FCacheValid tfAvoidB tfCacheA4 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def tfCacheB : FCache :=
  fCachePopTree tfAvoidB (.leaf [(0x6000df28, 1), (0x6000df32, 2), (0x6000df9c, 16)]) (.leaf none)

private theorem tfCacheB_valid : FCacheValid tfAvoidB tfCacheB :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def tfCacheC0 : FCache :=
  fCachePopTree tfAvoidB (.node
    (.node
      (.node
        (.leaf [(0x6000df28, 5), (0x6000dfa6, 16), (0x6000dfd4, 16)])
        (.leaf [(0x6000dff8, 16), (0x6000e02e, 16), (0x6000e06c, 16)]))
      (.node
        (.leaf [(0x6000e0ac, 16), (0x6000e0ea, 16), (0x6000e12a, 16)])
        (.leaf [(0x6000e15c, 4), (0x60012c20, 16), (0x60012c52, 16)])))
    (.node
      (.node
        (.leaf [(0x60012c88, 16), (0x60012cbe, 1), (0x60013df4, 2)])
        (.leaf [(0x60013e68, 16), (0x60013e96, 16), (0x60013eca, 3)]))
      (.node
        (.leaf [(0x60013ede, 16), (0x60013f0a, 1), (0x60013f14, 16)])
        (.leaf [(0x60013f4e, 9), (0x60013f8e, 4), (0x60013fa6, 16),
          (0x60013fd8, 12)])))) (.leaf none)

private theorem tfCacheC0_valid : FCacheValid tfAvoidB tfCacheC0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def tfCacheT : FCache :=
  fCachePopTree tfAvoidB (.leaf [(0x60006c94, 1), (0x60012cc4, 15)]) (.leaf none)

private theorem tfCacheT_valid : FCacheValid tfAvoidB tfCacheT :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def tfStepDf2aPair (s : FState) : Option FState :=
  if s.pc == 0x6000_df2a then
    let sp := s.regs.get 2; let a0 := s.regs.get 10
    if sp < FUnk && a0 < FUnk then
      let addr := (sp + 15) % FUnk
      if 0x611f_c000 ≤ addr && addr < 0x611f_f420 then
        some { s with
          pc := 0x6000_df32, dt := s.dt + 2,
          regs := s.regs.set 10 (a0 % 256),
          sramHi := s.sramHi.set 6 ((addr - 0x611f_c000) / 4) FUnk }
      else none
    else none
  else none

private def tfRunLoopB (x : BitVec 32) : Nat → FState → Option FState
  | 0, s => tfStepDf2aPair s
  | k + 1, s =>
    match tfStepDf2aPair s with
    | none => none
    | some s1 =>
      match fRunProt tfCacheB x tfMmio 0x611f_f420 0x6120_0000 false 6 19 s1 [] with
      | none => none
      | some (s2, _) => tfRunLoopB x k s2

private def tfRunP1 (x : BitVec 32) : Option FState := do
  let (sA0, _) ← fRunProt tfCacheA0 x tfMmio 0x611f_f420 0x6120_0000 false 11 635 tfInit []
  let (sA1, _) ← fRunProt tfCacheA1 x tfMmio 0x611f_f420 0x6120_0000 false 10 330 sA0 []
  if !fSnapCheckTree 0x600123ac 965 tfRegs965 (.leaf []) tfHi965 sA1 then none
  some sA1

private theorem tfRunP1_isSome (x : BitVec 32) : (tfRunP1 x).isSome = true := rfl

private def tfRunP2 (x : BitVec 32) : Option FState := do
  let (sA2, _) ← fRunProt tfCacheA2 x tfMmio 0x611f_f420 0x6120_0000 false 10 330 tfSnap965 []
  let (sA3, _) ← fRunProt tfCacheA3 x tfMmio 0x611f_f420 0x6120_0000 false 10 330 sA2 []
  let (sA4, _) ← fRunProt tfCacheA4 x tfMmio 0x611f_f420 0x6120_0000 false 9 227 sA3 []
  if !fSnapCheckTree 0x6000df2a 1852 tfRegs1852 (.leaf []) tfHi1852 sA4 then none
  some sA4

private theorem tfRunP2_isSome (x : BitVec 32) : (tfRunP2 x).isSome = true := rfl

private def tfRunP3 (x : BitVec 32) : Option FState := do
  let sB ← tfRunLoopB x 8 tfSnap1852
  let (sC0, _) ← fRunProt tfCacheC0 x tfMmio 0x611f_f420 0x6120_0000 false 12 1286 sB []
  if !(sC0.pc == 0x6001_2cc0 && sC0.regs.get 8 == 0x611f_f374 && sC0.regs.get 10 == 0) then none
  let sD0 : FState :=
    { sC0 with
      pc := 0x6001_2cc4, dt := sC0.dt + 1,
      sramHi := sC0.sramHi.set 6 ((0x611f_f374 - 0x611f_c000) / 4) FUnk }
  let (sD1, _) ← fRunProt tfCacheT x tfMmio 0x611f_f374 0x6120_0000 false 5 15 sD0 []
  if !(sD1.pc == 0x6000_6c90 && sD1.regs.get 2 == 0x611f_f2ec) then none
  let sD2 : FState := { sD1 with pc := 0x6000_6c94, dt := sD1.dt + 1, regs := sD1.regs.set 10 0 }
  let (sEnd, _) ← fRunProt tfCacheT x tfMmio 0x611f_f420 0x6120_0000 false 2 1 sD2 []
  if !(sEnd.pc == 0x6000_6c9a && sEnd.regs.get 2 == 0x611f_f2ec &&
       sEnd.regs.get 8 == 0x611f_f5c4 && sEnd.regs.get 9 == 0x611f_f754) then none
  some sEnd

private theorem tfRunP3_isSome (x : BitVec 32) : (tfRunP3 x).isSome = true := rfl

private theorem tf_foldListR_cons (acc : FR32) (p : Nat × Nat) (xs : List (Nat × Nat)) :
    fFoldListR acc (p :: xs) = fFoldListR (acc.set p.1 p.2) xs := by
  rw [fFoldListR]

private theorem tf_reg_val {t0 : Nat} {s : FState} {st : MmioState 32}
    (hM : FStateMatches t0 s st) (r : Reg) (v : Nat) (hv : v < FUnk)
    (he : s.regs.get r.toFin.val = v) :
    st.mach.data.regs.get r = BitVec.ofNat 32 v := by
  have h := hM.2.2.2.1 r (he ▸ hv); rwa [he] at h

private theorem tf_sigWords_lt (j : Nat) (hj : j < 16) : tfSigWords.getD j 0 < 2 ^ 32 := by
  have hA : ((List.range 16).all fun k => decide (tfSigWords.getD k 0 < 2 ^ 32)) = true := by decide
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hA; exact hA j hj

private theorem tf_sigWords_byte (i : Nat) (hi : i < 64) :
    (BitVec.ofNat 32 (tfSigWords.getD (i / 4) 0)).extractLsb' (8 * (i % 4)) 8 =
      ((vexRBytes ++ vexSBytes).getD i 0).toBitVec := by
  have hAll : ((List.range 64).all fun j =>
      (BitVec.ofNat 32 (tfSigWords.getD (j / 4) 0)).extractLsb' (8 * (j % 4)) 8 ==
        ((vexRBytes ++ vexSBytes).getD j 0).toBitVec) = true := by decide
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hAll; exact hAll i hi

private theorem tf_sigWord_load {d : Mem 32}
    (hSig : ∀ i < 64, d.get? (0x611f_f714#32 + BitVec.ofNat 32 i) =
      some ((vexRBytes ++ vexSBytes).getD i 0))
    (j : Nat) (hj : j < 16) :
    Mem.loadInt d (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * (3525 + j))) 4 =
      some ((tfSigWords.getD j 0 : Nat) : Int) := by
  have hB : ∀ off < 4,
      d.get? (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * (3525 + j)) + BitVec.ofNat 32 off) =
        some ((vexRBytes ++ vexSBytes).getD (4 * j + off) 0) := by
    intro off hoff
    have hA : RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * (3525 + j)) + BitVec.ofNat 32 off =
        0x611f_f714#32 + BitVec.ofNat 32 (4 * j + off) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : RX_SRAM_HI_BASE.toNat = 0x611f_c000 := by decide
      have h2 : (0x611f_f714#32 : BitVec 32).toNat = 0x611f_f714 := by decide
      rw [bv32_add_ofNat_toNat (by rw [bv32_add_ofNat_toNat (by omega)]; omega),
          bv32_add_ofNat_toNat (by omega), bv32_add_ofNat_toNat (by omega)]; omega
    rw [hA]; exact hSig (4 * j + off) (by omega)
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  change (([0, 1, 2, 3].map fun off => d.get? _).mapM id).map Int.ofBytes = _
  simp only [List.map_cons, List.map_nil, hB 0 (by decide), hB 1 (by decide), hB 2 (by decide),
    hB 3 (by decide), List.mapM_cons, List.mapM_nil, id_eq, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, Option.map_some, Option.some.injEq, Int.ofBytes, List.foldr_cons,
    List.foldr_nil]
  have hWLt := tf_sigWords_lt j hj
  have hEqB : ∀ off < 4, ((vexRBytes ++ vexSBytes).getD (4 * j + off) 0).toNat =
      ((tfSigWords.getD j 0) >>> (8 * off)) % 256 := by
    intro off hoff
    have h := congrArg BitVec.toNat (tf_sigWords_byte (4 * j + off) (by omega))
    have hDiv : (4 * j + off) / 4 = j := by omega
    have hMod : (4 * j + off) % 4 = off := by omega
    rw [hDiv, hMod, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hWLt, show (2 ^ 8 : Nat) = 256 from rfl] at h
    exact h.symm
  rw [hEqB 0 (by decide), hEqB 1 (by decide), hEqB 2 (by decide), hEqB 3 (by decide)]
  simp only [Nat.shiftRight_eq_div_pow]; omega

private theorem tfSigHi_ok :
    tfSigHi.all (fun p => 3525 ≤ p.1 && p.1 < 3541 &&
      p.2 == tfSigWords.getD (p.1 - 3525) 0) = true := by decide

private theorem tfInit_matches {st : MmioState 32}
    (hPc : st.mach.pc = pc64 0x6001_1c42#32)
    (hRa : st.mach.data.regs.get .ra = 0x6000_6c90#32)
    (hSp : st.mach.data.regs.get .sp = 0x611f_f2ec#32)
    (hS0 : st.mach.data.regs.get .s0 = 0x611f_f5c4#32)
    (hS1 : st.mach.data.regs.get .s1 = 0x611f_f754#32)
    (hA0 : st.mach.data.regs.get .a0 = 0x611f_f374#32)
    (hA1 : st.mach.data.regs.get .a1 = 0x611f_f714#32)
    (hSig : ∀ i < 64, st.mach.data.dmem.get? (0x611f_f714#32 + BitVec.ofNat 32 i) =
      some ((vexRBytes ++ vexSBytes).getD i 0)) :
    FStateMatches st.tick tfInit st := by
  refine ⟨show 0x6001_1c42 < FUnk by decide, hPc, (Nat.add_zero _).symm, ?_, ?_, ?_⟩
  · dsimp only [tfInit, mkFSnapTree, fFoldTreeR]
    rw [tf_foldListR_cons, tf_foldListR_cons, tf_foldListR_cons,
        tf_foldListR_cons, tf_foldListR_cons, tf_foldListR_cons]
    dsimp only [fFoldListR]
    have hBase : FRegsAgrees FR32.empty st.mach.data.regs := by
      intro r hlt; by_cases h0 : r.toFin.val = 0
      · have hrx : r = .x0 := Reg.toFin_inj.mp (Fin.ext h0); subst hrx; exact regFile_get_x0 _
      · have hU : FR32.empty.get r.toFin.val = FUnk := by
          have : ∀ i < 32, i ≠ 0 → FR32.empty.get i = FUnk := by
            intro i hi hne; match i, hi, hne with
            | 0, _, hne => exact absurd rfl hne
            | 1,_,_|2,_,_|3,_,_|4,_,_|5,_,_|6,_,_|7,_,_|8,_,_|9,_,_|10,_,_|11,_,_|12,_,_|13,_,_
            | 14,_,_|15,_,_
            | 16,_,_|17,_,_|18,_,_|19,_,_|20,_,_|21,_,_|22,_,_|23,_,_|24,_,_|25,_,_|26,_,_|27,_,_
            | 28,_,_|29,_,_|30,_,_|31,_,_ => rfl
            | _ + 32, hi, _ => omega
          exact this r.toFin.val r.toFin.isLt h0
        omega
    have hSet : ∀ (acc : FR32) (idx val : Nat), idx < 32 → FRegsAgrees acc st.mach.data.regs →
        (∀ r : Reg, r.toFin.val = idx → st.mach.data.regs.get r = BitVec.ofNat 32 val) →
        FRegsAgrees (acc.set idx val) st.mach.data.regs := by
      intro acc idx val hLt hAcc hOne r hlt
      rw [fr32_get_set _ idx r.toFin.val val hLt r.toFin.isLt] at hlt ⊢
      by_cases h0 : r.toFin.val = 0
      · have hrx : r = .x0 := Reg.toFin_inj.mp (Fin.ext h0); subst hrx
        simp only [h0, ↓reduceIte]; exact regFile_get_x0 _
      · simp only [h0, ↓reduceIte] at hlt ⊢
        by_cases hEq : r.toFin.val = idx
        · simp only [hEq, ↓reduceIte]; exact hOne r hEq
        · simp only [hEq, ↓reduceIte] at hlt ⊢; exact hAcc r hlt
    exact hSet _ 11 0x611f_f714 (by decide)
      (hSet _ 10 0x611f_f374 (by decide)
      (hSet _ 9 0x611f_f754 (by decide)
      (hSet _ 8 0x611f_f5c4 (by decide)
      (hSet _ 2 0x611f_f2ec (by decide)
      (hSet _ 1 0x6000_6c90 (by decide) hBase
        (fun r hr => by have hrx : r = .ra := Reg.toFin_inj.mp (Fin.ext hr); subst hrx; exact hRa))
        (fun r hr => by have hrx : r = .sp := Reg.toFin_inj.mp (Fin.ext hr); subst hrx; exact hSp))
        (fun r hr => by have hrx : r = .s0 := Reg.toFin_inj.mp (Fin.ext hr); subst hrx; exact hS0))
        (fun r hr => by have hrx : r = .s1 := Reg.toFin_inj.mp (Fin.ext hr); subst hrx; exact hS1))
        (fun r hr => by have hrx : r = .a0 := Reg.toFin_inj.mp (Fin.ext hr); subst hrx; exact hA0))
        (fun r hr => by have hrx : r = .a1 := Reg.toFin_inj.mp (Fin.ext hr); subst hrx; exact hA1)
  · intro i _ hlt
    have hU : Tree4.get 7 (Tree4.leaf FUnk) i = FUnk := rfl
    change Tree4.get 7 (Tree4.leaf FUnk) i < FUnk at hlt; omega
  · dsimp only [tfInit, mkFSnapTree]
    have hTree : ∀ (c : FChunks (Nat × Nat)) (acc : FSram),
        FSramAgrees 6 RX_SRAM_HI_BASE acc st.mach.data.dmem →
        c.all (fun p => 3525 ≤ p.1 && p.1 < 3541 &&
          p.2 == tfSigWords.getD (p.1 - 3525) 0) = true →
        FSramAgrees 6 RX_SRAM_HI_BASE
          (fFoldTreeT (fun t p => t.set 6 p.1 p.2) acc c) st.mach.data.dmem := by
      intro c; induction c with
      | leaf xs =>
        intro acc hAcc hAll
        unfold FChunks.all at hAll; simp only [List.all_eq_true] at hAll; unfold fFoldTreeT
        have hL : ∀ (l : List (Nat × Nat)) (t : FSram),
            FSramAgrees 6 RX_SRAM_HI_BASE t st.mach.data.dmem →
            (∀ p ∈ l, (3525 ≤ p.1 && p.1 < 3541 &&
              p.2 == tfSigWords.getD (p.1 - 3525) 0) = true) →
            FSramAgrees 6 RX_SRAM_HI_BASE
              (fFoldListT (fun t p => t.set 6 p.1 p.2) t l) st.mach.data.dmem := by
          intro l; induction l with
          | nil => intro t ht _; exact ht
          | cons p rest ih =>
            intro t ht hm
            have hpB := hm p (List.mem_cons_self ..)
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpB
            have h1 : FSramAgrees 6 RX_SRAM_HI_BASE (t.set 6 p.1 p.2) st.mach.data.dmem := by
              intro i hi hlt
              by_cases hEq : p.1 = i
              · subst hEq; rw [Tree4.get_set_same, hpB.2]
                have hW := tf_sigWord_load hSig (p.1 - 3525) (by omega)
                rw [show 3525 + (p.1 - 3525) = p.1 by omega] at hW; exact hW
              · rw [Tree4.get_set_ne 6 _ p.1 i _ (by change p.1 < 4096; omega) hi hEq] at hlt ⊢
                exact ht i hi hlt
            unfold fFoldListT
            cases hs : t.set 6 p.1 p.2 with
            | leaf u => rw [hs] at h1; exact ih _ h1 (fun q hq => hm q (List.mem_cons_of_mem _ hq))
            | node c0 c1 c2 c3 =>
                rw [hs] at h1; exact ih _ h1 (fun q hq => hm q (List.mem_cons_of_mem _ hq))
        exact hL xs acc hAcc hAll
      | node l r ihl ihr =>
        intro acc hAcc hAll
        unfold FChunks.all at hAll; simp only [Bool.and_eq_true] at hAll; unfold fFoldTreeT
        have h1 := ihl acc hAcc hAll.1
        cases hl : fFoldTreeT (fun t p => t.set 6 p.1 p.2) acc l with
        | leaf u => rw [hl] at h1; exact ihr _ h1 hAll.2
        | node c0 c1 c2 c3 => rw [hl] at h1; exact ihr _ h1 hAll.2
    exact hTree tfSigHi (.leaf FUnk) (fun i _ hlt => by
      have hU : Tree4.get 6 (Tree4.leaf FUnk) i = FUnk := rfl; omega) tfSigHi_ok

private theorem tfStepDf2aPair_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {s s' : FState} {st : MmioState 32}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 s st)
    (hRun : tfStepDf2aPair s = some s') :
    ∃ st', Boot0StepsAvoids env (fun p => tfAvoidB p = true) 2 st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      FStateMatches t0 s' st' ∧
      (∀ a : BitVec 32, 0x611f_f420 ≤ a.toNat → a.toNat < 0x6120_0000 →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) := by
  have hDec0 : boot0FetchDecode 0x6000_df2a#32 = some (4, ⟨.SB .a0 ⟨.sp, .int64 15⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDec1 : boot0FetchDecode 0x6000_df2e#32 = some (4, ⟨.LBU .a0 ⟨.sp, .int64 15⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  unfold tfStepDf2aPair at hRun; dsimp only at hRun
  split at hRun
  · rename_i hPc; have hPcEq := beq_iff_eq.mp hPc
    split at hRun
    · rename_i hLt; simp only [Bool.and_eq_true, decide_eq_true_eq] at hLt
      split at hRun
      · rename_i hAddr; simp only [Bool.and_eq_true, decide_eq_true_eq] at hAddr
        injection hRun with hEq; subst hEq
        have hI15 : ((15 : Int64).toBitVec.setWidth 32).toNat = 15 := rfl
        have hSpLt : s.regs.get Reg.sp.toFin.val < FUnk := hLt.1
        have hA0Lt : s.regs.get Reg.a0.toFin.val < FUnk := hLt.2
        have hSram : 0x6100_0000 ≤ (s.regs.get Reg.sp.toFin.val + 15) % FUnk ∧
            (s.regs.get Reg.sp.toFin.val + 15) % FUnk < 0x6120_0000 := by
          change 0x6100_0000 ≤ (s.regs.get 2 + 15) % FUnk ∧
            (s.regs.get 2 + 15) % FUnk < 0x6120_0000; omega
        obtain ⟨st1, hB1, hInv1, _, _, _, hGet1, hNe1, hM1⟩ :=
          f_step_sb_sram_byte env (avoidP := fun p => tfAvoidB p = true)
            0x6000_df2a#32 .a0 .sp 15 hDec0 (by decide) hInv hM hPcEq hSpLt hA0Lt
              (by rw [hI15]; exact hSram)
        obtain ⟨st2, hB2, hDm2, hInv2, _, _, _, hM2⟩ :=
          f_step_lbu_sram_byte env (avoidP := fun p => tfAvoidB p = true)
            0x6000_df2e#32 .a0 .sp 15 (UInt8.ofNat (s.regs.get Reg.a0.toFin.val % 256)) hDec1
              (by decide)
            hInv1 hM1 rfl hSpLt hGet1
        have hM2' : FStateMatches t0
            { s with
              pc := 0x6000_df32, dt := s.dt + 2,
              regs := s.regs.set 10 (s.regs.get 10 % 256),
              sramHi :=
                s.sramHi.set 6 (((s.regs.get 2 + 15) % FUnk - 0x611f_c000) / 4) FUnk } st2 := by
          have hLoF : ¬((s.regs.get 2 + 15) % FUnk < 0x6101_0000) := by omega
          have hHiT : 0x611f_c000 ≤ (s.regs.get 2 + 15) % FUnk := hAddr.1
          have hBN : (UInt8.ofNat (s.regs.get 10 % 256)).toNat = s.regs.get 10 % 256 := by
            simp only [UInt8.toNat_ofNat', Nat.mod_mod]
          change FStateMatches t0
            { pc := 0x6000_df32, dt := s.dt + 2,
              regs := s.regs.set 10 (s.regs.get 10 % 256),
              sramLo := s.sramLo,
              sramHi := s.sramHi.set 6 (((s.regs.get 2 + 15) % FUnk - 0x611f_c000) / 4) FUnk } st2
          have hM2c : FStateMatches t0
              { pc := 0x6000_df32, dt := s.dt + 1 + 1,
                regs := s.regs.set 10 (UInt8.ofNat (s.regs.get 10 % 256)).toNat,
                sramLo :=
                  if (s.regs.get 2 + 15) % FUnk < 0x6101_0000 then
                  s.sramLo.set 7 (((s.regs.get 2 + 15) % FUnk - 0x6100_0000) / 4) FUnk else
                  s.sramLo,
                sramHi :=
                  if 0x611f_c000 ≤ (s.regs.get 2 + 15) % FUnk then
                  s.sramHi.set 6 (((s.regs.get 2 + 15) % FUnk - 0x611f_c000) / 4) FUnk else
                  s.sramHi } st2 := hM2
          simpa only [hLoF, hHiT, ↓reduceIte, hBN] using hM2c
        refine ⟨st2, boot0StepsAvoids_trans hB1 hB2, hInv2, hM2', fun a ha1 ha2 => ?_⟩
        rw [hDm2]; apply hNe1; intro hEqA
        have hN := congrArg BitVec.toNat hEqA
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide) : _ < 2 ^ 32),
          hI15] at hN
        change a.toNat = (s.regs.get 2 + 15) % FUnk at hN
        omega
      · cases hRun
    · cases hRun
  · cases hRun

private theorem tfRunLoopB_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32} :
    ∀ (k : Nat) {s s' : FState} {st : MmioState 32},
      FiveCoreRealMemInv x st.mach.data.dmem → FStateMatches t0 s st →
      tfRunLoopB x k s = some s' →
      ∃ st', Boot0StepsAvoids env (fun p => tfAvoidB p = true) (21 * k + 2) st st' ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧ FStateMatches t0 s' st' ∧
        (∀ a : BitVec 32, 0x611f_f420 ≤ a.toNat → a.toNat < 0x6120_0000 →
          st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a)
  | 0, s, s', st, hInv, hM, hRun => tfStepDf2aPair_sound env hInv hM hRun
  | k + 1, s, s', st, hInv, hM, hRun => by
    unfold tfRunLoopB at hRun
    cases hP : tfStepDf2aPair s with
    | none => rw [hP] at hRun; cases hRun
    | some s1 =>
      rw [hP] at hRun; dsimp only at hRun
      cases hG : fRunProt tfCacheB x tfMmio 0x611f_f420 0x6120_0000 false 6 19 s1 [] with
      | none => rw [hG] at hRun; cases hRun
      | some p2 =>
        rcases p2 with ⟨s2, _⟩; rw [hG] at hRun; dsimp only at hRun
        have hEnv : RxEnvAgrees t0 env (fMmioToRx tfMmio) := fun _ _ _ _ h => by
          unfold fMmioToRx tfMmio at h; simp at h
        obtain ⟨st1, hB1, hInv1, hM1, hPr1⟩ := tfStepDf2aPair_sound env hInv hM hP
        obtain ⟨st2, _, _, hB2, hInv2, _, _, _, hM2, hPr2, _, _, _⟩ :=
          fRunProt_sound env 6 19 tfCacheB_valid hEnv hInv1 hM1 hG
        obtain ⟨st3, hB3, hInv3, hM3, hPr3⟩ := tfRunLoopB_sound env k hInv2 hM2 hRun
        have hAll := boot0StepsAvoids_trans (boot0StepsAvoids_trans hB1 hB2) hB3
        rw [show 2 + 19 + (21 * k + 2) = 21 * (k + 1) + 2 by omega] at hAll
        exact ⟨st3, hAll, hInv3, hM3,
          fun a h1 h2 => (hPr3 a h1 h2).trans ((hPr2 a h1 h2).trans (hPr1 a h1 h2))⟩

private theorem tfP1_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32} {st10 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st10.mach.data.dmem) (hM0 : FStateMatches t0 tfInit st10) :
    ∃ st1, Boot0StepsAvoids env (fun p => tfAvoidB p = true) 965 st10 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧ FStateMatches t0 tfSnap965 st1 ∧
      (∀ a : BitVec 32, 0x611f_f420 ≤ a.toNat → a.toNat < 0x6120_0000 →
        st1.mach.data.dmem.get? a = st10.mach.data.dmem.get? a) := by
  have hEnv : RxEnvAgrees t0 env (fMmioToRx tfMmio) := fun _ _ _ _ h => by
    unfold fMmioToRx tfMmio at h; simp at h
  have hRun := tfRunP1_isSome x
  unfold tfRunP1 at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hA0 : fRunProt tfCacheA0 x tfMmio 0x611f_f420 0x6120_0000 false 11 635 tfInit [] with
  | none => rw [hA0] at hRun; cases hRun
  | some pA0 =>
    rcases pA0 with ⟨sA0, _⟩; rw [hA0] at hRun; dsimp only at hRun
    obtain ⟨stA0, _, _, hBA0, hInvA0, _, _, _, hMA0, hPrA0, _, _, _⟩ :=
      fRunProt_sound env 11 635 tfCacheA0_valid hEnv hInv hM0 hA0
    cases hA1 : fRunProt tfCacheA1 x tfMmio 0x611f_f420 0x6120_0000 false 10 330 sA0 [] with
    | none => rw [hA1] at hRun; cases hRun
    | some pA1 =>
      rcases pA1 with ⟨sA1, _⟩; rw [hA1] at hRun; dsimp only at hRun
      obtain ⟨stA1, _, _, hBA1, hInvA1, _, _, _, hMA1, hPrA1, _, _, _⟩ :=
        fRunProt_sound env 10 330 tfCacheA1_valid hEnv hInvA0 hMA0 hA1
      by_cases hC : fSnapCheckTree 0x600123ac 965 tfRegs965 (.leaf []) tfHi965 sA1 = true
      · exact ⟨stA1, boot0StepsAvoids_trans hBA0 hBA1, hInvA1,
          fSnapCheckTree_sound (by decide) (by decide) (by decide) hMA1 hC,
          fun a h1 h2 => (hPrA1 a h1 h2).trans (hPrA0 a h1 h2)⟩
      · have hF : fSnapCheckTree 0x600123ac 965 tfRegs965 (.leaf []) tfHi965 sA1 = false := by
          cases hc : fSnapCheckTree 0x600123ac 965 tfRegs965 (.leaf []) tfHi965 sA1; rfl
          exact absurd hc hC
        simp [hF] at hRun

private theorem tfP2_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32} {st1 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st1.mach.data.dmem) (hM1 : FStateMatches t0 tfSnap965 st1) :
    ∃ st2, Boot0StepsAvoids env (fun p => tfAvoidB p = true) 887 st1 st2 ∧
      FiveCoreRealMemInv x st2.mach.data.dmem ∧ FStateMatches t0 tfSnap1852 st2 ∧
      (∀ a : BitVec 32, 0x611f_f420 ≤ a.toNat → a.toNat < 0x6120_0000 →
        st2.mach.data.dmem.get? a = st1.mach.data.dmem.get? a) := by
  have hEnv : RxEnvAgrees t0 env (fMmioToRx tfMmio) := fun _ _ _ _ h => by
    unfold fMmioToRx tfMmio at h; simp at h
  have hRun := tfRunP2_isSome x
  unfold tfRunP2 at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hA2 : fRunProt tfCacheA2 x tfMmio 0x611f_f420 0x6120_0000 false 10 330 tfSnap965 [] with
  | none => rw [hA2] at hRun; cases hRun
  | some pA2 =>
    rcases pA2 with ⟨sA2, _⟩; rw [hA2] at hRun; dsimp only at hRun
    obtain ⟨stA2, _, _, hBA2, hInvA2, _, _, _, hMA2, hPrA2, _, _, _⟩ :=
      fRunProt_sound env 10 330 tfCacheA2_valid hEnv hInv hM1 hA2
    cases hA3 : fRunProt tfCacheA3 x tfMmio 0x611f_f420 0x6120_0000 false 10 330 sA2 [] with
    | none => rw [hA3] at hRun; cases hRun
    | some pA3 =>
      rcases pA3 with ⟨sA3, _⟩; rw [hA3] at hRun; dsimp only at hRun
      obtain ⟨stA3, _, _, hBA3, hInvA3, _, _, _, hMA3, hPrA3, _, _, _⟩ :=
        fRunProt_sound env 10 330 tfCacheA3_valid hEnv hInvA2 hMA2 hA3
      cases hA4 : fRunProt tfCacheA4 x tfMmio 0x611f_f420 0x6120_0000 false 9 227 sA3 [] with
      | none => rw [hA4] at hRun; cases hRun
      | some pA4 =>
        rcases pA4 with ⟨sA4, _⟩; rw [hA4] at hRun; dsimp only at hRun
        obtain ⟨stA4, _, _, hBA4, hInvA4, _, _, _, hMA4, hPrA4, _, _, _⟩ :=
          fRunProt_sound env 9 227 tfCacheA4_valid hEnv hInvA3 hMA3 hA4
        by_cases hC : fSnapCheckTree 0x6000df2a 1852 tfRegs1852 (.leaf []) tfHi1852 sA4 = true
        · exact ⟨stA4, boot0StepsAvoids_trans (boot0StepsAvoids_trans hBA2 hBA3) hBA4, hInvA4,
            fSnapCheckTree_sound (by decide) (by decide) (by decide) hMA4 hC,
            fun a h1 h2 => (hPrA4 a h1 h2).trans ((hPrA3 a h1 h2).trans (hPrA2 a h1 h2))⟩
        · have hF : fSnapCheckTree 0x6000df2a 1852 tfRegs1852 (.leaf []) tfHi1852 sA4 = false := by
            cases hc : fSnapCheckTree 0x6000df2a 1852 tfRegs1852 (.leaf []) tfHi1852 sA4; rfl
            exact absurd hc hC
          simp [hF] at hRun

private theorem tfP3_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32} {st2 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st2.mach.data.dmem) (hM2 : FStateMatches t0 tfSnap1852 st2) :
    ∃ stEnd, Boot0StepsAvoids env (fun p => tfAvoidB p = true) 1474 st2 stEnd ∧
      FiveCoreRealMemInv x stEnd.mach.data.dmem ∧
      stEnd.mach.pc = pc64 0x6000_6c9a#32 ∧
      stEnd.mach.data.regs.get .sp = 0x611f_f2ec#32 ∧
      stEnd.mach.data.regs.get .s0 = 0x611f_f5c4#32 ∧
      stEnd.mach.data.regs.get .s1 = 0x611f_f754#32 ∧
      (∀ a : BitVec 32, 0x611f_f420 ≤ a.toNat → a.toNat < 0x6120_0000 →
        stEnd.mach.data.dmem.get? a = st2.mach.data.dmem.get? a) := by
  have hEnv : RxEnvAgrees t0 env (fMmioToRx tfMmio) := fun _ _ _ _ h => by
    unfold fMmioToRx tfMmio at h; simp at h
  have hRun := tfRunP3_isSome x
  unfold tfRunP3 at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hLB : tfRunLoopB x 8 tfSnap1852 with
  | none => rw [hLB] at hRun; cases hRun
  | some sB =>
    rw [hLB] at hRun; dsimp only at hRun
    obtain ⟨stB, hBB, hInvB, hMB, hPrB⟩ := tfRunLoopB_sound env 8 hInv hM2 hLB
    cases hC0 : fRunProt tfCacheC0 x tfMmio 0x611f_f420 0x6120_0000 false 12 1286 sB [] with
    | none => rw [hC0] at hRun; cases hRun
    | some pC0 =>
      rcases pC0 with ⟨sC0, _⟩; rw [hC0] at hRun; dsimp only at hRun
      obtain ⟨stC0, _, _, hBC0, hInvC0, _, _, _, hMC0, hPrC0, _, _, _⟩ :=
        fRunProt_sound env 12 1286 tfCacheC0_valid hEnv hInvB hMB hC0
      split at hRun
      · cases hRun
      · rename_i hD0Cond
        have hD0Ok : (sC0.pc == 0x6001_2cc0 && sC0.regs.get 8 == 0x611f_f374 &&
          sC0.regs.get 10 == 0) = true := by
          cases hc : (sC0.pc == 0x6001_2cc0 && sC0.regs.get 8 == 0x611f_f374 &&
            sC0.regs.get 10 == 0)
          · exfalso; exact hD0Cond (by simp [hc])
          · rfl
        simp only [Bool.and_eq_true, beq_iff_eq] at hD0Ok
        have hDecD0 : boot0FetchDecode 0x6001_2cc0#32 = some (4, ⟨.SB .a0 ⟨.s0, .int64 0⟩⟩) :=
          boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
        have hS0Val : sC0.regs.get Reg.s0.toFin.val = 0x611f_f374 := hD0Ok.1.2
        have hA0Val : sC0.regs.get Reg.a0.toFin.val = 0 := hD0Ok.2
        obtain ⟨stD0, hBD0, hInvD0, _, _, _, hGetD0, hNeD0, hMD0⟩ :=
          f_step_sb_sram_byte env (avoidP := fun p => tfAvoidB p = true)
            0x6001_2cc0#32 .a0 .s0 0 hDecD0 (by decide) hInvC0 hMC0 hD0Ok.1.1
            (by rw [hS0Val]; decide) (by rw [hA0Val]; decide)
            (by rw [hS0Val]; decide)
        have hMD0' : FStateMatches t0
            { sC0 with
              pc := 0x6001_2cc4, dt := sC0.dt + 1,
              sramHi := sC0.sramHi.set 6 ((0x611f_f374 - 0x611f_c000) / 4) FUnk } stD0 := by
          have hI0 : ((0 : Int64).toBitVec.setWidth 32).toNat = 0 := rfl
          have hPc4 : ((0x6001_2cc0#32 : BitVec 32).toNat + 4) % FUnk = 0x6001_2cc4 := by decide
          simpa only [hS0Val, hI0, hPc4, show (0x611f_f374 + 0) % FUnk = 0x611f_f374 by decide,
            show ¬(0x611f_f374 < 0x6101_0000) by decide, show 0x611f_c000 ≤ 0x611f_f374 by decide,
            ↓reduceIte] using hMD0
        cases hD1 : fRunProt tfCacheT x tfMmio 0x611f_f374 0x6120_0000 false 5 15
            { sC0 with
              pc := 0x6001_2cc4, dt := sC0.dt + 1,
              sramHi := sC0.sramHi.set 6 ((0x611f_f374 - 0x611f_c000) / 4) FUnk } [] with
        | none => rw [hD1] at hRun; cases hRun
        | some pD1 =>
          rcases pD1 with ⟨sD1, _⟩; rw [hD1] at hRun; dsimp only at hRun
          obtain ⟨stD1, _, _, hBD1, hInvD1, _, _, _, hMD1, hPrD1, _, _, _⟩ :=
            fRunProt_sound env 5 15 tfCacheT_valid hEnv hInvD0 hMD0' hD1
          split at hRun
          · cases hRun
          · rename_i hD1Cond
            have hD1Ok : (sD1.pc == 0x6000_6c90 && sD1.regs.get 2 == 0x611f_f2ec) = true := by
              cases hc : (sD1.pc == 0x6000_6c90 && sD1.regs.get 2 == 0x611f_f2ec)
              · exfalso; exact hD1Cond (by simp [hc])
              · rfl
            simp only [Bool.and_eq_true, beq_iff_eq] at hD1Ok
            have hDecD2 : boot0FetchDecode 0x6000_6c90#32 = some (4,
              ⟨.LBU .a0 ⟨.sp, .int64 136⟩⟩) :=
              boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
            have hSpD1 : sD1.regs.get Reg.sp.toFin.val = 0x611f_f2ec := hD1Ok.2
            have hByteD1 : stD1.mach.data.dmem.get? 0x611f_f374#32 = some 0 := by
              rw [hPrD1 0x611f_f374#32 (by decide) (by decide)]
              have hI0 : ((0 : Int64).toBitVec.setWidth 32).toNat = 0 := rfl
              rw [hS0Val, hA0Val, hI0] at hGetD0; exact hGetD0
            obtain ⟨stD2, hBD2, hDmD2, hInvD2, _, _, _, hMD2⟩ :=
              f_step_lbu_sram_byte env (avoidP := fun p => tfAvoidB p = true)
                0x6000_6c90#32 .a0 .sp 136 0 hDecD2 (by decide) hInvD1 hMD1 hD1Ok.1
                (by rw [hSpD1]; decide)
                (by have hI : ((136 : Int64).toBitVec.setWidth 32).toNat = 136 := rfl
                    rw [hSpD1, hI]; exact hByteD1)
            have hMD2' : FStateMatches t0
              { sD1 with
                pc := 0x6000_6c94, dt := sD1.dt + 1,
                regs := sD1.regs.set 10 0 } stD2 := hMD2
            cases hEnd : fRunProt tfCacheT x tfMmio 0x611f_f420 0x6120_0000 false 2 1
                { sD1 with pc := 0x6000_6c94, dt := sD1.dt + 1, regs := sD1.regs.set 10 0 } [] with
            | none => rw [hEnd] at hRun; cases hRun
            | some pEnd =>
              rcases pEnd with ⟨sEnd, _⟩; rw [hEnd] at hRun; dsimp only at hRun
              obtain ⟨stEnd, _, _, hBEnd, hInvEnd, _, _, _, hMEnd, hPrEnd, _, _, _⟩ :=
                fRunProt_sound env 2 1 tfCacheT_valid hEnv hInvD2 hMD2' hEnd
              split at hRun
              · cases hRun
              · rename_i hEndCond
                have hEndOk : (sEnd.pc == 0x6000_6c9a && sEnd.regs.get 2 == 0x611f_f2ec &&
                    sEnd.regs.get 8 == 0x611f_f5c4 && sEnd.regs.get 9 == 0x611f_f754) = true := by
                  cases hc : (sEnd.pc == 0x6000_6c9a && sEnd.regs.get 2 == 0x611f_f2ec &&
                      sEnd.regs.get 8 == 0x611f_f5c4 && sEnd.regs.get 9 == 0x611f_f754)
                  · exfalso; exact hEndCond (by simp [hc])
                  · rfl
                simp only [Bool.and_eq_true, beq_iff_eq] at hEndOk
                have hBTot := boot0StepsAvoids_trans (boot0StepsAvoids_trans (boot0StepsAvoids_trans
                  (boot0StepsAvoids_trans (boot0StepsAvoids_trans hBB hBC0) hBD0) hBD1) hBD2) hBEnd
                have hPrD0 : ∀ a : BitVec 32, 0x611f_f420 ≤ a.toNat → a.toNat < 0x6120_0000 →
                    stD0.mach.data.dmem.get? a = stC0.mach.data.dmem.get? a := fun a ha1 ha2 => by
                  apply hNeD0; intro hEqA; have hN := congrArg BitVec.toNat hEqA
                  have hI0 : ((0 : Int64).toBitVec.setWidth 32).toNat = 0 := rfl
                  rw [hS0Val, hI0] at hN; change a.toNat = 0x611f_f374 at hN; omega
                refine ⟨stEnd, hBTot, hInvEnd, by rw [hMEnd.2.1, hEndOk.1.1.1],
                  tf_reg_val hMEnd .sp 0x611f_f2ec (by decide) hEndOk.1.1.2,
                  tf_reg_val hMEnd .s0 0x611f_f5c4 (by decide) hEndOk.1.2,
                  tf_reg_val hMEnd .s1 0x611f_f754 (by decide) hEndOk.2, fun a ha1 ha2 => ?_⟩
                rw [hPrEnd a ha1 ha2, hDmD2, hPrD1 a (by omega) ha2, hPrD0 a ha1 ha2,
                    hPrC0 a ha1 ha2, hPrB a ha1 ha2]

public section

/-- **Concrete `Signature::try_from` Avoidance on `vexStage1Sig` (`0x6001_1c42 → 0x6000_6c9a`,
`3,326` steps):**
Unconditionally proves `Boot0StepsAvoids env (isCryptoPcB ∧ ≠ 0x6000_6c9a) 3326 st10 stBr`,
preserving SRAM over `[0x611f_f420, 0x6120_0000)` with ZERO `hNoRev` assumptions! -/
theorem fiveCore_tryFrom_vexSig_avoids (env : MmioEnv 32) {x : BitVec 32} {st10 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st10.mach.data.dmem)
    (hPc : st10.mach.pc = pc64 0x6001_1c42#32)
    (hRa : st10.mach.data.regs.get .ra = 0x6000_6c90#32)
    (hSp : st10.mach.data.regs.get .sp = 0x611f_f2ec#32)
    (hS0 : st10.mach.data.regs.get .s0 = 0x611f_f5c4#32)
    (hS1 : st10.mach.data.regs.get .s1 = 0x611f_f754#32)
    (hA0 : st10.mach.data.regs.get .a0 = 0x611f_f374#32)
    (hA1 : st10.mach.data.regs.get .a1 = 0x611f_f714#32)
    (hSig : ∀ i < 64, st10.mach.data.dmem.get? (0x611f_f714#32 + BitVec.ofNat 32 i) =
      some ((vexRBytes ++ vexSBytes).getD i 0)) :
    ∃ stBr : MmioState 32,
      Boot0StepsAvoids env (fun p => isCryptoPcB p = true ∧ p ≠ 0x6000_6c9a#32) 3326 st10 stBr ∧
      FiveCoreRealMemInv x stBr.mach.data.dmem ∧
      stBr.mach.pc = pc64 0x6000_6c9a#32 ∧
      stBr.mach.data.regs.get .sp = 0x611f_f2ec#32 ∧
      stBr.mach.data.regs.get .s0 = 0x611f_f5c4#32 ∧
      stBr.mach.data.regs.get .s1 = 0x611f_f754#32 ∧
      (∀ a : BitVec 32, 0x611f_f420 ≤ a.toNat → a.toNat < 0x6120_0000 →
        stBr.mach.data.dmem.get? a = st10.mach.data.dmem.get? a) := by
  have hM0 := tfInit_matches hPc hRa hSp hS0 hS1 hA0 hA1 hSig
  obtain ⟨st1, hB1, hInv1, hM1, hPr1⟩ := tfP1_sound env hInv hM0
  obtain ⟨st2, hB2, hInv2, hM2, hPr2⟩ := tfP2_sound env hInv1 hM1
  obtain ⟨stEnd, hB3, hInvEnd, hPcE, hSpE, hS0E, hS1E, hPr3⟩ := tfP3_sound env hInv2 hM2
  have hBTot := boot0StepsAvoids_trans (boot0StepsAvoids_trans hB1 hB2) hB3
  exact ⟨stEnd, ⟨hBTot.1, fun j hj sj hSj => by
      have h := hBTot.2 j hj sj hSj
      unfold tfAvoidB at h; simp only [Bool.and_eq_true, bne_iff_ne] at h; exact h⟩,
    hInvEnd, hPcE, hSpE, hS0E, hS1E,
    fun a h1 h2 => (hPr3 a h1 h2).trans ((hPr2 a h1 h2).trans (hPr1 a h1 h2))⟩

end -- public section

/-! ## Tier-0 Axiom Hygiene Guard (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_tryFrom_vexSig_avoids'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_tryFrom_vexSig_avoids

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
