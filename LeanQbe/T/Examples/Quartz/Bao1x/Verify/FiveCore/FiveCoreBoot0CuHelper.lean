/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0P2Helpers
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Reusable `Coreuser::set` Sub-Word ByteOps Bridge (`0x6000_7f74 → 0x6000_81da`, `1,280` steps)
(`FiveCoreBoot0CuHelper`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`, zero `maxRecDepth`/`maxHeartbeats`):
Executes `Coreuser::set` (`1,280` steps) cleanly when stack words `hi[3449, 3451, 3453, 3455, 3457,
3459]` (`0x611f_f5e4..0x611f_f60c`, formerly symbolic `ExtPoint A` limbs) are `FUnk`, tracking the
6 exact `SB` writes (`[5, 6, 3, 4, 7, 0]`) and 6 exact `LBU` reads (`0x6000_818a`), and exposing
`stCuLo` (`0x6000_81aa`, `a4 = 0xe000_2008`, `a0 = 1`), `stCuHi` (`0x6000_81aa`, `a4 = 0xe000_200c`,
`a0 = 5`), and `stCuEn` (`0x6000_81da`, `t0 = 0xe000_2000`) for `Sc1Erase1`, `Sc1Erase2`, &
`Erase3`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

def cuBodyCache : FCache :=
  fCachePopTree p2AvoidAll
    (.node
      (.node
        (.leaf [(0x60007f74, 16), (0x60007fa4, 16), (0x60007fd8, 16), (0x60008014, 16)])
        (.leaf [(0x60008054, 16), (0x60008094, 16), (0x600080d0, 16), (0x60008104, 16)]))
      (.node
        (.leaf [(0x60008136, 16), (0x6000816c, 16), (0x6000819e, 16), (0x600081c8, 6)])
        (.leaf [(0x60013df4, 2), (0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2),
              (0x60013eee, 3)])))
    (.leaf none)

/-- Executable `FState` driver for `Coreuser::set` body (`0x6000_7f74 → 0x6000_81da`, `1,280` steps)
independent of prior `FUnk` contents of `hi[3449, 3451, 3453, 3455, 3457, 3459]`. -/
def fRunCoreUserBody (x : BitVec 32) (s0 : FState) : Option FState := do
  -- 0..11: up to 0x6000_7f92 (`SB t3=5, 40(sp)` -> 0x611f_f5f4, hi 3453)
  let s1 ← fRun cuBodyCache x (p2FMmio none) 5 11 s0
  if !(s1.pc == 0x6000_7f92 && s1.regs.get 2 == 0x611f_f5cc && s1.regs.get 28 == 5) then none
  let s2 : FState :=
    { s1 with pc := 0x6000_7f96, dt := s1.dt + 1, sramHi := s1.sramHi.set 6 3453 FUnk }
  -- 12: 1 step (`SW 0x611f_f5f8`) protecting [0x611f_f5f4, 0x611f_f5f5)
  let (s3, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5f4 0x611f_f5f5 false 2 1 s2 []
  if !(s3.pc == 0x6000_7f98 && s3.regs.get 2 == 0x611f_f5cc && s3.regs.get 7 == 6) then none
  let s4 : FState :=
    { s3 with pc := 0x6000_7f9c, dt := s3.dt + 1, sramHi := s3.sramHi.set 6 3455 FUnk }
  -- 14..29: 15 steps protecting [0x611f_f5f4, 0x611f_f5fd)
  let (s5, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5f4 0x611f_f5fd false 5 15 s4 []
  if !(s5.pc == 0x6000_7fce && s5.regs.get 2 == 0x611f_f5cc && s5.regs.get 11 == 3) then none
  let s6 : FState :=
    { s5 with pc := 0x6000_7fd2, dt := s5.dt + 1, sramHi := s5.sramHi.set 6 3449 FUnk }
  -- 30: 1 step (`SW 0x611f_f5e8`) protecting [0x611f_f5e4, 0x611f_f5e5) AND [0x611f_f5f4,
  -- 0x611f_f5fd)
  let (s7, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f5e5 false 2 1 s6 []
  let (_, _)  ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5f4 0x611f_f5fd false 2 1 s6 []
  if !(s7.pc == 0x6000_7fd4 && s7.regs.get 2 == 0x611f_f5cc && s7.regs.get 10 == 4) then none
  let s8 : FState :=
    { s7 with pc := 0x6000_7fd8, dt := s7.dt + 1, sramHi := s7.sramHi.set 6 3451 FUnk }
  -- 32: 1 step (`SW 0x611f_f600`) protecting [0x611f_f5e4, 0x611f_f5fd)
  let (s9, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f5fd false 2 1 s8 []
  if !(s9.pc == 0x6000_7fda && s9.regs.get 2 == 0x611f_f5cc && s9.regs.get 5 == 7) then none
  let s10 : FState :=
    { s9 with pc := 0x6000_7fde, dt := s9.dt + 1, sramHi := s9.sramHi.set 6 3457 FUnk }
  -- 34: 1 step (`SW 0x611f_f608`) protecting [0x611f_f5e4, 0x611f_f605)
  let (s11, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f605 false 2 1 s10 []
  if !(s11.pc == 0x6000_7fe0 && s11.regs.get 2 == 0x611f_f5cc) then none
  let s12 : FState :=
    { s11 with pc := 0x6000_7fe4, dt := s11.dt + 1, sramHi := s11.sramHi.set 6 3459 FUnk }
  -- 36..1038: 1002 steps protecting [0x611f_f5e4, 0x611f_f610) -> stCuLo (`0x6000_81aa`)
  let (s13, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 11 1002 s12 []
  if !(s13.pc == 0x6000_81aa && s13.regs.get 14 == 0xe000_2008 && s13.regs.get 10 == 1) then none
  -- 1038..1039 (1 step -> stAfterCuLo) + 1039..1090 (51 steps -> LBU 3)
  let (s14, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 2 1 s13 []
  let (s15, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 7 51 s14 []
  if !(s15.pc == 0x6000_818a && s15.regs.get 9 == 0x611f_f5e4) then none
  let s16 : FState := { s15 with pc := 0x6000_818e, dt := s15.dt + 1, regs := s15.regs.set 8 3 }
  -- 1091..1122 (31 steps -> LBU 4)
  let (s17, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 6 31 s16 []
  if !(s17.pc == 0x6000_818a && s17.regs.get 9 == 0x611f_f5ec) then none
  let s18 : FState := { s17 with pc := 0x6000_818e, dt := s17.dt + 1, regs := s17.regs.set 8 4 }
  -- 1123..1154 (31 steps -> LBU 5)
  let (s19, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 6 31 s18 []
  if !(s19.pc == 0x6000_818a && s19.regs.get 9 == 0x611f_f5f4) then none
  let s20 : FState := { s19 with pc := 0x6000_818e, dt := s19.dt + 1, regs := s19.regs.set 8 5 }
  -- 1155..1166 (11 steps -> stCuHi `0x6000_81aa`)
  let (s21, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 5 11 s20 []
  if !(s21.pc == 0x6000_81aa && s21.regs.get 14 == 0xe000_200c && s21.regs.get 10 == 5) then none
  -- 1166..1167 (1 step -> stAfterCuHi) + 1167..1186 (19 steps -> LBU 6)
  let (s22, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 2 1 s21 []
  let (s23, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 6 19 s22 []
  if !(s23.pc == 0x6000_818a && s23.regs.get 9 == 0x611f_f5fc) then none
  let s24 : FState := { s23 with pc := 0x6000_818e, dt := s23.dt + 1, regs := s23.regs.set 8 6 }
  -- 1187..1218 (31 steps -> LBU 7)
  let (s25, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 6 31 s24 []
  if !(s25.pc == 0x6000_818a && s25.regs.get 9 == 0x611f_f604) then none
  let s26 : FState := { s25 with pc := 0x6000_818e, dt := s25.dt + 1, regs := s25.regs.set 8 7 }
  -- 1219..1250 (31 steps -> LBU 0)
  let (s27, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 6 31 s26 []
  if !(s27.pc == 0x6000_818a && s27.regs.get 9 == 0x611f_f60c) then none
  let s28 : FState := { s27 with pc := 0x6000_818e, dt := s27.dt + 1, regs := s27.regs.set 8 0 }
  -- 1251..1280 (29 steps -> stCuEn `0x6000_81da`)
  let s29 ← fRun cuBodyCache x (p2FMmio none) 6 29 s28
  if !(s29.pc == 0x6000_81da && s29.regs.get 5 == 0xe000_2000) then none
  some s29

end -- @[expose] public section

private theorem cuBodyCache_valid : FCacheValid p2AvoidAll cuBodyCache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

-- Split into Part 1 (`0..36`: 6 SBs writing `[3,4,5,6,7,0]`) and Part 2 (`36..1280`: 6 LBUs +
-- CuLo/CuHi/CuEn)
-- so every proof stays well under 180 lines!
private def cuRunPart1 (x : BitVec 32) (s0 : FState) : Option FState := do
  let s1 ← fRun cuBodyCache x (p2FMmio none) 5 11 s0
  if !(s1.pc == 0x6000_7f92 && s1.regs.get 2 == 0x611f_f5cc && s1.regs.get 28 == 5) then none
  let s2 : FState :=
    { s1 with pc := 0x6000_7f96, dt := s1.dt + 1, sramHi := s1.sramHi.set 6 3453 FUnk }
  let (s3, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5f4 0x611f_f5f5 false 2 1 s2 []
  if !(s3.pc == 0x6000_7f98 && s3.regs.get 2 == 0x611f_f5cc && s3.regs.get 7 == 6) then none
  let s4 : FState :=
    { s3 with pc := 0x6000_7f9c, dt := s3.dt + 1, sramHi := s3.sramHi.set 6 3455 FUnk }
  let (s5, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5f4 0x611f_f5fd false 5 15 s4 []
  if !(s5.pc == 0x6000_7fce && s5.regs.get 2 == 0x611f_f5cc && s5.regs.get 11 == 3) then none
  let s6 : FState :=
    { s5 with pc := 0x6000_7fd2, dt := s5.dt + 1, sramHi := s5.sramHi.set 6 3449 FUnk }
  let (s7, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f5e5 false 2 1 s6 []
  let (_, _)  ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5f4 0x611f_f5fd false 2 1 s6 []
  if !(s7.pc == 0x6000_7fd4 && s7.regs.get 2 == 0x611f_f5cc && s7.regs.get 10 == 4) then none
  let s8 : FState :=
    { s7 with pc := 0x6000_7fd8, dt := s7.dt + 1, sramHi := s7.sramHi.set 6 3451 FUnk }
  let (s9, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f5fd false 2 1 s8 []
  if !(s9.pc == 0x6000_7fda && s9.regs.get 2 == 0x611f_f5cc && s9.regs.get 5 == 7) then none
  let s10 : FState :=
    { s9 with pc := 0x6000_7fde, dt := s9.dt + 1, sramHi := s9.sramHi.set 6 3457 FUnk }
  let (s11, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f605 false 2 1 s10 []
  if !(s11.pc == 0x6000_7fe0 && s11.regs.get 2 == 0x611f_f5cc) then none
  some { s11 with pc := 0x6000_7fe4, dt := s11.dt + 1, sramHi := s11.sramHi.set 6 3459 FUnk }

private def cuRunPart2 (x : BitVec 32) (s12 : FState) : Option FState := do
  let (s13, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 11 1002 s12 []
  if !(s13.pc == 0x6000_81aa && s13.regs.get 14 == 0xe000_2008 && s13.regs.get 10 == 1) then none
  let (s14, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 2 1 s13 []
  let (s15, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 7 51 s14 []
  if !(s15.pc == 0x6000_818a && s15.regs.get 9 == 0x611f_f5e4) then none
  let s16 : FState := { s15 with pc := 0x6000_818e, dt := s15.dt + 1, regs := s15.regs.set 8 3 }
  let (s17, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 6 31 s16 []
  if !(s17.pc == 0x6000_818a && s17.regs.get 9 == 0x611f_f5ec) then none
  let s18 : FState := { s17 with pc := 0x6000_818e, dt := s17.dt + 1, regs := s17.regs.set 8 4 }
  let (s19, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 6 31 s18 []
  if !(s19.pc == 0x6000_818a && s19.regs.get 9 == 0x611f_f5f4) then none
  let s20 : FState := { s19 with pc := 0x6000_818e, dt := s19.dt + 1, regs := s19.regs.set 8 5 }
  let (s21, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 5 11 s20 []
  if !(s21.pc == 0x6000_81aa && s21.regs.get 14 == 0xe000_200c && s21.regs.get 10 == 5) then none
  let (s22, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 2 1 s21 []
  let (s23, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 6 19 s22 []
  if !(s23.pc == 0x6000_818a && s23.regs.get 9 == 0x611f_f5fc) then none
  let s24 : FState := { s23 with pc := 0x6000_818e, dt := s23.dt + 1, regs := s23.regs.set 8 6 }
  let (s25, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 6 31 s24 []
  if !(s25.pc == 0x6000_818a && s25.regs.get 9 == 0x611f_f604) then none
  let s26 : FState := { s25 with pc := 0x6000_818e, dt := s25.dt + 1, regs := s25.regs.set 8 7 }
  let (s27, _) ← fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 6 31 s26 []
  if !(s27.pc == 0x6000_818a && s27.regs.get 9 == 0x611f_f60c) then none
  let s28 : FState := { s27 with pc := 0x6000_818e, dt := s27.dt + 1, regs := s27.regs.set 8 0 }
  let s29 ← fRun cuBodyCache x (p2FMmio none) 6 29 s28
  if !(s29.pc == 0x6000_81da && s29.regs.get 5 == 0xe000_2000) then none
  some s29

private theorem cuBody_eq_bind (x : BitVec 32) (s0 : FState) :
    fRunCoreUserBody x s0 = (cuRunPart1 x s0).bind (cuRunPart2 x) := by
  unfold fRunCoreUserBody cuRunPart1 cuRunPart2
  simp only [Bind.bind, Option.bind]
  cases fRun cuBodyCache x (p2FMmio none) 5 11 s0 with
  | none => rfl
  | some s1 =>
    dsimp only; split
    · rfl
    · cases fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5f4 0x611f_f5f5 false 2 1 _ [] with
      | none => rfl
      | some p3 =>
        rcases p3 with ⟨s3, _⟩; dsimp only; split
        · rfl
        · cases fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5f4 0x611f_f5fd false 5 15 _ [] with
          | none => rfl
          | some p5 =>
            rcases p5 with ⟨s5, _⟩; dsimp only; split
            · rfl
            · cases fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f5e5 false 2 1 _
                [] with
              | none => rfl
              | some p7 =>
                rcases p7 with ⟨s7, _⟩; dsimp only
                cases fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5f4 0x611f_f5fd false 2 1 _
                  [] with
                | none => rfl
                | some _ =>
                  dsimp only; split
                  · rfl
                  · cases fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f5fd false 2 1 _
                      [] with
                    | none => rfl
                    | some p9 =>
                      rcases p9 with ⟨s9, _⟩; dsimp only; split
                      · rfl
                      · cases fRunProt cuBodyCache x
                          (p2FMmio none) 0x611f_f5e4 0x611f_f605 false 2 1 _ [] with
                        | none => rfl
                        | some p11 =>
                          rcases p11 with ⟨s11, _⟩; dsimp only; split <;> rfl

private theorem cu_not_eq_of_neg_bool {b : Bool} (h : ¬((!b) = true)) : b = true := by
  cases b; exfalso; exact h rfl; rfl

private theorem cuRunPart1_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {s0 s12 : FState} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 s0 st0)
    (hRun : cuRunPart1 x s0 = some s12) :
    ∃ st12, Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 36 st0 st12 ∧
      FiveCoreRealMemInv x st12.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st12.mach.data.dmem ∧
      Boot0NoBioMmio st0 st12 ∧
      FStateMatches t0 s12 st12 ∧
      st12.mach.data.dmem.get? 0x611f_f5e4#32 = some 3 ∧
      st12.mach.data.dmem.get? 0x611f_f5ec#32 = some 4 ∧
      st12.mach.data.dmem.get? 0x611f_f5f4#32 = some 5 ∧
      st12.mach.data.dmem.get? 0x611f_f5fc#32 = some 6 ∧
      st12.mach.data.dmem.get? 0x611f_f604#32 = some 7 ∧
      st12.mach.data.dmem.get? 0x611f_f60c#32 = some 0 := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hD1 : boot0FetchDecode 0x6000_7f92#32 = some (4, ⟨.SB .t3 ⟨.sp, .int64 40⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hD2 : boot0FetchDecode 0x6000_7f98#32 = some (4, ⟨.SB .t2 ⟨.sp, .int64 48⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hD3 : boot0FetchDecode 0x6000_7fce#32 = some (4, ⟨.SB .a1 ⟨.sp, .int64 24⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hD4 : boot0FetchDecode 0x6000_7fd4#32 = some (4, ⟨.SB .a0 ⟨.sp, .int64 32⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hD5 : boot0FetchDecode 0x6000_7fda#32 = some (4, ⟨.SB .t0 ⟨.sp, .int64 56⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hD6 : boot0FetchDecode 0x6000_7fe0#32 = some (4, ⟨.SB .x0 ⟨.sp, .int64 64⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  unfold cuRunPart1 at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h1 : fRun cuBodyCache x (p2FMmio none) 5 11 s0 with
  | none => rw [h1] at hRun; cases hRun
  | some s1 =>
    rw [h1] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRun_sound env 5 11 cuBodyCache_valid hEnv hInv hM0 h1
    split at hRun
    · cases hRun
    · rename_i hC1; have hOk1 :=
        cu_not_eq_of_neg_bool hC1; simp only [Bool.and_eq_true, beq_iff_eq] at hOk1
      have hSp1 : s1.regs.get Reg.sp.toFin.val = 0x611f_f5cc := hOk1.1.2
      have hT3_1 : s1.regs.get Reg.t3.toFin.val = 5 := hOk1.2
      have hI40 : ((40 : Int64).toBitVec.setWidth 32).toNat = 40 := rfl
      obtain ⟨st2, hB2, hInv2, hNs2, hNb2, _, hG2, _, hM2⟩ :=
        f_step_sb_sram_byte env (avoidP := fun p => p2AvoidAll p = true) 0x6000_7f92#32 .t3 .sp 40
          hD1 (by decide) hInv1 hM1 hOk1.1.1 (by rw [hSp1]; decide) (by rw [hT3_1]; decide)
            (by rw [hSp1, hI40]; decide)
      have hM2' : FStateMatches t0
        { s1 with
          pc := 0x6000_7f96, dt := s1.dt + 1,
          sramHi := s1.sramHi.set 6 3453 FUnk } st2 := by
        simpa only [hSp1, hI40, show (0x611f_f5cc + 40) % FUnk = 0x611f_f5f4 by decide,
          show ¬(0x611f_f5f4 < 0x6101_0000) by decide, show 0x611f_c000 ≤ 0x611f_f5f4 by decide,
          ↓reduceIte, show ((0x6000_7f92#32 : BitVec 32).toNat + 4) % FUnk = 0x6000_7f96 by decide,
          show (0x611f_f5f4 - 0x611f_c000) / 4 = 3453 by decide] using hM2
      cases h3 : fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5f4 0x611f_f5f5 false 2 1 _ [] with
      | none => rw [h3] at hRun; cases hRun
      | some p3 =>
        rcases p3 with ⟨s3, _⟩; rw [h3] at hRun; dsimp only at hRun
        obtain ⟨st3, _, _, hB3, hInv3, hNs3, hNb3, _, hM3, hPr3, _, _, _⟩ :=
          fRunProt_sound env 2 1 cuBodyCache_valid hEnv hInv2 hM2' h3
        split at hRun
        · cases hRun
        · rename_i hC3; have hOk3 :=
            cu_not_eq_of_neg_bool hC3; simp only [Bool.and_eq_true, beq_iff_eq] at hOk3
          have hSp3 : s3.regs.get Reg.sp.toFin.val = 0x611f_f5cc := hOk3.1.2
          have hT2_3 : s3.regs.get Reg.t2.toFin.val = 6 := hOk3.2
          have hI48 : ((48 : Int64).toBitVec.setWidth 32).toNat = 48 := rfl
          obtain ⟨st4, hB4, hInv4, hNs4, hNb4, _, hG4, hNe4, hM4⟩ :=
            f_step_sb_sram_byte env (avoidP := fun p => p2AvoidAll p =
              true) 0x6000_7f98#32 .t2 .sp 48
              hD2 (by decide) hInv3 hM3 hOk3.1.1 (by rw [hSp3]; decide) (by rw [hT2_3]; decide)
                (by rw [hSp3, hI48]; decide)
          have hM4' : FStateMatches t0
            { s3 with
              pc := 0x6000_7f9c, dt := s3.dt + 1,
              sramHi := s3.sramHi.set 6 3455 FUnk } st4 := by
            simpa only [hSp3, hI48, show (0x611f_f5cc + 48) % FUnk = 0x611f_f5fc by decide,
              show ¬(0x611f_f5fc < 0x6101_0000) by decide, show 0x611f_c000 ≤ 0x611f_f5fc by decide,
              ↓reduceIte,
                show ((0x6000_7f98#32 : BitVec 32).toNat + 4) % FUnk = 0x6000_7f9c by decide,
              show (0x611f_f5fc - 0x611f_c000) / 4 = 3455 by decide] using hM4
          cases h5 : fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5f4 0x611f_f5fd false 5 15 _
            [] with
          | none => rw [h5] at hRun; cases hRun
          | some p5 =>
            rcases p5 with ⟨s5, _⟩; rw [h5] at hRun; dsimp only at hRun
            obtain ⟨st5, _, _, hB5, hInv5, hNs5, hNb5, _, hM5, hPr5, _, _, _⟩ :=
              fRunProt_sound env 5 15 cuBodyCache_valid hEnv hInv4 hM4' h5
            split at hRun
            · cases hRun
            · rename_i hC5; have hOk5 :=
                cu_not_eq_of_neg_bool hC5; simp only [Bool.and_eq_true, beq_iff_eq] at hOk5
              have hSp5 : s5.regs.get Reg.sp.toFin.val = 0x611f_f5cc := hOk5.1.2
              have hA1_5 : s5.regs.get Reg.a1.toFin.val = 3 := hOk5.2
              have hI24 : ((24 : Int64).toBitVec.setWidth 32).toNat = 24 := rfl
              obtain ⟨st6, hB6, hInv6, hNs6, hNb6, _, hG6, hNe6, hM6⟩ :=
                f_step_sb_sram_byte env (avoidP := fun p => p2AvoidAll p =
                  true) 0x6000_7fce#32 .a1 .sp 24
                  hD3 (by decide) hInv5 hM5 hOk5.1.1 (by rw [hSp5]; decide) (by rw [hA1_5]; decide)
                    (by rw [hSp5, hI24]; decide)
              have hM6' : FStateMatches t0
                { s5 with
                  pc := 0x6000_7fd2, dt := s5.dt + 1,
                  sramHi := s5.sramHi.set 6 3449 FUnk } st6 := by
                simpa only [hSp5, hI24, show (0x611f_f5cc + 24) % FUnk = 0x611f_f5e4 by decide,
                  show ¬(0x611f_f5e4 < 0x6101_0000) by decide,
                    show 0x611f_c000 ≤ 0x611f_f5e4 by decide,
                  ↓reduceIte,
                    show ((0x6000_7fce#32 : BitVec 32).toNat + 4) % FUnk = 0x6000_7fd2 by decide,
                  show (0x611f_f5e4 - 0x611f_c000) / 4 = 3449 by decide] using hM6
              cases h7a : fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f5e5 false 2 1 _
                [] with
              | none => rw [h7a] at hRun; cases hRun
              | some p7a =>
                rcases p7a with ⟨s7, _⟩; rw [h7a] at hRun; dsimp only at hRun
                cases h7b : fRunProt cuBodyCache x
                  (p2FMmio none) 0x611f_f5f4 0x611f_f5fd false 2 1 _ [] with
                | none => rw [h7b] at hRun; cases hRun
                | some p7b =>
                  rcases p7b with ⟨_, _⟩; rw [h7b] at hRun; dsimp only at hRun
                  obtain ⟨st7, _, _, hB7, hInv7, hNs7, hNb7, _, hM7, hPr7a, _, _, _⟩ :=
                    fRunProt_sound env 2 1 cuBodyCache_valid hEnv hInv6 hM6' h7a
                  obtain ⟨st7', _, _, hB7', _, _, _, _, _, hPr7b0, _, _, _⟩ :=
                    fRunProt_sound env 2 1 cuBodyCache_valid hEnv hInv6 hM6' h7b
                  have hPr7b : ∀ a : BitVec 32, 0x611f_f5f4 ≤ a.toNat → a.toNat < 0x611f_f5fd →
                      st7.mach.data.dmem.get? a = st6.mach.data.dmem.get? a :=
                    (MmioByteSteps.deterministic hB7.1 hB7'.1) ▸ hPr7b0
                  split at hRun
                  · cases hRun
                  · rename_i hC7; have hOk7 :=
                      cu_not_eq_of_neg_bool hC7; simp only [Bool.and_eq_true, beq_iff_eq] at hOk7
                    have hSp7 : s7.regs.get Reg.sp.toFin.val = 0x611f_f5cc := hOk7.1.2
                    have hA0_7 : s7.regs.get Reg.a0.toFin.val = 4 := hOk7.2
                    have hI32 : ((32 : Int64).toBitVec.setWidth 32).toNat = 32 := rfl
                    obtain ⟨st8, hB8, hInv8, hNs8, hNb8, _, hG8, hNe8, hM8⟩ :=
                      f_step_sb_sram_byte env (avoidP := fun p => p2AvoidAll p =
                        true) 0x6000_7fd4#32 .a0 .sp 32
                        hD4 (by decide) hInv7 hM7 hOk7.1.1 (by rw [hSp7]; decide)
                          (by rw [hA0_7]; decide) (by rw [hSp7, hI32]; decide)
                    have hM8' : FStateMatches t0
                      { s7 with
                        pc := 0x6000_7fd8, dt := s7.dt + 1,
                        sramHi := s7.sramHi.set 6 3451 FUnk } st8 := by
                      simpa only [hSp7, hI32,
                        show (0x611f_f5cc + 32) % FUnk = 0x611f_f5ec by decide,
                        show ¬(0x611f_f5ec < 0x6101_0000) by decide,
                          show 0x611f_c000 ≤ 0x611f_f5ec by decide,
                        ↓reduceIte,
                          show ((0x6000_7fd4#32 : BitVec 32).toNat + 4) % FUnk =
                          0x6000_7fd8 by decide,
                        show (0x611f_f5ec - 0x611f_c000) / 4 = 3451 by decide] using hM8
                    cases h9 : fRunProt cuBodyCache x
                      (p2FMmio none) 0x611f_f5e4 0x611f_f5fd false 2 1 _ [] with
                    | none => rw [h9] at hRun; cases hRun
                    | some p9 =>
                      rcases p9 with ⟨s9, _⟩; rw [h9] at hRun; dsimp only at hRun
                      obtain ⟨st9, _, _, hB9, hInv9, hNs9, hNb9, _, hM9, hPr9, _, _, _⟩ :=
                        fRunProt_sound env 2 1 cuBodyCache_valid hEnv hInv8 hM8' h9
                      split at hRun
                      · cases hRun
                      · rename_i hC9; have hOk9 :=
                          cu_not_eq_of_neg_bool hC9; simp only [Bool.and_eq_true,
                          beq_iff_eq] at hOk9
                        have hSp9 : s9.regs.get Reg.sp.toFin.val = 0x611f_f5cc := hOk9.1.2
                        have hT0_9 : s9.regs.get Reg.t0.toFin.val = 7 := hOk9.2
                        have hI56 : ((56 : Int64).toBitVec.setWidth 32).toNat = 56 := rfl
                        obtain ⟨st10, hB10, hInv10, hNs10, hNb10, _, hG10, hNe10, hM10⟩ :=
                          f_step_sb_sram_byte env (avoidP := fun p => p2AvoidAll p =
                            true) 0x6000_7fda#32 .t0 .sp 56
                            hD5 (by decide) hInv9 hM9 hOk9.1.1 (by rw [hSp9]; decide)
                              (by rw [hT0_9]; decide) (by rw [hSp9, hI56]; decide)
                        have hM10' : FStateMatches t0
                          { s9 with
                            pc := 0x6000_7fde, dt := s9.dt + 1,
                            sramHi := s9.sramHi.set 6 3457 FUnk } st10 := by
                          simpa only [hSp9, hI56,
                            show (0x611f_f5cc + 56) % FUnk = 0x611f_f604 by decide,
                            show ¬(0x611f_f604 < 0x6101_0000) by decide,
                              show 0x611f_c000 ≤ 0x611f_f604 by decide,
                            ↓reduceIte,
                              show ((0x6000_7fda#32 : BitVec 32).toNat + 4) % FUnk =
                              0x6000_7fde by decide,
                            show (0x611f_f604 - 0x611f_c000) / 4 = 3457 by decide] using hM10
                        cases h11 : fRunProt cuBodyCache x
                          (p2FMmio none) 0x611f_f5e4 0x611f_f605 false 2 1 _ [] with
                        | none => rw [h11] at hRun; cases hRun
                        | some p11 =>
                          rcases p11 with ⟨s11, _⟩; rw [h11] at hRun; dsimp only at hRun
                          obtain ⟨st11, _, _, hB11, hInv11, hNs11, hNb11, _, hM11, hPr11, _, _,
                            _⟩ :=
                            fRunProt_sound env 2 1 cuBodyCache_valid hEnv hInv10 hM10' h11
                          split at hRun
                          · cases hRun
                          · rename_i hC11; have hOk11 :=
                              cu_not_eq_of_neg_bool hC11; simp only [Bool.and_eq_true,
                              beq_iff_eq] at hOk11
                            injection hRun with hEq12; subst hEq12
                            have hSp11 : s11.regs.get Reg.sp.toFin.val = 0x611f_f5cc := hOk11.2
                            have hX0_11 : s11.regs.get Reg.x0.toFin.val = 0 := rfl
                            have hI64 : ((64 : Int64).toBitVec.setWidth 32).toNat = 64 := rfl
                            obtain ⟨st12, hB12, hInv12, hNs12, hNb12, _, hG12, hNe12, hM12⟩ :=
                              f_step_sb_sram_byte env (avoidP := fun p => p2AvoidAll p =
                                true) 0x6000_7fe0#32 .x0 .sp 64
                                hD6 (by decide) hInv11 hM11 hOk11.1 (by rw [hSp11]; decide)
                                  (by rw [hX0_11]; decide) (by rw [hSp11, hI64]; decide)
                            have hM12' : FStateMatches t0
                              { s11 with
                                pc := 0x6000_7fe4,
                                dt := s11.dt + 1, sramHi := s11.sramHi.set 6 3459 FUnk } st12 := by
                              simpa only [hSp11, hI64,
                                show (0x611f_f5cc + 64) % FUnk = 0x611f_f60c by decide,
                                show ¬(0x611f_f60c < 0x6101_0000) by decide,
                                  show 0x611f_c000 ≤ 0x611f_f60c by decide,
                                ↓reduceIte,
                                  show ((0x6000_7fe0#32 : BitVec 32).toNat + 4) % FUnk =
                                  0x6000_7fe4 by decide,
                                show (0x611f_f60c - 0x611f_c000) / 4 = 3459 by decide] using hM12
                            have hB16 :=
                              boot0StepsAvoids_trans hB1
                              (boot0StepsAvoids_trans hB2
                              (boot0StepsAvoids_trans hB3
                              (boot0StepsAvoids_trans hB4 (boot0StepsAvoids_trans hB5 hB6))))
                            have hB712 :=
                              boot0StepsAvoids_trans hB7
                              (boot0StepsAvoids_trans hB8
                              (boot0StepsAvoids_trans hB9
                              (boot0StepsAvoids_trans hB10 (boot0StepsAvoids_trans hB11 hB12))))
                            have hNb16 :=
                              boot0NoBioMmio_trans_steps hB1.1
                              (boot0Steps_trans hB2.1
                              (boot0Steps_trans hB3.1
                              (boot0Steps_trans hB4.1 (boot0Steps_trans hB5.1 hB6.1)))) hNb1
                              (boot0NoBioMmio_trans_steps hB2.1
                                (boot0Steps_trans hB3.1
                                (boot0Steps_trans hB4.1 (boot0Steps_trans hB5.1 hB6.1))) hNb2
                                (boot0NoBioMmio_trans_steps hB3.1
                                  (boot0Steps_trans hB4.1 (boot0Steps_trans hB5.1 hB6.1)) hNb3
                                  (boot0NoBioMmio_trans_steps hB4.1 (boot0Steps_trans hB5.1 hB6.1)
                                    hNb4
                                    (boot0NoBioMmio_trans_steps hB5.1 hB6.1 hNb5 hNb6))))
                            have hNb712 :=
                              boot0NoBioMmio_trans_steps hB7.1
                              (boot0Steps_trans hB8.1
                              (boot0Steps_trans hB9.1
                              (boot0Steps_trans hB10.1 (boot0Steps_trans hB11.1 hB12.1)))) hNb7
                              (boot0NoBioMmio_trans_steps hB8.1
                                (boot0Steps_trans hB9.1
                                (boot0Steps_trans hB10.1 (boot0Steps_trans hB11.1 hB12.1))) hNb8
                                (boot0NoBioMmio_trans_steps hB9.1
                                  (boot0Steps_trans hB10.1 (boot0Steps_trans hB11.1 hB12.1)) hNb9
                                  (boot0NoBioMmio_trans_steps hB10.1
                                    (boot0Steps_trans hB11.1 hB12.1) hNb10
                                    (boot0NoBioMmio_trans_steps hB11.1 hB12.1 hNb11 hNb12))))
                            refine ⟨st12, boot0StepsAvoids_trans hB16 hB712, hInv12,
                              nonSramEq_trans hNs1
                                (nonSramEq_trans hNs2
                                (nonSramEq_trans hNs3
                                (nonSramEq_trans hNs4
                                (nonSramEq_trans hNs5
                                (nonSramEq_trans hNs6
                                (nonSramEq_trans hNs7
                                (nonSramEq_trans hNs8
                                (nonSramEq_trans hNs9
                                (nonSramEq_trans hNs10 (nonSramEq_trans hNs11 hNs12)))))))))),
                              boot0NoBioMmio_trans_steps hB16.1 hB712.1 hNb16 hNb712, hM12', ?_, ?_,
                                ?_, ?_, ?_, ?_⟩
                            · rw [hNe12 _ (by rw [hSp11, hI64]; decide),
                                hPr11 _ (by decide) (by decide),
                                  hNe10 _ (by rw [hSp9, hI56]; decide),
                                    hPr9 _ (by decide) (by decide),
                                  hNe8 _ (by rw [hSp7, hI32]; decide),
                                    hPr7a _ (by decide) (by decide)]
                              rw [hSp5, hA1_5, hI24] at hG6; exact hG6
                            · rw [hNe12 _ (by rw [hSp11, hI64]; decide),
                                hPr11 _ (by decide) (by decide),
                                  hNe10 _ (by rw [hSp9, hI56]; decide),
                                    hPr9 _ (by decide) (by decide)]
                              rw [hSp7, hA0_7, hI32] at hG8; exact hG8
                            · rw [hNe12 _ (by rw [hSp11, hI64]; decide),
                                hPr11 _ (by decide) (by decide),
                                  hNe10 _ (by rw [hSp9, hI56]; decide),
                                    hPr9 _ (by decide) (by decide),
                                  hNe8 _ (by rw [hSp7, hI32]; decide),
                                    hPr7b _ (by decide) (by decide),
                                  hNe6 _ (by rw [hSp5, hI24]; decide),
                                    hPr5 _ (by decide) (by decide),
                                  hNe4 _ (by rw [hSp3, hI48]; decide),
                                    hPr3 _ (by decide) (by decide)]
                              rw [hSp1, hT3_1, hI40] at hG2; exact hG2
                            · rw [hNe12 _ (by rw [hSp11, hI64]; decide),
                                hPr11 _ (by decide) (by decide),
                                  hNe10 _ (by rw [hSp9, hI56]; decide),
                                    hPr9 _ (by decide) (by decide),
                                  hNe8 _ (by rw [hSp7, hI32]; decide),
                                    hPr7b _ (by decide) (by decide),
                                  hNe6 _ (by rw [hSp5, hI24]; decide),
                                    hPr5 _ (by decide) (by decide)]
                              rw [hSp3, hT2_3, hI48] at hG4; exact hG4
                            · rw [hNe12 _ (by rw [hSp11, hI64]; decide),
                                hPr11 _ (by decide) (by decide)]
                              rw [hSp9, hT0_9, hI56] at hG10; exact hG10
                            · rw [hSp11, hX0_11, hI64] at hG12; exact hG12

private theorem cuRunPart2_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {s12 s29 : FState} {st12 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st12.mach.data.dmem)
    (hM12 : FStateMatches t0 s12 st12)
    (hE4 : st12.mach.data.dmem.get? 0x611f_f5e4#32 = some 3)
    (hEC : st12.mach.data.dmem.get? 0x611f_f5ec#32 = some 4)
    (hF4 : st12.mach.data.dmem.get? 0x611f_f5f4#32 = some 5)
    (hFC : st12.mach.data.dmem.get? 0x611f_f5fc#32 = some 6)
    (h04 : st12.mach.data.dmem.get? 0x611f_f604#32 = some 7)
    (h0C : st12.mach.data.dmem.get? 0x611f_f60c#32 = some 0)
    (hRun : cuRunPart2 x s12 = some s29) :
    ∃ stCuLo stAfterCuLo stCuHi stAfterCuHi stCuEn,
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1002 st12 stCuLo ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1 stCuLo stAfterCuLo ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 127 stAfterCuLo stCuHi ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1 stCuHi stAfterCuHi ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 113 stAfterCuHi stCuEn ∧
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
      NonSramEq st12.mach.data.dmem stCuEn.mach.data.dmem ∧
      Boot0NoBioMmio st12 stCuEn ∧
      FStateMatches t0 s29 stCuEn := by
  have hEnv := p2FMmio_none_agrees env t0 hNd
  have hDLbu : boot0FetchDecode 0x6000_818a#32 = some (4, ⟨.LBU .s0 ⟨.s1, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hI0 : ((0 : Int64).toBitVec.setWidth 32).toNat = 0 := rfl
  have hPc8e : ((0x6000_818a#32 : BitVec 32).toNat + 4) % FUnk = 0x6000_818e := by decide
  have hS0Idx : Reg.s0.toFin.val = 8 := by decide
  unfold cuRunPart2 at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases h13 : fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 11 1002 s12
    [] with
  | none => rw [h13] at hRun; cases hRun
  | some p13 =>
    rcases p13 with ⟨s13, _⟩; rw [h13] at hRun; dsimp only at hRun
    obtain ⟨st13, _, _, hB13, hInv13, hNs13, hNb13, _, hM13, hPr13, _, _, _⟩ :=
      fRunProt_sound env 11 1002 cuBodyCache_valid hEnv hInv hM12 h13
    split at hRun
    · cases hRun
    · rename_i hC13; have hOk13 :=
        cu_not_eq_of_neg_bool hC13; simp only [Bool.and_eq_true, beq_iff_eq] at hOk13
      cases h14 : fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 2 1 s13
        [] with
      | none => rw [h14] at hRun; cases hRun
      | some p14 =>
        rcases p14 with ⟨s14, _⟩; rw [h14] at hRun; dsimp only at hRun
        obtain ⟨st14, _, _, hB14, hInv14, hNs14, hNb14, _, hM14, hPr14, _, _, _⟩ :=
          fRunProt_sound env 2 1 cuBodyCache_valid hEnv hInv13 hM13 h14
        cases h15 : fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 7 51 s14
          [] with
        | none => rw [h15] at hRun; cases hRun
        | some p15 =>
          rcases p15 with ⟨s15, _⟩; rw [h15] at hRun; dsimp only at hRun
          obtain ⟨st15, _, _, hB15, hInv15, hNs15, hNb15, _, hM15, hPr15, _, _, _⟩ :=
            fRunProt_sound env 7 51 cuBodyCache_valid hEnv hInv14 hM14 h15
          split at hRun
          · cases hRun
          · rename_i hC15; have hOk15 :=
              cu_not_eq_of_neg_bool hC15; simp only [Bool.and_eq_true, beq_iff_eq] at hOk15
            have hS1_15 : s15.regs.get Reg.s1.toFin.val = 0x611f_f5e4 := hOk15.2
            have hG15 : st15.mach.data.dmem.get? 0x611f_f5e4#32 = some 3 := by
              rw [hPr15 _ (by decide) (by decide), hPr14 _ (by decide) (by decide),
                hPr13 _ (by decide) (by decide)]; exact hE4
            obtain ⟨st16, hB16, hDm16, hInv16, hNs16, hNb16, _, hM16⟩ :=
              f_step_lbu_sram_byte env (avoidP := fun p => p2AvoidAll p =
                true) 0x6000_818a#32 .s0 .s1 0 3
                hDLbu (by decide) hInv15 hM15 hOk15.1 (by rw [hS1_15]; decide) (by
                  rw [hS1_15,
                  hI0]; exact hG15)
            have hM16' : FStateMatches t0
              { s15 with
                pc := 0x6000_818e, dt := s15.dt + 1,
                regs := s15.regs.set 8 3 } st16 := by
              simpa only [hPc8e, hS0Idx, show (3 : UInt8).toNat = 3 by decide] using hM16
            cases h17 : fRunProt cuBodyCache x (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 6 31 _
              [] with
            | none => rw [h17] at hRun; cases hRun
            | some p17 =>
              rcases p17 with ⟨s17, _⟩; rw [h17] at hRun; dsimp only at hRun
              obtain ⟨st17, _, _, hB17, hInv17, hNs17, hNb17, _, hM17, hPr17, _, _, _⟩ :=
                fRunProt_sound env 6 31 cuBodyCache_valid hEnv hInv16 hM16' h17
              split at hRun
              · cases hRun
              · rename_i hC17; have hOk17 :=
                  cu_not_eq_of_neg_bool hC17; simp only [Bool.and_eq_true, beq_iff_eq] at hOk17
                have hS1_17 : s17.regs.get Reg.s1.toFin.val = 0x611f_f5ec := hOk17.2
                have hG17 : st17.mach.data.dmem.get? 0x611f_f5ec#32 = some 4 := by
                  rw [hPr17 _ (by decide) (by decide), hDm16, hPr15 _ (by decide) (by decide),
                    hPr14 _ (by decide) (by decide), hPr13 _ (by decide) (by decide)]; exact hEC
                obtain ⟨st18, hB18, hDm18, hInv18, hNs18, hNb18, _, hM18⟩ :=
                  f_step_lbu_sram_byte env (avoidP := fun p => p2AvoidAll p =
                    true) 0x6000_818a#32 .s0 .s1 0 4
                    hDLbu (by decide) hInv17 hM17 hOk17.1 (by rw [hS1_17]; decide) (by
                      rw [hS1_17,
                      hI0]; exact hG17)
                have hM18' : FStateMatches t0
                  { s17 with
                    pc := 0x6000_818e, dt := s17.dt + 1,
                    regs := s17.regs.set 8 4 } st18 := by
                  simpa only [hPc8e, hS0Idx, show (4 : UInt8).toNat = 4 by decide] using hM18
                cases h19 : fRunProt cuBodyCache x
                  (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 6 31 _ [] with
                | none => rw [h19] at hRun; cases hRun
                | some p19 =>
                  rcases p19 with ⟨s19, _⟩; rw [h19] at hRun; dsimp only at hRun
                  obtain ⟨st19, _, _, hB19, hInv19, hNs19, hNb19, _, hM19, hPr19, _, _, _⟩ :=
                    fRunProt_sound env 6 31 cuBodyCache_valid hEnv hInv18 hM18' h19
                  split at hRun
                  · cases hRun
                  · rename_i hC19; have hOk19 :=
                      cu_not_eq_of_neg_bool hC19; simp only [Bool.and_eq_true, beq_iff_eq] at hOk19
                    have hS1_19 : s19.regs.get Reg.s1.toFin.val = 0x611f_f5f4 := hOk19.2
                    have hG19 : st19.mach.data.dmem.get? 0x611f_f5f4#32 = some 5 := by
                      rw [hPr19 _ (by decide) (by decide), hDm18, hPr17 _ (by decide) (by decide),
                        hDm16,
                          hPr15 _ (by decide) (by decide), hPr14 _ (by decide) (by decide),
                            hPr13 _ (by decide) (by decide)]; exact hF4
                    obtain ⟨st20, hB20, hDm20, hInv20, hNs20, hNb20, _, hM20⟩ :=
                      f_step_lbu_sram_byte env (avoidP := fun p => p2AvoidAll p =
                        true) 0x6000_818a#32 .s0 .s1 0 5
                        hDLbu (by decide) hInv19 hM19 hOk19.1 (by rw [hS1_19]; decide)
                          (by rw [hS1_19, hI0]; exact hG19)
                    have hM20' : FStateMatches t0
                      { s19 with
                        pc := 0x6000_818e, dt := s19.dt + 1,
                        regs := s19.regs.set 8 5 } st20 := by
                      simpa only [hPc8e, hS0Idx, show (5 : UInt8).toNat = 5 by decide] using hM20
                    cases h21 : fRunProt cuBodyCache x
                      (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 5 11 _ [] with
                    | none => rw [h21] at hRun; cases hRun
                    | some p21 =>
                      rcases p21 with ⟨s21, _⟩; rw [h21] at hRun; dsimp only at hRun
                      obtain ⟨st21, _, _, hB21, hInv21, hNs21, hNb21, _, hM21, hPr21, _, _, _⟩ :=
                        fRunProt_sound env 5 11 cuBodyCache_valid hEnv hInv20 hM20' h21
                      split at hRun
                      · cases hRun
                      · rename_i hC21; have hOk21 :=
                          cu_not_eq_of_neg_bool hC21; simp only [Bool.and_eq_true,
                          beq_iff_eq] at hOk21
                        cases h22 : fRunProt cuBodyCache x
                          (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 2 1 s21 [] with
                        | none => rw [h22] at hRun; cases hRun
                        | some p22 =>
                          rcases p22 with ⟨s22, _⟩; rw [h22] at hRun; dsimp only at hRun
                          obtain ⟨st22, _, _, hB22, hInv22, hNs22, hNb22, _, hM22, hPr22, _, _,
                            _⟩ :=
                            fRunProt_sound env 2 1 cuBodyCache_valid hEnv hInv21 hM21 h22
                          cases h23 : fRunProt cuBodyCache x
                            (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 6 19 s22 [] with
                          | none => rw [h23] at hRun; cases hRun
                          | some p23 =>
                            rcases p23 with ⟨s23, _⟩; rw [h23] at hRun; dsimp only at hRun
                            obtain ⟨st23, _, _, hB23, hInv23, hNs23, hNb23, _, hM23, hPr23, _, _,
                              _⟩ :=
                              fRunProt_sound env 6 19 cuBodyCache_valid hEnv hInv22 hM22 h23
                            split at hRun
                            · cases hRun
                            · rename_i hC23; have hOk23 :=
                                cu_not_eq_of_neg_bool hC23; simp only [Bool.and_eq_true,
                                beq_iff_eq] at hOk23
                              have hS1_23 : s23.regs.get Reg.s1.toFin.val = 0x611f_f5fc := hOk23.2
                              have hG23 : st23.mach.data.dmem.get? 0x611f_f5fc#32 = some 6 := by
                                rw [hPr23 _ (by decide) (by decide),
                                  hPr22 _ (by decide) (by decide), hPr21 _ (by decide) (by decide),
                                    hDm20, hPr19 _ (by decide) (by decide), hDm18,
                                      hPr17 _ (by decide) (by decide), hDm16,
                                    hPr15 _ (by decide) (by decide),
                                      hPr14 _ (by decide) (by decide),
                                      hPr13 _ (by decide) (by decide)]; exact hFC
                              obtain ⟨st24, hB24, hDm24, hInv24, hNs24, hNb24, _, hM24⟩ :=
                                f_step_lbu_sram_byte env (avoidP := fun p => p2AvoidAll p =
                                  true) 0x6000_818a#32 .s0 .s1 0 6
                                  hDLbu (by decide) hInv23 hM23 hOk23.1 (by rw [hS1_23]; decide)
                                    (by rw [hS1_23, hI0]; exact hG23)
                              have hM24' : FStateMatches t0
                                { s23 with
                                  pc := 0x6000_818e,
                                  dt := s23.dt + 1, regs := s23.regs.set 8 6 } st24 := by
                                simpa only [hPc8e, hS0Idx,
                                  show (6 : UInt8).toNat = 6 by decide] using hM24
                              cases h25 : fRunProt cuBodyCache x
                                (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 6 31 _ [] with
                              | none => rw [h25] at hRun; cases hRun
                              | some p25 =>
                                rcases p25 with ⟨s25, _⟩; rw [h25] at hRun; dsimp only at hRun
                                obtain ⟨st25, _, _, hB25, hInv25, hNs25, hNb25, _, hM25, hPr25, _,
                                  _, _⟩ :=
                                  fRunProt_sound env 6 31 cuBodyCache_valid hEnv hInv24 hM24' h25
                                split at hRun
                                · cases hRun
                                · rename_i hC25; have hOk25 :=
                                    cu_not_eq_of_neg_bool hC25; simp only [Bool.and_eq_true,
                                    beq_iff_eq] at hOk25
                                  have hS1_25 : s25.regs.get Reg.s1.toFin.val = 0x611f_f604 :=
                                    hOk25.2
                                  have hG25 : st25.mach.data.dmem.get? 0x611f_f604#32 = some 7 := by
                                    rw [hPr25 _ (by decide) (by decide), hDm24,
                                      hPr23 _ (by decide) (by decide),
                                      hPr22 _ (by decide) (by decide),
                                        hPr21 _ (by decide) (by decide), hDm20,
                                          hPr19 _ (by decide) (by decide), hDm18,
                                        hPr17 _ (by decide) (by decide), hDm16,
                                          hPr15 _ (by decide) (by decide),
                                        hPr14 _ (by decide) (by decide),
                                          hPr13 _ (by decide) (by decide)]; exact h04
                                  obtain ⟨st26, hB26, hDm26, hInv26, hNs26, hNb26, _, hM26⟩ :=
                                    f_step_lbu_sram_byte env (avoidP := fun p => p2AvoidAll p =
                                      true) 0x6000_818a#32 .s0 .s1 0 7
                                      hDLbu (by decide) hInv25 hM25 hOk25.1 (by rw [hS1_25]; decide)
                                        (by rw [hS1_25, hI0]; exact hG25)
                                  have hM26' : FStateMatches t0
                                    { s25 with
                                      pc := 0x6000_818e,
                                      dt := s25.dt + 1, regs := s25.regs.set 8 7 } st26 := by
                                    simpa only [hPc8e, hS0Idx,
                                      show (7 : UInt8).toNat = 7 by decide] using hM26
                                  cases h27 : fRunProt cuBodyCache x
                                    (p2FMmio none) 0x611f_f5e4 0x611f_f610 false 6 31 _ [] with
                                  | none => rw [h27] at hRun; cases hRun
                                  | some p27 =>
                                    rcases p27 with ⟨s27, _⟩; rw [h27] at hRun; dsimp only at hRun
                                    obtain ⟨st27, _, _, hB27, hInv27, hNs27, hNb27, _, hM27, hPr27,
                                      _, _, _⟩ :=
                                      fRunProt_sound env 6 31 cuBodyCache_valid hEnv hInv26 hM26'
                                        h27
                                    split at hRun
                                    · cases hRun
                                    · rename_i hC27; have hOk27 :=
                                        cu_not_eq_of_neg_bool hC27; simp only [Bool.and_eq_true,
                                        beq_iff_eq] at hOk27
                                      have hS1_27 : s27.regs.get Reg.s1.toFin.val = 0x611f_f60c :=
                                        hOk27.2
                                      have hG27 : st27.mach.data.dmem.get? 0x611f_f60c#32 =
                                        some 0 := by
                                        rw [hPr27 _ (by decide) (by decide), hDm26,
                                          hPr25 _ (by decide) (by decide), hDm24,
                                            hPr23 _ (by decide) (by decide),
                                              hPr22 _ (by decide) (by decide),
                                              hPr21 _ (by decide) (by decide),
                                            hDm20, hPr19 _ (by decide) (by decide), hDm18,
                                              hPr17 _ (by decide) (by decide),
                                            hDm16, hPr15 _ (by decide) (by decide),
                                              hPr14 _ (by decide) (by decide),
                                              hPr13 _ (by decide) (by decide)]; exact h0C
                                      obtain ⟨st28, hB28, _, hInv28, hNs28, hNb28, _, hM28⟩ :=
                                        f_step_lbu_sram_byte env (avoidP := fun p => p2AvoidAll p =
                                          true) 0x6000_818a#32 .s0 .s1 0 0
                                          hDLbu (by decide) hInv27 hM27 hOk27.1
                                            (by rw [hS1_27]; decide) (by
                                            rw [hS1_27,
                                            hI0]; exact hG27)
                                      have hM28' : FStateMatches t0
                                        { s27 with
                                          pc := 0x6000_818e,
                                          dt := s27.dt + 1, regs := s27.regs.set 8 0 } st28 := by
                                        simpa only [hPc8e, hS0Idx,
                                          show (0 : UInt8).toNat = 0 by decide] using hM28
                                      cases h29 : fRun cuBodyCache x (p2FMmio none) 6 29 _ with
                                      | none => rw [h29] at hRun; cases hRun
                                      | some s29' =>
                                        rw [h29] at hRun; dsimp only at hRun
                                        split at hRun
                                        · cases hRun
                                        · rename_i hC29; have hOk29 :=
                                            cu_not_eq_of_neg_bool hC29; simp only [Bool.and_eq_true,
                                            beq_iff_eq] at hOk29
                                          injection hRun with hEq29; subst hEq29
                                          obtain ⟨st29, hB29, hInv29, hNs29, hNb29, _, hM29⟩ :=
                                            fRun_sound env 6 29 cuBodyCache_valid hEnv hInv28 hM28'
                                              h29
                                          have hBLoToHi :=
                                            boot0StepsAvoids_trans hB15
                                            (boot0StepsAvoids_trans hB16
                                            (boot0StepsAvoids_trans hB17
                                            (boot0StepsAvoids_trans hB18
                                            (boot0StepsAvoids_trans hB19
                                            (boot0StepsAvoids_trans hB20 hB21)))))
                                          have hBHiToEn :=
                                            boot0StepsAvoids_trans hB23
                                            (boot0StepsAvoids_trans hB24
                                            (boot0StepsAvoids_trans hB25
                                            (boot0StepsAvoids_trans hB26
                                            (boot0StepsAvoids_trans hB27
                                            (boot0StepsAvoids_trans hB28 hB29)))))
                                          have hNb1521 :=
                                            boot0NoBioMmio_trans_steps hB15.1
                                            (boot0Steps_trans hB16.1
                                            (boot0Steps_trans hB17.1
                                            (boot0Steps_trans hB18.1
                                            (boot0Steps_trans hB19.1
                                            (boot0Steps_trans hB20.1 hB21.1))))) hNb15
                                            (boot0NoBioMmio_trans_steps hB16.1
                                              (boot0Steps_trans hB17.1
                                              (boot0Steps_trans hB18.1
                                              (boot0Steps_trans hB19.1
                                              (boot0Steps_trans hB20.1 hB21.1)))) hNb16
                                              (boot0NoBioMmio_trans_steps hB17.1
                                                (boot0Steps_trans hB18.1
                                                (boot0Steps_trans hB19.1
                                                (boot0Steps_trans hB20.1 hB21.1))) hNb17
                                                (boot0NoBioMmio_trans_steps hB18.1
                                                  (boot0Steps_trans hB19.1
                                                  (boot0Steps_trans hB20.1 hB21.1)) hNb18
                                                  (boot0NoBioMmio_trans_steps hB19.1
                                                    (boot0Steps_trans hB20.1 hB21.1) hNb19
                                                    (boot0NoBioMmio_trans_steps hB20.1 hB21.1 hNb20
                                                      hNb21)))))
                                          have hNb2329 :=
                                            boot0NoBioMmio_trans_steps hB23.1
                                            (boot0Steps_trans hB24.1
                                            (boot0Steps_trans hB25.1
                                            (boot0Steps_trans hB26.1
                                            (boot0Steps_trans hB27.1
                                            (boot0Steps_trans hB28.1 hB29.1))))) hNb23
                                            (boot0NoBioMmio_trans_steps hB24.1
                                              (boot0Steps_trans hB25.1
                                              (boot0Steps_trans hB26.1
                                              (boot0Steps_trans hB27.1
                                              (boot0Steps_trans hB28.1 hB29.1)))) hNb24
                                              (boot0NoBioMmio_trans_steps hB25.1
                                                (boot0Steps_trans hB26.1
                                                (boot0Steps_trans hB27.1
                                                (boot0Steps_trans hB28.1 hB29.1))) hNb25
                                                (boot0NoBioMmio_trans_steps hB26.1
                                                  (boot0Steps_trans hB27.1
                                                  (boot0Steps_trans hB28.1 hB29.1)) hNb26
                                                  (boot0NoBioMmio_trans_steps hB27.1
                                                    (boot0Steps_trans hB28.1 hB29.1) hNb27
                                                    (boot0NoBioMmio_trans_steps hB28.1 hB29.1 hNb28
                                                      hNb29)))))
                                          have hNbAll :=
                                            boot0NoBioMmio_trans_steps hB13.1
                                            (boot0Steps_trans hB14.1
                                            (boot0Steps_trans hBLoToHi.1
                                            (boot0Steps_trans hB22.1 hBHiToEn.1))) hNb13
                                            (boot0NoBioMmio_trans_steps hB14.1
                                              (boot0Steps_trans hBLoToHi.1
                                              (boot0Steps_trans hB22.1 hBHiToEn.1)) hNb14
                                              (boot0NoBioMmio_trans_steps hBLoToHi.1
                                                (boot0Steps_trans hB22.1 hBHiToEn.1) hNb1521
                                                (boot0NoBioMmio_trans_steps hB22.1 hBHiToEn.1 hNb22
                                                  hNb2329)))
                                          refine ⟨st13, st14, st21, st22, st29, hB13, hB14,
                                            hBLoToHi, hB22, hBHiToEn,
                                            hInv13.1, by rw [hM13.2.1, hOk13.1.1],
                                            by
                                              have := hM13.2.2.2.1 .a4 (by
                                                change s13.regs.get 14 < FUnk; rw [hOk13.1.2]
                                                decide)
                                              change _ = BitVec.ofNat 32 (s13.regs.get 14) at this
                                              rw [hOk13.1.2] at this; exact this,
                                            by
                                              have := hM13.2.2.2.1 .a0 (by
                                                change s13.regs.get 10 < FUnk; rw [hOk13.2]
                                                decide)
                                              change _ = BitVec.ofNat 32 (s13.regs.get 10) at this
                                              rw [hOk13.2] at this; exact this,
                                            hInv21.1, by rw [hM21.2.1, hOk21.1.1],
                                            by
                                              have := hM21.2.2.2.1 .a4 (by
                                                change s21.regs.get 14 < FUnk; rw [hOk21.1.2]
                                                decide)
                                              change _ = BitVec.ofNat 32 (s21.regs.get 14) at this
                                              rw [hOk21.1.2] at this; exact this,
                                            by
                                              have := hM21.2.2.2.1 .a0 (by
                                                change s21.regs.get 10 < FUnk; rw [hOk21.2]
                                                decide)
                                              change _ = BitVec.ofNat 32 (s21.regs.get 10) at this
                                              rw [hOk21.2] at this; exact this,
                                            hInv29.1, by rw [hM29.2.1, hOk29.1],
                                            by
                                              have := hM29.2.2.2.1 .t0 (by
                                                change s29'.regs.get 5 < FUnk; rw [hOk29.2]
                                                decide)
                                              change _ = BitVec.ofNat 32 (s29'.regs.get 5) at this
                                              rw [hOk29.2] at this; exact this,
                                            hInv29,
                                            nonSramEq_trans hNs13
                                              (nonSramEq_trans hNs14
                                              (nonSramEq_trans hNs15
                                              (nonSramEq_trans hNs16
                                              (nonSramEq_trans hNs17
                                              (nonSramEq_trans hNs18
                                              (nonSramEq_trans hNs19
                                              (nonSramEq_trans hNs20
                                              (nonSramEq_trans hNs21
                                              (nonSramEq_trans hNs22
                                              (nonSramEq_trans hNs23
                                              (nonSramEq_trans hNs24
                                              (nonSramEq_trans hNs25
                                              (nonSramEq_trans hNs26
                                              (nonSramEq_trans hNs27
                                              (nonSramEq_trans hNs28 hNs29))))))))))))))),
                                            hNbAll, hM29⟩

public section

/-- **Reusable `Coreuser::set` Soundness (`0x6000_7f74 → 0x6000_81da`, `1,280` steps, `<= std3`):**
-/
theorem fRunCoreUserBody_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {s0 sEnd : FState} {st0 : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches t0 s0 st0)
    (hRun : fRunCoreUserBody x s0 = some sEnd) :
    ∃ stCuLo stAfterCuLo stCuHi stAfterCuHi stCuEn,
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1038 st0 stCuLo ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1 stCuLo stAfterCuLo ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 127 stAfterCuLo stCuHi ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1 stCuHi stAfterCuHi ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 113 stAfterCuHi stCuEn ∧
      Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 1280 st0 stCuEn ∧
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
      FStateMatches t0 sEnd stCuEn := by
  rw [cuBody_eq_bind] at hRun
  cases h1 : cuRunPart1 x s0 with
  | none => rw [h1] at hRun; cases hRun
  | some s12 =>
    rw [h1] at hRun; dsimp only [Option.bind] at hRun
    obtain ⟨st12, hB1, hInv1, hNs1, hNb1, hM1, hE4, hEC, hF4, hFC, h04, h0C⟩ :=
      cuRunPart1_sound env hNd hInv hM0 h1
    obtain ⟨stCuLo, stAfterCuLo, stCuHi, stAfterCuHi, stCuEn,
      hB2a, hB2b, hB2c, hB2d, hB2e, hLayLo, hPcLo, hA4Lo, hA0Lo,
      hLayHi, hPcHi, hA4Hi, hA0Hi, hLayEn, hPcEn, hT0En, hInv2, hNs2, hNb2, hM2⟩ :=
      cuRunPart2_sound env hNd hInv1 hM1 hE4 hEC hF4 hFC h04 h0C hRun
    have hB2 :=
      boot0StepsAvoids_trans hB2a
      (boot0StepsAvoids_trans hB2b (boot0StepsAvoids_trans hB2c (boot0StepsAvoids_trans hB2d hB2e)))
    exact ⟨stCuLo, stAfterCuLo, stCuHi, stAfterCuHi, stCuEn,
      boot0StepsAvoids_trans hB1 hB2a, hB2b, hB2c, hB2d, hB2e,
      boot0StepsAvoids_trans hB1 hB2, hLayLo, hPcLo, hA4Lo, hA0Lo,
      hLayHi, hPcHi, hA4Hi, hA0Hi, hLayEn, hPcEn, hT0En,
      hInv2, nonSramEq_trans hNs1 hNs2, boot0NoBioMmio_trans_steps hB1.1 hB2.1 hNb1 hNb2, hM2⟩

end -- public section

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fRunCoreUserBody_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fRunCoreUserBody_sound

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
