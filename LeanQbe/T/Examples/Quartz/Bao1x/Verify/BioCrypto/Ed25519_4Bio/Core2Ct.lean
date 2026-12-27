/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core2Madd

/-!
# Core 2 Witness, Full IO Trace & RTL-Cycle-Balanced CT (`Ed25519_4Bio.Core2Ct`)

End-to-end zero-Kraken-TCB `CoreIoExec 2` specification for `ed25519_4core_c2` from reset
(`pc = 0x0000`) to `.Lc2_done` (`pc = 0x0e94`, `CoreEndState 2`), proving:
1. Exact functional output `encode(R)` pushed to host `FIFO2` and 1 cycle-count word to `FIFO3`.
2. **Strict PC-uniformity** on all non-`c2_madd` phases (odd-adjust, `pt_dbl`, SafeGCD 20 rounds,
   Phase 5 freeze/cswap/pack).
3. **Exact RTL-cycle-balanced timing constant-time** across the entire Core 2 execution
   (`c2_madd`'s `360 + 3 == 363` balanced `bltz a4`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio (p25519Words)

@[expose] public section

/-! ## 1. Core 2 Witness, Exact IO Trace & Timing-CT Theorems -/

/-- One iteration (`j = 20..0`) of Core 2's main `2×6`-comb loop (`pt_dbl + madd_hi + madd_lo`). -/
structure Core2CombRound where
  dblGneg : List (BitVec 32)
  hiC : List (BitVec 32)
  loC : List (BitVec 32)

/-- All 3 field-element word lists in a `Core2CombRound` have length 8. -/
def Core2CombRound.Valid (r : Core2CombRound) : Prop :=
  r.dblGneg.length = 8 ∧ r.hiC.length = 8 ∧ r.loC.length = 8

/-- Complete FIFO-input witness for one full run of Core 2 (`ed25519_4core_c2`). -/
structure Core2Witness where
  rWords : List (BitVec 32)
  initLoC : List (BitVec 32)
  combRounds : List Core2CombRound
  sgF0G0 : List (BitVec 32 × BitVec 32)
  fSign : BitVec 32
  dFinal : List (BitVec 32)
  xRaw : List (BitVec 32)
  yRaw : List (BitVec 32)

/-- Well-formedness of a `Core2Witness` (exact word/round counts). -/
def Core2Witness.Valid (w : Core2Witness) : Prop :=
  w.rWords.length = 8 ∧ w.initLoC.length = 8 ∧ w.combRounds.length = 21 ∧
  (∀ r ∈ w.combRounds, r.Valid) ∧ w.sgF0G0.length = 19 ∧
  w.dFinal.length = 8 ∧ w.xRaw.length = 8 ∧ w.yRaw.length = 8

/-- BitVec model of Core 2's constant-time odd-adjust loop (`k = r + (r%2==0 ? L : 0)`). -/
def c2OddAddLoop (mask : BitVec 32) :
    List (BitVec 32) → List (BitVec 32) → BitVec 32 → List (BitVec 32) × BitVec 32
  | [], _, cin => ([], cin)
  | r :: rs, l :: ls, cin =>
    let lm := l &&& mask
    let s1 := r + lm
    let c1 : BitVec 32 := if s1.ult lm then 1#32 else 0#32
    let s2 := s1 + cin
    let c2 : BitVec 32 := if s2.ult cin then 1#32 else 0#32
    let recRes := c2OddAddLoop mask rs ls (c1 + c2)
    (s2 :: recRes.1, recRes.2)
  | _, [], cin => ([], cin)

/-- BitVec model of Core 2's 9-word `b[0..8] = (k >> 1) | (128 << 256)` table. -/
def c2BuildCombWords (rWords : List (BitVec 32)) : List (BitVec 32) :=
  let mask := (rWords.getD 0 0#32 &&& 1#32) + 0xffffffff#32
  let (kWords, carry) := c2OddAddLoop mask rWords c2ConstLWords 0#32
  match kWords with
  | [k0, k1, k2, k3, k4, k5, k6, k7] =>
    [(k0.ushiftRight 1) ||| (k1 <<< 31),
     (k1.ushiftRight 1) ||| (k2 <<< 31),
     (k2.ushiftRight 1) ||| (k3 <<< 31),
     (k3.ushiftRight 1) ||| (k4 <<< 31),
     (k4.ushiftRight 1) ||| (k5 <<< 31),
     (k5.ushiftRight 1) ||| (k6 <<< 31),
     (k6.ushiftRight 1) ||| (k7 <<< 31),
     (k7.ushiftRight 1) ||| (carry <<< 31),
     128#32]
  | _ => []

/-- Single-pass top-bit fold of `Z` (`0xd74..0xd98`) producing `Z_folded` (`< 2^255`). -/
def c2FoldZ (zVals : List (BitVec 32)) : List (BitVec 32) :=
  match zVals with
  | [z0, z1, z2, z3, z4, z5, z6, z7] =>
    let cin := z7.sshiftRight 31 &&& 19#32
    let z7' := (z7 <<< 1).ushiftRight 1
    (freezePass1 [z0, z1, z2, z3, z4, z5, z6, z7'] cin).1
  | _ => []

/-- One SWAR 30-step (`is10 = false`) or 20-step (`is10 = true`) combined matrix step on Core 2. -/
def c2SwarRoundMat (is10 : Bool) (m f0 g0 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let k := if is10 then 10 else 15
  let h1 := divstepsSwarHalf k m f0 g0
  let h2 := divstepsSwarHalf k h1.m h1.f0 h1.g0
  let u := h2.u * h1.u + h2.v * h1.q
  let v := h2.u * h1.v + h2.v * h1.r
  let q := h2.q * h1.u + h2.r * h1.q
  let r := h2.q * h1.v + h2.r * h1.r
  (h2.m, h2.f0, h2.g0, u, v, q, r)

/-- Exact Phase 1 init trace (`0x0000 -> 0x0d2c`) + resulting `Z_21`. -/
noncomputable def c2Phase1InitTr (w : Core2Witness) :
    List (BitVec 32 × BioIoOp) × List (BitVec 32) :=
  let bs := c2BuildCombWords w.rWords
  let cmdHi21 := c2CmdOfWords bs 1 21
  let cmdLo21 := c2CmdOfWords bs 0 21
  let negLo21 := c2CmdNeg bs 0 21
  let z4 : List (BitVec 32) := [4#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32]
  let d21 := pfDbl8 z4
  let f21 := if negLo21 then pfAdd8 d21 w.initLoC else pfSub8 d21 w.initLoC
  let g21 := if negLo21 then pfSub8 d21 w.initLoC else pfAdd8 d21 w.initLoC
  let z21 := reduce512_8 (win4Mul16 f21 g21)
  let oddLoop := (List.replicate 8 [0xca6, 0xca8, 0xcaa, 0xcac, 0xcb0, 0xcb4, 0xcb6, 0xcba,
    0xcbe, 0xcc0, 0xcc2, 0xcc4, 0xcc6]).flatten
  let shrLoop := (List.replicate 7 [0xccc, 0xcce, 0xcd0, 0xcd2, 0xcd4, 0xcd6, 0xcd8,
    0xcda, 0xcdc]).flatten
  let z4Loop := (List.replicate 8 [0xd04, 0xd08, 0xd0a, 0xd0c]).flatten
  let tr : List (BitVec 32 × BioIoOp) :=
    [(0x0#32, BioIoOp.pure), (0x4#32, .pure), (0xc84#32, .pure), (0xc88#32, .readClk),
     (0xc8a#32, .pure), (0xc8c#32, .pure), (0xc8e#32, .pure)] ++
    c2PopX18Tr w.rWords ++
    purePcs (([0xc90, 0xc92, 0xc94, 0xc98, 0xc9c, 0xca0, 0xca2, 0xca4] ++ oddLoop ++
      [0xcc8, 0xcca] ++ shrLoop ++
      [0xcde, 0xce0, 0xce2, 0xce4, 0xce8, 0xcea, 0xcee, 0xcf0, 0xcf2, 0xcf4]).map
      (BitVec.ofNat 32)) ++
    c2GetCmdTr true ++
    [(0xcf6#32, BioIoOp.fifoPush 0 cmdHi21), (0xcf8#32, .fifoPush 1 cmdHi21),
     (0xcfa#32, .pure), (0xcfe#32, .evSet 192#24)] ++
    purePcs (([0xd00, 0xd02] ++ z4Loop ++ [0xd0e, 0xd10, 0xd12, 0xd14, 0xd16]).map
      (BitVec.ofNat 32)) ++
    c2GetCmdTr false ++
    purePcs ([0xd18, 0xd1a, 0xd1c].map (BitVec.ofNat 32)) ++ c2WaitEvTr 4#32 ++
    purePcs ([0xd1e, 0xd20].map (BitVec.ofNat 32)) ++ c2BcastCmdTr cmdLo21 ++
    purePcs ([0xd22, 0xd24, 0xd26].map (BitVec.ofNat 32)) ++
    c2MaddTr negLo21 false true true z4 w.initLoC ++
    purePcs ([0xd28, 0xd2a].map (BitVec.ofNat 32))
  (tr, z21)

/-- Exact trace + next `Z` for one main-loop iteration `j` (`0xd2c -> 0xd2c / 0xd74`). -/
noncomputable def c2CombRoundStep (bs : List (BitVec 32)) (j : Nat) (zVals : List (BitVec 32))
    (cr : Core2CombRound) : List (BitVec 32 × BioIoOp) × List (BitVec 32) :=
  let z2 := reduce512_8 (win4Mul16 zVals zVals)
  let cDbl := pfDbl8 z2
  let fDbl := pfSub8 cDbl cr.dblGneg
  let zDbl := reduce512_8 (win4Mul16 fDbl cr.dblGneg)
  let cmdHi := c2CmdOfWords bs 1 j
  let negHi := c2CmdNeg bs 1 j
  let dHi := pfDbl8 zDbl
  let fHi := if negHi then pfAdd8 dHi cr.hiC else pfSub8 dHi cr.hiC
  let gHi := if negHi then pfSub8 dHi cr.hiC else pfAdd8 dHi cr.hiC
  let zHi := reduce512_8 (win4Mul16 fHi gHi)
  let cmdLo := c2CmdOfWords bs 0 j
  let negLo := c2CmdNeg bs 0 j
  let dLo := pfDbl8 zHi
  let fLo := if negLo then pfAdd8 dLo cr.loC else pfSub8 dLo cr.loC
  let gLo := if negLo then pfSub8 dLo cr.loC else pfAdd8 dLo cr.loC
  let zLo := reduce512_8 (win4Mul16 fLo gLo)
  let tr :=
    purePcs ([0xd2c, 0xd2e, 0xd30].map (BitVec.ofNat 32)) ++ feSqrTr 2 ++
    purePcs ([0xd34, 0xd36, 0xd38].map (BitVec.ofNat 32)) ++ c2FeDblTr ++
    purePcs ([0xd3c, 0xd3e].map (BitVec.ofNat 32)) ++ c2WaitEvTr 8#32 ++
    purePcs ([0xd40, 0xd42, 0xd44].map (BitVec.ofNat 32)) ++
    c2SubPopX18PushX16Tr cDbl cr.dblGneg ++
    purePcs ([0xd46, 0xd48, 0xd4a, 0xd4c].map (BitVec.ofNat 32)) ++ feMulTr 2 ++
    purePcs ([0xd50, 0xd52].map (BitVec.ofNat 32)) ++ c2WaitEvTr 16#32 ++
    purePcs ([0xd54, 0xd56].map (BitVec.ofNat 32)) ++ c2BcastCmdTr cmdHi ++
    purePcs ([0xd58, 0xd5a, 0xd5c].map (BitVec.ofNat 32)) ++
    c2MaddTr negHi true true false zDbl cr.hiC ++
    purePcs ([0xd5e, 0xd60].map (BitVec.ofNat 32)) ++ c2BcastCmdTr cmdLo ++
    purePcs ([0xd62, 0xd64, 0xd66, 0xd68].map (BitVec.ofNat 32)) ++
    c2MaddTr negLo false (j ≠ 0) true zHi cr.loC ++
    purePcs ([0xd6a, 0xd6c, 0xd6e, 0xd70].map (BitVec.ofNat 32))
  (tr, zLo)

/-- Iterated main-loop trace + final `Z` for `combRounds` (`j = combRounds.length - 1 .. 0`). -/
noncomputable def c2CombLoopTrace (bs : List (BitVec 32)) (zVals : List (BitVec 32)) :
    List Core2CombRound → List (BitVec 32 × BioIoOp) × List (BitVec 32)
  | [] => ([], zVals)
  | cr :: rest =>
    let (tr1, z1) := c2CombRoundStep bs rest.length zVals cr
    let (tr2, z2) := c2CombLoopTrace bs z1 rest
    (tr1 ++ tr2, z2)

/-- Exact Phase 4 setup trace (`0xd74 -> 0xdb2`): fold `Z -> Z_folded -> FIFO3`, evSet 8,
push `const_inv2_590 -> FIFO1`, init `(m = -1, f0 = -19, g0 = Z_folded[0], iter = 20)`. -/
noncomputable def c2Phase4InitTr (zVals : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  let zf := c2FoldZ zVals
  purePcs ([0xd74, 0xd76, 0xd7a, 0xd7e, 0xd80, 0xd82, 0xd84, 0xd86].map (BitVec.ofNat 32)) ++
  (zf.map fun v =>
    [(0xd88#32, BioIoOp.pure), (0xd8a#32, .pure), (0xd8c#32, .pure), (0xd90#32, .pure),
     (0xd92#32, .fifoPush 3 v), (0xd94#32, .pure), (0xd96#32, .pure), (0xd98#32, .pure)]).flatten ++
  [(0xd9a#32, BioIoOp.pure), (0xd9c#32, .evSet 8#24), (0xd9e#32, .pure),
   (0xda2#32, .pure), (0xda6#32, .pure)] ++
  c2PushFifoTr 1 c2ConstInv2Words ++
  purePcs ([0xda8, 0xdaa, 0xdac, 0xdae, 0xdb0].map (BitVec.ofNat 32))

/-- Exact SafeGCD round trace for `rem ≥ 1` (`0xdb2 -> 0xdb2`) + next `(m, f0, g0)`. -/
noncomputable def c2SgRoundTr (m f0 g0 f0Next g0Next : BitVec 32) : List (BitVec 32 × BioIoOp)
    × BitVec 32 :=
  let (m', _, _, u, v, q, r) := c2SwarRoundMat false m f0 g0
  let tr : List (BitVec 32 × BioIoOp) :=
    purePcs ([0xdb2, 0xdb4, 0xdb6, 0xdb8, 0xdba].map (BitVec.ofNat 32)) ++
    c2DivstepsHalfTr false ++
    purePcs ([0xdbc, 0xdc0, 0xdc2, 0xdc4, 0xdc6].map (BitVec.ofNat 32)) ++
    c2DivstepsHalfTr false ++
    purePcs ([0xdc8, 0xdcc, 0xdd0, 0xdd4, 0xdd8, 0xddc, 0xde0, 0xde4, 0xde8, 0xdec,
      0xdf0, 0xdf4].map (BitVec.ofNat 32)) ++
    [(0xdf6#32, BioIoOp.fifoPush 3 u), (0xdf8#32, .fifoPush 3 v),
     (0xdfa#32, .pure), (0xdfc#32, .pure), (0xdfe#32, .evWait 16#32),
     (0xe00#32, .evClr 16#24), (0xe02#32, .pure),
     (0xe06#32, .fifoPush 3 q), (0xe08#32, .fifoPush 3 r),
     (0xe0a#32, .fifoPush 1 q), (0xe0c#32, .fifoPush 1 r),
     (0xe0e#32, .fifoPush 0 u), (0xe10#32, .fifoPush 0 v),
     (0xe12#32, .fifoPop 2 f0Next), (0xe14#32, .fifoPop 2 g0Next), (0xe16#32, .pure)]
  (tr, m')

/-- Iterated 19-round SafeGCD trace + final `(m, f0, g0)`. -/
noncomputable def c2SgLoopTrace (m f0 g0 : BitVec 32) :
    List (BitVec 32 × BitVec 32) → List (BitVec 32 × BioIoOp) × BitVec 32 × BitVec 32 × BitVec 32
  | [] => ([], m, f0, g0)
  | (fn, gn) :: rest =>
    let (tr1, m1) := c2SgRoundTr m f0 g0 fn gn
    let (tr2, m2, f2, g2) := c2SgLoopTrace m1 fn gn rest
    (tr1 ++ tr2, m2, f2, g2)

/-- Exact Phase 4 last round (`rem = 0`, 10+10 steps) + Phase 5 (`0xdb2 -> 0xe94`). -/
noncomputable def c2SgLastAndPhase5Tr (m f0 g0 fSign : BitVec 32)
    (dFinal xRaw yRaw : List (BitVec 32)) : List (BitVec 32 × BioIoOp) × List (BitVec 32) :=
  let (_, _, _, u, v, _, _) := c2SwarRoundMat true m f0 g0
  let dFrz := feFreeze8 dFinal
  let pSubD := pfSub8 p25519Words dFrz
  let zInv := cswap8 (fSign.sshiftRight 31) dFrz pSubD
  let xFrz := feFreeze8 xRaw
  let yFrz := feFreeze8 yRaw
  let encR := yFrz.take 7 ++ [yFrz.getD 7 0#32 ||| (xFrz.getD 0 0#32 <<< 31)]
  let tr :=
    purePcs ([0xdb2, 0xdb4, 0xdb6, 0xdb8, 0xdba].map (BitVec.ofNat 32)) ++
    c2DivstepsHalfTr true ++
    purePcs ([0xdbc, 0xdc0, 0xdc2, 0xdc4, 0xdc6].map (BitVec.ofNat 32)) ++
    c2DivstepsHalfTr true ++
    purePcs ([0xdc8, 0xdcc, 0xdd0, 0xdd4, 0xdd8, 0xddc, 0xde0, 0xde4, 0xde8, 0xdec,
      0xdf0, 0xdf4].map (BitVec.ofNat 32)) ++
    [(0xdf6#32, BioIoOp.fifoPush 3 u), (0xdf8#32, .fifoPush 3 v),
     (0xdfa#32, .pure), (0xdfc#32, .pure), (0xdfe#32, .evWait 16#32),
     (0xe00#32, .evClr 16#24), (0xe02#32, .pure),
     (0xe18#32, .pure), (0xe1a#32, .fifoPush 0 u), (0xe1c#32, .fifoPush 0 v),
     (0xe1e#32, .pure), (0xe20#32, .pure)] ++ c2WaitEvTr 8#32 ++
    [(0xe22#32, BioIoOp.fifoPop 3 fSign), (0xe24#32, .pure), (0xe26#32, .pure),
      (0xe28#32, .pure)] ++
    c2PopX18Tr dFinal ++ [(0xe2a#32, BioIoOp.pure)] ++ c2FeFreezeTr ++
    purePcs ([0xe2e, 0xe30, 0xe32, 0xe34, 0xe36, 0xe38, 0xe3a, 0xe3c, 0xe3e, 0xe40, 0xe42,
      0xe44, 0xe46, 0xe48, 0xe4a].map (BitVec.ofNat 32)) ++ c2FeSubTr ++
    purePcs ([0xe4e, 0xe50, 0xe52, 0xe54, 0xe56].map (BitVec.ofNat 32)) ++ c2Cswap32Tr ++
    purePcs ([0xe5a, 0xe5e].map (BitVec.ofNat 32)) ++ c2PushFifoTr 0 zInv ++
    purePcs ([0xe60, 0xe64].map (BitVec.ofNat 32)) ++ c2PushFifoTr 1 zInv ++
    purePcs ([0xe66, 0xe68].map (BitVec.ofNat 32)) ++ c2PopX18Tr xRaw ++
    [(0xe6a#32, BioIoOp.pure)] ++ c2FeFreezeTr ++
    purePcs ([0xe6e, 0xe70].map (BitVec.ofNat 32)) ++ c2PopX19Tr yRaw ++
    [(0xe72#32, .pure)] ++ c2FeFreezeTr ++
    purePcs ([0xe76, 0xe78, 0xe7a, 0xe7c, 0xe7e, 0xe80, 0xe82].map (BitVec.ofNat 32)) ++
    c2PushFifoTr 2 encR ++
    [(0xe84#32, .readClk), (0xe86#32, .pure), (0xe88#32, .pure), (0xe8a#32, .pure),
     (0xe8c#32, .pure), (0xe8e#32, .fifoPushAny 3), (0xe90#32, .pure), (0xe92#32, .evSet 4#24)]
  (tr, encR)

/-- Complete exact IO trace of Core 2 (`ed25519_4core_c2`) from `0x0000` to `.Lc2_done` (`0x0e94`).
-/
noncomputable def core2FullTr (w : Core2Witness) : List (BitVec 32 × BioIoOp) :=
  let bs := c2BuildCombWords w.rWords
  let (p1Tr, z21) := c2Phase1InitTr w
  let (loopTr, zEnd) := c2CombLoopTrace bs z21 w.combRounds
  let zf := c2FoldZ zEnd
  let (sgTr, m19, f19, g19) := c2SgLoopTrace 0xffffffff#32 0xffffffed#32 (zf.getD 0 0#32) w.sgF0G0
  let (p5Tr, _) := c2SgLastAndPhase5Tr m19 f19 g19 w.fSign w.dFinal w.xRaw w.yRaw
  p1Tr ++ loopTr ++ c2Phase4InitTr zEnd ++ sgTr ++ p5Tr

end


/-! ## 2. Exact RTL-Cycle-Balanced Timing CT & Non-`c2_madd` Strict PC-Uniformity -/

public theorem c2ListEq8 {α : Type} {l : List α} (h : l.length = 8) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7, l = [a0, a1, a2, a3, a4, a5, a6, a7] := by
  rcases l with _ | ⟨a0,
    _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at h
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩

private theorem c2ListEq16 {α : Type} {l : List α} (h : l.length = 16) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15,
      l = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, _ | ⟨a13, _ | ⟨a14, _ | ⟨a15,
      _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at h
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, rfl⟩

private theorem c2PopX18Tr_pcs {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    (c2PopX18Tr a).map Prod.fst = (c2PopX18Tr b).map Prod.fst := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c2ListEq8 ha
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c2ListEq8 hb
  rfl

private theorem c2PopX19Tr_pcs {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    (c2PopX19Tr a).map Prod.fst = (c2PopX19Tr b).map Prod.fst := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c2ListEq8 ha
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c2ListEq8 hb
  rfl

private theorem c2PushFifoTr_pcs (fid : FifoId) {a b : List (BitVec 32)}
    (ha : a.length = 8) (hb : b.length = 8) :
    (c2PushFifoTr fid a).map Prod.fst = (c2PushFifoTr fid b).map Prod.fst := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c2ListEq8 ha
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c2ListEq8 hb
  rfl

private theorem c2BcastCmdTr_pcs (c1 c2 : BitVec 32) :
    (c2BcastCmdTr c1).map Prod.fst = (c2BcastCmdTr c2).map Prod.fst := rfl

public theorem c2PfDbl8_len {a : List (BitVec 32)} (ha : a.length = 8) :
    (pfDbl8 a).length = 8 := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c2ListEq8 ha
  simp only [pfDbl8, List.length_cons, List.length_nil]

public theorem c2PfAdd8_len {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    (pfAdd8 a b).length = 8 := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c2ListEq8 ha
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c2ListEq8 hb
  simp only [pfAdd8, List.length_cons, List.length_nil]

public theorem c2PfSub8_len {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    (pfSub8 a b).length = 8 := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c2ListEq8 ha
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c2ListEq8 hb
  simp only [pfSub8, List.length_cons, List.length_nil]

public theorem c2Reduce512_len {t : List (BitVec 32)} (ht : t.length = 16) :
    (reduce512_8 t).length = 8 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := c2ListEq16 ht
  simp only [reduce512_8, List.length_cons, List.length_nil]

private theorem c2Bv32Win4Pass_len (a0 a1 a2 a3 : BitVec 32) (bs prevs : List (BitVec 32))
    (w0 w1 w2 w3 : BitVec 32) :
    (bv32Win4Pass a0 a1 a2 a3 bs prevs w0 w1 w2 w3).length = bs.length + 4 := by
  induction bs generalizing prevs w0 w1 w2 w3 with
  | nil => rfl
  | cons _ _ ih => simp only [bv32Win4Pass, List.length_cons, ih]

public theorem c2Win4Mul16_len {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    (win4Mul16 a b).length = 16 := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c2ListEq8 ha
  simp only [win4Mul16, List.length_append, List.length_take, c2Bv32Win4Pass_len, hb]
  omega

private theorem c2FreezePass1_len (xs : List (BitVec 32)) (cin : BitVec 32) :
    (freezePass1 xs cin).1.length = xs.length := by
  induction xs generalizing cin with
  | nil => rfl
  | cons _ _ ih => simp [freezePass1, ih]

private theorem c2FeFreeze8_len {a : List (BitVec 32)} (ha : a.length = 8) :
    (feFreeze8 a).length = 8 := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩ := c2ListEq8 ha
  simp only [feFreeze8, freezePass1, List.length_zipWith, List.length_append, List.length_cons,
    List.length_nil]
  rfl

private theorem c2Cswap8_len (mask : BitVec 32) {a b : List (BitVec 32)}
    (ha : a.length = 8) (hb : b.length = 8) : (cswap8 mask a b).length = 8 := by
  simp [cswap8, List.length_zipWith, ha, hb]

private theorem c2FoldZ_len {z : List (BitVec 32)} (hz : z.length = 8) :
    (c2FoldZ z).length = 8 := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c2ListEq8 hz
  simp [c2FoldZ, freezePass1]

private theorem c2SubPopX18PushX16Tr_pcs {c1 g1 c2 g2 : List (BitVec 32)}
    (hc1 : c1.length = 8) (hg1 : g1.length = 8) (hc2 : c2.length = 8) (hg2 : g2.length = 8) :
    (c2SubPopX18PushX16Tr c1 g1).map Prod.fst = (c2SubPopX18PushX16Tr c2 g2).map Prod.fst := by
  unfold c2SubPopX18PushX16Tr
  have hl1 := c2PfSub8_len hc1 hg1
  have hl2 := c2PfSub8_len hc2 hg2
  generalize pfSub8 c1 g1 = f1 at hl1
  generalize pfSub8 c2 g2 = f2 at hl2
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c2ListEq8 hl1
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c2ListEq8 hg1
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c2ListEq8 hl2
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c2ListEq8 hg2
  simp only [List.map_append, List.map_cons, List.map_nil]

private theorem c2RtlTraceCycles_append (a : List (BitVec 32)) (b : List (BitVec 32))
    (h0 : b ≠ []) (endPc : BitVec 32) :
    c2RtlTraceCycles (a ++ b) endPc =
      c2RtlTraceCycles a (b.head h0) + c2RtlTraceCycles b endPc := by
  induction a with
  | nil => simp [c2RtlTraceCycles]
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases b with
      | nil => exact absurd rfl h0
      | cons y ys => simp [c2RtlTraceCycles]
    | cons x2 xs =>
      simp only [List.cons_append, c2RtlTraceCycles]
      rw [← List.cons_append, ih, Nat.add_assoc]

private theorem c2MaddTr_rtlCycles_eq (neg1 neg2 isHi hasNext nextIsHi : Bool)
    (z1 c1 z2 c2 : List (BitVec 32))
    (hz1 : z1.length = 8) (hc1 : c1.length = 8) (hz2 : z2.length = 8) (hc2 : c2.length = 8)
    (endPc : BitVec 32) :
    c2RtlTraceCycles ((c2MaddTr neg1 isHi hasNext nextIsHi z1 c1).map Prod.fst) endPc =
    c2RtlTraceCycles ((c2MaddTr neg2 isHi hasNext nextIsHi z2 c2).map Prod.fst) endPc := by
  have hd1 := c2PfDbl8_len hz1
  have hd2 := c2PfDbl8_len hz2
  have hf1 : (if neg1 then pfAdd8 (pfDbl8 z1) c1 else pfSub8 (pfDbl8 z1) c1).length = 8 := by
    cases neg1 <;> simp [c2PfAdd8_len hd1 hc1, c2PfSub8_len hd1 hc1]
  have hf2 : (if neg2 then pfAdd8 (pfDbl8 z2) c2 else pfSub8 (pfDbl8 z2) c2).length = 8 := by
    cases neg2 <;> simp [c2PfAdd8_len hd2 hc2, c2PfSub8_len hd2 hc2]
  have hg1 : (if neg1 then pfSub8 (pfDbl8 z1) c1 else pfAdd8 (pfDbl8 z1) c1).length = 8 := by
    cases neg1 <;> simp [c2PfAdd8_len hd1 hc1, c2PfSub8_len hd1 hc1]
  have hg2 : (if neg2 then pfSub8 (pfDbl8 z2) c2 else pfAdd8 (pfDbl8 z2) c2).length = 8 := by
    cases neg2 <;> simp [c2PfAdd8_len hd2 hc2, c2PfSub8_len hd2 hc2]
  unfold c2MaddTr
  simp only [List.map_append]
  rw [c2PopX18Tr_pcs hc1 hc2, c2PushFifoTr_pcs 2 hf1 hf2, c2PushFifoTr_pcs 3 hg1 hg2]
  have hB1 := c2Madd_bltz_rtl_balanced neg1
  have hB2 := c2Madd_bltz_rtl_balanced neg2
  have hFArmEq :
      c2RtlTraceCycles ([0xc20#32] ++ (if neg1 then [(0xc2c#32, BioIoOp.pure)] ++ c2FeAddTr ++
        [(0xc30#32, BioIoOp.pure)] else [(0xc24#32, BioIoOp.pure)] ++ c2FeSubTr ++
        [(0xc28#32, BioIoOp.pure), (0xc2a#32, .pure)]).map Prod.fst) 0xc32#32 =
      c2RtlTraceCycles ([0xc20#32] ++ (if neg2 then [(0xc2c#32, BioIoOp.pure)] ++ c2FeAddTr ++
        [(0xc30#32, BioIoOp.pure)] else [(0xc24#32, BioIoOp.pure)] ++ c2FeSubTr ++
        [(0xc28#32, BioIoOp.pure), (0xc2a#32, .pure)]).map Prod.fst) 0xc32#32 := by
    have hF1 : ([0xc20#32] ++ (if neg1 then [(0xc2c#32, BioIoOp.pure)] ++ c2FeAddTr ++
        [(0xc30#32, BioIoOp.pure)] else [(0xc24#32, BioIoOp.pure)] ++ c2FeSubTr ++
        [(0xc28#32, BioIoOp.pure), (0xc2a#32, .pure)]).map Prod.fst) =
        (if neg1 then [0xc20#32, 0xc2c#32] ++ c2FeAddTr.map Prod.fst ++ [0xc30#32]
         else [0xc20#32, 0xc24#32] ++ c2FeSubTr.map Prod.fst ++ [0xc28#32, 0xc2a#32]) := by
      cases neg1 <;> simp [List.map_append]
    have hF2 : ([0xc20#32] ++ (if neg2 then [(0xc2c#32, BioIoOp.pure)] ++ c2FeAddTr ++
        [(0xc30#32, BioIoOp.pure)] else [(0xc24#32, BioIoOp.pure)] ++ c2FeSubTr ++
        [(0xc28#32, BioIoOp.pure), (0xc2a#32, .pure)]).map Prod.fst) =
        (if neg2 then [0xc20#32, 0xc2c#32] ++ c2FeAddTr.map Prod.fst ++ [0xc30#32]
         else [0xc20#32, 0xc24#32] ++ c2FeSubTr.map Prod.fst ++ [0xc28#32, 0xc2a#32]) := by
      cases neg2 <;> simp [List.map_append]
    rw [hF1, hF2, hB1.1, hB2.1]
  have hGArmEq :
      c2RtlTraceCycles ([0xc40#32] ++ (if neg1 then [(0xc4c#32, BioIoOp.pure)] ++ c2FeSubTr ++
        [(0xc50#32, BioIoOp.pure)] else [(0xc44#32, BioIoOp.pure)] ++ c2FeAddTr ++
        [(0xc48#32, BioIoOp.pure), (0xc4a#32, .pure)]).map Prod.fst) 0xc52#32 =
      c2RtlTraceCycles ([0xc40#32] ++ (if neg2 then [(0xc4c#32, BioIoOp.pure)] ++ c2FeSubTr ++
        [(0xc50#32, BioIoOp.pure)] else [(0xc44#32, BioIoOp.pure)] ++ c2FeAddTr ++
        [(0xc48#32, BioIoOp.pure), (0xc4a#32, .pure)]).map Prod.fst) 0xc52#32 := by
    have hG1 : ([0xc40#32] ++ (if neg1 then [(0xc4c#32, BioIoOp.pure)] ++ c2FeSubTr ++
        [(0xc50#32, BioIoOp.pure)] else [(0xc44#32, BioIoOp.pure)] ++ c2FeAddTr ++
        [(0xc48#32, BioIoOp.pure), (0xc4a#32, .pure)]).map Prod.fst) =
        (if neg1 then [0xc40#32, 0xc4c#32] ++ c2FeSubTr.map Prod.fst ++ [0xc50#32]
         else [0xc40#32, 0xc44#32] ++ c2FeAddTr.map Prod.fst ++ [0xc48#32, 0xc4a#32]) := by
      cases neg1 <;> simp [List.map_append]
    have hG2 : ([0xc40#32] ++ (if neg2 then [(0xc4c#32, BioIoOp.pure)] ++ c2FeSubTr ++
        [(0xc50#32, BioIoOp.pure)] else [(0xc44#32, BioIoOp.pure)] ++ c2FeAddTr ++
        [(0xc48#32, BioIoOp.pure), (0xc4a#32, .pure)]).map Prod.fst) =
        (if neg2 then [0xc40#32, 0xc4c#32] ++ c2FeSubTr.map Prod.fst ++ [0xc50#32]
         else [0xc40#32, 0xc44#32] ++ c2FeAddTr.map Prod.fst ++ [0xc48#32, 0xc4a#32]) := by
      cases neg2 <;> simp [List.map_append]
    rw [hG1, hG2, hB1.2, hB2.2]
  have hSplit : ∀ (pre mid post : List (BitVec 32)) (hF hG : List (BitVec 32))
      (hm : mid ≠ []) (hp : post ≠ []),
      c2RtlTraceCycles (pre ++ ([0xc20#32] ++ hF) ++ mid ++ ([0xc40#32] ++ hG) ++ post) endPc =
        c2RtlTraceCycles pre 0xc20#32 + c2RtlTraceCycles ([0xc20#32] ++ hF) (mid.head hm) +
        c2RtlTraceCycles mid 0xc40#32 + c2RtlTraceCycles ([0xc40#32] ++ hG) (post.head hp) +
        c2RtlTraceCycles post endPc := by
    intro pre mid post hF hG hm hp
    have h1 : ([0xc20#32] ++ hF) ++ (mid ++ (([0xc40#32] ++ hG) ++ post)) ≠ [] := by simp
    have h2 : mid ++ (([0xc40#32] ++ hG) ++ post) ≠ [] := by cases mid <;> simp at hm ⊢
    have h3 : ([0xc40#32] ++ hG) ++ post ≠ [] := by simp
    have hRe : pre ++ ([0xc20#32] ++ hF) ++ mid ++ ([0xc40#32] ++ hG) ++ post =
        pre ++ (([0xc20#32] ++ hF) ++ (mid ++ (([0xc40#32] ++ hG) ++ post))) := by
      simp only [List.append_assoc]
    rw [hRe, c2RtlTraceCycles_append pre _ h1,
      c2RtlTraceCycles_append ([0xc20#32] ++ hF) _ h2,
      c2RtlTraceCycles_append mid _ h3,
      c2RtlTraceCycles_append ([0xc40#32] ++ hG) post hp]
    have hh1 : (([0xc20#32] ++ hF) ++ (mid ++ (([0xc40#32] ++ hG) ++ post))).head h1 = 0xc20#32 :=
      rfl
    have hh2 : (mid ++ (([0xc40#32] ++ hG) ++ post)).head h2 = mid.head hm := by
      cases mid with | nil => exact absurd rfl hm | cons _ _ => rfl
    have hh3 : (([0xc40#32] ++ hG) ++ post).head h3 = 0xc40#32 := rfl
    rw [hh1, hh2, hh3]
    omega
  -- Group into pre ++ ([0xc20] ++ fArm) ++ mid ++ ([0xc40] ++ gArm) ++ post
  let pre := (purePcs ([0xbf4, 0xbf6, 0xbf8, 0xbfa, 0xbfc, 0xbfe,
    0xc00].map (BitVec.ofNat 32))).map Prod.fst ++
    c2FeDblTr.map Prod.fst ++ (purePcs ([0xc04, 0xc08].map (BitVec.ofNat 32))).map Prod.fst ++
    (if hasNext then [(0xc0c#32, BioIoOp.pure), (0xc10#32, .pure)] ++ c2GetCmdTr nextIsHi ++
      [(0xc12#32, BioIoOp.pure)] else []).map Prod.fst ++
    (purePcs ([0xc14, 0xc16].map (BitVec.ofNat 32))).map Prod.fst ++
    (c2PopX18Tr c2).map Prod.fst ++ [0xc18#32, 0xc1a#32, 0xc1c#32, 0xc1e#32]
  let mid := [0xc32#32] ++
    (c2PushFifoTr 2 (if neg2 then pfAdd8 (pfDbl8 z2) c2 else pfSub8 (pfDbl8 z2) c2)).map Prod.fst ++
    [0xc34#32, 0xc36#32, 0xc38#32, 0xc3a#32, 0xc3c#32, 0xc3e#32]
  let post := [0xc52#32] ++
    (c2PushFifoTr 3 (if neg2 then pfSub8 (pfDbl8 z2) c2 else pfAdd8 (pfDbl8 z2) c2)).map Prod.fst ++
    [0xc54#32, 0xc58#32, 0xc5a#32, 0xc5e#32, 0xc62#32, 0xc66#32] ++ (feMulTr 2).map Prod.fst ++
    [0xc6a#32, 0xc6c#32] ++ (c2WaitEvTr 16#32).map Prod.fst ++
    [0xc6e#32, 0xc72#32] ++ (c2WaitEvTr 32#32).map Prod.fst ++
    [0xc74#32, 0xc76#32, 0xc7a#32] ++
    (if isHi then [(0xc7c#32, BioIoOp.pure), (0xc7e#32, .pure)] ++
      c2WaitEvTr 8#32 else []).map Prod.fst ++
    [0xc80#32, 0xc82#32]
  have hG : ∀ (neg : Bool),
      (purePcs (List.map (BitVec.ofNat 32) [0xbf4, 0xbf6, 0xbf8, 0xbfa, 0xbfc, 0xbfe,
        0xc00])).map Prod.fst ++
      c2FeDblTr.map Prod.fst ++
      (purePcs (List.map (BitVec.ofNat 32) [0xc04, 0xc08])).map Prod.fst ++
      (if hasNext then [(0xc0c#32, BioIoOp.pure), (0xc10#32, .pure)] ++ c2GetCmdTr nextIsHi ++
        [(0xc12#32, BioIoOp.pure)] else []).map Prod.fst ++
      (purePcs (List.map (BitVec.ofNat 32) [0xc14, 0xc16])).map Prod.fst ++
      (c2PopX18Tr c2).map Prod.fst ++
      (purePcs (List.map (BitVec.ofNat 32) [0xc18, 0xc1a, 0xc1c, 0xc1e, 0xc20])).map Prod.fst ++
      (if neg then [(0xc2c#32, BioIoOp.pure)] ++ c2FeAddTr ++ [(0xc30#32, BioIoOp.pure)]
       else [(0xc24#32, BioIoOp.pure)] ++ c2FeSubTr ++ [(0xc28#32, BioIoOp.pure),
         (0xc2a#32, .pure)]).map Prod.fst ++
      [(0xc32#32, BioIoOp.pure)].map Prod.fst ++
      (c2PushFifoTr 2 (if neg2 then pfAdd8 (pfDbl8 z2) c2 else pfSub8 (pfDbl8 z2)
        c2)).map Prod.fst ++
      [(0xc34#32, BioIoOp.pure), (0xc36#32, .evSet 4#24)].map Prod.fst ++
      (purePcs (List.map (BitVec.ofNat 32) [0xc38, 0xc3a, 0xc3c, 0xc3e, 0xc40])).map Prod.fst ++
      (if neg then [(0xc4c#32, BioIoOp.pure)] ++ c2FeSubTr ++ [(0xc50#32, BioIoOp.pure)]
       else [(0xc44#32, BioIoOp.pure)] ++ c2FeAddTr ++ [(0xc48#32, BioIoOp.pure),
         (0xc4a#32, .pure)]).map Prod.fst ++
      [(0xc52#32, BioIoOp.pure)].map Prod.fst ++
      (c2PushFifoTr 3 (if neg2 then pfSub8 (pfDbl8 z2) c2 else pfAdd8 (pfDbl8 z2)
        c2)).map Prod.fst ++
      [(0xc54#32, BioIoOp.pure), (0xc58#32, .evSet 256#24)].map Prod.fst ++
      (purePcs (List.map (BitVec.ofNat 32) [0xc5a, 0xc5e, 0xc62, 0xc66])).map Prod.fst ++
      (feMulTr 2).map Prod.fst ++
      [(0xc6a#32, BioIoOp.pure), (0xc6c#32, .pure)].map Prod.fst ++
        (c2WaitEvTr 16#32).map Prod.fst ++
      [(0xc6e#32, BioIoOp.pure), (0xc72#32, .pure)].map Prod.fst ++
        (c2WaitEvTr 32#32).map Prod.fst ++
      (purePcs (List.map (BitVec.ofNat 32) [0xc74, 0xc76, 0xc7a])).map Prod.fst ++
      (if isHi then [(0xc7c#32, BioIoOp.pure), (0xc7e#32, .pure)] ++
        c2WaitEvTr 8#32 else []).map Prod.fst ++
      (purePcs (List.map (BitVec.ofNat 32) [0xc80, 0xc82])).map Prod.fst =
      pre ++ ([0xc20#32] ++ (if neg then [(0xc2c#32, BioIoOp.pure)] ++ c2FeAddTr ++
        [(0xc30#32, BioIoOp.pure)] else [(0xc24#32, BioIoOp.pure)] ++ c2FeSubTr ++
        [(0xc28#32, BioIoOp.pure), (0xc2a#32, .pure)]).map Prod.fst) ++ mid ++
      ([0xc40#32] ++ (if neg then [(0xc4c#32, BioIoOp.pure)] ++ c2FeSubTr ++
        [(0xc50#32, BioIoOp.pure)] else [(0xc44#32, BioIoOp.pure)] ++ c2FeAddTr ++
        [(0xc48#32, BioIoOp.pure), (0xc4a#32, .pure)]).map Prod.fst) ++ post := fun neg => by
    dsimp only [pre, mid, post]
    generalize c2FeDblTr.map Prod.fst = d1
    generalize (if hasNext then [(0xc0c#32, BioIoOp.pure), (0xc10#32, .pure)] ++
      c2GetCmdTr nextIsHi ++
      [(0xc12#32, BioIoOp.pure)] else []).map Prod.fst = n1
    generalize (c2PopX18Tr c2).map Prod.fst = p1
    generalize (if neg then [(0xc2c#32, BioIoOp.pure)] ++ c2FeAddTr ++ [(0xc30#32, BioIoOp.pure)]
      else [(0xc24#32, BioIoOp.pure)] ++ c2FeSubTr ++ [(0xc28#32, BioIoOp.pure),
        (0xc2a#32, .pure)]).map Prod.fst = fa
    generalize (c2PushFifoTr 2 (if neg2 then pfAdd8 (pfDbl8 z2) c2 else pfSub8 (pfDbl8 z2)
      c2)).map Prod.fst = pf2
    generalize (if neg then [(0xc4c#32, BioIoOp.pure)] ++ c2FeSubTr ++ [(0xc50#32, BioIoOp.pure)]
      else [(0xc44#32, BioIoOp.pure)] ++ c2FeAddTr ++ [(0xc48#32, BioIoOp.pure),
        (0xc4a#32, .pure)]).map Prod.fst = ga
    generalize (c2PushFifoTr 3 (if neg2 then pfSub8 (pfDbl8 z2) c2 else pfAdd8 (pfDbl8 z2)
      c2)).map Prod.fst = pf3
    generalize (feMulTr 2).map Prod.fst = fm
    generalize (c2WaitEvTr 16#32).map Prod.fst = w16
    generalize (c2WaitEvTr 32#32).map Prod.fst = w32
    generalize (if isHi then [(0xc7c#32, BioIoOp.pure), (0xc7e#32, .pure)] ++
      c2WaitEvTr 8#32 else []).map Prod.fst = wh
    simp only [purePcs, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append]
  rw [hG neg1, hG neg2, hSplit pre mid post _ _ (by simp [mid]) (by simp [post]),
    hSplit pre mid post _ _ (by simp [mid]) (by simp [post])]
  have hmHead : mid.head (by simp [mid]) = 0xc32#32 := rfl
  have hpHead : post.head (by simp [post]) = 0xc52#32 := rfl
  rw [hmHead, hpHead, hFArmEq, hGArmEq]

private theorem c2MaddTr_pcs_ne_nil (neg isHi hasNext nextIsHi : Bool)
    (z c : List (BitVec 32)) :
    (c2MaddTr neg isHi hasNext nextIsHi z c).map Prod.fst ≠ [] := by
  unfold c2MaddTr
  simp only [purePcs, List.map_cons, List.cons_append, ne_eq, reduceCtorEq, not_false_eq_true]

private theorem c2MaddTr_pcs_head (neg isHi hasNext nextIsHi : Bool)
    (z c : List (BitVec 32)) :
    ((c2MaddTr neg isHi hasNext nextIsHi z c).map Prod.fst).head
      (c2MaddTr_pcs_ne_nil neg isHi hasNext nextIsHi z c) = 0xbf4#32 := by
  unfold c2MaddTr
  simp only [purePcs, List.map_cons, List.cons_append, List.head_cons]

public section

/-- **Strict PC-Uniformity on ALL Non-`c2_madd` Phases of Core 2:**
Phase 4 setup (`c2Phase4InitTr`), all 19 SafeGCD rounds (`c2SgLoopTrace`), and Phase 4 last round +
Phase 5 (`c2SgLastAndPhase5Tr`) have 100% secret-independent PC traces! -/
theorem core2_nonMadd_phases_pc_uniform (z1 z2 : List (BitVec 32))
    (hz1 : z1.length = 8) (hz2 : z2.length = 8)
    (m1 f1 g1 m2 f2 g2 fs1 fs2 : BitVec 32)
    (sg1 sg2 : List (BitVec 32 × BitVec 32)) (hsg : sg1.length = sg2.length)
    (d1 x1 y1 d2 x2 y2 : List (BitVec 32))
    (hd1 : d1.length = 8) (hx1 : x1.length = 8) (hy1 : y1.length = 8)
    (hd2 : d2.length = 8) (hx2 : x2.length = 8) (hy2 : y2.length = 8) :
    (c2Phase4InitTr z1).map Prod.fst = (c2Phase4InitTr z2).map Prod.fst ∧
    (c2SgLoopTrace m1 f1 g1 sg1).1.map Prod.fst = (c2SgLoopTrace m2 f2 g2 sg2).1.map Prod.fst ∧
    (c2SgLastAndPhase5Tr m1 f1 g1 fs1 d1 x1 y1).1.map Prod.fst =
      (c2SgLastAndPhase5Tr m2 f2 g2 fs2 d2 x2 y2).1.map Prod.fst := by
  refine ⟨?_, ?_, ?_⟩
  · have hzf1 := c2FoldZ_len hz1
    have hzf2 := c2FoldZ_len hz2
    unfold c2Phase4InitTr
    simp only [List.map_append]
    congr 1
    congr 1
    generalize c2FoldZ z1 = a at hzf1
    generalize c2FoldZ z2 = b at hzf2
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c2ListEq8 hzf1
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c2ListEq8 hzf2
    rfl
  · induction sg1 generalizing m1 f1 g1 m2 f2 g2 sg2 with
    | nil =>
      cases sg2 with
      | nil => rfl
      | cons _ _ => simp at hsg
    | cons p1 t1 ih =>
      cases sg2 with
      | nil => simp at hsg
      | cons p2 t2 =>
        have htl : t1.length = t2.length := by simpa using hsg
        dsimp only [c2SgLoopTrace, c2SgRoundTr]
        generalize c2SwarRoundMat false m1 f1 g1 = mat1
        generalize c2SwarRoundMat false m2 f2 g2 = mat2
        rcases mat1 with ⟨m1', _, _, u1, v1, q1, r1⟩
        rcases mat2 with ⟨m2', _, _, u2, v2, q2, r2⟩
        generalize c2DivstepsHalfTr false = dh
        simp only [List.map_append]
        congr 1
        exact ih m1' p1.1 p1.2 m2' p2.1 p2.2 t2 htl
  · have hdF1 := c2FeFreeze8_len hd1
    have hdF2 := c2FeFreeze8_len hd2
    have hxF1 := c2FeFreeze8_len hx1
    have hxF2 := c2FeFreeze8_len hx2
    have hyF1 := c2FeFreeze8_len hy1
    have hyF2 := c2FeFreeze8_len hy2
    obtain ⟨df1, hdf1⟩ : ∃ v, v = feFreeze8 d1 := ⟨_, rfl⟩
    obtain ⟨df2, hdf2⟩ : ∃ v, v = feFreeze8 d2 := ⟨_, rfl⟩
    obtain ⟨xf1, hxf1⟩ : ∃ v, v = feFreeze8 x1 := ⟨_, rfl⟩
    obtain ⟨xf2, hxf2⟩ : ∃ v, v = feFreeze8 x2 := ⟨_, rfl⟩
    obtain ⟨yf1, hyf1⟩ : ∃ v, v = feFreeze8 y1 := ⟨_, rfl⟩
    obtain ⟨yf2, hyf2⟩ : ∃ v, v = feFreeze8 y2 := ⟨_, rfl⟩
    rw [← hdf1] at hdF1; rw [← hdf2] at hdF2
    rw [← hxf1] at hxF1; rw [← hxf2] at hxF2
    rw [← hyf1] at hyF1; rw [← hyf2] at hyF2
    have hzi1 := c2Cswap8_len (fs1.sshiftRight 31) hdF1 (c2PfSub8_len (a := p25519Words) rfl hdF1)
    have hzi2 := c2Cswap8_len (fs2.sshiftRight 31) hdF2 (c2PfSub8_len (a := p25519Words) rfl hdF2)
    have henc1 : (yf1.take 7 ++ [yf1.getD 7 0#32 ||| (xf1.getD 0 0#32 <<< 31)]).length = 8 := by
      simp [hyF1]
    have henc2 : (yf2.take 7 ++ [yf2.getD 7 0#32 ||| (xf2.getD 0 0#32 <<< 31)]).length = 8 := by
      simp [hyF2]
    unfold c2SgLastAndPhase5Tr
    rw [← hdf1, ← hdf2, ← hxf1, ← hxf2, ← hyf1, ← hyf2]
    generalize c2SwarRoundMat true m1 f1 g1 = mat1
    generalize c2SwarRoundMat true m2 f2 g2 = mat2
    rcases mat1 with ⟨_, _, _, u1, v1, _, _⟩
    rcases mat2 with ⟨_, _, _, u2, v2, _, _⟩
    generalize c2DivstepsHalfTr true = dh
    generalize c2WaitEvTr 8#32 = w8
    generalize c2FeFreezeTr = frz
    generalize c2FeSubTr = fsub
    generalize c2Cswap32Tr = csw
    simp only [List.map_append, List.map_cons, List.map_nil, c2PopX18Tr_pcs hd1 hd2,
      c2PushFifoTr_pcs 0 hzi1 hzi2, c2PushFifoTr_pcs 1 hzi1 hzi2,
      c2PopX18Tr_pcs hx1 hx2, c2PopX19Tr_pcs hy1 hy2, c2PushFifoTr_pcs 2 henc1 henc2]

end

private theorem c2Rtl_append_cons {a b : List (BitVec 32)} {x ep : BitVec 32} {t : List (BitVec 32)}
    (hb : b = x :: t) :
    c2RtlTraceCycles (a ++ b) ep = c2RtlTraceCycles a x + c2RtlTraceCycles b ep := by
  subst hb
  exact c2RtlTraceCycles_append a (x :: t) (by simp) ep

private theorem c2MaddTr_pcs_cons (neg isHi hasNext nextIsHi : Bool) (z c : List (BitVec 32)) :
    ∃ t, (c2MaddTr neg isHi hasNext nextIsHi z c).map Prod.fst = 0xbf4#32 :: t := by
  unfold c2MaddTr
  simp only [List.map_append]
  have hpre : (purePcs ([0xbf4, 0xbf6, 0xbf8, 0xbfa, 0xbfc, 0xbfe,
    0xc00].map (BitVec.ofNat 32))).map Prod.fst =
      [0xbf4#32, 0xbf6#32, 0xbf8#32, 0xbfa#32, 0xbfc#32, 0xbfe#32, 0xc00#32] := rfl
  rw [hpre]
  simp only [List.cons_append]
  exact ⟨_, rfl⟩

private theorem c2Phase1InitTr_rtlCycles_eq (w1 w2 : Core2Witness)
    (hr1 : w1.rWords.length = 8) (hc1 : w1.initLoC.length = 8)
    (hr2 : w2.rWords.length = 8) (hc2 : w2.initLoC.length = 8) :
    c2RtlTraceCycles ((c2Phase1InitTr w1).1.map Prod.fst) 0xd2c#32 =
    c2RtlTraceCycles ((c2Phase1InitTr w2).1.map Prod.fst) 0xd2c#32 := by
  have hTail : ∀ (p m1 m2 : List (BitVec 32)) (t1 t2 : List (BitVec 32)),
      m1 = 0xbf4#32 :: t1 → m2 = 0xbf4#32 :: t2 →
      c2RtlTraceCycles m1 0xd28#32 = c2RtlTraceCycles m2 0xd28#32 →
      c2RtlTraceCycles (p ++ m1 ++ [0xd28#32, 0xd2a#32]) 0xd2c#32 =
      c2RtlTraceCycles (p ++ m2 ++ [0xd28#32, 0xd2a#32]) 0xd2c#32 := by
    intro p m1 m2 t1 t2 hm1 hm2 hmeq
    rw [List.append_assoc p m1, List.append_assoc p m2,
      c2Rtl_append_cons (show m1 ++ [0xd28#32,
        0xd2a#32] = 0xbf4#32 :: (t1 ++ [0xd28#32, 0xd2a#32]) by rw [hm1]; rfl),
      c2Rtl_append_cons (show m2 ++ [0xd28#32,
        0xd2a#32] = 0xbf4#32 :: (t2 ++ [0xd28#32, 0xd2a#32]) by rw [hm2]; rfl),
      c2Rtl_append_cons (x := 0xd28#32) rfl, c2Rtl_append_cons (x := 0xd28#32) rfl, hmeq]
  have hz4Len : ([4#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] : List (BitVec 32)).length = 8 :=
    rfl
  obtain ⟨t1, ht1⟩ := c2MaddTr_pcs_cons (c2CmdNeg (c2BuildCombWords w1.rWords) 0 21) false true true
    [4#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] w1.initLoC
  obtain ⟨t2, ht2⟩ := c2MaddTr_pcs_cons (c2CmdNeg (c2BuildCombWords w2.rWords) 0 21) false true true
    [4#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] w2.initLoC
  have hmc := c2MaddTr_rtlCycles_eq (c2CmdNeg (c2BuildCombWords w1.rWords) 0 21)
    (c2CmdNeg (c2BuildCombWords w2.rWords) 0 21)
      false true true _ _ _ _ hz4Len hc1 hz4Len hc2 0xd28#32
  have hEndEq : (purePcs ([0xd28, 0xd2a].map (BitVec.ofNat 32))).map Prod.fst = [0xd28#32,
    0xd2a#32] := rfl
  have hPushEq : ∀ x y : BitVec 32,
      ([(0xcf6#32, BioIoOp.fifoPush 0 x), (0xcf8#32, .fifoPush 1 x),
        (0xcfa#32, .pure), (0xcfe#32, .evSet 192#24)]).map Prod.fst =
      ([(0xcf6#32, BioIoOp.fifoPush 0 y), (0xcf8#32, .fifoPush 1 y),
        (0xcfa#32, .pure), (0xcfe#32, .evSet 192#24)]).map Prod.fst := fun _ _ => rfl
  unfold c2Phase1InitTr
  generalize (List.replicate 8 [0xca6, 0xca8, 0xcaa, 0xcac, 0xcb0, 0xcb4, 0xcb6, 0xcba,
    0xcbe, 0xcc0, 0xcc2, 0xcc4, 0xcc6]).flatten = r8
  generalize (List.replicate 7 [0xccc, 0xcce, 0xcd0, 0xcd2, 0xcd4, 0xcd6, 0xcd8, 0xcda,
    0xcdc]).flatten = r7
  generalize (List.replicate 8 [0xd04, 0xd08, 0xd0a, 0xd0c]).flatten = z8
  simp only [List.map_append]
  rw [c2PopX18Tr_pcs hr1 hr2,
    c2BcastCmdTr_pcs (c2CmdOfWords (c2BuildCombWords w1.rWords) 0 21)
      (c2CmdOfWords (c2BuildCombWords w2.rWords) 0 21),
    hPushEq (c2CmdOfWords (c2BuildCombWords w1.rWords) 1 21)
      (c2CmdOfWords (c2BuildCombWords w2.rWords) 1 21), hEndEq]
  exact hTail _ _ _ t1 t2 ht1 ht2 hmc

private theorem c2CombRoundStep_rtlCycles_eq (bs1 bs2 z1 z2 : List (BitVec 32))
    (j : Nat) (r1 r2 : Core2CombRound) (hz1 : z1.length = 8) (hz2 : z2.length = 8)
    (hv1 : r1.Valid) (hv2 : r2.Valid) (ep : BitVec 32) :
    c2RtlTraceCycles ((c2CombRoundStep bs1 j z1 r1).1.map Prod.fst) ep =
    c2RtlTraceCycles ((c2CombRoundStep bs2 j z2 r2).1.map Prod.fst) ep ∧
    (c2CombRoundStep bs1 j z1 r1).2.length = 8 ∧
    (c2CombRoundStep bs2 j z2 r2).2.length = 8 := by
  rcases hv1 with ⟨hg1, hhi1, hlo1⟩
  rcases hv2 with ⟨hg2, hhi2, hlo2⟩
  have hzD1 : (reduce512_8 (win4Mul16 (pfSub8 (pfDbl8 (reduce512_8 (win4Mul16 z1 z1))) r1.dblGneg)
      r1.dblGneg)).length = 8 :=
    c2Reduce512_len (c2Win4Mul16_len (c2PfSub8_len (c2PfDbl8_len (c2Reduce512_len
      (c2Win4Mul16_len hz1 hz1))) hg1) hg1)
  have hzD2 : (reduce512_8 (win4Mul16 (pfSub8 (pfDbl8 (reduce512_8 (win4Mul16 z2 z2))) r2.dblGneg)
      r2.dblGneg)).length = 8 :=
    c2Reduce512_len (c2Win4Mul16_len (c2PfSub8_len (c2PfDbl8_len (c2Reduce512_len
      (c2Win4Mul16_len hz2 hz2))) hg2) hg2)
  have hzH1 : (let zDbl := reduce512_8 (win4Mul16 (pfSub8 (pfDbl8 (reduce512_8 (win4Mul16 z1 z1)))
      r1.dblGneg) r1.dblGneg)
      let neg := c2CmdNeg bs1 1 j; let d := pfDbl8 zDbl
      reduce512_8 (win4Mul16 (if neg then pfAdd8 d r1.hiC else pfSub8 d r1.hiC)
        (if neg then pfSub8 d r1.hiC else pfAdd8 d r1.hiC))).length = 8 := by
    dsimp only; have hd := c2PfDbl8_len hzD1
    split <;> exact c2Reduce512_len (c2Win4Mul16_len
      (by first | exact c2PfAdd8_len hd hhi1 | exact c2PfSub8_len hd hhi1)
      (by first | exact c2PfAdd8_len hd hhi1 | exact c2PfSub8_len hd hhi1))
  have hzH2 : (let zDbl := reduce512_8 (win4Mul16 (pfSub8 (pfDbl8 (reduce512_8 (win4Mul16 z2 z2)))
      r2.dblGneg) r2.dblGneg)
      let neg := c2CmdNeg bs2 1 j; let d := pfDbl8 zDbl
      reduce512_8 (win4Mul16 (if neg then pfAdd8 d r2.hiC else pfSub8 d r2.hiC)
        (if neg then pfSub8 d r2.hiC else pfAdd8 d r2.hiC))).length = 8 := by
    dsimp only; have hd := c2PfDbl8_len hzD2
    split <;> exact c2Reduce512_len (c2Win4Mul16_len
      (by first | exact c2PfAdd8_len hd hhi2 | exact c2PfSub8_len hd hhi2)
      (by first | exact c2PfAdd8_len hd hhi2 | exact c2PfSub8_len hd hhi2))
  have hzL1 : (c2CombRoundStep bs1 j z1 r1).2.length = 8 := by
    dsimp only [c2CombRoundStep]; have hd := c2PfDbl8_len hzH1
    split <;> exact c2Reduce512_len (c2Win4Mul16_len
      (by first | exact c2PfAdd8_len hd hlo1 | exact c2PfSub8_len hd hlo1)
      (by first | exact c2PfAdd8_len hd hlo1 | exact c2PfSub8_len hd hlo1))
  have hzL2 : (c2CombRoundStep bs2 j z2 r2).2.length = 8 := by
    dsimp only [c2CombRoundStep]; have hd := c2PfDbl8_len hzH2
    split <;> exact c2Reduce512_len (c2Win4Mul16_len
      (by first | exact c2PfAdd8_len hd hlo2 | exact c2PfSub8_len hd hlo2)
      (by first | exact c2PfAdd8_len hd hlo2 | exact c2PfSub8_len hd hlo2))
  refine ⟨?_, hzL1, hzL2⟩
  have hSplit2 : ∀ (p1 p2 p3 m1a m1b m2a m2b t1a t1b t2a t2b tp2 tp3 : List (BitVec 32)),
      m1a = 0xbf4#32 :: t1a → m1b = 0xbf4#32 :: t1b →
      m2a = 0xbf4#32 :: t2a → m2b = 0xbf4#32 :: t2b →
      p2 = 0xd5e#32 :: tp2 → p3 = 0xd6a#32 :: tp3 →
      c2RtlTraceCycles m1a 0xd5e#32 = c2RtlTraceCycles m1b 0xd5e#32 →
      c2RtlTraceCycles m2a 0xd6a#32 = c2RtlTraceCycles m2b 0xd6a#32 →
      c2RtlTraceCycles (p1 ++ m1a ++ p2 ++ m2a ++ p3) ep =
      c2RtlTraceCycles (p1 ++ m1b ++ p2 ++ m2b ++ p3) ep := by
    intro p1 p2 p3 m1a m1b m2a m2b t1a t1b t2a t2b tp2 tp3 hm1a hm1b hm2a hm2b hp2 hp3 hc1 hc2
    have hR : ∀ (a b c d e : List (BitVec 32)), a ++ b ++ c ++ d ++ e = a ++
      (b ++ (c ++ (d ++ e))) :=
      fun _ _ _ _ _ => by simp only [List.append_assoc]
    rw [hR, hR,
      c2Rtl_append_cons (show m1a ++
        (p2 ++ (m2a ++ p3)) = 0xbf4#32 :: (t1a ++ (p2 ++ (m2a ++ p3))) by rw [hm1a]; rfl),
      c2Rtl_append_cons (show m1b ++
        (p2 ++ (m2b ++ p3)) = 0xbf4#32 :: (t1b ++ (p2 ++ (m2b ++ p3))) by rw [hm1b]; rfl),
      c2Rtl_append_cons (show p2 ++
        (m2a ++ p3) = 0xd5e#32 :: (tp2 ++ (m2a ++ p3)) by rw [hp2]; rfl),
      c2Rtl_append_cons (show p2 ++
        (m2b ++ p3) = 0xd5e#32 :: (tp2 ++ (m2b ++ p3)) by rw [hp2]; rfl),
      c2Rtl_append_cons (show m2a ++ p3 = 0xbf4#32 :: (t2a ++ p3) by rw [hm2a]; rfl),
      c2Rtl_append_cons (show m2b ++ p3 = 0xbf4#32 :: (t2b ++ p3) by rw [hm2b]; rfl),
      c2Rtl_append_cons hp3, c2Rtl_append_cons hp3, hc1, hc2]
  have hRe : ∀ (p1 m1 bc m2 : List (BitVec 32)),
      p1 ++ m1 ++ (purePcs ([0xd5e, 0xd60].map (BitVec.ofNat 32))).map Prod.fst ++ bc ++
      (purePcs ([0xd62, 0xd64, 0xd66, 0xd68].map (BitVec.ofNat 32))).map Prod.fst ++
      m2 ++ (purePcs ([0xd6a, 0xd6c, 0xd6e, 0xd70].map (BitVec.ofNat 32))).map Prod.fst =
      p1 ++ m1 ++ (0xd5e#32 :: (0xd60#32 :: bc ++ [0xd62#32, 0xd64#32, 0xd66#32, 0xd68#32])) ++
      m2 ++ [0xd6a#32, 0xd6c#32, 0xd6e#32, 0xd70#32] := fun _ _ _ _ => by
    simp only [purePcs, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]
  obtain ⟨t1a, ht1a⟩ := c2MaddTr_pcs_cons (c2CmdNeg bs1 1 j) true true false _ r1.hiC
  obtain ⟨t1b, ht1b⟩ := c2MaddTr_pcs_cons (c2CmdNeg bs2 1 j) true true false _ r2.hiC
  obtain ⟨t2a, ht2a⟩ := c2MaddTr_pcs_cons (c2CmdNeg bs1 0 j) false (decide (j ≠ 0)) true _ r1.loC
  obtain ⟨t2b, ht2b⟩ := c2MaddTr_pcs_cons (c2CmdNeg bs2 0 j) false (decide (j ≠ 0)) true _ r2.loC
  have hc1 := c2MaddTr_rtlCycles_eq (c2CmdNeg bs1 1 j) (c2CmdNeg bs2 1 j) true true false
    _ _ _ _ hzD1 hhi1 hzD2 hhi2 0xd5e#32
  have hc2 :=
    c2MaddTr_rtlCycles_eq (c2CmdNeg bs1 0 j) (c2CmdNeg bs2 0 j) false (decide (j ≠ 0)) true
    _ _ _ _ hzH1 hlo1 hzH2 hlo2 0xd6a#32
  unfold c2CombRoundStep
  generalize feSqrTr 2 = fs2
  generalize feMulTr 2 = fm2
  generalize c2WaitEvTr 8#32 = w8
  generalize c2WaitEvTr 16#32 = w16
  generalize c2FeDblTr = fd2
  simp only [List.map_append]
  rw [c2SubPopX18PushX16Tr_pcs (c2PfDbl8_len (c2Reduce512_len (c2Win4Mul16_len hz1 hz1))) hg1
      (c2PfDbl8_len (c2Reduce512_len (c2Win4Mul16_len hz2 hz2))) hg2,
    c2BcastCmdTr_pcs (c2CmdOfWords bs1 1 j) (c2CmdOfWords bs2 1 j),
    c2BcastCmdTr_pcs (c2CmdOfWords bs1 0 j) (c2CmdOfWords bs2 0 j), hRe, hRe]
  exact hSplit2 _ _ _ _ _ _ _ t1a t1b t2a t2b _ _ ht1a ht1b ht2a ht2b rfl rfl hc1 hc2

private theorem c2CombLoopTrace_pcs_cons (bs z : List (BitVec 32)) (r : Core2CombRound)
    (rest : List Core2CombRound) :
    ∃ t, (c2CombLoopTrace bs z (r :: rest)).1.map Prod.fst = 0xd2c#32 :: t := by
  unfold c2CombLoopTrace c2CombRoundStep
  simp only [List.map_append]
  have hpre : (purePcs ([0xd2c, 0xd2e, 0xd30].map (BitVec.ofNat 32))).map Prod.fst =
      [0xd2c#32, 0xd2e#32, 0xd30#32] := rfl
  rw [hpre]
  simp only [List.cons_append]
  exact ⟨_, rfl⟩

private theorem c2CombLoopTrace_rtlCycles_eq (bs1 bs2 z1 z2 : List (BitVec 32))
    (rs1 rs2 : List Core2CombRound) (hz1 : z1.length = 8) (hz2 : z2.length = 8)
    (hl : rs1.length = rs2.length) (hv1 : ∀ r ∈ rs1, r.Valid) (hv2 : ∀ r ∈ rs2, r.Valid) :
    c2RtlTraceCycles ((c2CombLoopTrace bs1 z1 rs1).1.map Prod.fst) 0xd74#32 =
    c2RtlTraceCycles ((c2CombLoopTrace bs2 z2 rs2).1.map Prod.fst) 0xd74#32 ∧
    (c2CombLoopTrace bs1 z1 rs1).2.length = 8 ∧
    (c2CombLoopTrace bs2 z2 rs2).2.length = 8 := by
  induction rs1 generalizing z1 z2 rs2 with
  | nil =>
    cases rs2 with
    | nil => exact ⟨rfl, hz1, hz2⟩
    | cons _ _ => simp at hl
  | cons r1 t1 ih =>
    cases rs2 with
    | nil => simp at hl
    | cons r2 t2 =>
      have htl : t1.length = t2.length := by simpa using hl
      have hStep := fun ep => c2CombRoundStep_rtlCycles_eq bs1 bs2 z1 z2 t1.length r1 r2
        hz1 hz2 (hv1 r1 List.mem_cons_self) (hv2 r2 List.mem_cons_self) ep
      have hS1 := hStep 0xd74#32
      have hS2 := hStep 0xd2c#32
      obtain ⟨hRest, hzE1, hzE2⟩ := ih _ _ t2 hS1.2.1 (htl ▸ hS1.2.2) htl
        (fun r hr => hv1 r (List.mem_cons_of_mem _ hr))
        (fun r hr => hv2 r (List.mem_cons_of_mem _ hr))
      refine ⟨?_, hzE1, by simp only [c2CombLoopTrace]; exact hzE2⟩
      simp only [c2CombLoopTrace, List.map_append]
      cases t1 with
      | nil =>
        cases t2 with
        | nil => simpa [c2CombLoopTrace] using hS1.1
        | cons _ _ => simp at htl
      | cons a1 s1 =>
        cases t2 with
        | nil => simp at htl
        | cons a2 s2 =>
          obtain ⟨l1, hl1⟩ :=
            c2CombLoopTrace_pcs_cons bs1 (c2CombRoundStep bs1 (a1 :: s1).length z1 r1).2 a1 s1
          obtain ⟨l2, hl2⟩ :=
            c2CombLoopTrace_pcs_cons bs2 (c2CombRoundStep bs2 (a2 :: s2).length z2 r2).2 a2 s2
          rw [c2Rtl_append_cons hl1, c2Rtl_append_cons hl2, hS2.1, hRest, htl]

private theorem c2Phase4InitTr_pcs_cons (z : List (BitVec 32)) :
    ∃ t, (c2Phase4InitTr z).map Prod.fst = 0xd74#32 :: t := by
  unfold c2Phase4InitTr
  simp only [List.map_append]
  have hpre : (purePcs ([0xd74, 0xd76, 0xd7a, 0xd7e, 0xd80, 0xd82, 0xd84,
    0xd86].map (BitVec.ofNat 32))).map Prod.fst =
      [0xd74#32, 0xd76#32, 0xd7a#32, 0xd7e#32, 0xd80#32, 0xd82#32, 0xd84#32, 0xd86#32] := rfl
  rw [hpre]
  simp only [List.cons_append]
  exact ⟨_, rfl⟩

private theorem c2Rtl_split5 {a1 b1 c1 d1 e1 a2 b2 c2 d2 e2 tb1 tb2 tc1 tc2 : List (BitVec 32)}
    (hb1 : b1 = 0xd2c#32 :: tb1) (hb2 : b2 = 0xd2c#32 :: tb2)
    (hc1 : c1 = 0xd74#32 :: tc1) (hc2 : c2 = 0xd74#32 :: tc2)
    (ha : c2RtlTraceCycles a1 0xd2c#32 = c2RtlTraceCycles a2 0xd2c#32)
    (hb : c2RtlTraceCycles b1 0xd74#32 = c2RtlTraceCycles b2 0xd74#32)
    (hce : c1 = c2) (hde : d1 = d2) (hee : e1 = e2) :
    c2RtlTraceCycles (a1 ++ b1 ++ c1 ++ d1 ++ e1) 0xe94#32 =
    c2RtlTraceCycles (a2 ++ b2 ++ c2 ++ d2 ++ e2) 0xe94#32 := by
  have hR : ∀ (a b c d e : List (BitVec 32)), a ++ b ++ c ++ d ++ e = a ++ (b ++ (c ++ d ++ e)) :=
    fun _ _ _ _ _ => by simp only [List.append_assoc]
  rw [hR, hR,
    c2Rtl_append_cons (show b1 ++
      (c1 ++ d1 ++ e1) = 0xd2c#32 :: (tb1 ++ (c1 ++ d1 ++ e1)) by rw [hb1]; rfl),
    c2Rtl_append_cons (show b2 ++
      (c2 ++ d2 ++ e2) = 0xd2c#32 :: (tb2 ++ (c2 ++ d2 ++ e2)) by rw [hb2]; rfl),
    c2Rtl_append_cons (show c1 ++ d1 ++ e1 = 0xd74#32 :: (tc1 ++ d1 ++ e1) by rw [hc1]; rfl),
    c2Rtl_append_cons (show c2 ++ d2 ++ e2 = 0xd74#32 :: (tc2 ++ d2 ++ e2) by rw [hc2]; rfl),
    ha, hb, hce, hde, hee]

public section

/-- **Exact RTL-Cycle-Balanced Timing Constant-Time on Core 2 (`core2FullTr_rtlCycles_const`):**
For ANY two valid witnesses `w1, w2`, the complete `ed25519_4core_c2` execution trace from
`0x0000` to `.Lc2_done` (`0x0e94`) takes the **exact same `qPicoRv32` RTL cycle count**! -/
theorem core2FullTr_rtlCycles_const (w1 w2 : Core2Witness) (h1 : w1.Valid) (h2 : w2.Valid) :
    c2RtlTraceCycles ((core2FullTr w1).map Prod.fst) 0xe94#32 =
    c2RtlTraceCycles ((core2FullTr w2).map Prod.fst) 0xe94#32 := by
  rcases h1 with ⟨hr1, hc1, hcr1, hcrV1, hsg1, hd1, hx1, hy1⟩
  rcases h2 with ⟨hr2, hc2, hcr2, hcrV2, hsg2, hd2, hx2, hy2⟩
  have hZ21Len : ∀ w : Core2Witness, w.initLoC.length = 8 → (c2Phase1InitTr w).2.length = 8 := by
    intro w hwc; dsimp only [c2Phase1InitTr]
    have hd := c2PfDbl8_len (a := [4#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32]) (by decide)
    split <;> exact c2Reduce512_len (c2Win4Mul16_len
      (by first | exact c2PfAdd8_len hd hwc | exact c2PfSub8_len hd hwc)
      (by first | exact c2PfAdd8_len hd hwc | exact c2PfSub8_len hd hwc))
  have hP1 := c2Phase1InitTr_rtlCycles_eq w1 w2 hr1 hc1 hr2 hc2
  obtain ⟨hLp, hzE1, hzE2⟩ := c2CombLoopTrace_rtlCycles_eq
    (c2BuildCombWords w1.rWords) (c2BuildCombWords w2.rWords)
    (c2Phase1InitTr w1).2 (c2Phase1InitTr w2).2 w1.combRounds w2.combRounds
    (hZ21Len w1 hc1) (hZ21Len w2 hc2) (hcr1.trans hcr2.symm) hcrV1 hcrV2
  obtain ⟨hb1, hhb1⟩ : ∃ t, (c2CombLoopTrace (c2BuildCombWords w1.rWords) (c2Phase1InitTr w1).2
      w1.combRounds).1.map Prod.fst = 0xd2c#32 :: t := by
    cases h : w1.combRounds with
    | nil => rw [h] at hcr1; simp at hcr1
    | cons r t => exact c2CombLoopTrace_pcs_cons _ _ r t
  obtain ⟨hb2, hhb2⟩ : ∃ t, (c2CombLoopTrace (c2BuildCombWords w2.rWords) (c2Phase1InitTr w2).2
      w2.combRounds).1.map Prod.fst = 0xd2c#32 :: t := by
    cases h : w2.combRounds with
    | nil => rw [h] at hcr2; simp at hcr2
    | cons r t => exact c2CombLoopTrace_pcs_cons _ _ r t
  obtain ⟨m0, hm0⟩ : ∃ x : BitVec 32, x = 0xffffffff#32 := ⟨_, rfl⟩
  obtain ⟨f0, hf0⟩ : ∃ x : BitVec 32, x = 0xffffffed#32 := ⟨_, rfl⟩
  let zE1 := (c2CombLoopTrace (c2BuildCombWords w1.rWords) (c2Phase1InitTr w1).2 w1.combRounds).2
  let zE2 := (c2CombLoopTrace (c2BuildCombWords w2.rWords) (c2Phase1InitTr w2).2 w2.combRounds).2
  let sg1 := c2SgLoopTrace m0 f0 ((c2FoldZ zE1).getD 0 0#32) w1.sgF0G0
  let sg2 := c2SgLoopTrace m0 f0 ((c2FoldZ zE2).getD 0 0#32) w2.sgF0G0
  obtain ⟨hP4Eq, hSgEq, _⟩ := core2_nonMadd_phases_pc_uniform zE1 zE2 hzE1 hzE2
    m0 f0 ((c2FoldZ zE1).getD 0 0#32) m0 f0 ((c2FoldZ zE2).getD 0 0#32)
    w1.fSign w2.fSign w1.sgF0G0 w2.sgF0G0 (hsg1.trans hsg2.symm)
    w1.dFinal w1.xRaw w1.yRaw w2.dFinal w2.xRaw w2.yRaw hd1 hx1 hy1 hd2 hx2 hy2
  obtain ⟨_, _, hP5Eq⟩ := core2_nonMadd_phases_pc_uniform zE1 zE2 hzE1 hzE2
    sg1.2.1 sg1.2.2.1 sg1.2.2.2 sg2.2.1 sg2.2.2.1 sg2.2.2.2
    w1.fSign w2.fSign w1.sgF0G0 w2.sgF0G0 (hsg1.trans hsg2.symm)
    w1.dFinal w1.xRaw w1.yRaw w2.dFinal w2.xRaw w2.yRaw hd1 hx1 hy1 hd2 hx2 hy2
  obtain ⟨tc1, htc1⟩ := c2Phase4InitTr_pcs_cons zE1
  obtain ⟨tc2, htc2⟩ := c2Phase4InitTr_pcs_cons zE2
  unfold core2FullTr
  rw [← hm0, ← hf0]
  simp only [List.map_append]
  exact c2Rtl_split5 hhb1 hhb2 htc1 htc2 hP1 hLp hP4Eq hSgEq hP5Eq

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
