/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Helpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Grind
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.RashomonUq.BoltzmannPipsPass4`: Pass-4 Tail Bound & `RuqRatCert` Assembly

Verifies Pass 4 (`RUQ1_FLAG_TAIL_BOUND`) of `ruq_check_boltzmann_pips` (`<= std3`, `0` sorry,
`0` maxHeartbeats) and assembles the standalone `decodeRuqPoolWords`, `decodeRuqCertWords`,
`decodeRuqOutWords`, and `RuqRatCert P C O` witness for `ruqCheckBoltzmannPipsSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.BoltzmannPipsPass4

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Src.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.RatBridge
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Shared Context, Scratch-4 Split, & Output Reconstruction Helpers -/

public structure BpCtx (pws cws : List (BitVec 64)) (wLen : Nat) where
  nRawBV : BitVec 64
  ncBV : BitVec 64
  npBV : BitVec 64
  kcBV : BitVec 64
  flagsBV : BitVec 64
  nEffBV : BitVec 64
  gammaBV : BitVec 64
  unseenBV : BitVec 64
  kMinBV : BitVec 64
  mBV : BitVec 64
  dkOff : BitVec 64
  dcsetOff : BitVec 64
  ehiOff : BitVec 64
  wloOff : BitVec 64
  whiOff : BitVec 64
  ploOff : BitVec 64
  phiOff : BitVec 64
  scrOff : BitVec 64
  hnRawEq : nRawBV = pws.getD 2 0#64
  hncEq : ncBV = pws.getD 4 0#64
  hnpEq : npBV = pws.getD 5 0#64
  hkcEq : kcBV = pws.getD 6 0#64
  hflEq : flagsBV = pws.getD 7 0#64
  hnEffEq : nEffBV = pws.getD 8 0#64
  hgamEq : gammaBV = pws.getD 9 0#64
  hunEq : unseenBV = pws.getD 10 0#64
  hkMinEq : kMinBV = pws.getD 11 0#64
  hmEq : mBV = cws.getD 2 0#64
  hdk : dkOff.toNat = ruqCertHdrWords + npBV.toNat + 2 * mBV.toNat
  hdcset : dcsetOff.toNat = ruqCertHdrWords + npBV.toNat + 3 * mBV.toNat
  hehi : ehiOff.toNat = ruqOutHdrWords + mBV.toNat
  hwlo : wloOff.toNat = ruqOutHdrWords + 2 * mBV.toNat
  hwhi : whiOff.toNat = ruqOutHdrWords + 3 * mBV.toNat
  hplo : ploOff.toNat = ruqOutHdrWords + 4 * mBV.toNat
  hphi : phiOff.toNat = ruqOutHdrWords + 4 * mBV.toNat + ncBV.toNat
  hscr : scrOff.toNat = ruqOutHdrWords + 4 * mBV.toNat + 2 * ncBV.toNat
  hPoolHdr : PoolHdrValid pws
  hCertHdr : CertHdrValid pws cws
  hDedup : DedupValid pws cws
  hwFit : scrOff.toNat + 4 ≤ wLen

public theorem bp_bv_add_toNat_small {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

public theorem bp_bv_add1_toNat {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + (1 : BitVec 64)).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

public theorem bp_getElem_eq_getD_eq (l : List (BitVec 64)) {i j : Nat}
    (hi : i < l.length) (heq : i = j) : l[i]'hi = l.getD j 0#64 := by
  subst heq; simp [List.getD_eq_getElem?_getD, hi]

public theorem bp_getD_set_eq (l : List (BitVec 64)) {i : Nat} (v : BitVec 64)
    (hi : i < l.length) : (l.set i v).getD i 0#64 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]; rfl

public theorem bp_getD_set_ne (l : List (BitVec 64)) {i j : Nat} (v : BitVec 64)
    (hne : i ≠ j) : (l.set i v).getD j 0#64 = l.getD j 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem bv_addr_mul8 (x : BitVec 64) : BitVec.ofNat 64 (8 * x.toNat) = x * 8#64 := by
  rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.mul_comm]; rfl

private theorem bv_addr_step (p a : BitVec 64) : p + a * 8#64 + 8 = p + (a + 1#64) * 8#64 := by
  rw [BitVec.add_assoc, BitVec.add_mul, BitVec.one_mul]; rfl

private theorem bv_addr_step_k (p a k : BitVec 64) :
    p + (a + k) * 8#64 + 8 = p + (a + (k + 1#64)) * 8#64 := by
  rw [bv_addr_step, BitVec.add_assoc]

private theorem list_drop_cons_getD {l : List (BitVec 64)} {n : Nat} (h : n < l.length) :
    l.drop n = l.getD n 0#64 :: l.drop (n + 1) := by
  rw [List.drop_eq_getElem_cons h, bp_getElem_eq_getD_eq l h rfl]

public theorem bp_array64_join_scr4 (p scrOffBV : BitVec 64)
    (wMain wTail : List (BitVec 64)) (s0 s1 s2 s3 : BitVec 64)
    (hml : wMain.length = scrOffBV.toNat) (hbig : scrOffBV.toNat + 4 < 2 ^ 60) :
    (array64 p wMain ⋆
     cell64 (p + scrOffBV * 8#64) s0 ⋆
     cell64 (p + (scrOffBV + 1#64) * 8#64) s1 ⋆
     cell64 (p + (scrOffBV + 2#64) * 8#64) s2 ⋆
     cell64 (p + (scrOffBV + 3#64) * 8#64) s3 ⋆
     array64 (p + (scrOffBV + 4#64) * 8#64) wTail) =
    array64 p (wMain ++ [s0, s1, s2, s3] ++ wTail) := by
  have _ := hbig
  rw [List.append_assoc, array64_append, hml, bv_addr_mul8]
  simp only [List.cons_append, List.nil_append, array64_cons]
  have ha1 : p + scrOffBV * 8#64 + 8 = p + (scrOffBV + 1#64) * 8#64 := bv_addr_step p scrOffBV
  have ha2 : p + (scrOffBV + 1#64) * 8#64 + 8 = p + (scrOffBV + 2#64) * 8#64 :=
    bv_addr_step_k p scrOffBV 1#64
  have ha3 : p + (scrOffBV + 2#64) * 8#64 + 8 = p + (scrOffBV + 3#64) * 8#64 :=
    bv_addr_step_k p scrOffBV 2#64
  have ha4 : p + (scrOffBV + 3#64) * 8#64 + 8 = p + (scrOffBV + 4#64) * 8#64 :=
    bv_addr_step_k p scrOffBV 3#64
  rw [ha1, ha2, ha3, ha4]; fperm

public theorem bp_array64_split_scr4 (p scrOffBV : BitVec 64) (wws : List (BitVec 64))
    (hscr : scrOffBV.toNat + 4 ≤ wws.length) (hbig : scrOffBV.toNat + 4 < 2 ^ 60) :
    array64 p wws =
      (array64 p (wws.take scrOffBV.toNat) ⋆
       cell64 (p + scrOffBV * 8#64) (wws.getD scrOffBV.toNat 0#64) ⋆
       cell64 (p + (scrOffBV + 1#64) * 8#64) (wws.getD (scrOffBV.toNat + 1) 0#64) ⋆
       cell64 (p + (scrOffBV + 2#64) * 8#64) (wws.getD (scrOffBV.toNat + 2) 0#64) ⋆
       cell64 (p + (scrOffBV + 3#64) * 8#64) (wws.getD (scrOffBV.toNat + 3) 0#64) ⋆
       array64 (p + (scrOffBV + 4#64) * 8#64) (wws.drop (scrOffBV.toNat + 4))) := by
  have hle : scrOffBV.toNat ≤ wws.length := Nat.le_trans (Nat.le_add_right _ 4) hscr
  have hml : (wws.take scrOffBV.toNat).length = scrOffBV.toNat :=
    List.length_take.trans (Nat.min_eq_left hle)
  rw [bp_array64_join_scr4 p scrOffBV _ _ _ _ _ _ hml hbig, List.append_assoc]
  congr 1
  have h0 : scrOffBV.toNat < wws.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hscr
  have h1 : scrOffBV.toNat + 1 < wws.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hscr
  have h2 : scrOffBV.toNat + 2 < wws.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hscr
  have h3 : scrOffBV.toNat + 3 < wws.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hscr
  conv => lhs; rw [← List.take_append_drop scrOffBV.toNat wws]
  rw [list_drop_cons_getD h0, list_drop_cons_getD h1, list_drop_cons_getD h2,
    list_drop_cons_getD h3]
  rfl

/-- Shared post-Pass-3 invariant passed into Pass 4 (`<= std3`). -/
@[expose] public def BpPre4Inv (pws cws wM : List (BitVec 64)) (eRef zLo zHi : BitVec 64) : Prop :=
  let nComps := (pws.getD 4 0#64).toNat
  let mDedup := (cws.getD 2 0#64).toNat
  let kCap := (pws.getD 6 0#64).toNat
  let nPool := (pws.getD 5 0#64).toNat
  let dkOff := ruqCertHdrWords + nPool + 2 * mDedup
  let dcsetOff := dkOff + mDedup
  let eloOff := ruqOutHdrWords
  let ehiOff := eloOff + mDedup
  let wloOff := ehiOff + mDedup
  let whiOff := wloOff + mDedup
  let ploOff := whiOff + mDedup
  let phiOff := ploOff + nComps
  wM.length = ruqOutHdrWords + 4 * mDedup + 2 * nComps ∧
  wM.getD 4 0#64 = eRef ∧ wM.getD 5 0#64 = zLo ∧ wM.getD 6 0#64 = zHi ∧
  f64IsFinite eRef = true ∧ f64IsFinite zLo = true ∧ f64IsFinite zHi = true ∧
  (0 : Rat) < f64ValRat zLo ∧ f64ValRat zLo ≤ f64ValRat zHi ∧
  EbicValid pws cws wM ∧
  (∀ m < mDedup,
    let wl := wM.getD (wloOff + m) 0#64
    let wh := wM.getD (whiOff + m) 0#64
    f64IsFinite wl = true ∧ 0 ≤ f64ValRat wl ∧ f64ValRat wl ≤ 1 ∧
    f64IsFinite wh = true ∧ 0 ≤ f64ValRat wh ∧ f64ValRat wh ≤ 1) ∧
  (∃ uLo uHi : Fin mDedup → Rat,
    (∀ m : Fin mDedup,
      ExpNegBracket
        ((1 / 2) * (f64ValRat (wM.getD (eloOff + m.val) 0#64) - f64ValRat eRef))
        ((1 / 2) * (f64ValRat (wM.getD (ehiOff + m.val) 0#64) - f64ValRat eRef))
        (uLo m) (uHi m)) ∧
    f64ValRat zLo ≤ finSum uLo ∧ finSum uHi ≤ f64ValRat zHi ∧
    (∀ m : Fin mDedup,
      f64ValRat (wM.getD (wloOff + m.val) 0#64) ≤ uLo m / f64ValRat zHi ∧
      (f64ValRat (wM.getD (whiOff + m.val) 0#64) = 1 ∨
        uHi m / f64ValRat zLo ≤ f64ValRat (wM.getD (whiOff + m.val) 0#64)))) ∧
  (∀ c : Fin nComps,
    let pl := wM.getD (ploOff + c.val) 0#64
    let ph := wM.getD (phiOff + c.val) 0#64
    f64IsFinite pl = true ∧ 0 ≤ f64ValRat pl ∧ f64ValRat pl ≤ 1 ∧
    f64IsFinite ph = true ∧ 0 ≤ f64ValRat ph ∧ f64ValRat ph ≤ 1 ∧
    let dcs (m : Fin mDedup) : List Nat :=
      (List.range (cws.getD (dkOff + m.val) 0#64).toNat).map fun t =>
        (cws.getD (dcsetOff + m.val * kCap + t) 0#64).toNat
    f64ValRat pl ≤
      finSum (fun m : Fin mDedup =>
        if c.val ∈ dcs m then f64ValRat (wM.getD (wloOff + m.val) 0#64) else 0) ∧
    (f64ValRat ph = 1 ∨
      finSum (fun m : Fin mDedup =>
        if c.val ∈ dcs m then f64ValRat (wM.getD (whiOff + m.val) 0#64) else 0) ≤ f64ValRat ph))

private theorem add_mul2 (a n : Nat) : a + 2 * n = a + n + n := by
  rw [Nat.two_mul, ← Nat.add_assoc]

private theorem add_mul3 (a n : Nat) : a + 3 * n = a + n + n + n := by
  rw [Nat.succ_mul, ← Nat.add_assoc, add_mul2]

private theorem add_mul4 (a n : Nat) : a + 4 * n = a + n + n + n + n := by
  rw [Nat.succ_mul, ← Nat.add_assoc, add_mul3]

private theorem hdr8_sub4 (a b : Nat) : ruqOutHdrWords + a + b - 4 = 4 + a + b := by
  rw [show ruqOutHdrWords = 4 + 4 from rfl, Nat.add_assoc 4 4 a, Nat.add_assoc 4 (4 + a) b,
    Nat.add_sub_cancel_left]

private theorem hdr8_ge4 (a b : Nat) : 4 ≤ ruqOutHdrWords + a + b :=
  Nat.le_trans (by decide : 4 ≤ ruqOutHdrWords)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

private theorem hdr8_lt7 (a b : Nat) : 7 < ruqOutHdrWords + a + b :=
  Nat.lt_of_lt_of_le (by decide : 7 < ruqOutHdrWords)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

private theorem hdr8_ge8_add (k : Nat) : 8 ≤ ruqOutHdrWords + k := Nat.le_add_right 8 k

private theorem finSum_cast {n1 n2 : Nat} (hn : n1 = n2) (f : Fin n2 → Rat) :
    finSum (fun i : Fin n1 => f ⟨i.val, hn ▸ i.isLt⟩) = finSum f := by
  subst hn; rfl

private theorem finSum_cset_eq {n1 n2 : Nat} (hn : n1 = n2) (c : Nat)
    (s1 : Fin n1 → List Nat) (s2 : Nat → List Nat) (w1 : Fin n1 → Rat) (w2 : Nat → Rat)
    (hs : ∀ m : Fin n1, s1 m = s2 m.val) (hw : ∀ m : Fin n1, w1 m = w2 m.val) :
    finSum (fun m : Fin n1 => if c ∈ s1 m then w1 m else 0) =
    finSum (fun m : Fin n2 => if c ∈ s2 m.val then w2 m.val else 0) := by
  subst hn; exact finSum_congr fun m => by rw [hs m, hw m]

private theorem hdrOut_drop_take {mDedup nComps : Nat}
    {wM wTail : List (BitVec 64)} {a0 a1 a2 a3 : BitVec 64}
    (hwML : wM.length = ruqOutHdrWords + 4 * mDedup + 2 * nComps) :
    ((wM ++ [a0, a1, a2, a3] ++ wTail).drop 4).take (4 + 4 * mDedup + 2 * nComps) = wM.drop 4 := by
  have hdLen : (wM.drop 4).length = 4 + 4 * mDedup + 2 * nComps := by
    rw [List.length_drop, hwML, hdr8_sub4]
  rw [List.append_assoc, List.drop_append_of_le_length (hwML ▸ hdr8_ge4 _ _),
    List.take_append_of_le_length (Nat.le_of_eq hdLen.symm),
    List.take_of_length_le (Nat.le_of_eq hdLen)]

private theorem hdrOut_getD_ge4 {mDedup bestIdx nComps : Nat}
    {wM wTail : List (BitVec 64)} {a0 a1 a2 a3 : BitVec 64}
    (hwML : wM.length = ruqOutHdrWords + 4 * mDedup + 2 * nComps)
    {idx : Nat} (h4 : 4 ≤ idx) :
    let wws' := wM ++ [a0, a1, a2, a3] ++ wTail
    let hdrOut := [1#64, 0#64, BitVec.ofNat 64 mDedup, BitVec.ofNat 64 bestIdx] ++
      (wws'.drop 4).take (4 + 4 * mDedup + 2 * nComps)
    hdrOut.getD idx 0#64 = wM.getD idx 0#64 := by
  dsimp only
  rw [hdrOut_drop_take hwML, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right h4, List.getElem?_drop]
  change (wM[4 + (idx - 4)]?).getD 0#64 = _
  rw [Nat.add_sub_of_le h4]

private theorem assemble_final_ruq_witness
    {pws cws wM wTail : List (BitVec 64)} {wLen : Nat}
    {eRef zLo zHi tailBit a0 a1 a2 a3 : BitVec 64}
    (ctx : BpCtx pws cws wLen)
    (hPre : BpPre4Inv pws cws wM eRef zLo zHi)
    (htailF : f64IsFinite tailBit = true)
    (htail0 : 0 ≤ f64ValRat tailBit) (htail1 : f64ValRat tailBit ≤ 1)
    (hTailRat : ((pws.getD 7 0#64 &&& ruqFlagTailBound) != 0#64) = true →
      ∀ (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C),
        decodeRuqPoolWords pws = some P → decodeRuqCertWords P cws = some C →
        O.eRef = f64ValRat eRef → O.zLo = f64ValRat zLo → O.tailHi = f64ValRat tailBit →
        TailStepRat P C O) :
    let wM' := wM.set 7 tailBit
    let wws' := wM' ++ [a0, a1, a2, a3] ++ wTail
    ∃ (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C),
      decodeRuqPoolWords pws = some P ∧ decodeRuqCertWords P cws = some C ∧
      let hdrOut : List (BitVec 64) :=
        [1#64, 0#64, BitVec.ofNat 64 C.mDedup, BitVec.ofNat 64 C.bestIdx.val] ++
          (wws'.drop 4).take (4 + 4 * C.mDedup + 2 * P.nComps)
      decodeRuqOutWords P C hdrOut = some O ∧ RuqRatCert P C O := by
  obtain ⟨P, hdecP, hPnR, hPp, hPnc, hPnp, hPkc, hPfl, hPne, hPgam, hPun, hPkmin, hPcid, hPpool⟩ :=
    decodeRuqPoolWords_of_valid ctx.hPoolHdr ctx.hDedup
  obtain ⟨C, hdecC, hCm, hCbest, hCtol, hCmap, hCrep⟩ :=
    decodeRuqCertWords_of_valid ctx.hCertHdr ctx.hDedup hPnp hPkc
  rcases hPre with ⟨hwML, h4Eq, h5Eq, h6Eq, heRefF, hzLoF, hzHiF, hzLoPos, hzLe, hEbVal,
    hWBounds, ⟨uLo, uHi, huBr, hzLoLe, hzHiGe, hWRel⟩, hPip⟩
  have hM'L : (wM.set 7 tailBit).length = ruqOutHdrWords + 4 * C.mDedup + 2 * P.nComps := by
    rw [List.length_set, hwML, hCm, hPnc]
  let wM' := wM.set 7 tailBit
  let wws' := wM' ++ [a0, a1, a2, a3] ++ wTail
  let hdrOut : List (BitVec 64) :=
    [1#64, 0#64, BitVec.ofNat 64 C.mDedup, BitVec.ofNat 64 C.bestIdx.val] ++
      (wws'.drop 4).take (4 + 4 * C.mDedup + 2 * P.nComps)
  have hHdrLen : hdrOut.length = ruqOutHdrWords + 4 * C.mDedup + 2 * P.nComps := by
    dsimp only [hdrOut, wws']
    rw [List.length_append, hdrOut_drop_take hM'L, List.length_drop, hM'L, hdr8_sub4]
    change 4 + (4 + 4 * C.mDedup + 2 * P.nComps) = _
    rw [← Nat.add_assoc, ← Nat.add_assoc]; rfl
  have hHdrGet : ∀ idx, 4 ≤ idx → hdrOut.getD idx 0#64 = wM'.getD idx 0#64 := fun idx h4 =>
    hdrOut_getD_ge4 (wM := wM') (wTail := wTail) hM'L h4
  have hHdr7 : hdrOut.getD 7 0#64 = tailBit := by
    rw [hHdrGet 7 (by decide)]
    exact bp_getD_set_eq wM tailBit (hwML ▸ hdr8_lt7 _ _)
  have hHdrNe7 : ∀ idx, 4 ≤ idx → idx ≠ 7 → hdrOut.getD idx 0#64 = wM.getD idx 0#64 :=
    fun idx h4 hne => by rw [hHdrGet idx h4]; exact bp_getD_set_ne wM tailBit hne.symm
  have hHdrGe8 : ∀ idx, 8 ≤ idx → hdrOut.getD idx 0#64 = wM.getD idx 0#64 := fun idx h8 =>
    hHdrNe7 idx (Nat.le_trans (by decide) h8) (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h8))
  have hGe8Add : ∀ {a b : Nat}, 8 ≤ a → 8 ≤ a + b := fun h => Nat.le_trans h (Nat.le_add_right _ _)
  have hHdr4 : hdrOut.getD 4 0#64 = eRef := (hHdrNe7 4 (by decide) (by decide)).trans h4Eq
  have hHdr5 : hdrOut.getD 5 0#64 = zLo := (hHdrNe7 5 (by decide) (by decide)).trans h5Eq
  have hHdr6 : hdrOut.getD 6 0#64 = zHi := (hHdrNe7 6 (by decide) (by decide)).trans h6Eq
  have hFinOk :
      (hdrOut.getD 0 0#64 == 1#64 && hdrOut.getD 1 0#64 == 0#64 &&
       hdrOut.getD 2 0#64 == BitVec.ofNat 64 C.mDedup &&
       hdrOut.getD 3 0#64 == BitVec.ofNat 64 C.bestIdx.val &&
       f64IsFinite (hdrOut.getD 4 0#64) && f64IsFinite (hdrOut.getD 5 0#64) &&
       f64IsFinite (hdrOut.getD 6 0#64) && f64IsFinite (hdrOut.getD 7 0#64) &&
       (List.range C.mDedup).all (fun m =>
         f64IsFinite (hdrOut.getD (ruqOutHdrWords + m) 0#64) &&
         f64IsFinite (hdrOut.getD (ruqOutHdrWords + C.mDedup + m) 0#64) &&
         f64IsFinite (hdrOut.getD (ruqOutHdrWords + C.mDedup + C.mDedup + m) 0#64) &&
         f64IsFinite (hdrOut.getD (ruqOutHdrWords + C.mDedup + C.mDedup + C.mDedup + m) 0#64)) &&
       (List.range P.nComps).all (fun c =>
         f64IsFinite (hdrOut.getD (ruqOutHdrWords + C.mDedup + C.mDedup + C.mDedup + C.mDedup + c)
           0#64) &&
         f64IsFinite (hdrOut.getD (ruqOutHdrWords + C.mDedup + C.mDedup + C.mDedup + C.mDedup +
           P.nComps + c) 0#64))) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hHdr4 ▸ heRefF⟩,
      hHdr5 ▸ hzLoF⟩, hHdr6 ▸ hzHiF⟩, hHdr7 ▸ htailF⟩, fun m hm => ?_⟩, fun c hc => ?_⟩
    · have he1 := hEbVal.2 m (hCm ▸ hm)
      have hw1 := hWBounds m (hCm ▸ hm)
      rw [hHdrGe8 _ (hdr8_ge8_add _), hHdrGe8 _ (hGe8Add (hdr8_ge8_add _)),
        hHdrGe8 _ (hGe8Add (hGe8Add (hdr8_ge8_add _))),
        hHdrGe8 _ (hGe8Add (hGe8Add (hGe8Add (hdr8_ge8_add _)))), hCm]
      exact ⟨⟨⟨he1.1, he1.2.1⟩, hw1.1⟩, hw1.2.2.2.1⟩
    · have hp1 := hPip ⟨c, hPnc ▸ hc⟩
      rw [hHdrGe8 _ (hGe8Add (hGe8Add (hGe8Add (hGe8Add (hdr8_ge8_add _))))),
        hHdrGe8 _ (hGe8Add (hGe8Add (hGe8Add (hGe8Add (hGe8Add (hdr8_ge8_add _)))))), hCm, hPnc]
      exact ⟨hp1.1, hp1.2.2.2.1⟩
  have hNotLt : ¬(hdrOut.length < ruqOutHdrWords + 4 * C.mDedup + 2 * P.nComps) :=
    hHdrLen ▸ Nat.lt_irrefl _
  have hdecO : ∃ O : RuqOutSpec P C, decodeRuqOutWords P C hdrOut = some O ∧
      O.eRef = f64ValRat eRef ∧ O.zLo = f64ValRat zLo ∧ O.zHi = f64ValRat zHi ∧
      O.tailHi = f64ValRat tailBit ∧
      (∀ m : Fin C.mDedup,
        O.ebicLo m = f64ValRat (wM.getD (ruqOutHdrWords + m.val) 0#64) ∧
        O.ebicHi m = f64ValRat (wM.getD (ruqOutHdrWords + C.mDedup + m.val) 0#64) ∧
        O.wLo m = f64ValRat (wM.getD (ruqOutHdrWords + 2 * C.mDedup + m.val) 0#64) ∧
        O.wHi m = f64ValRat (wM.getD (ruqOutHdrWords + 3 * C.mDedup + m.val) 0#64)) ∧
      (∀ c : Fin P.nComps,
        O.pipLo c = f64ValRat (wM.getD (ruqOutHdrWords + 4 * C.mDedup + c.val) 0#64) ∧
        O.pipHi c =
          f64ValRat (wM.getD (ruqOutHdrWords + 4 * C.mDedup + P.nComps + c.val) 0#64)) := by
    unfold decodeRuqOutWords
    simp only [hNotLt, ↓reduceIte, hFinOk, Bool.not_true, Bool.false_eq_true]
    refine ⟨_, rfl, by rw [hHdr4], by rw [hHdr5], by rw [hHdr6], by rw [hHdr7], fun m => ?_,
      fun c => ?_⟩
    · dsimp only
      rw [hHdrGe8 _ (hdr8_ge8_add _), hHdrGe8 _ (hGe8Add (hdr8_ge8_add _)),
        hHdrGe8 _ (hGe8Add (hGe8Add (hdr8_ge8_add _))),
        hHdrGe8 _ (hGe8Add (hGe8Add (hGe8Add (hdr8_ge8_add _)))), add_mul2, add_mul3]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · dsimp only
      rw [hHdrGe8 _ (hGe8Add (hGe8Add (hGe8Add (hGe8Add (hdr8_ge8_add _))))),
        hHdrGe8 _ (hGe8Add (hGe8Add (hGe8Add (hGe8Add (hGe8Add (hdr8_ge8_add _)))))), add_mul4]
      exact ⟨rfl, rfl⟩
  obtain ⟨O, hdecOEq, hOeRef, hOzLo, hOzHi, hOtail, hOm, hOc⟩ := hdecO
  refine ⟨P, C, O, hdecP, hdecC, hdecOEq, ?_⟩
  rcases ctx.hPoolHdr with ⟨_, _, _, hnR1, _, hp1, _, hnc1, _, hnp1, _, _, hkcNC, hkcP, _, _,
    hne2, _, hgam0, _, _, _⟩
  rcases ctx.hCertHdr with ⟨_, _, _, _, _, _, _, htol0, _, _, _, _⟩
  rcases ctx.hDedup with ⟨hCid, hDedM, hSL, hPoolA, hRepM⟩
  have hCsetLen : ∀ m : Fin C.mDedup, (C.cset m).length =
      (cws.getD (ruqCertHdrWords + P.nPool + 2 * C.mDedup + m.val) 0#64).toNat := fun m => by
    rw [(hCrep m).2.2, List.length_map, List.length_range, add_mul2]
  let dcs2 (k : Nat) : List Nat :=
    (List.range (cws.getD (ruqCertHdrWords + (pws.getD 5 0#64).toNat +
      2 * (cws.getD 2 0#64).toNat + k) 0#64).toNat).map fun t =>
        (cws.getD (ruqCertHdrWords + (pws.getD 5 0#64).toNat + 2 * (cws.getD 2 0#64).toNat +
          (cws.getD 2 0#64).toNat + k * (pws.getD 6 0#64).toNat + t) 0#64).toNat
  have hCsetEq : ∀ m : Fin C.mDedup, C.cset m = dcs2 m.val := fun m => by
    dsimp only [dcs2]; rw [(hCrep m).2.2]; simp only [hPnp, hCm, hPkc, add_mul2]
  refine ⟨hPnR ▸ hnR1, hPp ▸ hp1, hPnc ▸ hnc1, hPnp ▸ hnp1,
    by rw [hPkc, hPnc]; exact hkcNC, by rw [hPkc, hPp]; exact hkcP,
    hPne ▸ hne2, hPgam ▸ hgam0, hCtol ▸ htol0,
    fun j => by rw [hPcid j, hPnc]; exact hCid ⟨j.val, hPp ▸ j.isLt⟩,
    fun a => by
      have ha := hPoolA a.val (hPnp ▸ a.isLt)
      rw [(hPpool a).1, (hPpool a).2, List.length_map, List.length_range, hPkc]
      simp only [hPp, hPnp]; exact ⟨ha.2.1, ha.2.2.1⟩,
    fun m => by
      have hm := hDedM m.val (hCm ▸ m.isLt)
      rw [(hCrep m).2.1, hCsetLen m, (hCrep m).2.2, hPkc, hPnc]
      simp only [hPnp, hCm, add_mul2]; exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩,
    fun m hm => by
      have hsl := hSL m (hCm ▸ hm)
      rw [(hCrep ⟨m, Nat.lt_of_succ_lt hm⟩).2.2, (hCrep ⟨m + 1, hm⟩).2.2]
      simp only [hPnp, hCm, hPkc]; exact hsl,
    fun a => by
      have ha := hPoolA a.val (hPnp ▸ a.isLt)
      have hma : (C.mapIdx a).val = (cws.getD (ruqCertHdrWords + a.val) 0#64).toNat := hCmap a
      refine ⟨?_, ?_⟩
      · rw [(hPpool a).2, (hCrep (C.mapIdx a)).2.2, hma]
        have hfun : P.compId = fun j : Fin P.p => (pws.getD (ruqPoolHdrWords + j.val) 0#64).toNat :=
          funext hPcid
        rw [hfun]
        have hEqSet : ∀ {p' nc' np' kc' m' : Nat} (hp : p' = (pws.getD 3 0#64).toNat)
            (hnc : nc' = (pws.getD 4 0#64).toNat) (hnp : np' = (pws.getD 5 0#64).toNat)
            (hkc : kc' = (pws.getD 6 0#64).toNat) (hm : m' = (cws.getD 2 0#64).toNat),
            csetOf nc' (fun j : Fin p' => (pws.getD (ruqPoolHdrWords + j.val) 0#64).toNat)
              ((List.range (pws.getD (ruqPoolHdrWords + p' + np' + a.val) 0#64).toNat).map
                fun i =>
                  (pws.getD (ruqPoolHdrWords + p' + np' + np' + a.val * kc' + i) 0#64).toNat) =
            (List.range (cws.getD (ruqCertHdrWords + np' + m' + m' +
              (cws.getD (ruqCertHdrWords + a.val) 0#64).toNat) 0#64).toNat).map fun t =>
              (cws.getD (ruqCertHdrWords + np' + m' + m' + m' +
                (cws.getD (ruqCertHdrWords + a.val) 0#64).toNat * kc' + t) 0#64).toNat := by
          intro p' nc' np' kc' m' hp hnc hnp hkc hm
          subst hp hnc hnp hkc hm; exact ha.2.2.2.2.2.2
        exact hEqSet hPp hPnc hPnp hPkc hCm
      · rw [(hCrep (C.mapIdx a)).2.1, (hPpool a).1, hma]
        simp only [hPp, hPnp, hCm]; exact ha.2.2.2.2.2.1,
    fun m => by
      have hr := hRepM m.val (hCm ▸ m.isLt)
      refine ⟨Fin.ext ?_, ?_⟩
      · rw [hCmap (C.repIdx m), (hCrep m).1, hPnp]; exact hr.2.1
      · rw [(hCrep m).2.1, (hPpool (C.repIdx m)).1, (hCrep m).1]
        simp only [hPp, hPnp, hCm]; exact congrArg f64ValRat hr.2.2,
    hOzLo ▸ hzLoPos, by rw [hOzLo, hOzHi]; exact hzLe,
    fun m => by
      have he := hEbVal.2 m.val (hCm ▸ m.isLt)
      have hw := hWBounds m.val (hCm ▸ m.isLt)
      have hmO := hOm m
      refine ⟨by rw [hOeRef, hmO.1, ← h4Eq]; exact he.2.2.1,
        by rw [hmO.1, hmO.2.1]; simp only [hCm]; exact he.2.2.2.1,
        by rw [hmO.1, hmO.2.1, hPnR, hPne, hPnc, hPgam, (hCrep m).2.1, hCsetLen m]
           simp only [hPnp, hCm, add_mul2]; exact he.2.2.2.2.1,
        fun hne => by
          have hopt := he.2.2.2.2.2 (fun h => hne (Fin.ext (h.trans hCbest.symm)))
          rw [(hOm C.bestIdx).2.1, hmO.1, hCtol, hCbest]; simp only [hCm]; exact hopt,
        by rw [hmO.2.2.1, add_mul2]; simp only [hCm]; exact hw.2.1,
        by rw [hmO.2.2.1, add_mul2]; simp only [hCm]; exact hw.2.2.1,
        by rw [hmO.2.2.2, add_mul3]; simp only [hCm]; exact hw.2.2.2.2.1,
        by rw [hmO.2.2.2, add_mul3]; simp only [hCm]; exact hw.2.2.2.2.2⟩,
    ⟨fun m => uLo ⟨m.val, hCm ▸ m.isLt⟩, fun m => uHi ⟨m.val, hCm ▸ m.isLt⟩,
      fun m => by
        rw [(hOm m).1, (hOm m).2.1, hOeRef]; simp only [hCm]; exact huBr ⟨m.val, hCm ▸ m.isLt⟩,
      by rw [hOzLo, finSum_cast hCm uLo]; exact hzLoLe,
      by rw [hOzHi, finSum_cast hCm uHi]; exact hzHiGe,
      fun m => by
        have hr := hWRel ⟨m.val, hCm ▸ m.isLt⟩
        rw [(hOm m).2.2.1, (hOm m).2.2.2, hOzHi, hOzLo, add_mul2, add_mul3]
        simp only [hCm]; exact hr⟩,
    fun c => by
      have hp := hPip ⟨c.val, hPnc ▸ c.isLt⟩
      have hcO := hOc c
      refine ⟨by rw [hcO.1, add_mul4, hCm]; exact hp.2.1,
        by rw [hcO.1, add_mul4, hCm]; exact hp.2.2.1,
        by rw [hcO.2, add_mul4, hCm]; simp only [hPnc]; exact hp.2.2.2.2.1,
        by rw [hcO.2, add_mul4, hCm]; simp only [hPnc]; exact hp.2.2.2.2.2.1,
        by rw [hcO.1, finSum_cset_eq hCm c.val C.cset dcs2 O.wLo
            (fun k => f64ValRat (wM.getD (ruqOutHdrWords + (cws.getD 2 0#64).toNat +
              (cws.getD 2 0#64).toNat + k) 0#64)) hCsetEq
            (fun m => by rw [(hOm m).2.2.1, add_mul2]; simp only [hCm]), add_mul4, hCm]
           exact hp.2.2.2.2.2.2.1,
        by rw [hcO.2, finSum_cset_eq hCm c.val C.cset dcs2 O.wHi
            (fun k => f64ValRat (wM.getD (ruqOutHdrWords + (cws.getD 2 0#64).toNat +
              (cws.getD 2 0#64).toNat + (cws.getD 2 0#64).toNat + k) 0#64)) hCsetEq
            (fun m => by rw [(hOm m).2.2.2, add_mul3]; simp only [hCm]), add_mul4, hCm]
           simp only [hPnc]; exact hp.2.2.2.2.2.2.2⟩,
    hOtail ▸ htail0, hOtail ▸ htail1,
    fun hfl => hTailRat (hPfl ▸ hfl) P C O hdecP hdecC hOeRef hOzLo hOtail⟩

/-! ## 2. Structural Sub-ASTs (`c0_subexpr!`) for Pass 4 -/

c0_subexpr! bpPass2Sub from ruq_check_boltzmann_pips_body at
  [to_loop 1, to_group 1, body 0, to_jnz 1, jnzF,
   to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT, to_loop 1]

c0_subexpr! bpPass3ZeroSub from bpPass2Sub at [to_group 1, body 0, to_jnz 1, jnzF]

c0_subexpr! bpPass3AccSub from bpPass3ZeroSub at [to_group 1, body 0, to_jnz 1, jnzF]

c0_subexpr! bpPass3ClampSub from bpPass3AccSub at [to_group 1, body 0, to_jnz 1, jnzF]

c0_subexpr! bpPass4Sub from bpPass3ClampSub at [to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! bpPass4LoopSub from bpPass4Sub at [to_jnz 1, jnzF, to_loop 1]

private c0_subexpr! bpPass4ExitSub from bpPass4LoopSub at [to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! bpPass4Step2Sub from bpPass4LoopSub at
  [to_group 1, body 0, to_jnz 1, jnzT, to_group 1, body 0]

/-! ## 3. Pure Pass-4 Tail Loop Helper Lemmas -/

private theorem logBinom_extend {nComps k : Nat}
    {lbLo lbHi aLo aHi bLo bHi subLo subHi lbLo0 lbHi' : BitVec 64}
    {lbLo' : BitVec 64}
    (hkLt : k < nComps)
    (hprev : LogBinomBracket nComps k (f64ValRat lbLo) (f64ValRat lbHi))
    (haBr : LnBracket ((nComps - k : Nat) : Rat) (f64ValRat aLo) (f64ValRat aHi))
    (hbBr : LnBracket ((k + 1 : Nat) : Rat) (f64ValRat bLo) (f64ValRat bHi))
    (hsubLo : f64IsFinite subLo = true → f64ValRat subLo ≤ f64ValRat aLo - f64ValRat bHi)
    (hsubHi : f64IsFinite subHi = true → f64ValRat aHi - f64ValRat bLo ≤ f64ValRat subHi)
    (haddLo : f64IsFinite lbLo0 = true →
      f64IsFinite lbLo = true ∧ f64IsFinite subLo = true ∧
      f64ValRat lbLo0 ≤ f64ValRat lbLo + f64ValRat subLo)
    (hclamp : 0 ≤ f64ValRat lbLo' ∧ (f64ValRat lbLo' = 0 ∨ f64ValRat lbLo' = f64ValRat lbLo0 ∧
      f64IsFinite lbLo0 = true))
    (haddHi : f64IsFinite lbHi' = true →
      f64IsFinite lbHi = true ∧ f64IsFinite subHi = true ∧
      f64ValRat lbHi + f64ValRat subHi ≤ f64ValRat lbHi')
    (_hlo'F : f64IsFinite lbLo' = true) (hhi'F : f64IsFinite lbHi' = true) :
    LogBinomBracket nComps (k + 1) (f64ValRat lbLo') (f64ValRat lbHi') := by
  rcases hprev with ⟨_, _, loSeq, hiSeq, hlo0, hhi0, hsteps, hloLe, hhiGe⟩
  obtain ⟨_, hshF, haddH⟩ := haddHi hhi'F
  have hsh := hsubHi hshF
  let loSeq' : Nat → Rat := fun u => if u = k + 1 then f64ValRat lbLo' else loSeq u
  let hiSeq' : Nat → Rat := fun u => if u = k + 1 then f64ValRat lbHi' else hiSeq u
  refine ⟨hkLt, hclamp.1, loSeq', hiSeq', by dsimp only [loSeq']; simp [hlo0],
    by dsimp only [hiSeq']; simp [hhi0], fun u hu => ?_,
    by dsimp only [loSeq']; simp only [↓reduceIte]; exact Rat.le_refl,
    by dsimp only [hiSeq']; simp only [↓reduceIte]; exact Rat.le_refl⟩
  by_cases huk : u = k
  · subst huk
    have hne : u ≠ u + 1 := Nat.ne_of_lt (Nat.lt_succ_self u)
    refine ⟨f64ValRat aLo, f64ValRat aHi, f64ValRat bLo, f64ValRat bHi, haBr, hbBr,
      by dsimp only [loSeq']; simp only [↓reduceIte]; exact hclamp.1, ?_, ?_⟩
    · dsimp only [loSeq']; simp only [↓reduceIte, hne]
      rcases hclamp.2 with h0 | ⟨heq, hl0F⟩
      · exact Or.inl h0
      · obtain ⟨_, hslF, haddL⟩ := haddLo hl0F
        have hsl := hsubLo hslF
        exact Or.inr (by rw [heq]; grind)
    · dsimp only [hiSeq']; simp only [↓reduceIte, hne]; grind
  · have huLt : u < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) huk
    have hne1 : u + 1 ≠ k + 1 := fun h => huk (Nat.succ.inj h)
    have hne0 : u ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt huLt)
    obtain ⟨al, ah, bl, bh, h1, h2, h3, h4, h5⟩ := hsteps u huLt
    refine ⟨al, ah, bl, bh, h1, h2, ?_, ?_, ?_⟩
    · dsimp only [loSeq']; simp only [hne1, ↓reduceIte]; exact h3
    · dsimp only [loSeq']; simp only [hne1, hne0, ↓reduceIte]; exact h4
    · dsimp only [hiSeq']; simp only [hne1, hne0, ↓reduceIte]; exact h5

private theorem foldl_range_tail_step (kMin k : Nat) (tHi : Nat → Rat) :
    (List.range (k + 1)).foldl (fun acc j => if kMin ≤ j then acc + tHi j else acc) 0 =
      let prev := (List.range k).foldl (fun acc j => if kMin ≤ j then acc + tHi j else acc) 0
      if kMin ≤ k then prev + tHi k else prev := by
  rw [List.range_succ, List.foldl_append]; rfl

private theorem foldl_range_tail_congr (kMin : Nat) (f g : Nat → Rat) :
    ∀ n : Nat, (∀ j < n, f j = g j) →
      (List.range n).foldl (fun acc j => if kMin ≤ j then acc + f j else acc) 0 =
      (List.range n).foldl (fun acc j => if kMin ≤ j then acc + g j else acc) 0
  | 0, _ => rfl
  | n + 1, h => by
      rw [foldl_range_tail_step, foldl_range_tail_step,
        foldl_range_tail_congr kMin f g n (fun j hj => h j (Nat.lt_succ_of_lt hj)),
        h n (Nat.lt_succ_self n)]

private theorem fcmpLeaf_ge_rat {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (h : fcmpLeaf .ge .d a b = true) : f64ValRat b ≤ f64ValRat a :=
  (fcmpLeaf_eq_rat_ge ha hb).mp h

private theorem f64ValRat_one_nonneg : (0 : Rat) ≤ f64ValRat 0x3FF0000000000000#64 :=
  f64ValRat_one ▸ by decide

private theorem f64ValRat_one_le_one : f64ValRat 0x3FF0000000000000#64 ≤ 1 :=
  f64ValRat_one ▸ Rat.le_refl

private theorem f64ValRat_zero_le_one : f64ValRat 0#64 ≤ 1 :=
  f64ValRat_zero ▸ by decide

private theorem ctx_7_lt_scr {pws cws : List (BitVec 64)} {wLen : Nat} (ctx : BpCtx pws cws wLen) :
    7 < ctx.scrOff.toNat := ctx.hscr ▸ hdr8_lt7 _ _

private theorem k_add1_lt64 {k kc : Nat} (hk : k ≤ kc) (hkc : kc ≤ 63) : k + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hk hkc) 1) (by decide)

private theorem k_add1_lt53 {k kc : Nat} (hk : k ≤ kc) (hkc : kc ≤ 63) : k + 1 < 2 ^ 53 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hk hkc) 1) (by decide)

private theorem scr4_len_eq {a b n : Nat} (h1 : a + 4 ≤ n) (h2 : b = n - (a + 4)) :
    a + 4 + b = n := h2 ▸ Nat.add_sub_of_le h1

/-! ## 4. Pass 4 Exit, Loop, & Top-Level WP (`bp_pass4_exit_wp`..`bp_pass4_wp`) -/

private theorem bp_pass4_exit_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    {poolPtr certPtr workPtr zLo zuHi a0 a1 a2 a3 : BitVec 64} {sat : Bool}
    {pws cws wM wTail : List (BitVec 64)} {wLen : Nat} {R : Mem 64 → Prop} {mk : Mem 64}
    (ctx : BpCtx pws cws wLen) (hwML : wM.length = ctx.scrOff.toNat)
    (_hzLoPos : 0 < f64ValRat zLo)
    (hmk : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) a0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) a1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) a2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) a3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mk)
    (hDone : ∀ (tailBit : BitVec 64) (m' : Mem 64),
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr (wM.set 7 tailBit) ⋆
        cell64 (workPtr + ctx.scrOff * 8#64) a0 ⋆
        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) a1 ⋆
        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) a2 ⋆
        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) a3 ⋆
        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m' →
      f64IsFinite tailBit = true → 0 ≤ f64ValRat tailBit → f64ValRat tailBit ≤ 1 →
      (f64ValRat tailBit = 1 ∨
        (sat = false ∧ f64IsFinite zuHi = true ∧ 0 ≤ f64ValRat zuHi ∧
          f64ValRat zuHi / (f64ValRat zLo + f64ValRat zuHi) ≤ f64ValRat tailBit)) →
      Q (true, ()) m') :
    wp Γ Q X (bpPass4ExitSub workPtr zLo zuHi sat) mk := by
  have hw7 : 7 < wM.length := hwML ▸ ctx_7_lt_scr ctx
  unfold bpPass4ExitSub
  refine wp_join_let _ _ (fun (tailBit, ()) m' =>
    m' = mk ∧ f64IsFinite tailBit = true ∧ 0 ≤ f64ValRat tailBit ∧ f64ValRat tailBit ≤ 1 ∧
    (f64ValRat tailBit = 1 ∨
      (sat = false ∧ f64IsFinite zuHi = true ∧ 0 ≤ f64ValRat zuHi ∧
        f64ValRat zuHi / (f64ValRat zLo + f64ValRat zuHi) ≤ f64ValRat tailBit))) ?_ ?_
  · intro JsT hJsT
    have hOne : JsT.fst (0x3FF0000000000000#64, ()) mk :=
      hJsT _ mk ⟨rfl, f64IsFinite_one_c, f64ValRat_one_nonneg, f64ValRat_one_le_one,
        Or.inl f64ValRat_one⟩
    sym =>
      fsteps_nogrp
      · tactic => exact hOne
      · fcall hAddLo; rename_i denLo hdenLo; fsteps_nogrp
        ftactic =>
          have hsatF : sat = false := by assumption
          have hzuF : f64IsFinite zuHi = true := (f64IsFinite_iff_expMask zuHi).mpr (by assumption)
          have hzuNN : 0 ≤ f64ValRat zuHi := by
            have h := fcmpLeaf_ge_rat hzuF f64IsFinite_zero_c (by assumption)
            rwa [f64ValRat_zero] at h
          refine wp_join_let _ _ (fun (tb2, ()) m' =>
            m' = mk ∧ f64IsFinite tb2 = true ∧ 0 ≤ f64ValRat tb2 ∧ f64ValRat tb2 ≤ 1 ∧
            (f64ValRat tb2 = 1 ∨
              f64ValRat zuHi / (f64ValRat zLo + f64ValRat zuHi) ≤ f64ValRat tb2)) ?_ ?_
          · intro JsT2 hJsT2
            have hOne2 : JsT2.fst (0x3FF0000000000000#64, ()) mk :=
              hJsT2 _ mk ⟨rfl, f64IsFinite_one_c, f64ValRat_one_nonneg, f64ValRat_one_le_one,
                Or.inl f64ValRat_one⟩
            sym =>
              fsteps_nogrp
              · fcall hDivHi; rename_i q hq; fsteps_nogrp
                ftactic =>
                  have hdenF : f64IsFinite denLo = true :=
                    (f64IsFinite_iff_expMask denLo).mpr (by assumption)
                  have hdenPos : 0 < f64ValRat denLo :=
                    (fcmpLeaf_gt_zero_iff hdenF).mp (by assumption)
                  obtain ⟨_, _, hdenLe⟩ := hdenLo hdenF
                  refine wp_join_let _ _ (fun (tb3, ()) m' =>
                    m' = mk ∧ f64IsFinite tb3 = true ∧ 0 ≤ f64ValRat tb3 ∧ f64ValRat tb3 ≤ 1 ∧
                    (f64ValRat tb3 = 1 ∨
                      f64ValRat zuHi / (f64ValRat zLo + f64ValRat zuHi) ≤ f64ValRat tb3)) ?_ ?_
                  · intro JsT3 hJsT3
                    have hOne3 : JsT3.fst (0x3FF0000000000000#64, ()) mk :=
                      hJsT3 _ mk ⟨rfl, f64IsFinite_one_c, f64ValRat_one_nonneg,
                        f64ValRat_one_le_one, Or.inl f64ValRat_one⟩
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hqF : f64IsFinite q = true :=
                            (f64IsFinite_iff_expMask q).mpr (by assumption)
                          have hqNN : 0 ≤ f64ValRat q := by
                            have h := fcmpLeaf_ge_rat hqF f64IsFinite_zero_c (by assumption)
                            rwa [f64ValRat_zero] at h
                          have hqLt1 : f64ValRat q < 1 := by
                            have h := (fcmpLeaf_eq_rat_lt hqF f64IsFinite_one_c).mp (by assumption)
                            rwa [f64ValRat_one] at h
                          obtain ⟨_, _, _, hqDiv⟩ := hq hqF
                          have hdivBd : f64ValRat zuHi / (f64ValRat zLo + f64ValRat zuHi) ≤
                              f64ValRat q := by
                            have hsumPos : 0 < f64ValRat zLo + f64ValRat zuHi := by grind
                            refine Rat.le_trans ?_ hqDiv
                            rw [rat_div_le_iff hsumPos]
                            have hmul := Rat.mul_le_mul_of_nonneg_left hdenLe
                              (rat_div_nonneg hzuNN hdenPos)
                            have hcan : f64ValRat zuHi / f64ValRat denLo * f64ValRat denLo =
                                f64ValRat zuHi := by grind
                            rw [hcan] at hmul; exact hmul
                          exact hJsT3 _ mk ⟨rfl, hqF, hqNN, Rat.le_of_lt hqLt1, Or.inr hdivBd⟩
                      · tactic => exact hOne3
                      · tactic => exact hOne3
                      · tactic => exact hOne3
                  rintro ⟨tb3, ⟨⟩⟩ m' ⟨hm', h1, h2, h3, h4⟩; subst m'
                  exact hJsT2 _ mk ⟨rfl, h1, h2, h3, h4⟩
              · tactic => exact hOne2
              · tactic => exact hOne2
          rintro ⟨tb2, ⟨⟩⟩ m' ⟨hm', h1, h2, h3, h4⟩; subst m'
          exact hJsT _ mk ⟨rfl, h1, h2, h3, h4.imp id fun h => ⟨hsatF, hzuF, hzuNN, h⟩⟩
      · tactic => exact hOne
      · tactic => exact hOne
  rintro ⟨tailBit, ⟨⟩⟩ m' ⟨hm', htailF, htail0, htail1, htailCase⟩; subst m'
  sym => fsteps; tactic => exact hDone tailBit _ (by framecalc) htailF htail0 htail1 htailCase

private theorem bp_pass4_step2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hIvLn : Γ.Has "iv_ln_f64" ivLnF64Spec)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {poolPtr certPtr workPtr lbLo lbHi k zuHi1 b0 b1 b2 b3 : BitVec 64} {sat1 : Bool}
    {pws cws wM wTail : List (BitVec 64)} {wLen : Nat} {R : Mem 64 → Prop} {m1 : Mem 64}
    {J : Cont [f64, f64, f64, .bool, i64]}
    (ctx : BpCtx pws cws wLen) (hkcM : ctx.kcBV.toNat ≤ 63)
    (hkcNC : ctx.kcBV.toNat ≤ ctx.ncBV.toNat) (hncM : ctx.ncBV.toNat ≤ 65536)
    (hkLeCap : k.toNat ≤ ctx.kcBV.toNat)
    (hLBPrev : sat1 = false →
      LogBinomBracket ctx.ncBV.toNat k.toNat (f64ValRat lbLo) (f64ValRat lbHi))
    (hm1 : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) b0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) b1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) b2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) b3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m1)
    (hFail : ∀ (a0 a1 a2 a3 : BitVec 64) (m' : Mem 64),
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM ⋆
        cell64 (workPtr + ctx.scrOff * 8#64) a0 ⋆
        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) a1 ⋆
        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) a2 ⋆
        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) a3 ⋆
        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m' → Q (false, ()) m')
    (hNext : ∀ (lbLo2 lbHi2 c0 c1 c2 c3 : BitVec 64) (sat2 : Bool) (m2 : Mem 64),
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM ⋆
        cell64 (workPtr + ctx.scrOff * 8#64) c0 ⋆
        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) c1 ⋆
        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) c2 ⋆
        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) c3 ⋆
        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m2 →
      (sat2 = false → sat1 = false ∧
        (k.toNat + 1 ≤ ctx.kcBV.toNat →
          f64IsFinite lbLo2 = true ∧ f64IsFinite lbHi2 = true ∧
          LogBinomBracket ctx.ncBV.toNat (k.toNat + 1) (f64ValRat lbLo2) (f64ValRat lbHi2))) →
      J (lbLo2, lbHi2, zuHi1, sat2, k + (1 : BitVec 64), ()) m2) :
    wp Γ Q X (bpPass4Step2Sub workPtr ctx.ncBV ctx.kcBV ctx.scrOff (J, ()) lbLo lbHi k zuHi1 sat1)
      m1 := by
  have hBig : 2 ^ 64 = 18446744073709551616 := by decide
  unfold bpPass4Step2Sub
  refine wp_join_let _ _ (fun (lbLo2, lbHi2, sat2, ()) m2 =>
    ∃ (c0 c1 c2 c3 : BitVec 64),
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM ⋆
        cell64 (workPtr + ctx.scrOff * 8#64) c0 ⋆
        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) c1 ⋆
        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) c2 ⋆
        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) c3 ⋆
        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m2 ∧
      (sat2 = false → sat1 = false ∧
        (k.toNat + 1 ≤ ctx.kcBV.toNat →
          f64IsFinite lbLo2 = true ∧ f64IsFinite lbHi2 = true ∧
          LogBinomBracket ctx.ncBV.toNat (k.toNat + 1) (f64ValRat lbLo2) (f64ValRat lbHi2))))
    ?_ ?_
  · intro Js2 hJs2
    by_cases hkEnd : ctx.kcBV.toNat ≤ k.toNat
    · sym => fsteps; tactic =>
        exact hJs2 _ m1 ⟨b0, b1, b2, b3, hm1, fun h =>
          ⟨h, fun hlt => absurd (Nat.le_trans hlt hkEnd) (Nat.not_succ_le_self _)⟩⟩
    · have hkLtCap : k.toNat < ctx.kcBV.toNat := Nat.lt_of_not_le hkEnd
      sym =>
        fsteps_nogrp
        fcall hIvLn; rename_i okA aLo aHi m1a haSpec; fsteps_nogrp
        · fcall hIvLn; rename_i okB bLo bHi m1b hbSpec; fsteps_nogrp
          · fcall hSubLo; rename_i subLo hsubLo; fsteps_nogrp
            fcall hAddLo; rename_i lbLo0 hlbLo0; fsteps_nogrp
            fcall hSubHi; rename_i subHi hsubHi; fsteps_nogrp
            fcall hAddHi; rename_i lbHi' hlbHi'; fsteps_nogrp
            ftactic =>
              have hokA : okA = true := by assumption
              have hokB : okB = true := by assumption
              obtain ⟨_, _, _, _, haBr⟩ := haSpec hokA
              obtain ⟨_, _, _, _, hbBr⟩ := hbSpec hokB
              have hk1N := bp_bv_add1_toNat (a := k) (k_add1_lt64 hkLeCap hkcM)
              have haEx := uitofp64_exact_lt_2_53 (ctx.ncBV.toNat - k.toNat)
                (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) hncM) (by decide))
              have hbEx := uitofp64_exact_lt_2_53 (k.toNat + 1) (k_add1_lt53 hkLeCap hkcM)
              have haVal : f64ValRat (packFloat .d (Float.Model.UnpackedFloat.ofInt
                  .binary64 ((ctx.ncBV.toNat - k.toNat : Nat) : Int))) =
                  ((ctx.ncBV.toNat - k.toNat : Nat) : Rat) := haEx.2
              have hbVal : f64ValRat (packFloat .d (Float.Model.UnpackedFloat.ofInt
                  .binary64 ((k.toNat + 1 : Nat) : Int))) = ((k.toNat + 1 : Nat) : Rat) := hbEx.2
              rw [haVal] at haBr; rw [hk1N, hbVal] at hbBr
              refine wp_join_let _ _ (fun (lbLo', ()) m' =>
                m' = m1b ∧ (f64IsFinite lbLo' = true →
                  0 ≤ f64ValRat lbLo' ∧
                  (f64ValRat lbLo' = 0 ∨ f64ValRat lbLo' = f64ValRat lbLo0 ∧
                    f64IsFinite lbLo0 = true))) ?_ ?_
              · intro JsCl hJsCl
                sym =>
                  fsteps_nogrp
                  · tactic => exact hJsCl _ m1b ⟨rfl, fun _ =>
                      ⟨by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl,
                       Or.inl f64ValRat_zero⟩⟩
                  · tactic => exact hJsCl _ m1b ⟨rfl, fun hf => by
                      have hge := fcmpLeaf_lt_false_ge hf f64IsFinite_zero_c (by assumption)
                      rw [f64ValRat_zero] at hge; exact ⟨hge, Or.inr ⟨rfl, hf⟩⟩⟩
              rintro ⟨lbLo', ⟨⟩⟩ m' ⟨hm', hcl⟩; subst m'
              refine wp_join_let _ _ (fun (sat2, ()) m' =>
                Js2.fst (lbLo', lbHi', sat2, ()) m') ?_
                (fun _ _ h => by sym => fsteps; tactic => exact h)
              intro JsSat2 hJsSat2
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hlo'F : f64IsFinite lbLo' = true :=
                      (f64IsFinite_iff_expMask lbLo').mpr (by assumption)
                    have hhi'F : f64IsFinite lbHi' = true :=
                      (f64IsFinite_iff_expMask lbHi').mpr (by assumption)
                    refine hJsSat2 _ m1b (hJs2 _ m1b ⟨aLo, aHi, bLo, bHi,
                      by fperm, fun hs1 => ⟨hs1, fun _ => ?_⟩⟩)
                    exact ⟨hlo'F, hhi'F, logBinom_extend (Nat.lt_of_lt_of_le hkLtCap hkcNC)
                      (hLBPrev hs1) haBr hbBr (fun hf => (hsubLo hf).2.2)
                      (fun hf => (hsubHi hf).2.2) hlbLo0 (hcl hlo'F) hlbHi' hlo'F hhi'F⟩
                · tactic => exact hJsSat2 _ m1b (hJs2 _ m1b ⟨aLo, aHi, bLo, bHi,
                    by fperm, fun h => Bool.noConfusion h⟩)
                · tactic => exact hJsSat2 _ m1b (hJs2 _ m1b ⟨aLo, aHi, bLo, bHi,
                    by fperm, fun h => Bool.noConfusion h⟩)
          · tactic => exact hFail aLo aHi bLo bHi m1b (by fperm)
        · tactic => exact hFail aLo aHi b2 b3 m1a (by fperm)
  rintro ⟨lbLo2, lbHi2, sat2, ⟨⟩⟩ m2 ⟨c0, c1, c2, c3, hm2, hStep2⟩
  sym => fsteps; tactic => exact hNext lbLo2 lbHi2 c0 c1 c2 c3 sat2 m2 hm2 hStep2

private theorem bp_pass4_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hIvLn : Γ.Has "iv_ln_f64" ivLnF64Spec) (hIvExp : Γ.Has "iv_exp_neg_f64" ivExpNegF64Spec)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    {poolPtr certPtr workPtr eRef zLo zHi lnUrLo lnUrHi lnNrLo lnNrHi lnNeLo lnNeHi
      c0Lo g2Lo s0 s1 s2 s3 : BitVec 64}
    {pws cws wM wTail : List (BitVec 64)} {wLen : Nat} {R : Mem 64 → Prop} {mem : Mem 64}
    (ctx : BpCtx pws cws wLen)
    (hwML : wM.length = ctx.scrOff.toNat) (_hwTL : wTail.length = wLen - (ctx.scrOff.toNat + 4))
    (hm : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mem)
    (hPre : BpPre4Inv pws cws wM eRef zLo zHi)
    (hFlagOn : ((pws.getD 7 0#64 &&& ruqFlagTailBound) != 0#64) = true)
    (hlnUr : LnBracket (f64ValRat ctx.unseenBV) (f64ValRat lnUrLo) (f64ValRat lnUrHi))
    (hlnNr : LnBracket (ctx.nRawBV.toNat : Rat) (f64ValRat lnNrLo) (f64ValRat lnNrHi))
    (hlnNe : LnBracket (f64ValRat ctx.nEffBV) (f64ValRat lnNeLo) (f64ValRat lnNeHi))
    (hc0Lo : f64IsFinite c0Lo = true →
      f64ValRat c0Lo ≤
        f64ValRat ctx.nEffBV * (f64ValRat lnUrLo - f64ValRat lnNrHi) - f64ValRat eRef)
    (hg2Lo : f64IsFinite g2Lo = true → f64ValRat g2Lo ≤ 2 * (f64ValRat ctx.gammaBV - 1))
    (hFail : ∀ (a0 a1 a2 a3 : BitVec 64) (m' : Mem 64),
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM ⋆
        cell64 (workPtr + ctx.scrOff * 8#64) a0 ⋆
        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) a1 ⋆
        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) a2 ⋆
        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) a3 ⋆
        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m' → Q (false, ()) m')
    (hRetOk : ∀ (tailBit a0 a1 a2 a3 : BitVec 64) (m' : Mem 64),
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr (wM.set 7 tailBit) ⋆
        cell64 (workPtr + ctx.scrOff * 8#64) a0 ⋆
        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) a1 ⋆
        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) a2 ⋆
        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) a3 ⋆
        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m' →
      f64IsFinite tailBit = true → 0 ≤ f64ValRat tailBit → f64ValRat tailBit ≤ 1 →
      (∀ (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C),
        decodeRuqPoolWords pws = some P → decodeRuqCertWords P cws = some C →
        O.eRef = f64ValRat eRef → O.zLo = f64ValRat zLo → O.tailHi = f64ValRat tailBit →
        TailStepRat P C O) →
      Q (true, ()) m') :
    wp Γ Q X (bpPass4LoopSub workPtr ctx.ncBV ctx.kcBV ctx.kMinBV ctx.scrOff zLo lnNeLo c0Lo g2Lo)
      mem := by
  have hPool := ctx.hPoolHdr
  have hkcM : ctx.kcBV.toNat ≤ 63 := by rw [ctx.hkcEq]; exact hPool.2.2.2.2.2.2.2.2.2.2.2.1
  have hkcNC : ctx.kcBV.toNat ≤ ctx.ncBV.toNat := by
    rw [ctx.hkcEq, ctx.hncEq]; exact hPool.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hncM : ctx.ncBV.toNat ≤ 65536 := by rw [ctx.hncEq]; exact hPool.2.2.2.2.2.2.2.2.1
  have ⟨hunF, hunPos, hkMinLe⟩ : f64IsFinite ctx.unseenBV = true ∧ 0 < f64ValRat ctx.unseenBV ∧
      ctx.kMinBV.toNat ≤ ctx.kcBV.toNat := by
    rw [ctx.hunEq, ctx.hkMinEq, ctx.hkcEq]
    exact hPool.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hFlagOn
  have hzLoF : f64IsFinite zLo = true := hPre.2.2.2.2.2.1
  have hzLoPos : 0 < f64ValRat zLo := hPre.2.2.2.2.2.2.2.1
  have hBig : 2 ^ 64 = 18446744073709551616 := by decide
  have hw7 : 7 < wM.length := hwML ▸ ctx_7_lt_scr ctx
  unfold bpPass4LoopSub
  refine wp_loop_inv (ts := [f64, f64, f64, .bool, i64])
    (fun (lbLo, lbHi, zuHi, sat, k, ()) mk =>
      ∃ (a0 a1 a2 a3 : BitVec 64) (lbLoF lbHiF hLoF tLoF tHiF : Nat → Rat),
        (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM ⋆
          cell64 (workPtr + ctx.scrOff * 8#64) a0 ⋆
          cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) a1 ⋆
          cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) a2 ⋆
          cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) a3 ⋆
          array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mk ∧
        k.toNat ≤ ctx.kcBV.toNat + 1 ∧
        (sat = false →
          (k.toNat ≤ ctx.kcBV.toNat →
            f64IsFinite lbLo = true ∧ f64IsFinite lbHi = true ∧
            LogBinomBracket ctx.ncBV.toNat k.toNat (f64ValRat lbLo) (f64ValRat lbHi)) ∧
          (∀ j < k.toNat, ctx.kMinBV.toNat ≤ j →
            LogBinomBracket ctx.ncBV.toNat j (lbLoF j) (lbHiF j) ∧
            0 ≤ hLoF j ∧
            f64IsFinite g2Lo = true ∧
            (let gt := if 0 ≤ f64ValRat g2Lo then f64ValRat g2Lo * lbLoF j
                       else f64ValRat g2Lo * lbHiF j
             hLoF j ≤ (1 / 2) * (f64ValRat ctx.nEffBV * (f64ValRat lnUrLo - f64ValRat lnNrHi) -
               f64ValRat eRef + (j : Rat) * f64ValRat lnNeLo + gt)) ∧
            ExpNegBracket (hLoF j) (hLoF j) (tLoF j) (tHiF j)) ∧
          (f64IsFinite zuHi = true →
            (List.range k.toNat).foldl
              (fun acc j => if ctx.kMinBV.toNat ≤ j then acc + tHiF j else acc) 0 ≤
              f64ValRat zuHi)))
    (fun (_, _, _, _, k, ()) _ => ctx.kcBV.toNat + 1 - k.toNat)
    (fun J hJ => ?_)
    (fun J (lbLo, lbHi, zuHi, sat, k, ()) mk
      ⟨a0, a1, a2, a3, lbLoF, lbHiF, hLoF, tLoF, tHiF, hmk, hkLe, hUnsat⟩ ih => ?_)
  · sym => fsteps; tactic =>
      refine ⟨s0, s1, s2, s3, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        hm, Nat.zero_le _, fun _ => ⟨fun _ => ⟨f64IsFinite_zero_c, f64IsFinite_zero_c,
          by change LogBinomBracket ctx.ncBV.toNat 0 (f64ValRat 0#64) (f64ValRat 0#64)
             rw [f64ValRat_zero]
             exact ⟨Nat.zero_le _, Rat.le_refl, fun _ => 0, fun _ => 0,
               rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), Rat.le_refl, Rat.le_refl⟩⟩,
          fun _ h => by simp at h, fun _ => by
            change (List.range 0).foldl _ 0 ≤ f64ValRat 0#64
            simp only [List.range_zero, List.foldl_nil, f64ValRat_zero]; exact Rat.le_refl⟩⟩
  · by_cases hkDone : ctx.kcBV.toNat < k.toNat
    · -- Exit loop (`k = k_cap + 1`): dispatch to `bp_pass4_exit_wp`
      have hkEq : k.toNat = ctx.kcBV.toNat + 1 := Nat.le_antisymm hkLe hkDone
      sym =>
        fsteps_nogrp
        ftactic =>
          refine bp_pass4_exit_wp hAddLo hDivHi ctx hwML hzLoPos hmk
            fun tailBit m' hm' htailF htail0 htail1 htailCase => ?_
          refine hRetOk tailBit a0 a1 a2 a3 m' hm' htailF htail0 htail1 ?_
          intro P C O hdecP hdecC hOeRef hOzLo hOtail
          obtain ⟨P', hdecP', hPnR, _, hPnc, _, hPkc, _, hPne, hPgam, hPun, hPkmin, _, _⟩ :=
            decodeRuqPoolWords_of_valid ctx.hPoolHdr ctx.hDedup
          rw [hdecP] at hdecP'; cases hdecP'
          refine ⟨by rw [hPun, ← ctx.hunEq]; exact hunPos,
            by rw [hPkmin, hPkc, ← ctx.hkMinEq, ← ctx.hkcEq]; exact hkMinLe, ?_⟩
          rcases htailCase with h1 | ⟨hsatF, hzuF, hzuNN, hdivBd⟩
          · exact Or.inl (hOtail.trans h1)
          · obtain ⟨_, hSteps, hZuBd⟩ := hUnsat hsatF
            have hg2F : f64IsFinite g2Lo = true :=
              (hSteps ctx.kMinBV.toNat (hkEq ▸ Nat.lt_succ_of_le hkMinLe) (Nat.le_refl _)).2.2.1
            refine Or.inr ⟨f64ValRat lnUrLo, f64ValRat lnUrHi, f64ValRat lnNrLo,
              f64ValRat lnNrHi, f64ValRat lnNeLo, f64ValRat lnNeHi, f64ValRat g2Lo,
              f64ValRat zuHi, lbLoF, lbHiF, hLoF, tLoF, tHiF,
              by rw [hPun, ← ctx.hunEq]; exact hlnUr,
              by rw [hPnR, ← ctx.hnRawEq]; exact hlnNr,
              by rw [hPne, ← ctx.hnEffEq]; exact hlnNe,
              by rw [hPgam, ← ctx.hgamEq]; exact hg2Lo hg2F, hzuNN, fun j hjMin hjCap => ?_,
              ?_, ?_⟩
            · have hj := hSteps j
                (hkEq ▸ Nat.lt_succ_of_le (by rwa [hPkc, ← ctx.hkcEq] at hjCap))
                (by rwa [hPkmin, ← ctx.hkMinEq] at hjMin)
              rw [hPnc, hPne, hOeRef, ← ctx.hncEq, ← ctx.hnEffEq]
              exact ⟨hj.1, hj.2.1, hj.2.2.2.1, hj.2.2.2.2⟩
            · rw [hPkc, hPkmin, ← ctx.hkcEq, ← ctx.hkMinEq]
              have hbd := hZuBd hzuF; rwa [hkEq] at hbd
            · rw [hOzLo, hOtail]; exact hdivBd
    · -- Loop body (`k ≤ k_cap`)
      have hkLeCap : k.toNat ≤ ctx.kcBV.toNat := Nat.not_lt.mp hkDone
      sym =>
        fsteps_nogrp
        ftactic =>
          -- Step 4a: `if (k >= k_min && !sat)` updating `(zuHi, sat)`
          refine wp_join_let _ _ (fun (zuHi1, sat1, ()) m1 =>
            ∃ (b0 b1 b2 b3 : BitVec 64) (lbLoF1 lbHiF1 hLoF1 tLoF1 tHiF1 : Nat → Rat),
              (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM ⋆
                cell64 (workPtr + ctx.scrOff * 8#64) b0 ⋆
                cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) b1 ⋆
                cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) b2 ⋆
                cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) b3 ⋆
                array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m1 ∧
              (sat1 = false → sat = false ∧
                (∀ j < k.toNat + 1, ctx.kMinBV.toNat ≤ j →
                  LogBinomBracket ctx.ncBV.toNat j (lbLoF1 j) (lbHiF1 j) ∧
                  0 ≤ hLoF1 j ∧ f64IsFinite g2Lo = true ∧
                  (let gt := if 0 ≤ f64ValRat g2Lo then f64ValRat g2Lo * lbLoF1 j
                             else f64ValRat g2Lo * lbHiF1 j
                   hLoF1 j ≤ (1 / 2) * (f64ValRat ctx.nEffBV *
                     (f64ValRat lnUrLo - f64ValRat lnNrHi) - f64ValRat eRef +
                     (j : Rat) * f64ValRat lnNeLo + gt)) ∧
                  ExpNegBracket (hLoF1 j) (hLoF1 j) (tLoF1 j) (tHiF1 j)) ∧
                (f64IsFinite zuHi1 = true →
                  (List.range (k.toNat + 1)).foldl
                    (fun acc j => if ctx.kMinBV.toNat ≤ j then acc + tHiF1 j else acc) 0 ≤
                    f64ValRat zuHi1))) ?_ ?_
          · intro Js1 hJs1
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hsatT : sat = true := by assumption
                  exact hJs1 _ mk ⟨a0, a1, a2, a3, lbLoF, lbHiF, hLoF, tLoF, tHiF, hmk,
                    fun h => Bool.noConfusion (hsatT.symm.trans h)⟩
              · ftactic =>
                  have hkGeMin : ctx.kMinBV.toNat ≤ k.toNat := by assumption
                  have hsatF : sat = false := by assumption
                  obtain ⟨hlbK, hPrevSteps, hZuPrev⟩ := hUnsat hsatF
                  obtain ⟨hlbLoF, hlbHiF, hLBK⟩ := hlbK hkLeCap
                  refine wp_join_let _ _ (fun (gtLo, ()) m' =>
                    m' = mk ∧ (f64IsFinite gtLo = true →
                      f64IsFinite g2Lo = true ∧
                      f64ValRat gtLo ≤
                        if 0 ≤ f64ValRat g2Lo then f64ValRat g2Lo * f64ValRat lbLo
                        else f64ValRat g2Lo * f64ValRat lbHi)) ?_ ?_
                  · intro JsGt hJsGt
                    sym =>
                      fsteps_nogrp
                      · fcall hMulLo; rename_i gt1 hgt1; fsteps_nogrp
                        tactic => exact hJsGt _ mk ⟨rfl, fun hf => by
                          obtain ⟨hgF, _, hmul⟩ := hgt1 hf
                          have hg0 : 0 ≤ f64ValRat g2Lo := by
                            have h := fcmpLeaf_ge_rat hgF f64IsFinite_zero_c (by assumption)
                            rwa [f64ValRat_zero] at h
                          simp only [hg0, ↓reduceIte]; exact ⟨hgF, hmul⟩⟩
                      · fcall hMulLo; rename_i gt2 hgt2; fsteps_nogrp
                        tactic => exact hJsGt _ mk ⟨rfl, fun hf => by
                          obtain ⟨hgF, _, hmul⟩ := hgt2 hf
                          have hgNeg : ¬(0 ≤ f64ValRat g2Lo) := by
                            intro hnn
                            have ht := (fcmpLeaf_eq_rat_ge hgF f64IsFinite_zero_c).mpr
                              (by rwa [f64ValRat_zero])
                            have hfc : fcmpLeaf .ge .d g2Lo 0#64 = false := by assumption
                            rw [hfc] at ht; cases ht
                          simp only [hgNeg, ↓reduceIte]; exact ⟨hgF, hmul⟩⟩
                  rintro ⟨gtLo, ⟨⟩⟩ m' ⟨hm', hgtLoBd⟩; subst m'
                  sym =>
                    fsteps_nogrp
                    fcall hMulLo; rename_i kNe hkNe; fsteps_nogrp
                    fcall hAddLo; rename_i d0 hd0; fsteps_nogrp
                    fcall hAddLo; rename_i dLo hdLo; fsteps_nogrp
                    fcall hMulLo; rename_i hLo hhLo; fsteps_nogrp
                    ftactic =>
                      refine wp_join_let _ _ Js1.fst ?_
                        (fun _ _ h => by sym => fsteps; tactic => exact h)
                      intro JsA hJsA
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hhLoF : f64IsFinite hLo = true :=
                              (f64IsFinite_iff_expMask hLo).mpr (by assumption)
                            have hhLo0 : 0 ≤ f64ValRat hLo := by
                              have h := fcmpLeaf_ge_rat hhLoF f64IsFinite_zero_c (by assumption)
                              rwa [f64ValRat_zero] at h
                            refine wp_join_let _ _ JsA.fst ?_
                              (fun _ _ h => by sym => fsteps; tactic => exact h)
                            intro JsB hJsB
                            sym =>
                              fsteps_nogrp
                              fcall hIvExp; rename_i okE tLo tHi me hExpSpec; fsteps_nogrp
                              · fcall hAddHi; rename_i zuHi' hzuHi'; fsteps_nogrp
                                tactic =>
                                  have hokE : okE = true := by assumption
                                  obtain ⟨_, _, _, _, hExpBr⟩ := hExpSpec hokE
                                  obtain ⟨_, hdLoF, hhMul⟩ := hhLo hhLoF
                                  have hhalfR :
                                      f64ValRat (0x3FE0000000000000 : BitVec 64) = 1 / 2 :=
                                    f64ValRat_half
                                  rw [hhalfR] at hhMul
                                  obtain ⟨hd0F, hgtF, hdAdd⟩ := hdLo hdLoF
                                  obtain ⟨hc0F, hkNeF, hd0Add⟩ := hd0 hd0F
                                  obtain ⟨_, _, hkNeMul⟩ := hkNe hkNeF
                                  have hkEx := uitofp64_exact_lt_2_53 k.toNat
                                    (Nat.lt_of_le_of_lt (Nat.le_trans hkLeCap hkcM) (by decide))
                                  have hkVal : f64ValRat (packFloat .d
                                      (Float.Model.UnpackedFloat.ofInt
                                        .binary64 (k.toNat : Int))) = (k.toNat : Rat) := hkEx.2
                                  rw [hkVal] at hkNeMul
                                  obtain ⟨hgF, hgtBd⟩ := hgtLoBd hgtF
                                  have hc0Bd := hc0Lo hc0F
                                  let lbLoF1 := fun j =>
                                    if j = k.toNat then f64ValRat lbLo else lbLoF j
                                  let lbHiF1 := fun j =>
                                    if j = k.toNat then f64ValRat lbHi else lbHiF j
                                  let hLoF1 := fun j =>
                                    if j = k.toNat then f64ValRat hLo else hLoF j
                                  let tLoF1 := fun j =>
                                    if j = k.toNat then f64ValRat tLo else tLoF j
                                  let tHiF1 := fun j =>
                                    if j = k.toNat then f64ValRat tHi else tHiF j
                                  refine hJsB _ me (hJsA _ me (hJs1 _ me
                                    ⟨tLo, tHi, a2, a3, lbLoF1, lbHiF1, hLoF1, tLoF1, tHiF1,
                                      by fperm, fun _ =>
                                      ⟨hsatF, fun j hj hjM => ?_, fun hf => ?_⟩⟩))
                                  · by_cases hjk : j = k.toNat
                                    · subst hjk
                                      dsimp only [lbLoF1, lbHiF1, hLoF1, tLoF1, tHiF1]
                                      simp only [↓reduceIte]
                                      refine ⟨hLBK, hhLo0, hgF, ?_, hExpBr⟩
                                      by_cases hg0 : 0 ≤ f64ValRat g2Lo <;>
                                        simp only [hg0, ↓reduceIte] at hgtBd ⊢ <;> grind
                                    · dsimp only [lbLoF1, lbHiF1, hLoF1, tLoF1, tHiF1]
                                      simp only [hjk, ↓reduceIte]
                                      exact hPrevSteps j
                                        (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk) hjM
                                  · obtain ⟨hzuF0, _, hzuAdd⟩ := hzuHi' hf
                                    have hprevBd := hZuPrev hzuF0
                                    rw [foldl_range_tail_step]
                                    simp only [hkGeMin, ↓reduceIte]
                                    have hcongr := foldl_range_tail_congr
                                      ctx.kMinBV.toNat tHiF1 tHiF
                                      k.toNat (fun j hj => by
                                        dsimp only [tHiF1]
                                        simp only [Nat.ne_of_lt hj, ↓reduceIte])
                                    rw [hcongr]
                                    have htHiEq : tHiF1 k.toNat = f64ValRat tHi := by
                                      dsimp only [tHiF1]; simp only [↓reduceIte]
                                    rw [htHiEq]; grind
                              · tactic => exact hJsB _ me (hJsA _ me (hJs1 _ me
                                  ⟨tLo, tHi, a2, a3, lbLoF, lbHiF, hLoF, tLoF, tHiF,
                                    by fperm, fun h => Bool.noConfusion h⟩))
                        · tactic => exact hJsA _ mk (hJs1 _ mk ⟨a0, a1, a2, a3, lbLoF, lbHiF,
                            hLoF, tLoF, tHiF, hmk, fun h => Bool.noConfusion h⟩)
                        · tactic => exact hJsA _ mk (hJs1 _ mk ⟨a0, a1, a2, a3, lbLoF, lbHiF,
                            hLoF, tLoF, tHiF, hmk, fun h => Bool.noConfusion h⟩)
              · tactic =>
                  have hkLtMin : k.toNat < ctx.kMinBV.toNat := Nat.lt_of_not_le (by assumption)
                  refine hJs1 _ mk ⟨a0, a1, a2, a3, lbLoF, lbHiF, hLoF, tLoF, tHiF, hmk,
                    fun hsatF => ?_⟩
                  obtain ⟨_, _, hZuPrev⟩ := hUnsat hsatF
                  refine ⟨hsatF, fun j hj hjM =>
                    absurd (Nat.le_trans hjM (Nat.lt_succ_iff.mp hj)) (Nat.not_le_of_gt hkLtMin),
                    fun hf => ?_⟩
                  rw [foldl_range_tail_step]
                  simp only [Nat.not_le_of_gt hkLtMin, ↓reduceIte]; exact hZuPrev hf
          rintro ⟨zuHi1, sat1, ⟨⟩⟩ m1 ⟨b0, b1, b2, b3, lbLoF1, lbHiF1, hLoF1, tLoF1, tHiF1, hm1,
            hStep1⟩
          clear hmk
          refine bp_pass4_step2_wp hIvLn hAddLo hAddHi hSubLo hSubHi ctx hkcM hkcNC hncM hkLeCap
            (fun hs1 => ((hUnsat (hStep1 hs1).1).1 hkLeCap).2.2) hm1 hFail
            fun lbLo2 lbHi2 c0 c1 c2 c3 sat2 m2 hm2 hStep2 => ?_
          have hk1N := bp_bv_add1_toNat (a := k) (k_add1_lt64 hkLeCap hkcM)
          refine ih (lbLo2, lbHi2, zuHi1, sat2, k + (1 : BitVec 64), ()) m2
            (by dsimp only; rw [hk1N]
                exact Nat.sub_lt_sub_left (Nat.lt_succ_of_le hkLeCap) (Nat.lt_succ_self _)) ?_
          dsimp only
          refine ⟨c0, c1, c2, c3, lbLoF1, lbHiF1, hLoF1, tLoF1, tHiF1, hm2,
            hk1N ▸ Nat.add_le_add_right hkLeCap 1, fun hs2 => ?_⟩
          obtain ⟨hs1, hLB2⟩ := hStep2 hs2
          obtain ⟨_, hSt1, hZu1⟩ := hStep1 hs1
          rw [hk1N]
          exact ⟨hLB2, hSt1, hZu1⟩

/-- Pass-4 tail-bound & final `RuqRatCert` witness assembly (`<= std3`, `0` sorry). -/
public theorem bp_pass4_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hIvLn : Γ.Has "iv_ln_f64" ivLnF64Spec) (hIvExp : Γ.Has "iv_exp_neg_f64" ivExpNegF64Spec)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    {poolPtr certPtr workPtr eRef zLo zHi s0 s1 s2 s3 : BitVec 64}
    {pws cws wM wTail : List (BitVec 64)} {wLen : Nat} {R : Mem 64 → Prop} {mem : Mem 64}
    (ctx : BpCtx pws cws wLen)
    (hwML : wM.length = ctx.scrOff.toNat) (hwTL : wTail.length = wLen - (ctx.scrOff.toNat + 4))
    (hm : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mem)
    (hPre : BpPre4Inv pws cws wM eRef zLo zHi)
    (hPost : ∀ (ok : Bool) (wws' : List (BitVec 64)) (m' : Mem 64),
      wws'.length = wLen →
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R) m' →
      (ok = true →
        ∃ (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C),
          decodeRuqPoolWords pws = some P ∧ decodeRuqCertWords P cws = some C ∧
          let hdrOut : List (BitVec 64) :=
            [1#64, 0#64, BitVec.ofNat 64 C.mDedup, BitVec.ofNat 64 C.bestIdx.val] ++
              (wws'.drop 4).take (4 + 4 * C.mDedup + 2 * P.nComps)
          decodeRuqOutWords P C hdrOut = some O ∧ RuqRatCert P C O) →
      Q (ok, ()) m') :
    wp Γ Q X (bpPass4Sub workPtr ctx.nRawBV ctx.ncBV ctx.kcBV ctx.flagsBV ctx.nEffBV
      ctx.gammaBV ctx.unseenBV ctx.kMinBV ctx.scrOff eRef zLo) mem := by
  have hPool := ctx.hPoolHdr; have hCert := ctx.hCertHdr
  have hScrBig : ctx.scrOff.toNat + 4 < 2 ^ 60 := by
    have hmM : ctx.mBV.toNat ≤ 4096 :=
      ctx.hmEq ▸ Nat.le_trans hCert.2.2.2.2.1 hPool.2.2.2.2.2.2.2.2.2.2.1
    have hncM : ctx.ncBV.toNat ≤ 65536 := ctx.hncEq ▸ hPool.2.2.2.2.2.2.2.2.1
    rw [ctx.hscr]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hmM) _)
        (Nat.mul_le_mul_left 2 hncM)) 4) (by decide)
  have hwFit := ctx.hwFit
  have hFail : ∀ (a0 a1 a2 a3 : BitVec 64) (m' : Mem 64),
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM ⋆
        cell64 (workPtr + ctx.scrOff * 8#64) a0 ⋆
        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) a1 ⋆
        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) a2 ⋆
        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) a3 ⋆
        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m' →
      Q (false, ()) m' := fun a0 a1 a2 a3 m' hm' => by
    have hj := bp_array64_join_scr4 workPtr ctx.scrOff wM wTail a0 a1 a2 a3 hwML hScrBig
    exact hPost false (wM ++ [a0, a1, a2, a3] ++ wTail) m'
      (by simp only [List.length_append, List.length_cons, List.length_nil, hwML]
          exact scr4_len_eq hwFit hwTL)
      (by rw [← hj]; exact fperm% hm') (fun h => Bool.noConfusion h)
  have hRetOk : ∀ (tailBit a0 a1 a2 a3 : BitVec 64) (m' : Mem 64),
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr (wM.set 7 tailBit) ⋆
        cell64 (workPtr + ctx.scrOff * 8#64) a0 ⋆
        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) a1 ⋆
        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) a2 ⋆
        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) a3 ⋆
        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m' →
      f64IsFinite tailBit = true → 0 ≤ f64ValRat tailBit → f64ValRat tailBit ≤ 1 →
      (((pws.getD 7 0#64 &&& ruqFlagTailBound) != 0#64) = true →
        ∀ (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C),
          decodeRuqPoolWords pws = some P → decodeRuqCertWords P cws = some C →
          O.eRef = f64ValRat eRef → O.zLo = f64ValRat zLo → O.tailHi = f64ValRat tailBit →
          TailStepRat P C O) →
      Q (true, ()) m' := fun tailBit a0 a1 a2 a3 m' hm' htf ht0 ht1 hTR => by
    have hml' : (wM.set 7 tailBit).length = ctx.scrOff.toNat := List.length_set.trans hwML
    have hj := bp_array64_join_scr4 workPtr ctx.scrOff (wM.set 7 tailBit) wTail a0 a1 a2 a3
      hml' hScrBig
    exact hPost true (wM.set 7 tailBit ++ [a0, a1, a2, a3] ++ wTail) m'
      (by simp only [List.length_append, List.length_cons, List.length_nil, hml']
          exact scr4_len_eq hwFit hwTL)
      (by rw [← hj]; exact fperm% hm')
      (fun _ => assemble_final_ruq_witness ctx hPre htf ht0 ht1 hTR)
  have hw7 : 7 < wM.length := hwML ▸ ctx_7_lt_scr ctx
  unfold bpPass4Sub
  by_cases hFl0 : (ctx.flagsBV &&& 1#64) = 0#64
  · sym =>
      fsteps
      tactic =>
        refine hRetOk 0#64 s0 s1 s2 s3 _ (by framecalc) f64IsFinite_zero_c
          (f64ValRat_zero ▸ Rat.le_refl) f64ValRat_zero_le_one fun hne => ?_
        rw [← ctx.hflEq] at hne
        change ((ctx.flagsBV &&& 1#64) != 0#64) = true at hne
        rw [hFl0] at hne; cases hne
  · have hFlagOn : ((pws.getD 7 0#64 &&& ruqFlagTailBound) != 0#64) = true := by
      rw [← ctx.hflEq]; exact bne_iff_ne.mpr hFl0
    sym =>
      fsteps_nogrp
      fcall hIvLn; rename_i okUr lnUrLo lnUrHi m1 hUrSpec; fsteps_nogrp
      · fcall hIvLn; rename_i okNr lnNrLo lnNrHi m2 hNrSpec; fsteps_nogrp
        · fcall hIvLn; rename_i okNe lnNeLo lnNeHi m3 hNeSpec; fsteps_nogrp
          · fcall hSubLo; rename_i d0 hd0; fsteps_nogrp
            fcall hMulLo; rename_i d1 hd1; fsteps_nogrp
            fcall hSubLo; rename_i c0Lo hc0Lo; fsteps_nogrp
            fcall hSubLo; rename_i gm1 hgm1; fsteps_nogrp
            fcall hMulLo; rename_i g2Lo hg2Lo; fsteps_nogrp
            ftactic =>
              have ⟨_, _, _, _, hUrBr⟩ := hUrSpec (by assumption)
              have ⟨_, _, _, _, hNrBr⟩ := hNrSpec (by assumption)
              have ⟨_, _, _, _, hNeBr⟩ := hNeSpec (by assumption)
              have hnRM : ctx.nRawBV.toNat ≤ ruqMaxNRaw := ctx.hnRawEq ▸ hPool.2.2.2.2.1
              have hnREx := uitofp64_exact_lt_2_53 ctx.nRawBV.toNat
                (Nat.lt_of_le_of_lt hnRM (by decide))
              have hnRVal : f64ValRat (packFloat .d (Float.Model.UnpackedFloat.ofInt .binary64
                  (ctx.nRawBV.toNat : Int))) = (ctx.nRawBV.toNat : Rat) := hnREx.2
              rw [hnRVal] at hNrBr
              have hc0Bd : f64IsFinite c0Lo = true →
                  f64ValRat c0Lo ≤
                    f64ValRat ctx.nEffBV * (f64ValRat lnUrLo - f64ValRat lnNrHi) -
                      f64ValRat eRef := by
                intro hf; obtain ⟨hd1F, _, hsub⟩ := hc0Lo hf
                obtain ⟨_, hd0F, hmul⟩ := hd1 hd1F
                obtain ⟨_, _, hsub0⟩ := hd0 hd0F
                have hneNN : (0 : Rat) ≤ f64ValRat ctx.nEffBV :=
                  Rat.le_trans (by decide) (ctx.hnEffEq ▸ hPool.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                have h1 := Rat.mul_le_mul_of_nonneg_left hsub0 hneNN
                grind
              have hg2Bd : f64IsFinite g2Lo = true →
                  f64ValRat g2Lo ≤ 2 * (f64ValRat ctx.gammaBV - 1) := by
                intro hf; obtain ⟨_, hgmF, hmul⟩ := hg2Lo hf
                obtain ⟨_, _, hsub⟩ := hgm1 hgmF
                have h2r : f64ValRat (0x4000000000000000 : BitVec 64) = 2 := f64ValRat_two
                have h1r : f64ValRat (0x3FF0000000000000 : BitVec 64) = 1 := f64ValRat_one
                rw [h2r] at hmul; rw [h1r] at hsub; grind
              exact bp_pass4_loop_wp hIvLn hIvExp hAddLo hAddHi hSubLo hSubHi hMulLo hDivHi ctx
                hwML hwTL (by fperm) hPre hFlagOn hUrBr hNrBr hNeBr
                hc0Bd hg2Bd hFail (fun t b0 b1 b2 b3 m' hm' htf ht0 ht1 hTR =>
                  hRetOk t b0 b1 b2 b3 m' hm' htf ht0 ht1 (fun _ => hTR))
          · tactic => exact hFail lnNeLo lnNeHi s2 s3 m3 (by fperm)
        · tactic => exact hFail lnNrLo lnNrHi s2 s3 m2 (by fperm)
      · tactic => exact hFail lnUrLo lnUrHi s2 s3 m1 (by fperm)

#assert_std3 bp_pass4_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.BoltzmannPipsPass4
