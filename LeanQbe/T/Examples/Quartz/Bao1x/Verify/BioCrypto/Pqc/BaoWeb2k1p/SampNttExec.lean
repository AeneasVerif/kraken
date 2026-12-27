/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.AuxLeakOk
import Kraken.OmniSemantics

/-!
# Relocatable Full `SampleNTT` (FIPS 203 Alg. 7) Proof (`Pqc.BaoWeb2k1p.SampNttExec`)

Proves **`sampNtt_ct`**: full multi-block `SampleNTT` loop (`7 × 3 lanes = 168 B` per SHAKE128
squeeze block) exiting cleanly to `auxBase + 0x168#32` (`.Lfinish_flush`) with `stk'[4] = 128#32`,
`stk'[115..242] = packPolyU16 poly` matching `BoringSsl.Ref.MlKem768.sampleNTTScan`, and
`AuxCoreLeakOk auxBase Δ`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

private theorem squeezeBlock168_eq_chunks (st : KeccakState) :
    ((List.range 21).map fun i => storeU64LE (st.getD i 0)).flatten =
    ((List.range 7).map fun c => wordsLEBytes (unpackLaneWords st (3 * c) 3)).flatten := by
  have h1 : ∀ c : Nat, wordsLEBytes (unpackLaneWords st (3 * c) 3) =
      storeU64LE (st.getD (3 * c) 0) ++ storeU64LE (st.getD (3 * c + 1) 0) ++
      storeU64LE (st.getD (3 * c + 2) 0) := fun c => by
    rw [wordsLEBytes_unpackLaneWords]
    have hr3 : List.range 3 = [0, 1, 2] := by decide
    rw [hr3]; simp [List.append_assoc]
  have hr21 : List.range 21 =
      [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] := by decide
  have hr7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
  rw [hr21, hr7]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    h1, List.append_assoc]

private theorem sampleNTTScan_full_eq {bs : List UInt8} {acc : List Nat} {poly : Poly}
    (hfull : acc.length = mlkemN) (hsc : sampleNTTScan bs acc = some poly) :
    acc.reverse = poly := by
  cases bs with
  | nil =>
    simp only [sampleNTTScan, hfull, ge_iff_le, Nat.le_refl, ↓reduceIte, Option.some.injEq] at hsc
    rw [← hsc, List.take_of_length_le (by rw [hfull]; exact Nat.le_refl _)]
  | cons b0 t0 =>
    cases t0 with
    | nil =>
      simp only [sampleNTTScan, hfull, ge_iff_le, Nat.le_refl, ↓reduceIte, Option.some.injEq] at hsc
      rw [← hsc, List.take_of_length_le (by rw [hfull]; exact Nat.le_refl _)]
    | cons b1 t1 =>
      cases t1 with
      | nil =>
        simp only [sampleNTTScan, hfull, ge_iff_le, Nat.le_refl, ↓reduceIte,
          Option.some.injEq] at hsc
        rw [← hsc, List.take_of_length_le (by rw [hfull]; exact Nat.le_refl _)]
      | cons b2 t2 =>
        simp only [sampleNTTScan, hfull, ge_iff_le, Nat.le_refl, ↓reduceIte,
          Option.some.injEq] at hsc
        rw [← hsc, List.take_of_length_le (by rw [hfull]; exact Nat.le_refl _)]

/-- Post-scan loop-tail helper (`+0xb8..+0xc8`): stores `a2` to `12(sp)`, compares `tp` vs `sp+116`,
and branches to `+0x14` (next 3-lane chunk) or jumps to `+0x10` (next SHAKE128 block). -/
private theorem sampNtt_scan24_tail_ct {auxBase roBase : BitVec 32} {stP : KeccakState}
    {remC' : Nat} {acc2 : List Nat} {rfS2 : RegFile 32} {stk stkS2 : List (BitVec 32)}
    {dmS2 : Mem 32} {csrs : CsrFile 32} {R : Mem 32 → Prop} {tr2 : LeakTrace 32}
    (halAux : auxBase.toNat % 4 = 0) (hfitAux : auxBase.toNat + 0x1e8 + 1768 + 212 ≤ 0x1000)
    (halRo : roBase.toNat % 4 = 0) (hfitRo : roBase.toNat + 4 * sharedRodataWords.length ≤ 0x1000)
    (hleC : remC' + 1 ≤ 7) (hstkLen0 : stk.length = 244)
    (hbufS2 : HasBiBuf stkS2 8 (encodeCompState stP)) (hpS2 : HasSampledPrefix stkS2 acc2)
    (hspS2 : rfS2.get .sp = kStkBase)
    (hs1S2 : rfS2.get .s1 = BitVec.ofNat 32 (mlkemN - acc2.length))
    (ha2S2 : rfS2.get .a2 = kStkBase + BitVec.ofNat 32 (2 * (230 + acc2.length)))
    (htpS2 : rfS2.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + 3 * (7 - (remC' + 1)) + 3)))
    (hgpS2 : rfS2.get .gp = 0x00121106#32 >>> (3 * (7 - (remC' + 1)) + 3))
    (h0S2 : stkS2[0]'(by rw [hpS2.stkLen]; omega) = stk[0]'(by rw [hstkLen0]; omega))
    (h4S2 : stkS2[4]'(by rw [hpS2.stkLen]; omega) = 128#32)
    (h7S2 : stkS2[7]'(by rw [hpS2.stkLen]; omega) = stk[7]'(by rw [hstkLen0]; omega))
    (hdmS2 : dmS2 =⋆ Eq (words32Mem kStkBase stkS2) ⋆ Eq (words32Mem roBase sharedRodataWords) ⋆ R)
      :
    let c := 7 - (remC' + 1)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sampNttImg auxBase)
      (fun stS => ∃ rfS stkS dmS ΔT, AuxCoreLeakOk auxBase ΔT ∧ stS.leak = tr2 ++ ΔT ∧
        stS.ms.pc = pcOf32 (auxBase + (if remC' == 0 then 0x10#32 else 0x14#32)) ∧
        HasBiBuf stkS 8 (encodeCompState stP) ∧
        ∃ hpS : HasSampledPrefix stkS acc2, rfS.get .sp = kStkBase ∧
        rfS.get .s1 = BitVec.ofNat 32 (mlkemN - acc2.length) ∧
        rfS.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + 3 * c + 3)) ∧
        rfS.get .gp = 0x00121106#32 >>> (3 * c + 3) ∧
        stkS[0]'(by rw [hpS.stkLen]; omega) = stk[0]'(by rw [hstkLen0]; omega) ∧
        stkS[3]'(by rw [hpS.stkLen]; omega) =
          kStkBase + BitVec.ofNat 32 (2 * (230 + acc2.length)) ∧
        stkS[4]'(by rw [hpS.stkLen]; omega) = 128#32 ∧
        stkS[7]'(by rw [hpS.stkLen]; omega) = stk[7]'(by rw [hstkLen0]; omega) ∧
        (dmS =⋆ Eq (words32Mem kStkBase stkS) ⋆ Eq (words32Mem roBase sharedRodataWords) ⋆ R) ∧
        stS.ms.data = { regs := rfS, dmem := dmS, csrs := csrs })
      ⟨⟨{ regs := rfS2, dmem := dmS2, csrs := csrs }, pcOf32 (auxBase + BitVec.ofNat 32 0xb8)⟩,
        tr2⟩ := by
  intro c
  have hszS := sampNttImg_size
  have hfitS : auxBase.toNat + 220 ≤ 0x1000 := by omega
  have hfE0 : fetchAtOff sampNttImg 0xb8 = some (4, ⟨.SW .a2 ⟨.sp, .int64 12⟩⟩) :=
    fetchAtOff_sampNtt_at 52 (by decide)
  have hfE1 : fetchAtOff sampNttImg 0xbc = some (2, ⟨.ADDI .a5 .sp (.int64 112)⟩) :=
    fetchAtOff_sampNtt_at 53 (by decide)
  have hfE2 : fetchAtOff sampNttImg 0xbe = some (2, ⟨.ADDI .a5 .a5 (.int64 4)⟩) :=
    fetchAtOff_sampNtt_at 54 (by decide)
  let rfS3 := (rfS2.set .a5 (kStkBase + 112#32)).set .a5 (kStkBase + 116#32)
  let stkS3 := stkS2.set 3 (kStkBase + BitVec.ofNat 32 (2 * (230 + acc2.length)))
  let ΔE3 : LeakTrace 32 :=
    [.fetch (auxBase + 0xb8#32) 4, .store (kStkBase + 12#32) .W32,
     .fetch (auxBase + 0xbc#32) 2, .fetch (auxBase + 0xbe#32) 2]
  have hE3Eval : evalAutoBlock sampNttImg auxBase kStkBase roBase
      (fun k _ => if k == 0 then .stk 3 else .none) 3 0 0xb8 rfS2 stkS2 sharedRodataWords =
      some (0xc0, rfS3, stkS3, ΔE3) := by
    have hlen2 := hpS2.stkLen
    have h12 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
    have h112 : (112 : Int64).toBitVec.setWidth 32 = 112#32 := by decide
    have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have ha5s : (rfS2.set .a5 (kStkBase + 112#32)).get .a5 = kStkBase + 112#32 :=
      RegFile.get_set_same rfS2 (by decide) _
    have h116 : kStkBase + 112#32 + 4#32 = kStkBase + 116#32 := by decide
    have hsp12 : (kStkBase + 12#32 == kStkBase + BitVec.ofNat 32 (4 * 3)) = true := by decide
    simp only [evalAutoBlock, hszS, show (0xb8 : Nat) < 220 by decide,
      show (0xb8 + 4 : Nat) < 220 by decide, show (0xb8 + 4 + 2 : Nat) < 220 by decide,
      show (3 : Nat) < 244 by decide, show ((0 : Nat) == 0) = true by decide,
      hfE0, hfE1, hfE2, stepFlatOp, MemExpr.eval, ConstExpr.interp!, h12, h112, h4, hlen2,
      hspS2, ha2S2, ha5s, h116, hsp12, ↓reduceIte, List.cons_append, List.nil_append,
      rfS3, stkS3, ΔE3]
  refine evalAutoBlock_sound halAux (by rw [hszS]; exact hfitS) (by decide)
    (by rw [hpS2.stkLen]; decide) halRo hfitRo hdmS2 hE3Eval fun dmS3 hdmS3 => ?_
  have hrfS3_keep : ∀ r : Reg, r ≠ .a5 → rfS3.get r = rfS2.get r := fun r hr => by
    dsimp only [rfS3]
    rw [RegFile.get_set_of_ne _ hr.symm, RegFile.get_set_of_ne _ hr.symm]
  have htpS3 : rfS3.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + 3 * c + 3)) :=
    (hrfS3_keep .tp (by decide)).trans htpS2
  have hgpS3 : rfS3.get .gp = 0x00121106#32 >>> (3 * c + 3) :=
    (hrfS3_keep .gp (by decide)).trans hgpS2
  have hbufS3 : HasBiBuf stkS3 8 (encodeCompState stP) :=
    ⟨by rw [List.length_set, hpS2.stkLen], by decide,
     fun i => by dsimp only [stkS3]; rw [List.getElem_set_ne (by omega)]; exact hbufS2.evenOk i,
     fun i => by dsimp only [stkS3]; rw [List.getElem_set_ne (by omega)]; exact hbufS2.oddOk i⟩
  have hpS3 : HasSampledPrefix stkS3 acc2 :=
    ⟨by rw [List.length_set, hpS2.stkLen], hpS2.accLe, fun i hi => by
      rw [← hpS2.halfOk i hi]; unfold getHalfInStk; dsimp only [stkS3]
      have hlti : (230 + i) / 2 < stkS2.length := by
        rw [hpS2.stkLen]; have := hpS2.accLe; unfold mlkemN at *; omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_set]; exact hlti),
        List.getElem?_eq_getElem hlti, List.getElem_set_ne (by omega)]⟩
  have hokE3 : AuxCoreLeakOk auxBase ΔE3 :=
    auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
    auxCoreLeakOk_cons_stkStore (by decide) (by decide) <|
    auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
    auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) (auxCoreLeakOk_nil auxBase)
  have hBack3l : auxBase + 0xc0#32 + (-172 : Int64).toBitVec.setWidth 32 =
      auxBase + 0x14#32 := by rw [BitVec.add_assoc]; rfl
  have hfBneTp : fetchAtOff sampNttImg 0xc0 = some (4, ⟨.BNE .tp .a5 (.int64 (-172))⟩) :=
    fetchAtOff_sampNtt_at 55 (by decide)
  have hfJalBlk : fetchAtOff sampNttImg 0xc4 = some (4, ⟨.JAL .x0 (.int64 (-180))⟩) :=
    fetchAtOff_sampNtt_at 56 (by decide)
  refine stepReloc_bne halAux (by rw [hszS]; exact hfitS) (by rw [hszS]; decide) hfBneTp
    (fun _ => by rw [hBack3l]; exact even_add_const auxBase 0x14 halAux (by omega) (by decide)) ?_
  dsimp only
  have ha5S3 : rfS3.get .a5 = kStkBase + 116#32 := RegFile.get_set_same _ (by decide) _
  have h0S3 : stkS3[0]'(by rw [hpS3.stkLen]; omega) = stk[0]'(by rw [hstkLen0]; omega) := by
    dsimp only [stkS3]; rw [List.getElem_set_ne (by decide)]; exact h0S2
  have h3S3 : stkS3[3]'(by rw [hpS3.stkLen]; omega) =
      kStkBase + BitVec.ofNat 32 (2 * (230 + acc2.length)) := by
    dsimp only [stkS3]; rw [List.getElem_set_self]
  have h4S3 : stkS3[4]'(by rw [hpS3.stkLen]; omega) = 128#32 := by
    dsimp only [stkS3]; rw [List.getElem_set_ne (by decide)]; exact h4S2
  have h7S3 : stkS3[7]'(by rw [hpS3.stkLen]; omega) = stk[7]'(by rw [hstkLen0]; omega) := by
    dsimp only [stkS3]; rw [List.getElem_set_ne (by decide)]; exact h7S2
  cases remC' with
  | zero =>
    have heqT : (rfS3.get .tp != rfS3.get .a5) = false := by
      rw [htpS3, ha5S3]; have : 4 * (8 + 3 * c + 3) = 116 := by omega
      rw [this]; rfl
    rw [heqT]; simp only [Bool.false_eq_true, ↓reduceIte,
      show auxBase + 0xc0#32 + 4#32 = auxBase + 0xc4#32 by rw [BitVec.add_assoc]; rfl]
    have hBackBlk : auxBase + 0xc4#32 + (-180 : Int64).toBitVec.setWidth 32 =
        auxBase + 0x10#32 := by rw [BitVec.add_assoc]; rfl
    refine stepReloc_jal halAux (by rw [hszS]; exact hfitS) (by rw [hszS]; decide) hfJalBlk
      (by rw [hBackBlk]; exact even_add_const auxBase 0x10 halAux (by omega) (by decide)) ?_
    rw [hBackBlk, RegFile.set_x0]
    exact .done _ ⟨rfS3, stkS3, dmS3,
      ΔE3 ++ [.fetch (auxBase + 0xc0#32) 4, .branch false] ++
        [.fetch (auxBase + 0xc4#32) 4, .jump],
      auxCoreLeakOk_append (auxCoreLeakOk_append hokE3
        (auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide)
          (auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase))))
        (auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide)
          (auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase))),
      by simp only [List.append_assoc], rfl, hbufS3, hpS3,
      (hrfS3_keep .sp (by decide)).trans hspS2, (hrfS3_keep .s1 (by decide)).trans hs1S2,
      htpS3, hgpS3, h0S3, h3S3, h4S3, h7S3, hdmS3, rfl⟩
  | succ remC'' =>
    have hneT : (rfS3.get .tp != rfS3.get .a5) = true := by
      rw [htpS3, ha5S3]; simp only [bne_iff_ne]
      intro h
      have h1 : BitVec.ofNat 32 (4 * (8 + 3 * c + 3)) = 116#32 := by
        have hsub := congrArg (fun x : BitVec 32 => (-kStkBase) + x) h
        simpa only [← BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add] using hsub
      have hc : 4 * (8 + 3 * c + 3) < 116 := by dsimp only [c]; omega
      have hn := congrArg BitVec.toNat h1
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * (8 + 3 * c + 3) < 2 ^ 32)]
        at hn
      omega
    rw [hneT, hBack3l]; simp only [↓reduceIte]
    exact .done _ ⟨rfS3, stkS3, dmS3, ΔE3 ++ [.fetch (auxBase + 0xc0#32) 4, .branch true],
      auxCoreLeakOk_append hokE3
        (auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide)
          (auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase))),
      by simp only [List.append_assoc], rfl, hbufS3, hpS3,
      (hrfS3_keep .sp (by decide)).trans hspS2, (hrfS3_keep .s1 (by decide)).trans hs1S2,
      htpS3, hgpS3, h0S3, h3S3, h4S3, h7S3, hdmS3, rfl⟩

/-- Helper executing the 2×12B scan (`+0x20..+0xc8`) for one 3-lane chunk `c` (`remC' = 6 - c`). -/
private theorem sampNtt_scan24_ct {auxBase roBase : BitVec 32} {stP : KeccakState}
    {remC' : Nat} {poly : Poly} {tailBytes : List UInt8} {accK : List Nat}
    {rfU : RegFile 32} {stk stkU : List (BitVec 32)} {dmU : Mem 32} {csrs : CsrFile 32}
    {R : Mem 32 → Prop} {trU : LeakTrace 32}
    (halAux : auxBase.toNat % 4 = 0) (hfitAux : auxBase.toNat + 0x1e8 + 1768 + 212 ≤ 0x1000)
    (halRo : roBase.toNat % 4 = 0) (hfitRo : roBase.toNat + 4 * sharedRodataWords.length ≤ 0x1000)
    (hleC : remC' + 1 ≤ 7) (hstkLen0 : stk.length = 244)
    (hbufU : HasBiBuf stkU 8 (encodeCompState stP)) (hpU : HasSampledPrefix stkU accK)
    (hspU : rfU.get .sp = kStkBase)
    (hs1U : rfU.get .s1 = BitVec.ofNat 32 (mlkemN - accK.length))
    (htpU : rfU.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + 3 * (7 - (remC' + 1)) + 3)))
    (hgpU : rfU.get .gp = 0x00121106#32 >>> (3 * (7 - (remC' + 1)) + 3))
    (h0U : stkU[0]'(by rw [hbufU.stkLen]; omega) = stk[0]'(by rw [hstkLen0]; omega))
    (h3U : stkU[3]'(by rw [hbufU.stkLen]; omega) =
      kStkBase + BitVec.ofNat 32 (2 * (230 + accK.length)))
    (h4U : stkU[4]'(by rw [hbufU.stkLen]; omega) = 128#32)
    (h7U : stkU[7]'(by rw [hbufU.stkLen]; omega) = stk[7]'(by rw [hstkLen0]; omega))
    (hW : ∀ j (hj : j < 6), stkU[60 + j]'(by rw [hbufU.stkLen]; omega) =
      (unpackLaneWords stP (3 * (7 - (remC' + 1))) 3)[j]'(by rw [unpackLaneWords_length]; exact hj))
    (hscStep :
      let c := 7 - (remC' + 1)
      let w0 := u64Lo (stP.getD (3 * c) 0); let w1 := u64Hi (stP.getD (3 * c) 0)
      let w2 := u64Lo (stP.getD (3 * c + 1) 0); let w3 := u64Hi (stP.getD (3 * c + 1) 0)
      let w4 := u64Lo (stP.getD (3 * c + 2) 0); let w5 := u64Hi (stP.getD (3 * c + 2) 0)
      let acc2 := scanCands (scanCands accK (cand12Words w0 w1 w2)) (cand12Words w3 w4 w5)
      sampleNTTScan
        (((List.range remC').map fun j =>
          wordsLEBytes (unpackLaneWords stP (3 * (c + 1 + j)) 3)).flatten ++ tailBytes) acc2 =
        some poly)
    (hdmU : dmU =⋆ Eq (words32Mem kStkBase stkU) ⋆ Eq (words32Mem roBase sharedRodataWords) ⋆ R) :
    let c := 7 - (remC' + 1)
    let w0 := u64Lo (stP.getD (3 * c) 0); let w1 := u64Hi (stP.getD (3 * c) 0)
    let w2 := u64Lo (stP.getD (3 * c + 1) 0); let w3 := u64Hi (stP.getD (3 * c + 1) 0)
    let w4 := u64Lo (stP.getD (3 * c + 2) 0); let w5 := u64Hi (stP.getD (3 * c + 2) 0)
    let acc2 := scanCands (scanCands accK (cand12Words w0 w1 w2)) (cand12Words w3 w4 w5)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sampNttImg auxBase)
      (fun stS => ∃ rfS stkS dmS ΔS, AuxCoreLeakOk auxBase ΔS ∧ stS.leak = trU ++ ΔS ∧
        ((stS.ms.pc = pcOf32 (auxBase + 0x168#32) ∧
          ∃ hlenS : stkS.length = 244, rfS.get .sp = kStkBase ∧
          stkS[0]'(by rw [hlenS]; omega) = stk[0]'(by rw [hstkLen0]; omega) ∧
          stkS[4]'(by rw [hlenS]; omega) = 128#32 ∧
          stkS[7]'(by rw [hlenS]; omega) = stk[7]'(by rw [hstkLen0]; omega) ∧
          (∀ k (hk : k < 128), stkS[115 + k]'(by rw [hlenS]; omega) =
            (packPolyU16 poly)[k]'(by rw [packPolyU16_length]; exact hk)) ∧
          (dmS =⋆ Eq (words32Mem kStkBase stkS) ⋆ Eq (words32Mem roBase sharedRodataWords) ⋆ R) ∧
          stS.ms.data = { regs := rfS, dmem := dmS, csrs := csrs }) ∨
        (stS.ms.pc = pcOf32 (auxBase + (if remC' == 0 then 0x10#32 else 0x14#32)) ∧
          acc2.length < mlkemN ∧ HasBiBuf stkS 8 (encodeCompState stP) ∧
          ∃ hpS : HasSampledPrefix stkS acc2, rfS.get .sp = kStkBase ∧
          rfS.get .s1 = BitVec.ofNat 32 (mlkemN - acc2.length) ∧
          rfS.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + 3 * c + 3)) ∧
          rfS.get .gp = 0x00121106#32 >>> (3 * c + 3) ∧
          stkS[0]'(by rw [hpS.stkLen]; omega) = stk[0]'(by rw [hstkLen0]; omega) ∧
          stkS[3]'(by rw [hpS.stkLen]; omega) =
            kStkBase + BitVec.ofNat 32 (2 * (230 + acc2.length)) ∧
          stkS[4]'(by rw [hpS.stkLen]; omega) = 128#32 ∧
          stkS[7]'(by rw [hpS.stkLen]; omega) = stk[7]'(by rw [hstkLen0]; omega) ∧
          (dmS =⋆ Eq (words32Mem kStkBase stkS) ⋆ Eq (words32Mem roBase sharedRodataWords) ⋆ R) ∧
          stS.ms.data = { regs := rfS, dmem := dmS, csrs := csrs })))
      ⟨⟨{ regs := rfU, dmem := dmU, csrs := csrs }, pcOf32 (auxBase + 0x20#32)⟩, trU⟩ := by
  intro c w0 w1 w2 w3 w4 w5 acc2
  let acc1 := scanCands accK (cand12Words w0 w1 w2)
  have hszS := sampNttImg_size
  have hfitS : auxBase.toNat + 220 ≤ 0x1000 := by omega
  have hokF : ∀ off sz (tl : LeakTrace 32), off < 360 → off % 2 = 0 →
      (off % 4 = 2 →
        ((sharedAuxWords.getD (off / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 ≠ 3#2) →
      AuxCoreLeakOk auxBase tl →
      AuxCoreLeakOk auxBase (.fetch (auxBase + BitVec.ofNat 32 off) sz :: tl) :=
    fun _ _ _ h1 h2 h3 h4 => auxCoreLeakOk_cons_auxFetch h1 h2 h3 h4
  have hfS0 : fetchAtOff sampNttImg 0x20 = some (2, ⟨.ADDI .a0 .sp (.int64 240)⟩) :=
    fetchAtOff_sampNtt_at 9 (by decide)
  have hfS1 : fetchAtOff sampNttImg 0x22 = some (2, ⟨.ADDI .a1 .sp (.int64 264)⟩) :=
    fetchAtOff_sampNtt_at 10 (by decide)
  have hfS2 : fetchAtOff sampNttImg 0x24 = some (2, ⟨.LW .a2 ⟨.sp, .int64 12⟩⟩) :=
    fetchAtOff_sampNtt_at 11 (by decide)
  have hfS3 : fetchAtOff sampNttImg 0x26 = some (2, ⟨.LUI .a4 (.int64 1)⟩) :=
    fetchAtOff_sampNtt_at 12 (by decide)
  have hfS4 : fetchAtOff sampNttImg 0x28 = some (4, ⟨.ADDI .a4 .a4 (.int64 (-767))⟩) :=
    fetchAtOff_sampNtt_at 13 (by decide)
  have hfS5 : fetchAtOff sampNttImg 0x2c = some (2, ⟨.LUI .x27 (.int64 1)⟩) :=
    fetchAtOff_sampNtt_at 14 (by decide)
  have hfS6 : fetchAtOff sampNttImg 0x2e = some (2, ⟨.ADDI .x27 .x27 (.int64 (-1))⟩) :=
    fetchAtOff_sampNtt_at 15 (by decide)
  let r1 := rfU.set .a0 (kStkBase + 240#32)
  let r2 := r1.set .a1 (kStkBase + 264#32)
  let r3 := r2.set .a2 (kStkBase + BitVec.ofNat 32 (2 * (230 + accK.length)))
  let r4 := r3.set .a4 (1#32 <<< 12)
  let r5 := r4.set .a4 (BitVec.ofNat 32 mlkemQ)
  let r6 := r5.set .x27 (1#32 <<< 12)
  let rfS0 := r6.set .x27 0xfff#32
  let ΔS0 : LeakTrace 32 :=
    [.fetch (auxBase + 0x20#32) 2, .fetch (auxBase + 0x22#32) 2,
     .fetch (auxBase + 0x24#32) 2, .load (kStkBase + 12#32) .W32,
     .fetch (auxBase + 0x26#32) 2, .fetch (auxBase + 0x28#32) 4,
     .fetch (auxBase + 0x2c#32) 2, .fetch (auxBase + 0x2e#32) 2]
  have hS0Eval : evalAutoBlock sampNttImg auxBase kStkBase roBase
      (fun k _ => if k == 2 then .stk 3 else .none) 7 0 0x20 rfU stkU sharedRodataWords =
      some (0x30, rfS0, stkU, ΔS0) := by
    have hlenU := hbufU.stkLen
    have h240 : (240 : Int64).toBitVec.setWidth 32 = 240#32 := by decide
    have h264 : (264 : Int64).toBitVec.setWidth 32 = 264#32 := by decide
    have h12 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
    have h1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
    have hm767 : (-767 : Int64).toBitVec.setWidth 32 = (-767#32 : BitVec 32) := by decide
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = (-1#32 : BitVec 32) := by decide
    have hqAdd : (1#32 <<< 12) + (-767#32 : BitVec 32) = BitVec.ofNat 32 mlkemQ := by decide
    have hfAdd : (1#32 <<< 12) + (-1#32 : BitVec 32) = 0xfff#32 := by decide
    have hr1sp : r1.get .sp = kStkBase := (RegFile.get_set_of_ne rfU (by decide) _).trans hspU
    have hr2sp : r2.get .sp = kStkBase := (RegFile.get_set_of_ne r1 (by decide) _).trans hr1sp
    have hr4a4 : r4.get .a4 = 1#32 <<< 12 := RegFile.get_set_same r3 (by decide) _
    have hr6x27 : r6.get .x27 = 1#32 <<< 12 := RegFile.get_set_same r5 (by decide) _
    have hsp12 : (kStkBase + 12#32 == kStkBase + BitVec.ofNat 32 (4 * 3)) = true := by decide
    simp only [evalAutoBlock, hszS, show (0x20 : Nat) < 220 by decide,
      show (0x20 + 2 : Nat) < 220 by decide, show (0x20 + 2 + 2 : Nat) < 220 by decide,
      show (0x20 + 2 + 2 + 2 : Nat) < 220 by decide,
      show (0x20 + 2 + 2 + 2 + 2 : Nat) < 220 by decide,
      show (0x20 + 2 + 2 + 2 + 2 + 4 : Nat) < 220 by decide,
      show (0x20 + 2 + 2 + 2 + 2 + 4 + 2 : Nat) < 220 by decide,
      show ((2 : Nat) == 2) = true by decide,
      hfS0, hfS1, hfS2, hfS3, hfS4, hfS5, hfS6, stepFlatOp, MemExpr.eval, ConstExpr.interp!,
      h240, h264, h12, h1, hm767, hm1, hqAdd, hfAdd, hlenU, hspU, hr1sp, hr2sp, hr4a4, hr6x27,
      h3U, hsp12, show rfU.set .a0 (kStkBase + 240#32) = r1 from rfl,
      show r1.set .a1 (kStkBase + 264#32) = r2 from rfl,
      show r2.set .a2 (kStkBase + BitVec.ofNat 32 (2 * (230 + accK.length))) = r3 from rfl,
      show r3.set .a4 (1#32 <<< 12) = r4 from rfl,
      show r4.set .a4 (BitVec.ofNat 32 mlkemQ) = r5 from rfl,
      show r5.set .x27 (1#32 <<< 12) = r6 from rfl,
      show (3 : Nat) < 244 by decide, ↓reduceDIte, ↓reduceIte,
      List.cons_append, List.nil_append, rfS0, ΔS0]
  have hokS0 : AuxCoreLeakOk auxBase ΔS0 :=
    hokF 0x20 2 _ (by decide) (by decide) (by decide) <|
    hokF 0x22 2 _ (by decide) (by decide) (by decide) <|
    hokF 0x24 2 _ (by decide) (by decide) (by decide) <|
    auxCoreLeakOk_cons_other (by simp) (by simp) <|
    hokF 0x26 2 _ (by decide) (by decide) (by decide) <|
    hokF 0x28 4 _ (by decide) (by decide) (by decide) <|
    hokF 0x2c 2 _ (by decide) (by decide) (by decide) <|
    hokF 0x2e 2 _ (by decide) (by decide) (by decide) (auxCoreLeakOk_nil auxBase)
  have hrfS0_keep : ∀ r : Reg, r ≠ .a0 → r ≠ .a1 → r ≠ .a2 → r ≠ .a4 → r ≠ .x27 →
      rfS0.get r = rfU.get r := fun r h0 h1 h2 h4 hx => by
    dsimp only [rfS0, r6, r5, r4, r3, r2, r1]
    rw [RegFile.get_set_of_ne _ hx.symm, RegFile.get_set_of_ne _ hx.symm,
      RegFile.get_set_of_ne _ h4.symm, RegFile.get_set_of_ne _ h4.symm,
      RegFile.get_set_of_ne _ h2.symm, RegFile.get_set_of_ne _ h1.symm,
      RegFile.get_set_of_ne _ h0.symm]
  refine evalAutoBlock_sound halAux (by rw [hszS]; exact hfitS) (by decide)
    (by rw [hbufU.stkLen]; decide) halRo hfitRo hdmU hS0Eval fun dmS0 hdmS0 => ?_
  have hW0 : stkU[60]'(by rw [hpU.stkLen]; omega) = w0 := hW 0 (by decide)
  have hW1 : stkU[61]'(by rw [hpU.stkLen]; omega) = w1 := hW 1 (by decide)
  have hW2 : stkU[62]'(by rw [hpU.stkLen]; omega) = w2 := hW 2 (by decide)
  refine sampScan12_ct (inIdx := 60) halAux hfitS halRo hfitRo (by decide) (by decide) hpU
    (by dsimp only [rfS0, r6, r5, r4, r3, r2, r1]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)])
    ((hrfS0_keep .s1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1U)
    (by dsimp only [rfS0, r6, r5, r4, r3, r2, r1]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)])
    (by dsimp only [rfS0, r6, r5, r4, r3, r2, r1]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)])
    (RegFile.get_set_same _ (by decide) _) hdmS0
    fun rfS1 stkS1 dmS1 ΔS1 hokS1 hpS1 ha0S1 hs1S1 ha2S1 ha4S1 hx27S1 hfrS1 hprS1 hdmS1 => ?_
  rw [hW0, hW1, hW2] at hpS1 hs1S1 ha2S1
  have hExitTgt : auxBase + 0xb0#32 + (184 : Int64).toBitVec.setWidth 32 = auxBase + 0x168#32 := by
    rw [BitVec.add_assoc]; rfl
  have hfBeq : fetchAtOff sampNttImg 0xb0 = some (4, ⟨.BEQ .s1 .x0 (.int64 184)⟩) :=
    fetchAtOff_sampNtt_at 50 (by decide)
  have hfBne : fetchAtOff sampNttImg 0xb4 = some (4, ⟨.BNE .a0 .a1 (.int64 (-132))⟩) :=
    fetchAtOff_sampNtt_at 51 (by decide)
  refine stepReloc_beq halAux (by rw [hszS]; exact hfitS) (by rw [hszS]; decide) hfBeq
    (fun _ => by rw [hExitTgt]; exact even_add_const auxBase 0x168 halAux (by omega) (by decide)) ?_
  dsimp only
  by_cases hdone1 : acc1.length = mlkemN
  · have hs1Z : (rfS1.get .s1 == rfS1.get .x0) = true := by
      rw [hs1S1, RegFile.get_x0, hdone1, Nat.sub_self]; rfl
    rw [hs1Z, hExitTgt]; simp only [↓reduceIte]
    have hpolyEq : acc1.reverse = poly := by
      have hacc1 : sampleNTTScan (word32LEBytes w3 ++ word32LEBytes w4 ++ word32LEBytes w5 ++
          (((List.range remC').map fun j =>
            wordsLEBytes (unpackLaneWords stP (3 * (c + 1 + j)) 3)).flatten ++ tailBytes)) acc1 =
          some poly := by rw [sampleNTTScan_of_12bytes]; exact hscStep
      exact sampleNTTScan_full_eq hdone1 hacc1
    refine .done _ ⟨rfS1, stkS1, dmS1, ΔS0 ++ ΔS1 ++ [.fetch (auxBase + 0xb0#32) 4, .branch true],
      auxCoreLeakOk_append (auxCoreLeakOk_append hokS0 hokS1)
        (hokF 0xb0 4 _ (by decide) (by decide) (by decide)
          (auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase))),
      by simp only [List.append_assoc], Or.inl ⟨rfl, hpS1.stkLen, ?_, ?_, ?_, ?_, ?_, hdmS1, rfl⟩⟩
    · rw [hfrS1 .sp (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
      exact (hrfS0_keep .sp (by decide) (by decide) (by decide) (by decide) (by decide)).trans hspU
    · exact (hprS1 0 (by omega) (Or.inl (by omega))).trans h0U
    · exact (hprS1 4 (by omega) (Or.inl (by omega))).trans h4U
    · exact (hprS1 7 (by omega) (Or.inl (by omega))).trans h7U
    · intro k hk; rw [← hpolyEq]; exact hasSampledPrefix_done_packPolyU16 hpS1 hdone1 k hk
  · have hle1 : acc1.length ≤ mlkemN := hpS1.accLe
    have hlt1 : acc1.length < mlkemN := by unfold mlkemN at hle1 hdone1 ⊢; omega
    have hs1NZ : (rfS1.get .s1 == rfS1.get .x0) = false := by
      rw [hs1S1, RegFile.get_x0]; simp only [beq_eq_false_iff_ne]
      intro h
      change BitVec.ofNat 32 (mlkemN - acc1.length) = 0#32 at h
      have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at hn; unfold mlkemN at hlt1 hn; omega
    rw [hs1NZ]; simp only [Bool.false_eq_true, ↓reduceIte,
      show auxBase + 0xb0#32 + 4#32 = auxBase + 0xb4#32 by rw [BitVec.add_assoc]; rfl]
    have hBackScan : auxBase + 0xb4#32 + (-132 : Int64).toBitVec.setWidth 32 =
        auxBase + 0x30#32 := by rw [BitVec.add_assoc]; rfl
    refine stepReloc_bne halAux (by rw [hszS]; exact hfitS) (by rw [hszS]; decide) hfBne
      (fun _ => by rw [hBackScan]; exact even_add_const auxBase 0x30 halAux (by omega) (by decide))
      ?_
    dsimp only
    have ha1S1 : rfS1.get .a1 = kStkBase + 264#32 := by
      rw [hfrS1 .a1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
      dsimp only [rfS0, r6, r5, r4, r3, r2, r1]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
    have hneA : (rfS1.get .a0 != rfS1.get .a1) = true := by rw [ha0S1, ha1S1]; decide
    rw [hneA, hBackScan]; simp only [↓reduceIte]
    have hW3 : stkS1[63]'(by rw [hpS1.stkLen]; omega) = w3 :=
      (hprS1 63 (by omega) (Or.inl (by omega))).trans (hW 3 (by decide))
    have hW4 : stkS1[64]'(by rw [hpS1.stkLen]; omega) = w4 :=
      (hprS1 64 (by omega) (Or.inl (by omega))).trans (hW 4 (by decide))
    have hW5 : stkS1[65]'(by rw [hpS1.stkLen]; omega) = w5 :=
      (hprS1 65 (by omega) (Or.inl (by omega))).trans (hW 5 (by decide))
    refine sampScan12_ct (inIdx := 63) halAux hfitS halRo hfitRo (by decide) (by decide)
      hpS1 ha0S1 hs1S1 ha2S1 ha4S1 hx27S1 hdmS1
      fun rfS2 stkS2 dmS2 ΔS2 hokS2 hpS2 ha0S2 hs1S2 ha2S2 _ _ hfrS2 hprS2 hdmS2 => ?_
    rw [hW3, hW4, hW5] at hpS2 hs1S2 ha2S2
    have hspS2 : rfS2.get .sp = kStkBase := by
      rw [hfrS2 .sp (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide),
        hfrS1 .sp (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
      exact (hrfS0_keep .sp (by decide) (by decide) (by decide) (by decide) (by decide)).trans hspU
    have hokMid : AuxCoreLeakOk auxBase
        (ΔS0 ++ ΔS1 ++ [.fetch (auxBase + 0xb0#32) 4, .branch false] ++
         [.fetch (auxBase + 0xb4#32) 4, .branch true] ++ ΔS2) :=
      auxCoreLeakOk_append (auxCoreLeakOk_append (auxCoreLeakOk_append (auxCoreLeakOk_append
        hokS0 hokS1)
        (hokF 0xb0 4 _ (by decide) (by decide) (by decide)
          (auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase))))
        (hokF 0xb4 4 _ (by decide) (by decide) (by decide)
          (auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)))) hokS2
    refine stepReloc_beq halAux (by rw [hszS]; exact hfitS) (by rw [hszS]; decide) hfBeq
      (fun _ => by rw [hExitTgt]; exact even_add_const auxBase 0x168 halAux (by omega) (by decide))
      ?_
    dsimp only
    by_cases hdone2 : acc2.length = mlkemN
    · have hs1Z : (rfS2.get .s1 == rfS2.get .x0) = true := by
        rw [hs1S2, RegFile.get_x0, hdone2, Nat.sub_self]; rfl
      rw [hs1Z, hExitTgt]; simp only [↓reduceIte]
      have hpolyEq : acc2.reverse = poly := sampleNTTScan_full_eq hdone2 hscStep
      refine .done _ ⟨rfS2, stkS2, dmS2,
        (ΔS0 ++ ΔS1 ++ [.fetch (auxBase + 0xb0#32) 4, .branch false] ++
         [.fetch (auxBase + 0xb4#32) 4, .branch true] ++ ΔS2) ++
        [.fetch (auxBase + 0xb0#32) 4, .branch true],
        auxCoreLeakOk_append hokMid
          (hokF 0xb0 4 _ (by decide) (by decide) (by decide)
            (auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase))),
        by simp only [List.append_assoc], Or.inl ⟨rfl, hpS2.stkLen, hspS2, ?_, ?_, ?_, ?_, hdmS2,
          rfl⟩⟩
      · exact (hprS2 0 (by omega) (Or.inl (by omega))).trans <|
          (hprS1 0 (by omega) (Or.inl (by omega))).trans h0U
      · exact (hprS2 4 (by omega) (Or.inl (by omega))).trans <|
          (hprS1 4 (by omega) (Or.inl (by omega))).trans h4U
      · exact (hprS2 7 (by omega) (Or.inl (by omega))).trans <|
          (hprS1 7 (by omega) (Or.inl (by omega))).trans h7U
      · intro k hk; rw [← hpolyEq]; exact hasSampledPrefix_done_packPolyU16 hpS2 hdone2 k hk
    · have hle2 : acc2.length ≤ mlkemN := hpS2.accLe
      have hlt2 : acc2.length < mlkemN := by unfold mlkemN at hle2 hdone2 ⊢; omega
      have hs1NZ : (rfS2.get .s1 == rfS2.get .x0) = false := by
        rw [hs1S2, RegFile.get_x0]; simp only [beq_eq_false_iff_ne]
        intro h
        change BitVec.ofNat 32 (mlkemN - acc2.length) = 0#32 at h
        have hn := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at hn; unfold mlkemN at hlt2 hn; omega
      rw [hs1NZ]; simp only [Bool.false_eq_true, ↓reduceIte,
        show auxBase + 0xb0#32 + 4#32 = auxBase + 0xb4#32 by rw [BitVec.add_assoc]; rfl]
      have ha1S2 : rfS2.get .a1 = kStkBase + 264#32 := by
        rw [hfrS2 .a1 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)]; exact ha1S1
      refine stepReloc_bne halAux (by rw [hszS]; exact hfitS) (by rw [hszS]; decide) hfBne
        (fun _ => by
          rw [hBackScan]; exact even_add_const auxBase 0x30 halAux (by omega) (by decide))
        ?_
      dsimp only
      have heqA : (rfS2.get .a0 != rfS2.get .a1) = false := by rw [ha0S2, ha1S2]; decide
      rw [heqA]; simp only [Bool.false_eq_true, ↓reduceIte,
        show auxBase + 0xb4#32 + 4#32 = auxBase + BitVec.ofNat 32 0xb8 by
          rw [BitVec.add_assoc]; rfl]
      have hbufS2 : HasBiBuf stkS2 8 (encodeCompState stP) :=
        ⟨hpS2.stkLen, by decide,
         fun i => (hprS2 (8 + i.val) (by omega) (Or.inl (by omega))).trans <|
           (hprS1 (8 + i.val) (by omega) (Or.inl (by omega))).trans (hbufU.evenOk i),
         fun i => (hprS2 (33 + i.val) (by omega) (Or.inl (by omega))).trans <|
           (hprS1 (33 + i.val) (by omega) (Or.inl (by omega))).trans (hbufU.oddOk i)⟩
      have htpS2 : rfS2.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + 3 * c + 3)) := by
        rw [hfrS2 .tp (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide),
          hfrS1 .tp (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)]
        exact (hrfS0_keep .tp (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          htpU
      have hgpS2 : rfS2.get .gp = 0x00121106#32 >>> (3 * c + 3) := by
        rw [hfrS2 .gp (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide),
          hfrS1 .gp (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)]
        exact (hrfS0_keep .gp (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          hgpU
      have h0S2 := (hprS2 0 (by omega) (Or.inl (by omega))).trans <|
        (hprS1 0 (by omega) (Or.inl (by omega))).trans h0U
      have h4S2 := (hprS2 4 (by omega) (Or.inl (by omega))).trans <|
        (hprS1 4 (by omega) (Or.inl (by omega))).trans h4U
      have h7S2 := (hprS2 7 (by omega) (Or.inl (by omega))).trans <|
        (hprS1 7 (by omega) (Or.inl (by omega))).trans h7U
      refine eventually_bind
        (sampNtt_scan24_tail_ct halAux hfitAux halRo hfitRo hleC hstkLen0
          hbufS2 hpS2 hspS2 hs1S2 ha2S2 htpS2 hgpS2 h0S2 h4S2 h7S2 hdmS2) ?_
      rintro stS ⟨rfS, stkS, dmS, ΔT, hokT, htrT, hpcS, hbufS, hpS, hspS, hs1S, htpS, hgpS,
        h0S, h3S, h4S, h7S, hdmS, hdS⟩
      have hokAll : AuxCoreLeakOk auxBase
          ((ΔS0 ++ ΔS1 ++ [.fetch (auxBase + 0xb0#32) 4, .branch false] ++
           [.fetch (auxBase + 0xb4#32) 4, .branch true] ++ ΔS2) ++
           [.fetch (auxBase + 0xb0#32) 4, .branch false] ++
           [.fetch (auxBase + 0xb4#32) 4, .branch false] ++ ΔT) :=
        auxCoreLeakOk_append (auxCoreLeakOk_append (auxCoreLeakOk_append hokMid
          (hokF 0xb0 4 _ (by decide) (by decide) (by decide)
            (auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase))))
          (hokF 0xb4 4 _ (by decide) (by decide) (by decide)
            (auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)))) hokT
      exact .done _ ⟨rfS, stkS, dmS, _, hokAll, by rw [htrT]; simp only [List.append_assoc],
        Or.inr ⟨hpcS, hlt2, hbufS, hpS, hspS, hs1S, htpS, hgpS, h0S, h3S, h4S, h7S, hdmS, hdS⟩⟩

/-- **Relocatable Full `SampleNTT` Theorem (`sampNtt_ct`, `.Lsamp_ntt_start` → `.Lfinish_flush`):**
starting at `auxBase + 0x000#32` with `HasBiBuf stk 8 (encodeCompState st0)`, whenever
`sampleNTTScan (keccakSqueezeAux 168 maxBlocks (keccakF1600 st0)) [] = some poly`, execution
reaches `auxBase + 0x168#32` (`.Lfinish_flush`) with `stk'[4] = 128#32`, `stk'[115 + k] =
(packPolyU16 poly)[k]` for all `k < 128`, `stk'[0]` & `stk'[7]` preserved, and
`AuxCoreLeakOk auxBase Δ`! -/
theorem sampNtt_ct {img : ByteArray} {auxBase : BitVec 32} {st0 : KeccakState}
    {maxBlocks : Nat} {poly : Poly} {rf : RegFile 32} {stk : List (BitVec 32)}
    {dm : Mem 32} {csrs : CsrFile 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (haux : SubImageAt img sharedAuxImg 0#32 auxBase)
    (hcore : SubImageAt img sharedCoreImg 0#32 (auxBase + 0x1e8#32))
    (halAux : auxBase.toNat % 4 = 0)
    (hfitAux : auxBase.toNat + 0x1e8 + 1768 + 212 ≤ 0x1000)
    (hsp : rf.get .sp = kStkBase)
    (hbuf : HasBiBuf stk 8 (encodeCompState st0))
    (hsamp : sampleNTTScan (keccakSqueezeAux 168 maxBlocks (keccakF1600 st0)) [] = some poly)
    (hmem : dm =⋆ Eq (words32Mem kStkBase stk) ⋆
      Eq (words32Mem (auxBase + 0x1e8#32 + 0x6e8#32) sharedRodataWords) ⋆ R)
    (hcont : ∀ rf' stk' dm' Δ,
      AuxCoreLeakOk auxBase Δ →
      (hlen' : stk'.length = 244) →
      rf'.get .sp = kStkBase →
      stk'[0]'(by rw [hlen']; omega) = stk[0]'(by rw [hbuf.stkLen]; omega) →
      stk'[4]'(by rw [hlen']; omega) = 128#32 →
      stk'[7]'(by rw [hlen']; omega) = stk[7]'(by rw [hbuf.stkLen]; omega) →
      (∀ k (hk : k < 128), stk'[115 + k]'(by rw [hlen']; omega) =
        (packPolyU16 poly)[k]'(by rw [packPolyU16_length]; exact hk)) →
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
        Eq (words32Mem (auxBase + 0x1e8#32 + 0x6e8#32) sharedRodataWords) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (auxBase + 0x168#32)⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 auxBase⟩, tr⟩ := by
  let coreBase := auxBase + 0x1e8#32
  let roBase := coreBase + 0x6e8#32
  have hfitRo : roBase.toNat + 4 * sharedRodataWords.length ≤ 0x1000 := by
    rw [sharedRodataWords_len]; dsimp only [roBase, coreBase]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have halRo : roBase.toNat % 4 = 0 := by
    dsimp only [roBase, coreBase]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsubS := subImageAt_sampNtt haux (by omega)
  have hszS := sampNttImg_size
  have hokF : ∀ off sz (tl : LeakTrace 32), off < 360 → off % 2 = 0 →
      (off % 4 = 2 →
        ((sharedAuxWords.getD (off / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 ≠ 3#2) →
      AuxCoreLeakOk auxBase tl →
      AuxCoreLeakOk auxBase (.fetch (auxBase + BitVec.ofNat 32 off) sz :: tl) :=
    fun _ _ _ h1 h2 h3 h4 => auxCoreLeakOk_cons_auxFetch h1 h2 h3 h4
  have hfP0 : fetchAtOff sampNttImg 0x00 = some (2, ⟨.ADDI .a0 .sp (.int64 460)⟩) :=
    fetchAtOff_sampNtt_at 0 (by decide)
  have hfP1 : fetchAtOff sampNttImg 0x02 = some (2, ⟨.SW .a0 ⟨.sp, .int64 12⟩⟩) :=
    fetchAtOff_sampNtt_at 1 (by decide)
  have hfP2 : fetchAtOff sampNttImg 0x04 = some (4, ⟨.ADDI .s1 .x0 (.int64 256)⟩) :=
    fetchAtOff_sampNtt_at 2 (by decide)
  have hfP3 : fetchAtOff sampNttImg 0x08 = some (4, ⟨.ADDI .a0 .x0 (.int64 128)⟩) :=
    fetchAtOff_sampNtt_at 3 (by decide)
  have hfP4 : fetchAtOff sampNttImg 0x0c = some (4, ⟨.SW .a0 ⟨.sp, .int64 16⟩⟩) :=
    fetchAtOff_sampNtt_at 4 (by decide)
  let stkP := (stk.set 3 (kStkBase + 460#32)).set 4 128#32
  let rp1 := rf.set .a0 (kStkBase + 460#32)
  let rp2 := rp1.set .s1 256#32
  let rfP := rp2.set .a0 128#32
  let ΔP : LeakTrace 32 :=
    [.fetch (auxBase + 0#32) 2, .fetch (auxBase + 2#32) 2, .store (kStkBase + 12#32) .W32,
     .fetch (auxBase + 4#32) 4, .fetch (auxBase + 8#32) 4,
     .fetch (auxBase + 12#32) 4, .store (kStkBase + 16#32) .W32]
  have hProRun : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sampNttImg auxBase)
      (fun stP => ∃ dmP, stP = ⟨⟨{ regs := rfP, dmem := dmP, csrs := csrs },
        pcOf32 (auxBase + 0x10#32)⟩, tr ++ ΔP⟩ ∧
        (dmP =⋆ Eq (words32Mem kStkBase stkP) ⋆ Eq (words32Mem roBase sharedRodataWords) ⋆ R))
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (auxBase + BitVec.ofNat 32 0)⟩, tr⟩ := by
    let hHintP : Nat → Operation → FlatHint := fun k _ =>
      match k with | 1 => .stk 3 | 4 => .stk 4 | _ => .none
    have hEvalP : evalAutoBlock sampNttImg auxBase kStkBase roBase hHintP 5 0 0
        rf stk sharedRodataWords = some (16, rfP, stkP, ΔP) := by
      have hlen := hbuf.stkLen
      have h460 : (460 : Int64).toBitVec.setWidth 32 = 460#32 := by decide
      have h12 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
      have h256 : (256 : Int64).toBitVec.setWidth 32 = 256#32 := by decide
      have h128 : (128 : Int64).toBitVec.setWidth 32 = 128#32 := by decide
      have h16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
      have hrp1sp : rp1.get .sp = kStkBase := (RegFile.get_set_of_ne rf (by decide) _).trans hsp
      have hrp1a0 : rp1.get .a0 = kStkBase + 460#32 := RegFile.get_set_same rf (by decide) _
      have hrpPsp : rfP.get .sp = kStkBase := by
        dsimp only [rfP, rp2]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact hrp1sp
      have hrpPa0 : rfP.get .a0 = 128#32 := RegFile.get_set_same rp2 (by decide) _
      have hsp12 : (kStkBase + 12#32 == kStkBase + BitVec.ofNat 32 (4 * 3)) = true := by decide
      have hsp16 : (kStkBase + 16#32 == kStkBase + BitVec.ofNat 32 (4 * 4)) = true := by decide
      simp only [evalAutoBlock, hszS, show (0 : Nat) < 220 by decide,
        show (0 + 2 : Nat) < 220 by decide, show (0 + 2 + 2 : Nat) < 220 by decide,
        show (0 + 2 + 2 + 4 : Nat) < 220 by decide, show (0 + 2 + 2 + 4 + 4 : Nat) < 220 by decide,
        show (3 : Nat) < 244 by decide, show (4 : Nat) < 244 by decide,
        ↓reduceIte, hfP0, hfP1, hfP2, hfP3, hfP4, stepFlatOp, hHintP, MemExpr.eval,
        ConstExpr.interp!, h460, h12, h256, h128, h16, RegFile.get_x0, BitVec.zero_add,
        hsp, hsp12, hsp16, show rf.set .a0 (kStkBase + 460#32) = rp1 from rfl, hrp1sp, hrp1a0,
        show rp1.set .s1 256#32 = rp2 from rfl, show rp2.set .a0 128#32 = rfP from rfl,
        hrpPsp, hrpPa0, List.length_set, hlen, List.cons_append, List.nil_append, stkP, ΔP]
    refine evalAutoBlock_sound halAux (by rw [hszS]; omega) (by decide)
      (by rw [hbuf.stkLen]; decide) halRo hfitRo hmem hEvalP fun dmP hdmP => .done _ ⟨dmP, rfl,
        hdmP⟩
  have hokP : AuxCoreLeakOk auxBase ΔP :=
    hokF 0 2 _ (by decide) (by decide) (by decide) <|
    hokF 2 2 _ (by decide) (by decide) (by decide) <|
    auxCoreLeakOk_cons_stkStore (by decide) (by decide) <|
    hokF 4 4 _ (by decide) (by decide) (by decide) <|
    hokF 8 4 _ (by decide) (by decide) (by decide) <|
    hokF 12 4 _ (by decide) (by decide) (by decide) <|
    auxCoreLeakOk_cons_stkStore (by decide) (by decide) (auxCoreLeakOk_nil auxBase)
  rw [show auxBase = auxBase + BitVec.ofNat 32 0 by simp]
  refine eventually_bind (eventually_byteStepCT_subimage hsubS hProRun) ?_
  rintro _ ⟨dmP, rfl, hdmP⟩
  have hBlkLoop : ∀ (remBlk : Nat) (stCur : KeccakState) (accCur : List Nat)
      (rfCur : RegFile 32) (stkCur : List (BitVec 32)) (dmCur : Mem 32) (ΔCur : LeakTrace 32),
      AuxCoreLeakOk auxBase ΔCur →
      accCur.length < mlkemN →
      sampleNTTScan (keccakSqueezeAux 168 remBlk (keccakF1600 stCur)) accCur = some poly →
      HasBiBuf stkCur 8 (encodeCompState stCur) →
      (hpC : HasSampledPrefix stkCur accCur) →
      rfCur.get .sp = kStkBase →
      rfCur.get .s1 = BitVec.ofNat 32 (mlkemN - accCur.length) →
      stkCur[0]'(by rw [hpC.stkLen]; omega) = stk[0]'(by rw [hbuf.stkLen]; omega) →
      stkCur[3]'(by rw [hpC.stkLen]; omega) =
        kStkBase + BitVec.ofNat 32 (2 * (230 + accCur.length)) →
      stkCur[4]'(by rw [hpC.stkLen]; omega) = 128#32 →
      stkCur[7]'(by rw [hpC.stkLen]; omega) = stk[7]'(by rw [hbuf.stkLen]; omega) →
      (dmCur =⋆ Eq (words32Mem kStkBase stkCur) ⋆ Eq (words32Mem roBase sharedRodataWords) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32) post
        ⟨⟨{ regs := rfCur, dmem := dmCur, csrs := csrs }, pcOf32 (auxBase + 0x10#32)⟩,
          tr ++ ΔCur⟩ := by
    intro remBlk
    induction remBlk with
    | zero =>
      intro stCur accCur _ _ _ _ _ hlt hsc
      simp only [keccakSqueezeAux, sampleNTTScan] at hsc
      have : ¬ (accCur.length ≥ mlkemN) := by omega
      simp [this] at hsc
    | succ remBlk' ihBlk =>
      intro stCur accCur rfCur stkCur dmCur ΔCur hokCur hlt hsc hbufC hpC hspC hs1C
        h0C h3C h4C h7C hdmC
      have hfJ0 : fetchAtOff sampNttImg 0x10 = some (4, ⟨.JAL .ra (.int64 272)⟩) :=
        fetchAtOff_sampNtt_at 5 (by decide)
      have hStepJ : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sampNttImg auxBase)
          (· = ⟨⟨{ regs := rfCur.set .ra (auxBase + 0x14#32), dmem := dmCur, csrs := csrs },
            pcOf32 (auxBase + 0x120#32)⟩,
            tr ++ (ΔCur ++ [.fetch (auxBase + 0x10#32) 4, .jump])⟩)
          ⟨⟨{ regs := rfCur, dmem := dmCur, csrs := csrs }, pcOf32 (auxBase + 0x10#32)⟩,
            tr ++ ΔCur⟩ := by
        have htgt : auxBase + 0x10#32 + (272 : Int64).toBitVec.setWidth 32 =
            auxBase + 0x120#32 := by rw [BitVec.add_assoc]; rfl
        refine stepReloc_jal halAux (by rw [hszS]; omega) (by rw [hszS]; decide) hfJ0
          (by rw [htgt]; exact even_add_const auxBase 0x120 halAux (by omega) (by decide)) ?_
        rw [htgt, show auxBase + 0x10#32 + 4#32 = auxBase + 0x14#32 by rw [BitVec.add_assoc]; rfl,
          List.append_assoc]
        exact .done _ rfl
      refine eventually_bind (eventually_byteStepCT_subimage hsubS hStepJ) fun _ heq => ?_
      rw [heq]
      let stP := keccakF1600 stCur
      have hretP : ((rfCur.set .ra (auxBase + 0x14#32)).get .ra &&& ~~~1#32) =
          auxBase + 0x14#32 := by
        rw [RegFile.get_set_same _ (by decide)]
        exact even_and_not1 _ (even_add_const auxBase 0x14 halAux (by omega) (by decide))
      refine permInit_ct haux hcore halAux hfitAux
        (by rw [RegFile.get_set_of_ne _ (by decide)]; exact hspC)
        (by rw [hretP]; exact even_add_const auxBase 0x14 halAux (by omega) (by decide))
        hbufC hdmC fun rf1 stk1 dm1 hbuf1 _ hsp1 _ hs1_1 htp1 hgp1 hpres1 hdm1 => ?_
      rw [hretP, List.append_assoc, List.append_assoc]
      have hok1 : AuxCoreLeakOk auxBase
          (ΔCur ++ [.fetch (auxBase + 0x10#32) 4, .jump] ++
           (permInitLeakTrace auxBase ++ [.jalr (auxBase + 0x14#32)])) :=
        auxCoreLeakOk_append (auxCoreLeakOk_append hokCur
          (hokF 0x10 4 _ (by decide) (by decide) (by decide)
            (auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase))))
          (auxCoreLeakOk_append (auxCoreLeakOk_permInit auxBase)
            (auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)))
      have hs1_1' : rf1.get .s1 = BitVec.ofNat 32 (mlkemN - accCur.length) :=
        hs1_1.trans ((RegFile.get_set_of_ne rfCur (by decide) _).trans hs1C)
      have hp1 : HasSampledPrefix stk1 accCur :=
        ⟨hbuf1.stkLen, hpC.accLe, fun i hi => by
          rw [← hpC.halfOk i hi]; unfold getHalfInStk
          have hslot : 115 ≤ (230 + i) / 2 ∧ (230 + i) / 2 < 244 := by
            have := hpC.accLe; unfold mlkemN at *; omega
          have heqW := hpres1 ((230 + i) / 2) hslot.2 (Or.inr hslot.1)
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hbuf1.stkLen]; exact hslot.2),
            List.getElem?_eq_getElem (by rw [hbufC.stkLen]; exact hslot.2), heqW]⟩
      let tailBytes := keccakSqueezeAux 168 remBlk' (keccakF1600 stP)
      have hscChunks : sampleNTTScan
          (((List.range 7).map fun c => wordsLEBytes (unpackLaneWords stP (3 * c) 3)).flatten ++
            tailBytes) accCur = some poly := by
        unfold keccakSqueezeAux at hsc; dsimp only at hsc
        rw [squeezeBlock168_eq_chunks stP] at hsc; exact hsc
      have hChunkLoop : ∀ (remC : Nat), 1 ≤ remC → remC ≤ 7 →
          ∀ (accK : List Nat) (rfK : RegFile 32) (stkK : List (BitVec 32)) (dmK : Mem 32)
            (ΔK : LeakTrace 32),
            let c := 7 - remC
            AuxCoreLeakOk auxBase ΔK →
            accK.length < mlkemN →
            sampleNTTScan
              (((List.range remC).map fun j =>
                wordsLEBytes (unpackLaneWords stP (3 * (c + j)) 3)).flatten ++ tailBytes) accK =
              some poly →
            HasBiBuf stkK 8 (encodeCompState stP) →
            (hpK : HasSampledPrefix stkK accK) →
            rfK.get .sp = kStkBase →
            rfK.get .s1 = BitVec.ofNat 32 (mlkemN - accK.length) →
            rfK.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + 3 * c)) →
            rfK.get .gp = 0x00121106#32 >>> (3 * c) →
            stkK[0]'(by rw [hpK.stkLen]; omega) = stk[0]'(by rw [hbuf.stkLen]; omega) →
            stkK[3]'(by rw [hpK.stkLen]; omega) =
              kStkBase + BitVec.ofNat 32 (2 * (230 + accK.length)) →
            stkK[4]'(by rw [hpK.stkLen]; omega) = 128#32 →
            stkK[7]'(by rw [hpK.stkLen]; omega) = stk[7]'(by rw [hbuf.stkLen]; omega) →
            (dmK =⋆ Eq (words32Mem kStkBase stkK) ⋆ Eq (words32Mem roBase sharedRodataWords) ⋆ R) →
            Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32) post
              ⟨⟨{ regs := rfK, dmem := dmK, csrs := csrs }, pcOf32 (auxBase + 0x14#32)⟩,
                tr ++ ΔK⟩ := by
        intro remC
        induction remC with
        | zero => intro h; omega
        | succ remC' ihC =>
          intro _ hleC accK rfK stkK dmK ΔK c hokK hltK hscK hbufK hpK hspK hs1K htpK hgpK
            h0K h3K h4K h7K hdmK
          let rfU0 := ((rfK.set .t1 (kStkBase + 240#32)).set .t2
            (kStkBase + BitVec.ofNat 32 (4 * (8 + 3 * c + 3)))).set .ra (auxBase + 0x20#32)
          have hStepU0 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sampNttImg auxBase)
              (· = ⟨⟨{ regs := rfU0, dmem := dmK, csrs := csrs }, pcOf32 (auxBase + 0x134#32)⟩,
                tr ++ (ΔK ++ [.fetch (auxBase + 0x14#32) 4, .fetch (auxBase + 0x18#32) 4,
                  .fetch (auxBase + 0x1c#32) 4, .jump])⟩)
              ⟨⟨{ regs := rfK, dmem := dmK, csrs := csrs }, pcOf32 (auxBase + 0x14#32)⟩,
                tr ++ ΔK⟩ := by
            have hfU0 : fetchAtOff sampNttImg 0x14 = some (4, ⟨.ADDI .t1 .sp (.int64 240)⟩) :=
              fetchAtOff_sampNtt_at 6 (by decide)
            have hfU1 : fetchAtOff sampNttImg 0x18 = some (4, ⟨.ADDI .t2 .tp (.int64 12)⟩) :=
              fetchAtOff_sampNtt_at 7 (by decide)
            have hfU2 : fetchAtOff sampNttImg 0x1c = some (4, ⟨.JAL .ra (.int64 280)⟩) :=
              fetchAtOff_sampNtt_at 8 (by decide)
            let rfU0a := (rfK.set .t1 (kStkBase + 240#32)).set .t2
              (kStkBase + BitVec.ofNat 32 (4 * (8 + 3 * c + 3)))
            have hEvalU0 : evalAluBlock sampNttImg auxBase 2 0x14 rfK =
                some (0x1c, rfU0a, [.fetch (auxBase + 0x14#32) 4, .fetch (auxBase + 0x18#32) 4]) :=
                  by
              have hi240 : (240 : Int64).toBitVec.setWidth 32 = 240#32 := by decide
              have hi12 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
              have ht2v : (rfK.set .t1 (kStkBase + 240#32)).get .tp + 12#32 =
                  kStkBase + BitVec.ofNat 32 (4 * (8 + 3 * c + 3)) := by
                rw [RegFile.get_set_of_ne _ (by decide), htpK, BitVec.add_assoc, ← BitVec.ofNat_add]
                congr 2
              simp only [evalAluBlock, hszS, show (0x14 : Nat) < 220 by decide,
                show (0x14 + 4 : Nat) < 220 by decide, ↓reduceIte, hfU0, hfU1, stepFlatOp,
                ConstExpr.interp!, hi240, hi12, hspK, ht2v, List.cons_append, List.nil_append,
                rfU0a]
            refine evalAluBlock_sound halAux (by rw [hszS]; omega) hEvalU0 ?_
            have htgt : auxBase + 0x1c#32 + (280 : Int64).toBitVec.setWidth 32 =
                auxBase + 0x134#32 := by
              rw [BitVec.add_assoc, show (0x1c#32 : BitVec 32) +
                (280 : Int64).toBitVec.setWidth 32 = 0x134#32 by decide]
            refine stepReloc_jal halAux (by rw [hszS]; omega) (by rw [hszS]; decide) hfU2
              (by rw [htgt]; exact even_add_const auxBase 0x134 halAux (by omega) (by decide)) ?_
            rw [htgt, show auxBase + 0x1c#32 + 4#32 = auxBase + 0x20#32 by
                rw [BitVec.add_assoc]; rfl]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
            exact .done _ rfl
          refine eventually_bind (eventually_byteStepCT_subimage hsubS hStepU0) fun _ heq => ?_
          rw [heq]
          have hretU : (rfU0.get .ra &&& ~~~1#32) = auxBase + 0x20#32 := by
            dsimp only [rfU0]; rw [RegFile.get_set_same _ (by decide)]
            exact even_and_not1 _ (even_add_const auxBase 0x20 halAux (by omega) (by decide))
          refine unpackLanes_ct (lane0 := 3 * c) (outIdx := 60) (count := 3)
            haux hcore halAux hfitAux (by decide) (by omega) (by decide) (by decide)
            (by dsimp only [rfU0]; rw [RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_of_ne _ (by decide),
                  RegFile.get_set_of_ne _ (by decide)]; exact hspK)
            (by dsimp only [rfU0]; rw [RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_of_ne _ (by decide),
                  RegFile.get_set_of_ne _ (by decide)]; exact htpK)
            (by dsimp only [rfU0]; rw [RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
            (by dsimp only [rfU0]; rw [RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_same _ (by decide)])
            (by dsimp only [rfU0]; rw [RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_of_ne _ (by decide),
                  RegFile.get_set_of_ne _ (by decide)]; exact hgpK)
            (by rw [hretU]; exact even_add_const auxBase 0x20 halAux (by omega) (by decide))
            hbufK hdmK fun rfU stkU dmU hstkU hbufU _ hspU hs1U htpU _ hgpU _ hdmU => ?_
          rw [hretU]
          have hs1U' : rfU.get .s1 = BitVec.ofNat 32 (mlkemN - accK.length) := by
            rw [hs1U]; dsimp only [rfU0]
            rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_of_ne _ (by decide)]; exact hs1K
          have hstkU_out : ∀ i (hi : i < 244), (i ≠ 6 ∧ (i < 60 ∨ 66 ≤ i)) →
              stkU[i]'(by rw [hbufU.stkLen]; exact hi) = stkK[i]'(by rw [hpK.stkLen]; exact hi) :=
                by
            intro i hi ⟨hne6, hout⟩; subst hstkU
            rw [writeStkWords_getElem_outside _ 60 _ i (by
              rw [List.length_set, hpK.stkLen]; exact hi)
              (by rw [unpackLaneWords_length]; omega), List.getElem_set_ne hne6.symm]
          have hpU : HasSampledPrefix stkU accK :=
            ⟨hbufU.stkLen, hpK.accLe, fun i hi => by
              rw [← hpK.halfOk i hi]; unfold getHalfInStk
              have hslot : 115 ≤ (230 + i) / 2 ∧ (230 + i) / 2 < 244 := by
                have := hpK.accLe; unfold mlkemN at *; omega
              have hw := hstkU_out ((230 + i) / 2) hslot.2 ⟨by omega, Or.inr (by omega)⟩
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [hbufU.stkLen]; exact hslot.2),
                List.getElem?_eq_getElem (by rw [hpK.stkLen]; exact hslot.2), hw]⟩
          have hW : ∀ j (hj : j < 6), stkU[60 + j]'(by rw [hbufU.stkLen]; omega) =
              (unpackLaneWords stP (3 * c) 3)[j]'(by rw [unpackLaneWords_length]; exact hj) := by
            intro j hj; subst hstkU
            exact writeStkWords_getElem_inside _ 60 _ j (by rw [unpackLaneWords_length]; exact hj)
              (by rw [List.length_set, hpK.stkLen, unpackLaneWords_length]; omega)
          let w0 := u64Lo (stP.getD (3 * c) 0); let w1 := u64Hi (stP.getD (3 * c) 0)
          let w2 := u64Lo (stP.getD (3 * c + 1) 0); let w3 := u64Hi (stP.getD (3 * c + 1) 0)
          let w4 := u64Lo (stP.getD (3 * c + 2) 0); let w5 := u64Hi (stP.getD (3 * c + 2) 0)
          let acc2 := scanCands (scanCands accK (cand12Words w0 w1 w2)) (cand12Words w3 w4 w5)
          have hscStep : sampleNTTScan
              (((List.range remC').map fun j =>
                wordsLEBytes (unpackLaneWords stP (3 * (c + 1 + j)) 3)).flatten ++ tailBytes) acc2 =
              some poly := by
            have hrS : List.range (remC' + 1) = 0 :: (List.range remC').map Nat.succ :=
              List.range_succ_eq_map
            rw [hrS, List.map_cons, List.flatten_cons, List.append_assoc, Nat.add_zero] at hscK
            have hunp3 : wordsLEBytes (unpackLaneWords stP (3 * c) 3) =
                word32LEBytes w0 ++ word32LEBytes w1 ++ word32LEBytes w2 ++
                (word32LEBytes w3 ++ word32LEBytes w4 ++ word32LEBytes w5) := by
              simp only [unpackLaneWords, wordsLEBytes, List.map_cons, List.map_nil,
                List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
                w0, w1, w2, w3, w4, w5, show 3 * c + 1 + 1 = 3 * c + 2 by omega]
            rw [hunp3, List.append_assoc, sampleNTTScan_of_12bytes,
              sampleNTTScan_of_12bytes] at hscK
            have hmap : (List.map (fun j => wordsLEBytes (unpackLaneWords stP (3 * (c + j)) 3))
                (List.map Nat.succ (List.range remC'))) =
                (List.range remC').map fun j =>
                  wordsLEBytes (unpackLaneWords stP (3 * (c + 1 + j)) 3) := by
              rw [List.map_map]; apply List.map_congr_left; intro j _
              simp only [Function.comp, show c + Nat.succ j = c + 1 + j by omega]
            rw [hmap] at hscK; exact hscK
          have hokU : AuxCoreLeakOk auxBase
              (ΔK ++ [.fetch (auxBase + 0x14#32) 4, .fetch (auxBase + 0x18#32) 4,
                .fetch (auxBase + 0x1c#32) 4, .jump] ++
               unpackLanesLeakTrace auxBase (auxBase + 0x20#32) (3 * c) 60 3) :=
            auxCoreLeakOk_append (auxCoreLeakOk_append hokK
              (hokF 0x14 4 _ (by decide) (by decide) (by decide) <|
                hokF 0x18 4 _ (by decide) (by decide) (by decide) <|
                hokF 0x1c 4 _ (by decide) (by decide) (by decide) <|
                auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)))
              (auxCoreLeakOk_unpackLanes auxBase _ (by decide))
          have hScan24 := sampNtt_scan24_ct (csrs := csrs)
            (trU := tr ++ (ΔK ++ [.fetch (auxBase + 0x14#32) 4, .fetch (auxBase + 0x18#32) 4,
              .fetch (auxBase + 0x1c#32) 4, .jump] ++
             unpackLanesLeakTrace auxBase (auxBase + 0x20#32) (3 * c) 60 3))
            halAux hfitAux halRo hfitRo hleC hbuf.stkLen
            hbufU hpU hspU hs1U' htpU hgpU
            ((hstkU_out 0 (by omega) ⟨by decide, Or.inl (by decide)⟩).trans h0K)
            ((hstkU_out 3 (by omega) ⟨by decide, Or.inl (by decide)⟩).trans h3K)
            ((hstkU_out 4 (by omega) ⟨by decide, Or.inl (by decide)⟩).trans h4K)
            ((hstkU_out 7 (by omega) ⟨by decide, Or.inl (by decide)⟩).trans h7K)
            hW hscStep hdmU
          rw [List.append_assoc]
          refine eventually_bind (eventually_byteStepCT_subimage hsubS hScan24) ?_
          rintro ⟨⟨dS, pcS⟩, trS⟩ ⟨rfS, stkS, dmS, ΔS, hokS, htrS, hDone | hCont⟩
          · rcases hDone with ⟨hpcS, hlenS, hspS, h0S, h4S, h7S, hpackS, hdmS, hdS⟩
            dsimp only at hpcS hdS htrS; subst hpcS hdS htrS
            rw [List.append_assoc]
            exact hcont rfS stkS dmS _ (auxCoreLeakOk_append hokU hokS)
              hlenS hspS h0S h4S h7S hpackS hdmS
          · rcases hCont with ⟨hpcS, hlt2, hbufS, hpS, hspS, hs1S, htpS, hgpS,
              h0S, h3S, h4S, h7S, hdmS, hdS⟩
            dsimp only at hpcS hdS htrS; subst hpcS hdS htrS
            rw [List.append_assoc]
            cases remC' with
            | zero =>
              simp only [beq_self_eq_true, ↓reduceIte]
              exact ihBlk stP acc2 rfS stkS dmS _ (auxCoreLeakOk_append hokU hokS) hlt2
                (by simpa using hscStep) hbufS hpS hspS hs1S h0S h3S h4S h7S hdmS
            | succ remC'' =>
              simp only [show ((remC'' + 1 : Nat) == 0) = false from rfl, Bool.false_eq_true,
                ↓reduceIte]
              exact ihC (by omega) (by omega) acc2 rfS stkS dmS _ (auxCoreLeakOk_append hokU hokS)
                hlt2 (by simpa [show 7 - (remC'' + 1) = c + 1 by omega] using hscStep)
                hbufS hpS hspS hs1S
                (by rw [htpS, show 4 * (8 + 3 * c + 3) = 4 * (8 + 3 * (7 - (remC'' + 1))) by
                      dsimp only [c]; omega])
                (by rw [hgpS, show 3 * c + 3 = 3 * (7 - (remC'' + 1)) by dsimp only [c]; omega])
                h0S h3S h4S h7S hdmS
      exact hChunkLoop 7 (by decide) (Nat.le_refl 7) accCur rf1 stk1 dm1 _ hok1 hlt
        (by simpa using hscChunks) hbuf1 hp1 hsp1 hs1_1' (by simpa using htp1) (by simpa using hgp1)
        ((hpres1 0 (by omega) (Or.inl ⟨by decide, by decide⟩)).trans h0C)
        ((hpres1 3 (by omega) (Or.inl ⟨by decide, by decide⟩)).trans h3C)
        ((hpres1 4 (by omega) (Or.inl ⟨by decide, by decide⟩)).trans h4C)
        ((hpres1 7 (by omega) (Or.inl ⟨by decide, by decide⟩)).trans h7C) hdm1
  refine hBlkLoop maxBlocks st0 [] rfP stkP dmP ΔP hokP (by decide) hsamp
    ⟨by simp [stkP, hbuf.stkLen], by decide,
     fun i => by
       dsimp only [stkP]
       rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]; exact hbuf.evenOk i,
     fun i => by
       dsimp only [stkP]
       rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]; exact hbuf.oddOk i⟩
    (hasSampledPrefix_nil (by simp [stkP, hbuf.stkLen]))
    (by dsimp only [rfP, rp2, rp1]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide)]; exact hsp)
    (by dsimp only [rfP, rp2]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]; rfl)
    (by dsimp only [stkP]; rw [List.getElem_set_ne (by decide), List.getElem_set_ne (by decide)])
    (by dsimp only [stkP]; rw [List.getElem_set_ne (by decide), List.getElem_set_self]; rfl)
    (by dsimp only [stkP]; rw [List.getElem_set_self])
    (by dsimp only [stkP]; rw [List.getElem_set_ne (by decide), List.getElem_set_ne (by decide)])
    hdmP

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
