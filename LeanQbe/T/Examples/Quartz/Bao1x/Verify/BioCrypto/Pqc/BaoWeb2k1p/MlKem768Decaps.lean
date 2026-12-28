/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.MlKem768Ops

/-!
# BaoWeb `2K+1P` ML-KEM-768 Decaps (`FIPS 203 Alg. 18`) 3-Core Soundness
(`Pqc.BaoWeb2k1p.MlKem768Decaps`)

Proves `mlkem768_decaps_session_sound`: for ANY `(dk, ct)` with
`mlkem768DecapsInternal dk ct = some ss`, constructs a valid 3-core `MlKem768Session2k1p`
(including Core 2's constant-time `cmpMode = true` re-encryption flag + `POP_FLAG`
implicit-rejection selector) matching `BoringSsl.Ref.MlKem768.mlkem768DecapsInternal`
byte-for-byte!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

private theorem polyDecompress_byteDecode_len (d : Nat) (bs : List UInt8) :
    (polyDecompress d (byteDecode d bs)).length = mlkemN := by
  unfold polyDecompress byteDecode
  dsimp only
  rw [List.length_map, List.length_map, List.length_range]

/-- **FIPS 203 ML-KEM-768 Decaps 3-Core Soundness (`mlkem768_decaps_session_sound`):**
For ANY `(dk, ct)` with `mlkem768DecapsInternal dk ct = some ss`, constructs a valid 3-core
`MlKem768Session2k1p` (including Core 2's constant-time `cmpMode = true` re-encryption flag +
`POP_FLAG` implicit-rejection selector!) matching `ss` byte-for-byte! -/
theorem mlkem768_decaps_session_sound {dk ct ss : List UInt8}
    (hdk : dk.length = mlkem768DkBytes) (hct : ct.length = mlkem768CtBytes)
    (hdec : mlkem768DecapsInternal dk ct = some ss)
    (st : Fin 392 → BitVec 32) (seed0 : List (BitVec 32)) :
    ∃ sess : MlKem768Session2k1p,
      let (_, out0) := evalKeccakSession sess.cmds0 seed0 0#32 0#32
      let out2 := core2ProgOut sess.cmds2 (c2BootStack st)
      let kPrime := wordsLEBytes (out0.take 8)
      let kBar := wordsLEBytes ((out0.drop 16).take 8)
      Core2ProgValid sess.cmds2 (c2BootStack st) ∧
      (if out2.length = 9 then
        (if out2.getD 8 1#32 == 0#32 then kPrime else kBar) = ss
       else kBar = ss) := by
  let dkPke := dk.take mlkem768DkPkeBytes
  let ekPke := (dk.drop mlkem768DkPkeBytes).take mlkem768EkBytes
  let h := (dk.drop (mlkem768DkPkeBytes + mlkem768EkBytes)).take 32
  let z := dk.drop (mlkem768DkPkeBytes + mlkem768EkBytes + 32)
  let c1Len := 32 * mlkemDu * mlkemK
  let u := vecDecompress mlkemDu (vecByteDecode mlkemDu (ct.take c1Len))
  let v := polyDecompress mlkemDv (byteDecode mlkemDv (ct.drop c1Len))
  let sHat := vecByteDecode 12 dkPke
  let w := polySub v (invNtt (vecInnerProdNTT sHat (vecNtt u)))
  let m' := byteEncode 1 (polyCompress 1 w)
  have hm'Len : m'.length = 32 := byteEncode_len 1 (by decide) _
  have hmhLen : (m' ++ h).length < 8192 := by
    simp [hm'Len, h, hdk, mlkem768DkBytes, mlkem768DkPkeBytes, mlkem768EkBytes]
  have hzctLen : (z ++ ct).length < 8192 := by
    simp [z, hdk, hct, mlkem768DkBytes, mlkem768DkPkeBytes, mlkem768EkBytes, mlkem768CtBytes]
  have hsProps : ∀ i < 3, (sHat.getD i polyZero).length = mlkemN ∧
      ∀ k < mlkemN, (sHat.getD i polyZero).getD k 0 < mlkemQ := fun i hi => by
    have hr3 : List.range mlkemK = [0, 1, 2] := rfl
    dsimp only [sHat, vecByteDecode]
    rw [hr3]
    have h3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h3 with rfl | rfl | rfl <;> exact byteDecode_12_props _
  have huProps : ∀ i < 3, (ntt (u.getD i polyZero)).length = mlkemN ∧
      ∀ k < mlkemN, (ntt (u.getD i polyZero)).getD k 0 < mlkemQ := fun i hi => by
    have huLen : (u.getD i polyZero).length = mlkemN := by
      have hr3 : List.range mlkemK = [0, 1, 2] := rfl
      dsimp only [u, vecDecompress, vecByteDecode]
      rw [hr3]
      have h3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases h3 with rfl | rfl | rfl <;>
        (simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ];
         exact polyDecompress_byteDecode_len _ _)
    exact ⟨ntt_length_of_eq _ huLen, fun _ hk => ntt_coeff_lt_q _ hk⟩
  let decProg : List Core2Cmd :=
    c2InnerProdInttProg (sHat.getD 0 polyZero) (sHat.getD 1 polyZero) (sHat.getD 2 polyZero)
      (ntt (u.getD 0 polyZero)) (ntt (u.getD 1 polyZero)) (ntt (u.getD 2 polyZero)) ++
    [ c2DecCmd 1 true false false (bytesToWordsLE (ct.drop c1Len)),
      .polyOp true, c2EncCmd 0 false false [] ]
  have hDecProg : Core2ProgValid decProg (c2BootStack st) ∧
      (core2ProgOut decProg (c2BootStack st)).length = 8 ∧
      core2ProgStack decProg (c2BootStack st) ⟨4, by decide⟩ = 0x0758#32 := by
    obtain ⟨hV1, hO1, hC1, _, _⟩ :=
      c2InnerProdInttProg_sound (hsProps 0 (by decide)).1 (hsProps 1 (by decide)).1
        (hsProps 2 (by decide)).1 (huProps 0 (by decide)).1 (huProps 1 (by decide)).1
        (huProps 2 (by decide)).1 (hsProps 0 (by decide)).2 (hsProps 1 (by decide)).2
        (hsProps 2 (by decide)).2 (huProps 0 (by decide)).2 (huProps 1 (by decide)).2
        (huProps 2 (by decide)).2 (c2BootStack st) (c2BootStack_slot4 st)
    obtain ⟨st1, hst1⟩ : ∃ x, core2ProgStack (c2InnerProdInttProg (sHat.getD 0 polyZero)
      (sHat.getD 1 polyZero) (sHat.getD 2 polyZero) (ntt (u.getD 0 polyZero))
      (ntt (u.getD 1 polyZero)) (ntt (u.getD 2 polyZero))) (c2BootStack st) = x := ⟨_, rfl⟩
    rw [hst1] at hC1
    have h4_1 : st1 ⟨4, by decide⟩ = 0x0758#32 := by
      rw [← hst1]; exact (core2Prog_preserves_slot4 _ _).trans (c2BootStack_slot4 st)
    have hCtVLen : (bytesToWordsLE (ct.drop c1Len)).length = 32 := by
      rw [bytesToWordsLE_length, List.length_drop, hct]
      decide
    have hD1 := c2DecCmd_non12_sound 1 (by decide) true false _
      (by simpa [core2KindD] using hCtVLen) st1
    obtain ⟨st2, hst2⟩ : ∃ x,
        (c2DecCmd 1 true false false (bytesToWordsLE (ct.drop c1Len))).nextStack
          st1 0#30 0#30 = x := ⟨_, rfl⟩
    dsimp only at hD1
    rw [hst2] at hD1
    have h4_2 : st2 ⟨4, by decide⟩ = 0x0758#32 := by
      rw [← hst2]; exact (core2Cmd_preserves_slot4 _ st1).trans h4_1
    have hSub := c2PolyOpCmd_sound true (hD1.2.2.2.2.2.1 hC1) hD1.2.2.1 h4_2
    obtain ⟨st3, hst3⟩ : ∃ x, (Core2Cmd.polyOp true).nextStack st2 0#30 0#30 = x := ⟨_, rfl⟩
    dsimp only at hSub
    rw [hst3] at hSub
    have hEnc := c2EncCmd_sound 0 false false [] (fun h => nomatch h) hSub.2.2.1
    have hTailV : Core2ProgValid [c2DecCmd 1 true false false (bytesToWordsLE (ct.drop c1Len)),
        .polyOp true, c2EncCmd 0 false false []] st1 := by
      refine ⟨hD1.1, ?_⟩
      rw [hst2]
      refine ⟨hSub.1, ?_⟩
      rw [hst3]
      exact ⟨hEnc.1, trivial⟩
    refine ⟨core2ProgValid_append hV1 (hst1.symm ▸ hTailV), ?_,
      (core2Prog_preserves_slot4 _ _).trans (c2BootStack_slot4 st)⟩
    dsimp only [decProg]
    rw [core2ProgOut_append, hO1, List.nil_append, hst1]
    simp only [core2ProgOut, List.append_nil]
    rw [hst2, hst3]
    have hOD1 : (c2DecCmd 1 true false false (bytesToWordsLE (ct.drop c1Len))).outStream st1 0#30 =
        [] := hD1.2.1
    have hOSub : (Core2Cmd.polyOp true).outStream st2 0#30 = [] := hSub.2.1
    have hOEnc : (c2EncCmd 0 false false []).outStream st3 0#30 =
        byteEncodeWords 1 (polyCompress 1 (c2Poly st3 false)) := by
      simpa [core2KindD, polyCompress] using hEnc.2.1
    rw [hOD1, hOSub, hOEnc]
    simp only [List.nil_append, byteEncodeWords_length]
  let cmds0Base : List (KeccakSessionCmd false) :=
    [ .sha3_512 (m' ++ h) (bytesToWordsLE (m' ++ h)) hmhLen
        (wordsEncodeBytes_bytesToWordsLE _) 0#30 0#30,
      .shake256 (z ++ ct) (bytesToWordsLE (z ++ ct)) 8 hzctLen (by decide) (by decide)
        (wordsEncodeBytes_bytesToWordsLE _) 0#30 0#30 ]
  let cmds1Base : List (KeccakSessionCmd true) :=
    [ .sha3_512 (m' ++ h) (bytesToWordsLE (m' ++ h)) hmhLen
        (wordsEncodeBytes_bytesToWordsLE _) 0#30 0#30 ]
  have hK0 : ∀ (extra : List (KeccakSessionCmd false)),
      let out0 := (evalKeccakSession (cmds0Base ++ extra) seed0 0#32 0#32).2
      wordsLEBytes (out0.take 8) = (sha3_512 (m' ++ h)).take 32 ∧
      wordsLEBytes ((out0.drop 16).take 8) = kdfJ (z ++ ct) := by
    intro extra
    have hG := bioSponge_sha3_512 (m' ++ h) (bytesToWordsLE (m' ++ h))
      (wordsEncodeBytes_bytesToWordsLE _)
    have hJ := bioSponge_kdfJ (z ++ ct) (bytesToWordsLE (z ++ ct))
      (wordsEncodeBytes_bytesToWordsLE _)
    have hGL : (bioSqueezeLoop 9 16
        (bioAbsorbPad 9 0x06 (m' ++ h).length (bytesToWordsLE (m' ++ h)))).length = 16 :=
      bioSqueezeLoop_length 9 (by decide) 16 _ (by decide)
    have hJL : (bioSqueezeLoop 17 8
        (bioAbsorbPad 17 0x1f (z ++ ct).length (bytesToWordsLE (z ++ ct)))).length = 8 :=
      bioSqueezeLoop_length 17 (by decide) 8 _ (by decide)
    simp only [cmds0Base, List.cons_append, List.nil_append, evalKeccakSession, evalKeccakCmd]
    constructor
    · rw [List.take_append_of_le_length (by omega)]
      have hT8 : ∀ ws : List (BitVec 32), ws.length = 16 →
          wordsLEBytes (ws.take 8) = (wordsLEBytes ws).take 32 := fun ws hws => by
        have hsp := List.take_append_drop 8 ws
        conv => rhs; rw [← hsp, wordsLEBytes_append]
        rw [List.take_left' (by rw [wordsLEBytes_length, List.length_take, hws]; decide)]
      rw [hT8 _ hGL, hG]
    · rw [List.drop_left' hGL, List.take_left' hJL, hJ]
  have hdkPkeL : dkPke.length = mlkem768DkPkeBytes := by
    simp [dkPke, hdk, mlkem768DkBytes, mlkem768DkPkeBytes]
  have hekPkeL : ekPke.length = mlkem768EkBytes := by
    simp [ekPke, hdk, mlkem768DkBytes, mlkem768DkPkeBytes, mlkem768EkBytes]
  have hDecEq : kpkeDecrypt dkPke ct = some m' := by
    unfold kpkeDecrypt
    simp only [hdkPkeL, hct, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hdec' :
      (match kpkeEncrypt ekPke m' ((sha3_512 (m' ++ h)).drop 32) with
       | none => some (kdfJ (z ++ ct))
       | some ct' => some (if ct == ct' then (sha3_512 (m' ++ h)).take 32 else kdfJ (z ++ ct))) =
      some ss := by
    have hd0 := hdec
    unfold mlkem768DecapsInternal at hd0
    simp only [hdk, hct, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hd0
    change (match kpkeDecrypt dkPke ct with | none => none | some m'' => _) = some ss at hd0
    rw [hDecEq] at hd0
    exact hd0
  let r' := (sha3_512 (m' ++ h)).drop 32
  have hr'L : r'.length = 32 := by simp [r', sha3_512_len]
  let rho := ekPke.drop mlkem768DkPkeBytes
  have hrhoLen : rho.length = 32 := by simp [rho, hekPkeL, mlkem768EkBytes, mlkem768DkPkeBytes]
  cases hTDec : vecByteDecode12Checked (ekPke.take mlkem768DkPkeBytes) with
  | none =>
    have hEncNone : kpkeEncrypt ekPke m' r' = none := by
      unfold kpkeEncrypt
      simp only [hekPkeL, hm'Len, hr'L, bne_self_eq_false, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte, hTDec]
    change (match kpkeEncrypt ekPke m' r' with | none => some (kdfJ (z ++ ct)) | some _ => _) =
      some ss at hdec'
    rw [hEncNone, Option.some.injEq] at hdec'
    obtain ⟨_, hKb⟩ := hK0 []
    simp only [List.append_nil] at hKb
    refine ⟨{ cmds0 := cmds0Base, cmds1 := cmds1Base, cmds2 := decProg }, hDecProg.1, ?_⟩
    simp only [hDecProg.2.1, show ¬(8 = 9) by decide, ↓reduceIte]
    exact hKb.trans hdec'
  | some tHat =>
    cases hMat : expandMatrixA rho with
    | none =>
      have hEncNone : kpkeEncrypt ekPke m' r' = none := by
        unfold kpkeEncrypt
        simp only [hekPkeL, hm'Len, hr'L, bne_self_eq_false, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte, hTDec]
        exact hMat ▸ rfl
      change (match kpkeEncrypt ekPke m' r' with | none => some (kdfJ (z ++ ct)) | some _ => _) =
        some ss at hdec'
      rw [hEncNone, Option.some.injEq] at hdec'
      obtain ⟨_, hKb⟩ := hK0 []
      simp only [List.append_nil] at hKb
      refine ⟨{ cmds0 := cmds0Base, cmds1 := cmds1Base, cmds2 := decProg }, hDecProg.1, ?_⟩
      simp only [hDecProg.2.1, show ¬(8 = 9) by decide, ↓reduceIte]
      exact hKb.trans hdec'
    | some matA =>
      obtain ⟨t0, t1, t2, hTEq, ht0L, ht1L, ht2L, ht0, ht1, ht2⟩ :=
        vecByteDecode12Checked_entries hTDec
      obtain ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22,
        ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22, hMatEq⟩ := expandMatrixA_entries hMat
      have hp00 := sampleNTT_props ha00
      have hp01 := sampleNTT_props ha01
      have hp02 := sampleNTT_props ha02
      have hp10 := sampleNTT_props ha10
      have hp11 := sampleNTT_props ha11
      have hp12 := sampleNTT_props ha12
      have hp20 := sampleNTT_props ha20
      have hp21 := sampleNTT_props ha21
      have hp22 := sampleNTT_props ha22
      have hEncS := kpkeEncryptC2Prog_sound true (ctExp := ct) (rand32 := r') hm'Len (fun _ => hct)
        hp00.1 hp01.1 hp02.1 hp10.1 hp11.1 hp12.1 hp20.1 hp21.1 hp22.1 ht0L ht1L ht2L
        hp00.2 hp01.2 hp02.2 hp10.2 hp11.2 hp12.2 hp20.2 hp21.2 hp22.2 ht0 ht1 ht2
        (core2ProgStack decProg (c2BootStack st)) hDecProg.2.2
      obtain ⟨flag, hFlagOut, hFlagIff⟩ := hEncS.2.2 rfl
      let mkSamp (isC1 : Bool) (b0 b1 : UInt8) (p : Poly) (hp : sampleNTT rho b0 b1 16 = some p) :
          KeccakSessionCmd isC1 :=
        .sampleNTT rho b0 b1 (bytesToWordsLE (rho ++ [b0, b1])) 16 p
          (by simp [hrhoLen]) (wordsEncodeBytes_bytesToWordsLE _) hp 0#30 0#30
      let extra0 : List (KeccakSessionCmd false) :=
        [ mkSamp false 0 0 a00 ha00, mkSamp false 1 0 a01 ha01, mkSamp false 2 0 a02 ha02,
          mkSamp false 0 1 a10 ha10, mkSamp false 1 1 a11 ha11 ]
      let extra1 : List (KeccakSessionCmd true) :=
        [ .prfCached 3 0#30 0#30, .prfCached 4 0#30 0#30, .prfCached 5 0#30 0#30,
          mkSamp true 2 1 a12 ha12, mkSamp true 0 2 a20 ha20,
          mkSamp true 1 2 a21 ha21, mkSamp true 2 2 a22 ha22 ]
      let encProg := kpkeEncryptC2Prog true ct a00 a01 a02 a10 a11 a12 a20 a21 a22 t0 t1 t2 m' r'
      refine ⟨{ cmds0 := cmds0Base ++ extra0, cmds1 := cmds1Base ++ extra1,
                cmds2 := decProg ++ encProg }, core2ProgValid_append hDecProg.1 hEncS.1, ?_⟩
      obtain ⟨hK', hKb⟩ := hK0 extra0
      have hEncRef : kpkeEncrypt ekPke m' r' =
          some (vecByteEncode mlkemDu (vecCompress mlkemDu (vecAdd (vecInvNtt
            (matTransVecMulNTT [[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]]
              ((List.range mlkemK).map fun i => ntt (samplePolyCBD2 (prfEta2 r' (UInt8.ofNat i))))))
            ((List.range mlkemK).map fun i =>
              samplePolyCBD2 (prfEta2 r' (UInt8.ofNat (mlkemK + i)))))) ++
            byteEncode mlkemDv (polyCompress mlkemDv (polyAdd (polyAdd
              (invNtt (vecInnerProdNTT [t0, t1, t2]
                ((List.range mlkemK).map fun i =>
                  ntt (samplePolyCBD2 (prfEta2 r' (UInt8.ofNat i))))))
              (samplePolyCBD2 (prfEta2 r' (UInt8.ofNat (2 * mlkemK)))))
              (polyDecompress 1 (byteDecode 1 m'))))) := by
        unfold kpkeEncrypt
        simp only [hekPkeL, hm'Len, hr'L, bne_self_eq_false, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte, hTDec]
        rw [hTEq]
        change (match expandMatrixA rho with | none => none | some _ => _) = _
        rw [hMat, hMatEq]
        rfl
      change
        (match kpkeEncrypt ekPke m' r' with
         | none => some (kdfJ (z ++ ct))
         | some ct' =>
           some (if ct == ct' then (sha3_512 (m' ++ h)).take 32 else kdfJ (z ++ ct))) =
        some ss at hdec'
      rw [hEncRef, Option.some.injEq] at hdec'
      rw [core2ProgOut_append, hFlagOut]
      have hLen9 : (core2ProgOut decProg (c2BootStack st) ++ [flag]).length = 9 := by
        rw [List.length_append, hDecProg.2.1]
        rfl
      have hGet8 : (core2ProgOut decProg (c2BootStack st) ++ [flag]).getD 8 1#32 = flag := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [hDecProg.2.1]; exact Nat.le_refl _),
          hDecProg.2.1]
        rfl
      simp only [hLen9, ↓reduceIte, hGet8]
      by_cases hf : flag = 0#32
      · have hctEq := hFlagIff.mp hf
        rw [hctEq, beq_self_eq_true] at hdec'
        simp only [↓reduceIte] at hdec'
        rw [hf, beq_self_eq_true]
        simp only [↓reduceIte]
        exact hK'.trans hdec'
      · have hctNe : ct ≠ _ := fun heq => hf (hFlagIff.mpr heq)
        have hbf : (flag == 0#32) = false := beq_false_of_ne hf
        have hbc : (ct == _) = false := beq_false_of_ne hctNe
        rw [hbc] at hdec'
        simp only [Bool.false_eq_true, ↓reduceIte] at hdec'
        rw [hbf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hKb.trans hdec'

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
