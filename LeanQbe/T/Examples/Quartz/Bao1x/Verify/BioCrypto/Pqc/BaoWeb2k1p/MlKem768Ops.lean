/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.MlKem768Bmac

/-!
# BaoWeb `2K+1P` ML-KEM-768 KeyGen / Encaps / Decaps Protocol & FIPS 203 Equivalence
(`Pqc.BaoWeb2k1p.MlKem768Ops`)

Constructs the exact 3-core (`c0` / `K0`, `c1` / `K1`, `c2` / `P`) command bundles for
FIPS 203 ML-KEM-768 **KeyGen** (Alg. 16), **Encaps** (Alg. 17, using Core 0's live fused
`H(ek)`-then-`G(m||H(ek))` opcode 4), and **Decaps** (Alg. 18, including Core 2's constant-time
`cmpMode` re-encryption flag + `POP_FLAG` implicit-rejection selector), proves `Core2ProgValid`,
and proves exact byte-for-byte functional equivalence to
`BoringSsl.Ref.MlKem768.{mlkem768KeyGenInternal, mlkem768EncapsInternal, mlkem768DecapsInternal}`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Shared FIPS 203 Vector/Matrix, Sponge-Length & `SampleNTT` Helpers -/

/-- Exact Core 0, Core 1, Core 2 command bundle for one ML-KEM-768 operation. -/
structure MlKem768Session2k1p where
  cmds0 : List (KeccakSessionCmd false)
  cmds1 : List (KeccakSessionCmd true)
  cmds2 : List Core2Cmd

private theorem evalKeccakSession_cons_out {isC1 : Bool} (c : KeccakSessionCmd isC1)
    (rest : List (KeccakSessionCmd isC1)) (seed : List (BitVec 32)) (lc tc : BitVec 32) :
    (evalKeccakSession (c :: rest) seed lc tc).2 =
      (evalKeccakCmd c seed lc tc).2.1 ++
      (evalKeccakSession rest (evalKeccakCmd c seed lc tc).2.2.1
        (evalKeccakCmd c seed lc tc).2.2.2.1 (evalKeccakCmd c seed lc tc).2.2.2.2).2 := rfl

private theorem evalKeccakSession_append_out {isC1 : Bool} (a b : List (KeccakSessionCmd isC1))
    (seed : List (BitVec 32)) (lc tc : BitVec 32) :
    ∃ seed' lc' tc',
      (evalKeccakSession (a ++ b) seed lc tc).2 =
        (evalKeccakSession a seed lc tc).2 ++ (evalKeccakSession b seed' lc' tc').2 := by
  induction a generalizing seed lc tc with
  | nil => exact ⟨seed, lc, tc, rfl⟩
  | cons c rest ih =>
    let r := evalKeccakCmd c seed lc tc
    obtain ⟨s', l', t', h⟩ := ih r.2.2.1 r.2.2.2.1 r.2.2.2.2
    exact ⟨s', l', t', by
      simp only [List.cons_append, evalKeccakSession, List.append_assoc]
      exact congrArg (r.2.1 ++ ·) h⟩

theorem sha3_256_len (msg : List UInt8) : (sha3_256 msg).length = 32 := by
  rw [← bioSponge_sha3_256 msg (bytesToWordsLE msg) (wordsEncodeBytes_bytesToWordsLE msg),
    wordsLEBytes_length, bioSqueezeLoop_length 17 (by decide) 8 _ (by decide)]

theorem sha3_512_len (msg : List UInt8) : (sha3_512 msg).length = 64 := by
  rw [← bioSponge_sha3_512 msg (bytesToWordsLE msg) (wordsEncodeBytes_bytesToWordsLE msg),
    wordsLEBytes_length, bioSqueezeLoop_length 9 (by decide) 16 _ (by decide)]

theorem prfEta2_len (seed : List UInt8) (n : UInt8) :
    (prfEta2 seed n).length = 128 := by
  unfold prfEta2
  have h1 := bioSponge_shake256 32 (by decide) (seed ++ [n]) (bytesToWordsLE (seed ++ [n]))
    (wordsEncodeBytes_bytesToWordsLE (seed ++ [n]))
  have hlen : (bioSqueezeLoop 17 32
      (bioAbsorbPad 17 0x1f (seed ++ [n]).length (bytesToWordsLE (seed ++ [n])))).length = 32 :=
    bioSqueezeLoop_length 17 (by decide) 32 _ (by decide)
  change (shake256 (4 * 32) (seed ++ [n])).length = 128
  rw [← h1, wordsLEBytes_length, hlen]

theorem prfEta2_words_len (seed : List UInt8) (n : UInt8) :
    (bytesToWordsLE (prfEta2 seed n)).length = 32 := by
  rw [bytesToWordsLE_length, prfEta2_len]

theorem prfEta2_words_bytes (seed : List UInt8) (n : UInt8) :
    wordsLEBytes (bytesToWordsLE (prfEta2 seed n)) = prfEta2 seed n :=
  wordsLEBytes_bytesToWordsLE_of_mul4 (by rw [prfEta2_len])

theorem byteEncode_len (d : Nat) (hd : 0 < d) (f : Poly) :
    (byteEncode d f).length = 32 * d := by
  rw [← u32ListToBytesLE_byteEncodeWords d f hd, u32ListToBytesLE_eq_wordsLEBytes,
    wordsLEBytes_length, byteEncodeWords_length]
  omega

private theorem multiplyNTTs_len (a b : Poly) : (multiplyNTTs a b).length = mlkemN := by
  have hflat : ∀ (n : Nat) (f : Nat → List Nat), (∀ i, (f i).length = 2) →
      ((List.range n).map f).flatten.length = 2 * n := by
    intro n f hf
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        hf m]
      omega
  unfold multiplyNTTs
  exact hflat 128 _ (fun _ => rfl)

private theorem multiplyNTTs_getD_lt (a b : Poly) {k : Nat} (hk : k < mlkemN) :
    (multiplyNTTs a b).getD k 0 < mlkemQ := by
  have hlen := multiplyNTTs_len a b
  have hk' : k < (multiplyNTTs a b).length := by omega
  have hmem : (multiplyNTTs a b)[k]'hk' ∈ multiplyNTTs a b := List.getElem_mem _
  unfold multiplyNTTs at hmem
  rw [List.mem_flatten] at hmem
  rcases hmem with ⟨l, hl, hx⟩
  rw [List.mem_map] at hl
  rcases hl with ⟨i, _, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  have hlt : (multiplyNTTs a b)[k]'hk' < mlkemQ := by
    have hbc : ∀ a0 a1 b0 b1 g, (baseCaseMultiply a0 a1 b0 b1 g).1 < mlkemQ ∧
        (baseCaseMultiply a0 a1 b0 b1 g).2 < mlkemQ := fun a0 a1 b0 b1 g =>
      ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
    rcases hx with heq | heq
    · exact heq ▸ (hbc _ _ _ _ _).1
    · exact heq ▸ (hbc _ _ _ _ _).2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
  exact hlt

private theorem polyAdd_polyZero_left (p : Poly) (hpLen : p.length = mlkemN)
    (hpLt : ∀ k < mlkemN, p.getD k 0 < mlkemQ) :
    polyAdd polyZero p = p := by
  apply List.ext_getElem (by simp [polyAdd, hpLen])
  intro k hk1 hk2
  have hkN : k < mlkemN := by rwa [hpLen] at hk2
  have hz : polyZero.getD k 0 = 0 := by
    simp [polyZero, List.getD_eq_getElem?_getD, hkN]
  have hp : p.getD k 0 = p[k]'hk2 := by simp [List.getD_eq_getElem?_getD, hk2]
  simp only [polyAdd, List.getElem_map, List.getElem_range, hz, Nat.zero_add, hp]
  exact Nat.mod_eq_of_lt (hp ▸ hpLt k hkN)

private theorem vecInnerProdNTT_three (a0 a1 a2 b0 b1 b2 : Poly) :
    vecInnerProdNTT [a0, a1, a2] [b0, b1, b2] =
      polyAdd (polyAdd (multiplyNTTs a0 b0) (multiplyNTTs a1 b1)) (multiplyNTTs a2 b2) := by
  unfold vecInnerProdNTT
  have hr3 : List.range mlkemK = [0, 1, 2] := rfl
  rw [hr3]
  simp only [List.foldl_cons, List.foldl_nil, List.getD_cons_zero, List.getD_cons_succ]
  rw [polyAdd_polyZero_left _ (multiplyNTTs_len a0 b0) (fun k hk => multiplyNTTs_getD_lt a0 b0 hk)]

theorem sampleNTT_props {rho : List UInt8} {b0 b1 : UInt8} {p : Poly}
    (hp : sampleNTT rho b0 b1 16 = some p) :
    p.length = mlkemN ∧ ∀ k < mlkemN, p.getD k 0 < mlkemQ := by
  unfold sampleNTT at hp
  have hFin : ∀ (acc : List Nat), mlkemN ≤ acc.length → (∀ x ∈ acc, x < mlkemQ) →
      (acc.take mlkemN).reverse.length = mlkemN ∧
      ∀ k < mlkemN, (acc.take mlkemN).reverse.getD k 0 < mlkemQ := by
    intro acc hle hacc
    have hL : (acc.take mlkemN).reverse.length = mlkemN := by
      rw [List.length_reverse, List.length_take, Nat.min_eq_left hle]
    refine ⟨hL, fun k hk => ?_⟩
    have hmem : (acc.take mlkemN).reverse[k]'(by omega) ∈ acc :=
      List.mem_of_mem_take (List.mem_reverse.mp (List.getElem_mem _))
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact hacc _ hmem
  have hScan : ∀ (n : Nat) (bs : List UInt8) (acc : List Nat), bs.length ≤ n →
      (∀ x ∈ acc, x < mlkemQ) → sampleNTTScan bs acc = some p →
      p.length = mlkemN ∧ ∀ k < mlkemN, p.getD k 0 < mlkemQ := by
    intro n
    induction n with
    | zero =>
      intro bs acc hle hacc hs
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
      subst hnil
      unfold sampleNTTScan at hs
      split at hs
      · cases hs
        exact hFin acc (by omega) hacc
      · cases hs
    | succ m ih =>
      intro bs acc hle hacc hs
      cases bs with
      | nil =>
        unfold sampleNTTScan at hs
        split at hs
        · cases hs
          exact hFin acc (by omega) hacc
        · cases hs
      | cons x0 r1 =>
        cases r1 with
        | nil =>
          unfold sampleNTTScan at hs
          split at hs
          · cases hs
            exact hFin acc (by omega) hacc
          · cases hs
        | cons x1 r2 =>
          cases r2 with
          | nil =>
            unfold sampleNTTScan at hs
            split at hs
            · cases hs
              exact hFin acc (by omega) hacc
            · cases hs
          | cons x2 tail =>
            unfold sampleNTTScan at hs
            dsimp only at hs
            split at hs
            · cases hs
              exact hFin acc (by omega) hacc
            · have hacc1 : ∀ y ∈ (if x0.toNat + 256 * (x1.toNat % 16) < mlkemQ
                  then (x0.toNat + 256 * (x1.toNat % 16)) :: acc else acc), y < mlkemQ := by
                intro y hy
                split at hy
                · rcases List.mem_cons.mp hy with rfl | hy'
                  · assumption
                  · exact hacc y hy'
                · exact hacc y hy
              by_cases hlen1 : (if x0.toNat + 256 * (x1.toNat % 16) < mlkemQ
                  then (x0.toNat + 256 * (x1.toNat % 16)) :: acc else acc).length ≥ mlkemN
              · simp only [hlen1, ↓reduceIte, Option.some.injEq] at hs
                rw [← hs]
                exact hFin _ hlen1 hacc1
              · simp only [hlen1, ↓reduceIte] at hs
                have hacc2 : ∀ y ∈ (if x1.toNat / 16 + 16 * x2.toNat < mlkemQ then
                    (x1.toNat / 16 + 16 * x2.toNat) ::
                      (if x0.toNat + 256 * (x1.toNat % 16) < mlkemQ
                       then (x0.toNat + 256 * (x1.toNat % 16)) :: acc else acc)
                  else (if x0.toNat + 256 * (x1.toNat % 16) < mlkemQ
                        then (x0.toNat + 256 * (x1.toNat % 16)) :: acc else acc)),
                    y < mlkemQ := by
                  intro y hy
                  split at hy
                  · rcases List.mem_cons.mp hy with rfl | hy'
                    · assumption
                    · exact hacc1 y hy'
                  · exact hacc1 y hy
                have htail : tail.length ≤ m := by
                  simp only [List.length_cons] at hle
                  omega
                exact ih tail _ htail hacc2 hs
  exact hScan _ _ [] (Nat.le_refl _) (fun _ h => nomatch h) hp

theorem expandMatrixA_entries {rho : List UInt8} {matA : PolyMat}
    (hMat : expandMatrixA rho = some matA) :
    ∃ a00 a01 a02 a10 a11 a12 a20 a21 a22,
      sampleNTT rho 0 0 16 = some a00 ∧ sampleNTT rho 1 0 16 = some a01 ∧
      sampleNTT rho 2 0 16 = some a02 ∧ sampleNTT rho 0 1 16 = some a10 ∧
      sampleNTT rho 1 1 16 = some a11 ∧ sampleNTT rho 2 1 16 = some a12 ∧
      sampleNTT rho 0 2 16 = some a20 ∧ sampleNTT rho 1 2 16 = some a21 ∧
      sampleNTT rho 2 2 16 = some a22 ∧
      matA = [[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]] := by
  unfold expandMatrixA at hMat
  dsimp only at hMat
  split at hMat
  · rename_i r0 r1 r2 hr0 hr1 hr2
    split at hr0
    · rename_i a00 a01 a02 h00 h01 h02
      split at hr1
      · rename_i a10 a11 a12 h10 h11 h12
        split at hr2
        · rename_i a20 a21 a22 h20 h21 h22
          cases hr0; cases hr1; cases hr2; cases hMat
          exact ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22,
            h00, h01, h02, h10, h11, h12, h20, h21, h22, rfl⟩
        · cases hr2
      · cases hr1
    · cases hr0
  · cases hMat

theorem vecByteDecode12Checked_entries {bs : List UInt8} {v : PolyVec}
    (h : vecByteDecode12Checked bs = some v) :
    ∃ p0 p1 p2,
      v = [p0, p1, p2] ∧
      p0.length = mlkemN ∧ p1.length = mlkemN ∧ p2.length = mlkemN ∧
      (∀ k < mlkemN, p0.getD k 0 < mlkemQ) ∧
      (∀ k < mlkemN, p1.getD k 0 < mlkemQ) ∧
      (∀ k < mlkemN, p2.getD k 0 < mlkemQ) := by
  have h1 : ∀ {s : List UInt8} {p : Poly}, byteDecode12Checked s = some p →
      p.length = mlkemN ∧ ∀ k < mlkemN, p.getD k 0 < mlkemQ := by
    intro s p hp
    unfold byteDecode12Checked at hp
    split at hp
    · cases hp
    · dsimp only at hp
      split at hp
      · rename_i hall
        cases hp
        refine ⟨by rw [List.length_map, List.length_range], fun k hk => ?_⟩
        have hlen : ((List.range mlkemN).map fun i =>
            (List.range 12).foldl
              (fun acc j => acc + (bytesToBits s).getD (12 * i + j) 0 * 2 ^ j) 0).length =
            mlkemN := by rw [List.length_map, List.length_range]
        have hmem : ((List.range mlkemN).map fun i =>
            (List.range 12).foldl
              (fun acc j => acc + (bytesToBits s).getD (12 * i + j) 0 * 2 ^ j) 0)[k]'(by
                omega) ∈ _ := List.getElem_mem _
        have hlt := of_decide_eq_true (List.all_eq_true.mp hall _ hmem)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact hlt
      · cases hp
  unfold vecByteDecode12Checked at h
  split at h
  · cases h
  · dsimp only at h
    cases h0 : byteDecode12Checked (bs.take 384) <;>
      cases h1' : byteDecode12Checked ((bs.drop 384).take 384) <;>
      cases h2 : byteDecode12Checked ((bs.drop 768).take 384) <;>
      simp [h0, h1', h2] at h
    rcases h1 h0 with ⟨l0, b0⟩
    rcases h1 h1' with ⟨l1, b1⟩
    rcases h1 h2 with ⟨l2, b2⟩
    exact ⟨_, _, _, h.symm, l0, l1, l2, b0, b1, b2⟩

theorem byteDecode_12_props (bs : List UInt8) :
    (byteDecode 12 bs).length = mlkemN ∧ ∀ k < mlkemN, (byteDecode 12 bs).getD k 0 < mlkemQ := by
  refine ⟨by unfold byteDecode; dsimp only; rw [List.length_map, List.length_range], fun k hk => ?_⟩
  unfold byteDecode
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  exact Nat.mod_lt _ (by decide)

theorem c2BootStack_slot4 (st : Fin 392 → BitVec 32) :
    c2BootStack st ⟨4, by decide⟩ = 0x0758#32 := by
  unfold c2BootStack
  exact c2StackSet_same _ _ _

theorem ntt_cbd_props (bs : List UInt8) :
    (ntt (samplePolyCBD2 bs)).length = mlkemN ∧
    ∀ k < mlkemN, (ntt (samplePolyCBD2 bs)).getD k 0 < mlkemQ :=
  ⟨ntt_length_of_eq _
    (by unfold samplePolyCBD2; dsimp only; rw [List.length_map, List.length_range]),
   fun _ hk => ntt_coeff_lt_q _ hk⟩

/-! ## 2. Reusable `K-PKE.Encrypt` Core 2 Program (Emit Mode & `cmpMode` Re-Encryption) -/

private theorem core2Prog_chain3 {p0 p1 p2 : List Core2Cmd} {st : Fin 392 → BitVec 32}
    (h0 : Core2ProgValid p0 st)
    (h1 : Core2ProgValid p1 (core2ProgStack p0 st))
    (h2 : Core2ProgValid p2 (core2ProgStack p1 (core2ProgStack p0 st))) :
    Core2ProgValid ((p0 ++ p1) ++ p2) st ∧
    core2ProgStack ((p0 ++ p1) ++ p2) st =
      core2ProgStack p2 (core2ProgStack p1 (core2ProgStack p0 st)) ∧
    core2ProgOut ((p0 ++ p1) ++ p2) st =
      core2ProgOut p0 st ++ core2ProgOut p1 (core2ProgStack p0 st) ++
      core2ProgOut p2 (core2ProgStack p1 (core2ProgStack p0 st)) := by
  have hS01 : core2ProgStack (p0 ++ p1) st = core2ProgStack p1 (core2ProgStack p0 st) :=
    core2ProgStack_append p0 p1 st
  refine ⟨core2ProgValid_append (core2ProgValid_append h0 h1) (hS01.symm ▸ h2), ?_, ?_⟩
  · rw [core2ProgStack_append (p0 ++ p1) p2 st, hS01]
  · rw [core2ProgOut_append (p0 ++ p1) p2 st, hS01, core2ProgOut_append p0 p1 st]

private theorem core2Prog_chain4 {p0 p1 p2 p3 : List Core2Cmd} {st : Fin 392 → BitVec 32}
    (h0 : Core2ProgValid p0 st)
    (h1 : Core2ProgValid p1 (core2ProgStack p0 st))
    (h2 : Core2ProgValid p2 (core2ProgStack p1 (core2ProgStack p0 st)))
    (h3 : Core2ProgValid p3 (core2ProgStack p2 (core2ProgStack p1 (core2ProgStack p0 st)))) :
    Core2ProgValid (((p0 ++ p1) ++ p2) ++ p3) st ∧
    core2ProgStack (((p0 ++ p1) ++ p2) ++ p3) st =
      core2ProgStack p3 (core2ProgStack p2 (core2ProgStack p1 (core2ProgStack p0 st))) ∧
    core2ProgOut (((p0 ++ p1) ++ p2) ++ p3) st =
      core2ProgOut p0 st ++ core2ProgOut p1 (core2ProgStack p0 st) ++
      core2ProgOut p2 (core2ProgStack p1 (core2ProgStack p0 st)) ++
      core2ProgOut p3 (core2ProgStack p2 (core2ProgStack p1 (core2ProgStack p0 st))) := by
  obtain ⟨hV3, hS3, hO3⟩ := core2Prog_chain3 h0 h1 h2
  refine ⟨core2ProgValid_append hV3 (hS3.symm ▸ h3), ?_, ?_⟩
  · rw [core2ProgStack_append ((p0 ++ p1) ++ p2) p3 st, hS3]
  · rw [core2ProgOut_append ((p0 ++ p1) ++ p2) p3 st, hS3, hO3]

private theorem core2Prog_cons_silent {c : Core2Cmd} {rest : List Core2Cmd}
    {st st1 : Fin 392 → BitVec 32}
    (h1 : c.nextStack st 0#30 0#30 = st1)
    (hV : c.valid st) (hO : c.outStream st 0#30 = [])
    (hRestV : Core2ProgValid rest st1) :
    Core2ProgValid (c :: rest) st ∧
    core2ProgOut (c :: rest) st = core2ProgOut rest st1 ∧
    core2ProgStack (c :: rest) st = core2ProgStack rest st1 := by
  subst h1
  exact ⟨⟨hV, hRestV⟩, by simp [core2ProgOut, hO], rfl⟩

private theorem kpkeUStage_sound (cmpMode : Bool) {rand32 : List UInt8}
    {expWs : List (BitVec 32)} {c0 c1 c2 r0 r1 r2 : Poly} (prfIdx : Nat) (clrF : Bool)
    (hc0L : c0.length = mlkemN) (hc1L : c1.length = mlkemN) (hc2L : c2.length = mlkemN)
    (hr0L : r0.length = mlkemN) (hr1L : r1.length = mlkemN) (hr2L : r2.length = mlkemN)
    (hc0 : ∀ k < mlkemN, c0.getD k 0 < mlkemQ) (hc1 : ∀ k < mlkemN, c1.getD k 0 < mlkemQ)
    (hc2 : ∀ k < mlkemN, c2.getD k 0 < mlkemQ) (hr0 : ∀ k < mlkemN, r0.getD k 0 < mlkemQ)
    (hr1 : ∀ k < mlkemN, r1.getD k 0 < mlkemQ) (hr2 : ∀ k < mlkemN, r2.getD k 0 < mlkemQ)
    (hExpL : cmpMode = true → expWs.length = 80)
    (s : Fin 392 → BitVec 32) (hs4 : s ⟨4, by decide⟩ = 0x0758#32) :
    let p := c2InnerProdInttProg c0 c1 c2 r0 r1 r2 ++
      [c2CbdCmd true false (bytesToWordsLE (prfEta2 rand32 (UInt8.ofNat prfIdx))),
       .polyOp false, c2EncCmd 2 cmpMode clrF expWs]
    let polyU := polyAdd (invNtt (vecInnerProdNTT [c0, c1, c2] [r0, r1, r2]))
      (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat prfIdx)))
    let encWs := byteEncodeWords 10 (polyCompress 10 polyU)
    Core2ProgValid p s ∧
    core2ProgOut p s = (if cmpMode then [] else encWs) ∧
    wordsLEBytes encWs = byteEncode 10 (polyCompress 10 polyU) ∧
    core2ProgStack p s ⟨4, by decide⟩ = 0x0758#32 ∧
    core2ProgStack p s ⟨3, by decide⟩ =
      (if cmpMode then c2CmpFlagFold (if clrF then 0#32 else s ⟨3, by decide⟩) encWs expWs
       else if clrF then 0#32 else s ⟨3, by decide⟩) := by
  intro p polyU encWs
  obtain ⟨hV1, hO1, hC1, hP1, hF1⟩ :=
    c2InnerProdInttProg_sound hc0L hc1L hc2L hr0L hr1L hr2L hc0 hc1 hc2 hr0 hr1 hr2 s hs4
  obtain ⟨s1, hs1⟩ : ∃ x, core2ProgStack (c2InnerProdInttProg c0 c1 c2 r0 r1 r2) s = x := ⟨_, rfl⟩
  rw [hs1] at hC1 hP1 hF1
  have hs1_4 : s1 ⟨4, by decide⟩ = 0x0758#32 := by
    rw [← hs1]; exact (core2Prog_preserves_slot4 _ s).trans hs4
  have hCbd := c2CbdCmd_sound (buf := true) (doNtt := false)
    (prfEta2_words_len rand32 (UInt8.ofNat prfIdx)) s1 hs1_4
  obtain ⟨s2, hs2⟩ : ∃ x, (c2CbdCmd true false
      (bytesToWordsLE (prfEta2 rand32 (UInt8.ofNat prfIdx)))).nextStack s1 0#30 0#30 = x :=
    ⟨_, rfl⟩
  dsimp only at hCbd
  rw [hs2] at hCbd
  have hs2_4 : s2 ⟨4, by decide⟩ = 0x0758#32 := by
    rw [← hs2]; exact (core2Cmd_preserves_slot4 _ s1).trans hs1_4
  have hPop := c2PolyOpCmd_sound (st := s2) false (hCbd.2.2.2.2.2.1 hC1) hCbd.2.2.1 hs2_4
  obtain ⟨s3, hs3⟩ : ∃ x, (Core2Cmd.polyOp false).nextStack s2 0#30 0#30 = x := ⟨_, rfl⟩
  dsimp only at hPop
  rw [hs3] at hPop
  have hk2 : core2KindD 2 = 10 := by decide
  have hEnc := c2EncCmd_sound (st := s3) 2 cmpMode clrF expWs
    (by simpa [hk2] using hExpL) hPop.2.2.1
  have hPolyU : c2Poly s3 false = polyU := by
    have hP2 : c2Poly s2 false = invNtt (polyAdd (polyAdd (multiplyNTTs c0 r0)
        (multiplyNTTs c1 r1)) (multiplyNTTs c2 r2)) := hCbd.2.2.2.2.1.trans hP1
    dsimp only [polyU]
    rw [hPop.2.2.2.1, hP2, hCbd.2.2.2.1, prfEta2_words_bytes, vecInnerProdNTT_three]
    simp only [Bool.false_eq_true, ↓reduceIte]
  have hS3 : s3 ⟨3, by decide⟩ = s ⟨3, by decide⟩ :=
    hPop.2.2.2.2.2.2.trans (hCbd.2.2.2.2.2.2.trans hF1)
  have hTail2 := core2Prog_cons_silent (rest := [c2EncCmd 2 cmpMode clrF expWs])
    hs3 hPop.1 hPop.2.1 ⟨hEnc.1, trivial⟩
  have hTail1 := core2Prog_cons_silent hs2 hCbd.1 hCbd.2.1 hTail2.1
  refine ⟨core2ProgValid_append hV1 (hs1.symm ▸ hTail1.1), ?_, ?_,
    (core2Prog_preserves_slot4 _ s).trans hs4, ?_⟩
  · dsimp only [p]
    rw [core2ProgOut_append, hO1, List.nil_append, hs1, hTail1.2.1, hTail2.2.1]
    simp only [core2ProgOut, List.append_nil]
    have hE := hEnc.2.1
    simp only [hk2, show (2 : Fin 4).val ≠ 3 by decide, ↓reduceIte, hPolyU] at hE
    simpa only [encWs, polyCompress] using hE
  · have hE := hEnc.2.2.1
    simp only [hk2, show (2 : Fin 4).val ≠ 3 by decide, ↓reduceIte, hPolyU] at hE
    simpa only [encWs, polyCompress] using hE
  · dsimp only [p]
    rw [core2ProgStack_append, hs1, hTail1.2.2, hTail2.2.2]
    simp only [core2ProgStack]
    have hE := hEnc.2.2.2
    simp only [hk2, show (2 : Fin 4).val ≠ 3 by decide, ↓reduceIte, hPolyU, hS3] at hE
    simpa only [encWs, polyCompress] using hE

private theorem kpkeVStage_sound (cmpMode : Bool) {msg32 rand32 : List UInt8}
    {expWs : List (BitVec 32)} {t0 t1 t2 r0 r1 r2 : Poly}
    (hMsg : msg32.length = 32) (hExpL : cmpMode = true → expWs.length = 32)
    (ht0L : t0.length = mlkemN) (ht1L : t1.length = mlkemN) (ht2L : t2.length = mlkemN)
    (hr0L : r0.length = mlkemN) (hr1L : r1.length = mlkemN) (hr2L : r2.length = mlkemN)
    (ht0 : ∀ k < mlkemN, t0.getD k 0 < mlkemQ) (ht1 : ∀ k < mlkemN, t1.getD k 0 < mlkemQ)
    (ht2 : ∀ k < mlkemN, t2.getD k 0 < mlkemQ) (hr0 : ∀ k < mlkemN, r0.getD k 0 < mlkemQ)
    (hr1 : ∀ k < mlkemN, r1.getD k 0 < mlkemQ) (hr2 : ∀ k < mlkemN, r2.getD k 0 < mlkemQ)
    (s : Fin 392 → BitVec 32) (hs4 : s ⟨4, by decide⟩ = 0x0758#32) :
    let p := c2InnerProdInttProg t0 t1 t2 r0 r1 r2 ++
      [c2CbdCmd true false (bytesToWordsLE (prfEta2 rand32 (UInt8.ofNat 6))), .polyOp false,
       c2DecCmd 0 true false false (bytesToWordsLE msg32), .polyOp false,
       c2EncCmd 1 cmpMode false expWs]
    let v := polyAdd (polyAdd (invNtt (vecInnerProdNTT [t0, t1, t2] [r0, r1, r2]))
      (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat 6)))) (polyDecompress 1 (byteDecode 1 msg32))
    let encWs := byteEncodeWords 4 (polyCompress 4 v)
    Core2ProgValid p s ∧
    core2ProgOut p s = (if cmpMode then [] else encWs) ∧
    wordsLEBytes encWs = byteEncode 4 (polyCompress 4 v) ∧
    core2ProgStack p s ⟨3, by decide⟩ =
      (if cmpMode then c2CmpFlagFold (s ⟨3, by decide⟩) encWs expWs else s ⟨3, by decide⟩) := by
  intro p v encWs
  have hk0 : core2KindD 0 = 1 := by decide
  have hk1 : core2KindD 1 = 4 := by decide
  obtain ⟨hVt1, hOt1, hCt1, hPt1, hFt1⟩ :=
    c2InnerProdInttProg_sound ht0L ht1L ht2L hr0L hr1L hr2L ht0 ht1 ht2 hr0 hr1 hr2 s hs4
  obtain ⟨s1, hs1⟩ : ∃ x, core2ProgStack (c2InnerProdInttProg t0 t1 t2 r0 r1 r2) s = x := ⟨_, rfl⟩
  rw [hs1] at hCt1 hPt1 hFt1
  have hS4_1 : s1 ⟨4, by decide⟩ = 0x0758#32 := by
    rw [← hs1]; exact (core2Prog_preserves_slot4 _ s).trans hs4
  have hCbd := c2CbdCmd_sound (buf := true) (doNtt := false)
    (prfEta2_words_len rand32 (UInt8.ofNat 6)) s1 hS4_1
  obtain ⟨s2, hs2⟩ : ∃ x, (c2CbdCmd true false
      (bytesToWordsLE (prfEta2 rand32 (UInt8.ofNat 6)))).nextStack s1 0#30 0#30 = x := ⟨_, rfl⟩
  dsimp only at hCbd
  rw [hs2] at hCbd
  have hS4_2 : s2 ⟨4, by decide⟩ = 0x0758#32 := by
    rw [← hs2]; exact (core2Cmd_preserves_slot4 _ s1).trans hS4_1
  have hPop1 := c2PolyOpCmd_sound (st := s2) false (hCbd.2.2.2.2.2.1 hCt1) hCbd.2.2.1 hS4_2
  obtain ⟨s3, hs3⟩ : ∃ x, (Core2Cmd.polyOp false).nextStack s2 0#30 0#30 = x := ⟨_, rfl⟩
  dsimp only at hPop1
  rw [hs3] at hPop1
  have hS4_3 : s3 ⟨4, by decide⟩ = 0x0758#32 := by
    rw [← hs3]; exact (core2Cmd_preserves_slot4 _ s2).trans hS4_2
  have hMsgWLen : (bytesToWordsLE msg32).length = 8 := by rw [bytesToWordsLE_length, hMsg]
  have hDecM := c2DecCmd_non12_sound 0 (by decide) true false (bytesToWordsLE msg32)
    (by simpa [hk0] using hMsgWLen) s3
  obtain ⟨s4, hs4'⟩ : ∃ x,
      (c2DecCmd 0 true false false (bytesToWordsLE msg32)).nextStack s3 0#30 0#30 = x := ⟨_, rfl⟩
  dsimp only at hDecM
  rw [hs4'] at hDecM
  have hS4_4 : s4 ⟨4, by decide⟩ = 0x0758#32 := by
    rw [← hs4']; exact (core2Cmd_preserves_slot4 _ s3).trans hS4_3
  have hPop2 := c2PolyOpCmd_sound (st := s4) false (hDecM.2.2.2.2.2.1 hPop1.2.2.1) hDecM.2.2.1 hS4_4
  obtain ⟨s5, hs5⟩ : ∃ x, (Core2Cmd.polyOp false).nextStack s4 0#30 0#30 = x := ⟨_, rfl⟩
  dsimp only at hPop2
  rw [hs5] at hPop2
  have hEnc := c2EncCmd_sound (st := s5) 1 cmpMode false expWs
    (by simpa [hk1] using hExpL) hPop2.2.2.1
  have hPolyV : c2Poly s5 false = v := by
    have hP2 : c2Poly s2 false = invNtt (polyAdd (polyAdd (multiplyNTTs t0 r0)
        (multiplyNTTs t1 r1)) (multiplyNTTs t2 r2)) := hCbd.2.2.2.2.1.trans hPt1
    have hP4 : c2Poly s4 false = c2Poly s3 false := hDecM.2.2.2.2.1
    dsimp only [v]
    rw [hPop2.2.2.2.1, hP4, hPop1.2.2.2.1, hP2, hCbd.2.2.2.1, prfEta2_words_bytes,
      hDecM.2.2.2.1, wordsLEBytes_bytesToWordsLE_of_mul4 (by omega), vecInnerProdNTT_three]
    simp only [Bool.false_eq_true, ↓reduceIte, hk0]
  have hS5_3 : s5 ⟨3, by decide⟩ = s ⟨3, by decide⟩ :=
    hPop2.2.2.2.2.2.2.trans (hDecM.2.2.2.2.2.2.trans
      (hPop1.2.2.2.2.2.2.trans (hCbd.2.2.2.2.2.2.trans hFt1)))
  have hTail4 := core2Prog_cons_silent (rest := [c2EncCmd 1 cmpMode false expWs])
    hs5 hPop2.1 hPop2.2.1 ⟨hEnc.1, trivial⟩
  have hTail3 := core2Prog_cons_silent hs4' hDecM.1 hDecM.2.1 hTail4.1
  have hTail2 := core2Prog_cons_silent hs3 hPop1.1 hPop1.2.1 hTail3.1
  have hTail1 := core2Prog_cons_silent hs2 hCbd.1 hCbd.2.1 hTail2.1
  refine ⟨core2ProgValid_append hVt1 (hs1.symm ▸ hTail1.1), ?_, ?_, ?_⟩
  · dsimp only [p]
    rw [core2ProgOut_append, hOt1, List.nil_append, hs1, hTail1.2.1, hTail2.2.1, hTail3.2.1,
      hTail4.2.1]
    simp only [core2ProgOut, List.append_nil]
    have hE := hEnc.2.1
    simp only [hk1, show (1 : Fin 4).val ≠ 3 by decide, ↓reduceIte, hPolyV] at hE
    simpa only [encWs, polyCompress] using hE
  · have hE := hEnc.2.2.1
    simp only [hk1, show (1 : Fin 4).val ≠ 3 by decide, ↓reduceIte, hPolyV] at hE
    simpa only [encWs, polyCompress] using hE
  · dsimp only [p]
    rw [core2ProgStack_append, hs1, hTail1.2.2, hTail2.2.2, hTail3.2.2, hTail4.2.2]
    simp only [core2ProgStack]
    have hE := hEnc.2.2.2
    simp only [hk1, show (1 : Fin 4).val ≠ 3 by decide, Bool.false_eq_true, ↓reduceIte,
      hPolyV, hS5_3] at hE
    simpa only [encWs, polyCompress] using hE

/-- Exact Core 2 program for `K-PKE.Encrypt` (used in BOTH Encaps with `cmpMode = false` and
Decaps FO re-encryption with `cmpMode = true` + `POP_FLAG`!). -/
noncomputable def kpkeEncryptC2Prog (cmpMode : Bool) (ctExp : List UInt8)
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 t0 t1 t2 : Poly)
    (msg32 rand32 : List UInt8) : List Core2Cmd :=
  let rHat (j : Nat) : Poly := ntt (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat j)))
  let prfW (n : Nat) : List (BitVec 32) := bytesToWordsLE (prfEta2 rand32 (UInt8.ofNat n))
  let ctU (off : Nat) : List (BitVec 32) := bytesToWordsLE ((ctExp.drop off).take 320)
  let ctV : List (BitVec 32) := bytesToWordsLE ((ctExp.drop 960).take 128)
  let pU0 := c2InnerProdInttProg a00 a10 a20 (rHat 0) (rHat 1) (rHat 2) ++
    [ c2CbdCmd true false (prfW 3), .polyOp false, c2EncCmd 2 cmpMode true (ctU 0) ]
  let pU1 := c2InnerProdInttProg a01 a11 a21 (rHat 0) (rHat 1) (rHat 2) ++
    [ c2CbdCmd true false (prfW 4), .polyOp false, c2EncCmd 2 cmpMode false (ctU 320) ]
  let pU2 := c2InnerProdInttProg a02 a12 a22 (rHat 0) (rHat 1) (rHat 2) ++
    [ c2CbdCmd true false (prfW 5), .polyOp false, c2EncCmd 2 cmpMode false (ctU 640) ]
  let pV := c2InnerProdInttProg t0 t1 t2 (rHat 0) (rHat 1) (rHat 2) ++
    [ c2CbdCmd true false (prfW 6), .polyOp false,
      c2DecCmd 0 true false false (bytesToWordsLE msg32), .polyOp false,
      c2EncCmd 1 cmpMode false ctV ]
  (((pU0 ++ pU1) ++ pU2) ++ pV) ++ (if cmpMode then [.popFlag 2#32] else [])

theorem kpkeEncryptC2Prog_sound (cmpMode : Bool) {ctExp msg32 rand32 : List UInt8}
    (hMsg : msg32.length = 32) (hCtExp : cmpMode = true → ctExp.length = mlkem768CtBytes)
    {a00 a01 a02 a10 a11 a12 a20 a21 a22 t0 t1 t2 : Poly}
    (ha00L : a00.length = mlkemN) (ha01L : a01.length = mlkemN) (ha02L : a02.length = mlkemN)
    (ha10L : a10.length = mlkemN) (ha11L : a11.length = mlkemN) (ha12L : a12.length = mlkemN)
    (ha20L : a20.length = mlkemN) (ha21L : a21.length = mlkemN) (ha22L : a22.length = mlkemN)
    (ht0L : t0.length = mlkemN) (ht1L : t1.length = mlkemN) (ht2L : t2.length = mlkemN)
    (ha00 : ∀ k < mlkemN, a00.getD k 0 < mlkemQ) (ha01 : ∀ k < mlkemN, a01.getD k 0 < mlkemQ)
    (ha02 : ∀ k < mlkemN, a02.getD k 0 < mlkemQ) (ha10 : ∀ k < mlkemN, a10.getD k 0 < mlkemQ)
    (ha11 : ∀ k < mlkemN, a11.getD k 0 < mlkemQ) (ha12 : ∀ k < mlkemN, a12.getD k 0 < mlkemQ)
    (ha20 : ∀ k < mlkemN, a20.getD k 0 < mlkemQ) (ha21 : ∀ k < mlkemN, a21.getD k 0 < mlkemQ)
    (ha22 : ∀ k < mlkemN, a22.getD k 0 < mlkemQ) (ht0 : ∀ k < mlkemN, t0.getD k 0 < mlkemQ)
    (ht1 : ∀ k < mlkemN, t1.getD k 0 < mlkemQ) (ht2 : ∀ k < mlkemN, t2.getD k 0 < mlkemQ)
    (st : Fin 392 → BitVec 32) (hst4 : st ⟨4, by decide⟩ = 0x0758#32) :
    let prog := kpkeEncryptC2Prog cmpMode ctExp a00 a01 a02 a10 a11 a12 a20 a21 a22
      t0 t1 t2 msg32 rand32
    let rHat := (List.range mlkemK).map fun i =>
      ntt (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat i)))
    let e1 := (List.range mlkemK).map fun i =>
      samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat (mlkemK + i)))
    let e2 := samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat (2 * mlkemK)))
    let matA : PolyMat := [[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]]
    let u := vecAdd (vecInvNtt (matTransVecMulNTT matA rHat)) e1
    let mu := polyDecompress 1 (byteDecode 1 msg32)
    let v := polyAdd (polyAdd (invNtt (vecInnerProdNTT [t0, t1, t2] rHat)) e2) mu
    let ctRef := vecByteEncode mlkemDu (vecCompress mlkemDu u) ++
                 byteEncode mlkemDv (polyCompress mlkemDv v)
    let outWs := core2ProgOut prog st
    Core2ProgValid prog st ∧
    (cmpMode = false → wordsLEBytes outWs = ctRef) ∧
    (cmpMode = true → ∃ flag, outWs = [flag] ∧ (flag = 0#32 ↔ ctExp = ctRef)) := by
  intro prog rHat e1 e2 matA u mu v ctRef outWs
  let r0 := ntt (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat 0)))
  let r1 := ntt (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat 1)))
  let r2 := ntt (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat 2)))
  have hr0 := ntt_cbd_props (prfEta2 rand32 (UInt8.ofNat 0))
  have hr1 := ntt_cbd_props (prfEta2 rand32 (UInt8.ofNat 1))
  have hr2 := ntt_cbd_props (prfEta2 rand32 (UInt8.ofNat 2))
  have hrHatEq : rHat = [r0, r1, r2] := by
    unfold rHat
    have hr3 : List.range mlkemK = [0, 1, 2] := rfl
    rw [hr3]
    rfl
  have hCtSliceLen : ∀ i < 3, cmpMode = true →
      (bytesToWordsLE ((ctExp.drop (i * 320)).take 320)).length = 80 := fun i hi hc => by
    rw [bytesToWordsLE_length, List.length_take, List.length_drop, hCtExp hc]
    dsimp only [mlkem768CtBytes]
    omega
  have hCtVLen : cmpMode = true → (bytesToWordsLE ((ctExp.drop 960).take 128)).length = 32 :=
    fun hc => by
      rw [bytesToWordsLE_length, List.length_take, List.length_drop, hCtExp hc]
      dsimp only [mlkem768CtBytes]
      omega
  let pU0 := c2InnerProdInttProg a00 a10 a20 r0 r1 r2 ++
    [c2CbdCmd true false (bytesToWordsLE (prfEta2 rand32 (UInt8.ofNat 3))), .polyOp false,
     c2EncCmd 2 cmpMode true (bytesToWordsLE ((ctExp.drop 0).take 320))]
  let pU1 := c2InnerProdInttProg a01 a11 a21 r0 r1 r2 ++
    [c2CbdCmd true false (bytesToWordsLE (prfEta2 rand32 (UInt8.ofNat 4))), .polyOp false,
     c2EncCmd 2 cmpMode false (bytesToWordsLE ((ctExp.drop 320).take 320))]
  let pU2 := c2InnerProdInttProg a02 a12 a22 r0 r1 r2 ++
    [c2CbdCmd true false (bytesToWordsLE (prfEta2 rand32 (UInt8.ofNat 5))), .polyOp false,
     c2EncCmd 2 cmpMode false (bytesToWordsLE ((ctExp.drop 640).take 320))]
  let pV := c2InnerProdInttProg t0 t1 t2 r0 r1 r2 ++
    [c2CbdCmd true false (bytesToWordsLE (prfEta2 rand32 (UInt8.ofNat 6))), .polyOp false,
     c2DecCmd 0 true false false (bytesToWordsLE msg32), .polyOp false,
     c2EncCmd 1 cmpMode false (bytesToWordsLE ((ctExp.drop 960).take 128))]
  obtain ⟨hV0, hO0, hB0, hS4_0, hF0⟩ :=
    kpkeUStage_sound cmpMode (rand32 := rand32) (expWs := bytesToWordsLE ((ctExp.drop 0).take 320))
      3 true ha00L ha10L ha20L hr0.1 hr1.1 hr2.1 ha00 ha10 ha20 hr0.2 hr1.2 hr2.2
      (hCtSliceLen 0 (by decide)) st hst4
  obtain ⟨hV1, hO1, hB1, hS4_1, hF1⟩ :=
    kpkeUStage_sound cmpMode (rand32 := rand32)
      (expWs := bytesToWordsLE ((ctExp.drop 320).take 320))
      4 false ha01L ha11L ha21L hr0.1 hr1.1 hr2.1 ha01 ha11 ha21 hr0.2 hr1.2 hr2.2
      (hCtSliceLen 1 (by decide)) (core2ProgStack pU0 st) hS4_0
  obtain ⟨hV2, hO2, hB2, hS4_2, hF2⟩ :=
    kpkeUStage_sound cmpMode (rand32 := rand32)
      (expWs := bytesToWordsLE ((ctExp.drop 640).take 320))
      5 false ha02L ha12L ha22L hr0.1 hr1.1 hr2.1 ha02 ha12 ha22 hr0.2 hr1.2 hr2.2
      (hCtSliceLen 2 (by decide)) (core2ProgStack pU1 (core2ProgStack pU0 st)) hS4_1
  obtain ⟨hVV, hOV, hBV, hFV⟩ :=
    kpkeVStage_sound cmpMode hMsg hCtVLen ht0L ht1L ht2L hr0.1 hr1.1 hr2.1 ht0 ht1 ht2
      hr0.2 hr1.2 hr2.2 (core2ProgStack pU2 (core2ProgStack pU1 (core2ProgStack pU0 st))) hS4_2
  rw [← hrHatEq] at hO0 hB0 hF0 hO1 hB1 hF1 hO2 hB2 hF2
  have hvEq : polyAdd (polyAdd (invNtt (vecInnerProdNTT [t0, t1, t2] [r0, r1, r2]))
      (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat 6))))
      (polyDecompress 1 (byteDecode 1 msg32)) = v := by
    simp only [v, e2, mu, mlkemK, show 2 * 3 = 6 by decide, hrHatEq]
  rw [hvEq] at hOV hBV hFV
  have hCtRefSplit :
      ctRef =
        byteEncode 10 (polyCompress 10 (polyAdd (invNtt (vecInnerProdNTT [a00, a10, a20] rHat))
          (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat 3))))) ++
        byteEncode 10 (polyCompress 10 (polyAdd (invNtt (vecInnerProdNTT [a01, a11, a21] rHat))
          (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat 4))))) ++
        byteEncode 10 (polyCompress 10 (polyAdd (invNtt (vecInnerProdNTT [a02, a12, a22] rHat))
          (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat 5))))) ++
        byteEncode 4 (polyCompress 4 v) := by
    have hVec3 : ∀ (f0 f1 f2 : Poly),
        vecByteEncode 10 (vecCompress 10 [f0, f1, f2]) =
          byteEncode 10 (polyCompress 10 f0) ++ byteEncode 10 (polyCompress 10 f1) ++
            byteEncode 10 (polyCompress 10 f2) := fun f0 f1 f2 => by
      unfold vecByteEncode vecCompress
      have hr3 : List.range mlkemK = [0, 1, 2] := rfl
      rw [hr3]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    have hU3 : u =
        [polyAdd (invNtt (vecInnerProdNTT [a00, a10, a20] rHat))
           (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat 3))),
         polyAdd (invNtt (vecInnerProdNTT [a01, a11, a21] rHat))
           (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat 4))),
         polyAdd (invNtt (vecInnerProdNTT [a02, a12, a22] rHat))
           (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat 5)))] := by
      have hr3 : List.range 3 = [0, 1, 2] := rfl
      simp only [u, vecAdd, vecInvNtt, matTransVecMulNTT, matA, e1, mlkemK, hr3,
        List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
        show 3 + 0 = 3 by decide, show 3 + 1 = 4 by decide, show 3 + 2 = 5 by decide]
    dsimp only [ctRef, mlkemDu, mlkemDv]
    rw [hU3, hVec3]
  have hProgEq : prog = (((pU0 ++ pU1) ++ pU2) ++ pV) ++
      (if cmpMode then [.popFlag 2#32] else []) := rfl
  obtain ⟨hChV, hChS, hChO⟩ := core2Prog_chain4 hV0 hV1 hV2 hVV
  have hValidAll : Core2ProgValid prog st := by
    rw [hProgEq]
    refine core2ProgValid_append hChV ?_
    cases cmpMode
    · trivial
    · exact ⟨(c2PopFlagCmd_sound _).1, trivial⟩
  refine ⟨hValidAll, fun hF => ?_, fun hT => ?_⟩
  · subst hF
    dsimp only [outWs]
    rw [hProgEq]
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    rw [hChO, hO0, hO1, hO2, hOV]
    simp only [Bool.false_eq_true, ↓reduceIte, wordsLEBytes_append, hB0, hB1, hB2, hBV,
      hCtRefSplit]
  · subst hT
    let finalFlag := core2ProgStack (((pU0 ++ pU1) ++ pU2) ++ pV) st ⟨3, by decide⟩
    have hFlagFinal : finalFlag =
        c2CmpFlagFold 0#32
          (byteEncodeWords 10 (polyCompress 10
            (polyAdd (invNtt (vecInnerProdNTT [a00, a10, a20] rHat))
              (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat 3))))))
          (bytesToWordsLE ((ctExp.drop 0).take 320)) |||
        c2CmpFlagFold 0#32
          (byteEncodeWords 10 (polyCompress 10
            (polyAdd (invNtt (vecInnerProdNTT [a01, a11, a21] rHat))
              (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat 4))))))
          (bytesToWordsLE ((ctExp.drop 320).take 320)) |||
        c2CmpFlagFold 0#32
          (byteEncodeWords 10 (polyCompress 10
            (polyAdd (invNtt (vecInnerProdNTT [a02, a12, a22] rHat))
              (samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat 5))))))
          (bytesToWordsLE ((ctExp.drop 640).take 320)) |||
        c2CmpFlagFold 0#32 (byteEncodeWords 4 (polyCompress 4 v))
          (bytesToWordsLE ((ctExp.drop 960).take 128)) := by
      dsimp only [finalFlag]
      rw [hChS]
      simp only [↓reduceIte, Bool.false_eq_true] at hF0 hF1 hF2 hFV
      rw [hFV, c2CmpFlagFold_or, hF2, c2CmpFlagFold_or, hF1, c2CmpFlagFold_or, hF0]
    have hOutFlag : outWs = [finalFlag] := by
      dsimp only [outWs, finalFlag]
      rw [hProgEq]
      simp only [↓reduceIte]
      rw [core2ProgOut_append _ [.popFlag 2#32] st, hChO, hO0, hO1, hO2, hOV]
      simp only [↓reduceIte, List.nil_append, core2ProgOut, Core2Cmd.outStream, List.append_nil]
    refine ⟨finalFlag, hOutFlag, ?_⟩
    have hor0 : ∀ a b : BitVec 32, (a ||| b) = 0#32 ↔ a = 0#32 ∧ b = 0#32 := fun a b => by
      constructor
      · intro h
        refine ⟨BitVec.eq_of_getLsbD_eq fun k _ => ?_, BitVec.eq_of_getLsbD_eq fun k _ => ?_⟩
        · have hk := congrArg (fun x : BitVec 32 => x.getLsbD k) h
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hk
          rw [BitVec.getLsbD_zero]
          exact hk.1
        · have hk := congrArg (fun x : BitVec 32 => x.getLsbD k) h
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hk
          rw [BitVec.getLsbD_zero]
          exact hk.2
      · rintro ⟨rfl, rfl⟩
        rfl
    have hFlagIff4 : ∀ {x0 x1 x2 x3 y0 y1 y2 y3 : List (BitVec 32)},
        x0.length = y0.length → x1.length = y1.length →
        x2.length = y2.length → x3.length = y3.length →
        ((c2CmpFlagFold 0#32 x0 y0 ||| c2CmpFlagFold 0#32 x1 y1 |||
          c2CmpFlagFold 0#32 x2 y2 ||| c2CmpFlagFold 0#32 x3 y3 = 0#32) ↔
         (wordsLEBytes x0 = wordsLEBytes y0 ∧ wordsLEBytes x1 = wordsLEBytes y1 ∧
          wordsLEBytes x2 = wordsLEBytes y2 ∧ wordsLEBytes x3 = wordsLEBytes y3)) := by
      intro x0 x1 x2 x3 y0 y1 y2 y3 h0 h1 h2 h3
      rw [hor0, hor0, hor0, c2CmpFlagFold_eq_zero_iff h0.symm, c2CmpFlagFold_eq_zero_iff h1.symm,
        c2CmpFlagFold_eq_zero_iff h2.symm, c2CmpFlagFold_eq_zero_iff h3.symm]
      exact ⟨fun ⟨⟨⟨e0, e1'⟩, e2'⟩, e3⟩ =>
          ⟨congrArg wordsLEBytes e0, congrArg wordsLEBytes e1',
           congrArg wordsLEBytes e2', congrArg wordsLEBytes e3⟩,
        fun ⟨e0, e1', e2', e3⟩ =>
          ⟨⟨⟨wordsLEBytes_inj e0, wordsLEBytes_inj e1'⟩, wordsLEBytes_inj e2'⟩,
           wordsLEBytes_inj e3⟩⟩
    have hApp4 : ∀ {a0 a1 a2 a3 b0 b1 b2 b3 : List UInt8},
        a0.length = b0.length → a1.length = b1.length → a2.length = b2.length →
        ((a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3) ↔
         (b0 ++ b1 ++ b2 ++ b3 = a0 ++ a1 ++ a2 ++ a3)) := by
      intro a0 a1 a2 a3 b0 b1 b2 b3 h0 h1 h2
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl
      · intro hEq
        have ⟨h012, e3⟩ := List.append_inj hEq (by simp only [List.length_append]; omega)
        have ⟨h01, e2'⟩ := List.append_inj h012 (by simp only [List.length_append]; omega)
        have ⟨e0, e1'⟩ := List.append_inj h01 (by omega)
        exact ⟨e0.symm, e1'.symm, e2'.symm, e3.symm⟩
    have hCtLen := hCtExp rfl
    have hCtSplit : ctExp =
        (ctExp.drop 0).take 320 ++ (ctExp.drop 320).take 320 ++
        (ctExp.drop 640).take 320 ++ (ctExp.drop 960).take 128 := by
      have h1 := List.take_append_drop 960 ctExp
      have h2 := List.take_append_drop 640 (ctExp.take 960)
      have h3 := List.take_append_drop 320 (ctExp.take 640)
      have h4 : (ctExp.drop 960).take 128 = ctExp.drop 960 :=
        List.take_of_length_le (by rw [List.length_drop, hCtLen]; decide)
      have h5 : (ctExp.take 960).take 640 = ctExp.take 640 := by
        rw [List.take_take, Nat.min_eq_left (by decide)]
      have h6 : (ctExp.take 640).take 320 = ctExp.take 320 := by
        rw [List.take_take, Nat.min_eq_left (by decide)]
      rw [h5] at h2
      rw [h6] at h3
      conv => lhs; rw [← h1, ← h2, ← h3]
      rw [h4, List.drop_take, List.drop_take, List.drop_zero]
    rw [hFlagFinal,
      hFlagIff4 (by rw [byteEncodeWords_length]; exact (hCtSliceLen 0 (by decide) rfl).symm)
        (by rw [byteEncodeWords_length]; exact (hCtSliceLen 1 (by decide) rfl).symm)
        (by rw [byteEncodeWords_length]; exact (hCtSliceLen 2 (by decide) rfl).symm)
        (by rw [byteEncodeWords_length]; exact (hCtVLen rfl).symm),
      hB0, hB1, hB2, hBV,
      wordsLEBytes_bytesToWordsLE_of_mul4
        (by rw [List.length_take, List.length_drop, hCtLen]; decide),
      wordsLEBytes_bytesToWordsLE_of_mul4
        (by rw [List.length_take, List.length_drop, hCtLen]; decide),
      wordsLEBytes_bytesToWordsLE_of_mul4
        (by rw [List.length_take, List.length_drop, hCtLen]; decide),
      wordsLEBytes_bytesToWordsLE_of_mul4
        (by rw [List.length_take, List.length_drop, hCtLen]; decide)]
    conv => rhs; rw [hCtSplit, hCtRefSplit]
    apply hApp4
    · rw [byteEncode_len 10 (by decide), List.length_take, List.length_drop, hCtLen]; decide
    · rw [byteEncode_len 10 (by decide), List.length_take, List.length_drop, hCtLen]; decide
    · rw [byteEncode_len 10 (by decide), List.length_take, List.length_drop, hCtLen]; decide

/-! ## 3. ML-KEM-768 KeyGen (`Alg. 16`), Encaps (`Alg. 17`), & Decaps (`Alg. 18`) -/

/-- **FIPS 203 ML-KEM-768 KeyGen 3-Core Soundness (`mlkem768_keygen_session_sound`):**
For ANY `(d, z)` with `mlkem768KeyGenInternal d z = some (ek, dk)`, constructs a valid 3-core
`MlKem768Session2k1p` whose Core 0 / Core 1 / Core 2 outputs match `(ek, dk)` byte-for-byte! -/
theorem mlkem768_keygen_session_sound {d z ek dk : List UInt8} (hd : d.length = 32)
    (hkg : mlkem768KeyGenInternal d z = some (ek, dk))
    (st : Fin 392 → BitVec 32) (seed0 : List (BitVec 32)) :
    ∃ sess : MlKem768Session2k1p,
      let (_, out0) := evalKeccakSession sess.cmds0 seed0 0#32 0#32
      let out2 := core2ProgOut sess.cmds2 (c2BootStack st)
      Core2ProgValid sess.cmds2 (c2BootStack st) ∧
      out2.length = 576 ∧
      wordsLEBytes (out2.drop 288) ++ wordsLEBytes (out0.take 8) = ek ∧
      wordsLEBytes (out2.take 288) ++ ek ++
        wordsLEBytes (out0.drop (out0.length - 8)) ++ z = dk := by
  have hkg' := hkg
  unfold mlkem768KeyGenInternal kpkeKeyGen at hkg'
  simp only [hd, bne_self_eq_false, Bool.false_or] at hkg'
  have hz : z.length = 32 := by
    by_cases h : z.length = 32
    · exact h
    · have : (z.length != 32) = true := bne_iff_ne.mpr h
      simp [this] at hkg'
  simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hkg'
  let d3 := d ++ [UInt8.ofNat mlkemK]
  let g := sha3_512 d3
  let rho := g.take 32
  let sigma := g.drop 32
  have hrhoLen : rho.length = 32 := by simp [rho, g, sha3_512_len]
  have hd3Len : d3.length < 8192 := by simp [d3, hd]
  cases hMat : expandMatrixA rho with
  | none =>
    simp only [rho, g, d3] at hMat
    simp only [hMat] at hkg'
    cases hkg'
  | some matA =>
    have hMat' : expandMatrixA (List.take 32 (sha3_512 (d ++ [UInt8.ofNat mlkemK]))) = some matA :=
      hMat
    simp only [hMat', Option.some.injEq, Prod.mk.injEq] at hkg'
    obtain ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22,
      ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22, hMatEq⟩ := expandMatrixA_entries hMat
    rw [hMatEq] at hkg'
    have hEkLen : ek.length < 8192 := by
      rw [← hkg'.1, List.length_append, hrhoLen]
      unfold vecByteEncode
      have hr3 : List.range mlkemK = [0, 1, 2] := rfl
      rw [hr3]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.length_append, byteEncode_len 12 (by decide)]
      decide
    let mkSamp (isC1 : Bool) (b0 b1 : UInt8) (p : Poly) (hp : sampleNTT rho b0 b1 16 = some p) :
        KeccakSessionCmd isC1 :=
      .sampleNTT rho b0 b1 (bytesToWordsLE (rho ++ [b0, b1])) 16 p
        (by simp [hrhoLen]) (wordsEncodeBytes_bytesToWordsLE _) hp 0#30 0#30
    let sWs (j : Nat) : List (BitVec 32) := bytesToWordsLE (prfEta2 sigma (UInt8.ofNat j))
    let sHat (j : Nat) : Poly := ntt (samplePolyCBD2 (prfEta2 sigma (UInt8.ofNat j)))
    let cmds0Pre : List (KeccakSessionCmd false) :=
      [ .sha3_512 d3 (bytesToWordsLE d3) hd3Len (wordsEncodeBytes_bytesToWordsLE d3) 0#30 0#30,
        .prfCached 0 0#30 0#30, .prfCached 1 0#30 0#30, .prfCached 2 0#30 0#30,
        mkSamp false 0 0 a00 ha00, mkSamp false 1 0 a01 ha01, mkSamp false 2 0 a02 ha02,
        mkSamp false 0 1 a10 ha10, mkSamp false 1 1 a11 ha11 ]
    let cmdH : KeccakSessionCmd false :=
      .sha3_256 ek (bytesToWordsLE ek) hEkLen (wordsEncodeBytes_bytesToWordsLE ek) 0#30 0#30
    let cmds0 : List (KeccakSessionCmd false) := cmds0Pre ++ [cmdH]
    let cmds1 : List (KeccakSessionCmd true) :=
      [ .sha3_512 d3 (bytesToWordsLE d3) hd3Len (wordsEncodeBytes_bytesToWordsLE d3) 0#30 0#30,
        .prfCached 3 0#30 0#30, .prfCached 4 0#30 0#30, .prfCached 5 0#30 0#30,
        mkSamp true 2 1 a12 ha12, mkSamp true 0 2 a20 ha20,
        mkSamp true 1 2 a21 ha21, mkSamp true 2 2 a22 ha22 ]
    let pS0 := [c2CbdCmd false true (sWs 0), c2EncCmd 3 false false []]
    let pS1 := [c2CbdCmd false true (sWs 1), c2EncCmd 3 false false []]
    let pS2 := [c2CbdCmd false true (sWs 2), c2EncCmd 3 false false []]
    let pR0 := c2InnerProd16Prog true a00 a01 a02 (sHat 0) (sHat 1) (sHat 2) ++
      [c2CbdCmd true true (sWs 3), .polyOp false, c2EncCmd 3 false false []]
    let pR1 := c2InnerProd16Prog true a10 a11 a12 (sHat 0) (sHat 1) (sHat 2) ++
      [c2CbdCmd true true (sWs 4), .polyOp false, c2EncCmd 3 false false []]
    let pR2 := c2InnerProd16Prog true a20 a21 a22 (sHat 0) (sHat 1) (sHat 2) ++
      [c2CbdCmd true true (sWs 5), .polyOp false, c2EncCmd 3 false false []]
    let cmds2 := ((pS0 ++ pS1) ++ pS2) ++ ((pR0 ++ pR1) ++ pR2)
    refine ⟨{ cmds0 := cmds0, cmds1 := cmds1, cmds2 := cmds2 }, ?_⟩
    have hp00 := sampleNTT_props ha00
    have hp01 := sampleNTT_props ha01
    have hp02 := sampleNTT_props ha02
    have hp10 := sampleNTT_props ha10
    have hp11 := sampleNTT_props ha11
    have hp12 := sampleNTT_props ha12
    have hp20 := sampleNTT_props ha20
    have hp21 := sampleNTT_props ha21
    have hp22 := sampleNTT_props ha22
    have hs0 := ntt_cbd_props (prfEta2 sigma (UInt8.ofNat 0))
    have hs1 := ntt_cbd_props (prfEta2 sigma (UInt8.ofNat 1))
    have hs2 := ntt_cbd_props (prfEta2 sigma (UInt8.ofNat 2))
    have hSBlock : ∀ (j : Nat) (s : Fin 392 → BitVec 32), s ⟨4, by decide⟩ = 0x0758#32 →
        let p := [c2CbdCmd false true (sWs j), c2EncCmd 3 false false []]
        let encW := byteEncodeWords 12 (sHat j)
        Core2ProgValid p s ∧ core2ProgOut p s = encW ∧
        wordsLEBytes encW = byteEncode 12 (sHat j) ∧
        core2ProgStack p s ⟨4, by decide⟩ = 0x0758#32 := by
      intro j s hs4
      have hC := c2CbdCmd_sound (buf := false) (doNtt := true)
        (prfEta2_words_len sigma (UInt8.ofNat j)) s hs4
      have hE := c2EncCmd_sound 3 false false [] (fun h => nomatch h) hC.2.2.1
      refine ⟨⟨hC.1, ⟨hE.1, trivial⟩⟩, ?_, ?_, (core2Prog_preserves_slot4 _ s).trans hs4⟩
      · simp only [core2ProgOut, List.append_nil]
        rw [hC.2.1]
        simp only [List.nil_append]
        simpa [core2KindD, show (3 : Fin 4).val = 3 by decide, hC.2.2.2.1, prfEta2_words_bytes,
          sHat] using hE.2.1
      · simpa [core2KindD, show (3 : Fin 4).val = 3 by decide, hC.2.2.2.1, prfEta2_words_bytes,
          sHat] using hE.2.2.1
    have hRowBlock : ∀ (r0 r1 r2 : Poly) (eIdx : Nat) (s : Fin 392 → BitVec 32),
        r0.length = mlkemN → r1.length = mlkemN → r2.length = mlkemN →
        (∀ k < mlkemN, r0.getD k 0 < mlkemQ) → (∀ k < mlkemN, r1.getD k 0 < mlkemQ) →
        (∀ k < mlkemN, r2.getD k 0 < mlkemQ) → s ⟨4, by decide⟩ = 0x0758#32 →
        let p := c2InnerProd16Prog true r0 r1 r2 (sHat 0) (sHat 1) (sHat 2) ++
          [c2CbdCmd true true (sWs eIdx), .polyOp false, c2EncCmd 3 false false []]
        let tP := polyAdd (vecInnerProdNTT [r0, r1, r2] [sHat 0, sHat 1, sHat 2]) (sHat eIdx)
        let encW := byteEncodeWords 12 tP
        Core2ProgValid p s ∧ core2ProgOut p s = encW ∧
        wordsLEBytes encW = byteEncode 12 tP ∧
        core2ProgStack p s ⟨4, by decide⟩ = 0x0758#32 := by
      intro r0 r1 r2 eIdx s hr0L hr1L hr2L hr0 hr1 hr2 hs4
      obtain ⟨hV1, hO1, hC1, hP1, _⟩ :=
        c2InnerProd16Prog_sound true hr0L hr1L hr2L hs0.1 hs1.1 hs2.1
          hr0 hr1 hr2 hs0.2 hs1.2 hs2.2 s
      obtain ⟨s1, hs1⟩ : ∃ x,
          core2ProgStack (c2InnerProd16Prog true r0 r1 r2 (sHat 0) (sHat 1) (sHat 2)) s = x :=
        ⟨_, rfl⟩
      rw [hs1] at hC1 hP1
      have hs1_4 : s1 ⟨4, by decide⟩ = 0x0758#32 := by
        rw [← hs1]; exact (core2Prog_preserves_slot4 _ s).trans hs4
      have hCbd := c2CbdCmd_sound (buf := true) (doNtt := true)
        (prfEta2_words_len sigma (UInt8.ofNat eIdx)) s1 hs1_4
      obtain ⟨s2, hs2⟩ : ∃ x, (c2CbdCmd true true (sWs eIdx)).nextStack s1 0#30 0#30 = x := ⟨_, rfl⟩
      dsimp only [sWs] at hs2
      dsimp only at hCbd
      rw [hs2] at hCbd
      have hs2_4 : s2 ⟨4, by decide⟩ = 0x0758#32 := by
        rw [← hs2]; exact (core2Cmd_preserves_slot4 _ s1).trans hs1_4
      have hPop := c2PolyOpCmd_sound (st := s2) false (hCbd.2.2.2.2.2.1 hC1) hCbd.2.2.1 hs2_4
      obtain ⟨s3, hs3⟩ : ∃ x, (Core2Cmd.polyOp false).nextStack s2 0#30 0#30 = x := ⟨_, rfl⟩
      dsimp only at hPop
      rw [hs3] at hPop
      have hEnc := c2EncCmd_sound (st := s3) 3 false false [] (fun h => nomatch h) hPop.2.2.1
      have hTpEq : c2Poly s3 false =
          polyAdd (vecInnerProdNTT [r0, r1, r2] [sHat 0, sHat 1, sHat 2]) (sHat eIdx) := by
        have hP2 : c2Poly s2 false =
            polyAdd (polyAdd (multiplyNTTs r0 (sHat 0)) (multiplyNTTs r1 (sHat 1)))
              (multiplyNTTs r2 (sHat 2)) := hCbd.2.2.2.2.1.trans hP1
        have hCbdP : c2Poly s2 true = sHat eIdx := by
          have h1 := hCbd.2.2.2.1
          simp only [↓reduceIte, prfEta2_words_bytes] at h1
          exact h1
        rw [hPop.2.2.2.1, hP2, hCbdP, vecInnerProdNTT_three]
        rfl
      have hTail2 := core2Prog_cons_silent (rest := [c2EncCmd 3 false false []])
        hs3 hPop.1 hPop.2.1 ⟨hEnc.1, trivial⟩
      have hTail1 := core2Prog_cons_silent hs2 hCbd.1 hCbd.2.1 hTail2.1
      refine ⟨core2ProgValid_append hV1 (hs1.symm ▸ hTail1.1), ?_, ?_,
        (core2Prog_preserves_slot4 _ s).trans hs4⟩
      · rw [core2ProgOut_append, hO1, List.nil_append, hs1, hTail1.2.1, hTail2.2.1]
        simp only [core2ProgOut, List.append_nil]
        have hE1 := hEnc.2.1
        simp only [Bool.false_eq_true, show (3 : Fin 4).val = 3 by decide, ↓reduceIte, core2KindD,
          hTpEq] at hE1
        exact hE1
      · have hE2 := hEnc.2.2.1
        simp only [show (3 : Fin 4).val = 3 by decide, ↓reduceIte, core2KindD, hTpEq] at hE2
        exact hE2
    obtain ⟨hVs0, hOs0, hBs0, h4s0⟩ := hSBlock 0 (c2BootStack st) (c2BootStack_slot4 st)
    obtain ⟨hVs1, hOs1, hBs1, h4s1⟩ := hSBlock 1 (core2ProgStack pS0 (c2BootStack st)) h4s0
    obtain ⟨hVs2, hOs2, hBs2, h4s2⟩ :=
      hSBlock 2 (core2ProgStack pS1 (core2ProgStack pS0 (c2BootStack st))) h4s1
    obtain ⟨hValS, hStS, hOutSCh⟩ := core2Prog_chain3 hVs0 hVs1 hVs2
    let stS := core2ProgStack ((pS0 ++ pS1) ++ pS2) (c2BootStack st)
    have h4S : stS ⟨4, by decide⟩ = 0x0758#32 := by dsimp only [stS]; rw [hStS]; exact h4s2
    obtain ⟨hVr0, hOr0, hBr0, h4r0⟩ :=
      hRowBlock a00 a01 a02 3 stS hp00.1 hp01.1 hp02.1 hp00.2 hp01.2 hp02.2 h4S
    obtain ⟨hVr1, hOr1, hBr1, h4r1⟩ :=
      hRowBlock a10 a11 a12 4 (core2ProgStack pR0 stS)
        hp10.1 hp11.1 hp12.1 hp10.2 hp11.2 hp12.2 h4r0
    obtain ⟨hVr2, hOr2, hBr2, _⟩ :=
      hRowBlock a20 a21 a22 5 (core2ProgStack pR1 (core2ProgStack pR0 stS))
        hp20.1 hp21.1 hp22.1 hp20.2 hp21.2 hp22.2 h4r1
    obtain ⟨hValR, _, hOutRCh⟩ := core2Prog_chain3 hVr0 hVr1 hVr2
    have hOut2S : core2ProgOut ((pS0 ++ pS1) ++ pS2) (c2BootStack st) =
        byteEncodeWords 12 (sHat 0) ++ byteEncodeWords 12 (sHat 1) ++
          byteEncodeWords 12 (sHat 2) := by
      rw [hOutSCh, hOs0, hOs1, hOs2]
    have hOut2R : core2ProgOut ((pR0 ++ pR1) ++ pR2) stS =
        byteEncodeWords 12
          (polyAdd (vecInnerProdNTT [a00, a01, a02] [sHat 0, sHat 1, sHat 2]) (sHat 3)) ++
        byteEncodeWords 12
          (polyAdd (vecInnerProdNTT [a10, a11, a12] [sHat 0, sHat 1, sHat 2]) (sHat 4)) ++
        byteEncodeWords 12
          (polyAdd (vecInnerProdNTT [a20, a21, a22] [sHat 0, sHat 1, sHat 2]) (sHat 5)) := by
      rw [hOutRCh, hOr0, hOr1, hOr2]
    have hLenS : (core2ProgOut ((pS0 ++ pS1) ++ pS2) (c2BootStack st)).length = 288 := by
      rw [hOut2S]
      simp [byteEncodeWords_length]
    have hLenR : (core2ProgOut ((pR0 ++ pR1) ++ pR2)
        (core2ProgStack ((pS0 ++ pS1) ++ pS2) (c2BootStack st))).length = 288 := by
      rw [hOut2R]
      simp [byteEncodeWords_length]
    have hOut0 :
        wordsLEBytes ((evalKeccakSession cmds0 seed0 0#32 0#32).2.take 8) = rho ∧
        wordsLEBytes ((evalKeccakSession cmds0 seed0 0#32 0#32).2.drop
          ((evalKeccakSession cmds0 seed0 0#32 0#32).2.length - 8)) = sha3_256 ek := by
      have hG := bioSponge_sha3_512 d3 (bytesToWordsLE d3) (wordsEncodeBytes_bytesToWordsLE d3)
      have hH := bioSponge_sha3_256 ek (bytesToWordsLE ek) (wordsEncodeBytes_bytesToWordsLE ek)
      have hGL :
          (bioSqueezeLoop 9 16 (bioAbsorbPad 9 0x06 d3.length (bytesToWordsLE d3))).length = 16 :=
        bioSqueezeLoop_length 9 (by decide) 16 _ (by decide)
      have hHL :
          (bioSqueezeLoop 17 8 (bioAbsorbPad 17 0x06 ek.length (bytesToWordsLE ek))).length = 8 :=
        bioSqueezeLoop_length 17 (by decide) 8 _ (by decide)
      constructor
      · dsimp only [cmds0, cmds0Pre]
        rw [List.cons_append, evalKeccakSession_cons_out]
        dsimp only [evalKeccakCmd]
        rw [List.take_append_of_le_length (by omega)]
        have hT : ∀ ws : List (BitVec 32), ws.length = 16 →
            wordsLEBytes (ws.take 8) = (wordsLEBytes ws).take 32 := fun ws hws => by
          have hsp := List.take_append_drop 8 ws
          conv => rhs; rw [← hsp, wordsLEBytes_append]
          rw [List.take_left' (by rw [wordsLEBytes_length, List.length_take, hws]; decide)]
        rw [hT _ hGL, hG]
      · obtain ⟨s', l', t', hApp⟩ := evalKeccakSession_append_out cmds0Pre [cmdH] seed0 0#32 0#32
        have hTail : (evalKeccakSession [cmdH] s' l' t').2 =
            bioSqueezeLoop 17 8 (bioAbsorbPad 17 0x06 ek.length (bytesToWordsLE ek)) := by
          simp [cmdH, evalKeccakSession, evalKeccakCmd]
        have hDropTail : ∀ (p q : List (BitVec 32)), q.length = 8 →
            (p ++ q).drop ((p ++ q).length - 8) = q := fun p q hq => by
          rw [List.length_append, hq, Nat.add_sub_cancel, List.drop_left]
        dsimp only [cmds0]
        rw [hApp, hTail, hDropTail _ _ hHL, hH]
    have hOut2All : core2ProgOut cmds2 (c2BootStack st) =
        core2ProgOut ((pS0 ++ pS1) ++ pS2) (c2BootStack st) ++
        core2ProgOut ((pR0 ++ pR1) ++ pR2)
          (core2ProgStack ((pS0 ++ pS1) ++ pS2) (c2BootStack st)) :=
      core2ProgOut_append _ _ _
    have hGoal1 : wordsLEBytes ((core2ProgOut cmds2 (c2BootStack st)).drop 288) ++
        wordsLEBytes ((evalKeccakSession cmds0 seed0 0#32 0#32).2.take 8) = ek := by
      rw [hOut2All, ← hLenS, List.drop_left, hOut2R, wordsLEBytes_append, wordsLEBytes_append,
        hBr0, hBr1, hBr2, hOut0.1, ← hkg'.1]
      have hr3 : List.range 3 = [0, 1, 2] := rfl
      simp only [vecAdd, matVecMulNTT, vecNtt, vecByteEncode, mlkemK, hr3,
        List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
        show 3 + 0 = 3 by decide, show 3 + 1 = 4 by decide, show 3 + 2 = 5 by decide,
        sHat, sigma, rho, g, d3]
    have hGoal2 : wordsLEBytes ((core2ProgOut cmds2 (c2BootStack st)).take 288) ++ ek ++
        wordsLEBytes ((evalKeccakSession cmds0 seed0 0#32 0#32).2.drop
          ((evalKeccakSession cmds0 seed0 0#32 0#32).2.length - 8)) ++ z = dk := by
      rw [hOut2All, ← hLenS, List.take_left, hOut2S, wordsLEBytes_append, wordsLEBytes_append,
        hBs0, hBs1, hBs2, hOut0.2, ← hkg'.2, hkg'.1]
      have hr3 : List.range mlkemK = [0, 1, 2] := rfl
      simp only [vecNtt, vecByteEncode, hr3, List.map_cons, List.map_nil, List.getD_cons_zero,
        List.getD_cons_succ, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.append_assoc, sHat, sigma, g, d3]
    exact ⟨core2ProgValid_append hValS hValR, by rw [hOut2All, List.length_append, hLenS, hLenR],
      hGoal1, hGoal2⟩

/-- **FIPS 203 ML-KEM-768 Encaps 3-Core Soundness (`mlkem768_encaps_session_sound`):**
For ANY `(ek, m)` with `mlkem768EncapsInternal ek m = some (ct, ss)`, constructs a valid 3-core
`MlKem768Session2k1p` (using Core 0's live fused `hThenG` opcode 4!) whose Core 0 & Core 2 outputs
match `(ct, ss)` byte-for-byte! -/
theorem mlkem768_encaps_session_sound {ek m ct ss : List UInt8} (hm : m.length = 32)
    (henc : mlkem768EncapsInternal ek m = some (ct, ss))
    (st : Fin 392 → BitVec 32) (seed0 : List (BitVec 32)) :
    ∃ sess : MlKem768Session2k1p,
      let (_, out0) := evalKeccakSession sess.cmds0 seed0 0#32 0#32
      let out2 := core2ProgOut sess.cmds2 (c2BootStack st)
      Core2ProgValid sess.cmds2 (c2BootStack st) ∧
      wordsLEBytes out2 = ct ∧
      wordsLEBytes (out0.take 8) = ss := by
  have henc' := henc
  unfold mlkem768EncapsInternal kpkeEncrypt at henc'
  simp only [hm, bne_self_eq_false, Bool.or_false] at henc'
  have hekL : ek.length = mlkem768EkBytes := by
    by_cases h : ek.length = mlkem768EkBytes
    · exact h
    · have : (ek.length != mlkem768EkBytes) = true := bne_iff_ne.mpr h
      simp [this] at henc'
  simp only [hekL, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at henc'
  let kr := sha3_512 (m ++ sha3_256 ek)
  let r := kr.drop 32
  have hrLen : ((sha3_512 (m ++ sha3_256 ek)).drop 32).length = 32 := by simp [sha3_512_len]
  simp only [hrLen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at henc'
  cases hTDec : vecByteDecode12Checked (ek.take mlkem768DkPkeBytes) with
  | none =>
    rw [hTDec] at henc'
    cases henc'
  | some tHat =>
    rw [hTDec] at henc'
    let rho := ek.drop mlkem768DkPkeBytes
    have hrhoLen : rho.length = 32 := by simp [rho, hekL, mlkem768EkBytes, mlkem768DkPkeBytes]
    cases hMat : expandMatrixA rho with
    | none =>
      have hMat' : expandMatrixA (List.drop mlkem768DkPkeBytes ek) = none := hMat
      simp only [hMat'] at henc'
      cases henc'
    | some matA =>
      have hMat' : expandMatrixA (List.drop mlkem768DkPkeBytes ek) = some matA := hMat
      simp only [hMat', Option.some.injEq, Prod.mk.injEq] at henc'
      obtain ⟨t0, t1, t2, hTEq, ht0L, ht1L, ht2L, ht0, ht1, ht2⟩ :=
        vecByteDecode12Checked_entries hTDec
      obtain ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22,
        ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22, hMatEq⟩ := expandMatrixA_entries hMat
      rw [hTEq, hMatEq] at henc'
      have hp00 := sampleNTT_props ha00
      have hp01 := sampleNTT_props ha01
      have hp02 := sampleNTT_props ha02
      have hp10 := sampleNTT_props ha10
      have hp11 := sampleNTT_props ha11
      have hp12 := sampleNTT_props ha12
      have hp20 := sampleNTT_props ha20
      have hp21 := sampleNTT_props ha21
      have hp22 := sampleNTT_props ha22
      let mh := m ++ sha3_256 ek
      have hmhL : mh.length < 8192 := by simp [mh, hm, sha3_256_len]
      let mkSamp (isC1 : Bool) (b0 b1 : UInt8) (p : Poly) (hp : sampleNTT rho b0 b1 16 = some p) :
          KeccakSessionCmd isC1 :=
        .sampleNTT rho b0 b1 (bytesToWordsLE (rho ++ [b0, b1])) 16 p
          (by simp [hrhoLen]) (wordsEncodeBytes_bytesToWordsLE _) hp 0#30 0#30
      let cmds0 : List (KeccakSessionCmd false) :=
        [ .hThenG rfl (bytesToWordsLE m) ek (bytesToWordsLE ek)
            (by rw [bytesToWordsLE_length, hm]) (by rw [hekL]; decide)
            (wordsEncodeBytes_bytesToWordsLE ek) 0#30 0#30,
          .prfCached 0 0#30 0#30, .prfCached 1 0#30 0#30, .prfCached 2 0#30 0#30,
          .prfCached 6 0#30 0#30,
          mkSamp false 0 0 a00 ha00, mkSamp false 1 0 a01 ha01, mkSamp false 2 0 a02 ha02,
          mkSamp false 0 1 a10 ha10, mkSamp false 1 1 a11 ha11 ]
      let cmds1 : List (KeccakSessionCmd true) :=
        [ .sha3_512 mh (bytesToWordsLE mh) hmhL (wordsEncodeBytes_bytesToWordsLE mh) 0#30 0#30,
          .prfCached 3 0#30 0#30, .prfCached 4 0#30 0#30, .prfCached 5 0#30 0#30,
          mkSamp true 2 1 a12 ha12, mkSamp true 0 2 a20 ha20,
          mkSamp true 1 2 a21 ha21, mkSamp true 2 2 a22 ha22 ]
      let cmds2 := kpkeEncryptC2Prog false [] a00 a01 a02 a10 a11 a12 a20 a21 a22 t0 t1 t2 m r
      have hEncS := kpkeEncryptC2Prog_sound false (ctExp := []) (rand32 := r) hm
        (fun h => nomatch h)
        hp00.1 hp01.1 hp02.1 hp10.1 hp11.1 hp12.1 hp20.1 hp21.1 hp22.1 ht0L ht1L ht2L
        hp00.2 hp01.2 hp02.2 hp10.2 hp11.2 hp12.2 hp20.2 hp21.2 hp22.2 ht0 ht1 ht2
        (c2BootStack st) (c2BootStack_slot4 st)
      refine ⟨{ cmds0 := cmds0, cmds1 := cmds1, cmds2 := cmds2 }, hEncS.1,
        (hEncS.2.1 rfl).trans henc'.1, ?_⟩
      have hHg := (bioHg_eq_sha3_512 (bytesToWordsLE m) (by rw [bytesToWordsLE_length, hm]) ek
        (bytesToWordsLE ek) (wordsEncodeBytes_bytesToWordsLE ek)).2
      rw [wordsLEBytes_bytesToWordsLE_of_mul4 (by omega)] at hHg
      have hLen16 : (laneWords (keccakF1600 (bioHgAbsorbState (bytesToWordsLE m ++
          laneWords (keccakF1600 (bioAbsorbPad 17 0x06 ek.length (bytesToWordsLE ek))) 0 4)))
          0 8).length = 16 := laneWords_length _ 0 8
      rw [List.take_append_of_le_length (by omega)]
      have hT8 : ∀ ws : List (BitVec 32), ws.length = 16 →
          wordsLEBytes (ws.take 8) = (wordsLEBytes ws).take 32 := fun ws hws => by
        have hsp := List.take_append_drop 8 ws
        conv => rhs; rw [← hsp, wordsLEBytes_append]
        rw [List.take_left' (by rw [wordsLEBytes_length, List.length_take, hws]; decide)]
      rw [hT8 _ hLen16, hHg, ← henc'.2]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
