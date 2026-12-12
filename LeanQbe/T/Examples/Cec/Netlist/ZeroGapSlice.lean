/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.ElabAigNative.Cert
public import LeanQbe.T.Examples.Cec.VerilogSpanNative.Cert
public import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
public import LeanQbe.T.Examples.Cec.MulCutNative.Cert
public import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode
public import LeanQbe.T.Examples.Quartz.Backend.ModularFlatten
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Cert
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModSound
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Chip-Agnostic Tier-0 `SizedBytes` Slicing, Framing & Boundary-Bridge Core (`ZeroGapSlice`)

Pure-Lean `<= std3` (`0` Bao1x/ISA/solver/`LeanQbeAttest` imports) utilities shared across
zero-gap whole-chip silicon verification targets (`cram_axi`, `bio_bdma`, ...):

1. `O(1)` wire-parser extraction (`exists_parseCecProb_of_modWordRawOk`,
   `exists_parseElabToMiterMap_of_check`, `elabToMiter_dims_eq`).
2. `SizedBytes` `u32` framing (`u32Sb`, `frameSbList`, `packFramedBytes_eq_sbConcatList`).
3. Kernel-fast GMP `2 ^ k` & `SizedBytes` concatenation (`fastPow2Aux`, `sbConcatFast`,
   `sbConcatListFast`, `encodeModWordFnSizedFast`, `encodeModWordPkgSizedFast`,
   `modWordPkgSb_eq_of_fast`, `modWordPkgSb_eq_of_fnLits`).
4. Direct `Nat` word extraction & depth-bounded divide-and-conquer word-slice verifier
   (`sbWord32`, `sbWord32_eq_rdU32At`, `rdU32At_sbMiddle`, `checkSbWords`, `checkSbWords_sound`).
5. Generic `NativeProc.post` lifters (`modWordRawOk_of_runExecPost`,
   `elabToMiterPost_of_runExecPost`, `verilogSpanPost_of_runExecPost`,
   `mulCutLinkPost_of_runExecPost`, `mulCutPost_of_runExecPost`,
   `maskCoverPost_of_sbList`, `sbTripleToShardEntry`).
6. Fully parameterized `O(1)` `MWW1` and `EMAP` slice-to-boundary bridge lemmas
   (`mwwHdr_of_split_gen`, `mww*_of_slice_gen`, `emap*_of_slice_gen`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice

open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Cec.MulCutNative
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.WordAigNative

public section

/-! ## 1. `O(1)` Wire-Parser Extraction (`<= std3`) -/

/-- Extract `∃ origProb, parseCecProb origBs = some origProb ∧ CecProbLayout origBs origProb`
directly from `ModWordMiterRawOk` in `O(1)` without reducing `origBs` in Lean's kernel (`<= std3`).
-/
theorem exists_parseCecProb_of_modWordRawOk {pkgBs origBs wordWitBs : List UInt8}
    (hRaw : ModWordMiterRawOk pkgBs origBs wordWitBs) :
    ∃ origProb, parseCecProb origBs = some origProb ∧ CecProbLayout origBs origProb := by
  rcases hRaw.1 with ⟨h20, _, hmag, hver, hnodes, hne, hle, hlen⟩
  rcases hRaw.2.1 with ⟨hwf, houtBd⟩
  exact parseCecProb_of_layout h20 hmag hver rfl rfl rfl hnodes hne hle hlen hwf houtBd

/-- Extract `∃ emap, parseElabToMiterMap mapBs = some emap` and its header/array accessors
directly from `checkElabToMiterWire elabBs origBs mapBs = true` in `O(1)` (`<= std3`). -/
theorem exists_parseElabToMiterMap_of_check {elabBs origBs mapBs : List UInt8}
    (hChk : checkElabToMiterWire elabBs origBs mapBs = true) :
    ∃ emap : ElabToMiterMap,
      parseElabToMiterMap mapBs = some emap ∧
      emap.nPi = rdWord mapBs 2 ∧
      emap.nFlop = rdWord mapBs 3 ∧
      emap.nConnPo = rdWord mapBs 4 ∧
      (∀ i < emap.nPi, emap.piMap.getD i 0xFFFFFFFF = rd32At mapBs (4 * (offEmapPi + i))) ∧
      (∀ u < emap.nFlop,
        emap.flopMap.getD u 0 = rd32At mapBs (4 * (offEmapFlop emap.nPi + u))) := by
  unfold checkElabToMiterWire at hChk
  split at hChk; · simp at hChk
  split at hChk; · simp at hChk
  split at hChk; · simp at hChk
  split at hChk; · simp at hChk
  dsimp only at hChk
  split at hChk; · simp at hChk
  split at hChk; · simp at hChk
  split at hChk; · simp at hChk
  rename_i hLenOk _ _ hMapMag _ _ hMapLen
  have hLen24 : ¬ mapBs.length < 24 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hLenOk
    exact hLenOk.2
  have hMagVer : (rdWord mapBs 0 != emapMagic || rdWord mapBs 1 != emapVersion) = false := by
    cases h : (rdWord mapBs 0 != emapMagic || rdWord mapBs 1 != emapVersion) <;> simp_all
  have hTotEq : (mapBs.length != 4 * emapTotalWords (rdWord mapBs 2) (rdWord mapBs 3)
      (rdWord mapBs 4) (rdWord mapBs 5)) = false := by
    simp only [Bool.or_eq_true, not_or] at hMapLen
    cases h : (mapBs.length != 4 * emapTotalWords (rdWord mapBs 2) (rdWord mapBs 3)
      (rdWord mapBs 4) (rdWord mapBs 5)) <;> simp_all
  let nPi := rdWord mapBs 2; let nFlop := rdWord mapBs 3
  let nConnPo := rdWord mapBs 4; let nAnd := rdWord mapBs 5
  let em : ElabToMiterMap :=
    { nPi := nPi, nFlop := nFlop, nConnPo := nConnPo, nAnd := nAnd
    , piMap   := Array.ofFn (n := nPi) fun i => rd32At mapBs (4 * (offEmapPi + i.val))
    , flopMap := Array.ofFn (n := nFlop) fun u => rd32At mapBs (4 * (offEmapFlop nPi + u.val))
    , poMap   := Array.ofFn (n := nConnPo) fun j => rdWord mapBs (offEmapPo nPi nFlop + j.val)
    , gateMap := Array.ofFn (n := nAnd) fun k =>
        rd32At mapBs (4 * (offEmapGate nPi nFlop nConnPo + k.val)) }
  refine ⟨em, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · unfold parseElabToMiterMap
    simp only [hLen24, ↓reduceIte, hMagVer, Bool.false_eq_true, hTotEq]
    rfl
  · intro i hi
    simp only [em, Array.getD, Array.size_ofFn, hi, ↓reduceDIte]
    exact Array.getElem_ofFn (h := by rw [Array.size_ofFn]; exact hi)
  · intro u hu
    simp only [em, Array.getD, Array.size_ofFn, hu, ↓reduceDIte]
    exact Array.getElem_ofFn (h := by rw [Array.size_ofFn]; exact hu)

/-- Extract `w.nPi = emap.nPi ∧ w.nFlop = emap.nFlop` from `checkElabToMiterWire = true`
(`<= std3`). -/
theorem elabToMiter_dims_eq {elabBs origBs mapBs : List UInt8}
    {w : ElabAigWire} {emap : ElabToMiterMap}
    (hElab : parseElabAigWire elabBs = some w)
    (hMap : parseElabToMiterMap mapBs = some emap)
    (hChk : checkElabToMiterWire elabBs origBs mapBs = true) :
    w.nPi = emap.nPi ∧ w.nFlop = emap.nFlop := by
  unfold checkElabToMiterWire at hChk
  split at hChk; · simp at hChk
  split at hChk; · simp at hChk
  split at hChk; · simp at hChk
  split at hChk; · simp at hChk
  dsimp only at hChk
  split at hChk; · simp at hChk
  split at hChk; · simp at hChk
  split at hChk; · simp at hChk
  rename_i hLenOk hElabMag _ hMapMag hElabLen _ hMapLen
  unfold parseElabAigWire at hElab
  unfold parseElabToMiterMap at hMap
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, bne_iff_ne] at hLenOk hElabMag hMapMag
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, bne_iff_ne] at hElabLen hMapLen
  have h1 : ¬ elabBs.length < 32 := hLenOk.1.1
  have h2 : ¬ mapBs.length < 24 := hLenOk.2
  simp only [h1, ↓reduceIte] at hElab
  simp only [h2, ↓reduceIte] at hMap
  split at hElab; · simp at hElab
  split at hElab; · simp at hElab
  split at hMap; · simp at hMap
  split at hMap; · simp at hMap
  simp only [Option.some.injEq] at hElab hMap
  subst hElab hMap
  have hPiEq : rdWord mapBs 2 = rdWord elabBs 3 := Classical.byContradiction hMapLen.1.1.1.2
  have hFlEq : rdWord mapBs 3 = rdWord elabBs 4 := Classical.byContradiction hMapLen.1.1.2
  exact ⟨hPiEq.symm, hFlEq.symm⟩

/-! ## 2. `SizedBytes` `u32` Framing (`<= std3`) -/

/-- `4`-byte little-endian `SizedBytes` header for `u32` framing (`packFramedBytes`). -/
@[expose] def u32Sb (n : Nat) : SizedBytes :=
  ⟨4, (1 <<< 32) + (n &&& 0xFFFFFFFF)⟩

theorem u32Sb_valid (n : Nat) : (u32Sb n).Valid := by
  unfold u32Sb SizedBytes.Valid
  have h1 : (n &&& 0xFFFFFFFF) < 4294967296 := by
    rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  dsimp only
  rw [Nat.shiftRight_eq_div_pow, show 1 <<< 32 = 4294967296 by decide,
    show 2 ^ (8 * 4) = 4294967296 by decide]
  omega

/-- Framing `SizedBytes` list via `sbConcatList` matches `MulCutNative.packFramedBytes` exactly
(`<= std3`). -/
@[expose] def frameSbList : List SizedBytes → List SizedBytes
  | [] => []
  | b :: rest => u32Sb b.len :: b :: frameSbList rest

theorem frameSbList_valid : ∀ (bs : List SizedBytes),
    (∀ b ∈ bs, b.Valid) → ∀ x ∈ frameSbList bs, x.Valid
  | [], _, _, hx => nomatch hx
  | b :: rest, hall, x, hx => by
    simp only [frameSbList, List.mem_cons] at hx
    rcases hx with rfl | hx1
    · exact u32Sb_valid b.len
    · rcases hx1 with rfl | hx'
      · exact hall x List.mem_cons_self
      · exact frameSbList_valid rest (fun y hy => hall y (List.mem_cons_of_mem _ hy)) x hx'

theorem toList_u32Sb {n : Nat} (hn : n < 2 ^ 32) :
    (u32Sb n).toList = u32ToBytesLE (UInt32.ofNat n) := by
  have hMod : (n &&& 0xFFFFFFFF) = n := by
    rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt hn
  have hToNatU : (UInt32.ofNat n).toNat = n := by
    change (BitVec.ofNat 32 n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  unfold SizedBytes.toList u32Sb u32ToBytesLE
  rw [hMod, hToNatU, show 1 <<< 32 = 4294967296 by decide]
  simp only [decodeBytesAux]
  congr 1; · congr 1; omega
  congr 1; · congr 1; omega
  congr 1; · congr 1; omega
  congr 1; · congr 1; omega

theorem packFramedBytes_eq_sbConcatList : ∀ (bs : List SizedBytes),
    (∀ b ∈ bs, b.Valid ∧ b.len < 2 ^ 32) →
    packFramedBytes (bs.map SizedBytes.toList) = (sbConcatList (frameSbList bs)).toList
  | [], _ => rfl
  | b :: rest, hall => by
    have hb := hall b List.mem_cons_self
    have hrest : ∀ y ∈ rest, y.Valid ∧ y.len < 2 ^ 32 :=
      fun y hy => hall y (List.mem_cons_of_mem _ hy)
    have hRestV : (sbConcatList (frameSbList rest)).Valid :=
      sbConcatList_valid _ (frameSbList_valid rest fun y hy => (hrest y hy).1)
    have hTailV : (sbConcat b (sbConcatList (frameSbList rest))).Valid :=
      sbConcat_valid hb.1 hRestV
    have hRec := packFramedBytes_eq_sbConcatList rest hrest
    unfold packFramedBytes at hRec ⊢
    simp only [List.map_cons, List.flatMap_cons, frameSbList, sbConcatList]
    rw [toList_sbConcat (u32Sb_valid b.len) hTailV, toList_sbConcat hb.1 hRestV,
      SizedBytes.toList_length, toList_u32Sb hb.2, List.append_assoc, hRec]

/-! ## 3. Kernel-Fast `2 ^ k`, `SizedBytes` Concatenation & `ModWordPkg` Encoding (`<= std3`) -/

/-- Kernel-fast `2 ^ k` via repeated squaring using GMP `Nat.mul`/`Nat.shiftRight`/`Nat.land`
(avoids `Nat.shiftLeft`'s `O(k)` unary kernel recursion on multi-megabyte offsets). -/
@[expose] def fastPow2Aux : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, k =>
    if k == 0 then 1
    else
      let half := fastPow2Aux fuel (k >>> 1)
      let sq := half * half
      if (k &&& 1) == 1 then sq + sq else sq

theorem fastPow2Aux_eq : ∀ fuel k, k < 2 ^ fuel → fastPow2Aux fuel k = 2 ^ k
  | 0, k, hk => by
    have : k = 0 := by omega
    subst this; rfl
  | fuel + 1, k, hk => by
    unfold fastPow2Aux
    by_cases h0 : k = 0
    · subst h0; simp
    · have h0b : (k == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hHalf : k >>> 1 = k / 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have hHalfLt : k >>> 1 < 2 ^ fuel := by
        rw [hHalf]
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
        omega
      rw [fastPow2Aux_eq fuel (k >>> 1) hHalfLt, hHalf, ← Nat.pow_add]
      have hBit : (k &&& 1) = k % 2 := by
        rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one]
      rw [hBit]
      by_cases hOdd : k % 2 = 1
      · simp only [hOdd, beq_self_eq_true, ↓reduceIte]
        have hEq : 2 ^ (k / 2 + k / 2) + 2 ^ (k / 2 + k / 2) = 2 ^ (k / 2 + k / 2 + 1) := by
          rw [Nat.pow_succ]; omega
        rw [hEq]; congr 1; omega
      · have hEven : k % 2 = 0 := by omega
        simp only [hEven, show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        congr 1; omega

/-- Kernel-fast `sbConcat` using `fastPow2Aux 32` instead of `Nat.shiftLeft`. -/
@[expose] def sbConcatFast (a b : SizedBytes) : SizedBytes :=
  let p := fastPow2Aux 32 (8 * a.len)
  ⟨a.len + b.len, (a.n - p) + b.n * p⟩

/-- Kernel-fast `sbConcatList` using `sbConcatFast`. -/
@[expose] def sbConcatListFast : List SizedBytes → SizedBytes
  | [] => sbEmpty
  | b :: bs => sbConcatFast b (sbConcatListFast bs)

theorem sbConcat_eq_sbConcatFast (a b : SizedBytes)
    (hLen : Nat.blt (8 * a.len) 4294967296 = true) :
    sbConcat a b = sbConcatFast a b := by
  have hLt : 8 * a.len < 2 ^ 32 := by
    have := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hLen)
    omega
  unfold sbConcat sbConcatFast
  rw [fastPow2Aux_eq 32 (8 * a.len) hLt, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul]

theorem sbConcat_eq_of_fast (a b full : SizedBytes)
    (hLen : Nat.blt (8 * a.len) 4294967296 = true)
    (hEq : sbConcatFast a b = full) :
    sbConcat a b = full := by
  rw [sbConcat_eq_sbConcatFast a b hLen, hEq]

theorem sbConcat3_eq_of_fast (a b c full : SizedBytes)
    (hLenA : Nat.blt (8 * a.len) 4294967296 = true)
    (hLenB : Nat.blt (8 * b.len) 4294967296 = true)
    (hEq : sbConcatFast a (sbConcatFast b c) = full) :
    sbConcat a (sbConcat b c) = full := by
  rw [sbConcat_eq_sbConcatFast b c hLenB, sbConcat_eq_sbConcatFast a _ hLenA, hEq]

theorem sbConcatList_eq_sbConcatListFast : ∀ (bs : List SizedBytes),
    bs.all (fun b => Nat.blt (8 * b.len) 4294967296) = true →
    sbConcatList bs = sbConcatListFast bs
  | [], _ => rfl
  | b :: bs, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [sbConcatList, sbConcatListFast]
    rw [sbConcatList_eq_sbConcatListFast bs hall.2, sbConcat_eq_sbConcatFast b _ hall.1]

theorem sbConcatList_eq_of_fast (bs : List SizedBytes) (full : SizedBytes)
    (hLen : bs.all (fun b => Nat.blt (8 * b.len) 4294967296) = true)
    (hEq : sbConcatListFast bs = full) :
    sbConcatList bs = full := by
  rw [sbConcatList_eq_sbConcatListFast bs hLen, hEq]

theorem sbConcat_sbConcatList_eq_of_fast (a : SizedBytes) (bs : List SizedBytes)
    (full : SizedBytes)
    (hLenA : Nat.blt (8 * a.len) 4294967296 = true)
    (hLenBs : bs.all (fun b => Nat.blt (8 * b.len) 4294967296) = true)
    (hEq : sbConcatFast a (sbConcatListFast bs) = full) :
    sbConcat a (sbConcatList bs) = full := by
  rw [sbConcatList_eq_sbConcatListFast bs hLenBs, sbConcat_eq_sbConcatFast a _ hLenA, hEq]

@[expose] def sbListSumLen : List SizedBytes → Nat
  | [] => 0
  | b :: bs => b.len + sbListSumLen bs

@[expose] def sbPairPassFast : List SizedBytes → List SizedBytes
  | [] => []
  | [a] => [a]
  | a :: b :: rest => sbConcatFast a b :: sbPairPassFast rest

@[expose] def sbConcatBalancedAuxFast : Nat → List SizedBytes → SizedBytes
  | _, [] => sbEmpty
  | _, [a] => a
  | 0, a :: rest => sbConcatFast a (sbConcatListFast rest)
  | d + 1, xs => sbConcatBalancedAuxFast d (sbPairPassFast xs)

/-- Canonical `W2AG` v1 `12`-byte package header as a `SizedBytes` (definitionally equal to
`QuartzWordCerts.encodeModWordPkgHdrSized`). -/
@[expose] def encodeModWordPkgHdrSized (nFns : Nat) : SizedBytes :=
  ⟨12, packWordsRev 1 [nFns, w2agVersion.toNat, w2agMagic.toNat]⟩

/-- Canonical `W2AG` v1 package `SizedBytes` (definitionally equal to
`QuartzWordCerts.encodeModWordPkgSized`). -/
@[expose] def encodeModWordPkgSized (pkg : ModWordPkg) : SizedBytes :=
  sbConcat (encodeModWordPkgHdrSized pkg.fns.size)
    (sbConcatList (pkg.fns.toList.map encodeModWordFnSized))

@[expose] def encodeModWordFnSizedFast (f : ModWordFn) : SizedBytes :=
  let hdr : SizedBytes :=
    ⟨16, packWordsRev 1 ([f.stmts.size, f.outSlot, f.outW, f.inW].map (· &&& 0xFFFFFFFF))⟩
  sbConcatFast hdr (sbConcatBalancedAuxFast 20 (f.stmts.toList.map encodeModWordOpSized))

@[expose] def encodeModWordPkgSizedFast (pkg : ModWordPkg) : SizedBytes :=
  sbConcatFast (encodeModWordPkgHdrSized pkg.fns.size)
    (sbConcatListFast (pkg.fns.toList.map encodeModWordFnSizedFast))

private theorem blt_of_lt_u32 {n : Nat} (h : n < 4294967296) : Nat.blt n 4294967296 = true := by
  simp [Nat.blt, Nat.ble_eq]; omega

private theorem sbPairPass_eq_fast : ∀ (xs : List SizedBytes),
    8 * sbListSumLen xs < 4294967296 →
    sbPairPass xs = sbPairPassFast xs ∧ sbListSumLen (sbPairPassFast xs) = sbListSumLen xs
  | [], _ => ⟨rfl, rfl⟩
  | [_], _ => ⟨rfl, rfl⟩
  | a :: b :: rest, hSum => by
    simp only [sbListSumLen] at hSum
    have hRest := sbPairPass_eq_fast rest (by omega)
    have hA : Nat.blt (8 * a.len) 4294967296 = true := blt_of_lt_u32 (by omega)
    simp only [sbPairPass, sbPairPassFast, sbListSumLen]
    exact ⟨by rw [sbConcat_eq_sbConcatFast a b hA, hRest.1],
      by simp only [sbConcatFast]; rw [hRest.2]; omega⟩

private theorem sbConcatList_eq_fast_of_sum : ∀ (xs : List SizedBytes),
    8 * sbListSumLen xs < 4294967296 → sbConcatList xs = sbConcatListFast xs
  | [], _ => rfl
  | b :: rest, hSum => by
    simp only [sbListSumLen] at hSum
    simp only [sbConcatList, sbConcatListFast]
    rw [sbConcatList_eq_fast_of_sum rest (by omega),
      sbConcat_eq_sbConcatFast b _ (blt_of_lt_u32 (by omega))]

private theorem sbConcatBalancedAux_eq_fast : ∀ (d : Nat) (xs : List SizedBytes),
    8 * sbListSumLen xs < 4294967296 →
    sbConcatBalancedAux d xs = sbConcatBalancedAuxFast d xs
  | _, [], _ => by simp [sbConcatBalancedAux, sbConcatBalancedAuxFast]
  | _, [_], _ => by simp [sbConcatBalancedAux, sbConcatBalancedAuxFast]
  | 0, a :: b :: rest, hSum => by
    simp only [sbListSumLen] at hSum
    simp only [sbConcatBalancedAux, sbConcatBalancedAuxFast]
    rw [sbConcatList_eq_fast_of_sum (b :: rest) (by simp [sbListSumLen]; omega),
      sbConcat_eq_sbConcatFast a _ (blt_of_lt_u32 (by omega))]
  | d + 1, a :: b :: rest, hSum => by
    have hP := sbPairPass_eq_fast (a :: b :: rest) hSum
    simp only [sbConcatBalancedAux, sbConcatBalancedAuxFast]
    rw [hP.1, sbConcatBalancedAux_eq_fast d _ (by rw [hP.2]; exact hSum)]

private theorem sbPairPassFast_sumLen : ∀ (ys : List SizedBytes),
    sbListSumLen (sbPairPassFast ys) = sbListSumLen ys
  | [] => rfl
  | [_] => rfl
  | x :: y :: zs => by
    simp only [sbPairPassFast, sbConcatFast, sbListSumLen, sbPairPassFast_sumLen zs]; omega

private theorem sbConcatListFast_len : ∀ (xs : List SizedBytes),
    (sbConcatListFast xs).len = sbListSumLen xs
  | [] => rfl
  | b :: bs => by simp [sbConcatListFast, sbConcatFast, sbListSumLen, sbConcatListFast_len bs]

private theorem sbConcatBalancedAuxFast_len : ∀ (d : Nat) (xs : List SizedBytes),
    (sbConcatBalancedAuxFast d xs).len = sbListSumLen xs
  | _, [] => by simp [sbConcatBalancedAuxFast, sbEmpty, sbListSumLen]
  | _, [a] => by simp [sbConcatBalancedAuxFast, sbListSumLen]
  | 0, a :: b :: rest => by
    simp [sbConcatBalancedAuxFast, sbConcatFast, sbListSumLen, sbConcatListFast_len]
  | d + 1, a :: b :: rest => by
    simp [sbConcatBalancedAuxFast, sbConcatBalancedAuxFast_len d _, sbPairPassFast_sumLen]

private theorem encodeModWordFnSized_eq_fast (f : ModWordFn)
    (hLen : 8 * (encodeModWordFnSizedFast f).len < 4294967296) :
    encodeModWordFnSized f = encodeModWordFnSizedFast f := by
  have hSum : 8 * sbListSumLen (f.stmts.toList.map encodeModWordOpSized) < 4294967296 := by
    simp only [encodeModWordFnSizedFast, sbConcatFast, sbConcatBalancedAuxFast_len] at hLen
    omega
  unfold encodeModWordFnSized encodeModWordFnSizedFast
  rw [sbConcatBalancedAux_eq_fast 20 _ hSum,
    sbConcat_eq_sbConcatFast _ _ (blt_of_lt_u32 (by simp))]

private theorem map_encodeModWordFnSized_eq_fast : ∀ (fs : List ModWordFn),
    8 * sbListSumLen (fs.map encodeModWordFnSizedFast) < 4294967296 →
    fs.map encodeModWordFnSized = fs.map encodeModWordFnSizedFast
  | [], _ => rfl
  | f :: fs, hSum => by
    simp only [List.map_cons, sbListSumLen] at hSum ⊢
    rw [encodeModWordFnSized_eq_fast f (by omega),
      map_encodeModWordFnSized_eq_fast fs (by omega)]

/-- Generic `O(1)` kernel equivalence between a `SizedBytes` literal `pkgSb` and
`encodeModWordPkgSized pkg` via `encodeModWordPkgSizedFast` (`<= std3`). -/
theorem modWordPkgSb_eq_of_fast (pkg : ModWordPkg) (pkgSb : SizedBytes)
    (hLen : Nat.blt (8 * pkgSb.len) 4294967296 = true)
    (hEq : encodeModWordPkgSizedFast pkg = pkgSb) :
    pkgSb = encodeModWordPkgSized pkg := by
  have hLt : 8 * (encodeModWordPkgSizedFast pkg).len < 4294967296 := by
    rw [hEq]
    have := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hLen)
    omega
  have hSum : 8 * sbListSumLen (pkg.fns.toList.map encodeModWordFnSizedFast) < 4294967296 := by
    simp only [encodeModWordPkgSizedFast, sbConcatFast, sbConcatListFast_len] at hLt
    omega
  rw [← hEq]
  unfold encodeModWordPkgSized encodeModWordPkgSizedFast
  rw [map_encodeModWordFnSized_eq_fast _ hSum, sbConcatList_eq_fast_of_sum _ hSum,
    sbConcat_eq_sbConcatFast _ _ (blt_of_lt_u32 (by simp [encodeModWordPkgHdrSized]))]

theorem list_cons_eq {α : Type} {x y : α} {xs ys : List α}
    (h1 : x = y) (h2 : xs = ys) : x :: xs = y :: ys := by rw [h1, h2]

/-- Generic per-function-literal `ModWordPkg` `SizedBytes` equality theorem (`<= std3`). -/
theorem modWordPkgSb_eq_of_fnLits (pkg : ModWordPkg) (pkgSb : SizedBytes)
    (fnLits : List SizedBytes)
    (hLen : Nat.blt (8 * pkgSb.len) 4294967296 = true)
    (hMap : pkg.fns.toList.map encodeModWordFnSizedFast = fnLits)
    (hConcat : sbConcatFast (encodeModWordPkgHdrSized pkg.fns.size)
      (sbConcatListFast fnLits) = pkgSb) :
    pkgSb = encodeModWordPkgSized pkg := by
  apply modWordPkgSb_eq_of_fast pkg pkgSb hLen
  unfold encodeModWordPkgSizedFast
  rw [hMap, hConcat]

/-! ## 4. Direct `Nat` Word Extraction & Divide-and-Conquer Word-Slice Checker (`<= std3`) -/

/-- Direct `Nat` word extraction from a `SizedBytes` (`rdU32At sb.toList (4 * k)` without
materializing `sb.toList` in Lean's kernel, `<= std3`). -/
@[expose] def sbWord32 (sb : SizedBytes) (k : Nat) : UInt32 :=
  UInt32.ofNat ((sb.n >>> (32 * k)) &&& 0xFFFFFFFF)

private theorem decodeBytesAux_getElem : ∀ (i n len : Nat) (hi : i < len),
    (decodeBytesAux n len)[i]'(by rw [decodeBytesAux_length]; exact hi) =
      UInt8.ofNat ((n / 2 ^ (8 * i)) % 256)
  | 0, n, len + 1, _ => by simp [decodeBytesAux]
  | i + 1, n, len + 1, hi => by
    simp only [decodeBytesAux, List.getElem_cons_succ]
    rw [decodeBytesAux_getElem i (n / 256) len (by omega), Nat.div_div_eq_div_mul]
    have hPow : 256 * 2 ^ (8 * i) = 2 ^ (8 * (i + 1)) := by
      rw [show 256 = 2 ^ 8 by decide, ← Nat.pow_add]; congr 1; omega
    rw [hPow]

theorem sbWord32_eq_rdU32At (sb : SizedBytes) {k : Nat} (hk : 4 * k + 4 ≤ sb.len) :
    rdU32At sb.toList (4 * k) = sbWord32 sb k := by
  have hLen : 4 * k + 4 ≤ (decodeBytesAux sb.n sb.len).length := by
    rw [decodeBytesAux_length]; exact hk
  unfold rdU32At SizedBytes.toList sbWord32
  simp only [hLen, ↓reduceDIte]
  rw [decodeBytesAux_getElem (4 * k) sb.n sb.len (by omega),
      decodeBytesAux_getElem (4 * k + 1) sb.n sb.len (by omega),
      decodeBytesAux_getElem (4 * k + 2) sb.n sb.len (by omega),
      decodeBytesAux_getElem (4 * k + 3) sb.n sb.len (by omega)]
  have hsh : sb.n >>> (32 * k) = sb.n / 2 ^ (32 * k) := Nat.shiftRight_eq_div_pow _ _
  rw [hsh, show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  let x := sb.n / 2 ^ (32 * k)
  have h0 : sb.n / 2 ^ (8 * (4 * k)) = x := by dsimp [x]; congr 2; omega
  have h1 : sb.n / 2 ^ (8 * (4 * k + 1)) = x / 256 := by
    dsimp [x]; rw [show 8 * (4 * k + 1) = 32 * k + 8 by omega, Nat.pow_add,
      ← Nat.div_div_eq_div_mul]
  have h2 : sb.n / 2 ^ (8 * (4 * k + 2)) = x / 65536 := by
    dsimp [x]; rw [show 8 * (4 * k + 2) = 32 * k + 16 by omega, Nat.pow_add,
      ← Nat.div_div_eq_div_mul]
  have h3 : sb.n / 2 ^ (8 * (4 * k + 3)) = x / 16777216 := by
    dsimp [x]; rw [show 8 * (4 * k + 3) = 32 * k + 24 by omega, Nat.pow_add,
      ← Nat.div_div_eq_div_mul]
  rw [h0, h1, h2, h3]
  have hU8N : ∀ m, (UInt8.ofNat (m % 256)).toNat = m % 256 := by
    intro m; change (BitVec.ofNat 8 (m % 256)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_mod]
  have hb : ∀ (v : Nat),
      (UInt8.ofNat (v % 256)).toUInt32 ||| ((UInt8.ofNat ((v / 256) % 256)).toUInt32 <<< 8) |||
      ((UInt8.ofNat ((v / 65536) % 256)).toUInt32 <<< 16) |||
      ((UInt8.ofNat ((v / 16777216) % 256)).toUInt32 <<< 24) =
      UInt32.ofNat (v % 2 ^ 32) := by
    intro v
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((UInt8.ofNat (v % 256)).toUInt32 |||
      ((UInt8.ofNat ((v / 256) % 256)).toUInt32 <<< 8) |||
      ((UInt8.ofNat ((v / 65536) % 256)).toUInt32 <<< 16) |||
      ((UInt8.ofNat ((v / 16777216) % 256)).toUInt32 <<< 24)).toNat =
      (UInt32.ofNat (v % 2 ^ 32)).toNat
    apply Nat.eq_of_testBit_eq
    intro b
    have hMod32 : ∀ a, (UInt32.ofNat a).toNat = a % 2 ^ 32 := by
      intro a; change (BitVec.ofNat 32 a).toNat = _; rw [BitVec.toNat_ofNat]
    rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or,
      UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft,
      UInt8.toNat_toUInt32, UInt8.toNat_toUInt32, UInt8.toNat_toUInt32, UInt8.toNat_toUInt32,
      hU8N, hU8N, hU8N, hU8N, hMod32,
      show (8 : UInt32).toNat % 32 = 8 from rfl, show (16 : UInt32).toNat % 32 = 16 from rfl,
      show (24 : UInt32).toNat % 32 = 24 from rfl]
    simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
      show (256 : Nat) = 2 ^ 8 by decide, show (65536 : Nat) = 2 ^ 16 by decide,
      show (16777216 : Nat) = 2 ^ 24 by decide, Nat.testBit_div_two_pow]
    by_cases h32 : b < 32
    · have hlt8 : b < 8 ∨ (8 ≤ b ∧ b < 16) ∨ (16 ≤ b ∧ b < 24) ∨ (24 ≤ b ∧ b < 32) := by omega
      rcases hlt8 with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · simp [h, h32, show ¬ (8 ≤ b) by omega, show ¬ (16 ≤ b) by omega, show ¬ (24 ≤ b) by omega]
      · simp [h, h32, show ¬ (b < 8) by omega, show b - 8 < 8 by omega, show ¬ (16 ≤ b) by omega,
          show ¬ (24 ≤ b) by omega]
      · simp [h, h32, show ¬ (b < 8) by omega, show ¬ (b - 8 < 8) by omega,
          show b - 16 < 8 by omega, show ¬ (24 ≤ b) by omega]
      · simp [h, h32, show ¬ (b < 8) by omega, show ¬ (b - 8 < 8) by omega,
          show ¬ (b - 16 < 8) by omega, show b - 24 < 8 by omega]
    · simp [h32, show ¬ (b < 8) by omega, show ¬ (b - 8 < 8) by omega,
        show ¬ (b - 16 < 8) by omega, show ¬ (b - 24 < 8) by omega]
  exact hb x

theorem rd32At_eq_rdU32At {bs : List UInt8} {off : Nat} (h : off + 4 ≤ bs.length) :
    rd32At bs off = rdU32At bs off := by
  unfold rd32At rdU32At
  simp only [h, ↓reduceDIte, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : off < bs.length),
    List.getElem?_eq_getElem (by omega : off + 1 < bs.length),
    List.getElem?_eq_getElem (by omega : off + 2 < bs.length),
    List.getElem?_eq_getElem (by omega : off + 3 < bs.length), Option.getD_some]

theorem rdU32At_sbConcat_left {a b ab : SizedBytes} {off : Nat}
    (ha : a.Valid) (hb : b.Valid) (hEq : sbConcat a b = ab) (hoff : off + 4 ≤ a.len) :
    rdU32At ab.toList off = rdU32At a.toList off := by
  rw [← hEq, toList_sbConcat ha hb,
    rdU32At_append_left (by rw [SizedBytes.toList_length]; exact hoff)]

theorem rdU32At_sbConcat_right {a b ab : SizedBytes} {off : Nat}
    (ha : a.Valid) (hb : b.Valid) (hEq : sbConcat a b = ab) (hoff : off + 4 ≤ b.len) :
    rdU32At ab.toList (a.len + off) = rdU32At b.toList off := by
  rw [← hEq, toList_sbConcat ha hb, ← SizedBytes.toList_length a,
    rdU32At_append_right (by rw [SizedBytes.toList_length]; exact hoff)]

/-- Extract a word from a middle slice `midSb` inside `sbConcat preSb (sbConcat midSb postSb)`
(`<= std3`). -/
theorem rdU32At_sbMiddle {preSb midSb postSb fullSb : SizedBytes} {k : Nat}
    (hPre : preSb.Valid) (hMid : midSb.Valid) (hPost : postSb.Valid)
    (hSplit : sbConcat preSb (sbConcat midSb postSb) = fullSb)
    (hk : 4 * k + 4 ≤ midSb.len) :
    rdU32At fullSb.toList (preSb.len + 4 * k) = sbWord32 midSb k := by
  have hMP : (sbConcat midSb postSb).Valid := sbConcat_valid hMid hPost
  have h1 := rdU32At_sbConcat_right hPre hMP hSplit (off := 4 * k)
    (by simp only [sbConcat]; omega)
  have h2 := rdU32At_sbConcat_left hMid hPost rfl hk
  rw [h1, h2, sbWord32_eq_rdU32At midSb hk]

/-- Variant of `rdU32At_sbMiddle` for `k = 0` whose LHS offset is an explicit `off`
(avoids unfolding `rdU32At fullSb.toList` when matching against `off` in kernel `isDefEq`). -/
theorem rdU32At_sbMiddle0 (preSb midSb postSb fullSb : SizedBytes) (off : Nat)
    (hPre : preSb.Valid) (hMid : midSb.Valid) (hPost : postSb.Valid)
    (hSplit : sbConcat preSb (sbConcat midSb postSb) = fullSb)
    (hOff : preSb.len = off) (hLen : 4 ≤ midSb.len) :
    rdU32At fullSb.toList off = sbWord32 midSb 0 := by
  subst hOff
  simpa using rdU32At_sbMiddle hPre hMid hPost hSplit (k := 0) (by omega)

/-- Structural linear fallback for `checkNatWordsTree` when depth fuel `d = 0` (`<= std3`,
zero `WellFounded.fix`). -/
@[expose] def checkNatWordsLinear (pred : Nat → UInt32 → Bool) :
    Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | lo, rem + 1, v =>
    pred lo (UInt32.ofNat (v &&& 0xFFFFFFFF)) &&
      checkNatWordsLinear pred (lo + 1) rem (v >>> 32)

/-- Structural depth-bounded divide-and-conquer `Nat` word-slice checker (`d = 16` handles up to
`65,536` `u32` words using pure GMP `Nat.shiftRight`/`Nat.land` with recursion depth `≤ 16` and
zero `WellFounded.fix` / `Nat.shiftLeft`, `<= std3`). -/
@[expose] def checkNatWordsTree (pred : Nat → UInt32 → Bool) :
    Nat → Nat → Nat → Nat → Bool
  | _, _, 0, _ => true
  | 0, lo, len, v => checkNatWordsLinear pred lo len v
  | d + 1, lo, len, v =>
    match Nat.ble len 1 with
    | true => pred lo (UInt32.ofNat (Nat.land v 0xFFFFFFFF))
    | false =>
      let half := Nat.div len 2
      match checkNatWordsTree pred d lo half v with
      | false => false
      | true =>
        checkNatWordsTree pred d (Nat.add lo half) (Nat.sub len half)
          (Nat.shiftRight v (Nat.mul 32 half))

/-- Balanced divide-and-conquer `Nat` checker verifying every `u32` word in `sb[lo .. lo + len)`
satisfies `pred k word = true` in GMP `Nat.shiftRight`/`Nat.land` (`<= std3`, depth `≤ 16`). -/
@[expose] def checkSbWords (sb : SizedBytes) (pred : Nat → UInt32 → Bool)
    (lo len : Nat) : Bool :=
  checkNatWordsTree pred 16 lo len (Nat.shiftRight sb.n (Nat.mul 32 lo))

private theorem nat_shiftRight_32_step (v i : Nat) :
    (v >>> 32) >>> (32 * i) = v >>> (32 * (i + 1)) := by
  apply Nat.eq_of_testBit_eq; intro b
  simp only [Nat.testBit_shiftRight]
  congr 1; omega

private theorem checkNatWordsLinear_sound (pred : Nat → UInt32 → Bool) :
    ∀ (len lo v : Nat), checkNatWordsLinear pred lo len v = true →
      ∀ i < len, pred (lo + i) (UInt32.ofNat ((v >>> (32 * i)) &&& 0xFFFFFFFF)) = true
  | 0, _, _, _, _, hi => by omega
  | rem + 1, lo, v, h, 0, _ => by
    unfold checkNatWordsLinear at h
    simp only [Bool.and_eq_true] at h
    simpa using h.1
  | rem + 1, lo, v, h, j + 1, hj => by
    unfold checkNatWordsLinear at h
    simp only [Bool.and_eq_true] at h
    have ih := checkNatWordsLinear_sound pred rem (lo + 1) (v >>> 32) h.2 j (by omega)
    rw [nat_shiftRight_32_step] at ih
    simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih

private theorem checkNatWordsTree_sound (pred : Nat → UInt32 → Bool) :
    ∀ (d len lo v : Nat), checkNatWordsTree pred d lo len v = true →
      ∀ i < len, pred (lo + i) (UInt32.ofNat ((v >>> (32 * i)) &&& 0xFFFFFFFF)) = true
  | _, 0, _, _, _, _, hi => by omega
  | 0, len + 1, lo, v, h, i, hi => checkNatWordsLinear_sound pred (len + 1) lo v h i hi
  | d + 1, len + 1, lo, v, h, i, hi => by
    simp only [checkNatWordsTree] at h
    cases hBle : Nat.ble (len + 1) 1 with
    | true =>
      have h1 : len + 1 ≤ 1 := Nat.le_of_ble_eq_true hBle
      have hi0 : i = 0 := by omega
      subst hi0; rw [hBle] at h; simpa using h
    | false =>
      rw [hBle] at h; dsimp only at h
      cases hL : checkNatWordsTree pred d lo (Nat.div (len + 1) 2) v with
      | false => rw [hL] at h; cases h
      | true =>
        rw [hL] at h; dsimp only at h
        let half := Nat.div (len + 1) 2
        by_cases hlt : i < half
        · exact checkNatWordsTree_sound pred d half lo v hL i hlt
        · have ih := checkNatWordsTree_sound pred d (len + 1 - half) (lo + half)
            (v >>> (32 * half)) h (i - half) (by omega)
          have hSh : (v >>> (32 * half)) >>> (32 * (i - half)) = v >>> (32 * i) := by
            apply Nat.eq_of_testBit_eq; intro b
            simp only [Nat.testBit_shiftRight]; congr 1; omega
          have hIdx : lo + half + (i - half) = lo + i := by omega
          rwa [hSh, hIdx] at ih

theorem checkSbWords_sound (sb : SizedBytes) (pred : Nat → UInt32 → Bool)
    (len lo : Nat) (h : checkSbWords sb pred lo len = true) :
    ∀ k, lo ≤ k → k < lo + len → pred k (sbWord32 sb k) = true := by
  intro k hk1 hk2
  have ih := checkNatWordsTree_sound pred 16 len lo (sb.n >>> (32 * lo)) h (k - lo) (by omega)
  have hSh : (sb.n >>> (32 * lo)) >>> (32 * (k - lo)) = sb.n >>> (32 * k) := by
    apply Nat.eq_of_testBit_eq; intro b
    simp only [Nat.testBit_shiftRight]; congr 1; omega
  have hIdx : lo + (k - lo) = k := by omega
  rw [hSh, hIdx] at ih
  exact ih

/-! ## 5. Generic Native Postcondition Lifters & `SizedBytes` Shard Helpers (`<= std3`) -/

/-- Project a `(subSb, origIdxSb, outIdxsSb)` `SizedBytes` triple to `NativeShardEntry`. -/
@[expose] def sbTripleToShardEntry (t : SizedBytes × SizedBytes × SizedBytes) :
    NativeShardEntry where
  subBs := t.1.toList
  origIdxBs := t.2.1.toList
  outIdxsBs := t.2.2.toList

/-- Lift `modWordToMiterCheckProc` (`rc = 1#64`) `runExec` postcondition to `ModWordMiterRawOk`
(`<= std3`). -/
theorem modWordRawOk_of_runExecPost {pkgSb origSb witSb : SizedBytes} {outs : NativeOutputs}
    (hPost : NativeProc.post modWordToMiterCheckProc (sizedInputs #[pkgSb, origSb, witSb])
      (NativeObs.mk 1#64 outs)) :
    ModWordMiterRawOk pkgSb.toList origSb.toList witSb.toList := by
  have h : modWordToMiterPost #[pkgSb.toList, origSb.toList, witSb.toList]
      (NativeObs.mk 1#64 outs) := by
    simpa [modWordToMiterCheckProc, sizedInputs] using hPost
  exact modWordMiterRawOk_of_post h rfl

theorem elabToMiterPost_of_runExecPost {elabSb origSb emapSb : SizedBytes} {outs : NativeOutputs}
    (hPost : NativeProc.post elabToMiterCheckProc (sizedInputs #[elabSb, origSb, emapSb])
      (NativeObs.mk 1#64 outs)) :
    elabToMiterPost #[elabSb.toList, origSb.toList, emapSb.toList] (NativeObs.mk 1#64 outs) := by
  simpa [elabToMiterCheckProc, sizedInputs] using hPost

theorem verilogSpanPost_of_runExecPost {nlSb elabSb vspSb : SizedBytes} {outs : NativeOutputs}
    (hPost : NativeProc.post verilogSpanCheckProc (sizedInputs #[nlSb, elabSb, vspSb])
      (NativeObs.mk 1#64 outs)) :
    verilogSpanPost #[nlSb.toList, elabSb.toList, vspSb.toList] (NativeObs.mk 1#64 outs) := by
  simpa [verilogSpanCheckProc, sizedInputs] using hPost

theorem mulCutLinkPost_of_runExecPost {cutsSb lanesSb witSb : SizedBytes} {outs : NativeOutputs}
    (hPost : NativeProc.post mulCutLinkCheckProc (sizedInputs #[cutsSb, lanesSb, witSb])
      (NativeObs.mk 1#64 outs)) :
    mulCutLinkPost #[cutsSb.toList, lanesSb.toList, witSb.toList] (NativeObs.mk 1#64 outs) := by
  simpa [mulCutLinkCheckProc, sizedInputs] using hPost

theorem mulCutPost_of_runExecPost {cutSb : SizedBytes} {cutBs : List UInt8}
    {outs : NativeOutputs}
    (h0 : cutSb.toList = cutBs)
    (hPost : NativeProc.post aigCutSubstCheckProc (sizedInputs #[cutSb])
      (NativeObs.mk 1#64 outs)) :
    mulCutPost #[cutBs] (NativeObs.mk 1#64 outs) := by
  have h : mulCutPost #[cutSb.toList] (NativeObs.mk 1#64 outs) := by
    simpa [aigCutSubstCheckProc, sizedInputs] using hPost
  rwa [h0] at h

theorem maskCoverPost_of_sbList {covCap : Nat}
    {origSb origHdr20Sb origBodySb coverSb : SizedBytes}
    {origProb : CecProb} {outs : NativeOutputs}
    (origOutCount totalEnt : Nat)
    (outIdxsSbs : List SizedBytes)
    (hOrigHdrV : origHdr20Sb.Valid) (hOrigBodyV : origBodySb.Valid)
    (hOrigSplit : sbConcat origHdr20Sb origBodySb = origSb)
    (hOrigHdrLen : 20 ≤ origHdr20Sb.len)
    (hOrigOutEq : (rdU32At origHdr20Sb.toList 16).toNat = origOutCount)
    (hOrigParse : parseCecProb origSb.toList = some origProb)
    (hOutValid : ∀ b ∈ outIdxsSbs, b.Valid)
    (hEntEq : (sbConcatList outIdxsSbs).len / 4 = totalEnt)
    (hCovSplit : sbConcat (SizedBytes.ofList (encodeCoverHdr origOutCount totalEnt))
      (sbConcatList outIdxsSbs) = coverSb)
    (hPost : NativeProc.post (maskCoverProc covCap) (sizedInputs #[coverSb])
      (NativeObs.mk 1#64 outs)) :
    maskCoverPost
      #[encodeCoverHdr origProb.outs.length
          ((outIdxsSbs.map SizedBytes.toList).flatten.length / 4) ++
        (outIdxsSbs.map SizedBytes.toList).flatten]
      (NativeObs.mk 1#64 outs) := by
  have hLay := parseCecProb_layout hOrigParse
  have hOrigList : origSb.toList = origHdr20Sb.toList ++ origBodySb.toList := by
    rw [← hOrigSplit, toList_sbConcat hOrigHdrV hOrigBodyV]
  have hNOut : origProb.outs.length = origOutCount := by
    rw [← hLay.nOut_eq, hOrigList,
        rdU32At_append_left (by rw [SizedBytes.toList_length]; omega), hOrigOutEq]
  have hFlat : (sbConcatList outIdxsSbs).toList =
      (outIdxsSbs.map SizedBytes.toList).flatten :=
    toList_sbConcatList outIdxsSbs hOutValid
  have hNEnt : (outIdxsSbs.map SizedBytes.toList).flatten.length / 4 = totalEnt := by
    rw [← hFlat, SizedBytes.toList_length, hEntEq]
  have hCovList : coverSb.toList =
      encodeCoverHdr origOutCount totalEnt ++ (outIdxsSbs.map SizedBytes.toList).flatten := by
    rw [← hCovSplit, toList_sbConcat (SizedBytes.ofList_valid _)
          (sbConcatList_valid outIdxsSbs hOutValid),
        SizedBytes.toList_ofList, hFlat]
  have hPost' : maskCoverPost #[coverSb.toList] (NativeObs.mk 1#64 outs) := by
    simpa [maskCoverProc, sizedInputs] using hPost
  rw [hNOut, hNEnt, ← hCovList]
  exact hPost'

/-! ## 6. Parameterized `O(1)` `SizedBytes` Slice-to-Boundary Bridge Lemmas (`<= std3`) -/

theorem mwwHdr_of_split_gen {nConnPo stateSz outSz : Nat}
    {hdr40Sb restSb wordWitSb : SizedBytes}
    (hV1 : hdr40Sb.Valid) (hV2 : restSb.Valid) (hSp : sbConcat hdr40Sb restSb = wordWitSb)
    (hLen : 40 ≤ hdr40Sb.len)
    (h24 : (rdU32At hdr40Sb.toList 24).toNat = nConnPo)
    (h28 : (rdU32At hdr40Sb.toList 28).toNat = stateSz)
    (h32 : (rdU32At hdr40Sb.toList 32).toNat = stateSz)
    (h36 : (rdU32At hdr40Sb.toList 36).toNat = outSz) :
    (rdU32At wordWitSb.toList 24).toNat = nConnPo ∧
    (rdU32At wordWitSb.toList 28).toNat = stateSz ∧
    (rdU32At wordWitSb.toList 32).toNat = stateSz ∧
    (rdU32At wordWitSb.toList 36).toNat = outSz := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rdU32At_sbConcat_left hV1 hV2 hSp (by omega)]; exact h24
  · rw [rdU32At_sbConcat_left hV1 hV2 hSp (by omega)]; exact h28
  · rw [rdU32At_sbConcat_left hV1 hV2 hSp (by omega)]; exact h32
  · rw [rdU32At_sbConcat_left hV1 hV2 hSp (by omega)]; exact h36

theorem mwwPiOff_of_words {wordWitSb : SizedBytes}
    {nFns nFr nSl rootFrOff4 rootBase rootSlOff rootInLitOff preLen : Nat}
    (hW4 : (rdU32At wordWitSb.toList 4).toNat = nFns)
    (hW8 : (rdU32At wordWitSb.toList 8).toNat = nFr)
    (hW12 : (rdU32At wordWitSb.toList 12).toNat = nSl)
    (hFrOff : mwwFrameMetaOff nFns + 8 * (nFr - 1) + 4 = rootFrOff4)
    (hRootBase : (rdU32At wordWitSb.toList rootFrOff4).toNat = rootBase)
    (hSlOff : mwwSlotMetaOff nFns nFr + 12 * rootBase = rootSlOff)
    (hRootInOff : (rdU32At wordWitSb.toList rootSlOff).toNat = rootInLitOff)
    (hEq : mwwSlotLitsOff nFns nFr nSl + 4 * rootInLitOff = preLen) :
    let nFns' := (rdU32At wordWitSb.toList 4).toNat
    let nFr' := (rdU32At wordWitSb.toList 8).toNat
    let nSl' := (rdU32At wordWitSb.toList 12).toNat
    let rootBase' :=
      (rdU32At wordWitSb.toList (mwwFrameMetaOff nFns' + 8 * (nFr' - 1) + 4)).toNat
    mwwSlotLitsOff nFns' nFr' nSl' + 4 * mwwSlotLitOff wordWitSb.toList nFns' nFr' rootBase' =
      preLen := by
  dsimp only [mwwSlotLitOff]
  rw [hW4, hW8, hW12, hFrOff, hRootBase, hSlOff, hRootInOff, hEq]

theorem mwwStOff_of_words_gen {inSz : Nat} {wordWitSb : SizedBytes}
    {nFns nFr nSl rootFrOff4 rootBase rootSlOff rootInLitOff preLen : Nat}
    (hW4 : (rdU32At wordWitSb.toList 4).toNat = nFns)
    (hW8 : (rdU32At wordWitSb.toList 8).toNat = nFr)
    (hW12 : (rdU32At wordWitSb.toList 12).toNat = nSl)
    (hFrOff : mwwFrameMetaOff nFns + 8 * (nFr - 1) + 4 = rootFrOff4)
    (hRootBase : (rdU32At wordWitSb.toList rootFrOff4).toNat = rootBase)
    (hSlOff : mwwSlotMetaOff nFns nFr + 12 * rootBase = rootSlOff)
    (hRootInOff : (rdU32At wordWitSb.toList rootSlOff).toNat = rootInLitOff)
    (hEq : mwwSlotLitsOff nFns nFr nSl + 4 * (rootInLitOff + inSz) = preLen) :
    let nFns' := (rdU32At wordWitSb.toList 4).toNat
    let nFr' := (rdU32At wordWitSb.toList 8).toNat
    let nSl' := (rdU32At wordWitSb.toList 12).toNat
    let rootBase' :=
      (rdU32At wordWitSb.toList (mwwFrameMetaOff nFns' + 8 * (nFr' - 1) + 4)).toNat
    mwwSlotLitsOff nFns' nFr' nSl' +
      4 * (mwwSlotLitOff wordWitSb.toList nFns' nFr' rootBase' + inSz) =
      preLen := by
  dsimp only [mwwSlotLitOff]
  rw [hW4, hW8, hW12, hFrOff, hRootBase, hSlOff, hRootInOff, hEq]

theorem mwwPoOff_of_words {wordWitSb : SizedBytes}
    {nFns nFr nSl nSL nAux preLen : Nat}
    (hW4 : (rdU32At wordWitSb.toList 4).toNat = nFns)
    (hW8 : (rdU32At wordWitSb.toList 8).toNat = nFr)
    (hW12 : (rdU32At wordWitSb.toList 12).toNat = nSl)
    (hW16 : (rdU32At wordWitSb.toList 16).toNat = nSL)
    (hW20 : (rdU32At wordWitSb.toList 20).toNat = nAux)
    (hEq : mwwPoIdxOff nFns nFr nSl nSL nAux = preLen) :
    mwwPoIdxOff (rdU32At wordWitSb.toList 4).toNat (rdU32At wordWitSb.toList 8).toNat
      (rdU32At wordWitSb.toList 12).toNat (rdU32At wordWitSb.toList 16).toNat
      (rdU32At wordWitSb.toList 20).toNat = preLen := by
  rw [hW4, hW8, hW12, hW16, hW20, hEq]

theorem mwwRmOff_of_words {wordWitSb : SizedBytes}
    {nFns nFr nSl nSL nAux nPo preLen : Nat}
    (hW4 : (rdU32At wordWitSb.toList 4).toNat = nFns)
    (hW8 : (rdU32At wordWitSb.toList 8).toNat = nFr)
    (hW12 : (rdU32At wordWitSb.toList 12).toNat = nSl)
    (hW16 : (rdU32At wordWitSb.toList 16).toNat = nSL)
    (hW20 : (rdU32At wordWitSb.toList 20).toNat = nAux)
    (hW24 : (rdU32At wordWitSb.toList 24).toNat = nPo)
    (hEq : mwwRmapOff nFns nFr nSl nSL nAux nPo = preLen) :
    mwwRmapOff (rdU32At wordWitSb.toList 4).toNat (rdU32At wordWitSb.toList 8).toNat
      (rdU32At wordWitSb.toList 12).toNat (rdU32At wordWitSb.toList 16).toNat
      (rdU32At wordWitSb.toList 20).toNat (rdU32At wordWitSb.toList 24).toNat = preLen := by
  rw [hW4, hW8, hW12, hW16, hW20, hW24, hEq]

theorem mwwRootInPi_of_slice_gen {inSz : Nat} {piLitFn : Nat → UInt32}
    {wordWitSb prePiSb piSb postPiSb : SizedBytes}
    (hPre : prePiSb.Valid) (hPi : piSb.Valid) (hPost : postPiSb.Valid)
    (hSplit : sbConcat prePiSb (sbConcat piSb postPiSb) = wordWitSb)
    (hOffEq :
      let nFns := (rdU32At wordWitSb.toList 4).toNat
      let nFr := (rdU32At wordWitSb.toList 8).toNat
      let nSl := (rdU32At wordWitSb.toList 12).toNat
      let rootBase :=
        (rdU32At wordWitSb.toList (mwwFrameMetaOff nFns + 8 * (nFr - 1) + 4)).toNat
      mwwSlotLitsOff nFns nFr nSl + 4 * mwwSlotLitOff wordWitSb.toList nFns nFr rootBase =
        prePiSb.len)
    (hPiLen : 4 * inSz ≤ piSb.len)
    (hChk : checkSbWords piSb (fun k w => w == piLitFn k) 0 inSz = true) :
    ∀ k < inSz, mwwRootInLit wordWitSb.toList k = piLitFn k := by
  intro k hk
  dsimp only [mwwRootInLit, mwwSlotLit]
  have hPos :
      mwwSlotLitsOff (rdU32At wordWitSb.toList 4).toNat (rdU32At wordWitSb.toList 8).toNat
        (rdU32At wordWitSb.toList 12).toNat +
      4 * (mwwSlotLitOff wordWitSb.toList (rdU32At wordWitSb.toList 4).toNat
        (rdU32At wordWitSb.toList 8).toNat
        (rdU32At wordWitSb.toList
          (mwwFrameMetaOff (rdU32At wordWitSb.toList 4).toNat +
            8 * ((rdU32At wordWitSb.toList 8).toNat - 1) + 4)).toNat + k) =
      prePiSb.len + 4 * k := by
    rw [Nat.mul_add, ← Nat.add_assoc, hOffEq]
  rw [hPos, rdU32At_sbMiddle hPre hPi hPost hSplit (by omega)]
  exact beq_iff_eq.mp (checkSbWords_sound piSb _ _ 0 hChk k (Nat.zero_le _) (by omega))

theorem mwwRootInSt_of_slice_gen {inSz stateSz : Nat}
    {wordWitSb preStSb stSb postStSb : SizedBytes}
    (hPre : preStSb.Valid) (hSt : stSb.Valid) (hPost : postStSb.Valid)
    (hSplit : sbConcat preStSb (sbConcat stSb postStSb) = wordWitSb)
    (hOffEq :
      let nFns := (rdU32At wordWitSb.toList 4).toNat
      let nFr := (rdU32At wordWitSb.toList 8).toNat
      let nSl := (rdU32At wordWitSb.toList 12).toNat
      let rootBase :=
        (rdU32At wordWitSb.toList (mwwFrameMetaOff nFns + 8 * (nFr - 1) + 4)).toNat
      mwwSlotLitsOff nFns nFr nSl +
        4 * (mwwSlotLitOff wordWitSb.toList nFns nFr rootBase + inSz) =
        preStSb.len)
    (hStLen : 4 * stateSz ≤ stSb.len)
    (hChk : checkSbWords stSb
      (fun g w => w == UInt32.ofNat (2 * (inSz + 1 + g))) 0 stateSz = true) :
    ∀ g < stateSz,
      mwwRootInLit wordWitSb.toList (inSz + g) = UInt32.ofNat (2 * (inSz + 1 + g)) := by
  intro g hg
  dsimp only [mwwRootInLit, mwwSlotLit]
  have hPos :
      mwwSlotLitsOff (rdU32At wordWitSb.toList 4).toNat (rdU32At wordWitSb.toList 8).toNat
        (rdU32At wordWitSb.toList 12).toNat +
      4 * (mwwSlotLitOff wordWitSb.toList (rdU32At wordWitSb.toList 4).toNat
        (rdU32At wordWitSb.toList 8).toNat
        (rdU32At wordWitSb.toList
          (mwwFrameMetaOff (rdU32At wordWitSb.toList 4).toNat +
            8 * ((rdU32At wordWitSb.toList 8).toNat - 1) + 4)).toNat +
        (inSz + g)) =
      preStSb.len + 4 * g := by
    rw [← Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc, hOffEq]
  rw [hPos, rdU32At_sbMiddle hPre hSt hPost hSplit (by omega)]
  exact beq_iff_eq.mp (checkSbWords_sound stSb _ _ 0 hChk g (Nat.zero_le _) (by omega))

theorem mwwPoIdx_of_slice_gen {nConnPo : Nat} {poSrcBit : Nat → Nat}
    {wordWitSb prePoSb poSb postPoSb : SizedBytes}
    (hPre : prePoSb.Valid) (hPo : poSb.Valid) (hPost : postPoSb.Valid)
    (hSplit : sbConcat prePoSb (sbConcat poSb postPoSb) = wordWitSb)
    (hOffEq :
      mwwPoIdxOff (rdU32At wordWitSb.toList 4).toNat (rdU32At wordWitSb.toList 8).toNat
        (rdU32At wordWitSb.toList 12).toNat (rdU32At wordWitSb.toList 16).toNat
        (rdU32At wordWitSb.toList 20).toNat = prePoSb.len)
    (hPoLen : 4 * nConnPo ≤ poSb.len)
    (hChk : checkSbWords poSb (fun j w => w.toNat == poSrcBit j) 0 nConnPo = true) :
    ∀ j : Fin nConnPo, mwwPoIdxAt wordWitSb.toList j.val = poSrcBit j.val := by
  intro j
  dsimp only [mwwPoIdxAt]
  rw [hOffEq, rdU32At_sbMiddle hPre hPo hPost hSplit (by omega)]
  exact beq_iff_eq.mp (checkSbWords_sound poSb _ _ 0 hChk j.val (Nat.zero_le _)
    (by have := j.isLt; omega))

theorem mwwRmap_of_slice_gen {stateSz : Nat} {wordWitSb preRmSb rmSb : SizedBytes}
    {fwd inv : PackedPerm16k}
    (hPermChk : PackedPerm16k.checkPermBijective stateSz fwd inv = true)
    (invMask : Nat)
    (hPre : preRmSb.Valid) (hRm : rmSb.Valid)
    (hSplit : sbConcat preRmSb rmSb = wordWitSb)
    (hOffEq :
      mwwRmapOff (rdU32At wordWitSb.toList 4).toNat (rdU32At wordWitSb.toList 8).toNat
        (rdU32At wordWitSb.toList 12).toNat (rdU32At wordWitSb.toList 16).toNat
        (rdU32At wordWitSb.toList 20).toNat (rdU32At wordWitSb.toList 24).toNat = preRmSb.len)
    (hRmLen : 4 * stateSz ≤ rmSb.len)
    (hChk : checkSbWords rmSb
      (fun u w => (w >>> 1).toNat == fwd.get u && ((w &&& 1) != 0) == invMask.testBit u) 0
      stateSz = true) :
    ∀ u : Fin stateSz,
      let rw := mwwRmapWordAt wordWitSb.toList u.val
      (rw >>> 1).toNat = (PackedPerm16k.permFn hPermChk u).val ∧
      ((rw &&& 1) != 0) = invMask.testBit u.val := by
  intro u
  dsimp only [mwwRmapWordAt, PackedPerm16k.permFn]
  rw [hOffEq, rdU32At_sbConcat_right hPre hRm hSplit (by omega),
    sbWord32_eq_rdU32At rmSb (by omega)]
  have hc := checkSbWords_sound rmSb _ _ 0 hChk u.val (Nat.zero_le _) (by have := u.isLt; omega)
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact hc

theorem emapPiBnd_of_slice_gen {inSz : Nat} {emapSb hdr24Sb piSb restSb : SizedBytes} {nPi : Nat}
    (hHdr : hdr24Sb.Valid) (hPi : piSb.Valid) (hRest : restSb.Valid)
    (hSplit : sbConcat hdr24Sb (sbConcat piSb restSb) = emapSb)
    (hHdrLen : hdr24Sb.len = 24)
    (hnPi : rdWord emapSb.toList 2 = nPi)
    (hPiLen : 4 * nPi ≤ piSb.len)
    (hChk : checkSbWords piSb
      (fun _ w => w == 0xFFFFFFFF || decide ((w >>> 1).toNat ≤ inSz))
      0 nPi = true) :
    ∀ i < rdWord emapSb.toList 2,
      let ml := rd32At emapSb.toList (4 * (offEmapPi + i))
      ml ≠ 0xFFFFFFFF → (ml >>> 1).toNat ≤ inSz := by
  intro i hi
  dsimp only
  intro hNe
  rw [hnPi] at hi
  have hEmLen : 4 * (offEmapPi + i) + 4 ≤ emapSb.toList.length := by
    rw [← hSplit, toList_sbConcat hHdr (sbConcat_valid hPi hRest),
      toList_sbConcat hPi hRest, List.length_append, List.length_append,
      SizedBytes.toList_length, SizedBytes.toList_length, hHdrLen]
    unfold offEmapPi; omega
  have hPos : 4 * (offEmapPi + i) = hdr24Sb.len + 4 * i := by
    rw [hHdrLen]; unfold offEmapPi; omega
  have hRd : rd32At emapSb.toList (4 * (offEmapPi + i)) = sbWord32 piSb i := by
    rw [rd32At_eq_rdU32At hEmLen, hPos, rdU32At_sbMiddle hHdr hPi hRest hSplit (by omega)]
  rw [hRd] at hNe ⊢
  have hc := checkSbWords_sound piSb _ _ 0 hChk i (Nat.zero_le _) (by omega)
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with hEq | hLe
  · exact absurd hEq hNe
  · exact hLe

theorem emapFlop_of_slice_gen {inSz stateSz : Nat}
    {emapSb preFlSb flSb restSb : SizedBytes} {nPi : Nat}
    {fwd inv : PackedPerm16k}
    (hPermChk : PackedPerm16k.checkPermBijective stateSz fwd inv = true)
    (invMask : Nat)
    (hPre : preFlSb.Valid) (hFl : flSb.Valid) (hRest : restSb.Valid)
    (hSplit : sbConcat preFlSb (sbConcat flSb restSb) = emapSb)
    (hnPi : rdWord emapSb.toList 2 = nPi)
    (hPreLen : preFlSb.len = 4 * offEmapFlop nPi)
    (hFlLen : 4 * stateSz ≤ flSb.len)
    (hChk : checkSbWords flSb
      (fun u w =>
        w == (UInt32.ofNat (2 * (inSz + 1 + fwd.get u)) ^^^
          (if invMask.testBit u then 1 else 0)))
      0 stateSz = true) :
    ∀ u : Fin stateSz,
      rd32At emapSb.toList (4 * (offEmapFlop (rdWord emapSb.toList 2) + u.val)) =
        UInt32.ofNat (2 * (inSz + 1 + (PackedPerm16k.permFn hPermChk u).val)) ^^^
          (if invMask.testBit u.val then 1 else 0) := by
  intro u
  rw [hnPi]
  have hEmLen : 4 * (offEmapFlop nPi + u.val) + 4 ≤ emapSb.toList.length := by
    rw [← hSplit, toList_sbConcat hPre (sbConcat_valid hFl hRest),
      toList_sbConcat hFl hRest, List.length_append, List.length_append,
      SizedBytes.toList_length, SizedBytes.toList_length, hPreLen]
    have := u.isLt; omega
  have hPos : 4 * (offEmapFlop nPi + u.val) = preFlSb.len + 4 * u.val := by
    rw [hPreLen]; omega
  rw [rd32At_eq_rdU32At hEmLen, hPos, rdU32At_sbMiddle hPre hFl hRest hSplit (by omega)]
  exact beq_iff_eq.mp (checkSbWords_sound flSb _ _ 0 hChk u.val (Nat.zero_le _)
    (by have := u.isLt; omega))

#assert_std3 exists_parseCecProb_of_modWordRawOk
#assert_std3 exists_parseElabToMiterMap_of_check
#assert_std3 elabToMiter_dims_eq
#assert_std3 packFramedBytes_eq_sbConcatList
#assert_std3 fastPow2Aux_eq
#assert_std3 modWordPkgSb_eq_of_fnLits
#assert_std3 sbWord32_eq_rdU32At
#assert_std3 checkSbWords_sound
#assert_std3 maskCoverPost_of_sbList
#assert_std3 mwwRootInPi_of_slice_gen
#assert_std3 mwwRootInSt_of_slice_gen
#assert_std3 mwwPoIdx_of_slice_gen
#assert_std3 mwwRmap_of_slice_gen
#assert_std3 emapPiBnd_of_slice_gen
#assert_std3 emapFlop_of_slice_gen

end

end LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
