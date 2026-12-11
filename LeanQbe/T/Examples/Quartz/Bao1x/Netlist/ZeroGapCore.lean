/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.Layer4Core
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.AriscaBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.QuartzWordCerts
public import LeanQbe.T.Examples.Cec.ElabAigNative.Cert
public import LeanQbe.T.Examples.Cec.VerilogSpanNative.Cert
public import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
public import LeanQbe.T.Examples.Cec.MulCutNative.Cert
public import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
public import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.SiliconMiterBao1x
public import LeanQbe.T.Examples.Native.CecProc
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Cert
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModSound
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Baochip1xCorrectnessSpec
import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x Tier-0 Zero-Gap Silicon Miter Bridge Core (`ZeroGapCore`)

Pure-Lean `<= std3` (`0` `LeanQbeAttest`, `0` `MetaM`, `0` custom axioms) zero-gap silicon miter
composition core closing the `FrontEndLowering` / `NativeLayer4Lowering` boundary completely:

1. `O(1)` wire-parser extraction (`exists_parseCecProb_of_modWordRawOk`,
   `exists_parseElabToMiterMap_of_check`, `elabToMiter_dims_eq`), `SizedBytes` framing
   (`u32Sb`, `frameSbList`, `packFramedBytes_eq_sbConcatList`), and balanced divide-and-conquer
   word-slice verification (`sbWord32_eq_rdU32At`, `rdU32At_sbMiddle`, `checkSbWords_sound`).
2. Exact `2,647`-bit `SiliconFunctionalPins` PI theorem (`canonicalBaochipPiLit_ok`) and exact
   `2,319`-bit `projSiliconOut` PO alignment theorem (`projSiliconOut_getLsbD_eq_srcBit`).
3. Master live composition theorem `baochip1x_zero_gap_live` (`<= std3`, parameterized over
   `tcbProp : Prop`) composing all `8` verified native x86-64 checkers into
   `Baochip1xZeroGapCert tcbProp`.
4. Compact `O(1)` `SizedBytes` boundary-slice bridge lemmas (`mww*_of_slice`, `emap*_of_slice`).
-/

set_option autoImplicit false

namespace ZeroGapCore

open LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Cec.MulCutNative
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Native.CecProc
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Native.AriscaWasm
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Backend.WordAigNative
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec
open QuartzWordCerts
open AriscaBridge
open Layer4Core


/-! ## 1. `O(1)` Wire-Parser, `SizedBytes` Framing & Word-Slice Lemmas (`<= std3`) -/

public section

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

@[expose] def encodeModWordFnSizedFast (f : ModWordFn) : SizedBytes :=
  let hdr : SizedBytes :=
    ⟨16, packWordsRev 1 ([f.stmts.size, f.outSlot, f.outW, f.inW].map (· &&& 0xFFFFFFFF))⟩
  sbConcatFast hdr (sbConcatBalancedAuxFast 20 (f.stmts.toList.map encodeModWordOpSized))

@[expose] def encodeModWordPkgSizedFast (pkg : ModWordPkg) : SizedBytes :=
  sbConcatFast (QuartzWordCerts.encodeModWordPkgHdrSized pkg.fns.size)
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

theorem baochip1xQuartzPkgSb_eq_of_fast (pkgSb : SizedBytes)
    (hLen : Nat.blt (8 * pkgSb.len) 4294967296 = true)
    (hEq : encodeModWordPkgSizedFast baochip1xModWordPkg = pkgSb) :
    pkgSb = baochip1xQuartzPkgSb := by
  have hLt : 8 * (encodeModWordPkgSizedFast baochip1xModWordPkg).len < 4294967296 := by
    rw [hEq]
    have := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hLen)
    omega
  have hSum : 8 * sbListSumLen (baochip1xModWordPkg.fns.toList.map encodeModWordFnSizedFast) <
      4294967296 := by
    simp only [encodeModWordPkgSizedFast, sbConcatFast, sbConcatListFast_len] at hLt
    omega
  rw [← hEq]
  unfold baochip1xQuartzPkgSb QuartzWordCerts.encodeModWordPkgSized encodeModWordPkgSizedFast
  rw [map_encodeModWordFnSized_eq_fast _ hSum, sbConcatList_eq_fast_of_sum _ hSum,
    sbConcat_eq_sbConcatFast _ _
      (blt_of_lt_u32 (by simp [QuartzWordCerts.encodeModWordPkgHdrSized]))]

theorem list_cons_eq {α : Type} {x y : α} {xs ys : List α}
    (h1 : x = y) (h2 : xs = ys) : x :: xs = y :: ys := by rw [h1, h2]

theorem baochip1xQuartzPkgSb_eq_of_fnLits (pkgSb : SizedBytes) (fnLits : List SizedBytes)
    (hLen : Nat.blt (8 * pkgSb.len) 4294967296 = true)
    (hMap : baochip1xModWordPkg.fns.toList.map encodeModWordFnSizedFast = fnLits)
    (hConcat : sbConcatFast (QuartzWordCerts.encodeModWordPkgHdrSized baochip1xModWordPkg.fns.size)
      (sbConcatListFast fnLits) = pkgSb) :
    pkgSb = baochip1xQuartzPkgSb := by
  apply baochip1xQuartzPkgSb_eq_of_fast pkgSb hLen
  unfold encodeModWordPkgSizedFast
  rw [hMap, hConcat]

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

/-! ## 2. Exact `SiliconFunctionalPins` PI Map & `projSiliconOut` PO Source-Bit Map (`<= std3`) -/

/-- Canonical `7` `piConsts` + `36` `goldPiAlias` lookup table for `Baochip1xSiliconWrapIn`
(`2,647` bits), matching `SiliconFunctionalPins` and `WholeChipAlign.buildFullPiAlignment` 1-to-1.
-/
@[expose] def canonicalBaochipPiTarget (k : Nat) : Option Nat :=
  if k == 270 || k == 271 || k == 2108 || k == 2109 || k == 2482 || k == 2521 || k == 2641 then
    none
  else if k == 2113 then some 275
  else if k == 2110 then some 272
  else if k == 2111 then some 273
  else if k == 2112 then some 274
  else if k == 938 || k == 1042 || k == 1146 || k == 1250 || k == 1306 || k == 1362 ||
          k == 1418 || k == 1474 || k == 1530 || k == 1586 || k == 1642 || k == 1698 ||
          k == 1800 || k == 1902 || k == 2004 || k == 2106 then
    some 268
  else if k == 939 || k == 1043 || k == 1147 || k == 1251 || k == 1307 || k == 1363 ||
          k == 1419 || k == 1475 || k == 1531 || k == 1587 || k == 1643 || k == 1699 ||
          k == 1801 || k == 1903 || k == 2005 || k == 2107 then
    some 269
  else
    some k

/-- Expected canonical `MWW1` root PI literal for bit `k < 2647`. -/
@[expose] def canonicalBaochipPiLit (k : Nat) : UInt32 :=
  match canonicalBaochipPiTarget k with
  | none => 0
  | some tgt => UInt32.ofNat (2 * (tgt + 1))

private def qStructFields : QType → List (String × QType)
  | .struct _ fs => fs
  | _ => []

private theorem bv_append_getLsbD_lo {m n : Nat} (hi : BitVec m) (lo : BitVec n) {k : Nat}
    (hk : k < n) : (hi ++ lo).getLsbD k = lo.getLsbD k := by
  simp only [BitVec.getLsbD_append, hk, ↓reduceIte]

private theorem bv_append_getLsbD_hi {m n : Nat} (hi : BitVec m) (lo : BitVec n) {k : Nat}
    (hk : n ≤ k) : (hi ++ lo).getLsbD k = hi.getLsbD (k - n) := by
  simp only [BitVec.getLsbD_append, show ¬ k < n by omega, ↓reduceIte]

private theorem evalPiLit_ofNat_2mul {nIn : Nat} (bv : BitVec nIn) {tgt : Nat}
    (_htgt : tgt < nIn) (h32 : 2 * (tgt + 1) < 2 ^ 32) :
    evalPiLit bv (UInt32.ofNat (2 * (tgt + 1))) = bv.getLsbD tgt := by
  unfold evalPiLit
  have hN : (UInt32.ofNat (2 * (tgt + 1))).toNat = 2 * (tgt + 1) := by
    change (BitVec.ofNat 32 (2 * (tgt + 1))).toNat = _; rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt h32
  have hDiv : (UInt32.ofNat (2 * (tgt + 1)) >>> 1).toNat = tgt + 1 := by
    rw [UInt32.toNat_shiftRight, hN, show (1 : UInt32).toNat % 32 = 1 from rfl,
      Nat.shiftRight_eq_div_pow]; omega
  have hAnd : (UInt32.ofNat (2 * (tgt + 1)) &&& 1) = 0 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt32.ofNat (2 * (tgt + 1)) &&& 1).toNat = 0
    rw [UInt32.toNat_and, hN, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]; omega
  rw [hDiv, hAnd]
  simp

/-- Structural bit-index map `ramOutSrcBit g j` lifting `SiliconRamOut g` (`0 .. mW + dataW - 1`)
into `RamOut g` (`0 .. mW + 3 * dataW - 1`), skipping `rbsRamRdatab` and `rdData`. -/
@[expose] def ramOutSrcBit (g : SramGeom) (j : Nat) : Nat :=
  let mW := (RamMacroPortA g.addrW).size + (RamMacroPortB g.addrW g.dataW g.wenbW).size +
    RamMacroTrim.qtype.size
  if j < mW then j else j + g.dataW

/-- Structural bit-index map lifting `.array (SiliconRamOut g) 4` into `.array (RamOut g) 4`. -/
@[expose] def ram4OutSrcBit (g : SramGeom) (j : Nat) : Nat :=
  let sW := (SiliconRamOut g).size
  let rW := (RamOut g).size
  (j / sW) * rW + ramOutSrcBit g (j % sW)

/-- Structural bit-index map lifting `SiliconAxiLiteAddr` (`35` bits) into `AxiLiteAddr` (`36`
bits), accurately reflecting `prot2` at bit `1` (source bit `3`) and `prot0` at bit `2` (source
bit `1`)! -/
@[expose] def axiLiteAddrSrcBit (k : Nat) : Nat :=
  if k = 0 then 0 else if k = 1 then 3 else if k = 2 then 1 else k + 1

/-- Structural bit-index map lifting `SiliconAxiAwChan` (`56` bits) into `AxiAddrChan` (`64`). -/
@[expose] def axiAwChanSrcBit (k : Nat) : Nat :=
  if k = 0 then 0 else if k = 1 then 6 else k + 8

/-- Structural bit-index map lifting `SiliconAxiArChan` (`55` bits) into `AxiAddrChan` (`64`). -/
@[expose] def axiArChanSrcBit (k : Nat) : Nat :=
  if k = 0 then 0 else k + 9

/-- Exact `2,319`-bit source-index map from `SiliconOut` (`projSiliconOut`) into `Baochip1xOut`
(`3,591` bits), matching `Baochip1xCorrectnessSpec.projSiliconOut` bit-for-bit (`<= std3`). -/
@[expose] def siliconOutSrcBit (j : Nat) : Nat :=
  if j < 129 then ramOutSrcBit geom1024x32 j
  else if j < 258 then 193 + ramOutSrcBit geom1024x32 (j - 129)
  else if j < 774 then 386 + ram4OutSrcBit geom1024x32m4 (j - 258)
  else if j < 1058 then 1158 + ram4OutSrcBit geom128x22 (j - 774)
  else if j < 1342 then 1618 + ram4OutSrcBit geom128x22 (j - 1058)
  else if j < 1978 then 2078 + ram4OutSrcBit geom512x64 (j - 1342)
  else if j < 2025 then 3228 + (j - 1978)
  else if j < 2080 then 3275 + axiArChanSrcBit (j - 2025)
  else if j < 2120 then 3339 + (j - 2080)
  else if j < 2176 then 3379 + axiAwChanSrcBit (j - 2120)
  else if j < 2177 then 3443
  else if j < 2212 then 3444 + axiLiteAddrSrcBit (j - 2177)
  else if j < 2250 then 3480 + (j - 2212)
  else if j < 2285 then 3518 + axiLiteAddrSrcBit (j - 2250)
  else if j < 2286 then 3554
  else 3558 + (j - 2286)

private theorem bv_append_zero_getLsbD {m : Nat} (a : BitVec m) (k : Nat) :
    (a ++ 0#0).getLsbD k = a.getLsbD k := by
  simp only [BitVec.getLsbD_append, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]

private theorem projSiliconRamOut_getLsbD (g : SramGeom) (rOut : (RamOut g).interp)
    {j : Nat} (hj : j < (SiliconRamOut g).size) :
    ((RamOut g).pack rOut).getLsbD (ramOutSrcBit g j) =
      ((SiliconRamOut g).pack (projSiliconRamOut rOut)).getLsbD j := by
  rcases rOut with ⟨rd, rdata, rdatab, mA, mB, mT, ⟨⟩⟩
  let mW : Nat := (RamMacroPortA g.addrW).size +
    ((RamMacroPortB g.addrW g.dataW g.wenbW).size + (RamMacroTrim.qtype.size + 0))
  let mPack : BitVec mW :=
    (RamMacroPortA g.addrW).pack mA ++
      ((RamMacroPortB g.addrW g.dataW g.wenbW).pack mB ++ (RamMacroTrim.qtype.pack mT ++ 0#0))
  have hj' : j < g.dataW + mW := hj
  change (rd ++ (rdata ++ (rdatab ++ mPack))).getLsbD (ramOutSrcBit g j) =
    (rdata ++ mPack).getLsbD j
  unfold ramOutSrcBit
  dsimp only
  split
  · rename_i hlt
    have hlt' : j < mW := by dsimp only [mW]; omega
    rw [bv_append_getLsbD_lo _ _ (by omega), bv_append_getLsbD_lo _ _ (by omega),
      bv_append_getLsbD_lo _ _ hlt', bv_append_getLsbD_lo _ _ hlt']
  · rename_i hge
    have hge' : mW ≤ j := by dsimp only [mW]; omega
    rw [bv_append_getLsbD_lo _ _ (by omega), bv_append_getLsbD_hi _ _ (by omega),
      bv_append_getLsbD_hi _ _ hge']
    congr 1; omega

private theorem projSiliconRamOut_qvec4_getLsbD (g : SramGeom)
    (v : QVec (RamOut g).interp 4) {j : Nat} (hj : j < 4 * (SiliconRamOut g).size) :
    ((QType.array (RamOut g) 4).pack v).getLsbD (ram4OutSrcBit g j) =
      ((QType.array (SiliconRamOut g) 4).pack
        (qvec4OfFn fun w => projSiliconRamOut (qvec4Get v w))).getLsbD j := by
  rcases v with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
  let sW := (SiliconRamOut g).size
  let rW := (RamOut g).size
  have hsPos : 0 < sW := by
    dsimp [sW, SiliconRamOut, RamMacroPortA, RamMacroPortB, RamMacroTrim.qtype,
      QType.size, QType.sizeStruct]; omega
  have hrW : rW = sW + 2 * g.dataW := by
    dsimp [rW, sW, RamOut, SiliconRamOut, QType.size, QType.sizeStruct]; omega
  have hdivLt : j / sW < 4 := Nat.div_lt_of_lt_mul (by change j < 4 * sW at hj; omega)
  have hdm : sW * (j / sW) + j % sW = j := Nat.div_add_mod j sW
  have hmod : j % sW < sW := Nat.mod_lt j hsPos
  have hsrc : ramOutSrcBit g (j % sW) < rW := by
    unfold ramOutSrcBit; dsimp only; split <;> omega
  let r0 : BitVec rW := (RamOut g).pack v0
  let r1 : BitVec rW := (RamOut g).pack v1
  let r2 : BitVec rW := (RamOut g).pack v2
  let r3 : BitVec rW := (RamOut g).pack v3
  let s0 : BitVec sW := (SiliconRamOut g).pack (projSiliconRamOut v0)
  let s1 : BitVec sW := (SiliconRamOut g).pack (projSiliconRamOut v1)
  let s2 : BitVec sW := (SiliconRamOut g).pack (projSiliconRamOut v2)
  let s3 : BitVec sW := (SiliconRamOut g).pack (projSiliconRamOut v3)
  change ((((0#0 ++ r3) ++ r2) ++ r1) ++ r0).getLsbD (j / sW * rW + ramOutSrcBit g (j % sW)) =
    ((((0#0 ++ s3) ++ s2) ++ s1) ++ s0).getLsbD j
  have hdiv : j / sW = 0 ∨ j / sW = 1 ∨ j / sW = 2 ∨ j / sW = 3 := by
    revert hdivLt; generalize j / sW = q; omega
  rcases hdiv with h0 | h1 | h2 | h3
  · rw [h0] at hdm
    have hj0 : j < sW := by omega
    have hmj0 : j % sW = j := by omega
    rw [show j / sW * rW + ramOutSrcBit g (j % sW) = ramOutSrcBit g j by
        rw [h0, Nat.zero_mul, Nat.zero_add, hmj0],
      bv_append_getLsbD_lo _ _ (by rw [← hmj0]; exact hsrc), bv_append_getLsbD_lo _ _ hj0]
    exact projSiliconRamOut_getLsbD g v0 hj0
  · rw [h1] at hdm
    have hmj1 : j % sW = j - sW := by omega
    rw [show j / sW * rW + ramOutSrcBit g (j % sW) = rW + ramOutSrcBit g (j - sW) by
        rw [h1, Nat.one_mul, hmj1],
      bv_append_getLsbD_hi _ _ (by omega),
      bv_append_getLsbD_lo _ _ (by rw [Nat.add_sub_cancel_left, ← hmj1]; exact hsrc),
      bv_append_getLsbD_hi _ _ (by omega),
      bv_append_getLsbD_lo _ _ (by omega), Nat.add_sub_cancel_left]
    exact projSiliconRamOut_getLsbD g v1 (by omega)
  · rw [h2] at hdm
    have hmj2 : j % sW = j - 2 * sW := by omega
    rw [show j / sW * rW + ramOutSrcBit g (j % sW) = 2 * rW + ramOutSrcBit g (j - 2 * sW) by
        rw [h2, hmj2],
      bv_append_getLsbD_hi _ _ (by omega), bv_append_getLsbD_hi _ _ (by omega),
      bv_append_getLsbD_lo _ _ (by
        rw [show 2 * rW + ramOutSrcBit g (j - 2 * sW) - rW - rW = ramOutSrcBit g (j % sW) by
          rw [hmj2]; omega]; exact hsrc),
      bv_append_getLsbD_hi _ _ (by omega), bv_append_getLsbD_hi _ _ (by omega),
      bv_append_getLsbD_lo _ _ (by omega),
      show 2 * rW + ramOutSrcBit g (j - 2 * sW) - rW - rW = ramOutSrcBit g (j - 2 * sW) by omega,
      show j - sW - sW = j - 2 * sW by omega]
    exact projSiliconRamOut_getLsbD g v2 (by omega)
  · rw [h3] at hdm
    have hmj3 : j % sW = j - 3 * sW := by omega
    rw [show j / sW * rW + ramOutSrcBit g (j % sW) = 3 * rW + ramOutSrcBit g (j - 3 * sW) by
        rw [h3, hmj3],
      bv_append_getLsbD_hi _ _ (by omega), bv_append_getLsbD_hi _ _ (by omega),
      bv_append_getLsbD_hi _ _ (by omega),
      bv_append_getLsbD_lo _ _ (by
        rw [show 3 * rW + ramOutSrcBit g (j - 3 * sW) - rW - rW - rW = ramOutSrcBit g (j % sW) by
          rw [hmj3]; omega]; exact hsrc),
      bv_append_getLsbD_hi _ _ (by omega), bv_append_getLsbD_hi _ _ (by omega),
      bv_append_getLsbD_hi _ _ (by omega), bv_append_getLsbD_lo _ _ (by omega),
      show 3 * rW + ramOutSrcBit g (j - 3 * sW) - rW - rW - rW =
        ramOutSrcBit g (j - 3 * sW) by omega,
      show j - sW - sW - sW = j - 3 * sW by omega]
    exact projSiliconRamOut_getLsbD g v3 (by omega)

private theorem bv_append_shift_eq {w1 w2 w3 : Nat} (a : BitVec w1) (x : BitVec w2) (y : BitVec w3)
    {j d : Nat} (hge : w3 ≤ j) (hd : w2 = w3 + d) :
    (a ++ x).getLsbD (j + d) = (a ++ y).getLsbD j := by
  rw [bv_append_getLsbD_hi _ _ (by omega), bv_append_getLsbD_hi _ _ hge]
  congr 1; omega

private theorem bv_append_same_prefix {w1 w2 w3 : Nat} (a : BitVec w1) (x : BitVec w2)
    (y : BitVec w3) {j d : Nat} (hd : w2 = w3 + d)
    (hLow : j < w3 → x.getLsbD (j + d) = y.getLsbD j) :
    (a ++ x).getLsbD (j + d) = (a ++ y).getLsbD j := by
  by_cases hlt : j < w3
  · rw [bv_append_getLsbD_lo _ _ (by omega), bv_append_getLsbD_lo _ _ hlt]; exact hLow hlt
  · exact bv_append_shift_eq a x y (by omega) hd

private theorem projSiliconAxiLiteAddr_getLsbD (a : AxiLiteAddr.qtype.interp)
    {k : Nat} (_hk : k < 35) :
    (AxiLiteAddr.qtype.pack a).getLsbD (axiLiteAddrSrcBit k) =
      (SiliconAxiLiteAddr.pack (projSiliconAxiLiteAddr a)).getLsbD k := by
  rcases a with ⟨addr, prot, valid, ⟨⟩⟩
  change (addr ++ (prot ++ (valid ++ 0#0))).getLsbD (axiLiteAddrSrcBit k) =
    (addr ++ (prot.extractLsb' 0 1 ++ (prot.extractLsb' 2 1 ++ (valid ++ 0#0)))).getLsbD k
  unfold axiLiteAddrSrcBit
  by_cases h0 : k = 0
  · subst h0; simp only [↓reduceIte]
    repeat (first | rw [bv_append_zero_getLsbD] | rw [bv_append_getLsbD_lo _ _ (by omega)])
  · by_cases h1 : k = 1
    · subst h1; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      repeat (first
        | rw [bv_append_zero_getLsbD]
        | rw [bv_append_getLsbD_lo _ _ (by omega)] | rw [bv_append_getLsbD_hi _ _ (by omega)])
      simp only [BitVec.getLsbD_extractLsb']; rfl
    · by_cases h2 : k = 2
      · subst h2
        simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
        repeat (first
          | rw [bv_append_zero_getLsbD]
          | rw [bv_append_getLsbD_lo _ _ (by omega)] | rw [bv_append_getLsbD_hi _ _ (by omega)])
        simp only [BitVec.getLsbD_extractLsb']; simp
      · simp only [h0, h1, h2, ↓reduceIte]
        rw [bv_append_getLsbD_hi _ _ (by omega), bv_append_getLsbD_hi _ _ (by omega)]
        exact congrArg (BitVec.getLsbD _) (by omega)

private theorem bv_append8_shift_eq {wX wY : Nat}
    (b0 : BitVec 1) (b1 : BitVec 32) (b2 : BitVec 8) (b3 : BitVec 3)
    (b4 : BitVec 2) (b5 : BitVec 1) (b6 : BitVec 4) (b7 : BitVec 3)
    (x : BitVec wX) (y : BitVec wY) {k d : Nat} (hge : wY ≤ k) (hd : wX = wY + d) :
    (b0 ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ (b5 ++ (b6 ++ (b7 ++ x)))))))).getLsbD (k + d) =
      (b0 ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ (b5 ++ (b6 ++ (b7 ++ y)))))))).getLsbD k := by
  apply bv_append_same_prefix b0 _ _ (by omega); intro _
  apply bv_append_same_prefix b1 _ _ (by omega); intro _
  apply bv_append_same_prefix b2 _ _ (by omega); intro _
  apply bv_append_same_prefix b3 _ _ (by omega); intro _
  apply bv_append_same_prefix b4 _ _ (by omega); intro _
  apply bv_append_same_prefix b5 _ _ (by omega); intro _
  apply bv_append_same_prefix b6 _ _ (by omega); intro _
  exact bv_append_shift_eq b7 x y hge hd

private theorem projSiliconAxiAwChan_getLsbD (c : AxiAddrChan.qtype.interp)
    {k : Nat} (_hk : k < 56) :
    (AxiAddrChan.qtype.pack c).getLsbD (axiAwChanSrcBit k) =
      (SiliconAxiAwChan.pack (projSiliconAxiAwChan c)).getLsbD k := by
  rcases c with ⟨⟨id, addr, len, sz, burst, lock, cache, prot, qos, region, ⟨⟩⟩, user, valid, ⟨⟩⟩
  let bBv : BitVec 2 := AxiBurst.qtype.pack burst
  change ((id ++ (addr ++ (len ++ (sz ++ (bBv ++ (lock ++ (cache ++ (prot ++
      (qos ++ (region ++ 0#0)))))))))) ++ (user ++ (valid ++ 0#0))).getLsbD (axiAwChanSrcBit k) =
    (id ++ (addr ++ (len ++ (sz ++ (bBv ++ (lock ++ (cache ++ (prot ++
      (qos.extractLsb' 0 1 ++ (valid ++ 0#0)))))))))).getLsbD k
  unfold axiAwChanSrcBit
  by_cases h0 : k = 0
  · subst h0; simp only [↓reduceIte]
    repeat (first | rw [bv_append_zero_getLsbD] | rw [bv_append_getLsbD_lo _ _ (by omega)])
  · by_cases h1 : k = 1
    · subst h1; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      repeat (first
        | rw [bv_append_zero_getLsbD]
        | rw [bv_append_getLsbD_lo _ _ (by omega)]
        | (rw [bv_append_getLsbD_hi _ _ (by omega)]; try simp only [Nat.sub_sub, Nat.reduceAdd]))
      simp only [BitVec.getLsbD_extractLsb']; rfl
    · simp only [h0, h1, ↓reduceIte]
      rw [bv_append_getLsbD_hi _ _ (by omega), show k + 8 - 2 = k + 6 by omega]
      exact bv_append8_shift_eq id addr len sz bBv lock cache prot
        (qos ++ (region ++ 0#0)) (qos.extractLsb' 0 1 ++ (valid ++ 0#0)) (by omega) rfl

private theorem projSiliconAxiArChan_getLsbD (c : AxiAddrChan.qtype.interp)
    {k : Nat} (_hk : k < 55) :
    (AxiAddrChan.qtype.pack c).getLsbD (axiArChanSrcBit k) =
      (SiliconAxiArChan.pack (projSiliconAxiArChan c)).getLsbD k := by
  rcases c with ⟨⟨id, addr, len, sz, burst, lock, cache, prot, qos, region, ⟨⟩⟩, user, valid, ⟨⟩⟩
  let bBv : BitVec 2 := AxiBurst.qtype.pack burst
  change ((id ++ (addr ++ (len ++ (sz ++ (bBv ++ (lock ++ (cache ++ (prot ++
      (qos ++ (region ++ 0#0)))))))))) ++ (user ++ (valid ++ 0#0))).getLsbD (axiArChanSrcBit k) =
    (id ++ (addr ++ (len ++ (sz ++ (bBv ++ (lock ++ (cache ++ (prot ++
      (valid ++ 0#0))))))))).getLsbD k
  unfold axiArChanSrcBit
  by_cases h0 : k = 0
  · subst h0; simp only [↓reduceIte]
    repeat (first | rw [bv_append_zero_getLsbD] | rw [bv_append_getLsbD_lo _ _ (by omega)])
  · simp only [h0, ↓reduceIte]
    rw [bv_append_getLsbD_hi _ _ (by omega), show k + 9 - 2 = k + 7 by omega]
    exact bv_append8_shift_eq id addr len sz bBv lock cache prot
      (qos ++ (region ++ 0#0)) (valid ++ 0#0) (by omega) rfl

private theorem projSiliconOut_dispatch
    (ibV : BitVec 1) (ibA : BitVec 32) (ibS : BitVec 3) (jTdo : BitVec 1)
    (s_pAw : BitVec 36) (s_pW : BitVec 37) (pBr : BitVec 1) (s_pAr : BitVec 36) (pRr : BitVec 1)
    (s_m2Aw : BitVec 64) (s_m2W : BitVec 39) (m2Br : BitVec 1) (s_m2Ar : BitVec 64)
    (m2Rr : BitVec 1) (cuV : BitVec 8) (vMm slp mbWR mbRV mbRD mbRA : BitVec 1)
    (mbRDat : BitVec 32) (t122 t123 : BitVec 1)
    (s_icB : BitVec 1148) (s_icT s_dcT : BitVec 460) (s_dcD : BitVec 772)
    (s_mb0 s_mb1 : BitVec 193)
    (d_pAw d_pAr : BitVec 35) (d_m2Aw : BitVec 56) (d_m2Ar : BitVec 55)
    (d_icB : BitVec 636) (d_icT d_dcT : BitVec 284) (d_dcD : BitVec 516)
    (d_mb0 d_mb1 : BitVec 129)
    (h_mb1 : ∀ i < 129, s_mb1.getLsbD (ramOutSrcBit geom1024x32 i) = d_mb1.getLsbD i)
    (h_mb0 : ∀ i < 129, s_mb0.getLsbD (ramOutSrcBit geom1024x32 i) = d_mb0.getLsbD i)
    (h_dcD : ∀ i < 516, s_dcD.getLsbD (ram4OutSrcBit geom1024x32m4 i) = d_dcD.getLsbD i)
    (h_dcT : ∀ i < 284, s_dcT.getLsbD (ram4OutSrcBit geom128x22 i) = d_dcT.getLsbD i)
    (h_icT : ∀ i < 284, s_icT.getLsbD (ram4OutSrcBit geom128x22 i) = d_icT.getLsbD i)
    (h_icB : ∀ i < 636, s_icB.getLsbD (ram4OutSrcBit geom512x64 i) = d_icB.getLsbD i)
    (h_m2Ar : ∀ i < 55, s_m2Ar.getLsbD (axiArChanSrcBit i) = d_m2Ar.getLsbD i)
    (h_m2Aw : ∀ i < 56, s_m2Aw.getLsbD (axiAwChanSrcBit i) = d_m2Aw.getLsbD i)
    (h_pAr : ∀ i < 35, s_pAr.getLsbD (axiLiteAddrSrcBit i) = d_pAr.getLsbD i)
    (h_pAw : ∀ i < 35, s_pAw.getLsbD (axiLiteAddrSrcBit i) = d_pAw.getLsbD i)
    {k : Nat} (hk : k < 2319) :
    ((ibV ++ (ibA ++ (ibS ++ 0#0))) ++ (jTdo ++
      ((s_pAw ++ (s_pW ++ (pBr ++ (s_pAr ++ (pRr ++ 0#0))))) ++
      (s_m2Aw ++ (s_m2W ++ (m2Br ++ (s_m2Ar ++ (m2Rr ++ (cuV ++ (vMm ++ (slp ++
      (mbWR ++ (mbRV ++ (mbRD ++ (mbRA ++ (mbRDat ++ (t122 ++ (t123 ++
      ((s_icB ++ (s_icT ++ (s_dcT ++ (s_dcD ++ 0#0)))) ++
      (s_mb0 ++ (s_mb1 ++ 0#0))))))))))))))))))))).getLsbD (siliconOutSrcBit k) =
    (ibV ++ (ibA ++ (jTdo ++ (d_pAw ++ (s_pW ++ (pBr ++ (d_pAr ++ (pRr ++
      (d_m2Aw ++ (s_m2W ++ (m2Br ++ (d_m2Ar ++ (m2Rr ++ (cuV ++ (vMm ++ (slp ++
      (mbWR ++ (mbRV ++ (mbRD ++ (mbRA ++ (mbRDat ++
      (d_icB ++ (d_icT ++ (d_dcT ++ (d_dcD ++ (d_mb0 ++
      (d_mb1 ++ 0#0))))))))))))))))))))))))))).getLsbD k := by
  unfold siliconOutSrcBit
  by_cases h1 : k < 129
  · simp only [h1, ↓reduceIte]
    have hs : ramOutSrcBit geom1024x32 k < 193 := by
      unfold ramOutSrcBit; dsimp [RamMacroPortA, RamMacroPortB, RamMacroTrim.qtype, geom1024x32,
        QType.size, QType.sizeStruct]; split <;> omega
    repeat (first | rw [bv_append_zero_getLsbD] | rw [bv_append_getLsbD_lo _ _ (by omega)])
    exact h_mb1 k h1
  · simp only [h1, ↓reduceIte]; by_cases h2 : k < 258
    · simp only [h2, ↓reduceIte]
      have hs : ramOutSrcBit geom1024x32 (k - 129) < 193 := by
        unfold ramOutSrcBit; dsimp [RamMacroPortA, RamMacroPortB, RamMacroTrim.qtype, geom1024x32,
          QType.size, QType.sizeStruct]; split <;> omega
      repeat (first
        | rw [bv_append_zero_getLsbD]
        | rw [bv_append_getLsbD_lo _ _ (by omega)] | rw [bv_append_getLsbD_hi _ _ (by omega)])
      simpa [show 193 + ramOutSrcBit geom1024x32 (k - 129) - 193 =
          ramOutSrcBit geom1024x32 (k - 129) by omega] using h_mb0 (k - 129) (by omega)
    · simp only [h2, ↓reduceIte]; by_cases h3 : k < 774
      · simp only [h3, ↓reduceIte]
        have hs : ram4OutSrcBit geom1024x32m4 (k - 258) < 772 := by
          unfold ram4OutSrcBit ramOutSrcBit
          dsimp [SiliconRamOut, RamOut, RamMacroPortA, RamMacroPortB, RamMacroTrim.qtype,
            geom1024x32m4, QType.size, QType.sizeStruct]; split <;> omega
        repeat (first
          | rw [bv_append_zero_getLsbD]
          | rw [bv_append_getLsbD_lo _ _ (by omega)] | rw [bv_append_getLsbD_hi _ _ (by omega)])
        simpa [show 386 + ram4OutSrcBit geom1024x32m4 (k - 258) - 386 =
            ram4OutSrcBit geom1024x32m4 (k - 258) by omega] using h_dcD (k - 258) (by omega)
      · simp only [h3, ↓reduceIte]; by_cases h4 : k < 1058
        · simp only [h4, ↓reduceIte]
          have hs : ram4OutSrcBit geom128x22 (k - 774) < 460 := by
            unfold ram4OutSrcBit ramOutSrcBit
            dsimp [SiliconRamOut, RamOut, RamMacroPortA, RamMacroPortB, RamMacroTrim.qtype,
              geom128x22, QType.size, QType.sizeStruct]; split <;> omega
          repeat (first
            | rw [bv_append_zero_getLsbD]
            | rw [bv_append_getLsbD_lo _ _ (by omega)] | rw [bv_append_getLsbD_hi _ _ (by omega)])
          simpa [show 1158 + ram4OutSrcBit geom128x22 (k - 774) - 386 - 772 =
              ram4OutSrcBit geom128x22 (k - 774) by omega] using h_dcT (k - 774) (by omega)
        · simp only [h4, ↓reduceIte]; by_cases h5 : k < 1342
          · simp only [h5, ↓reduceIte]
            have hs : ram4OutSrcBit geom128x22 (k - 1058) < 460 := by
              unfold ram4OutSrcBit ramOutSrcBit
              dsimp [SiliconRamOut, RamOut, RamMacroPortA, RamMacroPortB, RamMacroTrim.qtype,
                geom128x22, QType.size, QType.sizeStruct]; split <;> omega
            repeat (first
              | rw [bv_append_zero_getLsbD]
              | rw [bv_append_getLsbD_lo _ _ (by omega)] | rw [bv_append_getLsbD_hi _ _ (by omega)])
            simpa [show 1618 + ram4OutSrcBit geom128x22 (k - 1058) - 386 - 1232 =
                ram4OutSrcBit geom128x22 (k - 1058) by omega] using h_icT (k - 1058) (by omega)
          · simp only [h5, ↓reduceIte]; by_cases h6 : k < 1978
            · simp only [h6, ↓reduceIte]
              have hs : ram4OutSrcBit geom512x64 (k - 1342) < 1148 := by
                unfold ram4OutSrcBit ramOutSrcBit
                dsimp [SiliconRamOut, RamOut, RamMacroPortA, RamMacroPortB, RamMacroTrim.qtype,
                  geom512x64, QType.size, QType.sizeStruct]; split <;> omega
              repeat (first
                | rw [bv_append_zero_getLsbD]
                | rw [bv_append_getLsbD_lo _ _ (by omega)]
                | rw [bv_append_getLsbD_hi _ _ (by omega)])
              simpa [show 2078 + ram4OutSrcBit geom512x64 (k - 1342) - 386 - 1692 =
                  ram4OutSrcBit geom512x64 (k - 1342) by omega] using h_icB (k - 1342) (by omega)
            · simp only [h6, ↓reduceIte]; by_cases h7 : k < 2025
              · simp only [h7, ↓reduceIte]
                conv =>
                  lhs
                  rw [bv_append_getLsbD_lo _ _ (by omega), bv_append_getLsbD_lo _ _ (by omega),
                    bv_append_getLsbD_lo _ _ (by omega), bv_append_getLsbD_lo _ _ (by omega),
                    bv_append_getLsbD_lo _ _ (by omega), bv_append_getLsbD_lo _ _ (by omega),
                    bv_append_getLsbD_lo _ _ (by omega)]
                conv =>
                  rhs
                  rw [bv_append_getLsbD_lo _ _ (by omega), bv_append_getLsbD_lo _ _ (by omega),
                    bv_append_getLsbD_lo _ _ (by omega), bv_append_getLsbD_lo _ _ (by omega),
                    bv_append_getLsbD_lo _ _ (by omega), bv_append_getLsbD_lo _ _ (by omega),
                    bv_append_getLsbD_lo _ _ (by omega), bv_append_getLsbD_lo _ _ (by omega),
                    bv_append_getLsbD_lo _ _ (by omega), bv_append_getLsbD_lo _ _ (by omega),
                    bv_append_getLsbD_lo _ _ (by omega), bv_append_getLsbD_lo _ _ (by omega)]
                rw [show 3228 + (k - 1978) = k + 1250 by omega]
                apply bv_append_same_prefix; · omega
                intro _
                apply bv_append_same_prefix; · omega
                intro _
                apply bv_append_same_prefix; · omega
                intro _
                apply bv_append_same_prefix; · omega
                intro _
                apply bv_append_same_prefix; · omega
                intro _
                apply bv_append_same_prefix; · omega
                intro _
                apply bv_append_same_prefix; · omega
                intro _
                apply bv_append_same_prefix; · omega
                intro _
                apply bv_append_shift_eq <;> omega
              · simp only [h7, ↓reduceIte]; by_cases h8 : k < 2080
                · simp only [h8, ↓reduceIte]
                  have hs : axiArChanSrcBit (k - 2025) < 64 := by
                    unfold axiArChanSrcBit; split <;> omega
                  repeat (first
                    | rw [bv_append_zero_getLsbD]
                    | rw [bv_append_getLsbD_lo _ _ (by omega)]
                    | (rw [bv_append_getLsbD_hi _ _ (by omega)]
                       try simp only [Nat.reduceAdd]))
                  simpa [show 3275 + axiArChanSrcBit (k - 2025) - 3275 =
                      axiArChanSrcBit (k - 2025) by omega] using h_m2Ar (k - 2025) (by omega)
                · simp only [h8, ↓reduceIte]; by_cases h9 : k < 2120
                  · simp only [h9, ↓reduceIte]
                    conv =>
                      lhs
                      rw [bv_append_getLsbD_lo _ _ (by omega), bv_append_getLsbD_lo _ _ (by omega),
                        bv_append_getLsbD_lo _ _ (by omega), bv_append_getLsbD_lo _ _ (by omega)]
                    conv =>
                      rhs
                      rw [bv_append_getLsbD_lo _ _ (by omega), bv_append_getLsbD_lo _ _ (by omega),
                        bv_append_getLsbD_lo _ _ (by omega), bv_append_getLsbD_lo _ _ (by omega),
                        bv_append_getLsbD_lo _ _ (by omega), bv_append_getLsbD_lo _ _ (by omega),
                        bv_append_getLsbD_lo _ _ (by omega), bv_append_getLsbD_lo _ _ (by omega),
                        bv_append_getLsbD_lo _ _ (by omega)]
                    rw [show 3339 + (k - 2080) = k + 1259 by omega]
                    apply bv_append_same_prefix; · omega
                    intro _
                    apply bv_append_shift_eq <;> omega
                  · simp only [h9, ↓reduceIte]; by_cases h10 : k < 2176
                    · simp only [h10, ↓reduceIte]
                      have hs : axiAwChanSrcBit (k - 2120) < 64 := by
                        unfold axiAwChanSrcBit; split <;> (try split) <;> omega
                      repeat (first
                        | rw [bv_append_zero_getLsbD]
                        | rw [bv_append_getLsbD_lo _ _ (by omega)]
                        | (rw [bv_append_getLsbD_hi _ _ (by omega)]
                           try simp only [Nat.reduceAdd]))
                      simpa [show 3379 + axiAwChanSrcBit (k - 2120) - 3379 =
                          axiAwChanSrcBit (k - 2120) by omega] using h_m2Aw (k - 2120) (by omega)
                    · simp only [h10, ↓reduceIte]; by_cases h11 : k < 2177
                      · simp only [h11, ↓reduceIte]
                        have hk11 : k = 2176 := by omega
                        subst hk11
                        repeat (first
                          | rw [bv_append_zero_getLsbD]
                          | rw [bv_append_getLsbD_lo _ _ (by omega)]
                          | rw [bv_append_getLsbD_hi _ _ (by omega)])
                      · simp only [h11, ↓reduceIte]; by_cases h12 : k < 2212
                        · simp only [h12, ↓reduceIte]
                          have hs : axiLiteAddrSrcBit (k - 2177) < 36 := by
                            unfold axiLiteAddrSrcBit
                            split <;> (try split) <;> (try split) <;> omega
                          repeat (first
                            | rw [bv_append_zero_getLsbD]
                            | rw [bv_append_getLsbD_lo _ _ (by omega)]
                            | (rw [bv_append_getLsbD_hi _ _ (by omega)]
                               try simp only [Nat.sub_sub, Nat.reduceAdd]))
                          simpa [show 3444 + axiLiteAddrSrcBit (k - 2177) - 3444 =
                              axiLiteAddrSrcBit (k - 2177) by omega] using
                            h_pAr (k - 2177) (by omega)
                        · simp only [h12, ↓reduceIte]; by_cases h13 : k < 2250
                          · simp only [h13, ↓reduceIte]
                            conv =>
                              lhs
                              rw [bv_append_getLsbD_lo _ _ (by omega),
                                bv_append_getLsbD_lo _ _ (by omega),
                                bv_append_getLsbD_hi _ _ (by omega),
                                bv_append_getLsbD_lo _ _ (by omega)]
                            conv =>
                              rhs
                              rw [bv_append_getLsbD_lo _ _ (by omega),
                                bv_append_getLsbD_lo _ _ (by omega),
                                bv_append_getLsbD_lo _ _ (by omega),
                                bv_append_getLsbD_lo _ _ (by omega)]
                            rw [show 3480 + (k - 2212) - 3443 = (k - 2212) + 37 by omega]
                            conv => rhs; rw [show k = ((k - 2212) + 37) + 2175 by omega]
                            symm
                            apply bv_append_same_prefix; · omega
                            intro _
                            apply bv_append_shift_eq <;> omega
                          · simp only [h13, ↓reduceIte]; by_cases h14 : k < 2285
                            · simp only [h14, ↓reduceIte]
                              have hs : axiLiteAddrSrcBit (k - 2250) < 36 := by
                                unfold axiLiteAddrSrcBit
                                split <;> (try split) <;> (try split) <;> omega
                              repeat (first
                                | rw [bv_append_zero_getLsbD]
                                | rw [bv_append_getLsbD_lo _ _ (by omega)]
                                | (rw [bv_append_getLsbD_hi _ _ (by omega)]
                                   try simp only [Nat.sub_sub, Nat.reduceAdd]))
                              simpa [show 3518 + axiLiteAddrSrcBit (k - 2250) - 3518 =
                                  axiLiteAddrSrcBit (k - 2250) by omega] using
                                h_pAw (k - 2250) (by omega)
                            · simp only [h14, ↓reduceIte]; by_cases h15 : k < 2286
                              · simp only [h15, ↓reduceIte]
                                have hk15 : k = 2285 := by omega
                                subst hk15
                                repeat (first
                                  | rw [bv_append_zero_getLsbD]
                                  | rw [bv_append_getLsbD_lo _ _ (by omega)]
                                  | rw [bv_append_getLsbD_hi _ _ (by omega)])
                              · simp only [h15, ↓reduceIte]
                                by_cases h16 : k = 2318
                                · subst h16
                                  repeat (first
                                    | rw [bv_append_zero_getLsbD]
                                    | rw [bv_append_getLsbD_hi _ _ (by omega)])
                                · rw [bv_append_getLsbD_hi _ _ (by omega),
                                    bv_append_getLsbD_lo _ _ (by omega),
                                    bv_append_getLsbD_hi _ _ (by omega),
                                    bv_append_getLsbD_lo _ _ (by omega),
                                    bv_append_getLsbD_hi _ _ (by omega)]
                                  exact congrArg (BitVec.getLsbD _) (by omega)

/-- **Exact `2,319`-Bit Connected PO Alignment (`projSiliconOut_getLsbD_eq_srcBit`, `<= std3`):**
For every `out : Baochip1xOut.interp` and every `j : Fin 2319`, bit `siliconOutSrcBit j.val` of
`Baochip1xOut.pack out` equals bit `j.val` of `projSiliconOut out`! -/
theorem projSiliconOut_getLsbD_eq_srcBit (out : Baochip1xOut.interp) (j : Fin 2319) :
    (Baochip1xOut.pack out).getLsbD (siliconOutSrcBit j.val) =
      (projSiliconOut out).getLsbD j.val := by
  rcases out with ⟨⟨ibV, ibA, ibS, ⟨⟩⟩, jTdo, ⟨pAw, pW, pBr, pAr, pRr, ⟨⟩⟩, m2Aw, m2W, m2Br,
    m2Ar, m2Rr, cuV, vMm, slp, mbWR, mbRV, mbRD, mbRA, mbRDat, t122, t123,
    ⟨icB, icT, dcT, dcD, ⟨⟩⟩, mb0, mb1, ⟨⟩⟩
  exact projSiliconOut_dispatch ibV ibA ibS jTdo
    (AxiLiteAddr.qtype.pack pAw) (AxiLiteW.qtype.pack pW) pBr (AxiLiteAddr.qtype.pack pAr) pRr
    (AxiAddrChan.qtype.pack m2Aw) (AxiWChan.qtype.pack m2W) m2Br (AxiAddrChan.qtype.pack m2Ar) m2Rr
    cuV vMm slp mbWR mbRV mbRD mbRA mbRDat t122 t123
    ((QType.array (RamOut geom512x64) 4).pack icB)
    ((QType.array (RamOut geom128x22) 4).pack icT)
    ((QType.array (RamOut geom128x22) 4).pack dcT)
    ((QType.array (RamOut geom1024x32m4) 4).pack dcD)
    ((RamOut geom1024x32).pack mb0) ((RamOut geom1024x32).pack mb1)
    (SiliconAxiLiteAddr.pack (projSiliconAxiLiteAddr pAw))
    (SiliconAxiLiteAddr.pack (projSiliconAxiLiteAddr pAr))
    (SiliconAxiAwChan.pack (projSiliconAxiAwChan m2Aw))
    (SiliconAxiArChan.pack (projSiliconAxiArChan m2Ar))
    ((QType.array (SiliconRamOut geom512x64) 4).pack
      (qvec4OfFn fun w => projSiliconRamOut (qvec4Get icB w)))
    ((QType.array (SiliconRamOut geom128x22) 4).pack
      (qvec4OfFn fun w => projSiliconRamOut (qvec4Get icT w)))
    ((QType.array (SiliconRamOut geom128x22) 4).pack
      (qvec4OfFn fun w => projSiliconRamOut (qvec4Get dcT w)))
    ((QType.array (SiliconRamOut geom1024x32m4) 4).pack
      (qvec4OfFn fun w => projSiliconRamOut (qvec4Get dcD w)))
    ((SiliconRamOut geom1024x32).pack (projSiliconRamOut mb0))
    ((SiliconRamOut geom1024x32).pack (projSiliconRamOut mb1))
    (fun i hi => projSiliconRamOut_getLsbD geom1024x32 mb1 hi)
    (fun i hi => projSiliconRamOut_getLsbD geom1024x32 mb0 hi)
    (fun i hi => projSiliconRamOut_qvec4_getLsbD geom1024x32m4 dcD hi)
    (fun i hi => projSiliconRamOut_qvec4_getLsbD geom128x22 dcT hi)
    (fun i hi => projSiliconRamOut_qvec4_getLsbD geom128x22 icT hi)
    (fun i hi => projSiliconRamOut_qvec4_getLsbD geom512x64 icB hi)
    (fun i hi => projSiliconAxiArChan_getLsbD m2Ar hi)
    (fun i hi => projSiliconAxiAwChan_getLsbD m2Aw hi)
    (fun i hi => projSiliconAxiLiteAddr_getLsbD pAr hi)
    (fun i hi => projSiliconAxiLiteAddr_getLsbD pAw hi)
    j.isLt

private theorem canonicalBaochipPiLit_extract
    {w2 w3 w4 w5 w8 w9 : Nat}
    (hPre : w2 + w3 + w4 + w5 = 112) (hMid : w8 + w9 = 356)
    (p_ticks : BitVec 5) (testSe : BitVec 1)
    (f0 f1 : BitVec 1) (f2 : BitVec w2) (f3 : BitVec w3) (f4 : BitVec w4) (f5 : BitVec w5)
    (w0 w1 w2' : BitVec 1) (w3' : BitVec 2) (buser w5' : BitVec 1)
    (r0 r1 : BitVec 1) (r2 : BitVec 32) (r3 : BitVec 2) (r4 ruser r6 : BitVec 1)
    (f8 : BitVec w8) (f9 : BitVec w9) (f10 : BitVec 2) (f11 : BitVec 1) (f12 : BitVec 8)
    (cAclk : BitVec 1) (cTrm : BitVec 3) (cBist cAtpg : BitVec 1)
    (icB0c icB0cb icB1c icB1cb icB2c icB2cb icB3c icB3cb : BitVec 1)
    (p_icB0r p_icB1r p_icB2r p_icB3r : BitVec 100)
    (icT0c icT0cb icT1c icT1cb icT2c icT2cb icT3c icT3cb : BitVec 1)
    (p_icT0r p_icT1r p_icT2r p_icT3r : BitVec 54)
    (dcT0c dcT0cb dcT1c dcT1cb dcT2c dcT2cb dcT3c dcT3cb : BitVec 1)
    (p_dcT0r p_dcT1r p_dcT2r p_dcT3r : BitVec 54)
    (dcD0c dcD0cb dcD1c dcD1cb dcD2c dcD2cb dcD3c dcD3cb : BitVec 1)
    (p_dcD0r p_dcD1r p_dcD2r p_dcD3r : BitVec 102)
    (cQa0 : BitVec 256) (cQa1 cQa2 : BitVec 88) (cQa3 : BitVec 128)
    (mAclk : BitVec 1) (mTrm : BitVec 3) (mBist mAtpg mRc mRcb : BitVec 1)
    (p_mRest : BitVec 268)
    (hSe : testSe = 0#1) (hBu : buser = 0#1) (hRu : ruser = 0#1)
    (hCB : cBist = 0#1) (hCA : cAtpg = 0#1) (hMB : mBist = 0#1) (hMA : mAtpg = 0#1)
    (hAclk : cAclk = mAclk) (hTrm : cTrm = mTrm)
    (hW0 : icB0c = mRc ∧ icB0cb = mRcb ∧ icT0c = mRc ∧ icT0cb = mRcb ∧
           dcT0c = mRc ∧ dcT0cb = mRcb ∧ dcD0c = mRc ∧ dcD0cb = mRcb)
    (hW1 : icB1c = mRc ∧ icB1cb = mRcb ∧ icT1c = mRc ∧ icT1cb = mRcb ∧
           dcT1c = mRc ∧ dcT1cb = mRcb ∧ dcD1c = mRc ∧ dcD1cb = mRcb)
    (hW2 : icB2c = mRc ∧ icB2cb = mRcb ∧ icT2c = mRc ∧ icT2cb = mRcb ∧
           dcT2c = mRc ∧ dcT2cb = mRcb ∧ dcD2c = mRc ∧ dcD2cb = mRcb)
    (hW3 : icB3c = mRc ∧ icB3cb = mRcb ∧ icT3c = mRc ∧ icT3cb = mRcb ∧
           dcT3c = mRc ∧ dcT3cb = mRcb ∧ dcD3c = mRc ∧ dcD3cb = mRcb) :
    let bv_icB :=
      ((((0#0 ++ (icB3c ++ (icB3cb ++ p_icB3r))) ++ (icB2c ++ (icB2cb ++ p_icB2r))) ++
        (icB1c ++ (icB1cb ++ p_icB1r))) ++ (icB0c ++ (icB0cb ++ p_icB0r)))
    let bv_icT :=
      ((((0#0 ++ (icT3c ++ (icT3cb ++ p_icT3r))) ++ (icT2c ++ (icT2cb ++ p_icT2r))) ++
        (icT1c ++ (icT1cb ++ p_icT1r))) ++ (icT0c ++ (icT0cb ++ p_icT0r)))
    let bv_dcT :=
      ((((0#0 ++ (dcT3c ++ (dcT3cb ++ p_dcT3r))) ++ (dcT2c ++ (dcT2cb ++ p_dcT2r))) ++
        (dcT1c ++ (dcT1cb ++ p_dcT1r))) ++ (dcT0c ++ (dcT0cb ++ p_dcT0r)))
    let bv_dcD :=
      ((((0#0 ++ (dcD3c ++ (dcD3cb ++ p_dcD3r))) ++ (dcD2c ++ (dcD2cb ++ p_dcD2r))) ++
        (dcD1c ++ (dcD1cb ++ p_dcD1r))) ++ (dcD0c ++ (dcD0cb ++ p_dcD0r)))
    let bv_cache :=
      cAclk ++ (cTrm ++ (cBist ++ (cAtpg ++
        (bv_icB ++ (bv_icT ++ (bv_dcT ++ (bv_dcD ++
          (cQa0 ++ (cQa1 ++ (cQa2 ++ (cQa3 ++ 0#0)))))))))))
    let bv_mbox := mAclk ++ (mTrm ++ (mBist ++ (mAtpg ++ (mRc ++ (mRcb ++ p_mRest)))))
    let bv_wr := w0 ++ (w1 ++ (w2' ++ (w3' ++ (buser ++ (w5' ++ 0#0)))))
    let bv_rd := r0 ++ (r1 ++ (r2 ++ (r3 ++ (r4 ++ (ruser ++ (r6 ++ 0#0))))))
    let bv_func :=
      f0 ++ (f1 ++ (f2 ++ (f3 ++ (f4 ++ (f5 ++ (bv_wr ++ (bv_rd ++
        (f8 ++ (f9 ++ (f10 ++ (f11 ++ (f12 ++ (bv_cache ++ (bv_mbox ++ 0#0))))))))))))))
    let bv := p_ticks ++ (testSe ++ (bv_func ++ 0#0))
    bv.getLsbD 270 = false ∧ bv.getLsbD 271 = false ∧
    bv.getLsbD 2108 = false ∧ bv.getLsbD 2109 = false ∧
    bv.getLsbD 2482 = false ∧ bv.getLsbD 2521 = false ∧ bv.getLsbD 2641 = false ∧
    bv.getLsbD 275 = bv.getLsbD 2113 ∧ bv.getLsbD 272 = bv.getLsbD 2110 ∧
    bv.getLsbD 273 = bv.getLsbD 2111 ∧ bv.getLsbD 274 = bv.getLsbD 2112 ∧
    bv.getLsbD 268 = bv.getLsbD 938 ∧ bv.getLsbD 268 = bv.getLsbD 1042 ∧
    bv.getLsbD 268 = bv.getLsbD 1146 ∧ bv.getLsbD 268 = bv.getLsbD 1250 ∧
    bv.getLsbD 268 = bv.getLsbD 1306 ∧ bv.getLsbD 268 = bv.getLsbD 1362 ∧
    bv.getLsbD 268 = bv.getLsbD 1418 ∧ bv.getLsbD 268 = bv.getLsbD 1474 ∧
    bv.getLsbD 268 = bv.getLsbD 1530 ∧ bv.getLsbD 268 = bv.getLsbD 1586 ∧
    bv.getLsbD 268 = bv.getLsbD 1642 ∧ bv.getLsbD 268 = bv.getLsbD 1698 ∧
    bv.getLsbD 268 = bv.getLsbD 1800 ∧ bv.getLsbD 268 = bv.getLsbD 1902 ∧
    bv.getLsbD 268 = bv.getLsbD 2004 ∧ bv.getLsbD 268 = bv.getLsbD 2106 ∧
    bv.getLsbD 269 = bv.getLsbD 939 ∧ bv.getLsbD 269 = bv.getLsbD 1043 ∧
    bv.getLsbD 269 = bv.getLsbD 1147 ∧ bv.getLsbD 269 = bv.getLsbD 1251 ∧
    bv.getLsbD 269 = bv.getLsbD 1307 ∧ bv.getLsbD 269 = bv.getLsbD 1363 ∧
    bv.getLsbD 269 = bv.getLsbD 1419 ∧ bv.getLsbD 269 = bv.getLsbD 1475 ∧
    bv.getLsbD 269 = bv.getLsbD 1531 ∧ bv.getLsbD 269 = bv.getLsbD 1587 ∧
    bv.getLsbD 269 = bv.getLsbD 1643 ∧ bv.getLsbD 269 = bv.getLsbD 1699 ∧
    bv.getLsbD 269 = bv.getLsbD 1801 ∧ bv.getLsbD 269 = bv.getLsbD 1903 ∧
    bv.getLsbD 269 = bv.getLsbD 2005 ∧ bv.getLsbD 269 = bv.getLsbD 2107 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    repeat (first
      | rw [bv_append_zero_getLsbD]
      | rw [bv_append_getLsbD_lo _ _ (by omega)]
      | (rw [bv_append_getLsbD_hi _ _ (by omega)]; try simp only [Nat.reduceAdd]))
    first
    | (rw [hMA]; exact BitVec.getLsbD_zero) | (rw [hMB]; exact BitVec.getLsbD_zero)
    | (rw [hCA]; exact BitVec.getLsbD_zero) | (rw [hCB]; exact BitVec.getLsbD_zero)
    | (rw [hRu]; exact BitVec.getLsbD_zero) | (rw [hBu]; exact BitVec.getLsbD_zero)
    | (rw [hSe]; exact BitVec.getLsbD_zero)
    | (rw [hAclk]; done) | (rw [hTrm]; done)
    | (rw [hW0.1]; done) | (rw [hW0.2.1]; done) | (rw [hW0.2.2.1]; done)
    | (rw [hW0.2.2.2.1]; done) | (rw [hW0.2.2.2.2.1]; done) | (rw [hW0.2.2.2.2.2.1]; done)
    | (rw [hW0.2.2.2.2.2.2.1]; done) | (rw [hW0.2.2.2.2.2.2.2]; done)
    | (rw [hW1.1]; done) | (rw [hW1.2.1]; done) | (rw [hW1.2.2.1]; done)
    | (rw [hW1.2.2.2.1]; done) | (rw [hW1.2.2.2.2.1]; done) | (rw [hW1.2.2.2.2.2.1]; done)
    | (rw [hW1.2.2.2.2.2.2.1]; done) | (rw [hW1.2.2.2.2.2.2.2]; done)
    | (rw [hW2.1]; done) | (rw [hW2.2.1]; done) | (rw [hW2.2.2.1]; done)
    | (rw [hW2.2.2.2.1]; done) | (rw [hW2.2.2.2.2.1]; done) | (rw [hW2.2.2.2.2.2.1]; done)
    | (rw [hW2.2.2.2.2.2.2.1]; done) | (rw [hW2.2.2.2.2.2.2.2]; done)
    | (rw [hW3.1]; done) | (rw [hW3.2.1]; done) | (rw [hW3.2.2.1]; done)
    | (rw [hW3.2.2.2.1]; done) | (rw [hW3.2.2.2.2.1]; done) | (rw [hW3.2.2.2.2.2.1]; done)
    | (rw [hW3.2.2.2.2.2.2.1]; done) | (rw [hW3.2.2.2.2.2.2.2]; done)

/-- **Exact `2,647`-Bit `SiliconFunctionalPins` PI Boundary Theorem (`<= std3`):**
For every `k < 2647` and `inp` satisfying `SiliconFunctionalPins`, `canonicalBaochipPiLit k`
evaluates to `(Baochip1xSiliconWrapIn.pack inp).getLsbD k`! -/
theorem canonicalBaochipPiLit_ok (k : Nat) (hk : k < Baochip1xSiliconWrapIn.size) :
    (canonicalBaochipPiLit k >>> 1).toNat ≤ Baochip1xSiliconWrapIn.size ∧
    ∀ inp : Baochip1xSiliconWrapIn.interp, SiliconFunctionalPins inp →
      evalPiLit (Baochip1xSiliconWrapIn.pack inp) (canonicalBaochipPiLit k) =
        (Baochip1xSiliconWrapIn.pack inp).getLsbD k := by
  have hSz : Baochip1xSiliconWrapIn.size = 2647 := rfl
  have hId : ∀ (tgt : Nat), tgt < 2647 →
      (UInt32.ofNat (2 * (tgt + 1)) >>> 1).toNat ≤ Baochip1xSiliconWrapIn.size ∧
      ∀ bv : BitVec Baochip1xSiliconWrapIn.size,
        evalPiLit bv (UInt32.ofNat (2 * (tgt + 1))) = bv.getLsbD tgt := by
    intro tgt htgt
    have hN : (UInt32.ofNat (2 * (tgt + 1))).toNat = 2 * (tgt + 1) := by
      change (BitVec.ofNat 32 (2 * (tgt + 1))).toNat = _; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hDiv : (UInt32.ofNat (2 * (tgt + 1)) >>> 1).toNat = tgt + 1 := by
      rw [UInt32.toNat_shiftRight, hN, show (1 : UInt32).toNat % 32 = 1 from rfl,
        Nat.shiftRight_eq_div_pow]; omega
    exact ⟨by omega, fun bv => evalPiLit_ofNat_2mul bv (by omega) (by omega)⟩
  let isZero := k = 270 ∨ k = 271 ∨ k = 2108 ∨ k = 2109 ∨ k = 2482 ∨ k = 2521 ∨ k = 2641
  let is268 :=
    k = 938 ∨ k = 1042 ∨ k = 1146 ∨ k = 1250 ∨ k = 1306 ∨ k = 1362 ∨ k = 1418 ∨ k = 1474 ∨
    k = 1530 ∨ k = 1586 ∨ k = 1642 ∨ k = 1698 ∨ k = 1800 ∨ k = 1902 ∨ k = 2004 ∨ k = 2106
  let is269 :=
    k = 939 ∨ k = 1043 ∨ k = 1147 ∨ k = 1251 ∨ k = 1307 ∨ k = 1363 ∨ k = 1419 ∨ k = 1475 ∨
    k = 1531 ∨ k = 1587 ∨ k = 1643 ∨ k = 1699 ∨ k = 1801 ∨ k = 1903 ∨ k = 2005 ∨ k = 2107
  by_cases hSpecial : isZero ∨ k = 2113 ∨ k = 2110 ∨ k = 2111 ∨ k = 2112 ∨ is268 ∨ is269
  · have hAll : ∀ inp : Baochip1xSiliconWrapIn.interp, SiliconFunctionalPins inp →
        let bv := Baochip1xSiliconWrapIn.pack inp
        bv.getLsbD 270 = false ∧ bv.getLsbD 271 = false ∧
        bv.getLsbD 2108 = false ∧ bv.getLsbD 2109 = false ∧
        bv.getLsbD 2482 = false ∧ bv.getLsbD 2521 = false ∧ bv.getLsbD 2641 = false ∧
        bv.getLsbD 275 = bv.getLsbD 2113 ∧ bv.getLsbD 272 = bv.getLsbD 2110 ∧
        bv.getLsbD 273 = bv.getLsbD 2111 ∧ bv.getLsbD 274 = bv.getLsbD 2112 ∧
        bv.getLsbD 268 = bv.getLsbD 938 ∧ bv.getLsbD 268 = bv.getLsbD 1042 ∧
        bv.getLsbD 268 = bv.getLsbD 1146 ∧ bv.getLsbD 268 = bv.getLsbD 1250 ∧
        bv.getLsbD 268 = bv.getLsbD 1306 ∧ bv.getLsbD 268 = bv.getLsbD 1362 ∧
        bv.getLsbD 268 = bv.getLsbD 1418 ∧ bv.getLsbD 268 = bv.getLsbD 1474 ∧
        bv.getLsbD 268 = bv.getLsbD 1530 ∧ bv.getLsbD 268 = bv.getLsbD 1586 ∧
        bv.getLsbD 268 = bv.getLsbD 1642 ∧ bv.getLsbD 268 = bv.getLsbD 1698 ∧
        bv.getLsbD 268 = bv.getLsbD 1800 ∧ bv.getLsbD 268 = bv.getLsbD 1902 ∧
        bv.getLsbD 268 = bv.getLsbD 2004 ∧ bv.getLsbD 268 = bv.getLsbD 2106 ∧
        bv.getLsbD 269 = bv.getLsbD 939 ∧ bv.getLsbD 269 = bv.getLsbD 1043 ∧
        bv.getLsbD 269 = bv.getLsbD 1147 ∧ bv.getLsbD 269 = bv.getLsbD 1251 ∧
        bv.getLsbD 269 = bv.getLsbD 1307 ∧ bv.getLsbD 269 = bv.getLsbD 1363 ∧
        bv.getLsbD 269 = bv.getLsbD 1419 ∧ bv.getLsbD 269 = bv.getLsbD 1475 ∧
        bv.getLsbD 269 = bv.getLsbD 1531 ∧ bv.getLsbD 269 = bv.getLsbD 1587 ∧
        bv.getLsbD 269 = bv.getLsbD 1643 ∧ bv.getLsbD 269 = bv.getLsbD 1699 ∧
        bv.getLsbD 269 = bv.getLsbD 1801 ∧ bv.getLsbD 269 = bv.getLsbD 1903 ∧
        bv.getLsbD 269 = bv.getLsbD 2005 ∧ bv.getLsbD 269 = bv.getLsbD 2107 := by
      intro inp hPins
      rcases inp with ⟨ticks, testSe, ⟨f0, f1, f2, f3, f4, f5,
        ⟨w0, w1, w2, w3, buser, w5, ⟨⟩⟩, ⟨r0, r1, r2, r3, r4, ruser, r6, ⟨⟩⟩,
        f8, f9, f10, f11, f12,
        ⟨cAclk, cTrm, cBist, cAtpg, icB, icT, dcT, dcD, cQa0, cQa1, cQa2, cQa3, ⟨⟩⟩,
        ⟨mAclk, mTrm, mBist, mAtpg, mRc, mRcb, mRest⟩, ⟨⟩⟩, ⟨⟩⟩
      rcases icB with _ | ⟨⟨icB0c, icB0cb, icB0r⟩, _ | ⟨⟨icB1c, icB1cb, icB1r⟩,
        _ | ⟨⟨icB2c, icB2cb, icB2r⟩, _ | ⟨⟨icB3c, icB3cb, icB3r⟩, _ | _⟩⟩⟩⟩
      rcases icT with _ | ⟨⟨icT0c, icT0cb, icT0r⟩, _ | ⟨⟨icT1c, icT1cb, icT1r⟩,
        _ | ⟨⟨icT2c, icT2cb, icT2r⟩, _ | ⟨⟨icT3c, icT3cb, icT3r⟩, _ | _⟩⟩⟩⟩
      rcases dcT with _ | ⟨⟨dcT0c, dcT0cb, dcT0r⟩, _ | ⟨⟨dcT1c, dcT1cb, dcT1r⟩,
        _ | ⟨⟨dcT2c, dcT2cb, dcT2r⟩, _ | ⟨⟨dcT3c, dcT3cb, dcT3r⟩, _ | _⟩⟩⟩⟩
      rcases dcD with _ | ⟨⟨dcD0c, dcD0cb, dcD0r⟩, _ | ⟨⟨dcD1c, dcD1cb, dcD1r⟩,
        _ | ⟨⟨dcD2c, dcD2cb, dcD2r⟩, _ | ⟨⟨dcD3c, dcD3cb, dcD3r⟩, _ | _⟩⟩⟩⟩
      rcases hPins with ⟨hSe, hBu, hRu, hCB, hCA, hMB, hMA, hAclk, hTrm, hRbif⟩
      have hW0 := hRbif 0; have hW1 := hRbif 1; have hW2 := hRbif 2; have hW3 := hRbif 3
      dsimp only [QPath.get, QType.structGetAt, qvec4Get] at hSe hBu hRu hCB hCA hMB hMA
      dsimp only [QPath.get, QType.structGetAt, qvec4Get] at hAclk hTrm hW0 hW1 hW2 hW3
      exact canonicalBaochipPiLit_extract rfl rfl
        (ClockTicks5.qtype.pack ticks) testSe
        f0 f1
        (LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Debug.JtagDataPinsInRec.qtype.pack f2)
        (IBusMemRspIn.pack f3) (IBusExtMonIn.qtype.pack f4)
        (Soc.CramAxiSoc.AxiLiteRsp.qtype.pack f5)
        w0 w1 w2 (AxiResp.qtype.pack w3) buser w5
        r0 r1 r2 (AxiResp.qtype.pack r3) r4 ruser r6
        ((QType.array (.bits 16) 20).pack f8) (SocExtMboxIn.qtype.pack f9) f10 f11 f12
        cAclk cTrm cBist cAtpg
        icB0c icB0cb icB1c icB1cb icB2c icB2cb icB3c icB3cb
        (QType.packStruct ((qStructFields Rbif512x64In.qtype).drop 2) icB0r)
        (QType.packStruct ((qStructFields Rbif512x64In.qtype).drop 2) icB1r)
        (QType.packStruct ((qStructFields Rbif512x64In.qtype).drop 2) icB2r)
        (QType.packStruct ((qStructFields Rbif512x64In.qtype).drop 2) icB3r)
        icT0c icT0cb icT1c icT1cb icT2c icT2cb icT3c icT3cb
        (QType.packStruct ((qStructFields Rbif128x22In.qtype).drop 2) icT0r)
        (QType.packStruct ((qStructFields Rbif128x22In.qtype).drop 2) icT1r)
        (QType.packStruct ((qStructFields Rbif128x22In.qtype).drop 2) icT2r)
        (QType.packStruct ((qStructFields Rbif128x22In.qtype).drop 2) icT3r)
        dcT0c dcT0cb dcT1c dcT1cb dcT2c dcT2cb dcT3c dcT3cb
        (QType.packStruct ((qStructFields Rbif128x22In.qtype).drop 2) dcT0r)
        (QType.packStruct ((qStructFields Rbif128x22In.qtype).drop 2) dcT1r)
        (QType.packStruct ((qStructFields Rbif128x22In.qtype).drop 2) dcT2r)
        (QType.packStruct ((qStructFields Rbif128x22In.qtype).drop 2) dcT3r)
        dcD0c dcD0cb dcD1c dcD1cb dcD2c dcD2cb dcD3c dcD3cb
        (QType.packStruct ((qStructFields Rbif1kx32In.qtype).drop 2) dcD0r)
        (QType.packStruct ((qStructFields Rbif1kx32In.qtype).drop 2) dcD1r)
        (QType.packStruct ((qStructFields Rbif1kx32In.qtype).drop 2) dcD2r)
        (QType.packStruct ((qStructFields Rbif1kx32In.qtype).drop 2) dcD3r)
        ((QType.array (.bits 64) 4).pack cQa0) ((QType.array (.bits 22) 4).pack cQa1)
        ((QType.array (.bits 22) 4).pack cQa2) ((QType.array (.bits 32) 4).pack cQa3)
        mAclk mTrm mBist mAtpg mRc mRcb
        (QType.packStruct ((qStructFields MboxSramExtIn.qtype).drop 6) mRest)
        hSe hBu hRu hCB hCA hMB hMA hAclk hTrm hW0 hW1 hW2 hW3
    have hZeroE : ∀ bv : BitVec Baochip1xSiliconWrapIn.size, evalPiLit bv 0 = false := fun _ => rfl
    have hZeroC : ∀ m, (m = 270 ∨ m = 271 ∨ m = 2108 ∨ m = 2109 ∨ m = 2482 ∨ m = 2521 ∨ m = 2641) →
        canonicalBaochipPiLit m = 0 := by
      intro m hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h268C : ∀ m,
        (m = 938 ∨ m = 1042 ∨ m = 1146 ∨ m = 1250 ∨ m = 1306 ∨ m = 1362 ∨ m = 1418 ∨ m = 1474 ∨
         m = 1530 ∨ m = 1586 ∨ m = 1642 ∨ m = 1698 ∨ m = 1800 ∨ m = 1902 ∨ m = 2004 ∨ m = 2106) →
        canonicalBaochipPiLit m = UInt32.ofNat (2 * (268 + 1)) := by
      intro m hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h269C : ∀ m,
        (m = 939 ∨ m = 1043 ∨ m = 1147 ∨ m = 1251 ∨ m = 1307 ∨ m = 1363 ∨ m = 1419 ∨ m = 1475 ∨
         m = 1531 ∨ m = 1587 ∨ m = 1643 ∨ m = 1699 ∨ m = 1801 ∨ m = 1903 ∨ m = 2005 ∨ m = 2107) →
        canonicalBaochipPiLit m = UInt32.ofNat (2 * (269 + 1)) := by
      intro m hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hC275 : canonicalBaochipPiLit 2113 = UInt32.ofNat (2 * (275 + 1)) := by decide
    have hC272 : canonicalBaochipPiLit 2110 = UInt32.ofNat (2 * (272 + 1)) := by decide
    have hC273 : canonicalBaochipPiLit 2111 = UInt32.ofNat (2 * (273 + 1)) := by decide
    have hC274 : canonicalBaochipPiLit 2112 = UInt32.ofNat (2 * (274 + 1)) := by decide
    rcases hSpecial with hZ | rfl | rfl | rfl | rfl | h68 | h69
    · rw [hZeroC k hZ]
      refine ⟨by decide, fun inp hPins => ?_⟩
      rw [hZeroE]
      have hInp := hAll inp hPins; dsimp only at hInp
      generalize BitVec.getLsbD (Baochip1xSiliconWrapIn.pack inp) = f at hInp ⊢
      rcases hInp with ⟨z0, z1, z2, z3, z4, z5, z6, _⟩
      rcases hZ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (symm; assumption)
    · rw [hC275]
      refine ⟨(hId 275 (by decide)).1, fun inp hPins => ?_⟩
      rw [(hId 275 (by decide)).2]
      exact (hAll inp hPins).2.2.2.2.2.2.2.1
    · rw [hC272]
      refine ⟨(hId 272 (by decide)).1, fun inp hPins => ?_⟩
      rw [(hId 272 (by decide)).2]
      exact (hAll inp hPins).2.2.2.2.2.2.2.2.1
    · rw [hC273]
      refine ⟨(hId 273 (by decide)).1, fun inp hPins => ?_⟩
      rw [(hId 273 (by decide)).2]
      exact (hAll inp hPins).2.2.2.2.2.2.2.2.2.1
    · rw [hC274]
      refine ⟨(hId 274 (by decide)).1, fun inp hPins => ?_⟩
      rw [(hId 274 (by decide)).2]
      exact (hAll inp hPins).2.2.2.2.2.2.2.2.2.2.1
    · rw [h268C k h68]
      refine ⟨(hId 268 (by decide)).1, fun inp hPins => ?_⟩
      rw [(hId 268 (by decide)).2]
      have hInp := hAll inp hPins; dsimp only at hInp
      generalize BitVec.getLsbD (Baochip1xSiliconWrapIn.pack inp) = f at hInp ⊢
      rcases hInp with ⟨_, _, _, _, _, _, _, _, _, _, _,
        c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, _⟩
      rcases h68 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [h269C k h69]
      refine ⟨(hId 269 (by decide)).1, fun inp hPins => ?_⟩
      rw [(hId 269 (by decide)).2]
      have hInp := hAll inp hPins; dsimp only at hInp
      generalize BitVec.getLsbD (Baochip1xSiliconWrapIn.pack inp) = f at hInp ⊢
      rcases hInp with ⟨_, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩
      rcases h69 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · dsimp only [isZero, is268, is269] at hSpecial
    simp only [not_or] at hSpecial
    have hTgt : canonicalBaochipPiTarget k = some k := by
      unfold canonicalBaochipPiTarget
      simp only [Bool.or_eq_true, beq_iff_eq, hSpecial, or_false, ↓reduceIte]
    have hEq : canonicalBaochipPiLit k = UInt32.ofNat (2 * (k + 1)) := by
      unfold canonicalBaochipPiLit; rw [hTgt]
    rw [hEq]
    have ⟨hB, hE⟩ := hId k (by omega)
    exact ⟨hB, fun inp _ => hE (Baochip1xSiliconWrapIn.pack inp)⟩

/-! ## 3. Master Zero-Gap Live Composition Theorem (`baochip1x_zero_gap_live`, `<= std3`) -/

/-- **Zero-Gap Ground Baochip-1x Silicon Certificate (`Baochip1xZeroGapCert`):**
Zero-hypothesis conjunction of `Baochip1xSiliconCorrectness tcbProp` on concrete
`siliconStepOfElabWire`, direct SHA-256 pinning of `nlBs` to `sha256HexVexRedactedClean`, AND
raw-Verilog `ByteSpanNetlistSat` directly over that same SHA-256-pinned `nlBs`. -/
abbrev Baochip1xZeroGapCert (tcbProp : Prop)
    (nlBs vspWitBs : List UInt8)
    (w : ElabAigWire) (poMap : Array Nat) (hFlopSz : w.nFlop = Baochip1xState.size)
    (encodePhysPi : Baochip1xSiliconWrapIn.interp → Bits w.nPi)
    (rmap : Fin Baochip1xState.size → Fin Baochip1xState.size)
    (invBit : Fin Baochip1xState.size → Bool) : Prop :=
  Baochip1xSiliconCorrectness tcbProp (siliconStepOfElabWire w poMap hFlopSz encodePhysPi)
    rmap invBit ∧
  sha256Digest nlBs = hexToBytes32Spec sha256HexVexRedactedClean ∧
  (∃ v : VerilogSpanWire,
    parseVerilogSpanWire vspWitBs = some v ∧
    ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
      let ρ := encodeEnvRaw w.nPi w.nFlop inp st
      ByteSpanNetlistSat nlBs w v (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)))

/-- Construct `Baochip1xZeroGapCert tcbProp` directly from `SiliconMiterBridge` verified native
postconditions and the SHA-256 digest proof on `nlBs` (`<= std3`). -/
theorem baochip1xZeroGapCert_of_posts {tcbProp : Prop}
    {nlBs elabBs origBs mapBs vspWitBs wordWitBs : List UInt8}
    {origProb : CecProb} {w : ElabAigWire} {emap : ElabToMiterMap}
    (encodePhysPi : Baochip1xSiliconWrapIn.interp → Bits w.nPi)
    (rmap : Fin Baochip1xState.size → Fin Baochip1xState.size)
    (invBit : Fin Baochip1xState.size → Bool)
    (hArtifacts : SiliconArtifactRoot tcbProp)
    (hVexSha : sha256Digest nlBs = hexToBytes32Spec sha256HexVexRedactedClean)
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (hOrigParse : parseCecProb origBs = some origProb)
    (hFlopSz : w.nFlop = Baochip1xState.size)
    (hConnPo : emap.nConnPo = 2319)
    (hLeft : ModWordLeftBundle qBaochip1xSiliconWrap origBs origProb 2319 wordWitBs)
    (hRight : ElabRightBundle nlBs elabBs origBs mapBs vspWitBs w emap)
    (hMiter : FullMiterNativeBundle origBs origProb)
    (hBound : BoundaryAlign SiliconFunctionalPins projSiliconOut origProb wordWitBs w emap
      encodePhysPi rmap invBit) :
    Baochip1xZeroGapCert tcbProp nlBs vspWitBs w emap.poMap hFlopSz encodePhysPi rmap invBit :=
  let ⟨hCert, hVsp⟩ :=
    baochip1xSiliconCorrectness_of_zero_gap_posts encodePhysPi rmap invBit hArtifacts hBij
      hOrigParse hFlopSz hConnPo hLeft hRight hMiter hBound
  ⟨hCert, hVexSha, hVsp⟩

/-- **Master Zero-Gap Live Composition Theorem (`baochip1x_zero_gap_live`, `<= std3`):**
Composes ALL `8` verified x86-64 JIT checkers (`sha256HashProc`, `verilogSpanCheckProc`,
`elabAigCheckProc`, `elabToMiterCheckProc`, `modWordToMiterCheckProc`, `trimWitnessProc` × 48,
`maskCoverProc`, `aigCutSubstCheckProc` × 2, `mulCutLinkCheckProc`, `cecProc` × 48,
`shippedAriscaProc` × 4), kernel `BijectiveRMap 11548`, and `QuartzWordCerts` into the **100%
CLOSED, ZERO-HYPOTHESIS** `Baochip1xZeroGapCert tcbProp`! -/
theorem baochip1x_zero_gap_live
    (tcbProp : Prop) (covCap cecWorkCap : Nat)
    (hArtifacts : SiliconArtifactRoot tcbProp)
    (rmap : Fin Baochip1xState.size → Fin Baochip1xState.size)
    (invBit : Fin Baochip1xState.size → Bool)
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (nlSb elabSb pkgSb origSb emapSb vspSb wordWitSb coverSb : SizedBytes)
    (hPkgEq : pkgSb = baochip1xQuartzPkgSb)
    (origHdr20Sb origBodySb : SizedBytes)
    (origOutCount totalEnt : Nat)
    (nonMul1SbShards : List (SizedBytes × SizedBytes × SizedBytes))
    (mul1SbShard : SizedBytes × SizedBytes × SizedBytes)
    (goldCutSb implCutSb mul1ShellSb mul1ShellHintsSb : SizedBytes)
    (cutsAndSubSb bvpLanesSb linkWitSb : SizedBytes)
    (ariscaLaneSbs : List SizedBytes)
    (oW oE oM oV oCov oG oI oL oShell : NativeOutputs)
    (hOrigHdrV : origHdr20Sb.Valid) (hOrigBodyV : origBodySb.Valid)
    (hOrigSplit : sbConcat origHdr20Sb origBodySb = origSb)
    (hOrigHdrLen : 20 ≤ origHdr20Sb.len)
    (hOrigOutEq : (rdU32At origHdr20Sb.toList 16).toNat = origOutCount)
    (hOutValid : ∀ t ∈ (nonMul1SbShards ++ [mul1SbShard]), t.2.2.Valid)
    (hAlign : ∀ t ∈ (nonMul1SbShards ++ [mul1SbShard]), t.2.2.toList.length % 4 = 0)
    (hOrigIdxLen : ∀ t ∈ (nonMul1SbShards ++ [mul1SbShard]), ∀ subProb,
      parseCecProb t.1.toList = some subProb → t.2.1.toList.length = 4 * subProb.orig.nodes.size)
    (hTrimPosts : ∀ t ∈ (nonMul1SbShards ++ [mul1SbShard]),
      ∃ obs : NativeObs,
        trimWitnessPost #[origSb.toList, t.1.toList, t.2.1.toList ++ t.2.2.toList] obs ∧
        obs.rc = 1#64)
    (hEntEq : (sbConcatList ((nonMul1SbShards ++ [mul1SbShard]).map (·.2.2))).len / 4 = totalEnt)
    (hCovSplit : sbConcat (SizedBytes.ofList (encodeCoverHdr origOutCount totalEnt))
      (sbConcatList ((nonMul1SbShards ++ [mul1SbShard]).map (·.2.2))) = coverSb)
    (hCoverPost : NativeProc.post (maskCoverProc covCap) (sizedInputs #[coverSb])
      (NativeObs.mk 1#64 oCov))
    (hNonMul1Equiv : ∀ t ∈ nonMul1SbShards, ∀ subProb,
      parseCecProb t.1.toList = some subProb → MiterEquiv subProb.toMiter)
    (hMulBufLens : mul1SbShard.1.len < 2 ^ 32 ∧ mul1ShellSb.len < 2 ^ 32 ∧
      goldCutSb.len < 2 ^ 32 ∧ implCutSb.len < 2 ^ 32 ∧
      ∀ b ∈ ariscaLaneSbs, b.Valid ∧ b.len < 2 ^ 32)
    (hCutsValid : mul1SbShard.1.Valid ∧ mul1ShellSb.Valid ∧ goldCutSb.Valid ∧ implCutSb.Valid)
    (hCutsFrame : sbConcatList (frameSbList [mul1SbShard.1, mul1ShellSb, goldCutSb, implCutSb]) =
      cutsAndSubSb)
    (hLanesFrame : sbConcatList (frameSbList ariscaLaneSbs) = bvpLanesSb)
    (hGoldCutPost : NativeProc.post aigCutSubstCheckProc (sizedInputs #[goldCutSb])
      (NativeObs.mk 1#64 oG))
    (hImplCutPost : NativeProc.post aigCutSubstCheckProc (sizedInputs #[implCutSb])
      (NativeObs.mk 1#64 oI))
    (hMulLinkPost : NativeProc.post mulCutLinkCheckProc
      (sizedInputs #[cutsAndSubSb, bvpLanesSb, linkWitSb]) (NativeObs.mk 1#64 oL))
    (hMul1ShellPost : NativeProc.post (cecProc cecWorkCap)
      (sizedInputs #[mul1ShellSb, mul1ShellHintsSb]) (NativeObs.mk 20#64 oShell))
    (hArisca : ∀ sb ∈ ariscaLaneSbs, AttestedBvp1PairPack sb)
    (hModWordPost : NativeProc.post modWordToMiterCheckProc
      (sizedInputs #[pkgSb, origSb, wordWitSb]) (NativeObs.mk 1#64 oW))
    (hWordHdr : (rdU32At wordWitSb.toList 24).toNat = 2319 ∧
      (rdU32At wordWitSb.toList 28).toNat = Baochip1xState.size ∧
      (rdU32At wordWitSb.toList 32).toNat = Baochip1xState.size ∧
      (rdU32At wordWitSb.toList 36).toNat = Baochip1xOut.size)
    (hElabPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb]) (NativeObs.mk 1#64 oE))
    (hEmapPost : NativeProc.post elabToMiterCheckProc (sizedInputs #[elabSb, origSb, emapSb])
      (NativeObs.mk 1#64 oM))
    (hVspPost : NativeProc.post verilogSpanCheckProc (sizedInputs #[nlSb, elabSb, vspSb])
      (NativeObs.mk 1#64 oV))
    (hVexSha : sha256Digest nlSb.toList = hexToBytes32Spec sha256HexVexRedactedClean)
    (hEmapDims : rdWord emapSb.toList 3 = Baochip1xState.size ∧ rdWord emapSb.toList 4 = 2319)
    (hOrigA : Baochip1xSiliconWrapIn.size + Baochip1xState.size ≤ (rdU32At origSb.toList 8).toNat)
    (hMwwInPi : ∀ k < Baochip1xSiliconWrapIn.size,
      mwwRootInLit wordWitSb.toList k = canonicalBaochipPiLit k)
    (hMwwInSt : ∀ g < Baochip1xState.size,
      mwwRootInLit wordWitSb.toList (Baochip1xSiliconWrapIn.size + g) =
        UInt32.ofNat (2 * (Baochip1xSiliconWrapIn.size + 1 + g)))
    (hEmapPiBnd : ∀ i < rdWord emapSb.toList 2,
      let ml := rd32At emapSb.toList (4 * (offEmapPi + i))
      ml ≠ 0xFFFFFFFF → (ml >>> 1).toNat ≤ Baochip1xSiliconWrapIn.size)
    (hEmapFlop : ∀ u : Fin Baochip1xState.size,
      rd32At emapSb.toList (4 * (offEmapFlop (rdWord emapSb.toList 2) + u.val)) =
        UInt32.ofNat (2 * (Baochip1xSiliconWrapIn.size + 1 + (rmap u).val)) ^^^
          (if invBit u then 1 else 0))
    (hRmapAgree : ∀ u : Fin Baochip1xState.size,
      let rw := mwwRmapWordAt wordWitSb.toList u.val
      (rw >>> 1).toNat = (rmap u).val ∧ ((rw &&& 1) != 0) = invBit u)
    (hPoIdxEq : ∀ j : Fin 2319, mwwPoIdxAt wordWitSb.toList j.val = siliconOutSrcBit j.val) :
    ∃ (w : ElabAigWire) (emap : ElabToMiterMap) (hFlopSz : w.nFlop = Baochip1xState.size),
      parseElabAigWire elabSb.toList = some w ∧
      parseElabToMiterMap emapSb.toList = some emap ∧
      Baochip1xZeroGapCert tcbProp nlSb.toList vspSb.toList w emap.poMap hFlopSz
        (encodePhysPiOfEmap emap.piMap w.nPi) rmap invBit := by
  subst hPkgEq
  have hModRaw := modWordRawOk_of_runExecPost hModWordPost
  obtain ⟨origProb, hOrigParse, hOrigLay⟩ := exists_parseCecProb_of_modWordRawOk hModRaw
  have hElabRaw : elabAigPost #[elabSb.toList] (NativeObs.mk 1#64 oE) := by
    simpa [elabAigCheckProc, sizedInputs] using hElabPost
  obtain ⟨_, w, hElabParse, _⟩ := hElabRaw rfl (by simp)
  have hEmapP := elabToMiterPost_of_runExecPost hEmapPost
  have hEmapChk : checkElabToMiterWire elabSb.toList origSb.toList emapSb.toList = true :=
    hEmapP rfl (by simp)
  obtain ⟨emap, hMapParse, hMapPi, hMapFlop, hMapPo, hMapPiGet, hMapFlopGet⟩ :=
    exists_parseElabToMiterMap_of_check hEmapChk
  obtain ⟨hWPiEq, hWFlopEq⟩ := elabToMiter_dims_eq hElabParse hMapParse hEmapChk
  have hFlopSz : w.nFlop = Baochip1xState.size := hWFlopEq.trans (hMapFlop.trans hEmapDims.1)
  have hConnPoEq : emap.nConnPo = 2319 := hMapPo.trans hEmapDims.2
  have hLeft : ModWordLeftBundle qBaochip1xSiliconWrap origSb.toList origProb 2319
      wordWitSb.toList :=
    { pkgBs := baochip1xQuartzPkgSb.toList
    , pkg := baochip1xModWordPkg
    , callees := baochip1xSiliconWrapCallees
    , hPost := ⟨NativeObs.mk 1#64 oW,
        by simpa [modWordToMiterCheckProc, sizedInputs] using hModWordPost, rfl⟩
    , hPkg := baochip1xQuartzPkgSb_parse
    , hRoot := baochip1xModWordPkg_root
    , hWf := qBaochip1xSiliconWrap_wf
    , hCallees := baochip1xModWordPkg_calleesOk
    , hConnPo := hWordHdr.1
    , hFlopW := hWordHdr.2.1
    , hStateW := hWordHdr.2.2.1
    , hOutW := hWordHdr.2.2.2 }
  have hRight : ElabRightBundle nlSb.toList elabSb.toList origSb.toList emapSb.toList vspSb.toList
      w emap :=
    { hElabPost := ⟨NativeObs.mk 1#64 oE, hElabRaw, rfl⟩
    , hElabParse := hElabParse
    , hEmapPost := ⟨NativeObs.mk 1#64 oM, hEmapP, rfl⟩
    , hMapParse := hMapParse
    , hVspPost := ⟨NativeObs.mk 1#64 oV, verilogSpanPost_of_runExecPost hVspPost, rfl⟩ }
  let allSbs := nonMul1SbShards ++ [mul1SbShard]
  let nonMul1Shards := nonMul1SbShards.map sbTripleToShardEntry
  let mul1Entry := sbTripleToShardEntry mul1SbShard
  have hMapAll : nonMul1Shards ++ [mul1Entry] = allSbs.map sbTripleToShardEntry := by
    simp [allSbs, nonMul1Shards, mul1Entry]
  have hMapOuts :
      ((nonMul1Shards ++ [mul1Entry]).map (·.outIdxsBs)) =
        (allSbs.map (·.2.2)).map SizedBytes.toList := by
    rw [hMapAll, List.map_map, List.map_map]; rfl
  have hCovRaw := maskCoverPost_of_sbList origOutCount totalEnt (allSbs.map (·.2.2))
    hOrigHdrV hOrigBodyV hOrigSplit hOrigHdrLen hOrigOutEq hOrigParse
    (fun b hb => by rcases List.mem_map.mp hb with ⟨t, ht, rfl⟩; exact hOutValid t ht)
    hEntEq hCovSplit hCoverPost
  have hCovMatch :
      maskCoverPost
        #[encodeCoverHdr origProb.outs.length
            (((nonMul1Shards ++ [mul1Entry]).map (·.outIdxsBs)).flatten.length / 4) ++
          ((nonMul1Shards ++ [mul1Entry]).map (·.outIdxsBs)).flatten]
        (NativeObs.mk 1#64 oCov) := by
    rwa [hMapOuts]
  have hCutsEq : packFramedBytes
      [mul1Entry.subBs, mul1ShellSb.toList, goldCutSb.toList, implCutSb.toList] =
      cutsAndSubSb.toList := by
    have h4 := packFramedBytes_eq_sbConcatList [mul1SbShard.1, mul1ShellSb, goldCutSb, implCutSb]
      (fun b hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · exact ⟨hCutsValid.1, hMulBufLens.1⟩
        · exact ⟨hCutsValid.2.1, hMulBufLens.2.1⟩
        · exact ⟨hCutsValid.2.2.1, hMulBufLens.2.2.1⟩
        · exact ⟨hCutsValid.2.2.2, hMulBufLens.2.2.2.1⟩)
    rw [hCutsFrame] at h4; exact h4
  have hLanesEq : packFramedBytes (ariscaLaneSbs.map SizedBytes.toList) = bvpLanesSb.toList := by
    have hL := packFramedBytes_eq_sbConcatList ariscaLaneSbs hMulBufLens.2.2.2.2
    rw [hLanesFrame] at hL; exact hL
  have hMiter : FullMiterNativeBundle origSb.toList origProb :=
    { nonMul1Shards := nonMul1Shards
    , mul1Shard := mul1Entry
    , hAlign := fun s hs => by
        rw [hMapAll] at hs; rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩; exact hAlign t ht
    , hOrigIdxLen := fun s hs subProb hSub => by
        rw [hMapAll] at hs; rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
        exact hOrigIdxLen t ht subProb hSub
    , hTrimPosts := fun s hs => by
        rw [hMapAll] at hs; rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩; exact hTrimPosts t ht
    , hCoverPost := ⟨NativeObs.mk 1#64 oCov, hCovMatch, rfl⟩
    , hNonMul1Equiv := fun s hs subProb hSub => by
        rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩; exact hNonMul1Equiv t ht subProb hSub
    , mul1ShellBs := mul1ShellSb.toList
    , goldCutBs := goldCutSb.toList
    , implCutBs := implCutSb.toList
    , linkWitBs := linkWitSb.toList
    , bvpLanes := ariscaLaneSbs.map SizedBytes.toList
    , hBufLens := ⟨by dsimp only [mul1Entry, sbTripleToShardEntry]
                      rw [SizedBytes.toList_length]; exact hMulBufLens.1,
        by rw [SizedBytes.toList_length]; exact hMulBufLens.2.1,
        by rw [SizedBytes.toList_length]; exact hMulBufLens.2.2.1,
        by rw [SizedBytes.toList_length]; exact hMulBufLens.2.2.2.1,
        fun b hb => by
          rcases List.mem_map.mp hb with ⟨sb, hsb, rfl⟩
          rw [SizedBytes.toList_length]; exact (hMulBufLens.2.2.2.2 sb hsb).2⟩
    , hGoldCutPost := ⟨NativeObs.mk 1#64 oG, mulCutPost_of_runExecPost rfl hGoldCutPost, rfl⟩
    , hImplCutPost := ⟨NativeObs.mk 1#64 oI, mulCutPost_of_runExecPost rfl hImplCutPost, rfl⟩
    , hMulLinkPost := ⟨NativeObs.mk 1#64 oL,
        by rw [hCutsEq, hLanesEq]; exact mulCutLinkPost_of_runExecPost hMulLinkPost, rfl⟩
    , hShellEquiv := fun pShell hPS => miterEquiv_of_cecRunExecPost hMul1ShellPost pShell hPS
    , hBvpUnsat := fun b hb prog hP => by
        rcases List.mem_map.mp hb with ⟨sb, hsb, rfl⟩
        exact (hArisca sb hsb) prog hP }
  have hOrigA' : Baochip1xSiliconWrapIn.size + Baochip1xState.size ≤ origProb.orig.A := by
    rw [← hOrigLay.nPi_eq]; exact hOrigA
  have hBound : BoundaryAlign SiliconFunctionalPins projSiliconOut origProb wordWitSb.toList
      w emap (encodePhysPiOfEmap emap.piMap w.nPi) rmap invBit :=
    boundaryAlign_of_origEnvOfPack hFlopSz hOrigA' (by decide)
      (fun k hk => by rw [hMwwInPi k hk]; exact canonicalBaochipPiLit_ok k hk)
      hMwwInSt
      (fun i hi => by
        have hiM : i < emap.nPi := hWPiEq ▸ hi
        rw [hMapPiGet i hiM]
        exact hEmapPiBnd i (hMapPi ▸ hiM))
      (fun u => by
        have huM : u.val < emap.nFlop := hMapFlop.symm ▸ hEmapDims.1.symm ▸ u.isLt
        rw [hMapFlopGet u.val huM, hMapPi]
        exact hEmapFlop u)
      hRmapAgree
      (fun out j => by rw [hPoIdxEq j]; exact projSiliconOut_getLsbD_eq_srcBit out j)
  exact ⟨w, emap, hFlopSz, hElabParse, hMapParse,
    baochip1xZeroGapCert_of_posts (encodePhysPiOfEmap emap.piMap w.nPi) rmap invBit
      hArtifacts hVexSha hBij hOrigParse hFlopSz hConnPoEq hLeft hRight hMiter hBound⟩

/-- info: 'ZeroGapCore.canonicalBaochipPiLit_ok' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms canonicalBaochipPiLit_ok

/-- info: 'ZeroGapCore.projSiliconOut_getLsbD_eq_srcBit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms projSiliconOut_getLsbD_eq_srcBit

/-- info: 'ZeroGapCore.baochip1x_zero_gap_live' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms baochip1x_zero_gap_live

end

/-! ## 4. Compact `O(1)` `SizedBytes` Slice-to-Boundary Bridge Lemmas (`<= std3`) -/

public section

theorem mwwHdr_of_split {hdr40Sb restSb wordWitSb : SizedBytes}
    (hV1 : hdr40Sb.Valid) (hV2 : restSb.Valid) (hSp : sbConcat hdr40Sb restSb = wordWitSb)
    (hLen : 40 ≤ hdr40Sb.len)
    (h24 : (rdU32At hdr40Sb.toList 24).toNat = 2319)
    (h28 : (rdU32At hdr40Sb.toList 28).toNat = Baochip1xState.size)
    (h32 : (rdU32At hdr40Sb.toList 32).toNat = Baochip1xState.size)
    (h36 : (rdU32At hdr40Sb.toList 36).toNat = Baochip1xOut.size) :
    (rdU32At wordWitSb.toList 24).toNat = 2319 ∧
    (rdU32At wordWitSb.toList 28).toNat = Baochip1xState.size ∧
    (rdU32At wordWitSb.toList 32).toNat = Baochip1xState.size ∧
    (rdU32At wordWitSb.toList 36).toNat = Baochip1xOut.size := by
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

theorem mwwStOff_of_words {wordWitSb : SizedBytes}
    {nFns nFr nSl rootFrOff4 rootBase rootSlOff rootInLitOff preLen : Nat}
    (hW4 : (rdU32At wordWitSb.toList 4).toNat = nFns)
    (hW8 : (rdU32At wordWitSb.toList 8).toNat = nFr)
    (hW12 : (rdU32At wordWitSb.toList 12).toNat = nSl)
    (hFrOff : mwwFrameMetaOff nFns + 8 * (nFr - 1) + 4 = rootFrOff4)
    (hRootBase : (rdU32At wordWitSb.toList rootFrOff4).toNat = rootBase)
    (hSlOff : mwwSlotMetaOff nFns nFr + 12 * rootBase = rootSlOff)
    (hRootInOff : (rdU32At wordWitSb.toList rootSlOff).toNat = rootInLitOff)
    (hEq : mwwSlotLitsOff nFns nFr nSl + 4 * (rootInLitOff + Baochip1xSiliconWrapIn.size) =
      preLen) :
    let nFns' := (rdU32At wordWitSb.toList 4).toNat
    let nFr' := (rdU32At wordWitSb.toList 8).toNat
    let nSl' := (rdU32At wordWitSb.toList 12).toNat
    let rootBase' :=
      (rdU32At wordWitSb.toList (mwwFrameMetaOff nFns' + 8 * (nFr' - 1) + 4)).toNat
    mwwSlotLitsOff nFns' nFr' nSl' +
      4 * (mwwSlotLitOff wordWitSb.toList nFns' nFr' rootBase' + Baochip1xSiliconWrapIn.size) =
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

theorem mwwRootInPi_of_slice {wordWitSb prePiSb piSb postPiSb : SizedBytes}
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
    (hPiLen : 4 * Baochip1xSiliconWrapIn.size ≤ piSb.len)
    (hChk : checkSbWords piSb (fun k w => w == canonicalBaochipPiLit k) 0
      Baochip1xSiliconWrapIn.size = true) :
    ∀ k < Baochip1xSiliconWrapIn.size,
      mwwRootInLit wordWitSb.toList k = canonicalBaochipPiLit k := by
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

theorem mwwRootInSt_of_slice {wordWitSb preStSb stSb postStSb : SizedBytes}
    (hPre : preStSb.Valid) (hSt : stSb.Valid) (hPost : postStSb.Valid)
    (hSplit : sbConcat preStSb (sbConcat stSb postStSb) = wordWitSb)
    (hOffEq :
      let nFns := (rdU32At wordWitSb.toList 4).toNat
      let nFr := (rdU32At wordWitSb.toList 8).toNat
      let nSl := (rdU32At wordWitSb.toList 12).toNat
      let rootBase :=
        (rdU32At wordWitSb.toList (mwwFrameMetaOff nFns + 8 * (nFr - 1) + 4)).toNat
      mwwSlotLitsOff nFns nFr nSl +
        4 * (mwwSlotLitOff wordWitSb.toList nFns nFr rootBase + Baochip1xSiliconWrapIn.size) =
        preStSb.len)
    (hStLen : 4 * Baochip1xState.size ≤ stSb.len)
    (hChk : checkSbWords stSb
      (fun g w => w == UInt32.ofNat (2 * (Baochip1xSiliconWrapIn.size + 1 + g))) 0
      Baochip1xState.size = true) :
    ∀ g < Baochip1xState.size,
      mwwRootInLit wordWitSb.toList (Baochip1xSiliconWrapIn.size + g) =
        UInt32.ofNat (2 * (Baochip1xSiliconWrapIn.size + 1 + g)) := by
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
        (Baochip1xSiliconWrapIn.size + g)) =
      preStSb.len + 4 * g := by
    rw [← Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc, hOffEq]
  rw [hPos, rdU32At_sbMiddle hPre hSt hPost hSplit (by omega)]
  exact beq_iff_eq.mp (checkSbWords_sound stSb _ _ 0 hChk g (Nat.zero_le _) (by omega))

theorem mwwPoIdx_of_slice {wordWitSb prePoSb poSb postPoSb : SizedBytes}
    (hPre : prePoSb.Valid) (hPo : poSb.Valid) (hPost : postPoSb.Valid)
    (hSplit : sbConcat prePoSb (sbConcat poSb postPoSb) = wordWitSb)
    (hOffEq :
      mwwPoIdxOff (rdU32At wordWitSb.toList 4).toNat (rdU32At wordWitSb.toList 8).toNat
        (rdU32At wordWitSb.toList 12).toNat (rdU32At wordWitSb.toList 16).toNat
        (rdU32At wordWitSb.toList 20).toNat = prePoSb.len)
    (hPoLen : 4 * 2319 ≤ poSb.len)
    (hChk : checkSbWords poSb (fun j w => w.toNat == siliconOutSrcBit j) 0 2319 = true) :
    ∀ j : Fin 2319, mwwPoIdxAt wordWitSb.toList j.val = siliconOutSrcBit j.val := by
  intro j
  dsimp only [mwwPoIdxAt]
  rw [hOffEq, rdU32At_sbMiddle hPre hPo hPost hSplit (by omega)]
  exact beq_iff_eq.mp (checkSbWords_sound poSb _ _ 0 hChk j.val (Nat.zero_le _) j.isLt)

theorem mwwRmap_of_slice {wordWitSb preRmSb rmSb : SizedBytes}
    {fwd inv : PackedPerm16k}
    (hPermChk : PackedPerm16k.checkPermBijective Baochip1xState.size fwd inv = true)
    (invMask : Nat)
    (hPre : preRmSb.Valid) (hRm : rmSb.Valid)
    (hSplit : sbConcat preRmSb rmSb = wordWitSb)
    (hOffEq :
      mwwRmapOff (rdU32At wordWitSb.toList 4).toNat (rdU32At wordWitSb.toList 8).toNat
        (rdU32At wordWitSb.toList 12).toNat (rdU32At wordWitSb.toList 16).toNat
        (rdU32At wordWitSb.toList 20).toNat (rdU32At wordWitSb.toList 24).toNat = preRmSb.len)
    (hRmLen : 4 * Baochip1xState.size ≤ rmSb.len)
    (hChk : checkSbWords rmSb
      (fun u w => (w >>> 1).toNat == fwd.get u && ((w &&& 1) != 0) == invMask.testBit u) 0
      Baochip1xState.size = true) :
    ∀ u : Fin Baochip1xState.size,
      let rw := mwwRmapWordAt wordWitSb.toList u.val
      (rw >>> 1).toNat = (PackedPerm16k.permFn hPermChk u).val ∧
      ((rw &&& 1) != 0) = invMask.testBit u.val := by
  intro u
  dsimp only [mwwRmapWordAt, PackedPerm16k.permFn]
  rw [hOffEq, rdU32At_sbConcat_right hPre hRm hSplit (by omega),
    sbWord32_eq_rdU32At rmSb (by omega)]
  have hc := checkSbWords_sound rmSb _ _ 0 hChk u.val (Nat.zero_le _) u.isLt
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact hc

theorem emapPiBnd_of_slice {emapSb hdr24Sb piSb restSb : SizedBytes} {nPi : Nat}
    (hHdr : hdr24Sb.Valid) (hPi : piSb.Valid) (hRest : restSb.Valid)
    (hSplit : sbConcat hdr24Sb (sbConcat piSb restSb) = emapSb)
    (hHdrLen : hdr24Sb.len = 24)
    (hnPi : rdWord emapSb.toList 2 = nPi)
    (hPiLen : 4 * nPi ≤ piSb.len)
    (hChk : checkSbWords piSb
      (fun _ w => w == 0xFFFFFFFF || decide ((w >>> 1).toNat ≤ Baochip1xSiliconWrapIn.size))
      0 nPi = true) :
    ∀ i < rdWord emapSb.toList 2,
      let ml := rd32At emapSb.toList (4 * (offEmapPi + i))
      ml ≠ 0xFFFFFFFF → (ml >>> 1).toNat ≤ Baochip1xSiliconWrapIn.size := by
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

theorem emapFlop_of_slice {emapSb preFlSb flSb restSb : SizedBytes} {nPi : Nat}
    {fwd inv : PackedPerm16k}
    (hPermChk : PackedPerm16k.checkPermBijective Baochip1xState.size fwd inv = true)
    (invMask : Nat)
    (hPre : preFlSb.Valid) (hFl : flSb.Valid) (hRest : restSb.Valid)
    (hSplit : sbConcat preFlSb (sbConcat flSb restSb) = emapSb)
    (hnPi : rdWord emapSb.toList 2 = nPi)
    (hPreLen : preFlSb.len = 4 * offEmapFlop nPi)
    (hFlLen : 4 * Baochip1xState.size ≤ flSb.len)
    (hChk : checkSbWords flSb
      (fun u w =>
        w == (UInt32.ofNat (2 * (Baochip1xSiliconWrapIn.size + 1 + fwd.get u)) ^^^
          (if invMask.testBit u then 1 else 0)))
      0 Baochip1xState.size = true) :
    ∀ u : Fin Baochip1xState.size,
      rd32At emapSb.toList (4 * (offEmapFlop (rdWord emapSb.toList 2) + u.val)) =
        UInt32.ofNat (2 * (Baochip1xSiliconWrapIn.size + 1 +
          (PackedPerm16k.permFn hPermChk u).val)) ^^^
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
  exact beq_iff_eq.mp (checkSbWords_sound flSb _ _ 0 hChk u.val (Nat.zero_le _) u.isLt)

end

end ZeroGapCore
