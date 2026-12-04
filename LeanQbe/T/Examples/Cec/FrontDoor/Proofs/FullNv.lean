/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Link
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
public import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# Front-Door Non-Vacuity Witnesses (`Cec/FrontDoor/Proofs/FullNv.lean`)

Establishes both static (`NV-0`) and kernel-reduced `Func.wp` (`NV-1`, via `NvKit.InterpPin.runCall`
over `cecFrontDoorLinkedMod`) non-vacuity witnesses for `cec_check_aiger_pair` across all three
combinational/sequential outcomes (`<= std3`):
1. **Combinational `L = 0` accept (`20#64`):** `x0 & x1` (1 gate) vs
   `(x0 & x1) & (x0 & x1)` (2 gates).
2. **Combinational `L = 0` CEX (`10#64`):** `x0 & x1` vs `x0` with `CEH2` `CEC_OP_CEX_PI` hint
   (`x0 = 1, x1 = 0`).
3. **Sequential `L = 1` accept (`20#64`):** 1-PI / 1-latch AIG pair with explicit `RMAP1` mapping
   `impl` latch `0` to `gold` latch `0`, yielding `TraceEquiv` under `rm.toRegCorr`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs (toPairDesc cecPairDescMem_eq_At)
open LeanQbe.T.Examples.Cec.FrontDoor.Link

/-! ## 1. Concrete Binary AIGER, `RMAP1` & `CEH2` Fixtures -/

/-- `L = 0` gold circuit (`I = 2, L = 0, O = 1, A = 1`): `"aig 3 2 0 1 1\n6\n"` + `[2, 2]`. -/
@[expose] public def combGoldBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x33, 0x20, 0x32, 0x20, 0x30, 0x20, 0x31, 0x20, 0x31, 0x0a
  , 0x36, 0x0a, 0x02, 0x02 ]

/-- `L = 0` impl circuit (`I = 2, L = 0, O = 1, A = 2`): `"aig 4 2 0 1 2\n8\n"` + `[2, 2, 2, 0]`. -/
@[expose] public def combImplBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x34, 0x20, 0x32, 0x20, 0x30, 0x20, 0x31, 0x20, 0x32, 0x0a
  , 0x38, 0x0a, 0x02, 0x02, 0x02, 0x00 ]

/-- `L = 0` non-equiv impl (`I = 2, L = 0, O = 1, A = 0`): `"aig 2 2 0 1 0\n2\n"`. -/
@[expose] public def neImplBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x32, 0x20, 0x32, 0x20, 0x30, 0x20, 0x31, 0x20, 0x30, 0x0a
  , 0x32, 0x0a ]

/-- `CEH2` counterexample hint (`CEC_OP_CEX_PI = 5`, `op_len = 8`, `n_words = 1`, `x0 = 1`). -/
@[expose] public def neCexHintsBs : List UInt8 :=
  [ 0x43, 0x45, 0x48, 0x32
  , 1, 0, 0, 0
  , 5, 0, 0, 0
  , 8, 0, 0, 0
  , 1, 0, 0, 0
  , 1, 0, 0, 0 ]

/-- `L = 1` gold seq (`I = 1, L = 1, O = 1, A = 1`): `"aig 3 1 1 1 1\n6\n6\n"` + `[2, 2]`. -/
@[expose] public def seqGoldBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x33, 0x20, 0x31, 0x20, 0x31, 0x20, 0x31, 0x20, 0x31, 0x0a
  , 0x36, 0x0a, 0x36, 0x0a, 0x02, 0x02 ]

/-- `L = 1` impl seq (`I = 1, L = 1, O = 1, A = 2`): `"aig 4 1 1 1 2\n8\n8\n"` + `[2, 2, 2, 0]`. -/
@[expose] public def seqImplBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x34, 0x20, 0x31, 0x20, 0x31, 0x20, 0x31, 0x20, 0x32, 0x0a
  , 0x38, 0x0a, 0x38, 0x0a, 0x02, 0x02, 0x02, 0x00 ]

/-- Explicit `RMAP1` mapping `L1 = 1` latch `0` identically to `gold` latch `0` (`0` PI consts). -/
@[expose] public def seqRmapBs : List UInt8 :=
  [ 0x52, 0x4D, 0x50, 0x31
  , 1, 0, 0, 0
  , 1, 0, 0, 0
  , 0, 0, 0, 0
  , 0, 0, 0, 0 ]

/-- Parsed `L = 0` gold AIGER. -/
@[expose] public def combGoldSeq : AigerSeq :=
  { I := 2, L := 0, O := 1, A := 1, latchNext := #[], latchReset := #[],
    outs := #[6], ands := #[(2, 4)] }

/-- Parsed `L = 0` impl AIGER. -/
@[expose] public def combImplSeq : AigerSeq :=
  { I := 2, L := 0, O := 1, A := 2, latchNext := #[], latchReset := #[],
    outs := #[8], ands := #[(2, 4), (6, 6)] }

/-- Parsed `L = 0` non-equiv impl AIGER. -/
@[expose] public def neImplSeq : AigerSeq :=
  { I := 2, L := 0, O := 1, A := 0, latchNext := #[], latchReset := #[],
    outs := #[2], ands := #[] }

/-- Parsed `L = 1` gold AIGER. -/
@[expose] public def seqGoldSeq : AigerSeq :=
  { I := 1, L := 1, O := 1, A := 1, latchNext := #[6], latchReset := #[.zero],
    outs := #[6], ands := #[(2, 4)] }

/-- Parsed `L = 1` impl AIGER. -/
@[expose] public def seqImplSeq : AigerSeq :=
  { I := 1, L := 1, O := 1, A := 2, latchNext := #[8], latchReset := #[.zero],
    outs := #[8], ands := #[(2, 4), (6, 6)] }

/-- Parsed `RMAP1` for `seqRmapBs`. -/
@[expose] public def seqRmap : RMap :=
  { entries := #[.goldBit 0 false], piConsts := [] }

/-- Empty `RMap` for `L = 0`. -/
@[expose] public def emptyRmap : RMap :=
  { entries := #[], piConsts := [] }

public theorem combGold_parse : parseAigerSeq combGoldBs = some combGoldSeq := by
  t_kernel_rfl

public theorem combImpl_parse : parseAigerSeq combImplBs = some combImplSeq := by
  t_kernel_rfl

public theorem neImpl_parse : parseAigerSeq neImplBs = some neImplSeq := by
  t_kernel_rfl

public theorem seqGold_parse : parseAigerSeq seqGoldBs = some seqGoldSeq := by
  t_kernel_rfl

public theorem seqImpl_parse : parseAigerSeq seqImplBs = some seqImplSeq := by
  t_kernel_rfl

public theorem seqRmap_parse : parseRMap seqRmapBs 1 1 1 = some seqRmap := by
  t_kernel_rfl

public theorem emptyRmap_parse : parseRMap [] 2 0 0 = some emptyRmap := by
  t_kernel_rfl

private theorem eval_2pi_3g_6_10 (ρ : Nat → Bool) :
    ({ A := 2, nodes := #[(2, 4), (2, 4), (8, 8)] } : Aig).evalLit ρ 6 =
    ({ A := 2, nodes := #[(2, 4), (2, 4), (8, 8)] } : Aig).evalLit ρ 10 := by
  dsimp only [Aig.evalLit, Aig.evalNode, Aig.evalNodes, Aig.initVals]
  rw [show (Array.ofFn (n := 2 + 1) fun (i : Fin (2 + 1)) =>
      if i.val == 0 then false else ρ i.val) = #[false, ρ 1, ρ 2] by
    ext i _ _
    · rfl
    · rcases i with _ | _ | _ | i <;> first | rfl | omega]
  cases ρ 1 <;> cases ρ 2 <;> decide

private theorem combProb_eq :
    buildStepMiterProb combGoldSeq combImplSeq emptyRmap =
      some { orig := { A := 2, nodes := #[(2, 4), (2, 4), (8, 8)] }, outs := [(6, 10)] } := by
  t_kernel_rfl

private theorem neProb_eq :
    buildStepMiterProb combGoldSeq neImplSeq emptyRmap =
      some { orig := { A := 2, nodes := #[(2, 4)] }, outs := [(6, 2)] } := by
  t_kernel_rfl

private theorem seqProb_eq :
    buildStepMiterProb seqGoldSeq seqImplSeq seqRmap =
      some { orig := { A := 2, nodes := #[(2, 4), (2, 4), (8, 8)] }
           , outs := [(6, 10), (6, 10)] } := by
  t_kernel_rfl

/-- Static `NV-0` equivalence certificate for `(combGoldBs, combImplBs)`. -/
public theorem fd_nv_comb_equiv :
    ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
      parseAigerSeq combGoldBs = some g0 ∧
      parseAigerSeq combImplBs = some g1 ∧
      parseRMap [] g0.I g0.L g1.L = some rm ∧
      buildStepMiterProb g0 g1 rm = some p ∧
      MiterEquiv p.toMiter := by
  refine ⟨combGoldSeq, combImplSeq, emptyRmap, _,
    combGold_parse, combImpl_parse, emptyRmap_parse, combProb_eq, ?_⟩
  intro ρ q hq
  simp only [CecProb.toMiter, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  exact eval_2pi_3g_6_10 ρ

/-- Static `NV-0` non-equivalence certificate for `(combGoldBs, neImplBs)`. -/
public theorem fd_nv_comb_nonequiv :
    ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
      parseAigerSeq combGoldBs = some g0 ∧
      parseAigerSeq neImplBs = some g1 ∧
      parseRMap [] g0.I g0.L g1.L = some rm ∧
      buildStepMiterProb g0 g1 rm = some p ∧
      MiterNonEquiv p.toMiter := by
  refine ⟨combGoldSeq, neImplSeq, emptyRmap, _,
    combGold_parse, neImpl_parse, emptyRmap_parse, neProb_eq, ?_⟩
  refine ⟨fun i => i == 1, (6, 2), List.mem_cons_self, ?_⟩
  decide

/-- Static `NV-0` step-miter equivalence certificate for `(seqGoldBs, seqImplBs, seqRmapBs)`. -/
public theorem fd_nv_seq_equiv :
    ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
      parseAigerSeq seqGoldBs = some g0 ∧
      parseAigerSeq seqImplBs = some g1 ∧
      parseRMap seqRmapBs g0.I g0.L g1.L = some rm ∧
      buildStepMiterProb g0 g1 rm = some p ∧
      MiterEquiv p.toMiter := by
  refine ⟨seqGoldSeq, seqImplSeq, seqRmap, _,
    seqGold_parse, seqImpl_parse, seqRmap_parse, seqProb_eq, ?_⟩
  intro ρ q hq
  simp only [CecProb.toMiter, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> exact eval_2pi_3g_6_10 ρ

/-! ## 2. Generic `4096`-Byte Depth-12 `SlabMem` & `Mem 64` Case Runner -/

@[expose] public def fdNvDescPtr : BitVec 64 := 0x1000#64
@[expose] public def fdNvAig0Ptr : BitVec 64 := 0x1040#64
@[expose] public def fdNvWorkPtr : BitVec 64 := 0x1400#64
@[expose] public def fdNvWorkCap : BitVec 64 := 0x800#64

/-- Parameterized concrete test layout inside a contiguous `3072`-byte (`depth = 12`) slab. -/
public structure FdNvCase where
  aig0Bs : List UInt8
  aig1Bs : List UInt8
  rmapBs : List UInt8
  hintsBs : List UInt8
  hPre : 64 + aig0Bs.length + aig1Bs.length + rmapBs.length + hintsBs.length ≤ 1024

@[expose] public def FdNvCase.aig1Ptr (c : FdNvCase) : BitVec 64 :=
  fdNvAig0Ptr + BitVec.ofNat 64 c.aig0Bs.length

@[expose] public def FdNvCase.rmapPtr (c : FdNvCase) : BitVec 64 :=
  c.aig1Ptr + BitVec.ofNat 64 c.aig1Bs.length

@[expose] public def FdNvCase.hintsPtr (c : FdNvCase) : BitVec 64 :=
  c.rmapPtr + BitVec.ofNat 64 c.rmapBs.length

@[expose] public def FdNvCase.desc (c : FdNvCase) : CecPairDescState where
  aig0_ptr := fdNvAig0Ptr
  aig0_len := BitVec.ofNat 64 c.aig0Bs.length
  aig1_ptr := c.aig1Ptr
  aig1_len := BitVec.ofNat 64 c.aig1Bs.length
  rmap_ptr := c.rmapPtr
  rmap_len := BitVec.ofNat 64 c.rmapBs.length
  work_ptr := fdNvWorkPtr
  work_cap := fdNvWorkCap

@[expose] public def FdNvCase.descBs (c : FdNvCase) : List UInt8 :=
  let d := c.desc
  Int.toBytes 8 d.aig0_ptr.toInt ++ Int.toBytes 8 d.aig0_len.toInt ++
    (Int.toBytes 8 d.aig1_ptr.toInt ++ Int.toBytes 8 d.aig1_len.toInt) ++
    (Int.toBytes 8 d.rmap_ptr.toInt ++ Int.toBytes 8 d.rmap_len.toInt ++
      (Int.toBytes 8 d.work_ptr.toInt ++ Int.toBytes 8 d.work_cap.toInt))

@[expose] public def FdNvCase.preBs (c : FdNvCase) : List UInt8 :=
  c.descBs ++ c.aig0Bs ++ c.aig1Bs ++ c.rmapBs ++ c.hintsBs

@[expose] public def FdNvCase.padPtr (c : FdNvCase) : BitVec 64 :=
  c.hintsPtr + BitVec.ofNat 64 c.hintsBs.length

@[expose] public def FdNvCase.padBs (c : FdNvCase) : List UInt8 :=
  List.replicate (1024 - c.preBs.length) (0 : UInt8)

@[expose] public def fdNvWorkBs : List UInt8 :=
  List.replicate 2048 (0 : UInt8)

@[expose] public def FdNvCase.slabBytes (c : FdNvCase) : List UInt8 :=
  c.preBs ++ c.padBs ++ fdNvWorkBs

@[expose] public def FdNvCase.mem (c : FdNvCase) : Mem 64 :=
  c.slabBytes.At fdNvDescPtr

@[expose] public def FdNvCase.slab (c : FdNvCase) : SlabMem where
  base := fdNvDescPtr
  depth := 12
  len := 3072
  tree := BTree.setBytesAux 12 (BTree.zero 12) 0 c.preBs

private theorem FdNvCase.descBs_eq (c : FdNvCase) :
    c.descBs = (toPairDesc c.desc).toBytes := rfl

private theorem FdNvCase.descBs_len_eq (c : FdNvCase) :
    c.descBs.length = 64 := by
  simp only [FdNvCase.descBs, List.length_append, Int.toBytes_length]

private theorem FdNvCase.preBs_len_eq (c : FdNvCase) :
    c.preBs.length =
      64 + c.aig0Bs.length + c.aig1Bs.length + c.rmapBs.length + c.hintsBs.length := by
  simp only [FdNvCase.preBs, FdNvCase.descBs_len_eq, List.length_append]

private theorem FdNvCase.preBs_len_le (c : FdNvCase) : c.preBs.length ≤ 1024 := by
  rw [c.preBs_len_eq]; exact c.hPre

public theorem FdNvCase.slabBytes_len (c : FdNvCase) : c.slabBytes.length = 3072 := by
  have hp := c.preBs_len_le
  simp only [FdNvCase.slabBytes, FdNvCase.padBs, fdNvWorkBs, List.length_append,
    List.length_replicate]
  omega

public theorem FdNvCase.slab_rel (c : FdNvCase) : c.slab.Rel c.mem := by
  refine ⟨by dsimp [FdNvCase.slab]; decide, by dsimp [FdNvCase.slab]; decide,
    by dsimp only [FdNvCase.slab]; exact BTree.setBytesAux_wf (BTree.zero_wf 12) _ _, fun p => ?_⟩
  have hlen := c.slabBytes_len
  have hPreLe := c.preBs_len_le
  dsimp only [FdNvCase.mem]
  rw [get?_At c.slabBytes fdNvDescPtr p (by rw [hlen]; decide)]
  dsimp only [FdNvCase.slab]
  suffices h : ∀ idx : Nat,
      c.slabBytes[idx]? =
        if idx < 3072 then
          some (BTree.get 12 (BTree.setBytesAux 12 (BTree.zero 12) 0 c.preBs) idx)
        else none from h _
  intro idx
  by_cases hlt : idx < 3072
  · simp only [hlt, ↓reduceIte]
    rw [FdNvCase.slabBytes, List.append_assoc]
    by_cases hw : idx < c.preBs.length
    · rw [List.getElem?_append_left hw, List.getElem?_eq_getElem hw]
      have hB := BTree.get_setBytesAux_in (BTree.zero_wf 12) (off := 0) (k := idx)
        (bs := c.preBs) (by omega) hw
      rw [Nat.zero_add] at hB
      rw [hB]
    · have hPadLen : c.padBs.length = 1024 - c.preBs.length := List.length_replicate
      have hWorkLen : fdNvWorkBs.length = 2048 := List.length_replicate
      rw [List.getElem?_append_right (by omega)]
      have hZero : (c.padBs ++ fdNvWorkBs)[idx - c.preBs.length]? = some (0 : UInt8) := by
        rcases Nat.lt_or_ge (idx - c.preBs.length) c.padBs.length with hltP | hgeP
        · have hP : idx - c.preBs.length < 1024 - c.preBs.length := by omega
          rw [List.getElem?_append_left hltP]
          change (List.replicate (1024 - c.preBs.length) (0 : UInt8))[idx - c.preBs.length]? = _
          rw [List.getElem?_replicate]
          simp only [hP, ↓reduceIte]
        · have hW : idx - c.preBs.length - c.padBs.length < 2048 := by omega
          rw [List.getElem?_append_right hgeP]
          change (List.replicate 2048 (0 : UInt8))[idx - c.preBs.length - c.padBs.length]? = _
          rw [List.getElem?_replicate]
          simp only [hW, ↓reduceIte]
      rw [hZero]
      rw [BTree.get_setBytesAux_out (BTree.zero_wf 12) (by omega) (by omega)
        (Or.inr (by omega)), BTree.get_zero]
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (by omega)

private theorem bv64_add_ofNat_assoc (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem FdNvCase.mem_sep (c : FdNvCase) :
    (cecPairDescMem fdNvDescPtr c.desc ⋆ bytesMem c.desc.aig0_ptr c.aig0Bs ⋆
      bytesMem c.desc.aig1_ptr c.aig1Bs ⋆ bytesMem c.desc.rmap_ptr c.rmapBs ⋆
      bytesMem c.hintsPtr c.hintsBs ⋆ bytesMem c.desc.work_ptr fdNvWorkBs ⋆
      bytesMem c.padPtr c.padBs) c.mem := by
  have hPreLe := c.preBs_len_le
  have hPreEq := c.preBs_len_eq
  have hdLen : c.descBs.length = 64 := c.descBs_len_eq
  have hPadLen : c.padBs.length = 1024 - c.preBs.length := List.length_replicate
  have hwLen : fdNvWorkBs.length = 2048 := List.length_replicate
  have hself : Eq (c.slabBytes.At fdNvDescPtr) c.mem := rfl
  have h1 := Mem.At_append_sep (c.preBs ++ c.padBs) fdNvWorkBs fdNvDescPtr
    (by simp only [List.length_append, hPadLen, hwLen]; omega)
  have h2 := Mem.At_append_sep c.preBs c.padBs fdNvDescPtr
    (by rw [hPadLen]; omega)
  have h3 := Mem.At_append_sep (c.descBs ++ c.aig0Bs ++ c.aig1Bs ++ c.rmapBs) c.hintsBs fdNvDescPtr
    (by simp only [List.length_append, hdLen] at *; omega)
  have h4 := Mem.At_append_sep (c.descBs ++ c.aig0Bs ++ c.aig1Bs) c.rmapBs fdNvDescPtr
    (by simp only [List.length_append, hdLen] at *; omega)
  have h5 := Mem.At_append_sep (c.descBs ++ c.aig0Bs) c.aig1Bs fdNvDescPtr
    (by simp only [List.length_append, hdLen] at *; omega)
  have h6 := Mem.At_append_sep c.descBs c.aig0Bs fdNvDescPtr
    (by simp only [List.length_append, hdLen] at *; omega)
  have hwk : fdNvDescPtr + BitVec.ofNat 64 (c.preBs ++ c.padBs).length = c.desc.work_ptr := by
    rw [List.length_append, hPadLen, show c.preBs.length + (1024 - c.preBs.length) = 1024 by omega]
    rfl
  have hpd : fdNvDescPtr + BitVec.ofNat 64 c.preBs.length = c.padPtr := by
    rw [hPreEq]
    simp only [FdNvCase.padPtr, FdNvCase.hintsPtr, FdNvCase.rmapPtr, FdNvCase.aig1Ptr]
    rw [← bv64_add_ofNat_assoc, ← bv64_add_ofNat_assoc, ← bv64_add_ofNat_assoc,
      ← bv64_add_ofNat_assoc]
    rfl
  have ha0 : fdNvDescPtr + BitVec.ofNat 64 c.descBs.length = c.desc.aig0_ptr := by
    rw [hdLen]; rfl
  have ha1 : fdNvDescPtr + BitVec.ofNat 64 (c.descBs ++ c.aig0Bs).length = c.desc.aig1_ptr := by
    simp only [FdNvCase.desc, FdNvCase.aig1Ptr, List.length_append, hdLen]
    rw [← bv64_add_ofNat_assoc]; rfl
  have hrm : fdNvDescPtr + BitVec.ofNat 64 (c.descBs ++ c.aig0Bs ++ c.aig1Bs).length =
      c.desc.rmap_ptr := by
    simp only [FdNvCase.desc, FdNvCase.rmapPtr, FdNvCase.aig1Ptr, List.length_append, hdLen]
    rw [← bv64_add_ofNat_assoc, ← bv64_add_ofNat_assoc]; rfl
  have hhi : fdNvDescPtr + BitVec.ofNat 64 (c.descBs ++ c.aig0Bs ++ c.aig1Bs ++ c.rmapBs).length =
      c.hintsPtr := by
    simp only [FdNvCase.hintsPtr, FdNvCase.rmapPtr, FdNvCase.aig1Ptr, List.length_append, hdLen]
    rw [← bv64_add_ofNat_assoc, ← bv64_add_ofNat_assoc, ← bv64_add_ofNat_assoc]; rfl
  rw [FdNvCase.slabBytes, h1, hwk, h2, hpd, FdNvCase.preBs, h3, hhi, h4, hrm, h5, ha1, h6, ha0]
    at hself
  rw [← bytesMem_eq_At _ c.aig0Bs (by omega), ← bytesMem_eq_At _ c.aig1Bs (by omega),
    ← bytesMem_eq_At _ c.rmapBs (by omega), ← bytesMem_eq_At _ c.hintsBs (by omega),
    ← bytesMem_eq_At _ c.padBs (by omega), ← bytesMem_eq_At _ fdNvWorkBs (by omega)] at hself
  rw [cecPairDescMem_eq_At]
  dsimp only [Spec.CecPairDesc.At]
  rw [← c.descBs_eq]
  have hPadWork :
      (bytesMem c.padPtr c.padBs ⋆ bytesMem c.desc.work_ptr fdNvWorkBs) =
      (bytesMem c.desc.work_ptr fdNvWorkBs ⋆ bytesMem c.padPtr c.padBs) := sep_comm _ _
  change (Eq (c.descBs.At fdNvDescPtr) ⋆ bytesMem c.desc.aig0_ptr c.aig0Bs ⋆
      bytesMem c.desc.aig1_ptr c.aig1Bs ⋆ bytesMem c.desc.rmap_ptr c.rmapBs ⋆
      bytesMem c.hintsPtr c.hintsBs ⋆ bytesMem c.desc.work_ptr fdNvWorkBs ⋆
      bytesMem c.padPtr c.padBs) c.mem
  simp only [sep_assoc] at hself ⊢
  rw [hPadWork] at hself
  exact hself

/-! ## 3. Concrete Kernel-Reduced `NV-1` Table & Shared `Func.wp` Pin -/

@[expose] public def nvFdFns : List Fn :=
  LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreFns.filter (fun fn => fn.name == "bv_hash_pair") ++
    cecCoreModule.fns ++ cecFrontDoorPairFns

@[expose] public def nvFdTbl : List TFlatFn :=
  reifyFns nvFdFns

private theorem nvFdFns_in_linked :
    ∀ fn ∈ nvFdFns, fn ∈ cecFrontDoorLinkedMod.fns := by
  intro fn hfn
  rcases List.mem_append.mp hfn with h1 | hFd
  · rcases List.mem_append.mp h1 with hBb | hCore
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_filter.mp hBb).1))
    · exact List.mem_append_left _ (List.mem_append_right _ hCore)
  · exact List.mem_append_right _ hFd

public theorem nvFdTbl_in_linked :
    ∀ e ∈ nvFdTbl, e.toFn ∈ cecFrontDoorLinkedMod.fns :=
  reifyFns_in cecFrontDoorLinked_moduleOk nvFdFns_in_linked

private theorem cecFrontDoorLinkedMod_fns_nodup :
    (cecFrontDoorLinkedMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp cecFrontDoorLinked_moduleOk.nodup).1

private theorem wp_pin_fd_case (c : FdNvCase) {fuel : Nat} {res : BitVec 64} {s' : SlabMem}
    (hrun : runCall (as := [i64, i64, i64]) (bs := [i64]) nvFdTbl fuel "cec_check_aiger_pair"
      (fdNvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ()) c.slab =
        some ((res, ()), s'))
    (Q : Post [i64])
    (hwp : Func.wp (Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv)
      cec_check_aiger_pair_body
      (fdNvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ()) c.mem Q
      (fun _ _ _ _ => False)) :
    ∃ m' : Mem 64, s'.Rel m' ∧ Q (res, ()) m' :=
  wp_pin_of_runCall cecFrontDoorLinked_moduleOk cecFrontDoorLinkedMod_fns_nodup
    nvFdTbl_in_linked cecFrontDoorLinkedMod_fn_mem c.slab_rel hrun hwp

@[expose] public def combNvCase : FdNvCase where
  aig0Bs := combGoldBs
  aig1Bs := combImplBs
  rmapBs := []
  hintsBs := []
  hPre := by decide

@[expose] public def neNvCase : FdNvCase where
  aig0Bs := combGoldBs
  aig1Bs := neImplBs
  rmapBs := []
  hintsBs := neCexHintsBs
  hPre := by decide

@[expose] public def seqNvCase : FdNvCase where
  aig0Bs := seqGoldBs
  aig1Bs := seqImplBs
  rmapBs := seqRmapBs
  hintsBs := []
  hPre := by decide

public theorem combNvCase_run :
    (runCall (as := [i64, i64, i64]) (bs := [i64]) nvFdTbl 200000 "cec_check_aiger_pair"
      (fdNvDescPtr, combNvCase.hintsPtr, BitVec.ofNat 64 combNvCase.hintsBs.length, ())
      combNvCase.slab).map Prod.fst = some (fdAccept64, ()) := by
  t_kernel_rfl

public theorem neNvCase_run :
    (runCall (as := [i64, i64, i64]) (bs := [i64]) nvFdTbl 200000 "cec_check_aiger_pair"
      (fdNvDescPtr, neNvCase.hintsPtr, BitVec.ofNat 64 neNvCase.hintsBs.length, ())
      neNvCase.slab).map Prod.fst = some (fdSat64, ()) := by
  t_kernel_rfl

public theorem seqNvCase_run :
    (runCall (as := [i64, i64, i64]) (bs := [i64]) nvFdTbl 200000 "cec_check_aiger_pair"
      (fdNvDescPtr, seqNvCase.hintsPtr, BitVec.ofNat 64 seqNvCase.hintsBs.length, ())
      seqNvCase.slab).map Prod.fst = some (fdAccept64, ()) := by
  t_kernel_rfl

private theorem fdNvCase_hints_len (c : FdNvCase) :
    c.hintsBs.length = (BitVec.ofNat 64 c.hintsBs.length).toNat := by
  have hLe := c.preBs_len_le
  have hEq := c.preBs_len_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem fdNvCase_a0_len (c : FdNvCase) :
    c.aig0Bs.length = c.desc.aig0_len.toNat := by
  have hLe := c.preBs_len_le; have hEq := c.preBs_len_eq
  dsimp only [FdNvCase.desc]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem fdNvCase_a1_len (c : FdNvCase) :
    c.aig1Bs.length = c.desc.aig1_len.toNat := by
  have hLe := c.preBs_len_le; have hEq := c.preBs_len_eq
  dsimp only [FdNvCase.desc]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem fdNvCase_rm_len (c : FdNvCase) :
    c.rmapBs.length = c.desc.rmap_len.toNat := by
  have hLe := c.preBs_len_le; have hEq := c.preBs_len_eq
  dsimp only [FdNvCase.desc]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem fdNvCase_work_len :
    fdNvWorkBs.length = fdNvWorkCap.toNat := by
  rw [fdNvWorkBs, List.length_replicate]; rfl

/-- Kernel-verified `L = 0` accept `NV-1` witness (`ret = 20#64` = `fdAccept64`): any
postcondition `Q` valid for `cec_check_aiger_pair` in closed `cecFrontDoorLinkedMod` on
`combNvCase.mem` holds at `(20#64, m')`. -/
public theorem cec_fd_comb_accept_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv)
        cec_check_aiger_pair_body
        (fdNvDescPtr, combNvCase.hintsPtr, BitVec.ofNat 64 combNvCase.hintsBs.length, ())
        combNvCase.mem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (fdAccept64, ()) m' := by
  intro Q hwp
  obtain ⟨s', hrun⟩ := runCall_of_map_fst combNvCase_run
  obtain ⟨m', _, hQ⟩ := wp_pin_fd_case combNvCase hrun Q hwp
  exact ⟨m', hQ⟩

/-- Kernel-verified `L = 0` CEX `NV-1` witness (`ret = 10#64` = `fdSat64`): any postcondition
`Q` valid for `cec_check_aiger_pair` in closed `cecFrontDoorLinkedMod` on `neNvCase.mem`
holds at `(10#64, m')`. -/
public theorem cec_fd_comb_cex_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv)
        cec_check_aiger_pair_body
        (fdNvDescPtr, neNvCase.hintsPtr, BitVec.ofNat 64 neNvCase.hintsBs.length, ())
        neNvCase.mem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (fdSat64, ()) m' := by
  intro Q hwp
  obtain ⟨s', hrun⟩ := runCall_of_map_fst neNvCase_run
  obtain ⟨m', _, hQ⟩ := wp_pin_fd_case neNvCase hrun Q hwp
  exact ⟨m', hQ⟩

/-- Kernel-verified `L = 1` sequential accept `NV-1` witness (`ret = 20#64` = `fdAccept64`,
with explicit `RMAP1`): any postcondition `Q` valid for `cec_check_aiger_pair` in closed
`cecFrontDoorLinkedMod` on `seqNvCase.mem` holds at `(20#64, m')`. -/
public theorem cec_fd_seq_accept_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv)
        cec_check_aiger_pair_body
        (fdNvDescPtr, seqNvCase.hintsPtr, BitVec.ofNat 64 seqNvCase.hintsBs.length, ())
        seqNvCase.mem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (fdAccept64, ()) m' := by
  intro Q hwp
  obtain ⟨s', hrun⟩ := runCall_of_map_fst seqNvCase_run
  obtain ⟨m', _, hQ⟩ := wp_pin_fd_case seqNvCase hrun Q hwp
  exact ⟨m', hQ⟩

/-- Shared soundness instantiation helper for concrete `FdNvCase` inputs. -/
public theorem cec_fd_nv_case_sound (c : FdNvCase) :
    Func.wp (Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv)
      cec_check_aiger_pair_body
      (fdNvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ()) c.mem
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = c.desc.work_cap.toNat ∧
          (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) ∧
          (cecPairDescMem fdNvDescPtr c.desc ⋆ bytesMem c.desc.aig0_ptr c.aig0Bs ⋆
            bytesMem c.desc.aig1_ptr c.aig1Bs ⋆ bytesMem c.desc.rmap_ptr c.rmapBs ⋆
            bytesMem c.hintsPtr c.hintsBs ⋆ bytesMem c.desc.work_ptr workBs' ⋆
            bytesMem c.padPtr c.padBs) m' ∧
          (res = fdAccept64 →
            ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
              parseAigerSeq c.aig0Bs = some g0 ∧
              parseAigerSeq c.aig1Bs = some g1 ∧
              parseRMap c.rmapBs g0.I g0.L g1.L = some rm ∧
              buildStepMiterProb g0 g1 rm = some p ∧
              g0.I = g1.I ∧ g0.O = g1.O ∧
              ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
                TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
                  hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel) ∧
          (res = fdSat64 →
            ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
              parseAigerSeq c.aig0Bs = some g0 ∧
              parseAigerSeq c.aig1Bs = some g1 ∧
              parseRMap c.rmapBs g0.I g0.L g1.L = some rm ∧
              buildStepMiterProb g0 g1 rm = some p ∧
              MiterNonEquiv p.toMiter))
      (fun _ _ _ _ => False) :=
  cec_check_aiger_pair_linked_sound fdNvDescPtr c.hintsPtr (BitVec.ofNat 64 c.hintsBs.length)
    c.desc c.aig0Bs c.aig1Bs c.rmapBs c.hintsBs fdNvWorkBs (bytesMem c.padPtr c.padBs) c.mem
    (by decide) (fdNvCase_a0_len c) (fdNvCase_a1_len c) (fdNvCase_rm_len c)
    (fdNvCase_hints_len c) fdNvCase_work_len c.mem_sep

end LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv
