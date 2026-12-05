/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor19.Link
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
public import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# AIGER 1.9 Front-Door Non-Vacuity Witnesses (`FrontDoor19/Proofs/FullNv.lean`)

Establishes both static (`NV-0`) and kernel-reduced `Func.wp` (`NV-1`, via `NvKit.InterpPin.runCall`
over `cecFd19LinkedMod`) non-vacuity witnesses for `cec_check_aiger19_pair` (`<= std3`):
1. **`9`-field `0 0 0 0` accept (`20#64`):** `x0 & x1` vs `(x0 & x1) & (x0 & x1)` (9-field header).
2. **Non-zero `B/J/F` skipped sequential accept (`20#64`):** 1-PI / 1-latch `B=1 C=0 J=1 F=1` pair
   with matching reset `0` and explicit `RMAP1`, proving `B/J/F` lines are skipped cleanly and
   yield `fdAccept64`.
3. **Reset mismatch `0` vs `1` reject (`0#64`):** 1-PI / 1-latch pair with gold reset `0` vs
   impl reset `1` mapped via `RMAP1`, proving `fd19_check_resets` rejects (`fdReject64`) even when
   transition functions otherwise match.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs (toPairDesc cecPairDescMem_eq_At)
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Link

/-! ## 1. Concrete AIGER 1.9 & `RMAP1` Fixtures -/

/-- `9`-field `L = 0` gold (`aig 3 2 0 1 1 0 0 0 0\n6\n` + `[2, 2]`). -/
@[expose] public def hdr9GoldBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x33, 0x20, 0x32, 0x20, 0x30, 0x20, 0x31, 0x20, 0x31
  , 0x20, 0x30, 0x20, 0x30, 0x20, 0x30, 0x20, 0x30, 0x0a, 0x36, 0x0a, 0x02, 0x02 ]

/-- `9`-field `L = 0` impl (`aig 4 2 0 1 2 0 0 0 0\n8\n` + `[2, 2, 2, 0]`). -/
@[expose] public def hdr9ImplBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x34, 0x20, 0x32, 0x20, 0x30, 0x20, 0x31, 0x20, 0x32
  , 0x20, 0x30, 0x20, 0x30, 0x20, 0x30, 0x20, 0x30, 0x0a, 0x38, 0x0a, 0x02, 0x02, 0x02, 0x00 ]

/-- `B=1, C=0, J=1, F=1` seq gold with reset `0` (`aig 3 1 1 1 1 1 0 1 1\n6 0\n6\n6\n1\n6\n6\n`). -/
@[expose] public def bjfGoldBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x33, 0x20, 0x31, 0x20, 0x31, 0x20, 0x31, 0x20, 0x31
  , 0x20, 0x31, 0x20, 0x30, 0x20, 0x31, 0x20, 0x31, 0x0a
  , 0x36, 0x20, 0x30, 0x0a, 0x36, 0x0a, 0x36, 0x0a, 0x31, 0x0a, 0x36, 0x0a, 0x36, 0x0a
  , 0x02, 0x02 ]

/-- `B=1, C=0, J=1, F=1` seq impl with reset `0` (`aig 4 1 1 1 2 1 0 1 1\n8 0\n8\n8\n1\n8\n8\n`). -/
@[expose] public def bjfImplBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x34, 0x20, 0x31, 0x20, 0x31, 0x20, 0x31, 0x20, 0x32
  , 0x20, 0x31, 0x20, 0x30, 0x20, 0x31, 0x20, 0x31, 0x0a
  , 0x38, 0x20, 0x30, 0x0a, 0x38, 0x0a, 0x38, 0x0a, 0x31, 0x0a, 0x38, 0x0a, 0x38, 0x0a
  , 0x02, 0x02, 0x02, 0x00 ]

/-- `9`-field seq gold with latch reset `0` (`aig 3 1 1 1 1 0 0 0 0\n6 0\n6\n`). -/
@[expose] public def rstGoldBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x33, 0x20, 0x31, 0x20, 0x31, 0x20, 0x31, 0x20, 0x31
  , 0x20, 0x30, 0x20, 0x30, 0x20, 0x30, 0x20, 0x30, 0x0a
  , 0x36, 0x20, 0x30, 0x0a, 0x36, 0x0a, 0x02, 0x02 ]

/-- `9`-field seq impl with mismatching latch reset `1` (`aig 4 1 1 1 2 0 0 0 0\n8 1\n8\n`). -/
@[expose] public def rstImplBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x34, 0x20, 0x31, 0x20, 0x31, 0x20, 0x31, 0x20, 0x32
  , 0x20, 0x30, 0x20, 0x30, 0x20, 0x30, 0x20, 0x30, 0x0a
  , 0x38, 0x20, 0x31, 0x0a, 0x38, 0x0a, 0x02, 0x02, 0x02, 0x00 ]

/-- Explicit `RMAP1` mapping `L1 = 1` latch `0` identically to `gold` latch `0` (`0` PI consts). -/
@[expose] public def seq19RmapBs : List UInt8 :=
  [ 0x52, 0x4D, 0x50, 0x31, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ]

/-- Parsed `9`-field `L = 0` gold `Aiger19`. -/
@[expose] public def hdr9Gold19 : Aiger19 :=
  { base := { I := 2, L := 0, O := 1, A := 1, latchNext := #[], latchReset := #[],
              outs := #[6], ands := #[(2, 4)] }
  , bad := #[], cons := #[], justice := #[], fair := #[], nFields := 9 }

/-- Parsed `9`-field `L = 0` impl `Aiger19`. -/
@[expose] public def hdr9Impl19 : Aiger19 :=
  { base := { I := 2, L := 0, O := 1, A := 2, latchNext := #[], latchReset := #[],
              outs := #[8], ands := #[(2, 4), (6, 6)] }
  , bad := #[], cons := #[], justice := #[], fair := #[], nFields := 9 }

/-- Parsed `B=1, C=0, J=1, F=1` gold `Aiger19` (reset `0`). -/
@[expose] public def bjfGold19 : Aiger19 :=
  { base := { I := 1, L := 1, O := 1, A := 1, latchNext := #[6], latchReset := #[.zero],
              outs := #[6], ands := #[(2, 4)] }
  , bad := #[6], cons := #[], justice := #[#[6]], fair := #[6], nFields := 9 }

/-- Parsed `B=1, C=0, J=1, F=1` impl `Aiger19` (reset `0`). -/
@[expose] public def bjfImpl19 : Aiger19 :=
  { base := { I := 1, L := 1, O := 1, A := 2, latchNext := #[8], latchReset := #[.zero],
              outs := #[8], ands := #[(2, 4), (6, 6)] }
  , bad := #[8], cons := #[], justice := #[#[8]], fair := #[8], nFields := 9 }

/-- Parsed seq gold `Aiger19` with reset `0`. -/
@[expose] public def rstGold19 : Aiger19 :=
  { base := { I := 1, L := 1, O := 1, A := 1, latchNext := #[6], latchReset := #[.zero],
              outs := #[6], ands := #[(2, 4)] }
  , bad := #[], cons := #[], justice := #[], fair := #[], nFields := 9 }

/-- Parsed seq impl `Aiger19` with mismatching reset `1`. -/
@[expose] public def rstImpl19 : Aiger19 :=
  { base := { I := 1, L := 1, O := 1, A := 2, latchNext := #[8], latchReset := #[.one],
              outs := #[8], ands := #[(2, 4), (6, 6)] }
  , bad := #[], cons := #[], justice := #[], fair := #[], nFields := 9 }

/-- Parsed `RMAP1` for `seq19RmapBs`. -/
@[expose] public def seq19Rmap : RMap :=
  { entries := #[.goldBit 0 false], piConsts := [] }

/-- Empty `RMap` for `L = 0`. -/
@[expose] public def emptyRmap19 : RMap :=
  { entries := #[], piConsts := [] }

public theorem hdr9Gold_parse : parseAiger19 hdr9GoldBs = some hdr9Gold19 := by
  t_kernel_rfl

public theorem hdr9Impl_parse : parseAiger19 hdr9ImplBs = some hdr9Impl19 := by
  t_kernel_rfl

public theorem bjfGold_parse : parseAiger19 bjfGoldBs = some bjfGold19 := by
  t_kernel_rfl

public theorem bjfImpl_parse : parseAiger19 bjfImplBs = some bjfImpl19 := by
  t_kernel_rfl

public theorem rstGold_parse : parseAiger19 rstGoldBs = some rstGold19 := by
  t_kernel_rfl

public theorem rstImpl_parse : parseAiger19 rstImplBs = some rstImpl19 := by
  t_kernel_rfl

public theorem seq19Rmap_parse : parseRMap seq19RmapBs 1 1 1 = some seq19Rmap := by
  t_kernel_rfl

public theorem emptyRmap19_parse : parseRMap [] 2 0 0 = some emptyRmap19 := by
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

private theorem hdr9Prob_eq :
    buildStepMiterProb hdr9Gold19.base hdr9Impl19.base emptyRmap19 =
      some { orig := { A := 2, nodes := #[(2, 4), (2, 4), (8, 8)] }, outs := [(6, 10)] } := by
  t_kernel_rfl

private theorem bjfProb_eq :
    buildStepMiterProb bjfGold19.base bjfImpl19.base seq19Rmap =
      some { orig := { A := 2, nodes := #[(2, 4), (2, 4), (8, 8)] }
           , outs := [(6, 10), (6, 10)] } := by
  t_kernel_rfl

/-- Static `NV-0` equivalence certificate for 9-field `(hdr9GoldBs, hdr9ImplBs)`. -/
public theorem fd19_nv_hdr9_equiv :
    ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb),
      parseAiger19 hdr9GoldBs = some h0 ∧
      parseAiger19 hdr9ImplBs = some h1 ∧
      h0.nFields = 9 ∧ h1.nFields = 9 ∧
      h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
      parseRMap [] h0.base.I h0.base.L h1.base.L = some rm ∧
      ResetCompat h0.base h1.base rm ∧
      buildStepMiterProb h0.base h1.base rm = some p ∧
      MiterEquiv p.toMiter := by
  have hRst : ResetCompat hdr9Gold19.base hdr9Impl19.base emptyRmap19 :=
    (checkResetCompat_eq_true_iff hdr9Gold19.base hdr9Impl19.base emptyRmap19).mp rfl
  refine ⟨hdr9Gold19, hdr9Impl19, emptyRmap19, _,
    hdr9Gold_parse, hdr9Impl_parse, rfl, rfl, rfl, rfl, emptyRmap19_parse, hRst, hdr9Prob_eq, ?_⟩
  intro ρ q hq
  simp only [CecProb.toMiter, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  exact eval_2pi_3g_6_10 ρ

/-- Static `NV-0` step-miter equivalence certificate for `B/J/F ≠ 0` (`bjfGoldBs, bjfImplBs`). -/
public theorem fd19_nv_bjf_seq_equiv :
    ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb),
      parseAiger19 bjfGoldBs = some h0 ∧
      parseAiger19 bjfImplBs = some h1 ∧
      h0.bad.size = 1 ∧ h0.justice.size = 1 ∧ h0.fair.size = 1 ∧
      h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
      parseRMap seq19RmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
      ResetCompat h0.base h1.base rm ∧
      buildStepMiterProb h0.base h1.base rm = some p ∧
      MiterEquiv p.toMiter := by
  have hRst : ResetCompat bjfGold19.base bjfImpl19.base seq19Rmap :=
    (checkResetCompat_eq_true_iff bjfGold19.base bjfImpl19.base seq19Rmap).mp rfl
  refine ⟨bjfGold19, bjfImpl19, seq19Rmap, _,
    bjfGold_parse, bjfImpl_parse, rfl, rfl, rfl, rfl, rfl, seq19Rmap_parse, hRst, bjfProb_eq, ?_⟩
  intro ρ q hq
  simp only [CecProb.toMiter, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> exact eval_2pi_3g_6_10 ρ

/-- Static `NV-0` reset-mismatch certificate for `(rstGoldBs, rstImplBs, seq19RmapBs)`. -/
public theorem fd19_nv_rst_mismatch :
    ∃ (h0 h1 : Aiger19) (rm : RMap),
      parseAiger19 rstGoldBs = some h0 ∧
      parseAiger19 rstImplBs = some h1 ∧
      parseRMap seq19RmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
      ¬ ResetCompat h0.base h1.base rm := by
  refine ⟨rstGold19, rstImpl19, seq19Rmap,
    rstGold_parse, rstImpl_parse, seq19Rmap_parse, ?_⟩
  intro hRst
  have hChk : checkResetCompat rstGold19.base rstImpl19.base seq19Rmap = true :=
    (checkResetCompat_eq_true_iff rstGold19.base rstImpl19.base seq19Rmap).mpr hRst
  have hFalse : checkResetCompat rstGold19.base rstImpl19.base seq19Rmap = false := rfl
  rw [hFalse] at hChk
  exact Bool.false_ne_true hChk

/-! ## 2. Generic `4096`-Byte Depth-12 `SlabMem` & `Mem 64` Case Runner -/

@[expose] public def fd19NvDescPtr : BitVec 64 := 0x1000#64
@[expose] public def fd19NvAig0Ptr : BitVec 64 := 0x1040#64
@[expose] public def fd19NvWorkPtr : BitVec 64 := 0x1400#64
@[expose] public def fd19NvWorkCap : BitVec 64 := 0x800#64

/-- Parameterized concrete test layout inside a contiguous `3072`-byte (`depth = 12`) slab. -/
public structure Fd19NvCase where
  aig0Bs : List UInt8
  aig1Bs : List UInt8
  rmapBs : List UInt8
  hintsBs : List UInt8
  hPre : 64 + aig0Bs.length + aig1Bs.length + rmapBs.length + hintsBs.length ≤ 1024

@[expose] public def Fd19NvCase.aig1Ptr (c : Fd19NvCase) : BitVec 64 :=
  fd19NvAig0Ptr + BitVec.ofNat 64 c.aig0Bs.length

@[expose] public def Fd19NvCase.rmapPtr (c : Fd19NvCase) : BitVec 64 :=
  c.aig1Ptr + BitVec.ofNat 64 c.aig1Bs.length

@[expose] public def Fd19NvCase.hintsPtr (c : Fd19NvCase) : BitVec 64 :=
  c.rmapPtr + BitVec.ofNat 64 c.rmapBs.length

@[expose] public def Fd19NvCase.desc (c : Fd19NvCase) : CecPairDescState where
  aig0_ptr := fd19NvAig0Ptr
  aig0_len := BitVec.ofNat 64 c.aig0Bs.length
  aig1_ptr := c.aig1Ptr
  aig1_len := BitVec.ofNat 64 c.aig1Bs.length
  rmap_ptr := c.rmapPtr
  rmap_len := BitVec.ofNat 64 c.rmapBs.length
  work_ptr := fd19NvWorkPtr
  work_cap := fd19NvWorkCap

@[expose] public def Fd19NvCase.descBs (c : Fd19NvCase) : List UInt8 :=
  let d := c.desc
  Int.toBytes 8 d.aig0_ptr.toInt ++ Int.toBytes 8 d.aig0_len.toInt ++
    (Int.toBytes 8 d.aig1_ptr.toInt ++ Int.toBytes 8 d.aig1_len.toInt) ++
    (Int.toBytes 8 d.rmap_ptr.toInt ++ Int.toBytes 8 d.rmap_len.toInt ++
      (Int.toBytes 8 d.work_ptr.toInt ++ Int.toBytes 8 d.work_cap.toInt))

@[expose] public def Fd19NvCase.preBs (c : Fd19NvCase) : List UInt8 :=
  c.descBs ++ c.aig0Bs ++ c.aig1Bs ++ c.rmapBs ++ c.hintsBs

@[expose] public def Fd19NvCase.padPtr (c : Fd19NvCase) : BitVec 64 :=
  c.hintsPtr + BitVec.ofNat 64 c.hintsBs.length

@[expose] public def Fd19NvCase.padBs (c : Fd19NvCase) : List UInt8 :=
  List.replicate (1024 - c.preBs.length) (0 : UInt8)

@[expose] public def fd19NvWorkBs : List UInt8 :=
  List.replicate 2048 (0 : UInt8)

@[expose] public def Fd19NvCase.slabBytes (c : Fd19NvCase) : List UInt8 :=
  c.preBs ++ c.padBs ++ fd19NvWorkBs

@[expose] public def Fd19NvCase.mem (c : Fd19NvCase) : Mem 64 :=
  c.slabBytes.At fd19NvDescPtr

@[expose] public def Fd19NvCase.slab (c : Fd19NvCase) : SlabMem where
  base := fd19NvDescPtr
  depth := 12
  len := 3072
  tree := BTree.setBytesAux 12 (BTree.zero 12) 0 c.preBs

private theorem Fd19NvCase.descBs_eq (c : Fd19NvCase) :
    c.descBs = (toPairDesc c.desc).toBytes := rfl

private theorem Fd19NvCase.descBs_len_eq (c : Fd19NvCase) :
    c.descBs.length = 64 := by
  simp only [Fd19NvCase.descBs, List.length_append, Int.toBytes_length]

private theorem Fd19NvCase.preBs_len_eq (c : Fd19NvCase) :
    c.preBs.length =
      64 + c.aig0Bs.length + c.aig1Bs.length + c.rmapBs.length + c.hintsBs.length := by
  simp only [Fd19NvCase.preBs, Fd19NvCase.descBs_len_eq, List.length_append]

private theorem Fd19NvCase.preBs_len_le (c : Fd19NvCase) : c.preBs.length ≤ 1024 := by
  rw [c.preBs_len_eq]; exact c.hPre

public theorem Fd19NvCase.slabBytes_len (c : Fd19NvCase) : c.slabBytes.length = 3072 := by
  have hp := c.preBs_len_le
  simp only [Fd19NvCase.slabBytes, Fd19NvCase.padBs, fd19NvWorkBs, List.length_append,
    List.length_replicate]
  omega

public theorem Fd19NvCase.slab_rel (c : Fd19NvCase) : c.slab.Rel c.mem := by
  refine ⟨by dsimp [Fd19NvCase.slab]; decide, by dsimp [Fd19NvCase.slab]; decide,
    by dsimp only [Fd19NvCase.slab]; exact BTree.setBytesAux_wf (BTree.zero_wf 12) _ _, fun p => ?_⟩
  have hlen := c.slabBytes_len
  have hPreLe := c.preBs_len_le
  dsimp only [Fd19NvCase.mem]
  rw [get?_At c.slabBytes fd19NvDescPtr p (by rw [hlen]; decide)]
  dsimp only [Fd19NvCase.slab]
  suffices h : ∀ idx : Nat,
      c.slabBytes[idx]? =
        if idx < 3072 then
          some (BTree.get 12 (BTree.setBytesAux 12 (BTree.zero 12) 0 c.preBs) idx)
        else none from h _
  intro idx
  by_cases hlt : idx < 3072
  · simp only [hlt, ↓reduceIte]
    rw [Fd19NvCase.slabBytes, List.append_assoc]
    by_cases hw : idx < c.preBs.length
    · rw [List.getElem?_append_left hw, List.getElem?_eq_getElem hw]
      have hB := BTree.get_setBytesAux_in (BTree.zero_wf 12) (off := 0) (k := idx)
        (bs := c.preBs) (by omega) hw
      rw [Nat.zero_add] at hB
      rw [hB]
    · have hPadLen : c.padBs.length = 1024 - c.preBs.length := List.length_replicate
      have hWorkLen : fd19NvWorkBs.length = 2048 := List.length_replicate
      rw [List.getElem?_append_right (by omega)]
      have hZero : (c.padBs ++ fd19NvWorkBs)[idx - c.preBs.length]? = some (0 : UInt8) := by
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

private theorem Fd19NvCase.mem_sep (c : Fd19NvCase) :
    (cecPairDescMem fd19NvDescPtr c.desc ⋆ bytesMem c.desc.aig0_ptr c.aig0Bs ⋆
      bytesMem c.desc.aig1_ptr c.aig1Bs ⋆ bytesMem c.desc.rmap_ptr c.rmapBs ⋆
      bytesMem c.hintsPtr c.hintsBs ⋆ bytesMem c.desc.work_ptr fd19NvWorkBs ⋆
      bytesMem c.padPtr c.padBs) c.mem := by
  have hPreLe := c.preBs_len_le
  have hPreEq := c.preBs_len_eq
  have hdLen : c.descBs.length = 64 := c.descBs_len_eq
  have hPadLen : c.padBs.length = 1024 - c.preBs.length := List.length_replicate
  have hwLen : fd19NvWorkBs.length = 2048 := List.length_replicate
  have hself : Eq (c.slabBytes.At fd19NvDescPtr) c.mem := rfl
  have h1 := Mem.At_append_sep (c.preBs ++ c.padBs) fd19NvWorkBs fd19NvDescPtr
    (by simp only [List.length_append, hPadLen, hwLen]; omega)
  have h2 := Mem.At_append_sep c.preBs c.padBs fd19NvDescPtr
    (by rw [hPadLen]; omega)
  have h3 := Mem.At_append_sep (c.descBs ++ c.aig0Bs ++ c.aig1Bs ++ c.rmapBs) c.hintsBs
    fd19NvDescPtr (by simp only [List.length_append, hdLen] at *; omega)
  have h4 := Mem.At_append_sep (c.descBs ++ c.aig0Bs ++ c.aig1Bs) c.rmapBs fd19NvDescPtr
    (by simp only [List.length_append, hdLen] at *; omega)
  have h5 := Mem.At_append_sep (c.descBs ++ c.aig0Bs) c.aig1Bs fd19NvDescPtr
    (by simp only [List.length_append, hdLen] at *; omega)
  have h6 := Mem.At_append_sep c.descBs c.aig0Bs fd19NvDescPtr
    (by simp only [List.length_append, hdLen] at *; omega)
  have hwk : fd19NvDescPtr + BitVec.ofNat 64 (c.preBs ++ c.padBs).length = c.desc.work_ptr := by
    rw [List.length_append, hPadLen, show c.preBs.length + (1024 - c.preBs.length) = 1024 by omega]
    rfl
  have hpd : fd19NvDescPtr + BitVec.ofNat 64 c.preBs.length = c.padPtr := by
    rw [hPreEq]
    simp only [Fd19NvCase.padPtr, Fd19NvCase.hintsPtr, Fd19NvCase.rmapPtr, Fd19NvCase.aig1Ptr]
    rw [← bv64_add_ofNat_assoc, ← bv64_add_ofNat_assoc, ← bv64_add_ofNat_assoc,
      ← bv64_add_ofNat_assoc]
    rfl
  have ha0 : fd19NvDescPtr + BitVec.ofNat 64 c.descBs.length = c.desc.aig0_ptr := by
    rw [hdLen]; rfl
  have ha1 : fd19NvDescPtr + BitVec.ofNat 64 (c.descBs ++ c.aig0Bs).length = c.desc.aig1_ptr := by
    simp only [Fd19NvCase.desc, Fd19NvCase.aig1Ptr, List.length_append, hdLen]
    rw [← bv64_add_ofNat_assoc]; rfl
  have hrm : fd19NvDescPtr + BitVec.ofNat 64 (c.descBs ++ c.aig0Bs ++ c.aig1Bs).length =
      c.desc.rmap_ptr := by
    simp only [Fd19NvCase.desc, Fd19NvCase.rmapPtr, Fd19NvCase.aig1Ptr, List.length_append, hdLen]
    rw [← bv64_add_ofNat_assoc, ← bv64_add_ofNat_assoc]; rfl
  have hhi : fd19NvDescPtr + BitVec.ofNat 64 (c.descBs ++ c.aig0Bs ++ c.aig1Bs ++ c.rmapBs).length =
      c.hintsPtr := by
    simp only [Fd19NvCase.hintsPtr, Fd19NvCase.rmapPtr, Fd19NvCase.aig1Ptr, List.length_append,
      hdLen]
    rw [← bv64_add_ofNat_assoc, ← bv64_add_ofNat_assoc, ← bv64_add_ofNat_assoc]; rfl
  rw [Fd19NvCase.slabBytes, h1, hwk, h2, hpd, Fd19NvCase.preBs, h3, hhi, h4, hrm, h5, ha1, h6, ha0]
    at hself
  rw [← bytesMem_eq_At _ c.aig0Bs (by omega), ← bytesMem_eq_At _ c.aig1Bs (by omega),
    ← bytesMem_eq_At _ c.rmapBs (by omega), ← bytesMem_eq_At _ c.hintsBs (by omega),
    ← bytesMem_eq_At _ c.padBs (by omega), ← bytesMem_eq_At _ fd19NvWorkBs (by omega)] at hself
  rw [cecPairDescMem_eq_At]
  dsimp only [CecPairDesc.At]
  rw [← c.descBs_eq]
  have hPadWork :
      (bytesMem c.padPtr c.padBs ⋆ bytesMem c.desc.work_ptr fd19NvWorkBs) =
      (bytesMem c.desc.work_ptr fd19NvWorkBs ⋆ bytesMem c.padPtr c.padBs) := sep_comm _ _
  change (Eq (c.descBs.At fd19NvDescPtr) ⋆ bytesMem c.desc.aig0_ptr c.aig0Bs ⋆
      bytesMem c.desc.aig1_ptr c.aig1Bs ⋆ bytesMem c.desc.rmap_ptr c.rmapBs ⋆
      bytesMem c.hintsPtr c.hintsBs ⋆ bytesMem c.desc.work_ptr fd19NvWorkBs ⋆
      bytesMem c.padPtr c.padBs) c.mem
  simp only [sep_assoc] at hself ⊢
  rw [hPadWork] at hself
  exact hself

/-! ## 3. Concrete Kernel-Reduced `NV-1` Table & Shared `Func.wp` Pin -/

@[expose] public def nvFd19Fns : List Fn :=
  LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreFns.filter (fun fn => fn.name == "bv_hash_pair") ++
    cecCoreModule.fns ++ cecFd19PairFns

@[expose] public def nvFd19Tbl : List TFlatFn :=
  reifyFns nvFd19Fns

private theorem nvFd19Fns_in_linked :
    ∀ fn ∈ nvFd19Fns, fn ∈ cecFd19LinkedMod.fns := by
  intro fn hfn
  rcases List.mem_append.mp hfn with h1 | hFd
  · rcases List.mem_append.mp h1 with hBb | hCore
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_filter.mp hBb).1))
    · exact List.mem_append_left _ (List.mem_append_right _ hCore)
  · exact List.mem_append_right _ hFd

public theorem nvFd19Tbl_in_linked :
    ∀ e ∈ nvFd19Tbl, e.toFn ∈ cecFd19LinkedMod.fns :=
  reifyFns_in cecFd19Linked_moduleOk nvFd19Fns_in_linked

private theorem cecFd19LinkedMod_fns_nodup :
    (cecFd19LinkedMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp cecFd19Linked_moduleOk.nodup).1

private theorem wp_pin_fd19_case (c : Fd19NvCase) {fuel : Nat} {res : BitVec 64} {s' : SlabMem}
    (hrun : runCall (as := [i64, i64, i64]) (bs := [i64]) nvFd19Tbl fuel
      "cec_check_aiger19_pair"
      (fd19NvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ()) c.slab =
        some ((res, ()), s'))
    (Q : Post [i64])
    (hwp : Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv)
      cec_check_aiger19_pair_body
      (fd19NvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ()) c.mem Q
      (fun _ _ _ _ => False)) :
    ∃ m' : Mem 64, s'.Rel m' ∧ Q (res, ()) m' :=
  wp_pin_of_runCall cecFd19Linked_moduleOk cecFd19LinkedMod_fns_nodup
    nvFd19Tbl_in_linked cecFd19LinkedMod_fn_mem c.slab_rel hrun hwp

@[expose] public def hdr9NvCase : Fd19NvCase where
  aig0Bs := hdr9GoldBs
  aig1Bs := hdr9ImplBs
  rmapBs := []
  hintsBs := []
  hPre := by decide

@[expose] public def bjfNvCase : Fd19NvCase where
  aig0Bs := bjfGoldBs
  aig1Bs := bjfImplBs
  rmapBs := seq19RmapBs
  hintsBs := []
  hPre := by decide

@[expose] public def rstNvCase : Fd19NvCase where
  aig0Bs := rstGoldBs
  aig1Bs := rstImplBs
  rmapBs := seq19RmapBs
  hintsBs := []
  hPre := by decide

public theorem hdr9NvCase_run :
    (runCall (as := [i64, i64, i64]) (bs := [i64]) nvFd19Tbl 200000 "cec_check_aiger19_pair"
      (fd19NvDescPtr, hdr9NvCase.hintsPtr, BitVec.ofNat 64 hdr9NvCase.hintsBs.length, ())
      hdr9NvCase.slab).map Prod.fst = some (fdAccept64, ()) := by
  t_kernel_rfl

public theorem bjfNvCase_run :
    (runCall (as := [i64, i64, i64]) (bs := [i64]) nvFd19Tbl 200000 "cec_check_aiger19_pair"
      (fd19NvDescPtr, bjfNvCase.hintsPtr, BitVec.ofNat 64 bjfNvCase.hintsBs.length, ())
      bjfNvCase.slab).map Prod.fst = some (fdAccept64, ()) := by
  t_kernel_rfl

public theorem rstNvCase_run :
    (runCall (as := [i64, i64, i64]) (bs := [i64]) nvFd19Tbl 200000 "cec_check_aiger19_pair"
      (fd19NvDescPtr, rstNvCase.hintsPtr, BitVec.ofNat 64 rstNvCase.hintsBs.length, ())
      rstNvCase.slab).map Prod.fst = some (fdReject64, ()) := by
  t_kernel_rfl

private theorem fd19NvCase_hints_len (c : Fd19NvCase) :
    c.hintsBs.length = (BitVec.ofNat 64 c.hintsBs.length).toNat := by
  have hLe := c.preBs_len_le
  have hEq := c.preBs_len_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem fd19NvCase_a0_len (c : Fd19NvCase) :
    c.aig0Bs.length = c.desc.aig0_len.toNat := by
  have hLe := c.preBs_len_le; have hEq := c.preBs_len_eq
  dsimp only [Fd19NvCase.desc]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem fd19NvCase_a1_len (c : Fd19NvCase) :
    c.aig1Bs.length = c.desc.aig1_len.toNat := by
  have hLe := c.preBs_len_le; have hEq := c.preBs_len_eq
  dsimp only [Fd19NvCase.desc]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem fd19NvCase_rm_len (c : Fd19NvCase) :
    c.rmapBs.length = c.desc.rmap_len.toNat := by
  have hLe := c.preBs_len_le; have hEq := c.preBs_len_eq
  dsimp only [Fd19NvCase.desc]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem fd19NvCase_work_len :
    fd19NvWorkBs.length = fd19NvWorkCap.toNat := by
  rw [fd19NvWorkBs, List.length_replicate]; rfl

/-- Kernel-verified `9`-field accept `NV-1` witness (`ret = 20#64` = `fdAccept64`): any
postcondition `Q` valid for `cec_check_aiger19_pair` in closed `cecFd19LinkedMod` on
`hdr9NvCase.mem` holds at `(20#64, m')`. -/
public theorem cec_fd19_hdr9_accept_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv)
        cec_check_aiger19_pair_body
        (fd19NvDescPtr, hdr9NvCase.hintsPtr, BitVec.ofNat 64 hdr9NvCase.hintsBs.length, ())
        hdr9NvCase.mem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (fdAccept64, ()) m' := by
  intro Q hwp
  obtain ⟨s', hrun⟩ := runCall_of_map_fst hdr9NvCase_run
  obtain ⟨m', _, hQ⟩ := wp_pin_fd19_case hdr9NvCase hrun Q hwp
  exact ⟨m', hQ⟩

/-- Kernel-verified `B/J/F ≠ 0` skipped sequential accept `NV-1` witness (`ret = 20#64` =
`fdAccept64`): any postcondition `Q` valid for `cec_check_aiger19_pair` in closed
`cecFd19LinkedMod` on `bjfNvCase.mem` holds at `(20#64, m')`. -/
public theorem cec_fd19_bjf_accept_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv)
        cec_check_aiger19_pair_body
        (fd19NvDescPtr, bjfNvCase.hintsPtr, BitVec.ofNat 64 bjfNvCase.hintsBs.length, ())
        bjfNvCase.mem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (fdAccept64, ()) m' := by
  intro Q hwp
  obtain ⟨s', hrun⟩ := runCall_of_map_fst bjfNvCase_run
  obtain ⟨m', _, hQ⟩ := wp_pin_fd19_case bjfNvCase hrun Q hwp
  exact ⟨m', hQ⟩

/-- Kernel-verified reset mismatch (`0` vs `1`) reject `NV-1` witness (`ret = 0#64` =
`fdReject64`): any postcondition `Q` valid for `cec_check_aiger19_pair` in closed
`cecFd19LinkedMod` on `rstNvCase.mem` holds at `(0#64, m')`. -/
public theorem cec_fd19_rst_mismatch_reject_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv)
        cec_check_aiger19_pair_body
        (fd19NvDescPtr, rstNvCase.hintsPtr, BitVec.ofNat 64 rstNvCase.hintsBs.length, ())
        rstNvCase.mem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (fdReject64, ()) m' := by
  intro Q hwp
  obtain ⟨s', hrun⟩ := runCall_of_map_fst rstNvCase_run
  obtain ⟨m', _, hQ⟩ := wp_pin_fd19_case rstNvCase hrun Q hwp
  exact ⟨m', hQ⟩

/-- Shared soundness instantiation helper for concrete `Fd19NvCase` inputs. -/
public theorem cec_fd19_nv_case_sound (c : Fd19NvCase) :
    Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv)
      cec_check_aiger19_pair_body
      (fd19NvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ()) c.mem
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = c.desc.work_cap.toNat ∧
          (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) ∧
          (cecPairDescMem fd19NvDescPtr c.desc ⋆ bytesMem c.desc.aig0_ptr c.aig0Bs ⋆
            bytesMem c.desc.aig1_ptr c.aig1Bs ⋆ bytesMem c.desc.rmap_ptr c.rmapBs ⋆
            bytesMem c.hintsPtr c.hintsBs ⋆ bytesMem c.desc.work_ptr workBs' ⋆
            bytesMem c.padPtr c.padBs) m' ∧
          (res = fdAccept64 →
            ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb)
              (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
              parseAiger19 c.aig0Bs = some h0 ∧
              parseAiger19 c.aig1Bs = some h1 ∧
              h0.cons.size = 0 ∧
              h1.cons.size = 0 ∧
              parseRMap c.rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
              ResetCompat h0.base h1.base rm ∧
              buildStepMiterProb h0.base h1.base rm = some p ∧
              h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
              ∃ (hIn : h1.base.I = h0.base.I) (hOut : h1.base.O = h0.base.O),
                TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
                  (h1.base.toSeqCircuit rm.piConsts)
                  hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel) ∧
          (res = fdSat64 →
            ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb),
              parseAiger19 c.aig0Bs = some h0 ∧
              parseAiger19 c.aig1Bs = some h1 ∧
              h0.cons.size = 0 ∧
              h1.cons.size = 0 ∧
              parseRMap c.rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
              ResetCompat h0.base h1.base rm ∧
              buildStepMiterProb h0.base h1.base rm = some p ∧
              MiterNonEquiv p.toMiter))
      (fun _ _ _ _ => False) :=
  cec_check_aiger19_pair_linked_sound fd19NvDescPtr c.hintsPtr (BitVec.ofNat 64 c.hintsBs.length)
    c.desc c.aig0Bs c.aig1Bs c.rmapBs c.hintsBs fd19NvWorkBs (bytesMem c.padPtr c.padBs) c.mem
    (by decide) (fd19NvCase_a0_len c) (fd19NvCase_a1_len c) (fd19NvCase_rm_len c)
    (fd19NvCase_hints_len c) fd19NvCase_work_len c.mem_sep

end LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv
