/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Proofs.Full
public import LeanQbe.T.Examples.Cec.KissatLink
import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# CEC v2 Non-Vacuity Witnesses: NV-0 & Kernel-Verified NV-1 Execution (`Cec.Proofs.FullNv`)

Establishes both static (`NV-0`) and kernel-verified closed-module execution (`NV-1`) non-vacuity
for `cec_check_bytes` (`0` `public section`, `0` legacy `Proof.*` imports, `<= std3`):
- **NV-0:** `nvProbBs` (`MiterEquiv`), `nvBadProbBs` (`MiterNonEquiv`), and concrete `Mem 64`
  slabs (`nvMem`, `nvCexMem`) discharging the three-buffer `cecCheckBytesSpec` precondition.
- **NV-1 (accept, `ret = 20#64`):** The reusable verified pure binary-tree slab interpreter
  (`LeanQbe.T.NvKit.InterpPin.interp`) reduces `cec_check_bytes` on `(nvProbBs, [], 640 B work)`
  to `20#64` inside the Lean kernel via `t_kernel_rfl` and proves directly in `Func.wp` semantics
  that every postcondition `Q` valid for `cec_check_bytes` under
  `Env.ofModule cecLinkedMod cecLinkedEnv` on `nvMem` holds at `(20#64, m')` (forcing
  `ret = 20#64` and ruling out vacuous `0`/`10`/UB).
- **NV-1 (counterexample, `ret = 10#64`):** Same verified reduction on
  `(nvBadProbBs, nvCexHintsBs, 640 B work)` forces `(10#64, m')` under `Func.wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Proofs.FullNv

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Full
open LeanQbe.T.Examples.Cec.KissatLink

/-! ## 1. Concrete `CEC2` / `CEH2` Wire Payloads (`NV-0`) -/

/-- Equivalent `CEC2` problem buffer (`n_pi = 1`, `n_gates = 0`, `n_out = 1`, outs `[(2, 2)]`,
`28` bytes = `7` little-endian `u32` words). -/
@[expose] public def nvProbBs : List UInt8 :=
  [ 0x43, 0x45, 0x43, 0x32
  , 2, 0, 0, 0
  , 1, 0, 0, 0
  , 0, 0, 0, 0
  , 1, 0, 0, 0
  , 2, 0, 0, 0
  , 2, 0, 0, 0 ]

/-- Non-equivalent `CEC2` problem buffer (`n_pi = 1`, `n_gates = 0`, `n_out = 1`, outs `[(2, 3)]`,
`28` bytes = `7` little-endian `u32` words). -/
@[expose] public def nvBadProbBs : List UInt8 :=
  [ 0x43, 0x45, 0x43, 0x32
  , 2, 0, 0, 0
  , 1, 0, 0, 0
  , 0, 0, 0, 0
  , 1, 0, 0, 0
  , 2, 0, 0, 0
  , 3, 0, 0, 0 ]

/-- `CEH2` hint stream carrying one `CEC_OP_CEX_PI` record (`n_words = 1`, `bits = [0]`,
`24` bytes = `6` little-endian `u32` words). -/
@[expose] public def nvCexHintsBs : List UInt8 :=
  [ 0x43, 0x45, 0x48, 0x32
  , 1, 0, 0, 0
  , 5, 0, 0, 0
  , 8, 0, 0, 0
  , 1, 0, 0, 0
  , 0, 0, 0, 0 ]

/-- Parsed `CecProb` for `nvProbBs`. -/
@[expose] public def nvProb : CecProb :=
  { orig := { A := 1, nodes := #[] }, outs := [(2, 2)] }

/-- Parsed `CecProb` for `nvBadProbBs`. -/
@[expose] public def nvBadProb : CecProb :=
  { orig := { A := 1, nodes := #[] }, outs := [(2, 3)] }

public theorem nvProbBs_parse : parseCecProb nvProbBs = some nvProb := by
  unfold parseCecProb
  simp [nvProbBs, nvProb, rd32List, rd32LE, cec2Magic, cec2Version, cecMaxNodes, cecMaxOut,
    parseGates, parseOutPairs]

public theorem nvProb_miterEquiv : MiterEquiv nvProb.toMiter := by
  intro ρ p hp
  simp only [nvProb, CecProb.toMiter, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  rfl

/-- `NV-0` (equiv): `nvProbBs` parses to a combinationally equivalent `CecMiter`. -/
public theorem cec_nv_parse_equiv :
    ∃ p : CecProb, parseCecProb nvProbBs = some p ∧ MiterEquiv p.toMiter :=
  ⟨nvProb, nvProbBs_parse, nvProb_miterEquiv⟩

public theorem nvBadProbBs_parse : parseCecProb nvBadProbBs = some nvBadProb := by
  unfold parseCecProb
  simp [nvBadProbBs, nvBadProb, rd32List, rd32LE, cec2Magic, cec2Version, cecMaxNodes, cecMaxOut,
    parseGates, parseOutPairs]

public theorem nvBadProb_miterNonEquiv : MiterNonEquiv nvBadProb.toMiter := by
  refine ⟨fun _ => false, (2, 3), by simp [nvBadProb, CecProb.toMiter], ?_⟩
  decide

/-- `NV-0` (non-equiv): `nvBadProbBs` parses to a combinationally non-equivalent `CecMiter`. -/
public theorem cec_nv_parse_nonequiv :
    ∃ p : CecProb, parseCecProb nvBadProbBs = some p ∧ MiterNonEquiv p.toMiter :=
  ⟨nvBadProb, nvBadProbBs_parse, nvBadProb_miterNonEquiv⟩

/-! ## 2. Concrete `Mem 64` Precondition Slabs (`668` B Accept & `692` B CEX) -/

@[expose] public def nvWorkPtr : BitVec 64 := 0x1000#64
@[expose] public def nvWorkCap : BitVec 64 := 0x280#64
@[expose] public def nvProbPtr : BitVec 64 := 0x1280#64
@[expose] public def nvProbLen : BitVec 64 := 28#64
@[expose] public def nvHintsPtr : BitVec 64 := 0x129C#64
@[expose] public def nvHintsLen : BitVec 64 := 0#64
@[expose] public def nvCexHintsLen : BitVec 64 := 24#64

@[expose] public def nvWorkBs : List UInt8 :=
  List.replicate 640 (0 : UInt8)

@[expose] public def nvSlabBytes : List UInt8 :=
  nvWorkBs ++ nvProbBs

@[expose] public def nvCexSlabBytes : List UInt8 :=
  nvWorkBs ++ nvBadProbBs ++ nvCexHintsBs

/-- Concrete `668`-byte `Mem 64` slab (`640` B workspace at `0x1000` + `nvProbBs` at `0x1280`). -/
@[expose] public def nvMem : Mem 64 :=
  nvSlabBytes.At nvWorkPtr

/-- Concrete `692`-byte `Mem 64` slab (`640` B work + `nvBadProbBs` + `nvCexHintsBs`). -/
@[expose] public def nvCexMem : Mem 64 :=
  nvCexSlabBytes.At nvWorkPtr

public theorem nvProbBs_length : nvProbBs.length = nvProbLen.toNat := rfl

public theorem nvBadProbBs_length : nvBadProbBs.length = nvProbLen.toNat := rfl

public theorem nvCexHintsBs_length : nvCexHintsBs.length = nvCexHintsLen.toNat := rfl

public theorem nvWorkBs_length : nvWorkBs.length = nvWorkCap.toNat := by
  rw [nvWorkBs, List.length_replicate]; rfl

/-- `nvMem` satisfies the three-buffer separation-logic footprint of `cecCheckBytesSpec`. -/
public theorem nvMem_sep :
    (bytesMem nvProbPtr nvProbBs ⋆ bytesMem nvHintsPtr [] ⋆ bytesMem nvWorkPtr nvWorkBs ⋆
      (emp : Mem 64 → Prop)) nvMem := by
  have hl_w : nvWorkBs.length = 640 := List.length_replicate
  have hl_p : nvProbBs.length = 28 := rfl
  have hlen : nvWorkBs.length + nvProbBs.length ≤ 2 ^ 64 := by
    rw [hl_w, hl_p]; decide
  have hsep := Mem.At_append_sep nvWorkBs nvProbBs nvWorkPtr hlen
  have hself : Eq (nvSlabBytes.At nvWorkPtr) nvMem := rfl
  have hadr : nvWorkPtr + BitVec.ofNat 64 nvWorkBs.length = nvProbPtr := by
    rw [hl_w]; rfl
  rw [show nvSlabBytes = nvWorkBs ++ nvProbBs from rfl, hsep, hadr] at hself
  have hwp : (bytesMem nvWorkPtr nvWorkBs ⋆ bytesMem nvProbPtr nvProbBs) nvMem := by
    rw [bytesMem_eq_At nvWorkPtr nvWorkBs (by rw [hl_w]; decide),
      bytesMem_eq_At nvProbPtr nvProbBs (by rw [hl_p]; decide)]
    exact hself
  have hpw : (bytesMem nvProbPtr nvProbBs ⋆ bytesMem nvWorkPtr nvWorkBs) nvMem := by
    rw [sep_comm]; exact hwp
  simpa [bytesMem_nil, Std.ExtHashMap.sep_emp, Std.ExtHashMap.emp_sep, sep_assoc] using hpw

/-- `nvCexMem` satisfies the three-buffer separation-logic footprint of `cecCheckBytesSpec`. -/
public theorem nvCexMem_sep :
    (bytesMem nvProbPtr nvBadProbBs ⋆ bytesMem nvHintsPtr nvCexHintsBs ⋆
      bytesMem nvWorkPtr nvWorkBs ⋆ (emp : Mem 64 → Prop)) nvCexMem := by
  have hl_w : nvWorkBs.length = 640 := List.length_replicate
  have hl_p : nvBadProbBs.length = 28 := rfl
  have hl_h : nvCexHintsBs.length = 24 := rfl
  have hl_wp : (nvWorkBs ++ nvBadProbBs).length = 668 := by
    rw [List.length_append, hl_w, hl_p]
  have hsep1 := Mem.At_append_sep (nvWorkBs ++ nvBadProbBs) nvCexHintsBs nvWorkPtr
    (by rw [hl_wp, hl_h]; decide)
  have hsep2 := Mem.At_append_sep nvWorkBs nvBadProbBs nvWorkPtr
    (by rw [hl_w, hl_p]; decide)
  have hadr1 : nvWorkPtr + BitVec.ofNat 64 (nvWorkBs ++ nvBadProbBs).length = nvHintsPtr := by
    rw [hl_wp]; rfl
  have hadr2 : nvWorkPtr + BitVec.ofNat 64 nvWorkBs.length = nvProbPtr := by
    rw [hl_w]; rfl
  have hself : Eq (nvCexSlabBytes.At nvWorkPtr) nvCexMem := rfl
  rw [show nvCexSlabBytes = (nvWorkBs ++ nvBadProbBs) ++ nvCexHintsBs from rfl,
    hsep1, hadr1, hsep2, hadr2] at hself
  have hbm :
      ((bytesMem nvWorkPtr nvWorkBs ⋆ bytesMem nvProbPtr nvBadProbBs) ⋆
        bytesMem nvHintsPtr nvCexHintsBs) nvCexMem := by
    rw [bytesMem_eq_At nvWorkPtr nvWorkBs (by rw [hl_w]; decide),
      bytesMem_eq_At nvProbPtr nvBadProbBs (by rw [hl_p]; decide),
      bytesMem_eq_At nvHintsPtr nvCexHintsBs (by rw [hl_h]; decide)]
    exact hself
  have heq :
      ((bytesMem nvWorkPtr nvWorkBs ⋆ bytesMem nvProbPtr nvBadProbBs) ⋆
        bytesMem nvHintsPtr nvCexHintsBs) =
      (bytesMem nvProbPtr nvBadProbBs ⋆ bytesMem nvHintsPtr nvCexHintsBs ⋆
        bytesMem nvWorkPtr nvWorkBs ⋆ (emp : Mem 64 → Prop)) := by
    rw [Std.ExtHashMap.sep_emp]
    ac_rfl
  exact heq ▸ hbm

/-- Concrete `Mem 64` non-vacuity witness showing `nvMem` discharges `cec_check_bytes_sound`. -/
public theorem nv_cec_check_bytes_wp :
    Func.wp cecSolvedEnv Src.Driver.cec_check_bytes_body
      (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ()) nvMem
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = nvWorkCap.toNat ∧
          (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) ∧
          (res = cecAccept64 →
            ∃ p : CecProb, parseCecProb nvProbBs = some p ∧ MiterEquiv p.toMiter) ∧
          (res = cecSat64 →
            ∃ p : CecProb, parseCecProb nvProbBs = some p ∧ MiterNonEquiv p.toMiter) ∧
          (bytesMem nvProbPtr nvProbBs ⋆ bytesMem nvHintsPtr [] ⋆ bytesMem nvWorkPtr workBs' ⋆
            (emp : Mem 64 → Prop)) m')
      (fun _ _ _ _ => False) :=
  cec_check_bytes_sound nvProbPtr nvProbLen nvHintsPtr nvHintsLen nvWorkPtr nvWorkCap
    nvProbBs [] nvWorkBs emp nvMem _ nvProbBs_length rfl nvWorkBs_length nvMem_sep
    (fun _ workBs' _ hwl hdom h20 h10 hm' => ⟨workBs', hwl, hdom, h20, h10, hm'⟩)

/-! ## 3. Kernel-Verified `NV-1` Accepting (`ret = 20`) & CEX (`ret = 10`) Theorems -/

private def cecFlatTbl : List TFlatFn :=
  reifyFns cecCoreModule.fns

private def nvAcceptSlab : SlabMem :=
  { base := nvWorkPtr
  , depth := 10
  , len := 668
  , tree := BTree.setBytesAux 10 (BTree.zero 10) 640 nvProbBs }

private def nvCexSlab : SlabMem :=
  { base := nvWorkPtr
  , depth := 10
  , len := 692
  , tree := BTree.setBytesAux 10
      (BTree.setBytesAux 10 (BTree.zero 10) 640 nvBadProbBs) 668 nvCexHintsBs }

private theorem nvAcceptSlab_rel : nvAcceptSlab.Rel nvMem := by
  refine ⟨by decide, by decide, BTree.setBytesAux_wf (BTree.zero_wf 10) _ _, fun p => ?_⟩
  have hl_w : nvWorkBs.length = 640 := List.length_replicate
  have hl_p : nvProbBs.length = 28 := rfl
  have hlen : nvSlabBytes.length = 668 := by
    rw [nvSlabBytes, List.length_append, hl_w, hl_p]
  dsimp only [nvMem]
  rw [get?_At nvSlabBytes nvWorkPtr p (by rw [hlen]; decide)]
  dsimp only [nvAcceptSlab]
  suffices h : ∀ idx : Nat,
      nvSlabBytes[idx]? =
        if idx < 668 then
          some (BTree.get 10 (BTree.setBytesAux 10 (BTree.zero 10) 640 nvProbBs) idx)
        else none from h _
  intro idx
  by_cases hlt : idx < 668
  · simp only [hlt, ↓reduceIte]
    rw [nvSlabBytes]
    by_cases hw : idx < 640
    · rw [List.getElem?_append_left (by omega), nvWorkBs, List.getElem?_replicate]
      simp only [hw, ↓reduceIte]
      rw [BTree.get_setBytesAux_out (BTree.zero_wf 10) (by rw [hl_p]; decide) (by omega)
        (Or.inl hw), BTree.get_zero]
    · rw [List.getElem?_append_right (by omega), hl_w, List.getElem?_eq_getElem (by omega)]
      have hB := BTree.get_setBytesAux_in (BTree.zero_wf 10) (off := 640) (k := idx - 640)
        (bs := nvProbBs) (by rw [hl_p]; decide) (by omega)
      rw [show 640 + (idx - 640) = idx by omega] at hB
      rw [hB]
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (by omega)

private theorem nvCexSlab_rel : nvCexSlab.Rel nvCexMem := by
  refine ⟨by decide, by decide,
    BTree.setBytesAux_wf (BTree.setBytesAux_wf (BTree.zero_wf 10) _ _) _ _, fun p => ?_⟩
  have hl_w : nvWorkBs.length = 640 := List.length_replicate
  have hl_p : nvBadProbBs.length = 28 := rfl
  have hl_h : nvCexHintsBs.length = 24 := rfl
  have hl_wp : (nvWorkBs ++ nvBadProbBs).length = 668 := by
    rw [List.length_append, hl_w, hl_p]
  have hlen : nvCexSlabBytes.length = 692 := by
    rw [nvCexSlabBytes, List.length_append, hl_wp, hl_h]
  dsimp only [nvCexMem]
  rw [get?_At nvCexSlabBytes nvWorkPtr p (by rw [hlen]; decide)]
  dsimp only [nvCexSlab]
  suffices h : ∀ idx : Nat,
      nvCexSlabBytes[idx]? =
        if idx < 692 then
          some (BTree.get 10
            (BTree.setBytesAux 10
              (BTree.setBytesAux 10 (BTree.zero 10) 640 nvBadProbBs) 668 nvCexHintsBs) idx)
        else none from h _
  intro idx
  have hwf1 := BTree.setBytesAux_wf (BTree.zero_wf 10) 640 nvBadProbBs
  by_cases hlt : idx < 692
  · simp only [hlt, ↓reduceIte]
    rw [nvCexSlabBytes]
    by_cases hwp : idx < 668
    · rw [List.getElem?_append_left (by omega)]
      rw [BTree.get_setBytesAux_out hwf1 (by rw [hl_h]; decide) (by omega) (Or.inl hwp)]
      by_cases hw : idx < 640
      · rw [List.getElem?_append_left (by omega), nvWorkBs, List.getElem?_replicate]
        simp only [hw, ↓reduceIte]
        rw [BTree.get_setBytesAux_out (BTree.zero_wf 10) (by rw [hl_p]; decide) (by omega)
          (Or.inl hw), BTree.get_zero]
      · rw [List.getElem?_append_right (by omega), hl_w, List.getElem?_eq_getElem (by omega)]
        have hB := BTree.get_setBytesAux_in (BTree.zero_wf 10) (off := 640) (k := idx - 640)
          (bs := nvBadProbBs) (by rw [hl_p]; decide) (by omega)
        rw [show 640 + (idx - 640) = idx by omega] at hB
        rw [hB]
    · rw [List.getElem?_append_right (by omega), hl_wp, List.getElem?_eq_getElem (by omega)]
      have hB := BTree.get_setBytesAux_in hwf1 (off := 668) (k := idx - 668)
        (bs := nvCexHintsBs) (by rw [hl_h]; decide) (by omega)
      rw [show 668 + (idx - 668) = idx by omega] at hB
      rw [hB]
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (by omega)

private def runSlabAccept : Option (BitVec 64) :=
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ())
  (runCall (bs := [i64]) cecFlatTbl 400 "cec_check_bytes" args nvAcceptSlab).map (fun p => p.1.1)

private def runSlabCex : Option (BitVec 64) :=
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ())
  (runCall (bs := [i64]) cecFlatTbl 400 "cec_check_bytes" args nvCexSlab).map (fun p => p.1.1)

private theorem runSlabAccept_eq : runSlabAccept = some cecAccept64 := by
  t_kernel_rfl

private theorem runSlabCex_eq : runSlabCex = some cecSat64 := by
  t_kernel_rfl

private theorem runCall_accept_exists :
    ∃ s', runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        cecFlatTbl 400 "cec_check_bytes"
        (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ()) nvAcceptSlab =
      some ((cecAccept64, ()), s') := by
  have h := runSlabAccept_eq
  dsimp only [runSlabAccept] at h
  cases hr : runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      cecFlatTbl 400 "cec_check_bytes"
      (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ()) nvAcceptSlab with
  | none => rw [hr] at h; cases h
  | some p =>
    rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
    rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    exact ⟨s', rfl⟩

private theorem runCall_cex_exists :
    ∃ s', runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        cecFlatTbl 400 "cec_check_bytes"
        (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ()) nvCexSlab =
      some ((cecSat64, ()), s') := by
  have h := runSlabCex_eq
  dsimp only [runSlabCex] at h
  cases hr : runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      cecFlatTbl 400 "cec_check_bytes"
      (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ()) nvCexSlab with
  | none => rw [hr] at h; cases h
  | some p =>
    rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
    rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    exact ⟨s', rfl⟩

private theorem cecFlatTbl_in_linked :
    ∀ e ∈ cecFlatTbl, e.toFn ∈ cecLinkedMod.fns :=
  reifyFns_in cecLinked_uninl_moduleOk (fun _ hfn => List.mem_append_right _ hfn)

private theorem cecFlatTbl_in_planLinked :
    ∀ e ∈ cecFlatTbl, e.toFn ∈ cecPlanLinkedMod.fns :=
  reifyFns_in cecPlanLinked_moduleOk (fun _ hfn => List.mem_append_right _ hfn)

/-- `NV-1` (accept, `ret = 20#64`): any postcondition `Q` valid for `cec_check_bytes` in the
closed `517`-function `cecLinkedMod` on `nvMem` MUST hold at `(20#64, m')` (kernel-reduced via
`t_kernel_rfl`, `<= std3`). Rules out vacuous `0`/`10`/UB returns. -/
public theorem cec_check_bytes_accept_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecLinkedMod cecLinkedEnv)
        Src.Driver.cec_check_bytes_body
        (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ()) nvMem
        Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (cecAccept64, ()) m' := by
  intro Q hwp
  obtain ⟨s', hrun⟩ := runCall_accept_exists
  have hnd : (cecLinkedMod.fns.map Fn.name).Nodup :=
    (List.nodup_append.mp cecLinked_uninl_moduleOk.nodup).1
  obtain ⟨m', _, hQ⟩ := wp_pin_of_runCall cecLinked_uninl_moduleOk hnd cecFlatTbl_in_linked
    (cecCheckBytesFn_mem_linked _) nvAcceptSlab_rel hrun hwp
  exact ⟨m', hQ⟩

/-- `NV-1` (counterexample, `ret = 10#64`): any postcondition `Q` valid for `cec_check_bytes` in
the closed `517`-function `cecLinkedMod` on `nvCexMem` (`nvBadProbBs` + `nvCexHintsBs`) MUST hold
at `(10#64, m')` (kernel-reduced via `t_kernel_rfl`, `<= std3`). -/
public theorem cec_check_bytes_cex_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecLinkedMod cecLinkedEnv)
        Src.Driver.cec_check_bytes_body
        (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ()) nvCexMem
        Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (cecSat64, ()) m' := by
  intro Q hwp
  obtain ⟨s', hrun⟩ := runCall_cex_exists
  have hnd : (cecLinkedMod.fns.map Fn.name).Nodup :=
    (List.nodup_append.mp cecLinked_uninl_moduleOk.nodup).1
  obtain ⟨m', _, hQ⟩ := wp_pin_of_runCall cecLinked_uninl_moduleOk hnd cecFlatTbl_in_linked
    (cecCheckBytesFn_mem_linked _) nvCexSlab_rel hrun hwp
  exact ⟨m', hQ⟩

/-! ## 4. Machine-Code NV Environment (`nvPlanEnv`) via `NvKit.InterpPin.slabEnv` -/

/-- Disjoint union of `cecPlanLinkedEnv` and the concrete `NvKit.slabEnv cecFlatTbl` environment
used by `Cec.LinkedPlanBridge` for concrete machine-code non-vacuity lifts. -/
public def nvPlanEnv : Env :=
  fun f as bs xs m Q X =>
    cecPlanLinkedEnv f as bs xs m Q X ∨ slabEnv cecFlatTbl f as bs xs m Q X

/-- Every function in `cecPlanLinkedMod` implements `nvPlanEnv`. -/
public theorem nvPlanEnv_wp :
    ∀ f ∈ cecPlanLinkedMod.fns, ∀ xs m Q X,
      nvPlanEnv f.name f.as f.rs xs m Q X → Func.wp nvPlanEnv f.body xs m Q X := by
  intro f hf xs m Q X h
  rcases h with hOrig | hSlab
  · obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
    exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hg => Or.inl hg)
      ((cecPlanLinked_moduleOk.fnsOk pre f post hsp).2.2 xs m Q X hOrig)
  · have hnd : (cecPlanLinkedMod.fns.map Fn.name).Nodup :=
      (List.nodup_append.mp cecPlanLinked_moduleOk.nodup).1
    exact slabEnv_wp_of_mem hnd cecFlatTbl_in_planLinked
      (fun _ _ _ _ _ _ _ hs => Or.inr hs) f hf xs m Q X hSlab

/-- `nvPlanEnv` ignores exit continuations at `"cec_check_bytes"`. -/
public theorem nvPlanEnv_noExit :
    ∀ args m Q X X',
      nvPlanEnv "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] args m Q X →
      nvPlanEnv "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] args m Q X' := by
  intro args m Q X X' h
  rcases h with h1 | h2
  · exact Or.inl (cecLinkedEnvOf_noExit _ _ _ _ _ _ _ _ _ h1)
  · exact Or.inr h2

/-- Concrete `nvPlanEnv` witness forcing return value `20#64` on `nvMem` (`nvProbBs`, `[]`). -/
public theorem nvPlanEnv_accept_witness :
    nvPlanEnv "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ()) nvMem
      (fun rets _ => rets = (cecAccept64, ())) (fun _ _ _ _ => False) := by
  obtain ⟨_, hrun⟩ := runCall_accept_exists
  exact Or.inr (slabEnv_of_runCall nvAcceptSlab_rel hrun _)

/-- Concrete `nvPlanEnv` witness forcing return value `10#64` on `nvCexMem`
(`nvBadProbBs`, `nvCexHintsBs`). -/
public theorem nvPlanEnv_cex_witness :
    nvPlanEnv "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ()) nvCexMem
      (fun rets _ => rets = (cecSat64, ())) (fun _ _ _ _ => False) := by
  obtain ⟨_, hrun⟩ := runCall_cex_exists
  exact Or.inr (slabEnv_of_runCall nvCexSlab_rel hrun _)

end LeanQbe.T.Examples.Cec.Proofs.FullNv
