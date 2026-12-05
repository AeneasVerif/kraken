/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Witness.Proofs.Full
public import LeanQbe.T.Examples.Cec.Witness.Proofs.Common
public import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# Witness Checker Non-Vacuity Witnesses (`Cec/Witness/Proofs/FullNv.lean`)

Establishes both static (`NV-0`) and kernel-reduced `Func.wp` (`NV-1`, via `NvKit.InterpPin.runCall`
over standalone `23`-fn `aigWitnessModule`) non-vacuity witnesses for `aig_check_witness`
(`<= std3`):
1. **Valid UNSAFE witness (`10#64`):** 1-latch toggle `"aig 1 0 1 0 0 1\n3 0\n2\n"` with
   2-frame witness `"1\nb0\n0\n\n\n.\n"` hitting bad property `0` at cycle `t = 1`.
2. **Reject witness (`0#64`):** same 1-latch toggle with 1-frame witness `"1\nb0\n0\n\n.\n"` that
   terminates before bad fires.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Witness.Proofs.FullNv

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Witness.Src.Check
open LeanQbe.T.Examples.Cec.Witness.Src.Module
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs
open LeanQbe.T.Examples.Cec.Witness.Proofs.Full

/-! ## 1. Concrete 1-Latch Toggle AIGER 1.9 & Witness Fixtures -/

/-- 1-latch toggle AIGER 1.9 (`aig 1 0 1 0 0 1\n3 0\n2\n`): latch0 reset `0`, next `!latch0`,
bad0 = `latch0`. -/
@[expose] public def toggleAigBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x31, 0x20, 0x30, 0x20, 0x31, 0x20, 0x30, 0x20, 0x30, 0x20, 0x31, 0x0a
  , 0x33, 0x20, 0x30, 0x0a
  , 0x32, 0x0a ]

/-- Valid 2-frame safety witness (`1\nb0\n0\n\n\n.\n`): cycle 0 `st=0 -> 1`, cycle 1 `st=1` hits. -/
@[expose] public def toggleWitValidBs : List UInt8 :=
  [ 0x31, 0x0a, 0x62, 0x30, 0x0a, 0x30, 0x0a, 0x0a, 0x0a, 0x2e, 0x0a ]

/-- Rejecting 1-frame witness (`1\nb0\n0\n\n.\n`): terminates at cycle 0 before bad fires. -/
@[expose] public def toggleWitRejectBs : List UInt8 :=
  [ 0x31, 0x0a, 0x62, 0x30, 0x0a, 0x30, 0x0a, 0x0a, 0x2e, 0x0a ]

/-- Parsed 1-latch toggle `Aiger19`. -/
@[expose] public def toggleAig19 : Aiger19 :=
  { base := { I := 0, L := 1, O := 0, A := 0, latchNext := #[3], latchReset := #[.zero],
              outs := #[], ands := #[] }
  , bad := #[2], cons := #[], justice := #[], fair := #[], nFields := 6 }

/-- Parsed valid 2-frame `Witness19`. -/
@[expose] public def toggleWitValid : Witness19 :=
  { prop := 0, init := #[some false], frames := #[#[], #[]] }

/-- Parsed rejecting 1-frame `Witness19`. -/
@[expose] public def toggleWitReject : Witness19 :=
  { prop := 0, init := #[some false], frames := #[#[]] }

public theorem toggleAig_parse : parseAiger19 toggleAigBs = some toggleAig19 := by
  t_kernel_rfl

public theorem toggleWitValid_parse :
    parseWitness19 toggleWitValidBs 0 1 = some toggleWitValid := by
  t_kernel_rfl

public theorem toggleWitReject_parse :
    parseWitness19 toggleWitRejectBs 0 1 = some toggleWitReject := by
  t_kernel_rfl

/-- Static `NV-0` witness: `toggleWitValid` hits bad property `0` of `toggleAig19` at `t = 1`. -/
public theorem aig_witness_nv0_toggle_hits :
    parseAiger19 toggleAigBs = some toggleAig19 ∧
    parseWitness19 toggleWitValidBs toggleAig19.base.I toggleAig19.base.L =
      some toggleWitValid ∧
    WitnessHits toggleAig19 toggleWitValid 1 ∧
    toggleAig19.BadReachableAt 0 1 := by
  have hHit : WitnessHits toggleAig19 toggleWitValid 1 := by
    refine ⟨by decide, by decide, ⟨rfl, fun j => by
      rcases j with ⟨j, hj⟩
      have : j = 0 := by dsimp [toggleAig19] at hj; omega
      subst this; trivial⟩, ?_, ?_⟩
    · intro _ _ c hc; cases hc
    · decide
  exact ⟨toggleAig_parse, toggleWitValid_parse, hHit, witnessHits_badReachable hHit⟩

/-! ## 2. Generic `3072`-Byte Depth-12 `SlabMem` & `Mem 64` Case Runner -/

@[expose] public def wcNvDescPtr : BitVec 64 := 0x1000#64
@[expose] public def wcNvAigPtr  : BitVec 64 := 0x1030#64
@[expose] public def wcNvWorkPtr : BitVec 64 := 0x1400#64
@[expose] public def wcNvWorkCap : BitVec 64 := 0x800#64

/-- Parameterized concrete test layout inside a contiguous `3072`-byte (`depth = 12`) slab. -/
public structure WcNvCase where
  aigBs : List UInt8
  witBs : List UInt8
  hPre : 48 + aigBs.length + witBs.length ≤ 1024

@[expose] public def WcNvCase.witPtr (c : WcNvCase) : BitVec 64 :=
  wcNvAigPtr + BitVec.ofNat 64 c.aigBs.length

@[expose] public def WcNvCase.desc (c : WcNvCase) : WitDescState where
  aig_ptr := wcNvAigPtr
  aig_len := BitVec.ofNat 64 c.aigBs.length
  wit_ptr := c.witPtr
  wit_len := BitVec.ofNat 64 c.witBs.length
  work_ptr := wcNvWorkPtr
  work_cap := wcNvWorkCap

@[expose] public def WcNvCase.descBs (c : WcNvCase) : List UInt8 :=
  let d := c.desc
  Int.toBytes 8 d.aig_ptr.toInt ++ Int.toBytes 8 d.aig_len.toInt ++
    (Int.toBytes 8 d.wit_ptr.toInt ++ Int.toBytes 8 d.wit_len.toInt ++
      (Int.toBytes 8 d.work_ptr.toInt ++ Int.toBytes 8 d.work_cap.toInt))

@[expose] public def WcNvCase.preBs (c : WcNvCase) : List UInt8 :=
  c.descBs ++ c.aigBs ++ c.witBs

@[expose] public def WcNvCase.padPtr (c : WcNvCase) : BitVec 64 :=
  c.witPtr + BitVec.ofNat 64 c.witBs.length

@[expose] public def WcNvCase.padBs (c : WcNvCase) : List UInt8 :=
  List.replicate (1024 - c.preBs.length) (0 : UInt8)

@[expose] public def wcNvWorkBs : List UInt8 :=
  List.replicate 2048 (0 : UInt8)

@[expose] public def WcNvCase.slabBytes (c : WcNvCase) : List UInt8 :=
  c.preBs ++ c.padBs ++ wcNvWorkBs

@[expose] public def WcNvCase.mem (c : WcNvCase) : Mem 64 :=
  c.slabBytes.At wcNvDescPtr

@[expose] public def WcNvCase.slab (c : WcNvCase) : SlabMem where
  base := wcNvDescPtr
  depth := 12
  len := 3072
  tree := BTree.setBytesAux 12 (BTree.zero 12) 0 c.preBs

private theorem WcNvCase.descBs_eq (c : WcNvCase) :
    c.descBs = (toWitDesc c.desc).toBytes := by
  simp only [WcNvCase.descBs, toWitDesc, Spec.WitDesc.toBytes, List.append_assoc]

private theorem WcNvCase.descBs_len_eq (c : WcNvCase) : c.descBs.length = 48 := by
  simp only [WcNvCase.descBs, List.length_append, Int.toBytes_length]

private theorem WcNvCase.preBs_len_eq (c : WcNvCase) :
    c.preBs.length = 48 + c.aigBs.length + c.witBs.length := by
  simp only [WcNvCase.preBs, WcNvCase.descBs_len_eq, List.length_append]

private theorem WcNvCase.preBs_len_le (c : WcNvCase) : c.preBs.length ≤ 1024 := by
  rw [c.preBs_len_eq]; exact c.hPre

public theorem WcNvCase.slabBytes_len (c : WcNvCase) : c.slabBytes.length = 3072 := by
  have hp := c.preBs_len_le
  simp only [WcNvCase.slabBytes, WcNvCase.padBs, wcNvWorkBs, List.length_append,
    List.length_replicate]
  omega

public theorem WcNvCase.slab_rel (c : WcNvCase) : c.slab.Rel c.mem := by
  refine ⟨by dsimp [WcNvCase.slab]; decide, by dsimp [WcNvCase.slab]; decide,
    by dsimp only [WcNvCase.slab]; exact BTree.setBytesAux_wf (BTree.zero_wf 12) _ _, fun p => ?_⟩
  have hlen := c.slabBytes_len
  have hPreLe := c.preBs_len_le
  dsimp only [WcNvCase.mem]
  rw [get?_At c.slabBytes wcNvDescPtr p (by rw [hlen]; decide)]
  dsimp only [WcNvCase.slab]
  suffices h : ∀ idx : Nat,
      c.slabBytes[idx]? =
        if idx < 3072 then
          some (BTree.get 12 (BTree.setBytesAux 12 (BTree.zero 12) 0 c.preBs) idx)
        else none from h _
  intro idx
  by_cases hlt : idx < 3072
  · simp only [hlt, ↓reduceIte]
    rw [WcNvCase.slabBytes, List.append_assoc]
    by_cases hw : idx < c.preBs.length
    · rw [List.getElem?_append_left hw, List.getElem?_eq_getElem hw]
      have hB := BTree.get_setBytesAux_in (BTree.zero_wf 12) (off := 0) (k := idx)
        (bs := c.preBs) (by omega) hw
      rw [Nat.zero_add] at hB
      rw [hB]
    · have hPadLen : c.padBs.length = 1024 - c.preBs.length := List.length_replicate
      have hWorkLen : wcNvWorkBs.length = 2048 := List.length_replicate
      rw [List.getElem?_append_right (by omega)]
      have hZero : (c.padBs ++ wcNvWorkBs)[idx - c.preBs.length]? = some (0 : UInt8) := by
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

private theorem bv64_add_ofNat_assoc_wc (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem WcNvCase.mem_sep (c : WcNvCase) :
    (witDescMem wcNvDescPtr c.desc ⋆ bytesMem c.desc.aig_ptr c.aigBs ⋆
      bytesMem c.desc.wit_ptr c.witBs ⋆ bytesMem c.desc.work_ptr wcNvWorkBs ⋆
      bytesMem c.padPtr c.padBs) c.mem := by
  have hPreLe := c.preBs_len_le
  have hPreEq := c.preBs_len_eq
  have hdLen : c.descBs.length = 48 := c.descBs_len_eq
  have hPadLen : c.padBs.length = 1024 - c.preBs.length := List.length_replicate
  have hwLen : wcNvWorkBs.length = 2048 := List.length_replicate
  have hself : Eq (c.slabBytes.At wcNvDescPtr) c.mem := rfl
  have h1 := Mem.At_append_sep (c.preBs ++ c.padBs) wcNvWorkBs wcNvDescPtr
    (by simp only [List.length_append, hPadLen, hwLen]; omega)
  have h2 := Mem.At_append_sep c.preBs c.padBs wcNvDescPtr (by rw [hPadLen]; omega)
  have h3 := Mem.At_append_sep (c.descBs ++ c.aigBs) c.witBs wcNvDescPtr
    (by simp only [List.length_append, hdLen] at *; omega)
  have h4 := Mem.At_append_sep c.descBs c.aigBs wcNvDescPtr
    (by simp only [List.length_append, hdLen] at *; omega)
  have hwk : wcNvDescPtr + BitVec.ofNat 64 (c.preBs ++ c.padBs).length = c.desc.work_ptr := by
    rw [List.length_append, hPadLen, show c.preBs.length + (1024 - c.preBs.length) = 1024 by omega]
    rfl
  have hpd : wcNvDescPtr + BitVec.ofNat 64 c.preBs.length = c.padPtr := by
    rw [hPreEq]
    simp only [WcNvCase.padPtr, WcNvCase.witPtr]
    rw [← bv64_add_ofNat_assoc_wc, ← bv64_add_ofNat_assoc_wc]; rfl
  have haig : wcNvDescPtr + BitVec.ofNat 64 c.descBs.length = c.desc.aig_ptr := by
    rw [hdLen]; rfl
  have hwit : wcNvDescPtr + BitVec.ofNat 64 (c.descBs ++ c.aigBs).length = c.desc.wit_ptr := by
    simp only [WcNvCase.desc, WcNvCase.witPtr, List.length_append, hdLen]
    rw [← bv64_add_ofNat_assoc_wc]; rfl
  rw [WcNvCase.slabBytes, h1, hwk, h2, hpd, WcNvCase.preBs, h3, hwit, h4, haig] at hself
  rw [← bytesMem_eq_At _ c.aigBs (by omega), ← bytesMem_eq_At _ c.witBs (by omega),
    ← bytesMem_eq_At _ c.padBs (by omega), ← bytesMem_eq_At _ wcNvWorkBs (by omega)] at hself
  rw [witDescMem_eq_At]
  dsimp only [Spec.WitDesc.At]
  rw [← c.descBs_eq]
  have hPadWork :
      (bytesMem c.padPtr c.padBs ⋆ bytesMem c.desc.work_ptr wcNvWorkBs) =
      (bytesMem c.desc.work_ptr wcNvWorkBs ⋆ bytesMem c.padPtr c.padBs) := sep_comm _ _
  change (Eq (c.descBs.At wcNvDescPtr) ⋆ bytesMem c.desc.aig_ptr c.aigBs ⋆
      bytesMem c.desc.wit_ptr c.witBs ⋆ bytesMem c.desc.work_ptr wcNvWorkBs ⋆
      bytesMem c.padPtr c.padBs) c.mem
  simp only [sep_assoc] at hself ⊢
  rw [hPadWork] at hself
  exact hself

/-! ## 3. Concrete Kernel-Reduced `NV-1` Table & Shared `Func.wp` Pin -/

@[expose] public def nvWitnessTbl : List TFlatFn :=
  reifyFns aigWitnessModule.fns

public theorem nvWitnessTbl_in_mod :
    ∀ e ∈ nvWitnessTbl, e.toFn ∈ aigWitnessModule.fns :=
  reifyFns_in aigWitness_moduleOk (fun _ h => h)

private theorem aigWitnessModule_fns_nodup :
    (aigWitnessModule.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp aigWitness_moduleOk.nodup).1

private theorem wp_pin_wc_case (c : WcNvCase) {fuel : Nat} {res : BitVec 64} {s' : SlabMem}
    (hrun : runCall (as := [i64]) (bs := [i64]) nvWitnessTbl fuel
      "aig_check_witness" (wcNvDescPtr, ()) c.slab = some ((res, ()), s'))
    (Q : Post [i64])
    (hwp : Func.wp (Env.ofModule aigWitnessModule aigWitnessEnv)
      aig_check_witness_body (wcNvDescPtr, ()) c.mem Q (fun _ _ _ _ => False)) :
    ∃ m' : Mem 64, s'.Rel m' ∧ Q (res, ()) m' :=
  wp_pin_of_runCall aigWitness_moduleOk aigWitnessModule_fns_nodup
    nvWitnessTbl_in_mod aigWitnessModule_fn_mem c.slab_rel hrun hwp

@[expose] public def toggleValidNvCase : WcNvCase where
  aigBs := toggleAigBs
  witBs := toggleWitValidBs
  hPre := by decide

@[expose] public def toggleRejectNvCase : WcNvCase where
  aigBs := toggleAigBs
  witBs := toggleWitRejectBs
  hPre := by decide

public theorem toggleValidNvCase_run :
    (runCall (as := [i64]) (bs := [i64]) nvWitnessTbl 200000 "aig_check_witness"
      (wcNvDescPtr, ()) toggleValidNvCase.slab).map Prod.fst = some (wcSat64, ()) := by
  t_kernel_rfl

public theorem toggleRejectNvCase_run :
    (runCall (as := [i64]) (bs := [i64]) nvWitnessTbl 200000 "aig_check_witness"
      (wcNvDescPtr, ()) toggleRejectNvCase.slab).map Prod.fst = some (wcReject64, ()) := by
  t_kernel_rfl

private theorem wcNvCase_aig_len (c : WcNvCase) : c.aigBs.length = c.desc.aig_len.toNat := by
  have hLe := c.preBs_len_le; have hEq := c.preBs_len_eq
  dsimp only [WcNvCase.desc]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem wcNvCase_wit_len (c : WcNvCase) : c.witBs.length = c.desc.wit_len.toNat := by
  have hLe := c.preBs_len_le; have hEq := c.preBs_len_eq
  dsimp only [WcNvCase.desc]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem wcNvCase_work_len : wcNvWorkBs.length = wcNvWorkCap.toNat := by
  rw [wcNvWorkBs, List.length_replicate]; rfl

/-- Kernel-verified valid UNSAFE witness `NV-1` (`ret = 10#64` = `wcSat64`): any postcondition `Q`
valid for `aig_check_witness` in closed `aigWitnessModule` on `toggleValidNvCase.mem` holds at
`(10#64, m')`. -/
public theorem aig_witness_nv_valid :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule aigWitnessModule aigWitnessEnv)
        aig_check_witness_body (wcNvDescPtr, ()) toggleValidNvCase.mem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (wcSat64, ()) m' := by
  intro Q hwp
  obtain ⟨s', hrun⟩ := runCall_of_map_fst toggleValidNvCase_run
  obtain ⟨m', _, hQ⟩ := wp_pin_wc_case toggleValidNvCase hrun Q hwp
  exact ⟨m', hQ⟩

/-- Kernel-verified rejecting witness `NV-1` (`ret = 0#64` = `wcReject64`): any postcondition `Q`
valid for `aig_check_witness` in closed `aigWitnessModule` on `toggleRejectNvCase.mem` holds at
`(0#64, m')`. -/
public theorem aig_witness_nv_reject :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule aigWitnessModule aigWitnessEnv)
        aig_check_witness_body (wcNvDescPtr, ()) toggleRejectNvCase.mem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (wcReject64, ()) m' := by
  intro Q hwp
  obtain ⟨s', hrun⟩ := runCall_of_map_fst toggleRejectNvCase_run
  obtain ⟨m', _, hQ⟩ := wp_pin_wc_case toggleRejectNvCase hrun Q hwp
  exact ⟨m', hQ⟩

/-- Shared soundness instantiation helper for concrete `WcNvCase` inputs. -/
public theorem aig_witness_nv_case_sound (c : WcNvCase) :
    Func.wp (Env.ofModule aigWitnessModule aigWitnessEnv)
      aig_check_witness_body (wcNvDescPtr, ()) c.mem
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = c.desc.work_cap.toNat ∧
          (res = wcSat64 ∨ res = wcReject64) ∧
          (witDescMem wcNvDescPtr c.desc ⋆ bytesMem c.desc.aig_ptr c.aigBs ⋆
            bytesMem c.desc.wit_ptr c.witBs ⋆ bytesMem c.desc.work_ptr workBs' ⋆
            bytesMem c.padPtr c.padBs) m' ∧
          (res = wcSat64 →
            ∃ (g : Aiger19) (w : Witness19) (t : Nat),
              parseAiger19 c.aigBs = some g ∧
              parseWitness19 c.witBs g.base.I g.base.L = some w ∧
              t + 1 ≤ w.frames.size ∧
              WitnessHits g w t ∧
              g.BadReachableAt w.prop t))
      (fun _ _ _ _ => False) :=
  aig_check_witness_sound wcNvDescPtr c.desc c.aigBs c.witBs wcNvWorkBs
    (bytesMem c.padPtr c.padBs) c.mem (by decide)
    (wcNvCase_aig_len c) (wcNvCase_wit_len c) wcNvCase_work_len c.mem_sep

end LeanQbe.T.Examples.Cec.Witness.Proofs.FullNv
