/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Proofs.Full
public import LeanQbe.T.Examples.Cec.KissatLink
public import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# CEC v2 Non-Trivial Tier-1 Kitten Non-Vacuity Witness (`Cec.Proofs.FullNvKitten`)

Establishes kernel-verified (`t_kernel_rfl`, `<= std3`) non-vacuity for `cec_check_bytes` on the
minimal 2-PI / 2-gate equivalent miter from `Kissat.Proof.FullNvCec` (`g3 = and(2, 4)`,
`g4 = and(3, 6)`, `outs = [(8, 0)]`, empty `hints`), with a `520 KiB` (`532,480` B) workspace
satisfying `sub_avail ≥ CEC_KITTEN_MIN_AVAIL` (`524,288` B):

- **Tier-0 strash miss (`cec_check_bytes_kitten_tier0_miss`):** Tier-0 structural hashing
  (`cec_strash_step` + `cec_fold_miter_xor`) does NOT collapse `g4 = ¬x₀ ∧ (x₀ ∧ x₁)` to `0`;
  running with `kitten_solve` removed from the table fails (`= none`).
- **Tier-1 Kitten execution without Tier-2 Kissat (`cec_check_bytes_kitten_nv`):** Using a table
  `cecKittenOnlyTbl` that explicitly omits `kissat_solve_bytes` and `cec_cone_refute_kissat`,
  `NvKit.InterpPin.runCall` reduces `cec_check_bytes` in the Lean kernel to `20#64` (`CEC_ACCEPT`),
  forcing every valid `Func.wp` postcondition `Q` under `Env.ofModule cecLinkedMod cecLinkedEnv`
  on `nvKMem` to hold at `(20#64, m')` alongside `nvKittenEvidence m'` (`CecCtx.kitten_ok = 1`,
  `out_ok = 1`, and Kitten header `K6H_NV = 4`, `K6H_NC = 6`, `K6H_INCONS = 1`, `K6H_TICKS = 8`,
  `K6H_STATUS = 20`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Proofs.FullNvKitten

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Full
open LeanQbe.T.Examples.Cec.KissatLink

/-! ## 1. 2-PI / 2-Gate Equivalent `CEC2` Payload (`nvKProbBs`) -/

/-- Minimal 2-PI / 2-gate equivalent `CEC2` problem buffer (`n_pi = 2`, `n_gates = 2`, `n_out = 1`,
`g3 = and(2, 4)`, `g4 = and(3, 6)`, `outs = [(8, 0)]`, `44` bytes = `11` little-endian `u32`s). -/
@[expose] public def nvKProbBs : List UInt8 :=
  [ 0x43, 0x45, 0x43, 0x32
  , 2, 0, 0, 0
  , 2, 0, 0, 0
  , 2, 0, 0, 0
  , 1, 0, 0, 0
  , 2, 0, 0, 0
  , 4, 0, 0, 0
  , 3, 0, 0, 0
  , 6, 0, 0, 0
  , 8, 0, 0, 0
  , 0, 0, 0, 0 ]

/-- Parsed `CecProb` for `nvKProbBs`. -/
@[expose] public def nvKProb : CecProb :=
  { orig := { A := 2, nodes := #[(2, 4), (3, 6)] }, outs := [(8, 0)] }

public theorem nvKProbBs_parse : parseCecProb nvKProbBs = some nvKProb := by
  unfold parseCecProb
  simp [nvKProbBs, nvKProb, rd32List, rd32LE, cec2Magic, cec2Version, cecMaxNodes, cecMaxOut,
    parseGates, parseOutPairs]

public theorem nvKProb_miterEquiv : MiterEquiv nvKProb.toMiter := by
  intro ρ p hp
  simp only [nvKProb, CecProb.toMiter, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  dsimp only [nvKProb, CecProb.toMiter, Aig.evalLit, Aig.evalNode, Aig.evalNodes, Aig.initVals]
  rw [show (Array.ofFn (n := 2 + 1) fun (i : Fin (2 + 1)) =>
      if i.val == 0 then false else ρ i.val) = #[false, ρ 1, ρ 2] by
    ext i _ _
    · rfl
    · rcases i with _ | _ | _ | i <;> first | rfl | omega]
  cases ρ 1 <;> cases ρ 2 <;> decide

/-- Static equivalence certificate for `nvKProbBs`. -/
public theorem cec_nv_kitten_parse_equiv :
    ∃ p : CecProb, parseCecProb nvKProbBs = some p ∧ MiterEquiv p.toMiter :=
  ⟨nvKProb, nvKProbBs_parse, nvKProb_miterEquiv⟩

/-! ## 2. `532,524`-Byte `Mem 64` Precondition Slab (`520 KiB` Workspace) -/

@[expose] public def nvKWorkPtr : BitVec 64 := 0x1000#64
@[expose] public def nvKWorkCap : BitVec 64 := 0x82000#64
@[expose] public def nvKProbPtr : BitVec 64 := 0x83000#64
@[expose] public def nvKProbLen : BitVec 64 := 44#64
@[expose] public def nvKHintsPtr : BitVec 64 := 0x8302C#64
@[expose] public def nvKHintsLen : BitVec 64 := 0#64

@[expose] public def nvKWorkBs : List UInt8 :=
  List.replicate 532480 (0 : UInt8)

@[expose] public def nvKSlabBytes : List UInt8 :=
  nvKWorkBs ++ nvKProbBs

/-- Concrete `532,524`-byte `Mem 64` slab (`532,480` B work at `0x1000` + `nvKProbBs` at
`0x83000`). -/
@[expose] public def nvKMem : Mem 64 :=
  nvKSlabBytes.At nvKWorkPtr

public theorem nvKProbBs_length : nvKProbBs.length = nvKProbLen.toNat := rfl

public theorem nvKWorkBs_length : nvKWorkBs.length = nvKWorkCap.toNat := by
  rw [nvKWorkBs, List.length_replicate]; rfl

public theorem nvKSlabBytes_length : nvKSlabBytes.length = 532524 := by
  rw [nvKSlabBytes, List.length_append, nvKWorkBs, List.length_replicate]
  rfl

/-- `nvKMem` satisfies the three-buffer separation-logic footprint of `cecCheckBytesSpec`. -/
public theorem nvKMem_sep :
    (bytesMem nvKProbPtr nvKProbBs ⋆ bytesMem nvKHintsPtr [] ⋆ bytesMem nvKWorkPtr nvKWorkBs ⋆
      (emp : Mem 64 → Prop)) nvKMem := by
  have hl_w : nvKWorkBs.length = 532480 := List.length_replicate
  have hl_p : nvKProbBs.length = 44 := rfl
  have hlen : nvKWorkBs.length + nvKProbBs.length ≤ 2 ^ 64 := by
    rw [hl_w, hl_p]; decide
  have hsep := Mem.At_append_sep nvKWorkBs nvKProbBs nvKWorkPtr hlen
  have hself : Eq (nvKSlabBytes.At nvKWorkPtr) nvKMem := rfl
  have hadr : nvKWorkPtr + BitVec.ofNat 64 nvKWorkBs.length = nvKProbPtr := by
    rw [hl_w]; rfl
  rw [show nvKSlabBytes = nvKWorkBs ++ nvKProbBs from rfl, hsep, hadr] at hself
  have hwp : (bytesMem nvKWorkPtr nvKWorkBs ⋆ bytesMem nvKProbPtr nvKProbBs) nvKMem := by
    rw [bytesMem_eq_At nvKWorkPtr nvKWorkBs (by rw [hl_w]; decide),
      bytesMem_eq_At nvKProbPtr nvKProbBs (by rw [hl_p]; decide)]
    exact hself
  have hpw : (bytesMem nvKProbPtr nvKProbBs ⋆ bytesMem nvKWorkPtr nvKWorkBs) nvKMem := by
    rw [sep_comm]; exact hwp
  simpa [bytesMem_nil, Std.ExtHashMap.sep_emp, Std.ExtHashMap.emp_sep, sep_assoc] using hpw

/-- Concrete `Mem 64` non-vacuity witness showing `nvKMem` discharges `cec_check_bytes_sound`. -/
public theorem nvK_cec_check_bytes_wp :
    Func.wp cecSolvedEnv Src.Driver.cec_check_bytes_body
      (nvKProbPtr, nvKProbLen, nvKHintsPtr, nvKHintsLen, nvKWorkPtr, nvKWorkCap, ()) nvKMem
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = nvKWorkCap.toNat ∧
          (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) ∧
          (res = cecAccept64 →
            ∃ p : CecProb, parseCecProb nvKProbBs = some p ∧ MiterEquiv p.toMiter) ∧
          (res = cecSat64 →
            ∃ p : CecProb, parseCecProb nvKProbBs = some p ∧ MiterNonEquiv p.toMiter) ∧
          (bytesMem nvKProbPtr nvKProbBs ⋆ bytesMem nvHintsPtr [] ⋆ bytesMem nvKWorkPtr workBs' ⋆
            (emp : Mem 64 → Prop)) m')
      (fun _ _ _ _ => False) :=
  cec_check_bytes_sound nvKProbPtr nvKProbLen nvKHintsPtr nvKHintsLen nvKWorkPtr nvKWorkCap
    nvKProbBs [] nvKWorkBs emp nvKMem _ nvKProbBs_length rfl nvKWorkBs_length nvKMem_sep
    (fun _ workBs' _ hwl hdom h20 h10 hm' => ⟨workBs', hwl, hdom, h20, h10, hm'⟩)

/-! ## 3. Post-State Kitten-Tier Evidence (`nvKittenEvidence`) -/

/-- Direct `Mem 64` evidence from the workspace after `cec_check_bytes` proving Tier-1 Kitten
ran and refuted the 4-var / 7-clause Tseitin cone: `CecCtx.kitten_ok = 1`, `CecCtx.out_ok = 1`,
`K6H_NV = 4`, `K6H_NC = 6`, `K6H_INCONS = 1`, `K6H_TICKS = 8`, `K6H_STATUS = 20`. -/
@[expose] public def nvKittenEvidence (m' : Mem 64) : Prop :=
  m'.loadBytes (nvKWorkPtr + 224#64) 4 = some [1, 0, 0, 0] ∧
  m'.loadBytes (nvKWorkPtr + 232#64) 4 = some [1, 0, 0, 0] ∧
  m'.loadBytes 415232#64 8 = some [4, 0, 0, 0, 6, 0, 0, 0] ∧
  m'.loadBytes 415256#64 4 = some [1, 0, 0, 0] ∧
  m'.loadBytes 415276#64 4 = some [8, 0, 0, 0] ∧
  m'.loadBytes 415304#64 4 = some [20, 0, 0, 0]

/-- Shared `SlabMem` helper projecting `nvKittenEvidence` across `s'.Rel m'`. -/
public theorem nvKittenEvidence_of_slab {s' : SlabMem} {m' : Mem 64} (hrel : s'.Rel m')
    (hkok : s'.loadBytes (nvKWorkPtr + 224#64) 4 = some [1, 0, 0, 0])
    (hout : s'.loadBytes (nvKWorkPtr + 232#64) 4 = some [1, 0, 0, 0])
    (hnvc : s'.loadBytes 415232#64 8 = some [4, 0, 0, 0, 6, 0, 0, 0])
    (hinc : s'.loadBytes 415256#64 4 = some [1, 0, 0, 0])
    (htik : s'.loadBytes 415276#64 4 = some [8, 0, 0, 0])
    (hsts : s'.loadBytes 415304#64 4 = some [20, 0, 0, 0]) :
    nvKittenEvidence m' :=
  ⟨ SlabMem.loadBytes_eq hrel hkok
  , SlabMem.loadBytes_eq hrel hout
  , SlabMem.loadBytes_eq hrel hnvc
  , SlabMem.loadBytes_eq hrel hinc
  , SlabMem.loadBytes_eq hrel htik
  , SlabMem.loadBytes_eq hrel hsts ⟩

/-! ## 4. Kernel-Verified Tier-1 Kitten Witness (`ret = 20`, Zero Kissat Calls) -/

/-- Exact subset of `bbCoreFns ++ kissatModule.fns` needed for Kitten init & solving,
explicitly **omitting** `kissat_solve_bytes` and `cec_cone_refute_kissat`. -/
@[expose] public def cecKittenKeepNames : List Sym :=
  [ "bv_hash_pair"
  , "kissat_is_ws", "kissat_is_digit", "kissat_skip_ws1", "kissat_skip_ws_comments"
  , "kissat_read_nat", "kissat_parse_header", "kissat_fixed_bytes"
  , "kissat_calc_max_vars", "kissat_calc_extend_cap", "kissat_calc_scratch_cap"
  , "kissat_init_ptrs", "kissat_init_arenas", "kissat_init_header"
  , "kissat_zero_tables_part1", "kissat_zero_tables_part2"
  , "kissat_init_state_impl", "kissat_init_state", "kissat_init_workspace", "kissat_tiers_init"
  , "kitten_max_vars", "kitten_add_ticks", "kitten_init", "kitten_watch_clause"
  , "kitten_assign", "kitten_add_clause", "kitten_propagate", "kitten_backtrack"
  , "kitten_move_to_front", "kitten_analyze", "kitten_analyze_clause"
  , "kitten_decide", "kitten_solve", "kitten_extract_and_solve" ]

@[expose] public def cecKittenOnlyFns : List Fn :=
  cecCoreModule.fns.filter (fun fn => fn.name != "cec_cone_refute_kissat") ++
  bbCoreFns.filter (fun fn => fn.name ∈ cecKittenKeepNames) ++
  kissatModule.fns.filter (fun fn => fn.name ∈ cecKittenKeepNames)

@[expose] public def cecKittenOnlyTbl : List TFlatFn :=
  reifyFns cecKittenOnlyFns

/-- Depth-20 `SlabMem` (`1 MiB` address window) representing `nvKMem`. -/
@[expose] public def nvKSlab : SlabMem :=
  { base := nvKWorkPtr
  , depth := 20
  , len := 532524
  , tree := BTree.setBytesAux 20 (BTree.zero 20) 532480 nvKProbBs }

/-- Exact `nvKSlab.Rel nvKMem` bridge connecting the depth-20 `BTree` slab to `nvKMem`. -/
public theorem nvKSlab_rel : nvKSlab.Rel nvKMem := by
  refine ⟨by decide, by decide, BTree.setBytesAux_wf (BTree.zero_wf 20) _ _, fun p => ?_⟩
  have hl_w : nvKWorkBs.length = 532480 := List.length_replicate
  have hl_p : nvKProbBs.length = 44 := rfl
  have hlen : nvKSlabBytes.length = 532524 := by
    rw [nvKSlabBytes, List.length_append, hl_w, hl_p]
  dsimp only [nvKMem]
  rw [get?_At nvKSlabBytes nvKWorkPtr p (by rw [hlen]; decide)]
  dsimp only [nvKSlab]
  suffices h : ∀ idx : Nat,
      nvKSlabBytes[idx]? =
        if idx < 532524 then
          some (BTree.get 20 (BTree.setBytesAux 20 (BTree.zero 20) 532480 nvKProbBs) idx)
        else none from h _
  intro idx
  by_cases hlt : idx < 532524
  · simp only [hlt, ↓reduceIte]
    rw [nvKSlabBytes]
    by_cases hw : idx < 532480
    · rw [List.getElem?_append_left (by omega), nvKWorkBs, List.getElem?_replicate]
      simp only [hw, ↓reduceIte]
      rw [BTree.get_setBytesAux_out (BTree.zero_wf 20) (by rw [hl_p]; decide) (by omega)
        (Or.inl hw), BTree.get_zero]
    · rw [List.getElem?_append_right (by omega), hl_w, List.getElem?_eq_getElem (by omega)]
      have hB := BTree.get_setBytesAux_in (BTree.zero_wf 20) (off := 532480) (k := idx - 532480)
        (bs := nvKProbBs) (by rw [hl_p]; decide) (by omega)
      rw [show 532480 + (idx - 532480) = idx by omega] at hB
      rw [hB]
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (by omega)

private def runSlabKitten : Option (Tup Val [i64] × SlabMem) :=
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvKProbPtr, nvKProbLen, nvKHintsPtr, nvKHintsLen, nvKWorkPtr, nvKWorkCap, ())
  runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
    cecKittenOnlyTbl 2500 "cec_check_bytes" args nvKSlab

private def checkKittenRun : Bool :=
  match runSlabKitten with
  | some ((r, ()), s') =>
    r == cecAccept64 &&
    s'.loadBytes (nvKWorkPtr + 224#64) 4 == some [1, 0, 0, 0] &&
    s'.loadBytes (nvKWorkPtr + 232#64) 4 == some [1, 0, 0, 0] &&
    s'.loadBytes 415232#64 8 == some [4, 0, 0, 0, 6, 0, 0, 0] &&
    s'.loadBytes 415256#64 4 == some [1, 0, 0, 0] &&
    s'.loadBytes 415276#64 4 == some [8, 0, 0, 0] &&
    s'.loadBytes 415304#64 4 == some [20, 0, 0, 0]
  | none => false

private theorem checkKittenRun_eq : checkKittenRun = true := by
  t_kernel_rfl

/-- Tier-0 strash alone does NOT solve `nvKProbBs`: removing `kitten_solve` from
`cecKittenOnlyTbl` causes `runCall` to fail (`= none`). -/
public theorem cec_check_bytes_kitten_tier0_miss :
    runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      (cecKittenOnlyTbl.filter (fun fn => fn.name != "kitten_solve"))
      2500 "cec_check_bytes"
      (nvKProbPtr, nvKProbLen, nvKHintsPtr, nvKHintsLen, nvKWorkPtr, nvKWorkCap, ())
      nvKSlab = none := by
  t_kernel_rfl

private theorem cecKittenOnlyFns_in_linked :
    ∀ fn ∈ cecKittenOnlyFns, fn ∈ cecLinkedMod.fns := by
  intro fn hfn
  dsimp only [cecKittenOnlyFns] at hfn
  rcases List.mem_append.mp hfn with h1 | hK
  · rcases List.mem_append.mp h1 with hC | hB
    · exact List.mem_append_right _ (List.mem_filter.mp hC).1
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mp hB).1)
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mp hK).1)

private theorem cecKittenOnlyTbl_in_linked :
    ∀ e ∈ cecKittenOnlyTbl, e.toFn ∈ cecLinkedMod.fns :=
  reifyFns_in cecLinked_uninl_moduleOk cecKittenOnlyFns_in_linked

private theorem cecCheckBytesFn_mem_linked :
    cecCheckBytesFn ∈ cecLinkedMod.fns :=
  List.mem_append_right _ (Full.cecCheckBytesFn_mem _)

/-- Non-trivial Tier-1 Kitten `Func.wp` non-vacuity witness: any postcondition `Q` valid for
`cec_check_bytes` in closed `cecLinkedMod` on `nvKMem` MUST hold at `(20#64, m')` with
`nvKittenEvidence m'` (kernel-reduced without `kissat_solve_bytes` or `cec_cone_refute_kissat`,
`<= std3`). -/
public theorem cec_check_bytes_kitten_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecLinkedMod cecLinkedEnv)
        Src.Driver.cec_check_bytes_body
        (nvKProbPtr, nvKProbLen, nvKHintsPtr, nvKHintsLen, nvWorkPtr, nvKWorkCap, ()) nvKMem
        Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (cecAccept64, ()) m' ∧ nvKittenEvidence m' := by
  intro Q hwp
  have hchk := checkKittenRun_eq
  dsimp only [checkKittenRun, runSlabKitten] at hchk
  cases hs : runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      cecKittenOnlyTbl 2500 "cec_check_bytes"
      (nvKProbPtr, nvKProbLen, nvKHintsPtr, nvKHintsLen, nvKWorkPtr, nvKWorkCap, ()) nvKSlab with
  | none => rw [hs] at hchk; cases hchk
  | some p =>
    rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
    rw [hs] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hr, hkok⟩, hout⟩, hnvc⟩, hinc⟩, htik⟩, hsts⟩
    subst hr
    have hwp' : Func.wp (Env.ofModule cecLinkedMod cecLinkedEnv)
        cecCheckBytesFn.body
        (nvKProbPtr, nvKProbLen, nvKHintsPtr, nvKHintsLen, nvWorkPtr, nvKWorkCap, ())
        nvKMem Q (fun _ _ _ _ => False) := hwp
    have hnd : (cecLinkedMod.fns.map Fn.name).Nodup := cecLinked_uninl_moduleOk.nodup
    obtain ⟨m', hs', hQ⟩ := wp_pin_of_runCall cecLinked_uninl_moduleOk hnd
      cecKittenOnlyTbl_in_linked cecCheckBytesFn_mem_linked nvKSlab_rel hs hwp'
    exact ⟨m', hQ, nvKittenEvidence_of_slab hs' hkok hout hnvc hinc htik hsts⟩

end LeanQbe.T.Examples.Cec.Proofs.FullNvKitten
