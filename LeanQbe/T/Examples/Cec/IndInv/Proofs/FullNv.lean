/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.IndInv.Link
public import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# AIGER 1.9 Inductive-Invariant Checker Non-Vacuity Witnesses (`IndInv/Proofs/FullNv.lean`)

Static (`NV-0`) and kernel-reduced `Func.wp` (`NV-1`, via `NvKit.InterpPin.runCall` over closed
`547`-fn `aigIndInvLinkedMod`) non-vacuity witnesses for `aiger_indinv_check_bytes` (`<= std3`):

Fixture: a `1`-input, `1`-latch sequential AIGER 1.9 circuit (`aig 2 1 1 0 0 1\n4\n4\n`), reset
`s0 = 0`, transition `s0' = s0`, bad literal `s0` (lit `4`).
1. **Accept (`20#64`):** valid inductive invariant `Inv = [¬s0]` (`clauses = [[1]]`) is verified
   end-to-end inside the Lean kernel (`t_kernel_rfl`), composing with `aiger_indinv_linked_sound`
   to yield unbounded safety `indInvNvG.Safe 0` (`∀ k : Nat, ¬ indInvNvG.BadReachableAt 0 k`).
2. **Reject bad-initiation (`0#64`):** candidate `Inv = [s0]` (`clauses = [[0]]`) fails reset
   initiation and is rejected (`0#64`).
3. **Reject bad-property (`0#64`):** candidate with out-of-range property index `prop = 1`
   (when `B = 1`) is rejected (`0#64`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.IndInv.Proofs.FullNv

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.IndInv
open LeanQbe.T.Examples.Cec.IndInv.Src.IndInv
open LeanQbe.T.Examples.Cec.IndInv.Src.Module
open LeanQbe.T.Examples.Cec.IndInv.Spec
open LeanQbe.T.Examples.Cec.IndInv.Proofs.Full
open LeanQbe.T.Examples.Cec.IndInv.Link

/-! ## 1. Concrete AIGER 1.9 + `INV1` Fixtures (`NV-0`) -/

/-- `1`-input, `1`-latch hold circuit `"aig 2 1 1 0 0 1\n4\n4\n"` (`s0 = 0`, `s0' = s0`,
`bad = s0`). -/
@[expose] public def indInvNvAigBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x32, 0x20, 0x31, 0x20, 0x31, 0x20, 0x30, 0x20, 0x30, 0x20, 0x31
  , 0x0a, 0x34, 0x0a, 0x34, 0x0a ]

/-- Parsed `Aiger19` circuit for `indInvNvAigBs`. -/
@[expose] public def indInvNvG : Aiger19 :=
  { base := { I := 1, L := 1, O := 0, A := 0, latchNext := #[4],
              latchReset := #[.zero], outs := #[], ands := #[] }
  , bad := #[4], cons := #[], justice := #[], fair := #[], nFields := 6 }

/-- Valid inductive invariant `Inv = [¬s0]` (`prop = 0`, `clauses = [[1]]`). -/
@[expose] public def indInvNvOk : IndInv :=
  { prop := 0, clauses := [[1]] }

/-- Wire bytes (`INV1`) for `indInvNvOk`. -/
@[expose] public def indInvNvOkBs : List UInt8 :=
  encodeIndInv indInvNvOk

/-- Bad-initiation candidate `Inv = [s0]` (`prop = 0`, `clauses = [[0]]`). -/
@[expose] public def indInvNvBadInitBs : List UInt8 :=
  encodeIndInv { prop := 0, clauses := [[0]] }

/-- Out-of-range property candidate (`prop = 1`, when `B = 1`). -/
@[expose] public def indInvNvBadPropBs : List UInt8 :=
  encodeIndInv { prop := 1, clauses := [[1]] }

/-- `NV-0`: fixture AIGER 1.9 and `INV1` parse cleanly. -/
public theorem aig_indinv_nv_parse :
    parseAiger19 indInvNvAigBs = some indInvNvG ∧
    parseIndInv indInvNvOkBs indInvNvG.base.L = some indInvNvOk := by
  constructor <;> t_kernel_rfl

/-- `NV-0`: `indInvProb` builds the `2`-PI, `4`-gate, `2`-output `CEC2` miter. -/
public theorem aig_indinv_nv_prob_ok :
    (indInvProb indInvNvG indInvNvOk).map (fun p => (p.orig.A, p.orig.nodes.size, p.outs.length)) =
      some (2, 4, 2) := by
  t_kernel_rfl

/-! ## 2. Base-0 `4096`-Byte Depth-12 `SlabMem` & `Mem 64` Case Layout -/

/-- Concrete base-0 test case inside a contiguous `4096`-byte (`depth = 12`) slab:
`aigBs` at `0`, `invBs` at `aigBs.length`, zero workspace `workBs` filling the rest of `4096`. -/
public structure IndInvNvCase where
  aigBs : List UInt8
  invBs : List UInt8
  hPre : aigBs.length + invBs.length ≤ 4096

@[expose] public def IndInvNvCase.preBs (c : IndInvNvCase) : List UInt8 :=
  c.aigBs ++ c.invBs

@[expose] public def IndInvNvCase.workCapNat (c : IndInvNvCase) : Nat :=
  4096 - c.preBs.length

@[expose] public def IndInvNvCase.workBs (c : IndInvNvCase) : List UInt8 :=
  List.replicate c.workCapNat (0 : UInt8)

@[expose] public def IndInvNvCase.slabBytes (c : IndInvNvCase) : List UInt8 :=
  c.preBs ++ c.workBs

@[expose] public def IndInvNvCase.mem (c : IndInvNvCase) : Mem 64 :=
  c.slabBytes.At 0#64

@[expose] public def IndInvNvCase.slab (c : IndInvNvCase) : SlabMem where
  base := 0#64
  depth := 12
  len := 4096
  tree := BTree.setBytesAux 12 (BTree.zero 12) 0 c.preBs

@[expose] public def IndInvNvCase.args (c : IndInvNvCase) :
    Tup Val [i64, i64, i64, i64, i64, i64] :=
  (0#64, BitVec.ofNat 64 c.aigBs.length,
   BitVec.ofNat 64 c.aigBs.length, BitVec.ofNat 64 c.invBs.length,
   BitVec.ofNat 64 c.preBs.length, BitVec.ofNat 64 c.workCapNat, ())

private theorem IndInvNvCase.preBs_len (c : IndInvNvCase) :
    c.preBs.length = c.aigBs.length + c.invBs.length := List.length_append

public theorem IndInvNvCase.slabBytes_len (c : IndInvNvCase) : c.slabBytes.length = 4096 := by
  have hp := c.hPre
  simp only [IndInvNvCase.slabBytes, IndInvNvCase.workBs, IndInvNvCase.workCapNat,
    IndInvNvCase.preBs_len, List.length_append, List.length_replicate]
  omega

public theorem IndInvNvCase.slab_rel (c : IndInvNvCase) : c.slab.Rel c.mem := by
  refine ⟨by dsimp [IndInvNvCase.slab]; decide, by dsimp [IndInvNvCase.slab]; decide,
    by dsimp only [IndInvNvCase.slab]; exact BTree.setBytesAux_wf (BTree.zero_wf 12) _ _,
    fun p => ?_⟩
  have hlen := c.slabBytes_len
  have hPreLe : c.preBs.length ≤ 4096 := by rw [c.preBs_len]; exact c.hPre
  dsimp only [IndInvNvCase.mem]
  rw [get?_At c.slabBytes 0#64 p (by rw [hlen]; decide)]
  dsimp only [IndInvNvCase.slab]
  suffices h : ∀ idx : Nat,
      c.slabBytes[idx]? =
        if idx < 4096 then
          some (BTree.get 12 (BTree.setBytesAux 12 (BTree.zero 12) 0 c.preBs) idx)
        else none from h _
  intro idx
  by_cases hlt : idx < 4096
  · simp only [hlt, ↓reduceIte]
    rw [IndInvNvCase.slabBytes]
    by_cases hw : idx < c.preBs.length
    · rw [List.getElem?_append_left hw, List.getElem?_eq_getElem hw]
      have hB := BTree.get_setBytesAux_in (BTree.zero_wf 12) (off := 0) (k := idx)
        (bs := c.preBs) (by omega) hw
      rw [Nat.zero_add] at hB; rw [hB]
    · rw [List.getElem?_append_right (by omega)]
      have hW : idx - c.preBs.length < c.workCapNat := by
        unfold IndInvNvCase.workCapNat; omega
      change (List.replicate c.workCapNat (0 : UInt8))[idx - c.preBs.length]? = _
      rw [List.getElem?_replicate]
      simp only [hW, ↓reduceIte]
      rw [BTree.get_setBytesAux_out (BTree.zero_wf 12) (by omega) (by omega)
        (Or.inr (by omega)), BTree.get_zero]
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (by omega)

private theorem IndInvNvCase.mem_sep (c : IndInvNvCase) :
    (bytesMem 0#64 c.aigBs ⋆ bytesMem (BitVec.ofNat 64 c.aigBs.length) c.invBs ⋆
      bytesMem (BitVec.ofNat 64 c.preBs.length) c.workBs ⋆ emp) c.mem := by
  have hall : bytesMem 0#64 c.slabBytes c.mem := by
    rw [bytesMem_eq_At _ _ (by rw [c.slabBytes_len]; decide)]; rfl
  rw [IndInvNvCase.slabBytes, bytesMem_append, IndInvNvCase.preBs, bytesMem_append] at hall
  have h1 : (0#64 : BitVec 64) + BitVec.ofNat 64 c.aigBs.length =
      BitVec.ofNat 64 c.aigBs.length := BitVec.zero_add _
  have h2 : (0#64 : BitVec 64) + BitVec.ofNat 64 (c.aigBs ++ c.invBs).length =
      BitVec.ofNat 64 c.preBs.length := by rw [BitVec.zero_add]; rfl
  rw [h1, h2] at hall
  simpa [sep_emp] using hall

/-! ## 3. Concrete Kernel-Reduced `NV-1` Table & Shared `Func.wp` Pin -/

/-- `67`-fn reachable slice (`bv_hash_pair` + `cecCoreModule` + `aigIndInvModule`) inside closed
`547`-fn `aigIndInvLinkedMod`. -/
@[expose] public def nvIndInvFns : List Fn :=
  LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreFns.filter (fun fn => fn.name == "bv_hash_pair") ++
    cecCoreModule.fns ++ aigIndInvModule.fns

/-- Reified `TFlatFn` table for `NvKit.InterpPin.runCall`. -/
@[expose] public def nvIndInvTbl : List TFlatFn :=
  reifyFns nvIndInvFns

private theorem nvIndInvFns_in_linked :
    ∀ fn ∈ nvIndInvFns, fn ∈ aigIndInvLinkedMod.fns := by
  intro fn hfn
  rcases List.mem_append.mp hfn with h1 | hIi
  · rcases List.mem_append.mp h1 with hBb | hCore
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_filter.mp hBb).1))
    · exact List.mem_append_left _ (List.mem_append_right _ hCore)
  · exact List.mem_append_right _ hIi

public theorem nvIndInvTbl_in_linked :
    ∀ e ∈ nvIndInvTbl, e.toFn ∈ aigIndInvLinkedMod.fns :=
  reifyFns_in aigIndInvLinked_moduleOk nvIndInvFns_in_linked

private theorem aigIndInvLinkedMod_fns_nodup :
    (aigIndInvLinkedMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp aigIndInvLinked_moduleOk.nodup).1

private theorem wp_pin_indinv_case (c : IndInvNvCase) {fuel : Nat} {res : BitVec 64}
    {s' : SlabMem}
    (hrun : runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) nvIndInvTbl fuel
      "aiger_indinv_check_bytes" c.args c.slab = some ((res, ()), s'))
    (Q : Post [i64])
    (hwp : Func.wp (Env.ofModule aigIndInvLinkedMod aigIndInvLinkedEnv)
      aiger_indinv_check_bytes_body c.args c.mem Q (fun _ _ _ _ => False)) :
    ∃ m' : Mem 64, s'.Rel m' ∧ Q (res, ()) m' :=
  wp_pin_of_runCall aigIndInvLinked_moduleOk aigIndInvLinkedMod_fns_nodup
    nvIndInvTbl_in_linked aigIndInvLinkedMod_fn_mem c.slab_rel hrun hwp

/-- Accept case: valid inductive invariant `Inv = [¬s0]`. -/
@[expose] public def indInvNvAcceptCase : IndInvNvCase where
  aigBs := indInvNvAigBs
  invBs := indInvNvOkBs
  hPre := by decide

/-- Reject case 1: candidate `Inv = [s0]` fails reset initiation. -/
@[expose] public def indInvNvBadInitCase : IndInvNvCase where
  aigBs := indInvNvAigBs
  invBs := indInvNvBadInitBs
  hPre := by decide

/-- Reject case 2: out-of-range property index (`prop = 1`, `B = 1`). -/
@[expose] public def indInvNvBadPropCase : IndInvNvCase where
  aigBs := indInvNvAigBs
  invBs := indInvNvBadPropBs
  hPre := by decide

public theorem indInvNvAcceptCase_run :
    (runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) nvIndInvTbl 200000
      "aiger_indinv_check_bytes" indInvNvAcceptCase.args indInvNvAcceptCase.slab).map Prod.fst =
      some (20#64, ()) := by
  t_kernel_rfl

public theorem indInvNvBadInitCase_run :
    (runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) nvIndInvTbl 200000
      "aiger_indinv_check_bytes" indInvNvBadInitCase.args indInvNvBadInitCase.slab).map Prod.fst =
      some (0#64, ()) := by
  t_kernel_rfl

public theorem indInvNvBadPropCase_run :
    (runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) nvIndInvTbl 200000
      "aiger_indinv_check_bytes" indInvNvBadPropCase.args indInvNvBadPropCase.slab).map Prod.fst =
      some (0#64, ()) := by
  t_kernel_rfl

/-- Kernel-verified accept `NV-1` witness (`ret = 20#64`): any postcondition `Q` valid for
`aiger_indinv_check_bytes` in closed `547`-fn `aigIndInvLinkedMod` on `indInvNvAcceptCase.mem`
holds at `(20#64, m')`. -/
public theorem aig_indinv_nv_accept :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule aigIndInvLinkedMod aigIndInvLinkedEnv)
        aiger_indinv_check_bytes_body indInvNvAcceptCase.args indInvNvAcceptCase.mem
        Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (20#64, ()) m' := by
  intro Q hwp
  obtain ⟨s', hrun⟩ := runCall_of_map_fst indInvNvAcceptCase_run
  obtain ⟨m', _, hQ⟩ := wp_pin_indinv_case indInvNvAcceptCase hrun Q hwp
  exact ⟨m', hQ⟩

/-- Kernel-verified reject `NV-1` witness (`ret = 0#64`) for bad-initiation candidate. -/
public theorem aig_indinv_nv_reject_init :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule aigIndInvLinkedMod aigIndInvLinkedEnv)
        aiger_indinv_check_bytes_body indInvNvBadInitCase.args indInvNvBadInitCase.mem
        Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (0#64, ()) m' := by
  intro Q hwp
  obtain ⟨s', hrun⟩ := runCall_of_map_fst indInvNvBadInitCase_run
  obtain ⟨m', _, hQ⟩ := wp_pin_indinv_case indInvNvBadInitCase hrun Q hwp
  exact ⟨m', hQ⟩

/-! ## 4. Soundness Instantiation & End-to-End Unbounded Safety Theorem -/

/-- Shared soundness instantiation of `aiger_indinv_linked_sound` on concrete `IndInvNvCase`. -/
public theorem aig_indinv_nv_case_sound (c : IndInvNvCase) :
    Func.wp (Env.ofModule aigIndInvLinkedMod aigIndInvLinkedEnv)
      aiger_indinv_check_bytes_body c.args c.mem
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = (BitVec.ofNat 64 c.workCapNat).toNat ∧
          (res = indInvAccept64 ∨ res = indInvReject64) ∧
          (bytesMem 0#64 c.aigBs ⋆ bytesMem (BitVec.ofNat 64 c.aigBs.length) c.invBs ⋆
            bytesMem (BitVec.ofNat 64 c.preBs.length) workBs' ⋆ emp) m' ∧
          (res = indInvAccept64 →
            ∃ (g : Aiger19) (ci : IndInv),
              parseAiger19 c.aigBs = some g ∧
              parseIndInv c.invBs g.base.L = some ci ∧
              ci.prop < g.badLits.size ∧
              IndInvInit g ci ∧ IndInvConsec g ci ∧ IndInvSafety g ci ∧
              g.Safe ci.prop))
      (fun _ _ _ _ => False) := by
  have hp := c.hPre
  exact aiger_indinv_linked_sound 0#64 (BitVec.ofNat 64 c.aigBs.length)
    (BitVec.ofNat 64 c.aigBs.length) (BitVec.ofNat 64 c.invBs.length)
    (BitVec.ofNat 64 c.preBs.length) (BitVec.ofNat 64 c.workCapNat)
    c.aigBs c.invBs c.workBs emp c.mem
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    (by simp only [IndInvNvCase.workBs, List.length_replicate, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by unfold IndInvNvCase.workCapNat; omega)])
    c.mem_sep

/-- End-to-end kernel-verified unbounded safety: the `20#64` verdict yields `indInvNvG.Safe 0`
(`∀ k : Nat, ¬ indInvNvG.BadReachableAt 0 k`). -/
public theorem aig_indinv_nv_safe_spec : indInvNvG.Safe 0 := by
  obtain ⟨m', hQ⟩ := aig_indinv_nv_accept _ (aig_indinv_nv_case_sound indInvNvAcceptCase)
  obtain ⟨_, _, _, _, hAcc⟩ := hQ
  obtain ⟨g, ci, hP, hCi, _, _, _, _, hSafe⟩ := hAcc rfl
  have hg : g = indInvNvG := Option.some.inj (hP.symm.trans aig_indinv_nv_parse.1)
  subst hg
  have hci : ci = indInvNvOk := Option.some.inj (hCi.symm.trans aig_indinv_nv_parse.2)
  subst hci
  exact hSafe

end LeanQbe.T.Examples.Cec.IndInv.Proofs.FullNv
