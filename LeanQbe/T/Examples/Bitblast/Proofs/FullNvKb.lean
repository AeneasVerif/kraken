/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.BenchmarkCertKit
public import LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Build.Inl.Full
public import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Non-Trivial Kissat-Invoking `kbCert` Non-Vacuity Witness (`Bitblast.Proofs.FullNvKb`)

Establishes kernel-verified (`t_kernel_rfl`, `<= std3`) non-vacuity for `bv_solve_bytes` on the
width-1 absorption identity `bv1Absorp` (`¬((x &&& y) ||| x = x)`, `42` `BVP1` words = `168` B,
`8,192` B workspace, `fuel = 1024`):
- `nvAbsorpBytes_parse`: `BVProg.parse nvAbsorpBytes = some nvAbsorpExpr` (`rfl`).
- `nvAbsorp_not_trivialUnsat`: proves `¬ bvSolveTrivialUnsatCond ...` (the trivial constant-node
  short-circuit is NOT taken).
- `bv_solve_bytes_absorp_requires_kissat`: removing `kissat_solve_bytes` from `kbFlatTbl` causes
  `NvKit.InterpPin.runCall` to fail (`= none`), proving the `root_lit == 0` AIG short-circuit is
  NOT taken and Kissat is genuinely invoked (`p cnf 8 11`).
- `bv_solve_bytes_absorp_nv`: `Func.wp` pin on `kbPlanLinkedMod pkg` (`KLinked.kbMod`) via
  `NvKit.wp_pin_of_runCall`.
- `bv_solve_bytes_nv_absorp_run_of_plan_cert`: arch-free `BenchAbi` lift to `cert.host`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb

open Std Std.Sat Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.NvKit LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas
open LeanQbe.T.Examples.Bitblast.FidelityPlanBridge

/-! ## 1. `bv1Absorp` `BVP1` Payload (`¬((x &&& y) ||| x = x)`, `w = 1`) -/

/-- Literal `BVP1` words (`42` words = `168` B) encoding `¬((x &&& y) ||| x = x)` at width `1`. -/
@[expose] public def nvAbsorpWords : List Nat :=
  [ 827348546, 1, 2, 6, 0, 5, 0, 0
  , 0, 1, 1, 1
  , 0, 1, 0, 0, 0
  , 0, 1, 1, 0, 0
  , 3, 1, 0, 1, 0
  , 4, 1, 2, 0, 0
  , 22, 1, 3, 0, 0
  , 26, 1, 4, 0, 0 ]

/-- Little-endian byte stream for `nvAbsorpWords` (`168` bytes). -/
@[expose] public def nvAbsorpBytes : List UInt8 :=
  BVProg.wordsToBytesLE nvAbsorpWords

/-- Parsed `BVLogicalExpr` for `bv1Absorp`: `¬((x &&& y) ||| x = x)` (`w = 1`). -/
@[expose] public def nvAbsorpExpr : BVLogicalExpr :=
  .not (.literal (@BVPred.bin 1 (.bin (.bin (.var 0) .and (.var 1)) .or (.var 0)) .eq (.var 0)))

/-- Kernel `rfl` witness that `nvAbsorpBytes` parses to `nvAbsorpExpr`. -/
public theorem nvAbsorpBytes_parse : BVProg.parse nvAbsorpBytes = some nvAbsorpExpr := by
  rfl

/-- Direct semantic check that `nvAbsorpExpr.Unsat` holds. -/
public theorem nvAbsorpExpr_unsat : nvAbsorpExpr.Unsat := by
  intro assign
  simp only [nvAbsorpExpr, BVLogicalExpr.eval, BVPred.eval, BVExpr.eval,
    BVBinPred.eval, BVBinOp.eval]
  generalize (if h : (assign.get 0).w = 1 then h ▸ (assign.get 0).bv
    else BitVec.truncate 1 (assign.get 0).bv) = x
  generalize (if h : (assign.get 1).w = 1 then h ▸ (assign.get 1).bv
    else BitVec.truncate 1 (assign.get 1).bv) = y
  revert x y
  decide

@[expose] public def nvAbsorpProgPtr : BitVec 64 := 0x1000#64
@[expose] public def nvAbsorpProgLen : BitVec 64 := 168#64
@[expose] public def nvAbsorpWorkPtr : BitVec 64 := 0x10A8#64
@[expose] public def nvAbsorpWorkCap : BitVec 64 := 8192#64
@[expose] public def nvAbsorpFuel : BitVec 64 := 1024#64

/-- `nvAbsorpBytes` is NOT a constant-node trivial UNSAT instance (`bvSolveTrivialUnsatCond` is
false for every pointer/workspace/fuel configuration). -/
public theorem nvAbsorp_not_trivialUnsat (progPtr workPtr workCap fuel : BitVec 64) :
    ¬ bvSolveTrivialUnsatCond progPtr nvAbsorpBytes workPtr workCap fuel := by
  intro h
  have h0 := h.2.2.2.2.2.2.2.2.1 0 (by decide)
  revert h0
  decide

/-! ## 2. `8,360`-Byte `Mem 64` & Depth-`14` `SlabMem` Precondition -/

@[expose] public def nvAbsorpWorkBs : List UInt8 :=
  List.replicate 8192 (0 : UInt8)

@[expose] public def nvAbsorpSlabBytes : List UInt8 :=
  nvAbsorpBytes ++ nvAbsorpWorkBs

/-- Concrete `8,360`-byte `Mem 64` slab (`168` B `nvAbsorpBytes` at `0x1000` + `8,192` B work at
`0x10A8`). -/
@[expose] public def nvAbsorpMem : Mem 64 :=
  nvAbsorpSlabBytes.At nvAbsorpProgPtr

private theorem wordsToBytesLE_length (ws : List Nat) :
    (BVProg.wordsToBytesLE ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ ws ih => simp only [BVProg.wordsToBytesLE, List.length_cons, ih]; omega

public theorem nvAbsorpBytes_length : nvAbsorpBytes.length = nvAbsorpProgLen.toNat := by
  rw [nvAbsorpBytes, wordsToBytesLE_length]
  decide

public theorem nvAbsorpWorkBs_length : nvAbsorpWorkBs.length = nvAbsorpWorkCap.toNat := by
  rw [nvAbsorpWorkBs, List.length_replicate]; rfl

public theorem nvAbsorpSlabBytes_length : nvAbsorpSlabBytes.length = 8360 := by
  rw [nvAbsorpSlabBytes, List.length_append, nvAbsorpBytes_length, nvAbsorpWorkBs,
    List.length_replicate]
  rfl

/-- `nvAbsorpMem` satisfies the two-buffer separation-logic footprint of `bvSolveBytesSpec`. -/
public theorem nvAbsorpMem_sep :
    (bytes nvAbsorpProgPtr nvAbsorpBytes ⋆ region nvAbsorpWorkPtr nvAbsorpWorkCap.toNat ⋆
      (ExtHashMap.emp : Mem 64 → Prop)) nvAbsorpMem := by
  have hl_p : nvAbsorpBytes.length = 168 := nvAbsorpBytes_length.trans (by decide)
  have hl_w : nvAbsorpWorkBs.length = 8192 := List.length_replicate
  have hlen : nvAbsorpBytes.length + nvAbsorpWorkBs.length ≤ 2 ^ 64 := by
    rw [hl_p, hl_w]; decide
  have hsep := Mem.At_append_sep nvAbsorpBytes nvAbsorpWorkBs nvAbsorpProgPtr hlen
  have hself : Eq (nvAbsorpSlabBytes.At nvAbsorpProgPtr) nvAbsorpMem := rfl
  have hadr : nvAbsorpProgPtr + BitVec.ofNat 64 nvAbsorpBytes.length = nvAbsorpWorkPtr := by
    rw [hl_p]; rfl
  rw [show nvAbsorpSlabBytes = nvAbsorpBytes ++ nvAbsorpWorkBs from rfl, hsep, hadr] at hself
  have h1 : (bytes nvAbsorpProgPtr nvAbsorpBytes ⋆
      region nvAbsorpWorkPtr nvAbsorpWorkCap.toNat) nvAbsorpMem := by
    rw [sep_comm] at hself ⊢
    exact sep_mono (P := Eq (nvAbsorpWorkBs.At nvAbsorpWorkPtr))
      (fun _ h => ⟨nvAbsorpWorkBs, by rw [hl_w]; rfl, h.symm⟩) hself
  rw [Std.ExtHashMap.sep_emp]
  exact h1

/-- Depth-`14` `SlabMem` (`16 KiB` address window) representing `nvAbsorpMem`. -/
@[expose] public def nvAbsorpSlab : SlabMem :=
  { base := nvAbsorpProgPtr
  , depth := 14
  , len := 8360
  , tree := BTree.setBytesAux 14 (BTree.zero 14) 0 nvAbsorpBytes }

/-- Exact `nvAbsorpSlab.Rel nvAbsorpMem` bridge connecting the depth-`14` `BTree` slab to
`nvAbsorpMem`. -/
public theorem nvAbsorpSlab_rel : nvAbsorpSlab.Rel nvAbsorpMem := by
  dsimp only [nvAbsorpSlab, SlabMem.Rel]
  refine ⟨by decide, by decide, ?_, fun p => ?_⟩
  · exact BTree.setBytesAux_wf (BTree.zero_wf 14) 0 nvAbsorpBytes
  have hl_p : nvAbsorpBytes.length = 168 := nvAbsorpBytes_length.trans (by decide)
  have hl_w : nvAbsorpWorkBs.length = 8192 := List.length_replicate
  have hlen : nvAbsorpSlabBytes.length = 8360 := nvAbsorpSlabBytes_length
  dsimp only [nvAbsorpMem]
  rw [get?_At nvAbsorpSlabBytes nvAbsorpProgPtr p (by rw [hlen]; decide)]
  suffices h : ∀ idx : Nat,
      nvAbsorpSlabBytes[idx]? =
        if idx < 8360 then
          some (BTree.get 14 (BTree.setBytesAux 14 (BTree.zero 14) 0 nvAbsorpBytes) idx)
        else none from h _
  intro idx
  by_cases hlt : idx < 8360
  · simp only [hlt, ↓reduceIte]
    rw [nvAbsorpSlabBytes]
    by_cases hp : idx < 168
    · rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
      have hB := BTree.get_setBytesAux_in (BTree.zero_wf 14) (off := 0) (k := idx)
        (bs := nvAbsorpBytes) (by rw [hl_p]; decide) (by omega)
      rw [Nat.zero_add] at hB
      rw [hB]
    · rw [List.getElem?_append_right (by omega), hl_p, nvAbsorpWorkBs, List.getElem?_replicate]
      simp only [show idx - 168 < 8192 by omega, ↓reduceIte]
      rw [BTree.get_setBytesAux_out (BTree.zero_wf 14) (by rw [hl_p]; decide) (by omega)
        (Or.inr (by rw [hl_p]; omega)), BTree.get_zero]
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (by omega)

/-! ## 3. Closed `kbPlanLinkedMod` (`KLinked.kbMod`) & Kernel `t_kernel_rfl` Witness -/

/-- Arch-free closed linked module matching `KLinked.kbMod` when instantiated at
`kissatUnsatPkg`. -/
@[expose] public def kbPlanLinkedMod (pkg : KissatUnsatPkg) : Module :=
  bitblastPlanLinkedModOfPkg pkg fullPlan

/-- Canonical linked environment for `kbPlanLinkedMod pkg`. -/
@[expose] public def kbPlanLinkedEnv (pkg : KissatUnsatPkg) : Env :=
  bitblastLinkedEnvOfPkg pkg

private theorem hDisjBool :
    (kissatModule.fns.map Fn.name).all
      (fun s => !(bitblastModule.fns.map Fn.name).contains s) = true := by
  t_kernel_rfl

private theorem hDisjKissat :
    ∀ s ∈ kissatModule.fns.map Fn.name, s ∉ bitblastModule.fns.map Fn.name := by
  intro s hs hbb
  have h1 := List.all_eq_true.mp hDisjBool s hs
  rw [List.contains_iff_mem.mpr hbb] at h1
  cases h1

public theorem kbPlanLinked_moduleOk (pkg : KissatUnsatPkg)
    (hEntry : pkg.entryFn = "kissat_solve_bytes") (hmod : pkg.mod = kissatModule) :
    ModuleOk (kbPlanLinkedEnv pkg) (kbPlanLinkedMod pkg) := by
  have hExt : pkg.mod.externs = [] := by rw [hmod]; rfl
  have hEx : pkg.mod.exits = [] := by rw [hmod]; rfl
  have hDisj : ∀ s ∈ pkg.mod.fns.map Fn.name, s ∉ bitblastModule.fns.map Fn.name := by
    rw [hmod]; exact hDisjKissat
  exact bitblastPlanLinkedEnv_moduleOk pkg fullPlan hEntry hExt hEx hDisj

/-- Pre-reified flat table for `kbPlanLinkedMod` (`64` Bitblast fns + `421` pre-reified Kissat
segment fns from `InlSeg.allFlatFns allSegs`). -/
@[expose] public noncomputable def kbFlatTbl : List TFlatFn :=
  reifyFns bitblastModule.fns ++ InlSeg.allFlatFns allSegs

public theorem kbFlatTbl_in_mod (pkg : KissatUnsatPkg) (hmod : pkg.mod = kissatModule) :
    ∀ e ∈ kbFlatTbl, e.toFn ∈ (kbPlanLinkedMod pkg).fns := by
  intro e he
  rcases List.mem_append.mp he with hBB | hK
  · exact List.mem_append_right _
      (reifyFns_in bitblast_moduleOk (fun _ h => h) e hBB)
  · have hm : e.toFn ∈ InlSeg.allFns allSegs := by
      rw [InlSeg.allFns_flat_eq]
      exact List.mem_map_of_mem hK
    rw [← inlFns, ← inlFns_eq] at hm
    dsimp only [kbPlanLinkedMod, bitblastPlanLinkedModOfPkg]
    rw [hmod]
    exact List.mem_append_left _ hm

private noncomputable def runSlabAbsorp : Option (Tup Val [i64] × SlabMem) :=
  runCall (as := [i64, i64, i64, i64, i64]) (bs := [i64]) kbFlatTbl 3858 "bv_solve_bytes"
    (nvAbsorpProgPtr, nvAbsorpProgLen, nvAbsorpWorkPtr, nvAbsorpWorkCap, nvAbsorpFuel, ())
    nvAbsorpSlab

private def checkRes (x : Option (Tup Val [i64] × SlabMem)) : Bool :=
  match x with
  | some ((r, ()), _) => r == 20#64
  | none => false

private noncomputable def checkAbsorpRun : Bool :=
  checkRes runSlabAbsorp

private theorem checkAbsorpRun_eq : checkAbsorpRun = true := by
  t_kernel_rfl

private theorem checkRes_sound (x : Option (Tup Val [i64] × SlabMem))
    (h : checkRes x = true) :
    ∃ s', x = some ((20#64, ()), s') := by
  rcases x with _ | ⟨⟨r, ⟨⟩⟩, s'⟩
  · cases h
  · dsimp only [checkRes] at h
    simp only [beq_iff_eq] at h
    subst h
    exact ⟨s', rfl⟩

private theorem runSlabAbsorp_eq :
    ∃ s', runSlabAbsorp = some ((20#64, ()), s') :=
  checkRes_sound runSlabAbsorp checkAbsorpRun_eq

/-- `bv1Absorp` genuinely invokes `kissat_solve_bytes` (the `root_lit == 0` AIG short-circuit is
NOT taken): removing `kissat_solve_bytes` from `kbFlatTbl` causes `runCall` to fail (`= none`). -/
public theorem bv_solve_bytes_absorp_requires_kissat :
    runCall (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      (kbFlatTbl.filter (fun fn => fn.name != "kissat_solve_bytes"))
      3858 "bv_solve_bytes"
      (nvAbsorpProgPtr, nvAbsorpProgLen, nvAbsorpWorkPtr, nvAbsorpWorkCap, nvAbsorpFuel, ())
      nvAbsorpSlab = none := by
  t_kernel_rfl

/-- Non-trivial Kissat-invoking `Func.wp` non-vacuity witness on `kbPlanLinkedMod pkg`: every
postcondition `Q` valid for `bv_solve_bytes` in `Env.ofModule (kbPlanLinkedMod pkg) ...` on
`nvAbsorpMem` MUST hold at `(20#64, m')` (`<= std3`). -/
public theorem bv_solve_bytes_absorp_nv (pkg : KissatUnsatPkg)
    (hEntry : pkg.entryFn = "kissat_solve_bytes") (hmod : pkg.mod = kissatModule) :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule (kbPlanLinkedMod pkg) (kbPlanLinkedEnv pkg))
        Src.Driver.bv_solve_bytes_body
        (nvAbsorpProgPtr, nvAbsorpProgLen, nvAbsorpWorkPtr, nvAbsorpWorkCap, nvAbsorpFuel, ())
        nvAbsorpMem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (20#64, ()) m' := by
  intro Q hwp
  obtain ⟨s', hs⟩ := runSlabAbsorp_eq
  have hwp' : Func.wp (Env.ofModule (kbPlanLinkedMod pkg) (kbPlanLinkedEnv pkg))
      bvSolveBytesFn.body
      (nvAbsorpProgPtr, nvAbsorpProgLen, nvAbsorpWorkPtr, nvAbsorpWorkCap, nvAbsorpFuel, ())
      nvAbsorpMem Q (fun _ _ _ _ => False) := hwp
  have hmok := kbPlanLinked_moduleOk pkg hEntry hmod
  have hnd : ((kbPlanLinkedMod pkg).fns.map Fn.name).Nodup :=
    (List.nodup_append.mp hmok.nodup).1
  obtain ⟨m', _, hQ⟩ := wp_pin_of_runCall hmok hnd
    (kbFlatTbl_in_mod pkg hmod) (bvSolveBytesFn_mem_planLinked pkg fullPlan)
    nvAbsorpSlab_rel hs hwp'
  exact ⟨m', hQ⟩

/-! ## 4. Arch-Free `BenchAbi` Machine Lift (`bv_solve_bytes_nv_absorp_run_of_plan_cert`) -/

private noncomputable def nvAbsorpPlanEnv (pkg : KissatUnsatPkg) : Env :=
  fun f as bs xs m Q X =>
    kbPlanLinkedEnv pkg f as bs xs m Q X ∨ slabEnv kbFlatTbl f as bs xs m Q X

private theorem moduleOk_checkAcyclic {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    M.checkAcyclic = true := by
  simp only [Module.checkAcyclic, Bool.and_eq_true]
  refine ⟨listNodup_iff.mpr hM.nodup, checkFnsCallsOk_of_forall _ _ [] _ fun pre fn post hsp => ?_⟩
  simpa using (hM.fnsOk pre fn post hsp).2.1

private theorem moduleOk_wf {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ∀ f ∈ M.fns, f.Wf := fun f hf => by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
  exact (hM.fnsOk pre f post hsp).1

private theorem kbPlanLinked_wp (pkg : KissatUnsatPkg)
    (hEntry : pkg.entryFn = "kissat_solve_bytes") (hmod : pkg.mod = kissatModule) :
    ∀ f ∈ (kbPlanLinkedMod pkg).fns, ∀ xs m Q X,
      kbPlanLinkedEnv pkg f.name f.as f.rs xs m Q X →
      Func.wp (kbPlanLinkedEnv pkg) f.body xs m Q X :=
  fun f hf => by
    obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
    exact ((kbPlanLinked_moduleOk pkg hEntry hmod).fnsOk pre f post hsp).2.2

private theorem nvAbsorpPlanEnv_wp (pkg : KissatUnsatPkg)
    (hEntry : pkg.entryFn = "kissat_solve_bytes") (hmod : pkg.mod = kissatModule) :
    ∀ f ∈ (kbPlanLinkedMod pkg).fns, ∀ xs m Q X,
      nvAbsorpPlanEnv pkg f.name f.as f.rs xs m Q X →
      Func.wp (nvAbsorpPlanEnv pkg) f.body xs m Q X := by
  intro f hf xs m Q X h
  rcases h with hOrig | hSlab
  · exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hg => Or.inl hg)
      (kbPlanLinked_wp pkg hEntry hmod f hf xs m Q X hOrig)
  · have hmok := kbPlanLinked_moduleOk pkg hEntry hmod
    exact slabEnv_wp_of_mem (List.nodup_append.mp hmok.nodup).1 (kbFlatTbl_in_mod pkg hmod)
      (fun _ _ _ _ _ _ _ hs => Or.inr hs) f hf xs m Q X hSlab

private theorem nvAbsorpPlanEnv_noExit (pkg : KissatUnsatPkg) :
    ∀ args m Q X X',
      nvAbsorpPlanEnv pkg "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64] args m Q X →
      nvAbsorpPlanEnv pkg "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64] args m Q X' := by
  intro args m Q X X' h
  rcases h with h1 | h2
  · exact Or.inl (bitblastLinkedEnv_noExit pkg _ _ _ _ _ _ _ _ h1)
  · rcases h2 with ⟨tf, fuel, s, s', res, hl, hrel, hrun, hQ⟩
    exact Or.inr ⟨tf, fuel, s, s', res, hl, hrel, hrun, hQ⟩

private theorem nvAbsorpPlanEnv_witness (pkg : KissatUnsatPkg) :
    nvAbsorpPlanEnv pkg "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      (nvAbsorpProgPtr, nvAbsorpProgLen, nvAbsorpWorkPtr, nvAbsorpWorkCap, nvAbsorpFuel, ())
      nvAbsorpMem
      (fun rets _ =>
        rets = (20#64, ()) ∧
        ∀ prog : BVLogicalExpr, BVProg.parse nvAbsorpBytes = some prog → prog.Unsat)
      (fun _ _ _ _ => False) := by
  obtain ⟨s', hs⟩ := runSlabAbsorp_eq
  exact Or.inr (slabEnv_of_runCall_q nvAbsorpSlab_rel hs
    (fun rets _ =>
      rets = (20#64, ()) ∧
      ∀ prog : BVLogicalExpr, BVProg.parse nvAbsorpBytes = some prog → prog.Unsat)
    (fun _ _ => ⟨rfl, fun prog hp => by
      rw [nvAbsorpBytes_parse] at hp
      cases hp
      exact nvAbsorpExpr_unsat⟩)
    (fun _ _ _ _ => False))

/-- Closed `A.init` machine execution non-vacuity witness returning `20#64` for `nvAbsorpBytes`
(`bv1Absorp` `¬((x &&& y) ||| x = x)`, `w = 1`, `8,192` B workspace, invoking `kissat_solve_bytes`)
on `cert.host`. -/
public theorem bv_solve_bytes_nv_absorp_run_of_plan_cert (A : BenchAbi) [PostPairOk A.T]
    (pkg : KissatUnsatPkg) (hEntry : pkg.entryFn = "kissat_solve_bytes")
    (hmod : pkg.mod = kissatModule) {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl (kbPlanLinkedMod pkg) [] [] 0 maxB)
    (hleg : LegalSigAll A.lt (kbPlanLinkedMod pkg).fns)
    (hb : cert.bound "bv_solve_bytes" ≤ A.maxStack)
    (hlen : nvAbsorpSlabBytes.length ≤ A.maxMem) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = 20#64 ∧
        ∀ prog : BVLogicalExpr, BVProg.parse nvAbsorpBytes = some prog → prog.Unsat)
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64, i64, i64]) (cert.bound "bv_solve_bytes")
          nvAbsorpSlabBytes
          (nvAbsorpProgPtr, nvAbsorpProgLen, nvAbsorpWorkPtr, nvAbsorpWorkCap, nvAbsorpFuel, ()))
        (A.T.mach.labelAddr cert.host "bv_solve_bytes")) := by
  have hmok := kbPlanLinked_moduleOk pkg hEntry hmod
  have hfn :=
    (cert.fnSpec_noExit_of_legalSigAll cert.host (nvAbsorpPlanEnv pkg) 0
      cert.code_infix_host cert.labelsUnique
      (moduleOk_checkAcyclic hmok)
      (moduleOk_wf hmok)
      hleg (nvAbsorpPlanEnv_wp pkg hEntry hmod) (bvSolveBytesFn_mem_planLinked pkg fullPlan)
      (nvAbsorpPlanEnv_noExit pkg)).2
  let args : Tup Val [i64, i64, i64, i64, i64] :=
    (nvAbsorpProgPtr, nvAbsorpProgLen, nvAbsorpWorkPtr, nvAbsorpWorkCap, nvAbsorpFuel, ())
  have hargs : (A.T.toIsa.assignArgs [i64, i64, i64, i64, i64]).isSome = true :=
    A.assignArgs_i64 5 (by decide)
  have hmem := A.init.mem_entry (cert.bound "bv_solve_bytes") nvAbsorpSlabBytes args hb hlen
  rw [← A.init.get_sp (cert.bound "bv_solve_bytes") nvAbsorpSlabBytes args] at hmem
  refine eventually_weaken _ _ _ _ ?_
    (hfn args nvAbsorpMem
      (fun rets _ =>
        rets = (20#64, ()) ∧
        ∀ prog : BVLogicalExpr, BVProg.parse nvAbsorpBytes = some prog → prog.Unsat)
      (fun _ _ _ _ => False)
      (nvAbsorpPlanEnv_witness pkg)
      (A.init.initState (cert.bound "bv_solve_bytes") nvAbsorpSlabBytes args)
      A.init.ra0 emp
      (A.init.argsIn _ _ _ hargs)
      (A.init.raReg _ _ _)
      (by rw [A.init.get_sp]; exact A.init.spEntry)
      hmem)
  rintro st (⟨hpc, _, _, ⟨hret, hu⟩, hrets, _⟩ | ⟨_, _, _, _, hx, _⟩)
  · subst hret
    exact ⟨hpc, A.retGpr_eq_of_retsIn hrets, hu⟩
  · exact hx.elim

end LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
